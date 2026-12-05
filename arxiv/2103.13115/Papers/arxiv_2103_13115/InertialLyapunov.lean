module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Papers.arxiv_2103_13115.PrimalDualSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Inertial Norm Identities, RISFBF Lyapunov Functionals, and Sample-Path Opial Convergence

Formalizes Lemma 2, the inertial norm identities (Eq. (24),
Eq. (25)), the relaxation schedule $\rho_k$, the paper's monotone-schedule Lyapunov
functional $H_k(p)$, the general-schedule anchored Lyapunov functional $\mathcal{E}_k(p)$ (requiring
no monotonicity assumption on $\alpha_k$), and deterministic sample-path Opial convergence on
finite-dimensional Hilbert spaces for Sections III, V.A, and V.B of Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking"*
(`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.norm_affine_comb_sq`,
  `Papers.arxiv_2103_13115.metricNorm_affine_comb_sq`,
  `Papers.arxiv_2103_13115.metricNorm_inertial_extrapolation_sq`,
  `Papers.arxiv_2103_13115.metricNorm_sub_inertial_ge`.
- `Papers.arxiv_2103_13115.risfbfRho`, `Papers.arxiv_2103_13115.risfbfRho_pos`,
  `Papers.arxiv_2103_13115.risfbfRho_lower_bound`,
  `Papers.arxiv_2103_13115.risfbfRho_inv_ratio`,
  `Papers.arxiv_2103_13115.one_le_risfbfRho_inv_ratio`,
  `Papers.arxiv_2103_13115.risfbfRho_upper_bound`, `Papers.arxiv_2103_13115.paperLyapunovH`,
  `Papers.arxiv_2103_13115.paperLyapunovH_nonneg`,
  `Papers.arxiv_2103_13115.paperLyapunovH_step_le_of_monotone`.
- `Papers.arxiv_2103_13115.inertialAnchorCoeff`,
  `Papers.arxiv_2103_13115.summable_inertialAnchorProd`,
  `Papers.arxiv_2103_13115.inertialAnchorCoeff_nonneg`,
  `Papers.arxiv_2103_13115.inertialAnchorCoeff_le`,
  `Papers.arxiv_2103_13115.inertialAnchorCoeff_rec`, `Papers.arxiv_2103_13115.anchoredStepEps`,
  `Papers.arxiv_2103_13115.anchoredStepEps_pos`, `Papers.arxiv_2103_13115.anchoredLyapunovE`,
  `Papers.arxiv_2103_13115.anchoredLyapunovE_nonneg`,
  `Papers.arxiv_2103_13115.anchoredLyapunovE_step_le`.
- `Papers.arxiv_2103_13115.exists_countable_dense_subset_of_nonempty`,
  `Papers.arxiv_2103_13115.tendsto_of_anchoredLyapunovE_convergent`,
  `Papers.arxiv_2103_13115.tendsto_primalDual_of_anchoredLyapunovE_convergent`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Lemma 2 (Section V.A, lines 1011–1016): `norm_affine_comb_sq`,
  `metricNorm_affine_comb_sq`.
- Eq. (24) and Eq. (25) (Section V.B, lines 1206–1213): `metricNorm_sub_inertial_ge`,
  `metricNorm_inertial_extrapolation_sq`.
- Theorem 1 and Section V.B (lines 826–827, 1238–1267): `risfbfRho`, `paperLyapunovH`,
  `paperLyapunovH_nonneg`, `paperLyapunovH_step_le_of_monotone`, `inertialAnchorCoeff`,
  `anchoredStepEps`, `anchoredLyapunovE`, `anchoredLyapunovE_step_le`.
- Section V.B Opial argument (lines 1268–1274): `exists_countable_dense_subset_of_nonempty`,
  `tendsto_of_anchoredLyapunovE_convergent`, `tendsto_primalDual_of_anchoredLyapunovE_convergent`.

## Formalization notes

In Section V.B (line 1238 of `arXiv:2103.13115v1`), the proof of Theorem 1 assumes $(\alpha_k)_k$ is
non-decreasing when telescoping $H_k(p)$, whereas Theorem 1 (line 826) assumes
only $0 < \alpha_k \le \bar{\alpha} < 1$, and at $\alpha_k = \bar{\alpha}$ the step-difference
dissipation coefficient in $\delta_k$ (line 1264) vanishes. Both `paperLyapunovH` ($H_k(p)$) and the
general-schedule anchored functional `anchoredLyapunovE` ($\mathcal{E}_k(p)$), which yields strict
step-difference dissipation for arbitrary $\alpha_k \in [0, \bar{\alpha}]$ without monotonicity, are
formalized here.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Lemma 2 and inertial norm identities -/

section InertialNormIdentities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 2** (`\label{lem:ab}`, Euclidean norm): for $x, y \in H$ and $\alpha + \beta = 1$,
$\|\alpha x + \beta y\|^2 = \alpha \|x\|^2 + \beta \|y\|^2 - \alpha \beta \|x - y\|^2$. -/
theorem norm_affine_comb_sq (x y : H) {α β : ℝ} (hαβ : α + β = 1) :
    ‖α • x + β • y‖ ^ 2 = α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 - α * β * ‖x - y‖ ^ 2 := by
  obtain rfl : β = 1 - α := by linarith
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]; ring

/-- **Lemma 2** (`\label{lem:ab}`, $M$-weighted norm): for metric operator $M$ and $\alpha + \beta =
1$, $\|\alpha x + \beta y\|_M^2 = \alpha \|x\|_M^2 + \beta \|y\|_M^2 -
\alpha \beta \|x - y\|_M^2$. -/
theorem metricNorm_affine_comb_sq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (x y : H) {α β : ℝ} (hαβ : α + β = 1) :
    metricNorm M (α • x + β • y) ^ 2 =
      α * metricNorm M x ^ 2 + β * metricNorm M y ^ 2 - α * β * metricNorm M (x - y) ^ 2 := by
  obtain rfl : β = 1 - α := by linarith
  simp only [metricNorm_sq hM, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hM.inner_comm y x]; ring

/-- Inertial extrapolation anchor identity (`\eqref{eq:Z1}`, Section V.B, lines 1211–1212). -/
theorem metricNorm_inertial_extrapolation_sq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (x xPrev p : H) (α : ℝ) :
    metricNorm M (x + α • (x - xPrev) - p) ^ 2 =
      (1 + α) * metricNorm M (x - p) ^ 2 - α * metricNorm M (xPrev - p) ^ 2 +
        α * (1 + α) * metricNorm M (x - xPrev) ^ 2 := by
  have hvec : x + α • (x - xPrev) - p = (1 + α) • (x - p) + (-α) • (xPrev - p) := by
    simp only [add_smul, one_smul, neg_smul, smul_sub]; abel
  rw [hvec, metricNorm_affine_comb_sq hM (x - p) (xPrev - p) (by ring),
    show (x - p) - (xPrev - p) = x - xPrev by abel]; ring

/-- Inertial step-difference lower bound (`\eqref{eq:Xk1}`, Section V.B, lines 1207–1208). -/
theorem metricNorm_sub_inertial_ge {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (xNext x xPrev : H) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α) * metricNorm M (xNext - x) ^ 2 + (α ^ 2 - α) * metricNorm M (x - xPrev) ^ 2 ≤
      metricNorm M (xNext - (x + α • (x - xPrev))) ^ 2 := by
  rw [show xNext - (x + α • (x - xPrev)) = (xNext - x) - α • (x - xPrev) by abel,
    metricNorm_sub_sq hM (xNext - x) (α • (x - xPrev)), map_smul, real_inner_smul_right,
    metricNorm_smul, abs_of_nonneg hα]
  have hcs := (le_abs_self _).trans (abs_inner_metric_le hM (xNext - x) (x - xPrev))
  nlinarith [sq_nonneg (metricNorm M (xNext - x) - metricNorm M (x - xPrev))]

end InertialNormIdentities

/-! ### Relaxation schedule `risfbfRho` and paper Lyapunov functional $H_k(p)$ -/

section PaperLyapunov

private lemma quadratic_factor_ge_seven_eighths (α : ℝ) : 7 / 8 ≤ 2 * α ^ 2 - α + 1 := by
  linarith [show 2 * α ^ 2 - α + 1 - 7 / 8 = 2 * (α - 1 / 4) ^ 2 by ring, sq_nonneg (α - 1 / 4)]

private lemma quadratic_factor_le_two {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    2 * α ^ 2 - α + 1 ≤ 2 := by nlinarith

/-- Relaxation schedule
$\rho(\alpha) = \frac{(3 - \nu)(1 - \bar{\alpha})^2}{2 (2\alpha^2 - \alpha + 1)(1 + \ell_{V,\Psi})}$
of Theorem 1 (`\label{th:RISFBF}`, line 827) and Section V.B (line 1239). -/
noncomputable def risfbfRho (ν αBar ℓVPsi α : ℝ) : ℝ :=
  (3 - ν) * (1 - αBar) ^ 2 / (2 * (2 * α ^ 2 - α + 1) * (1 + ℓVPsi))

/-- Definitional unfolding of `risfbfRho`. -/
theorem risfbfRho_def (ν αBar ℓVPsi α : ℝ) :
    risfbfRho ν αBar ℓVPsi α =
      (3 - ν) * (1 - αBar) ^ 2 / (2 * (2 * α ^ 2 - α + 1) * (1 + ℓVPsi)) := by rfl

/-- Strict positivity of `risfbfRho` for $\nu \in (0, 1)$, $\bar{\alpha} \in [0, 1)$, and
$\ell_{V,\Psi} \ge 0$. -/
theorem risfbfRho_pos {ν αBar ℓVPsi : ℝ} (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hℓ : 0 ≤ ℓVPsi) (α : ℝ) : 0 < risfbfRho ν αBar ℓVPsi α := by
  rw [risfbfRho_def]
  have h1 : 0 < 3 - ν := by linarith [hν.2]
  have h2 : 0 < 1 - αBar := by linarith [hαBar.2]
  have h3 : 0 < 2 * α ^ 2 - α + 1 := by linarith [quadratic_factor_ge_seven_eighths α]
  have h4 : 0 < 1 + ℓVPsi := by linarith
  positivity

/-- Uniform positive lower bound $\frac{(3 - \nu)(1 - \bar{\alpha})^2}{4(1 + \ell_{V,\Psi})} \le
\rho(\alpha)$ for $\alpha \in [0, \bar{\alpha}]$. -/
theorem risfbfRho_lower_bound {ν αBar ℓVPsi α : ℝ} (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hℓ : 0 ≤ ℓVPsi) (hα : α ∈ Icc 0 αBar) :
    (3 - ν) * (1 - αBar) ^ 2 / (4 * (1 + ℓVPsi)) ≤ risfbfRho ν αBar ℓVPsi α := by
  rw [risfbfRho_def]
  have h3ν : 0 < 3 - ν := by linarith [hν.2]
  have hq_pos : 0 < 2 * α ^ 2 - α + 1 := by linarith [quadratic_factor_ge_seven_eighths α]
  have hq_le : 2 * α ^ 2 - α + 1 ≤ 2 := quadratic_factor_le_two hα.1 (hα.2.trans hαBar.2.le)
  have hℓ1 : 0 < 1 + ℓVPsi := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- Exact inverse-scaling identity $\frac{3 - \nu}{2 \rho(\alpha)(1 + \ell_{V,\Psi})} =
\frac{2\alpha^2 - \alpha + 1}{(1 - \bar{\alpha})^2}$. -/
theorem risfbfRho_inv_ratio {ν αBar ℓVPsi : ℝ} (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hℓ : 0 ≤ ℓVPsi) (α : ℝ) :
    (3 - ν) / (2 * risfbfRho ν αBar ℓVPsi α * (1 + ℓVPsi)) =
      (2 * α ^ 2 - α + 1) / (1 - αBar) ^ 2 := by
  rw [risfbfRho_def]
  have h1 : 3 - ν ≠ 0 := by linarith [hν.2]
  have h2 : 1 - αBar ≠ 0 := by linarith [hαBar.2]
  have h3 : 2 * α ^ 2 - α + 1 ≠ 0 := by linarith [quadratic_factor_ge_seven_eighths α]
  have h4 : 1 + ℓVPsi ≠ 0 := by linarith
  field_simp

/-- For $\alpha \in [0, \bar{\alpha}]$ and $\bar{\alpha} \in [0, 1)$,
$1 \le \frac{3 - \nu}{2 \rho(\alpha)(1 + \ell_{V,\Psi})}$. -/
theorem one_le_risfbfRho_inv_ratio {ν αBar ℓVPsi α : ℝ} (hν : ν ∈ Ioo 0 1)
    (hαBar : αBar ∈ Ico 0 1) (hℓ : 0 ≤ ℓVPsi) (hα : α ∈ Icc 0 αBar) :
    1 ≤ (3 - ν) / (2 * risfbfRho ν αBar ℓVPsi α * (1 + ℓVPsi)) := by
  rw [risfbfRho_inv_ratio hν hαBar hℓ α, le_div_iff₀ (sq_pos_of_pos (by linarith [hαBar.2])),
    one_mul]
  have h2 := mul_nonneg (show 0 ≤ αBar - α by linarith [hα.2])
    (show 0 ≤ 2 - α - αBar by linarith [hα.2, hαBar.2])
  nlinarith [show (2 * α ^ 2 - α + 1) - (1 - αBar) ^ 2 =
    (α ^ 2 + α) + (αBar - α) * (2 - α - αBar) by ring, hα.1]

/-- Upper bound $\rho(\alpha) \le \frac{3 - \nu}{2(1 + \ell_{V,\Psi})}$ for
$\alpha \in [0, \bar{\alpha}]$ (ensuring the positivity condition on line 1214). -/
theorem risfbfRho_upper_bound {ν αBar ℓVPsi α : ℝ} (hν : ν ∈ Ioo 0 1)
    (hαBar : αBar ∈ Ico 0 1) (hℓ : 0 ≤ ℓVPsi) (hα : α ∈ Icc 0 αBar) :
    risfbfRho ν αBar ℓVPsi α ≤ (3 - ν) / (2 * (1 + ℓVPsi)) := by
  have hρ := risfbfRho_pos hν hαBar hℓ α
  have hℓ1 : 0 < 2 * (1 + ℓVPsi) := by linarith
  have hge := (le_div_iff₀ (by positivity)).mp (one_le_risfbfRho_inv_ratio hν hαBar hℓ hα)
  rw [le_div_iff₀ hℓ1]; linarith

section PaperLyapunovHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Paper Lyapunov functional (Section V.B, line 1264): $H_k(p) = \|x - p\|_M^2 -
\alpha \|x_{\mathrm{prev}} - p\|_M^2 + (1 - \alpha)\bigl(\frac{3 - \nu}{2 \rho (1 + \ell_{V,\Psi})}
- 1\bigr) \|x - x_{\mathrm{prev}}\|_M^2$. -/
noncomputable def paperLyapunovH (M : H →L[ℝ] H) (ν ℓVPsi α ρ : ℝ) (x xPrev p : H) : ℝ :=
  metricNorm M (x - p) ^ 2 - α * metricNorm M (xPrev - p) ^ 2 +
    (1 - α) * ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) * metricNorm M (x - xPrev) ^ 2

/-- Definitional unfolding of `paperLyapunovH`. -/
theorem paperLyapunovH_def (M : H →L[ℝ] H) (ν ℓVPsi α ρ : ℝ) (x xPrev p : H) :
    paperLyapunovH M ν ℓVPsi α ρ x xPrev p =
      metricNorm M (x - p) ^ 2 - α * metricNorm M (xPrev - p) ^ 2 +
        (1 - α) * ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) * metricNorm M (x - xPrev) ^ 2 := by rfl

/-- Nonnegativity of the paper Lyapunov functional $H_k(p) \ge 0$ under `risfbfRho` (lines
1241–1263). -/
theorem paperLyapunovH_nonneg {M : H →L[ℝ] H} {lMin lMax ν αBar ℓVPsi α : ℝ}
    (hM : IsMetricOperator M lMin lMax) (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hℓ : 0 ≤ ℓVPsi) (hα : α ∈ Icc 0 αBar) (x xPrev p : H) :
    0 ≤ paperLyapunovH M ν ℓVPsi α (risfbfRho ν αBar ℓVPsi α) x xPrev p := by
  rw [paperLyapunovH_def, risfbfRho_inv_ratio hν hαBar hℓ α]
  have h1α : 0 < 1 - α := by linarith [hα.2, hαBar.2]
  have h1αBar : 0 < 1 - αBar := by linarith [hαBar.2]
  have hdiv_ge : (2 * α ^ 2 - α + 1) / (1 - α) ^ 2 ≤ (2 * α ^ 2 - α + 1) / (1 - αBar) ^ 2 :=
    div_le_div_of_nonneg_left (by linarith [quadratic_factor_ge_seven_eighths α])
      (sq_pos_of_pos h1αBar) (pow_le_pow_left₀ h1αBar.le (by linarith [hα.2]) 2)
  have hcoeff_ge : α / (1 - α) ≤ (1 - α) * ((2 * α ^ 2 - α + 1) / (1 - αBar) ^ 2 - 1) := by
    refine (?_ : α / (1 - α) ≤ (1 - α) * ((2 * α ^ 2 - α + 1) / (1 - α) ^ 2 - 1)).trans
      (mul_le_mul_of_nonneg_left (by linarith) h1α.le)
    rw [div_le_iff₀ h1α, div_sub_one (sq_pos_of_pos h1α).ne', show (1 - α) *
      ((2 * α ^ 2 - α + 1 - (1 - α) ^ 2) / (1 - α) ^ 2) * (1 - α) = α + α ^ 2 by
        field_simp [h1α.ne']; ring]
    nlinarith [sq_nonneg α]
  have htri : metricNorm M (xPrev - p) ≤ metricNorm M (x - p) + metricNorm M (x - xPrev) := by
    have h := metricNorm_add_le hM (x - p) (xPrev - x)
    rwa [show (x - p) + (xPrev - x) = xPrev - p by abel,
      show xPrev - x = -(x - xPrev) by abel, metricNorm_neg] at h
  have htri_sq := pow_le_pow_left₀ (metricNorm_nonneg M _) htri 2
  have hquad : 0 ≤ metricNorm M (x - p) ^ 2 -
      α * (metricNorm M (x - p) + metricNorm M (x - xPrev)) ^ 2 +
      (α / (1 - α)) * metricNorm M (x - xPrev) ^ 2 := by
    rw [show metricNorm M (x - p) ^ 2 - α * (metricNorm M (x - p) + metricNorm M (x - xPrev)) ^ 2 +
        (α / (1 - α)) * metricNorm M (x - xPrev) ^ 2 =
        ((1 - α) * metricNorm M (x - p) - α * metricNorm M (x - xPrev)) ^ 2 / (1 - α) by
      field_simp [h1α.ne']; ring]
    exact div_nonneg (sq_nonneg _) h1α.le
  nlinarith [hα.1, mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg (metricNorm M (x - xPrev)))]

private lemma paperLyapunovCoeff_antitone {αBar α₀ α₁ : ℝ} (hαBar : αBar ∈ Ico 0 1)
    (hα₁ : α₁ ∈ Icc 0 αBar) (hmono : α₀ ≤ α₁) :
    (1 - α₁) * ((2 * α₁ ^ 2 - α₁ + 1) / (1 - αBar) ^ 2 - 1) ≤
      (1 - α₀) * ((2 * α₀ ^ 2 - α₀ + 1) / (1 - αBar) ^ 2 - 1) := by
  have hu : 0 < (1 - αBar) ^ 2 := sq_pos_of_pos (by linarith [hαBar.2])
  have hsq : (1 - αBar) ^ 2 ≤ (1 - α₁) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hαBar.2]) (by linarith [hα₁.2]) 2
  rw [← sub_nonneg, div_sub_one hu.ne', div_sub_one hu.ne',
    show (1 - α₀) * ((2 * α₀ ^ 2 - α₀ + 1 - (1 - αBar) ^ 2) / (1 - αBar) ^ 2) -
      (1 - α₁) * ((2 * α₁ ^ 2 - α₁ + 1 - (1 - αBar) ^ 2) / (1 - αBar) ^ 2) =
      (α₁ - α₀) * (2 * α₀ ^ 2 + 2 * α₀ * α₁ + 2 * α₁ ^ 2 - 3 * α₀ - 3 * α₁ + 2 -
        (1 - αBar) ^ 2) / (1 - αBar) ^ 2 by ring]
  exact div_nonneg (mul_nonneg (by linarith)
    (by nlinarith [hsq, sq_nonneg (α₀ + α₁ - 1), sq_nonneg α₀])) hu.le

/-- One-step recursion for $H_k(p)$ along a non-decreasing inertial schedule $\alpha_k \le
\alpha_{k+1}$ satisfying the Lemma 5 recursion (Section V.B, lines 1231–1267). -/
theorem paperLyapunovH_step_le_of_monotone {M : H →L[ℝ] H} {ν αBar ℓVPsi : ℝ} {α : ℕ → ℝ}
    (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1) (hℓ : 0 ≤ ℓVPsi)
    (hα : ∀ j, α j ∈ Icc 0 αBar) {k : ℕ} (hmono : α k ≤ α (k + 1))
    {xNext x xPrev p : H} {dissTerm noiseTerm : ℝ}
    (hStep : metricNorm M (xNext - p) ^ 2 ≤
      (1 + α k) * metricNorm M (x - p) ^ 2 - α k * metricNorm M (xPrev - p) ^ 2 +
        α k * (2 * α k + (3 - ν) * (1 - α k) /
          (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi))) * metricNorm M (x - xPrev) ^ 2 -
        (1 - α k) * ((3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) - 1) *
          metricNorm M (xNext - x) ^ 2 - dissTerm + noiseTerm) :
    paperLyapunovH M ν ℓVPsi (α (k + 1)) (risfbfRho ν αBar ℓVPsi (α (k + 1))) xNext x p ≤
      paperLyapunovH M ν ℓVPsi (α k) (risfbfRho ν αBar ℓVPsi (α k)) x xPrev p -
        (dissTerm - (2 * α k ^ 2 + (1 - α k) * (1 - (3 - ν) * (1 - α k) /
          (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)))) *
          metricNorm M (x - xPrev) ^ 2) + noiseTerm := by
  rw [paperLyapunovH_def, paperLyapunovH_def]
  have hanti : (1 - α (k + 1)) *
      ((3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α (k + 1)) * (1 + ℓVPsi)) - 1) ≤
      (1 - α k) * ((3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) - 1) := by
    rw [risfbfRho_inv_ratio hν hαBar hℓ (α (k + 1)), risfbfRho_inv_ratio hν hαBar hℓ (α k)]
    exact paperLyapunovCoeff_antitone hαBar (hα (k + 1)) hmono
  have h1 := mul_le_mul_of_nonneg_right hmono (sq_nonneg (metricNorm M (x - p)))
  have h2 := mul_le_mul_of_nonneg_right hanti (sq_nonneg (metricNorm M (xNext - x)))
  rw [show (3 - ν) * (1 - α k) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) =
    (1 - α k) * ((3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi))) by ring] at hStep ⊢
  generalize (3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) = S at hStep h2 ⊢
  generalize (3 - ν) / (2 * risfbfRho ν αBar ℓVPsi (α (k + 1)) * (1 + ℓVPsi)) = S₁ at h2 ⊢
  linarith [show α k * (2 * α k + (1 - α k) * S) * metricNorm M (x - xPrev) ^ 2 =
    ((1 - α k) * (S - 1) + (2 * α k ^ 2 + (1 - α k) * (1 - (1 - α k) * S))) *
      metricNorm M (x - xPrev) ^ 2 by ring]

end PaperLyapunovHilbert
end PaperLyapunov

/-! ### General-$\alpha_k$ anchored Lyapunov functional $\mathcal{E}_k(p)$ -/

section AnchoredLyapunov

/-- Tail-product inertial anchor sequence $b_k = \sum_{j=0}^\infty \prod_{r=0}^j \alpha_{k+r}$. -/
noncomputable def inertialAnchorCoeff (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, ∏ r ∈ Finset.range (j + 1), α (k + r)

/-- Definitional unfolding of `inertialAnchorCoeff`. -/
theorem inertialAnchorCoeff_def (α : ℕ → ℝ) (k : ℕ) :
    inertialAnchorCoeff α k = ∑' j : ℕ, ∏ r ∈ Finset.range (j + 1), α (k + r) := by rfl

private lemma inertialAnchorProd_le_pow {αBar : ℝ} (hαBar : 0 ≤ αBar) {α : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Icc 0 αBar) (k n : ℕ) :
    (∏ r ∈ Finset.range n, α (k + r)) ≤ αBar ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hα (k + n)).2 (hα (k + n)).1 (pow_nonneg hαBar n)

/-- Summability of partial inertial products $\prod_{r=0}^j \alpha_{k+r}$ for $\alpha_j \in [0,
\bar{\alpha}]$, $\bar{\alpha} \in [0, 1)$. -/
theorem summable_inertialAnchorProd {αBar : ℝ} (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Icc 0 αBar) (k : ℕ) :
    Summable (fun j : ℕ ↦ ∏ r ∈ Finset.range (j + 1), α (k + r)) := by
  have hgeom : Summable (fun j : ℕ ↦ αBar ^ (j + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hαBar.1 hαBar.2).mul_left αBar
  exact Summable.of_nonneg_of_le (fun j ↦ Finset.prod_nonneg fun r _ ↦ (hα (k + r)).1)
    (fun j ↦ inertialAnchorProd_le_pow hαBar.1 hα k (j + 1)) hgeom

/-- Nonnegativity of `inertialAnchorCoeff` when $\alpha_j \in [0, \bar{\alpha}]$. -/
theorem inertialAnchorCoeff_nonneg {αBar : ℝ} {α : ℕ → ℝ} (hα : ∀ j, α j ∈ Icc 0 αBar) (k : ℕ) :
    0 ≤ inertialAnchorCoeff α k := by
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun r _ ↦ (hα (k + r)).1

/-- Geometric-series upper bound $b_k \le \frac{\bar{\alpha}}{1 - \bar{\alpha}}$. -/
theorem inertialAnchorCoeff_le {αBar : ℝ} (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Icc 0 αBar) (k : ℕ) :
    inertialAnchorCoeff α k ≤ αBar / (1 - αBar) := by
  rw [inertialAnchorCoeff_def]
  exact ((summable_inertialAnchorProd hαBar hα k).tsum_le_tsum
    (fun j ↦ (inertialAnchorProd_le_pow hαBar.1 hα k (j + 1)).trans_eq (pow_succ' αBar j))
    ((summable_geometric_of_lt_one hαBar.1 hαBar.2).mul_left αBar)).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hαBar.1 hαBar.2, div_eq_mul_inv])

/-- Exact one-step recursion $b_k = \alpha_k (1 + b_{k+1})$ for `inertialAnchorCoeff`. -/
theorem inertialAnchorCoeff_rec {αBar : ℝ} (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Icc 0 αBar) (k : ℕ) :
    inertialAnchorCoeff α k = α k * (1 + inertialAnchorCoeff α (k + 1)) := by
  rw [inertialAnchorCoeff_def, (summable_inertialAnchorProd hαBar hα k).tsum_eq_zero_add]
  have hshift : ∀ j : ℕ, (∏ r ∈ Finset.range (j + 1 + 1), α (k + r)) =
      α k * (∏ r ∈ Finset.range (j + 1), α (k + 1 + r)) := fun j ↦ by
    rw [Finset.prod_range_succ', Nat.add_zero, mul_comm]
    exact congrArg (α k * ·) (Finset.prod_congr rfl fun r _ ↦ by
      rw [Nat.add_assoc, Nat.add_comm r 1])
  simp_rw [show (∏ r ∈ Finset.range (0 + 1), α (k + r)) = α k by simp, hshift, tsum_mul_left,
    ← inertialAnchorCoeff_def]; ring

/-- Explicit positive step-dissipation parameter $\varepsilon(\nu, \bar{\alpha}) > 0$ for
$\mathcal{E}_k(p)$. -/
noncomputable def anchoredStepEps (ν αBar : ℝ) : ℝ :=
  let η := ν / (2 * (3 - ν)); let K := 2 * αBar / (1 - αBar)
  if αBar ≤ 0 then η / 2
  else
    let c₀ := (3 / 4) * η * αBar * (1 - αBar ^ 2)
    let rMax := (1 / (1 - αBar)) *
      ((1 / (1 - αBar)) * ((1 + η) * 2 / (1 - αBar) ^ 2) + 1 / (1 - αBar) ^ 2 + K)
    min (η / 4) (c₀ * η / (8 * rMax ^ 2))

/-- Definitional unfolding of `anchoredStepEps`. -/
theorem anchoredStepEps_def (ν αBar : ℝ) :
    anchoredStepEps ν αBar =
      (let η := ν / (2 * (3 - ν)); let K := 2 * αBar / (1 - αBar)
       if αBar ≤ 0 then η / 2
       else
         let c₀ := (3 / 4) * η * αBar * (1 - αBar ^ 2)
         let rMax := (1 / (1 - αBar)) *
           ((1 / (1 - αBar)) * ((1 + η) * 2 / (1 - αBar) ^ 2) + 1 / (1 - αBar) ^ 2 + K)
         min (η / 4) (c₀ * η / (8 * rMax ^ 2))) := by rfl

/-- Strict positivity of `anchoredStepEps` for $\nu \in (0, 1)$ and $\bar{\alpha} \in [0, 1)$. -/
theorem anchoredStepEps_pos {ν αBar : ℝ} (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1) :
    0 < anchoredStepEps ν αBar := by
  rw [anchoredStepEps_def]
  have h3ν : 0 < 3 - ν := by linarith [hν.2]
  have hη : 0 < ν / (2 * (3 - ν)) := div_pos hν.1 (by positivity)
  split_ifs with hle
  · positivity
  · push Not at hle
    have hu : 0 < 1 - αBar := by linarith [hαBar.2]
    have h1α2 : 0 < 1 - αBar ^ 2 := by nlinarith [hαBar.1, hαBar.2]
    positivity

section AnchoredLyapunovHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- General-schedule anchored Lyapunov functional $\mathcal{E}_k(p) = \|x - p + b_k (x -
x_{\mathrm{prev}})\|_M^2 + (K b_k - b_k^2 + \varepsilon(\nu, \bar{\alpha}))
\|x - x_{\mathrm{prev}}\|_M^2$ requiring no monotonicity on $(\alpha_k)_k$. -/
noncomputable def anchoredLyapunovE (M : H →L[ℝ] H) (ν αBar : ℝ) (α : ℕ → ℝ) (x xPrev p : H)
    (k : ℕ) : ℝ :=
  let b := inertialAnchorCoeff α k; let K := 2 * αBar / (1 - αBar)
  metricNorm M (x - p + b • (x - xPrev)) ^ 2 +
    (K * b - b ^ 2 + anchoredStepEps ν αBar) * metricNorm M (x - xPrev) ^ 2

/-- Definitional unfolding of `anchoredLyapunovE`. -/
theorem anchoredLyapunovE_def (M : H →L[ℝ] H) (ν αBar : ℝ) (α : ℕ → ℝ) (x xPrev p : H) (k : ℕ) :
    anchoredLyapunovE M ν αBar α x xPrev p k =
      (let b := inertialAnchorCoeff α k; let K := 2 * αBar / (1 - αBar)
       metricNorm M (x - p + b • (x - xPrev)) ^ 2 +
         (K * b - b ^ 2 + anchoredStepEps ν αBar) * metricNorm M (x - xPrev) ^ 2) := by rfl

/-- Nonnegativity of `anchoredLyapunovE` for $\nu \in (0, 1)$, $\bar{\alpha} \in [0, 1)$, and
$\alpha_j \in [0, \bar{\alpha}]$. -/
theorem anchoredLyapunovE_nonneg (M : H →L[ℝ] H) {ν αBar : ℝ} (hν : ν ∈ Ioo 0 1)
    (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ} (hα : ∀ j, α j ∈ Icc 0 αBar) (x xPrev p : H) (k : ℕ) :
    0 ≤ anchoredLyapunovE M ν αBar α x xPrev p k := by
  rw [anchoredLyapunovE_def]; dsimp only
  have hb0 := inertialAnchorCoeff_nonneg hα k; have hb1 := inertialAnchorCoeff_le hαBar hα k
  have hdiv : 0 ≤ αBar / (1 - αBar) := div_nonneg hαBar.1 (by linarith [hαBar.2])
  have hK : inertialAnchorCoeff α k ≤ 2 * αBar / (1 - αBar) := by
    rw [mul_div_assoc]; linarith only [hb1, hdiv]
  have hKb : 0 ≤ 2 * αBar / (1 - αBar) * inertialAnchorCoeff α k - inertialAnchorCoeff α k ^ 2 :=
    (by ring : inertialAnchorCoeff α k * (2 * αBar / (1 - αBar) - inertialAnchorCoeff α k) =
      2 * αBar / (1 - αBar) * inertialAnchorCoeff α k - inertialAnchorCoeff α k ^ 2) ▸
      mul_nonneg hb0 (sub_nonneg.mpr hK)
  have hε := anchoredStepEps_pos hν hαBar
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hKb, hε]) (sq_nonneg _))

private lemma metricNorm_anchored_polarization {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (u d₁ d₀ : H) (a m : ℝ) :
    metricNorm M (u + m • d₁) ^ 2 - metricNorm M (u + (a * m) • d₀) ^ 2 =
      m * (metricNorm M (u + d₁) ^ 2 - metricNorm M (u + a • d₀) ^ 2) +
        (m ^ 2 - m) * metricNorm M d₁ ^ 2 - a ^ 2 * (m ^ 2 - m) * metricNorm M d₀ ^ 2 := by
  rw [metricNorm_add_sq hM u (m • d₁), metricNorm_add_sq hM u ((a * m) • d₀),
    metricNorm_add_sq hM u d₁, metricNorm_add_sq hM u (a • d₀), map_smul, map_smul, map_smul,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, metricNorm_smul,
    metricNorm_smul, metricNorm_smul, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring

private lemma affine_ge_of_endpoints {A B m u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 1 / u) (h1 : c ≤ A * 1 + B) (h2 : c ≤ A * (1 / u) + B) : c ≤ A * m + B := by
  have hd : 0 < 1 / u - 1 := sub_pos.mpr ((lt_div_iff₀ hu0).mpr (by linarith only [hu1]))
  have hθ0 : 0 ≤ (m - 1) / (1 / u - 1) := div_nonneg (by linarith only [hm1]) hd.le
  have hθ1 : 0 ≤ 1 - (m - 1) / (1 / u - 1) :=
    sub_nonneg.mpr ((div_le_one hd).mpr (by linarith only [hm2]))
  have hm_eq : m = (1 - (m - 1) / (1 / u - 1)) * 1 + ((m - 1) / (1 / u - 1)) * (1 / u) := by
    field_simp [hd.ne']; ring
  generalize (m - 1) / (1 / u - 1) = θ at hθ0 hθ1 hm_eq
  rw [show A * m + B = (1 - θ) * (A * 1 + B) + θ * (A * (1 / u) + B) by rw [hm_eq]; ring,
    show c = (1 - θ) * c + θ * c by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hθ1) (mul_le_mul_of_nonneg_left h2 hθ0)

private lemma anchored_C_nonneg {η αBar a : ℝ} (hη : 0 < η) (hαBar : αBar ∈ Ico 0 1)
    (ha : a ∈ Icc 0 αBar) :
    0 ≤ (1 + η) * (2 * a ^ 2 - a + 1) / (1 - αBar) ^ 2 - 1 := by
  have hu0 : 0 < 1 - αBar := by linarith only [hαBar.2]
  have h2 := mul_nonneg (show 0 ≤ αBar - a by linarith only [ha.2])
    (show 0 ≤ 2 - a - αBar by linarith only [ha.2, hαBar.2])
  have hdiv : 1 ≤ (2 * a ^ 2 - a + 1) / (1 - αBar) ^ 2 := (one_le_div (sq_pos_of_pos hu0)).mpr
    (by nlinarith only [show (2 * a ^ 2 - a + 1) - (1 - αBar) ^ 2 =
      (a ^ 2 + a) + (αBar - a) * (2 - a - αBar) by ring, h2, ha.1, sq_nonneg a])
  rw [mul_div_assoc]; refine sub_nonneg.mpr ((one_mul (1 : ℝ)).symm.trans_le ?_)
  exact mul_le_mul (by linarith only [hη]) hdiv zero_le_one (by positivity)

private lemma anchored_P0_ge_eta {η αBar a m C K : ℝ} (hη : 0 < η) (hαBar0 : 0 < αBar)
    (hαBar1 : αBar < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ αBar) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 1 / (1 - αBar)) (hC : C = (1 + η) * (2 * a ^ 2 - a + 1) / (1 - αBar) ^ 2 - 1)
    (hK : K = 2 * αBar / (1 - αBar)) :
    η ≤ m * C - (m ^ 2 - m) - (K * (m - 1) - (m - 1) ^ 2) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = 1 - αBar := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = αBar - a := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu_def]; linarith only [hαBar1]
  have hu1 : u < 1 := by rw [hu_def]; linarith only [hαBar0]
  have ht0 : 0 ≤ t := by rw [ht_def]; linarith only [ha1]
  have hu_ne : 1 - αBar ≠ 0 := hu_def ▸ hu0.ne'
  rw [show m * C - (m ^ 2 - m) - (K * (m - 1) - (m - 1) ^ 2) = (C - 1 - K) * m + (1 + K) by ring]
  refine affine_ge_of_endpoints hu0 hu1 hm1 (hu_def ▸ hm2) ?_ ?_
  · have hend : ((C - 1 - K) * 1 + (1 + K) - η) * u ^ 3 =
        (1 + η) * u * (2 * a ^ 2 + a * t + a * u + t ^ 2 + 2 * t * u) := by
      rw [hC, hK, hu_def, ht_def]; field_simp [hu_ne]; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [hend]; positivity) (pow_pos hu0 3))
  · have hend : ((C - 1 - K) * (1 / u) + (1 + K) - η) * u ^ 3 =
        2 * a ^ 3 * (1 + η) + 3 * a ^ 2 * (1 + η) * t + a ^ 2 * (1 + 3 * η) * u +
          2 * a * (1 + η) * t ^ 2 + 4 * a * η * t * u + 2 * a * η * u ^ 2 + (1 + η) * t ^ 3 +
          (1 + 3 * η) * t ^ 2 * u + (1 + 3 * η) * t * u ^ 2 := by
      rw [hC, hK, hu_def, ht_def]; field_simp [hu_ne]; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [hend]; positivity) (pow_pos hu0 3))

private lemma endpoint_scale_ge {η αBar a u v L : ℝ} {d : ℕ} (hη : 0 < η) (hαBar0 : 0 < αBar)
    (h1α2 : 0 ≤ 1 - αBar ^ 2) (hu0 : 0 < u) (hu1 : u < 1)
    (hrem : 0 ≤ v * u ^ d - η * (2 * a ^ 2 - a + 1) * L) (hL : αBar * (1 - αBar ^ 2) ≤ L) :
    (3 / 4) * η * αBar * (1 - αBar ^ 2) ≤ v := by
  have hq : 3 / 4 ≤ 2 * a ^ 2 - a + 1 := by linarith only [quadratic_factor_ge_seven_eighths a]
  have ht2 : (3 / 4) * η * αBar * (1 - αBar ^ 2) ≤ η * (2 * a ^ 2 - a + 1) * L :=
    (by ring : (3 / 4) * η * αBar * (1 - αBar ^ 2) = η * (3 / 4) * (αBar * (1 - αBar ^ 2))).trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_left hq hη.le) hL (by positivity) (by positivity))
  have hvu : (3 / 4) * η * αBar * (1 - αBar ^ 2) ≤ v * u ^ d := by linarith only [hrem, ht2]
  have hv_nn := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ (3 / 4) * η * αBar * (1 - αBar ^ 2)).trans hvu) (pow_pos hu0 d)
  exact hvu.trans (mul_le_of_le_one_right hv_nn (pow_le_one₀ hu0.le hu1.le))

private lemma anchored_disc_ge_c0_mul_a {η αBar a m C K : ℝ} (hη : 0 < η)
    (hαBar0 : 0 < αBar) (hαBar1 : αBar < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ αBar) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 1 / (1 - αBar)) (hC : C = (1 + η) * (2 * a ^ 2 - a + 1) / (1 - αBar) ^ 2 - 1)
    (hK : K = 2 * αBar / (1 - αBar)) :
    (3 / 4) * η * αBar * (1 - αBar ^ 2) * a ≤
      (m * C - (m ^ 2 - m) - (K * (m - 1) - (m - 1) ^ 2)) *
        (m * C * a ^ 2 + a ^ 2 * (m ^ 2 - m) + (K * (a * m) - (a * m) ^ 2)) - (m * C * a) ^ 2 := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = 1 - αBar := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = αBar - a := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu_def]; linarith only [hαBar1]
  have hu1 : u < 1 := by rw [hu_def]; linarith only [hαBar0]
  have ht0 : 0 ≤ t := by rw [ht_def]; linarith only [ha1]
  have hu_ne : 1 - αBar ≠ 0 := hu_def ▸ hu0.ne'
  have h1α2 : 0 ≤ 1 - αBar ^ 2 := by nlinarith only [hαBar0, hαBar1]
  rw [show (m * C - (m ^ 2 - m) - (K * (m - 1) - (m - 1) ^ 2)) *
      (m * C * a ^ 2 + a ^ 2 * (m ^ 2 - m) + (K * (a * m) - (a * m) ^ 2)) - (m * C * a) ^ 2 =
      a * m * (((C - 1 - K) * (C * a - a + K) - C ^ 2 * a) * m + (1 + K) * (C * a - a + K)) by ring]
  have hG : (3 / 4) * η * αBar * (1 - αBar ^ 2) ≤
      ((C - 1 - K) * (C * a - a + K) - C ^ 2 * a) * m + (1 + K) * (C * a - a + K) := by
    refine affine_ge_of_endpoints hu0 hu1 hm1 (hu_def ▸ hm2) ?_ ?_
    · obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ =
          ((C - 1 - K) * (C * a - a + K) - C ^ 2 * a) * 1 + (1 + K) * (C * a - a + K) := ⟨_, rfl⟩
      have h1ma : 0 ≤ 1 - a := by linarith only [ha1, hαBar1]
      have hend : v₁ * u ^ 3 - η * (2 * a ^ 2 - a + 1) * (a ^ 2 + a * t + a + 2 * t) =
          (a ^ 2 + a * t + a + 2 * t) * ((a ^ 2 + a) + t * (1 - a + u)) := by
        rw [hv₁, hC, hK, hu_def, ht_def]; field_simp [hu_ne]; ring
      exact hv₁ ▸ endpoint_scale_ge (d := 3) hη hαBar0 h1α2 hu0 hu1 (by rw [hend]; positivity)
        (by rw [ht_def]; nlinarith only [ha0, ha1, hαBar0, sq_nonneg αBar, sq_nonneg a])
    · obtain ⟨v₂, hv₂⟩ : ∃ v₂, v₂ = ((C - 1 - K) * (C * a - a + K) - C ^ 2 * a) * (1 / u) +
          (1 + K) * (C * a - a + K) := ⟨_, rfl⟩
      have hend : v₂ * u ^ 4 - η * (2 * a ^ 2 - a + 1) * (a * (1 - αBar ^ 2) + 2 * t) =
          t * (4 * a ^ 4 + 10 * a ^ 3 * t + 10 * a ^ 2 * t ^ 2 + a ^ 2 * u ^ 2 + 6 * a * t ^ 3 +
            4 * a * t ^ 2 * u + 3 * a * t * u ^ 2 + a * u ^ 3 + 2 * t ^ 4 + 4 * t ^ 3 * u +
            4 * t ^ 2 * u ^ 2 + 2 * t * u ^ 3) := by
        rw [hv₂, hC, hK, hu_def, ht_def]; field_simp [hu_ne]; ring
      have hp : 0 ≤ t * (1 + αBar ^ 2) := by positivity
      exact hv₂ ▸ endpoint_scale_ge (d := 4) hη hαBar0 h1α2 hu0 hu1 (by rw [hend]; positivity)
        (by linarith only [show a * (1 - αBar ^ 2) + 2 * t - αBar * (1 - αBar ^ 2) =
          t * (1 + αBar ^ 2) by rw [ht_def]; ring, hp])
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul (mul_le_mul_of_nonneg_left hm1 ha0) hG (by positivity) (by positivity)

private lemma perturbed_quad_nonneg {P₀ R₀ Q η c₀ rMax a ε x₁ x₀ : ℝ} (hη : 0 < η)
    (hc₀ : 0 < c₀) (hrMax : 0 < rMax) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hP₀ : η ≤ P₀)
    (hR₀0 : 0 ≤ R₀) (hR₀1 : R₀ ≤ a * rMax) (hdisc : c₀ * a ≤ P₀ * R₀ - Q ^ 2) (hε0 : 0 < ε)
    (hε1 : ε ≤ η / 4) (hε2 : ε ≤ c₀ * η / (8 * rMax ^ 2)) :
    0 ≤ (P₀ - ε) * x₁ ^ 2 - 2 * Q * x₁ * x₀ + (R₀ + ε / 2) * x₀ ^ 2 := by
  have hP_pos : 0 < P₀ - ε := by linarith only [hη, hP₀, hε1]
  have hdisc_pert : Q ^ 2 ≤ (P₀ - ε) * (R₀ + ε / 2) := by
    by_cases hR : R₀ ≤ P₀ / 4
    · have hexp : (P₀ - ε) * (R₀ + ε / 2) - Q ^ 2 =
          (P₀ * R₀ - Q ^ 2) + ε * (P₀ / 2 - R₀ - ε / 2) := by ring
      have h1 := mul_nonneg hc₀.le ha0
      have h2 : 0 ≤ ε * (P₀ / 2 - R₀ - ε / 2) :=
        mul_nonneg hε0.le (by linarith only [hη, hP₀, hR, hε1])
      linarith only [hexp, hdisc, h1, h2]
    · push Not at hR
      have ha_gt : η / (4 * rMax) < a :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith only [hP₀, hR, hR₀1])
      have hdisc_lb : c₀ * η / (4 * rMax) ≤ P₀ * R₀ - Q ^ 2 :=
        (show c₀ * η / (4 * rMax) = c₀ * (η / (4 * rMax)) by ring).trans_le
          ((mul_le_mul_of_nonneg_left ha_gt.le hc₀.le).trans hdisc)
      have hεR : ε * R₀ ≤ (c₀ * η / (4 * rMax)) / 2 :=
        (mul_le_mul hε2 (hR₀1.trans (mul_le_of_le_one_left hrMax.le ha1)) hR₀0
          (by positivity)).trans_eq (by field_simp [hrMax.ne']; ring)
      have hrew : (P₀ - ε) * (R₀ + ε / 2) - Q ^ 2 =
          (P₀ * R₀ - Q ^ 2 - ε * R₀) + ε * (P₀ - ε) / 2 := by ring
      have hrem : 0 ≤ ε * (P₀ - ε) / 2 := by positivity
      have hc0_pos : 0 < c₀ * η / (4 * rMax) := by positivity
      generalize c₀ * η / (4 * rMax) = D at hdisc_lb hεR hc0_pos
      linarith only [hrew, hdisc_lb, hεR, hrem, hc0_pos]
  have hsq_id : (P₀ - ε) * ((P₀ - ε) * x₁ ^ 2 - 2 * Q * x₁ * x₀ + (R₀ + ε / 2) * x₀ ^ 2) =
      ((P₀ - ε) * x₁ - Q * x₀) ^ 2 + ((P₀ - ε) * (R₀ + ε / 2) - Q ^ 2) * x₀ ^ 2 := by ring
  exact nonneg_of_mul_nonneg_right
    (hsq_id ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc_pert) (sq_nonneg _)))
    hP_pos

private lemma anchored_quad_form_nonneg {ν αBar a b₁ η K C m ε x₁ x₀ : ℝ} (hν : ν ∈ Ioo 0 1)
    (hαBar : αBar ∈ Ico 0 1) (ha : a ∈ Icc 0 αBar) (hb₁0 : 0 ≤ b₁)
    (hb₁1 : b₁ ≤ αBar / (1 - αBar)) (hη_def : η = ν / (2 * (3 - ν)))
    (hK_def : K = 2 * αBar / (1 - αBar))
    (hC_def : C = (1 + η) * (2 * a ^ 2 - a + 1) / (1 - αBar) ^ 2 - 1) (hm_def : m = 1 + b₁)
    (hε_def : ε = anchoredStepEps ν αBar) :
    0 ≤ (m * C - (m ^ 2 - m) - (K * b₁ - b₁ ^ 2) - ε) * x₁ ^ 2 - 2 * (m * C * a) * x₁ * x₀ +
      (m * C * a ^ 2 + a ^ 2 * (m ^ 2 - m) + (K * (a * m) - (a * m) ^ 2) + ε / 2) * x₀ ^ 2 := by
  obtain ⟨P₀, hP₀_def⟩ : ∃ P₀, P₀ = m * C - (m ^ 2 - m) - (K * b₁ - b₁ ^ 2) := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀_def⟩ :
      ∃ R₀, R₀ = m * C * a ^ 2 + a ^ 2 * (m ^ 2 - m) + (K * (a * m) - (a * m) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = m * C * a := ⟨_, rfl⟩
  rw [← hP₀_def, ← hR₀_def, ← hQ_def]
  have h3ν : 0 < 3 - ν := by linarith only [hν.2]
  have hη : 0 < η := by rw [hη_def]; exact div_pos hν.1 (by positivity)
  by_cases hα0 : αBar ≤ 0
  · have hαBar_eq := le_antisymm hα0 hαBar.1
    have ha_eq := le_antisymm (ha.2.trans_eq hαBar_eq) ha.1
    have hb₁_eq : b₁ = 0 := le_antisymm (hb₁1.trans_eq (by simp [hαBar_eq])) hb₁0
    rw [show P₀ = η by simp [hP₀_def, hm_def, hC_def, hK_def, hb₁_eq, ha_eq, hαBar_eq],
      show R₀ = 0 by simp [hR₀_def, ha_eq], show Q = 0 by simp [hQ_def, ha_eq],
      show ε = η / 2 by simp [hε_def, anchoredStepEps_def, hα0, hη_def]]
    have hx₁2 := sq_nonneg x₁; have hx₀2 := sq_nonneg x₀; nlinarith only [hη, hx₁2, hx₀2]
  · push Not at hα0
    have hu0 : 0 < 1 - αBar := by linarith only [hαBar.2]
    have hm1 : 1 ≤ m := by linarith only [hm_def, hb₁0]
    have hm2 : m ≤ 1 / (1 - αBar) := by
      rw [hm_def, ← show 1 + αBar / (1 - αBar) = 1 / (1 - αBar) by rw [one_add_div hu0.ne']; ring]
      exact add_le_add_right hb₁1 1
    have hb₁_sub : b₁ = m - 1 := by linarith only [hm_def]
    have hP₀_ge : η ≤ P₀ :=
      (anchored_P0_ge_eta hη hα0 hαBar.2 ha.1 ha.2 hm1 hm2 hC_def hK_def).trans_eq
        (by rw [hP₀_def, hb₁_sub])
    have hdisc0 : (3 / 4) * η * αBar * (1 - αBar ^ 2) * a ≤ P₀ * R₀ - Q ^ 2 :=
      (anchored_disc_ge_c0_mul_a hη hα0 hαBar.2 ha.1 ha.2 hm1 hm2 hC_def hK_def).trans_eq
        (by rw [hP₀_def, hb₁_sub, hR₀_def, hQ_def])
    obtain ⟨c₀, hc₀_def⟩ : ∃ c₀, c₀ = (3 / 4) * η * αBar * (1 - αBar ^ 2) := ⟨_, rfl⟩
    obtain ⟨rMax, hrMax_def⟩ : ∃ rMax, rMax = (1 / (1 - αBar)) *
      ((1 / (1 - αBar)) * ((1 + η) * 2 / (1 - αBar) ^ 2) + 1 / (1 - αBar) ^ 2 + K) := ⟨_, rfl⟩
    have hc₀_pos : 0 < c₀ := by
      have : 0 < 1 - αBar ^ 2 := by nlinarith only [hα0, hαBar.2]
      rw [hc₀_def]; positivity
    have hK_pos : 0 < K := by rw [hK_def]; positivity
    have hrMax_pos : 0 < rMax := by rw [hrMax_def]; positivity
    have hε_min : ε = min (η / 4) (c₀ * η / (8 * rMax ^ 2)) := by
      simp only [hε_def, anchoredStepEps_def, not_le.mpr hα0, ↓reduceIte, ← hη_def, ← hK_def,
        ← hc₀_def, ← hrMax_def]
    have hC_ge : 0 ≤ C := hC_def ▸ anchored_C_nonneg hη hαBar ha
    have hC_le : C ≤ (1 + η) * 2 / (1 - αBar) ^ 2 := hC_def ▸ (sub_le_self _ zero_le_one).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (quadratic_factor_le_two ha.1 (ha.2.trans hαBar.2.le)) (by positivity)) (sq_nonneg _))
    have ha_le_inv : a ≤ 1 / (1 - αBar) :=
      (ha.2.trans hαBar.2.le).trans ((one_le_div hu0).mpr (by linarith only [hα0]))
    have hm_sq : 0 ≤ m ^ 2 - m :=
      (by ring : m * (m - 1) = m ^ 2 - m) ▸ mul_nonneg (by positivity) (sub_nonneg.mpr hm1)
    have hR₀_nn : 0 ≤ R₀ := by
      have hb₀_le : a * m ≤ αBar / (1 - αBar) := by
        simpa [div_eq_mul_inv] using mul_le_mul ha.2 hm2 (by positivity) hα0.le
      have hb₀K : a * m ≤ K := by
        rw [hK_def, mul_div_assoc]; have hd := div_nonneg hα0.le hu0.le; linarith only [hb₀_le, hd]
      have hKb₀ : 0 ≤ K * (a * m) - (a * m) ^ 2 := (by ring : (a * m) * (K - a * m) =
        K * (a * m) - (a * m) ^ 2) ▸ mul_nonneg (mul_nonneg ha.1 (by positivity))
          (sub_nonneg.mpr hb₀K)
      rw [hR₀_def]; positivity
    have hR₀_le : R₀ ≤ a * rMax := by
      have h1 := mul_le_mul ha_le_inv (mul_le_mul hm2 hC_le hC_ge (by positivity))
        (mul_nonneg (by positivity) hC_ge) (by positivity)
      have ht1 := (by ring : m * C * a ^ 2 = a * (a * (m * C))).trans_le
        (mul_le_mul_of_nonneg_left h1 ha.1)
      have hm_sq_le : m ^ 2 - m ≤ 1 / (1 - αBar) ^ 2 := (sub_le_self _ (by positivity)).trans
        ((pow_le_pow_left₀ (by positivity) hm2 2).trans_eq (one_div_pow _ 2))
      have ht2 := (by ring : a ^ 2 * (m ^ 2 - m) = a * (a * (m ^ 2 - m))).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul ha_le_inv hm_sq_le hm_sq (by positivity)) ha.1)
      have ht3 := (sub_le_self _ (sq_nonneg (a * m))).trans ((by ring : K * (a * m) =
        a * (m * K)).trans_le (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm2 hK_pos.le) ha.1))
      rw [hR₀_def]; exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by rw [hrMax_def]; ring)
    exact perturbed_quad_nonneg hη hc₀_pos hrMax_pos ha.1 (ha.2.trans hαBar.2.le) hP₀_ge hR₀_nn
      hR₀_le (by rwa [← hc₀_def] at hdisc0) (hε_def ▸ anchoredStepEps_pos hν hαBar)
      (hε_min ▸ min_le_left _ _) (hε_min ▸ min_le_right _ _)

/-- **Key One-Step Dissipation Theorem** for `anchoredLyapunovE`: for any schedule
$\alpha_j \in [0, \bar{\alpha}]$ with $\bar{\alpha} \in [0, 1)$ (without monotonicity on
$\alpha_k$), the pre-Young anchor inequality at parameter $\nu / 2$ implies strict step-difference
dissipation of $\mathcal{E}_k(p)$ with multiplier $m_k = 1 + b_{k+1}$. -/
theorem anchoredLyapunovE_step_le {M : H →L[ℝ] H} {lMin lMax ν αBar ℓVPsi : ℝ}
    (hM : IsMetricOperator M lMin lMax) (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hℓ : 0 ≤ ℓVPsi) {α : ℕ → ℝ} (hα : ∀ j, α j ∈ Icc 0 αBar) {k : ℕ}
    {xNext x xPrev p : H} {dissTerm noiseTerm : ℝ}
    (hStep : metricNorm M (xNext - p) ^ 2 ≤
      metricNorm M (x + α k • (x - xPrev) - p) ^ 2 -
        ((3 - ν / 2) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) - 1) *
          metricNorm M (xNext - (x + α k • (x - xPrev))) ^ 2 - dissTerm + noiseTerm) :
    anchoredLyapunovE M ν αBar α xNext x p (k + 1) ≤
      anchoredLyapunovE M ν αBar α x xPrev p k -
        (anchoredStepEps ν αBar / 2) * metricNorm M (x - xPrev) ^ 2 -
        (1 + inertialAnchorCoeff α (k + 1)) * dissTerm +
        (1 + inertialAnchorCoeff α (k + 1)) * noiseTerm := by
  rw [anchoredLyapunovE_def, anchoredLyapunovE_def]; dsimp only
  rw [inertialAnchorCoeff_rec hαBar hα k,
    show xNext - p + inertialAnchorCoeff α (k + 1) • (xNext - x) =
      (x - p) + (1 + inertialAnchorCoeff α (k + 1)) • (xNext - x) by rw [add_smul, one_smul]; abel]
  rw [show xNext - p = (x - p) + (xNext - x) by abel,
    show x + α k • (x - xPrev) - p = (x - p) + α k • (x - xPrev) by abel,
    show xNext - (x + α k • (x - xPrev)) = (xNext - x) - α k • (x - xPrev) by abel] at hStep
  have hpol := metricNorm_anchored_polarization hM (x - p) (xNext - x) (x - xPrev) (α k)
    (1 + inertialAnchorCoeff α (k + 1))
  have h3ν : 0 < 3 - ν := by linarith only [hν.2]
  rw [show (3 - ν / 2) / (2 * risfbfRho ν αBar ℓVPsi (α k) * (1 + ℓVPsi)) - 1 =
      (1 + ν / (2 * (3 - ν))) * (2 * α k ^ 2 - α k + 1) / (1 - αBar) ^ 2 - 1 by
    rw [show 3 - ν / 2 = (1 + ν / (2 * (3 - ν))) * (3 - ν) by field_simp [h3ν.ne']; ring,
      mul_div_assoc, risfbfRho_inv_ratio hν hαBar hℓ (α k), ← mul_div_assoc]] at hStep
  have hb₁0 := inertialAnchorCoeff_nonneg hα (k + 1)
  have hquad := anchored_quad_form_nonneg (x₁ := metricNorm M (xNext - x))
    (x₀ := metricNorm M (x - xPrev)) hν hαBar (hα k) hb₁0 (inertialAnchorCoeff_le hαBar hα (k + 1))
    rfl rfl rfl rfl rfl
  have hC_nn := anchored_C_nonneg (div_pos hν.1 (by positivity) : 0 < ν / (2 * (3 - ν))) hαBar
    (hα k)
  have hsub_sq : metricNorm M (xNext - x) ^ 2 -
      2 * α k * (metricNorm M (xNext - x) * metricNorm M (x - xPrev)) +
      α k ^ 2 * metricNorm M (x - xPrev) ^ 2 ≤
      metricNorm M ((xNext - x) - α k • (x - xPrev)) ^ 2 := by
    rw [metricNorm_sub_sq hM (xNext - x) (α k • (x - xPrev)), map_smul, real_inner_smul_right,
      metricNorm_smul, abs_of_nonneg (hα k).1]
    have hcs := (le_abs_self _).trans (abs_inner_metric_le hM (xNext - x) (x - xPrev))
    nlinarith only [(hα k).1, hcs]
  generalize
    (1 + ν / (2 * (3 - ν))) * (2 * α k ^ 2 - α k + 1) / (1 - αBar) ^ 2 - 1 = C at hStep hquad hC_nn
  generalize 2 * αBar / (1 - αBar) = K at hquad ⊢
  generalize anchoredStepEps ν αBar = ε at hquad ⊢
  generalize inertialAnchorCoeff α (k + 1) = b₁ at hpol hb₁0 hStep hquad ⊢
  have hm_nn : 0 ≤ 1 + b₁ := by linarith only [hb₁0]
  have hmStep := mul_le_mul_of_nonneg_left hStep hm_nn
  have hmC_sub := mul_le_mul_of_nonneg_left hsub_sq (mul_nonneg hm_nn hC_nn)
  linarith only [hpol, hquad, hmStep, hmC_sub]

end AnchoredLyapunovHilbert
end AnchoredLyapunov

/-! ### Deterministic sample-path Opial convergence on finite-dimensional Hilbert spaces -/

section OpialConvergence

/-- Every subset $S$ of a finite-dimensional real Hilbert space $H$ admits a countable subset
$D \subseteq S$ that is dense in $S$ ($S \subseteq \overline{D}$). -/
theorem exists_countable_dense_subset_of_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (S : Set H) :
    ∃ D : Set H, D.Countable ∧ D ⊆ S ∧ S ⊆ closure D := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D₀, hD₀_cnt.image _, Subtype.coe_image_subset S D₀, fun x hx ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hD₀_dense ⟨x, hx⟩) ε hε
  exact ⟨y.1, ⟨y, hy, rfl⟩, hdist⟩

private lemma tendsto_metricNorm_of_anchoredLyapunovE {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : H →L[ℝ] H} {lMin lMax ν αBar L : ℝ}
    (hM : IsMetricOperator M lMin lMax) (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Icc 0 αBar) {X xPrev : ℕ → H} {p : H}
    (hL : Tendsto (fun k ↦ anchoredLyapunovE M ν αBar α (X k) (xPrev k) p k) atTop (𝓝 L))
    (hStepZero : Tendsto (fun k ↦ metricNorm M (X k - xPrev k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ metricNorm M (X k - p)) atTop (𝓝 (Real.sqrt L)) := by
  set B := αBar / (1 - αBar); set K := 2 * αBar / (1 - αBar)
  set C_c := |K| * B + B ^ 2 + |anchoredStepEps ν αBar|
  have hrem_zero : Tendsto (fun k ↦ (K * inertialAnchorCoeff α k -
      inertialAnchorCoeff α k ^ 2 + anchoredStepEps ν αBar) *
      metricNorm M (X k - xPrev k) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using (hStepZero.pow 2).const_mul C_c)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (metricNorm M (X k - xPrev k)))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hb0 := inertialAnchorCoeff_nonneg hα k; have hbB := inertialAnchorCoeff_le hαBar hα k
    have hb_sq := pow_le_pow_left₀ hb0 hbB 2
    have hKb : |K * inertialAnchorCoeff α k| ≤ |K| * B := by
      rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left hbB (abs_nonneg K)
    have htri1 := abs_add_le (K * inertialAnchorCoeff α k - inertialAnchorCoeff α k ^ 2)
      (anchoredStepEps ν αBar)
    have htri2 := abs_sub_le (K * inertialAnchorCoeff α k) 0 (inertialAnchorCoeff α k ^ 2)
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg (inertialAnchorCoeff α k))] at htri2
    dsimp only [C_c]; linarith only [hb_sq, hKb, htri1, htri2]
  have hA_sq : Tendsto (fun k ↦
      metricNorm M (X k - p + inertialAnchorCoeff α k • (X k - xPrev k)) ^ 2) atTop (𝓝 L) := by
    have hsub := hL.sub hrem_zero; rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by rw [anchoredLyapunovE_def]; dsimp only; ring
  have hA := ((Real.continuous_sqrt.tendsto L).comp hA_sq).congr fun k ↦
    Real.sqrt_sq (metricNorm_nonneg M _)
  have hdiff_A : Tendsto (fun k ↦ metricNorm M (X k - p) -
      metricNorm M (X k - p + inertialAnchorCoeff α k • (X k - xPrev k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hStepZero.const_mul B)
    rw [Real.norm_eq_abs]
    have hb0 := inertialAnchorCoeff_nonneg hα k; have hbB := inertialAnchorCoeff_le hαBar hα k
    have h1 : metricNorm M (X k - p) ≤
        metricNorm M (X k - p + inertialAnchorCoeff α k • (X k - xPrev k)) +
          metricNorm M (inertialAnchorCoeff α k • (X k - xPrev k)) := by
      simpa [add_neg_cancel_right, metricNorm_neg] using
        metricNorm_add_le hM (X k - p + inertialAnchorCoeff α k • (X k - xPrev k))
          (-(inertialAnchorCoeff α k • (X k - xPrev k)))
    have h2 := metricNorm_add_le hM (X k - p) (inertialAnchorCoeff α k • (X k - xPrev k))
    have h3 : metricNorm M (inertialAnchorCoeff α k • (X k - xPrev k)) ≤
        B * metricNorm M (X k - xPrev k) := by
      rw [metricNorm_smul, abs_of_nonneg hb0]
      exact mul_le_mul_of_nonneg_right hbB (metricNorm_nonneg M _)
    rw [abs_le]; exact ⟨by linarith only [h2, h3], by linarith only [h1, h3]⟩
  have hsum := hA.add hdiff_A; rw [add_zero] at hsum; exact hsum.congr fun k ↦ by ring

/-- Deterministic sample-path Opial convergence theorem on a finite-dimensional real Hilbert space
$H$: if `anchoredLyapunovE` converges along every anchor $p \in D$ with $S \subseteq \overline{D}$,
$\|X_k - x_{\mathrm{prev},k}\|_M \to 0$, and $r(Z_k) \to 0$ for continuous $r$ vanishing precisely
on $S \ne \emptyset$, then $X_k \to x^*$ for some $x^* \in S$. -/
theorem tendsto_of_anchoredLyapunovE_convergent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax ν αBar : ℝ}
    (hM : IsMetricOperator M lMin lMax) {S D : Set H} (hS_ne : S.Nonempty)
    (hD_dense : S ⊆ closure D) (hαBar : αBar ∈ Ico 0 1) {α : ℕ → ℝ}
    (hα : ∀ k, α k ∈ Icc 0 αBar) {X xPrev Z : ℕ → H}
    (hZ : ∀ k, Z k = X k + α k • (X k - xPrev k)) {r : H → ℝ} (hr_cont : Continuous r)
    (hr_zero : ∀ z, r z = 0 ↔ z ∈ S)
    (hE : ∀ p ∈ D, ∃ L : ℝ,
      Tendsto (fun k ↦ anchoredLyapunovE M ν αBar α (X k) (xPrev k) p k) atTop (𝓝 L))
    (hStepZero : Tendsto (fun k ↦ metricNorm M (X k - xPrev k)) atTop (𝓝 0))
    (hrZero : Tendsto (fun k ↦ r (Z k)) atTop (𝓝 0)) :
    ∃ xStar ∈ S, Tendsto X atTop (𝓝 xStar) := by
  have hS_conv : ∀ p ∈ S, ∃ ℓ : ℝ, Tendsto (fun k ↦ metricNorm M (X k - p)) atTop (𝓝 ℓ) := by
    intro p hp; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hcont0 : Tendsto (metricNorm M) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_metricNorm M).tendsto 0
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhds_nhds.mp hcont0 (ε / 3) (by positivity)
    obtain ⟨q, hqD, hdist_pq⟩ := Metric.mem_closure_iff.mp (hD_dense hp) δ hδ
    have hqp_lt : metricNorm M (q - p) < ε / 3 := by
      have hb := hδ_bound (by rwa [dist_zero_right, ← dist_eq_norm, dist_comm])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (metricNorm_nonneg M _)] at hb
    obtain ⟨L_q, hL_q⟩ := hE q hqD
    have hℓ_q := tendsto_metricNorm_of_anchoredLyapunovE hM hαBar hα hL_q hStepZero
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hℓ_q.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have htri_pt : ∀ k, |metricNorm M (X k - p) - metricNorm M (X k - q)| ≤
        metricNorm M (q - p) := fun k ↦ by
      have h1 : metricNorm M (X k - p) ≤ metricNorm M (X k - q) + metricNorm M (q - p) := by
        simpa [sub_add_sub_cancel] using metricNorm_add_le hM (X k - q) (q - p)
      have h2 : metricNorm M (X k - q) ≤ metricNorm M (X k - p) + metricNorm M (q - p) := by
        have h := metricNorm_add_le hM (X k - p) (p - q)
        rwa [sub_add_sub_cancel, show p - q = -(q - p) by abel, metricNorm_neg] at h
      rw [abs_le]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
    have hmn := hN m hm n hn; rw [Real.dist_eq] at hmn ⊢
    linarith only [hqp_lt, hmn, htri_pt m, htri_pt n,
      abs_sub_le (metricNorm M (X m - p)) (metricNorm M (X m - q)) (metricNorm M (X n - p)),
      abs_sub_le (metricNorm M (X m - q)) (metricNorm M (X n - q)) (metricNorm M (X n - p)),
      abs_sub_comm (metricNorm M (X n - p)) (metricNorm M (X n - q))]
  obtain ⟨p₀, hp₀⟩ := hS_ne; obtain ⟨ℓ₀, hℓ₀⟩ := hS_conv p₀ hp₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hℓ₀ 1 zero_lt_one
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  let C₀ : ℝ := (|ℓ₀| + 1) + ∑ j ∈ Finset.range N₀, metricNorm M (X j - p₀)
  have hC₀ : ∀ k, metricNorm M (X k - p₀) ≤ C₀ := fun k ↦ by
    have hsum_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.range N₀) ↦
      metricNorm_nonneg M (X j - p₀)
    by_cases hk : N₀ ≤ k
    · have hd := hN₀ k hk; rw [Real.dist_eq] at hd
      have h1 := le_abs_self (metricNorm M (X k - p₀) - ℓ₀); have h2 := le_abs_self ℓ₀
      dsimp only [C₀]; linarith only [hd, h1, h2, hsum_nn]
    · have hle := Finset.single_le_sum (f := fun j ↦ metricNorm M (X j - p₀))
        (fun j _ ↦ metricNorm_nonneg M (X j - p₀)) (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))
      have habs := abs_nonneg ℓ₀; dsimp only [C₀]; linarith only [hle, habs]
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : H) (C₀ / Real.sqrt lMin + ‖p₀‖)).tendsto_subseq (x := X) fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := (le_div_iff₀' hsp).mpr
        ((sqrt_lower_mul_norm_le_metricNorm hM (X k - p₀)).trans (hC₀ k))
      have h2 : ‖X k‖ ≤ ‖X k - p₀‖ + ‖p₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (X k - p₀) p₀
      exact h2.trans (add_le_add_left h1 ‖p₀‖)
  have hstep_norm : Tendsto (fun k ↦ ‖X k - xPrev k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hM (X k - xPrev k)))
      (by simpa using hStepZero.div_const (Real.sqrt lMin))
  have hZX_zero : Tendsto (fun k ↦ Z k - X k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using hstep_norm.const_mul αBar))
    rw [hZ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα k).1]
    exact mul_le_mul_of_nonneg_right (hα k).2 (norm_nonneg _)
  have hZ_sub : Tendsto (fun n ↦ Z (φ n)) atTop (𝓝 xStar) := by
    have h := (hZX_zero.comp hφ_mono.tendsto_atTop).add hφ_tendsto; rw [zero_add] at h
    exact h.congr fun n ↦ by dsimp only [Function.comp_def]; abel
  have hxStar_mem : xStar ∈ S := (hr_zero xStar).mp
    (tendsto_nhds_unique ((hr_cont.tendsto xStar).comp hZ_sub)
      (hrZero.comp hφ_mono.tendsto_atTop))
  obtain ⟨ℓStar, hℓStar⟩ := hS_conv xStar hxStar_mem
  have hℓStar_sub : Tendsto (fun n ↦ metricNorm M (X (φ n) - xStar)) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun n ↦ X (φ n) - xStar) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hφ_tendsto.sub_const xStar
    simpa [Function.comp_def] using ((continuous_metricNorm M).tendsto 0).comp hsub0
  rw [tendsto_nhds_unique (hℓStar.comp hφ_mono.tendsto_atTop) hℓStar_sub] at hℓStar
  exact ⟨xStar, hxStar_mem, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hM (X k - xStar)))
      (by simpa using hℓStar.div_const (Real.sqrt lMin))⟩

/-- Specialization of `tendsto_of_anchoredLyapunovE_convergent` to `PrimalDualSpace d m`, yielding
simultaneous convergence of $X_k \to x^* \in \mathrm{zer}(\mathcal{A})$ and $\Pi_{\mathbf{u}}(X_k)
\to \Pi_{\mathbf{u}}(x^*)$. -/
theorem tendsto_primalDual_of_anchoredLyapunovE_convergent {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    {lMin lMax ν αBar : ℝ} (hM : IsMetricOperator (precondOp d m s) lMin lMax)
    {D : Set (PrimalDualSpace d m)} (hS_ne : (zeroSet (distributedInclusionOp G W)).Nonempty)
    (hD_dense : zeroSet (distributedInclusionOp G W) ⊆ closure D) (hαBar : αBar ∈ Ico 0 1)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Icc 0 αBar) {X xPrev Z : ℕ → PrimalDualSpace d m}
    (hZ : ∀ k, Z k = X k + α k • (X k - xPrev k)) (hr_cont : Continuous (metricResidualPsi G W s))
    (hr_zero : ∀ z, metricResidualPsi G W s z = 0 ↔ z ∈ zeroSet (distributedInclusionOp G W))
    (hE : ∀ p ∈ D, ∃ L : ℝ,
      Tendsto (fun k ↦ anchoredLyapunovE (precondOp d m s) ν αBar α (X k) (xPrev k) p k)
        atTop (𝓝 L))
    (hStepZero : Tendsto (fun k ↦ metricNorm (precondOp d m s) (X k - xPrev k)) atTop (𝓝 0))
    (hrZero : Tendsto (fun k ↦ metricResidualPsi G W s (Z k)) atTop (𝓝 0)) :
    ∃ xStar ∈ zeroSet (distributedInclusionOp G W), Tendsto X atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ primalProj d m (X k)) atTop (𝓝 (primalProj d m xStar)) := by
  obtain ⟨xStar, hxStar, hX⟩ := tendsto_of_anchoredLyapunovE_convergent hM hS_ne hD_dense hαBar
    hα hZ hr_cont hr_zero hE hStepZero hrZero
  exact ⟨xStar, hxStar, hX, ((primalProj d m).continuous.tendsto xStar).comp hX⟩

end OpialConvergence

end Papers.arxiv_2103_13115
