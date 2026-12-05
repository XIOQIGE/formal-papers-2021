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

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2103_13115.InertialLyapunov
public import Papers.arxiv_2103_13115.OperatorSplitting
public import Papers.arxiv_2103_13115.PreconditionedMetric

/-!
# Preconditioned Forward Lipschitz Continuity, Robbins–Siegmund, and Fundamental Recursion

Formalizes the $\ell_{V,\Psi}$-Lipschitz continuity of the distributed forward operator $V$ in the
$\Psi$-induced metric, Lemma 3 (Robbins–Siegmund almost-supermartingale
convergence), Lemma 4 (inexact warped-resolvent residual bound), the stochastic
perturbation increments $\Delta M_k$ and $\Delta N_k(p)$, and Lemma 5 (Fundamental Recursion,
including Eq. (22), Eq. (23), the pre-Young anchor inequality, and the full inertial
fundamental recursion) for Sections III, V.A, and V.B of Shisheng Cui, Barbara Franci, Sergio
Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A relaxed-inertial forward-backward-forward
algorithm for Stochastic Generalized Nash equilibrium seeking"* (`arXiv:2103.13115v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.precondLipschitzConst_nonneg`,
  `Papers.arxiv_2103_13115.metricNorm_invPrecondOp_distributedForwardOp_le`.
- `Papers.arxiv_2103_13115.robbins_siegmund`,
  `Papers.arxiv_2103_13115.neg_metricNorm_sub_warpedResolvent_sq_le`.
- `Papers.arxiv_2103_13115.fundamentalDeltaM`,
  `Papers.arxiv_2103_13115.fundamentalDeltaM_nonneg`,
  `Papers.arxiv_2103_13115.fundamentalDeltaM_le_norm_sq`,
  `Papers.arxiv_2103_13115.fundamentalDeltaN`.
- `Papers.arxiv_2103_13115.metricNorm_y_sub_r_sq_le`,
  `Papers.arxiv_2103_13115.metricNorm_r_sub_zero_sq_le`,
  `Papers.arxiv_2103_13115.fundamental_recursion_anchor`,
  `Papers.arxiv_2103_13115.fundamental_recursion`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Section III (line 821): `precondLipschitzConst_nonneg`,
  `metricNorm_invPrecondOp_distributedForwardOp_le`.
- Lemma 3 (Section V.A, lines 1025–1031): `robbins_siegmund`.
- Lemma 4 (Eq. (19), Section V.A, lines 1033–1056):
  `neg_metricNorm_sub_warpedResolvent_sq_le`.
- Section V.B (Eq. (20), Eq. (21), Eq. (22),
  Eq. (23), and Lemma 5, lines 1089–1229):
  `fundamentalDeltaM`, `fundamentalDeltaN`, `metricNorm_y_sub_r_sq_le`,
  `metricNorm_r_sub_zero_sq_le`, `fundamental_recursion_anchor`, `fundamental_recursion`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter MeasureTheory MonotoneOperator Set
open scoped InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### $\ell_{V,\Psi}$-Lipschitz continuity of $V$ in the $\Psi$-induced metric -/

section PrecondForwardLipschitz
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Nonnegativity $0 \le \ell_{V,\Psi}$ of `precondLipschitzConst G W ℓ s` for positive step sizes
and `N ≠ 0`. -/
theorem precondLipschitzConst_nonneg [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} (hs : s.IsPositive) :
    0 ≤ precondLipschitzConst G W ℓ s := by
  rw [precondLipschitzConst_def]
  exact div_nonneg (forwardLipschitzConst G W ℓ).coe_nonneg (AgentStepSizes.minEigenvalue_pos hs).le

/-- Preconditioned Lipschitz bound $\|V(x) - V(y)\|_{\Psi^{-1}} \le \ell_{V,\Psi} \|x - y\|_\Psi$
for `distributedForwardOp G W` under Standing Assumption 4 and positive step sizes. -/
theorem metricNorm_invPrecondOp_distributedForwardOp_le [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N}
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) (x y : PrimalDualSpace d m) :
    MonotoneOperator.metricNorm (invPrecondOp d m s)
        (distributedForwardOp G W x - distributedForwardOp G W y) ≤
      precondLipschitzConst G W ℓ s * MonotoneOperator.metricNorm (precondOp d m s) (x - y) := by
  rw [precondLipschitzConst_def]
  exact metricNorm_invPrecondOp_le_div_minEigenvalue_of_lipschitzWith hs
    (lipschitzWith_distributedForwardOp h4) x y

end PrecondForwardLipschitz

/-! ### Robbins–Siegmund almost-supermartingale convergence -/

section RobbinsSiegmundLemma

/-- **Robbins–Siegmund convergence**: on a filtered probability space $(\Omega, \mathcal{F},
(\mathcal{F}_k)_{k \in \mathbb{N}}, P)$, if $(\alpha_k)$, $(\theta_k)$, $(\eta_k)$, and $(\chi_k)$
are strongly adapted $P$-almost surely nonnegative processes with each $\alpha_k$ $P$-integrable,
$\sum_k \eta_k < \infty$ $P$-a.s., $\sum_k \chi_k < \infty$ $P$-a.s., and
$P[\alpha_{k+1} \mid \mathcal{F}_k] + \theta_k \le (1 + \chi_k) \alpha_k + \eta_k$ $P$-a.s. for
every $k \in \mathbb{N}$, then $\sum_k \theta_k < \infty$ $P$-a.s. and $(\alpha_k)$ converges
$P$-a.s. to a finite nonnegative random limit. -/
theorem robbins_siegmund {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {α θ η χ : ℕ → Ω → ℝ}
    (hα_adp : MeasureTheory.StronglyAdapted ℱ α) (hθ_adp : MeasureTheory.StronglyAdapted ℱ θ)
    (hη_adp : MeasureTheory.StronglyAdapted ℱ η) (hχ_adp : MeasureTheory.StronglyAdapted ℱ χ)
    (hα_int : ∀ k, MeasureTheory.Integrable (α k) P) (hα_nn : ∀ k, 0 ≤ᵐ[P] α k)
    (hθ_nn : ∀ k, 0 ≤ᵐ[P] θ k) (hη_nn : ∀ k, 0 ≤ᵐ[P] η k) (hχ_nn : ∀ k, 0 ≤ᵐ[P] χ k)
    (hη_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ η k ω)) (hχ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω))
    (hrec : ∀ k, (fun ω ↦ P[α (k + 1) | ℱ k] ω + θ k ω) ≤ᵐ[P]
      fun ω ↦ (1 + χ k ω) * α k ω + η k ω) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ θ k ω)) ∧
      ∀ᵐ ω ∂P, ∃ aInf ≥ 0, Filter.Tendsto (fun k ↦ α k ω) Filter.atTop (nhds aInf) := by
  refine (MeasureTheory.isAlmostSupermartingale_iff.mpr
    ⟨hα_adp, hχ_adp, hθ_adp, hη_adp, hα_int, hα_nn, hχ_nn, hθ_nn, hη_nn, fun k ↦ ?_⟩
      |>.ae_summable_and_exists_tendsto hχ_sum hη_sum)
  filter_upwards [hrec k] with ω hω; linarith

end RobbinsSiegmundLemma

/-! ### Inexact warped-resolvent residual bound -/

section WarpedResolventResidualBound
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Pointwise warped-resolvent residual bound: for $y = \mathrm{J}_{\Psi^{-1} T}(z - \Psi^{-1} a)$
and forward perturbation $u_{\mathrm{err}} = a - V(z)$ under Standing Assumption 1 and positive step
sizes, $-\|z - y\|_\Psi^2 \le \|u_{\mathrm{err}}\|_{\Psi^{-1}}^2 - \frac{1}{2} r_\Psi(z)^2$. -/
theorem neg_metricNorm_sub_warpedResolvent_sq_le {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z aVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let uErr := aVal - distributedForwardOp G W z;
    -MonotoneOperator.metricNorm (precondOp d m s) (z - y) ^ 2 ≤
      MonotoneOperator.metricNorm (invPrecondOp d m s) uErr ^ 2 -
        (1 / 2) * metricResidualPsi G W s z ^ 2 := by
  intro y uErr; obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_precondOp (d := d) (m := m) hs
  let w := warpedResolvent G s (z - invPrecondOp d m s (distributedForwardOp G W z))
  have htri : metricNorm (precondOp d m s) (z - w) ≤
      metricNorm (precondOp d m s) (z - y) + metricNorm (precondOp d m s) (y - w) := by
    simpa only [sub_add_sub_cancel] using metricNorm_add_le hM (z - y) (y - w)
  have hhalf : (1 / 2) * metricResidualPsi G W s z ^ 2 ≤
      metricNorm (precondOp d m s) (z - y) ^ 2 + metricNorm (precondOp d m s) (y - w) ^ 2 := by
    rw [metricResidualPsi_def]; change (1 / 2) * metricNorm (precondOp d m s) (z - w) ^ 2 ≤ _
    nlinarith [pow_le_pow_left₀ (metricNorm_nonneg (precondOp d m s) (z - w)) htri 2,
      sq_nonneg (metricNorm (precondOp d m s) (z - y) - metricNorm (precondOp d m s) (y - w))]
  have hnonexp : metricNorm (precondOp d m s) (y - w) ≤ metricNorm (invPrecondOp d m s) uErr := by
    calc metricNorm (precondOp d m s) (y - w)
        ≤ metricNorm (precondOp d m s) ((z - invPrecondOp d m s aVal) -
            (z - invPrecondOp d m s (distributedForwardOp G W z))) :=
          metricNorm_warpedResolvent_sub_le h1 hs _ _
      _ = metricNorm (precondOp d m s) (-invPrecondOp d m s uErr) := by
          congr 1; simp only [uErr, map_sub]; abel
      _ = metricNorm (invPrecondOp d m s) uErr := by
          rw [metricNorm_neg, metricNorm_precondOp_invPrecondOp hs]
  linarith [pow_le_pow_left₀ (metricNorm_nonneg (precondOp d m s) (y - w)) hnonexp 2]

end WarpedResolventResidualBound

/-! ### Perturbation increments and the fundamental recursion -/

section FundamentalRecursionLemma
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Quadratic stochastic-error increment $\Delta M = \frac{(3 - \nu)\rho}{1 + \ell_{V,\Psi}}
\|w_{\mathrm{err}} - u_{\mathrm{err}}\|_{\Psi^{-1}}^2 + \nu \rho
\|u_{\mathrm{err}}\|_{\Psi^{-1}}^2$ in the $\Psi^{-1}$-weighted metric. -/
noncomputable def fundamentalDeltaM (s : AgentStepSizes N) (ν ℓVPsi ρ : ℝ)
    (uErr wErr : PrimalDualSpace d m) : ℝ :=
  (3 - ν) * ρ / (1 + ℓVPsi) * MonotoneOperator.metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 +
    ν * ρ * MonotoneOperator.metricNorm (invPrecondOp d m s) uErr ^ 2

/-- Definitional unfolding of `fundamentalDeltaM`. -/
theorem fundamentalDeltaM_def (s : AgentStepSizes N) (ν ℓVPsi ρ : ℝ)
    (uErr wErr : PrimalDualSpace d m) :
    fundamentalDeltaM s ν ℓVPsi ρ uErr wErr =
      (3 - ν) * ρ / (1 + ℓVPsi) *
          MonotoneOperator.metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 +
        ν * ρ * MonotoneOperator.metricNorm (invPrecondOp d m s) uErr ^ 2 := by rfl

@[simp, grind =]
theorem fundamentalDeltaM_zero (s : AgentStepSizes N) (ν ℓVPsi ρ : ℝ) :
    fundamentalDeltaM s ν ℓVPsi ρ (0 : PrimalDualSpace d m) 0 = 0 := by simp [fundamentalDeltaM_def]

/-- Nonnegativity of `fundamentalDeltaM` for $\nu \in [0, 3]$, $\ell_{V,\Psi} \ge 0$, and
$\rho \ge 0$. -/
theorem fundamentalDeltaM_nonneg (s : AgentStepSizes N) {ν ℓVPsi ρ : ℝ}
    (hν0 : 0 ≤ ν) (hν3 : ν ≤ 3) (hℓ : 0 ≤ ℓVPsi) (hρ : 0 ≤ ρ) (uErr wErr : PrimalDualSpace d m) :
    0 ≤ fundamentalDeltaM s ν ℓVPsi ρ uErr wErr := by
  rw [fundamentalDeltaM_def]; have : 0 ≤ 3 - ν := sub_nonneg.mpr hν3
  have : 0 < 1 + ℓVPsi := by linarith
  positivity

/-- Euclidean norm majorization of `fundamentalDeltaM` via $\lambda_{\min}(\Psi)^{-1}$. -/
theorem fundamentalDeltaM_le_norm_sq [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive)
    {ν ℓVPsi ρ : ℝ} (hν0 : 0 ≤ ν) (hν3 : ν ≤ 3) (hℓ : 0 ≤ ℓVPsi) (hρ : 0 ≤ ρ)
    (uErr wErr : PrimalDualSpace d m) :
    fundamentalDeltaM s ν ℓVPsi ρ uErr wErr ≤
      (s.minEigenvalue)⁻¹ * ((2 * (3 - ν) * ρ / (1 + ℓVPsi) + ν * ρ) * ‖uErr‖ ^ 2 +
        (2 * (3 - ν) * ρ / (1 + ℓVPsi)) * ‖wErr‖ ^ 2) := by
  rw [fundamentalDeltaM_def]
  have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  have h3ν : 0 ≤ 3 - ν := sub_nonneg.mpr hν3; have h1ℓ : 0 < 1 + ℓVPsi := by linarith
  have hc1 : 0 ≤ (3 - ν) * ρ / (1 + ℓVPsi) := by positivity
  have hu : metricNorm (invPrecondOp d m s) uErr ^ 2 ≤ (s.minEigenvalue)⁻¹ * ‖uErr‖ ^ 2 := by
    rw [metricNorm_sq hMinv]; exact hMinv.le_upper uErr
  have hdiff_norm : ‖wErr - uErr‖ ^ 2 ≤ 2 * ‖uErr‖ ^ 2 + 2 * ‖wErr‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (wErr - uErr)) (norm_sub_le wErr uErr) 2,
      sq_nonneg (‖wErr‖ - ‖uErr‖)]
  have hdiff : metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 ≤
      (s.minEigenvalue)⁻¹ * (2 * ‖uErr‖ ^ 2 + 2 * ‖wErr‖ ^ 2) := by
    rw [metricNorm_sq hMinv]; exact (hMinv.le_upper (wErr - uErr)).trans
      (mul_le_mul_of_nonneg_left hdiff_norm
        (inv_nonneg.mpr (AgentStepSizes.minEigenvalue_pos hs).le))
  linarith [mul_le_mul_of_nonneg_left hdiff hc1, mul_le_mul_of_nonneg_left hu (mul_nonneg hν0 hρ),
    show (3 - ν) * ρ / (1 + ℓVPsi) * ((s.minEigenvalue)⁻¹ * (2 * ‖uErr‖ ^ 2 + 2 * ‖wErr‖ ^ 2)) +
      ν * ρ * ((s.minEigenvalue)⁻¹ * ‖uErr‖ ^ 2) =
      (s.minEigenvalue)⁻¹ * ((2 * (3 - ν) * ρ / (1 + ℓVPsi) + ν * ρ) * ‖uErr‖ ^ 2 +
        (2 * (3 - ν) * ρ / (1 + ℓVPsi)) * ‖wErr‖ ^ 2) by ring]

/-- Martingale-difference inner-product increment
$\Delta N(p) = 2 \rho \langle w_{\mathrm{err}}, p - y \rangle$. -/
noncomputable def fundamentalDeltaN (ρ : ℝ) (wErr y p : PrimalDualSpace d m) : ℝ :=
  2 * ρ * ⟪wErr, p - y⟫_ℝ

/-- Definitional unfolding of `fundamentalDeltaN`. -/
theorem fundamentalDeltaN_def (ρ : ℝ) (wErr y p : PrimalDualSpace d m) :
    fundamentalDeltaN ρ wErr y p = 2 * ρ * ⟪wErr, p - y⟫_ℝ := by rfl

@[simp, grind =]
theorem fundamentalDeltaN_zero_left (ρ : ℝ) (y p : PrimalDualSpace d m) :
    fundamentalDeltaN ρ (0 : PrimalDualSpace d m) y p = 0 := by simp [fundamentalDeltaN_def]

private lemma metricNorm_three_point_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) (z y r p : H) :
    metricNorm M (z - p) ^ 2 = metricNorm M (z - y) ^ 2 - metricNorm M (y - r) ^ 2 +
      metricNorm M (r - p) ^ 2 + 2 * ⟪z - r, M (y - p)⟫_ℝ := by
  rw [show z - p = ((z - y) + (y - r)) + (r - p) by abel,
    show z - r = (z - y) + (y - r) by abel, show y - p = (y - r) + (r - p) by abel]
  simp only [metricNorm_sq hM, map_add, inner_add_left, inner_add_right,
    hM.inner_comm (y - r) (z - y), hM.inner_comm (r - p) (z - y), hM.inner_comm (r - p) (y - r)]
  ring

private lemma metricNorm_invPrecondOp_sub_forward_le [NeZero N] {G : CoupledCompositeGame N d m}
    (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0} {s : AgentStepSizes N}
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) (z aVal bVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    metricNorm (invPrecondOp d m s) (bVal - aVal) ≤
      precondLipschitzConst G W ℓ s * metricNorm (precondOp d m s) (z - y) +
        metricNorm (invPrecondOp d m s)
          ((bVal - distributedForwardOp G W y) - (aVal - distributedForwardOp G W z)) := by
  intro y; have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  rw [show bVal - aVal = (distributedForwardOp G W y - distributedForwardOp G W z) +
    ((bVal - distributedForwardOp G W y) - (aVal - distributedForwardOp G W z)) by abel]
  refine (metricNorm_add_le hMinv _ _).trans (add_le_add ?_ le_rfl)
  simpa only [show y - z = -(z - y) by abel, metricNorm_neg] using
    metricNorm_invPrecondOp_distributedForwardOp_le h4 hs y z

/-- Forward-correction step bound $\|y - r\|_\Psi^2 \le 2 \ell_{V,\Psi}^2 \|z - y\|_\Psi^2 +
2 \|w_{\mathrm{err}} - u_{\mathrm{err}}\|_{\Psi^{-1}}^2$ under Standing Assumption 4 and positive
step sizes. -/
theorem metricNorm_y_sub_r_sq_le [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N}
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) (z aVal bVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal);
    let uErr := aVal - distributedForwardOp G W z; let wErr := bVal - distributedForwardOp G W y;
    let ℓVPsi := precondLipschitzConst G W ℓ s;
    MonotoneOperator.metricNorm (precondOp d m s) (y - r) ^ 2 ≤
      2 * ℓVPsi ^ 2 * MonotoneOperator.metricNorm (precondOp d m s) (z - y) ^ 2 +
        2 * MonotoneOperator.metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 := by
  intro y r uErr wErr ℓVPsi
  have hyr : metricNorm (precondOp d m s) (y - r) =
      metricNorm (invPrecondOp d m s) (bVal - aVal) := by
    rw [show y - r = invPrecondOp d m s (bVal - aVal) by
      dsimp only [r]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← map_neg, neg_sub],
      metricNorm_precondOp_invPrecondOp hs]
  have hle := metricNorm_invPrecondOp_sub_forward_le W h4 hs z aVal bVal; dsimp only at hle
  rw [hyr]
  nlinarith [pow_le_pow_left₀ (metricNorm_nonneg (invPrecondOp d m s) (bVal - aVal)) hle 2,
    sq_nonneg (ℓVPsi * metricNorm (precondOp d m s) (z - y) -
      metricNorm (invPrecondOp d m s) (wErr - uErr))]

private lemma inner_z_sub_r_precondOp_ge [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} {p : PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (hs : s.IsPositive) (hp : p ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W))
    (z aVal bVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal);
    -⟪bVal - distributedForwardOp G W y, p - y⟫_ℝ ≤ ⟪z - r, precondOp d m s (y - p)⟫_ℝ := by
  intro y r; have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hT_mono : 0 ≤ ⟪y - p, precondOp d m s ((z - invPrecondOp d m s aVal) - y) -
      (-distributedForwardOp G W p)⟫_ℝ :=
    isSetMonotone_distributedSubdiffOp G (warpedResolvent_mem h1 hs (z - invPrecondOp d m s aVal))
      (mem_zeroSet_distributedInclusionOp_iff.mp hp)
  have hV_mono := isMonotoneOperator_distributedForwardOp h4 h5 y p
  have hdecomp : precondOp d m s (z - r) =
      (precondOp d m s ((z - invPrecondOp d m s aVal) - y) - (-distributedForwardOp G W p)) +
        (distributedForwardOp G W y - distributedForwardOp G W p) +
        (bVal - distributedForwardOp G W y) := by
    have hl : precondOp d m s (z - r) = precondOp d m s (z - y) - (aVal - bVal) := by
      rw [show z - r = (z - y) - invPrecondOp d m s (aVal - bVal) by dsimp only [r]; abel,
        map_sub, precondOp_invPrecondOp hs]
    have hr : precondOp d m s ((z - invPrecondOp d m s aVal) - y) =
        precondOp d m s (z - y) - aVal := by
      rw [show (z - invPrecondOp d m s aVal) - y = (z - y) - invPrecondOp d m s aVal by abel,
        map_sub, precondOp_invPrecondOp hs]
    rw [hl, hr]; abel
  rw [← hM.inner_symm (z - r) (y - p), real_inner_comm (y - p) (precondOp d m s (z - r)), hdecomp,
    inner_add_right, inner_add_right]
  linarith [real_inner_comm (y - p) (distributedForwardOp G W y - distributedForwardOp G W p),
    show ⟪y - p, bVal - distributedForwardOp G W y⟫_ℝ =
      -⟪bVal - distributedForwardOp G W y, p - y⟫_ℝ by
      rw [real_inner_comm, show y - p = -(p - y) by abel, inner_neg_right]]

/-- Forward-backward-forward extragradient anchor bound: for any $p \in \mathrm{zer}(V + T)$,
$y = \mathrm{J}_{\Psi^{-1} T}(z - \Psi^{-1} a)$, and $r = y + \Psi^{-1}(a - b)$,
$\|r - p\|_\Psi^2 \le \|z - p\|_\Psi^2 + 2 \|w_{\mathrm{err}} - u_{\mathrm{err}}\|_{\Psi^{-1}}^2
- (1 - 2 \ell_{V,\Psi}^2) \|z - y\|_\Psi^2 + 2 \langle w_{\mathrm{err}}, p - y \rangle$. -/
theorem metricNorm_r_sub_zero_sq_le [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} {p : PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (hs : s.IsPositive) (hp : p ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W))
    (z aVal bVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal);
    let uErr := aVal - distributedForwardOp G W z; let wErr := bVal - distributedForwardOp G W y;
    let ℓVPsi := precondLipschitzConst G W ℓ s;
    MonotoneOperator.metricNorm (precondOp d m s) (r - p) ^ 2 ≤
      MonotoneOperator.metricNorm (precondOp d m s) (z - p) ^ 2 +
        2 * MonotoneOperator.metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 -
        (1 - 2 * ℓVPsi ^ 2) * MonotoneOperator.metricNorm (precondOp d m s) (z - y) ^ 2 +
        2 * ⟪wErr, p - y⟫_ℝ := by
  intro y r uErr wErr ℓVPsi
  have h3pt := metricNorm_three_point_sq (isMetricOperator_precondOp (d := d) (m := m) hs) z y r p
  have hyr := metricNorm_y_sub_r_sq_le (W := W) h4 hs z aVal bVal
  have hinn := inner_z_sub_r_precondOp_ge h1 h4 h5 hs hp z aVal bVal
  dsimp only at hyr hinn; linarith

private lemma metricNorm_xNext_sub_z_sq_le_two_rho_sq [NeZero N] {G : CoupledCompositeGame N d m}
    (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0} {s : AgentStepSizes N} (ρ : ℝ)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) (z aVal bVal : PrimalDualSpace d m) :
    let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal); let xNext := (1 - ρ) • z + ρ • r;
    let ℓVPsi := precondLipschitzConst G W ℓ s;
    metricNorm (precondOp d m s) (xNext - z) ^ 2 ≤
      2 * ρ ^ 2 * ((1 + ℓVPsi) ^ 2 * metricNorm (precondOp d m s) (z - y) ^ 2 +
        metricNorm (invPrecondOp d m s)
          ((bVal - distributedForwardOp G W y) - (aVal - distributedForwardOp G W z)) ^ 2) := by
  intro y r xNext ℓVPsi; have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hle := metricNorm_invPrecondOp_sub_forward_le W h4 hs z aVal bVal; dsimp only at hle
  have hrz_bound : metricNorm (precondOp d m s) (r - z) ≤
      (1 + ℓVPsi) * metricNorm (precondOp d m s) (z - y) + metricNorm (invPrecondOp d m s)
        ((bVal - distributedForwardOp G W y) - (aVal - distributedForwardOp G W z)) := by
    calc metricNorm (precondOp d m s) (r - z)
        ≤ metricNorm (precondOp d m s) (-(z - y)) +
            metricNorm (precondOp d m s) (invPrecondOp d m s (aVal - bVal)) := by
          rw [show r - z = -(z - y) + invPrecondOp d m s (aVal - bVal) by dsimp only [r]; abel]
          exact metricNorm_add_le hM _ _
      _ = metricNorm (precondOp d m s) (z - y) + metricNorm (invPrecondOp d m s) (bVal - aVal) := by
          rw [metricNorm_neg, metricNorm_precondOp_invPrecondOp hs,
            show aVal - bVal = -(bVal - aVal) by abel, metricNorm_neg]
      _ ≤ _ := by linarith
  have hrz_sq := pow_le_pow_left₀ (metricNorm_nonneg (precondOp d m s) (r - z)) hrz_bound 2
  rw [show xNext - z = ρ • (r - z) by dsimp only [xNext]; rw [sub_smul, one_smul, smul_sub]; abel,
    metricNorm_smul, mul_pow, sq_abs]
  nlinarith [sq_nonneg ρ, mul_le_mul_of_nonneg_left hrz_sq (sq_nonneg ρ),
    mul_nonneg (sq_nonneg ρ) (sq_nonneg ((1 + ℓVPsi) * metricNorm (precondOp d m s) (z - y) -
      metricNorm (invPrecondOp d m s)
        ((bVal - distributedForwardOp G W y) - (aVal - distributedForwardOp G W z))))]

/-- **Pre-Young Anchor Inequality**: for any $p \in \mathrm{zer}(V + T)$, $\nu \ge 0$ with
$2 \ell_{V,\Psi} \le 1 - \nu$, and $\rho > 0$, the relaxed-inertial update $x_{\mathrm{next}} =
(1 - \rho) z + \rho r$ from $z = x + \alpha (x - x_{\mathrm{prev}})$ satisfies
$\|x_{\mathrm{next}} - p\|_\Psi^2 \le \|z - p\|_\Psi^2 -
\bigl(\frac{3 - \nu}{2 \rho (1 + \ell_{V,\Psi})} - 1\bigr) \|x_{\mathrm{next}} - z\|_\Psi^2 -
\frac{\nu \rho}{2} r_\Psi(z)^2 + (\Delta M + \Delta N(p))$. -/
theorem fundamental_recursion_anchor [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} {p : PrimalDualSpace d m}
    {ν ρ : ℝ} (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) (hs : s.IsPositive)
    (hp : p ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W)) (hν0 : 0 ≤ ν)
    (hStepBound : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν) (hρ : 0 < ρ)
    (x xPrev aVal bVal : PrimalDualSpace d m) (α : ℝ) :
    let z := x + α • (x - xPrev); let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal); let xNext := (1 - ρ) • z + ρ • r;
    let uErr := aVal - distributedForwardOp G W z; let wErr := bVal - distributedForwardOp G W y;
    let ℓVPsi := precondLipschitzConst G W ℓ s;
    MonotoneOperator.metricNorm (precondOp d m s) (xNext - p) ^ 2 ≤
      MonotoneOperator.metricNorm (precondOp d m s) (z - p) ^ 2 -
        ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) *
          MonotoneOperator.metricNorm (precondOp d m s) (xNext - z) ^ 2 -
        (ν * ρ / 2) * metricResidualPsi G W s z ^ 2 +
        (fundamentalDeltaM s ν ℓVPsi ρ uErr wErr + fundamentalDeltaN ρ wErr y p) := by
  intro z y r xNext uErr wErr ℓVPsi; have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs; have h1ℓ : 0 < 1 + ℓVPsi := by linarith
  have hgap : 0 ≤ 1 - ν - 2 * ℓVPsi := by dsimp only [ℓVPsi]; linarith [hStepBound]
  have haff : metricNorm (precondOp d m s) (xNext - p) ^ 2 =
      (1 - ρ) * metricNorm (precondOp d m s) (z - p) ^ 2 +
        ρ * metricNorm (precondOp d m s) (r - p) ^ 2 -
        ((1 - ρ) / ρ) * metricNorm (precondOp d m s) (xNext - z) ^ 2 := by
    rw [show xNext - p = (1 - ρ) • (z - p) + ρ • (r - p) by
        dsimp only [xNext]; simp only [smul_sub, sub_smul, one_smul]; abel,
      metricNorm_affine_comb_sq hM (z - p) (r - p) (by ring),
      show metricNorm (precondOp d m s) (xNext - z) ^ 2 =
        ρ ^ 2 * metricNorm (precondOp d m s) ((z - p) - (r - p)) ^ 2 by
        rw [show xNext - z = -(ρ • ((z - p) - (r - p))) by
          dsimp only [xNext]; simp only [smul_sub, sub_smul, one_smul]; abel,
          metricNorm_neg, metricNorm_smul, mul_pow, sq_abs]]
    field_simp [hρ.ne']
  have hRk : ρ * metricNorm (precondOp d m s) (r - p) ^ 2 ≤
      ρ * (metricNorm (precondOp d m s) (z - p) ^ 2 +
        2 * metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 -
        (1 - 2 * ℓVPsi ^ 2) * metricNorm (precondOp d m s) (z - y) ^ 2 + 2 * ⟪wErr, p - y⟫_ℝ) :=
    mul_le_mul_of_nonneg_left (metricNorm_r_sub_zero_sq_le h1 h4 h5 hs hp z aVal bVal) hρ.le
  have hYZG : ν * ρ * (-metricNorm (precondOp d m s) (z - y) ^ 2) ≤
      ν * ρ * (metricNorm (invPrecondOp d m s) uErr ^ 2 -
        (1 / 2) * metricResidualPsi G W s z ^ 2) :=
    mul_le_mul_of_nonneg_left
      (neg_metricNorm_sub_warpedResolvent_sq_le (W := W) h1 hs z aVal) (mul_nonneg hν0 hρ.le)
  have hstep_raw : metricNorm (precondOp d m s) (xNext - z) ^ 2 ≤
      2 * ρ ^ 2 * ((1 + ℓVPsi) ^ 2 * metricNorm (precondOp d m s) (z - y) ^ 2 +
        metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2) :=
    metricNorm_xNext_sub_z_sq_le_two_rho_sq W ρ h4 hs z aVal bVal
  have hstep_scaled := mul_le_mul_of_nonneg_left hstep_raw
    (show 0 ≤ (1 - ν - 2 * ℓVPsi) / (2 * ρ * (1 + ℓVPsi)) by positivity)
  rw [show ((1 - ν - 2 * ℓVPsi) / (2 * ρ * (1 + ℓVPsi))) *
      (2 * ρ ^ 2 * ((1 + ℓVPsi) ^ 2 * metricNorm (precondOp d m s) (z - y) ^ 2 +
        metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2)) =
      ρ * (1 - ν - 2 * ℓVPsi) * (1 + ℓVPsi) * metricNorm (precondOp d m s) (z - y) ^ 2 +
        (ρ * (1 - ν - 2 * ℓVPsi) / (1 + ℓVPsi)) *
          metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 by
    field_simp [hρ.ne', h1ℓ.ne']] at hstep_scaled
  have hquad_cmp : ρ * (1 - ν - 2 * ℓVPsi) * (1 + ℓVPsi) *
      metricNorm (precondOp d m s) (z - y) ^ 2 ≤
      ρ * (1 - ν - 2 * ℓVPsi ^ 2) * metricNorm (precondOp d m s) (z - y) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (show 0 ≤ 1 + ν by linarith) hℓ])
      (sq_nonneg _)
  have hcoeff_xz : ((1 - ρ) / ρ) * metricNorm (precondOp d m s) (xNext - z) ^ 2 +
      ((1 - ν - 2 * ℓVPsi) / (2 * ρ * (1 + ℓVPsi))) * metricNorm (precondOp d m s) (xNext - z) ^ 2 =
      ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) * metricNorm (precondOp d m s) (xNext - z) ^ 2 := by
    field_simp [hρ.ne', h1ℓ.ne']; ring
  have hcoeff_err : 2 * ρ * metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 +
      (ρ * (1 - ν - 2 * ℓVPsi) / (1 + ℓVPsi)) * metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 =
      ((3 - ν) * ρ / (1 + ℓVPsi)) * metricNorm (invPrecondOp d m s) (wErr - uErr) ^ 2 := by
    field_simp [h1ℓ.ne']; ring
  rw [fundamentalDeltaM_def, fundamentalDeltaN_def]; linarith

/-- **Fundamental Recursion** of the RISFBF algorithm: for any $p \in \mathrm{zer}(V + T)$,
$\nu \ge 0$ with $2 \ell_{V,\Psi} \le 1 - \nu$, $\rho > 0$ with
$2 \rho (1 + \ell_{V,\Psi}) \le 3 - \nu$, and $\alpha \ge 0$, the update $x_{\mathrm{next}} =
(1 - \rho) z + \rho r$ from $z = x + \alpha (x - x_{\mathrm{prev}})$ satisfies
$\|x_{\mathrm{next}} - p\|_\Psi^2 \le (1 + \alpha) \|x - p\|_\Psi^2 -
\alpha \|x_{\mathrm{prev}} - p\|_\Psi^2 + \Delta M + \Delta N(p) -
\frac{\nu \rho}{2} r_\Psi(z)^2 + \alpha \|x - x_{\mathrm{prev}}\|_\Psi^2 \bigl(2 \alpha +
\frac{(3 - \nu)(1 - \alpha)}{2 \rho (1 + \ell_{V,\Psi})}\bigr) -
(1 - \alpha) \bigl(\frac{3 - \nu}{2 \rho (1 + \ell_{V,\Psi})} - 1\bigr)
\|x_{\mathrm{next}} - x\|_\Psi^2$. -/
theorem fundamental_recursion [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} {p : PrimalDualSpace d m}
    {ν ρ α : ℝ} (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) (hs : s.IsPositive)
    (hp : p ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W)) (hν0 : 0 ≤ ν)
    (hStepBound : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν) (hρ : 0 < ρ) (hα : 0 ≤ α)
    (hρ_ub : 2 * ρ * (1 + precondLipschitzConst G W ℓ s) ≤ 3 - ν)
    (x xPrev aVal bVal : PrimalDualSpace d m) :
    let z := x + α • (x - xPrev); let y := warpedResolvent G s (z - invPrecondOp d m s aVal);
    let r := y + invPrecondOp d m s (aVal - bVal); let xNext := (1 - ρ) • z + ρ • r;
    let uErr := aVal - distributedForwardOp G W z; let wErr := bVal - distributedForwardOp G W y;
    let ℓVPsi := precondLipschitzConst G W ℓ s;
    MonotoneOperator.metricNorm (precondOp d m s) (xNext - p) ^ 2 ≤
      (1 + α) * MonotoneOperator.metricNorm (precondOp d m s) (x - p) ^ 2 -
        α * MonotoneOperator.metricNorm (precondOp d m s) (xPrev - p) ^ 2 +
        fundamentalDeltaM s ν ℓVPsi ρ uErr wErr + fundamentalDeltaN ρ wErr y p -
        (ν * ρ / 2) * metricResidualPsi G W s z ^ 2 +
        α * MonotoneOperator.metricNorm (precondOp d m s) (x - xPrev) ^ 2 *
          (2 * α + (3 - ν) * (1 - α) / (2 * ρ * (1 + ℓVPsi))) -
        (1 - α) * ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) *
          MonotoneOperator.metricNorm (precondOp d m s) (xNext - x) ^ 2 := by
  intro z y r xNext uErr wErr ℓVPsi; have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs
  have hdenom : 0 < 2 * ρ * (1 + ℓVPsi) := by positivity
  have hC_nn : 0 ≤ (3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1 :=
    sub_nonneg.mpr ((one_le_div hdenom).mpr hρ_ub)
  have hanch := fundamental_recursion_anchor h1 h4 h5 hs hp hν0 hStepBound hρ x xPrev aVal bVal α
  dsimp only at hanch
  have hZ := metricNorm_inertial_extrapolation_sq hM x xPrev p α
  have hX := mul_le_mul_of_nonneg_left (metricNorm_sub_inertial_ge hM xNext x xPrev hα) hC_nn
  change _ ≤ ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) *
    metricNorm (precondOp d m s) (xNext - z) ^ 2 at hX
  change metricNorm (precondOp d m s) (z - p) ^ 2 = _ at hZ
  have halg : α * (1 + α) * metricNorm (precondOp d m s) (x - xPrev) ^ 2 -
      ((3 - ν) / (2 * ρ * (1 + ℓVPsi)) - 1) *
        ((α ^ 2 - α) * metricNorm (precondOp d m s) (x - xPrev) ^ 2) =
      α * metricNorm (precondOp d m s) (x - xPrev) ^ 2 *
        (2 * α + (3 - ν) * (1 - α) / (2 * ρ * (1 + ℓVPsi))) := by field_simp [hdenom.ne']; ring
  linarith

end FundamentalRecursionLemma

end Papers.arxiv_2103_13115
