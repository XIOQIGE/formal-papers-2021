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

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Papers.arxiv_2103_13115.PrimalDualSpace

/-!
# Preconditioned Metric Operators, Warped Resolvent Formula, and Inclusion Residuals

Establishes the spectral and metric-operator properties of the diagonal step-size preconditioner
$\Psi = \mathrm{diag}(\boldsymbol{\gamma}^{-1}, \boldsymbol{\sigma}^{-1}, \boldsymbol{\tau}^{-1})$
and its inverse $\Psi^{-1}$, the normal-cone optimality bridge for `ProperCone.nonnegOrthant`, the
agentwise proximal and projection decomposition of the warped resolvent $\mathrm{J}_{\Psi^{-1} T}$,
its $\Psi$-firm nonexpansiveness and fixed-point characterization, and the zero-set and continuity
properties of the monotone-inclusion residuals $r_\Psi(x)$ from Sections III and V.A of Shisheng
Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking"*
(`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.AgentStepSizes.minEigenvalue_pos`,
  `Papers.arxiv_2103_13115.AgentStepSizes.maxEigenvalue_pos`,
  `Papers.arxiv_2103_13115.AgentStepSizes.minEigenvalue_le_maxEigenvalue`,
  `Papers.arxiv_2103_13115.isMetricOperator_precondOp`,
  `Papers.arxiv_2103_13115.isMetricOperator_invPrecondOp`,
  `Papers.arxiv_2103_13115.exists_isMetricOperator_precondOp`,
  `Papers.arxiv_2103_13115.invPrecondOp_precondOp`,
  `Papers.arxiv_2103_13115.precondOp_invPrecondOp`,
  `Papers.arxiv_2103_13115.metricNorm_precondOp_invPrecondOp`,
  `Papers.arxiv_2103_13115.metricNorm_invPrecondOp_le_div_minEigenvalue_of_lipschitzWith`.
- `Papers.arxiv_2103_13115.smul_sub_nonnegOrthantProj_mem_convexNormalCone`,
  `Papers.arxiv_2103_13115.isSetMonotone_distributedSubdiffOp`.
- `Papers.arxiv_2103_13115.existsUnique_warpedResolvent_mem`,
  `Papers.arxiv_2103_13115.warpedResolvent_mem`,
  `Papers.arxiv_2103_13115.eq_warpedResolvent_iff`,
  `Papers.arxiv_2103_13115.primalProj_warpedResolvent`,
  `Papers.arxiv_2103_13115.auxProj_warpedResolvent`,
  `Papers.arxiv_2103_13115.dualProj_warpedResolvent`,
  `Papers.arxiv_2103_13115.warpedResolvent_firm_nonexpansive`,
  `Papers.arxiv_2103_13115.metricNorm_warpedResolvent_sub_le`,
  `Papers.arxiv_2103_13115.continuous_warpedResolvent`,
  `Papers.arxiv_2103_13115.warpedResolvent_eq_self_iff`.
- `Papers.arxiv_2103_13115.metricResidualPsi_eq_zero_iff_mem_zeroSet`,
  `Papers.arxiv_2103_13115.euclResidualPsi_eq_zero_iff_mem_zeroSet`,
  `Papers.arxiv_2103_13115.continuous_distributedForwardOp`,
  `Papers.arxiv_2103_13115.continuous_metricResidualPsi`,
  `Papers.arxiv_2103_13115.continuous_euclResidualPsi`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Algorithm 1, Eq. (17), Eq. (18), and Section III
  (lines 756–821): `isMetricOperator_precondOp`, `isMetricOperator_invPrecondOp`,
  `metricNorm_invPrecondOp_le_div_minEigenvalue_of_lipschitzWith`, `primalProj_warpedResolvent`,
  `auxProj_warpedResolvent`, `dualProj_warpedResolvent`.
- Section V.A (lines 1005–1009):
  `metricResidualPsi_eq_zero_iff_mem_zeroSet`, `euclResidualPsi_eq_zero_iff_mem_zeroSet`,
  `continuous_metricResidualPsi`, `continuous_euclResidualPsi`.

## Formalization notes

In Section V.A (lines 1007 and 1049 of `arXiv:2103.13115v1`), $r_\Psi(x)$ is written without the
$\Psi$-subscript on the norm while line 1051 bounds $\frac{1}{2} r_\Psi^2(Z_k)$ using the
$\Psi$-induced norm; nonnegativity, continuity, spectral comparison bounds, and the zero-set
equivalence $r_\Psi(x) = 0 \iff x \in \mathrm{zer}(V + T)$ are proved for both `metricResidualPsi`
and `euclResidualPsi`.
-/

public section

namespace Papers.arxiv_2103_13115

open MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Spectral bounds and metric-operator properties of $\Psi$ and $\Psi^{-1}$ -/

section PrecondMetricProperties

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Positivity $\gamma_i > 0$ extracted from `s.IsPositive`. -/
theorem AgentStepSizes.IsPositive.γ_pos {s : AgentStepSizes N} (hs : s.IsPositive) (i : Fin N) :
    0 < s.γ i := (AgentStepSizes.isPositive_iff.mp hs i).1
/-- Positivity $\sigma_i > 0$ extracted from `s.IsPositive`. -/
theorem AgentStepSizes.IsPositive.σ_pos {s : AgentStepSizes N} (hs : s.IsPositive) (i : Fin N) :
    0 < s.σ i := (AgentStepSizes.isPositive_iff.mp hs i).2.1
/-- Positivity $\tau_i > 0$ extracted from `s.IsPositive`. -/
theorem AgentStepSizes.IsPositive.τ_pos {s : AgentStepSizes N} (hs : s.IsPositive) (i : Fin N) :
    0 < s.τ i := (AgentStepSizes.isPositive_iff.mp hs i).2.2

/-- Strict positivity $\lambda_{\min}(\Psi) > 0$ for positive agent step sizes when `N ≠ 0`. -/
theorem AgentStepSizes.minEigenvalue_pos [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive) :
    0 < s.minEigenvalue := by
  rw [AgentStepSizes.minEigenvalue_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ lt_min (inv_pos.mpr (hs.γ_pos i))
    (lt_min (inv_pos.mpr (hs.σ_pos i)) (inv_pos.mpr (hs.τ_pos i)))

/-- Lower bound $\lambda_{\min}(\Psi) \le \gamma_i^{-1}$ for every agent $i$. -/
theorem AgentStepSizes.minEigenvalue_le_inv_γ [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    s.minEigenvalue ≤ (s.γ i)⁻¹ := by
  rw [AgentStepSizes.minEigenvalue_def]
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)
/-- Lower bound $\lambda_{\min}(\Psi) \le \sigma_i^{-1}$ for every agent $i$. -/
theorem AgentStepSizes.minEigenvalue_le_inv_σ [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    s.minEigenvalue ≤ (s.σ i)⁻¹ := by
  rw [AgentStepSizes.minEigenvalue_def]
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans ((min_le_right _ _).trans (min_le_left _ _))
/-- Lower bound $\lambda_{\min}(\Psi) \le \tau_i^{-1}$ for every agent $i$. -/
theorem AgentStepSizes.minEigenvalue_le_inv_τ [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    s.minEigenvalue ≤ (s.τ i)⁻¹ := by
  rw [AgentStepSizes.minEigenvalue_def]
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Upper bound $\gamma_i^{-1} \le \lambda_{\max}(\Psi)$ for every agent $i$. -/
theorem AgentStepSizes.inv_γ_le_maxEigenvalue [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    (s.γ i)⁻¹ ≤ s.maxEigenvalue := by
  rw [AgentStepSizes.maxEigenvalue_def]
  exact (le_max_left _ _).trans
    (Finset.le_sup' (fun j ↦ max (s.γ j)⁻¹ (max (s.σ j)⁻¹ (s.τ j)⁻¹)) (Finset.mem_univ i))
/-- Upper bound $\sigma_i^{-1} \le \lambda_{\max}(\Psi)$ for every agent $i$. -/
theorem AgentStepSizes.inv_σ_le_maxEigenvalue [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    (s.σ i)⁻¹ ≤ s.maxEigenvalue := by
  rw [AgentStepSizes.maxEigenvalue_def]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    (Finset.le_sup' (fun j ↦ max (s.γ j)⁻¹ (max (s.σ j)⁻¹ (s.τ j)⁻¹)) (Finset.mem_univ i))
/-- Upper bound $\tau_i^{-1} \le \lambda_{\max}(\Psi)$ for every agent $i$. -/
theorem AgentStepSizes.inv_τ_le_maxEigenvalue [NeZero N] (s : AgentStepSizes N) (i : Fin N) :
    (s.τ i)⁻¹ ≤ s.maxEigenvalue := by
  rw [AgentStepSizes.maxEigenvalue_def]
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans
    (Finset.le_sup' (fun j ↦ max (s.γ j)⁻¹ (max (s.σ j)⁻¹ (s.τ j)⁻¹)) (Finset.mem_univ i))

/-- Ordering $\lambda_{\min}(\Psi) \le \lambda_{\max}(\Psi)$ for `N ≠ 0`. -/
theorem AgentStepSizes.minEigenvalue_le_maxEigenvalue [NeZero N] (s : AgentStepSizes N) :
    s.minEigenvalue ≤ s.maxEigenvalue :=
  let i : Fin N := ⟨0, NeZero.pos N⟩
  (s.minEigenvalue_le_inv_γ i).trans (s.inv_γ_le_maxEigenvalue i)

/-- Strict positivity $\lambda_{\max}(\Psi) > 0$ for positive agent step sizes when `N ≠ 0`. -/
theorem AgentStepSizes.maxEigenvalue_pos [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive) :
    0 < s.maxEigenvalue :=
  (AgentStepSizes.minEigenvalue_pos hs).trans_le s.minEigenvalue_le_maxEigenvalue

private lemma piLp_diag_inner_symm {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {c : Fin N → ℝ} {u₁ u₂ v₁ v₂ : PiLp 2 E}
    (hu : ∀ i, u₂ i = c i • u₁ i) (hv : ∀ i, v₂ i = c i • v₁ i) : ⟪u₂, v₁⟫_ℝ = ⟪u₁, v₂⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hu, hv, real_inner_smul_left, real_inner_smul_right]

private lemma piLp_diag_quad_bounds {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {c : Fin N → ℝ} {l u : ℝ} {x y : PiLp 2 E}
    (hy : ∀ i, y i = c i • x i) (hl : ∀ i, l ≤ c i) (hu : ∀ i, c i ≤ u) :
    l * ‖x‖ ^ 2 ≤ ⟪x, y⟫_ℝ ∧ ⟪x, y⟫_ℝ ≤ u * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, PiLp.inner_apply]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩ <;>
    rw [hy, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · exact mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

private lemma isMetricOperator_of_diagBounds
    {M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m} {cγ cσ cτ : Fin N → ℝ} {lMin lMax : ℝ}
    (hγ : ∀ x i, primalProj d m (M x) i = cγ i • primalProj d m x i)
    (hσ : ∀ x i, auxProj d m (M x) i = cσ i • auxProj d m x i)
    (hτ : ∀ x i, dualProj d m (M x) i = cτ i • dualProj d m x i) (hlMin : 0 < lMin)
    (hlow : ∀ i : Fin N, lMin ≤ cγ i ∧ lMin ≤ cσ i ∧ lMin ≤ cτ i)
    (hupp : ∀ i : Fin N, cγ i ≤ lMax ∧ cσ i ≤ lMax ∧ cτ i ≤ lMax) :
    MonotoneOperator.IsMetricOperator M lMin lMax where
  isSymmetric x y := by
    change ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ
    rw [inner_primalDualSpace, inner_primalDualSpace,
      piLp_diag_inner_symm (hγ x) (hγ y), piLp_diag_inner_symm (hσ x) (hσ y),
      piLp_diag_inner_symm (hτ x) (hτ y)]
  pos_lower := hlMin
  lower_le x := by
    rw [norm_sq_primalDualSpace, inner_primalDualSpace, mul_add, mul_add]
    exact add_le_add
      (add_le_add (piLp_diag_quad_bounds (hγ x) (fun i ↦ (hlow i).1) (fun i ↦ (hupp i).1)).1
        (piLp_diag_quad_bounds (hσ x) (fun i ↦ (hlow i).2.1) (fun i ↦ (hupp i).2.1)).1)
      (piLp_diag_quad_bounds (hτ x) (fun i ↦ (hlow i).2.2) (fun i ↦ (hupp i).2.2)).1
  le_upper x := by
    rw [norm_sq_primalDualSpace, inner_primalDualSpace, mul_add, mul_add]
    exact add_le_add
      (add_le_add (piLp_diag_quad_bounds (hγ x) (fun i ↦ (hlow i).1) (fun i ↦ (hupp i).1)).2
        (piLp_diag_quad_bounds (hσ x) (fun i ↦ (hlow i).2.1) (fun i ↦ (hupp i).2.1)).2)
      (piLp_diag_quad_bounds (hτ x) (fun i ↦ (hlow i).2.2) (fun i ↦ (hupp i).2.2)).2

/-- The block-diagonal preconditioner $\Psi$ (`precondOp d m s`) is a self-adjoint positive-definite
metric operator with spectral bounds $(\lambda_{\min}(\Psi), \lambda_{\max}(\Psi))$. -/
theorem isMetricOperator_precondOp [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive) :
    MonotoneOperator.IsMetricOperator (precondOp d m s) s.minEigenvalue s.maxEigenvalue :=
  isMetricOperator_of_diagBounds
    (primalProj_precondOp d m s) (auxProj_precondOp d m s) (dualProj_precondOp d m s)
    (AgentStepSizes.minEigenvalue_pos hs)
    (fun i ↦ ⟨s.minEigenvalue_le_inv_γ i, s.minEigenvalue_le_inv_σ i,
      s.minEigenvalue_le_inv_τ i⟩)
    (fun i ↦ ⟨s.inv_γ_le_maxEigenvalue i, s.inv_σ_le_maxEigenvalue i,
      s.inv_τ_le_maxEigenvalue i⟩)

/-- The inverse preconditioner $\Psi^{-1}$ (`invPrecondOp d m s`) is a self-adjoint
positive-definite metric operator with spectral bounds
$(\lambda_{\max}(\Psi)^{-1}, \lambda_{\min}(\Psi)^{-1})$. -/
theorem isMetricOperator_invPrecondOp [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive) :
    MonotoneOperator.IsMetricOperator (invPrecondOp d m s)
      (s.maxEigenvalue)⁻¹ (s.minEigenvalue)⁻¹ := by
  have hmin : 0 < s.minEigenvalue := AgentStepSizes.minEigenvalue_pos hs
  refine isMetricOperator_of_diagBounds
    (primalProj_invPrecondOp d m s) (auxProj_invPrecondOp d m s) (dualProj_invPrecondOp d m s)
    (inv_pos.mpr (AgentStepSizes.maxEigenvalue_pos hs)) (fun i ↦ ⟨?_, ?_, ?_⟩)
    (fun i ↦ ⟨?_, ?_, ?_⟩)
  · simpa using inv_anti₀ (inv_pos.mpr (hs.γ_pos i)) (s.inv_γ_le_maxEigenvalue i)
  · simpa using inv_anti₀ (inv_pos.mpr (hs.σ_pos i)) (s.inv_σ_le_maxEigenvalue i)
  · simpa using inv_anti₀ (inv_pos.mpr (hs.τ_pos i)) (s.inv_τ_le_maxEigenvalue i)
  · simpa using inv_anti₀ hmin (s.minEigenvalue_le_inv_γ i)
  · simpa using inv_anti₀ hmin (s.minEigenvalue_le_inv_σ i)
  · simpa using inv_anti₀ hmin (s.minEigenvalue_le_inv_τ i)

/-- Unconditional existence of positive spectral bounds for `precondOp d m s` across all `N : ℕ`
whenever `hs : s.IsPositive`. -/
theorem exists_isMetricOperator_precondOp {s : AgentStepSizes N} (hs : s.IsPositive) :
    ∃ lMin lMax : ℝ, MonotoneOperator.IsMetricOperator (precondOp d m s) lMin lMax := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hx0 : ∀ x : PrimalDualSpace d m, x = 0 := fun x ↦ by
      apply primalDualSpace_ext <;> ext i <;> exact Fin.elim0 i
    exact ⟨1, 1, ⟨fun x y ↦ by rw [hx0 x, hx0 y, map_zero], zero_lt_one,
      fun x ↦ by simp [hx0 x], fun x ↦ by simp [hx0 x]⟩⟩
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact ⟨s.minEigenvalue, s.maxEigenvalue, isMetricOperator_precondOp hs⟩

/-- Left-inverse identity $\Psi^{-1}(\Psi x) = x$ for positive step sizes. -/
theorem invPrecondOp_precondOp {s : AgentStepSizes N} (hs : s.IsPositive)
    (x : PrimalDualSpace d m) : invPrecondOp d m s (precondOp d m s x) = x := by
  apply primalDualSpace_ext <;> ext i r
  · simp [mul_inv_cancel_left₀ (hs.γ_pos i).ne']
  · simp [mul_inv_cancel_left₀ (hs.σ_pos i).ne']
  · simp [mul_inv_cancel_left₀ (hs.τ_pos i).ne']

/-- Right-inverse identity $\Psi(\Psi^{-1} x) = x$ for positive step sizes. -/
theorem precondOp_invPrecondOp {s : AgentStepSizes N} (hs : s.IsPositive)
    (x : PrimalDualSpace d m) : precondOp d m s (invPrecondOp d m s x) = x := by
  apply primalDualSpace_ext <;> ext i r
  · simp [inv_mul_cancel_left₀ (hs.γ_pos i).ne']
  · simp [inv_mul_cancel_left₀ (hs.σ_pos i).ne']
  · simp [inv_mul_cancel_left₀ (hs.τ_pos i).ne']

/-- Inner-product cancellation $\langle x, \Psi(\Psi^{-1} y) \rangle = \langle x, y \rangle$. -/
theorem inner_precondOp_invPrecondOp_right {s : AgentStepSizes N} (hs : s.IsPositive)
    (x y : PrimalDualSpace d m) : ⟪x, precondOp d m s (invPrecondOp d m s y)⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [precondOp_invPrecondOp hs y]

/-- Duality of weighted norms $\|\Psi^{-1} w\|_\Psi = \|w\|_{\Psi^{-1}}$ for positive step sizes. -/
theorem metricNorm_precondOp_invPrecondOp {s : AgentStepSizes N} (hs : s.IsPositive)
    (w : PrimalDualSpace d m) :
    MonotoneOperator.metricNorm (precondOp d m s) (invPrecondOp d m s w) =
      MonotoneOperator.metricNorm (invPrecondOp d m s) w := by
  rw [MonotoneOperator.metricNorm_def, MonotoneOperator.metricNorm_def,
    precondOp_invPrecondOp hs w, real_inner_comm]

/-- Metric-Lipschitz transfer: any Euclidean $K$-Lipschitz operator $B$ satisfies
$\|B(x) - B(y)\|_{\Psi^{-1}} \le (K / \lambda_{\min}(\Psi)) \|x - y\|_\Psi$. -/
theorem metricNorm_invPrecondOp_le_div_minEigenvalue_of_lipschitzWith [NeZero N]
    {s : AgentStepSizes N} (hs : s.IsPositive)
    {B : PrimalDualSpace d m → PrimalDualSpace d m} {K : ℝ≥0} (hB : LipschitzWith K B)
    (x y : PrimalDualSpace d m) :
    MonotoneOperator.metricNorm (invPrecondOp d m s) (B x - B y) ≤
      ((K : ℝ) / s.minEigenvalue) * MonotoneOperator.metricNorm (precondOp d m s) (x - y) := by
  have hmin : 0 < s.minEigenvalue := AgentStepSizes.minEigenvalue_pos hs
  have hsqrt : 0 < Real.sqrt s.minEigenvalue := Real.sqrt_pos.mpr hmin
  calc MonotoneOperator.metricNorm (invPrecondOp d m s) (B x - B y)
    _ ≤ Real.sqrt (s.minEigenvalue)⁻¹ * ‖B x - B y‖ :=
        MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm
          (isMetricOperator_invPrecondOp hs) (B x - B y)
    _ ≤ Real.sqrt (s.minEigenvalue)⁻¹ * ((K : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hB.dist_le_mul x y)
          (Real.sqrt_nonneg _)
    _ = ((K : ℝ) / s.minEigenvalue) * (Real.sqrt s.minEigenvalue * ‖x - y‖) := by
        rw [Real.sqrt_inv]; field_simp [hmin.ne', hsqrt.ne']; rw [Real.sq_sqrt hmin.le]; ring
    _ ≤ ((K : ℝ) / s.minEigenvalue) *
          MonotoneOperator.metricNorm (precondOp d m s) (x - y) :=
        mul_le_mul_of_nonneg_left
          (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm
            (isMetricOperator_precondOp hs) (x - y)) (div_nonneg K.coe_nonneg hmin.le)

end PrecondMetricProperties

/-! ### Nonnegative-orthant projection and agentwise decomposition of `warpedResolvent` -/

section WarpedResolventFormula

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Normal-cone optimality inclusion $c (y - \Pi_{\mathbb{R}^m_{\ge 0}}(y)) \in
\mathrm{N}_{\mathbb{R}^m_{\ge 0}}(\Pi_{\mathbb{R}^m_{\ge 0}}(y))$ for $c \ge 0$. -/
theorem smul_sub_nonnegOrthantProj_mem_convexNormalCone {c : ℝ} (hc : 0 ≤ c)
    (y : CouplingSpace m) :
    c • (y - (ProperCone.nonnegOrthant (Fin m)).proj y) ∈
      VariationalAnalysis.convexNormalCone
        (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m))
        ((ProperCone.nonnegOrthant (Fin m)).proj y) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨(ProperCone.nonnegOrthant (Fin m)).proj_mem y, fun z hz ↦ ?_⟩
  rw [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos hc (ProperCone.inner_sub_proj_le_zero hz)

private lemma mem_convexNormalCone_collectiveNonnegOrthant_of_forall
    {lam v : CollectiveDualSpace N m}
    (hv : ∀ i : Fin N, v i ∈ VariationalAnalysis.convexNormalCone
      (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) (lam i)) :
    v ∈ VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m) lam := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff, mem_collectiveNonnegOrthant_iff]
  refine ⟨fun i ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp (hv i)).1, fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun i _ ↦
    (VariationalAnalysis.mem_convexNormalCone_iff.mp (hv i)).2 (z i)
      (mem_collectiveNonnegOrthant_iff.mp hz i)

/-- Set-valued monotonicity of the distributed subdifferential operator $T$ (`distributedSubdiffOp`)
for every coupled composite game $G$. -/
theorem isSetMonotone_distributedSubdiffOp (G : CoupledCompositeGame N d m) :
    MonotoneOperator.IsSetMonotone (distributedSubdiffOp G) := by
  intro x₁ x₂ w₁ w₂ hw₁ hw₂
  rw [mem_distributedSubdiffOp_iff] at hw₁ hw₂
  rw [inner_primalDualSpace]; simp only [map_sub]
  have hprim : 0 ≤ ⟪primalProj d m x₁ - primalProj d m x₂,
      primalProj d m w₁ - primalProj d m w₂⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦
      MonotoneOperator.isSetMonotone_subdifferential (G.nonsmoothCost i) (hw₁.1 i) (hw₂.1 i)
  have haux : ⟪auxProj d m x₁ - auxProj d m x₂, auxProj d m w₁ - auxProj d m w₂⟫_ℝ = 0 := by
    rw [hw₁.2.1, hw₂.2.1, sub_self, inner_zero_right]
  have hdual : 0 ≤ ⟪dualProj d m x₁ - dualProj d m x₂,
      dualProj d m w₁ - dualProj d m w₂⟫_ℝ :=
    MonotoneOperator.isSetMonotone_convexNormalCone (collectiveNonnegOrthant N m) hw₁.2.2 hw₂.2.2
  linarith

private noncomputable def warpedResolventFormula (G : CoupledCompositeGame N d m)
    (s : AgentStepSizes N) (hs : s.IsPositive) (z : PrimalDualSpace d m) : PrimalDualSpace d m :=
  mkPrimalDual
    (WithLp.toLp 2 (fun i ↦
      VariationalAnalysis.proximalOp (G.nonsmoothCost i) ⟨s.γ i, (hs.γ_pos i).le⟩
        (primalProj d m z i)))
    (auxProj d m z)
    (WithLp.toLp 2 (fun i ↦ (ProperCone.nonnegOrthant (Fin m)).proj (dualProj d m z i)))

private lemma warpedResolventFormula_mem {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) :
    precondOp d m s (z - warpedResolventFormula G s hs z) ∈
      distributedSubdiffOp G (warpedResolventFormula G s hs z) := by
  rw [mem_distributedSubdiffOp_iff]
  refine ⟨fun i ↦ ?_, ?_, mem_convexNormalCone_collectiveNonnegOrthant_of_forall fun i ↦ ?_⟩
  · have h1i := CoupledCompositeGame.isStandingAssumption1_iff.mp h1 i
    have hτ : (0 : ℝ≥0) < ⟨s.γ i, (hs.γ_pos i).le⟩ := Subtype.mk_lt_mk.mpr (hs.γ_pos i)
    simp only [warpedResolventFormula, primalProj_precondOp, map_sub, PiLp.sub_apply,
      primalProj_mkPrimalDual, PiLp.toLp_apply, ← smul_sub]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      h1i.1 h1i.2.1 h1i.2.2.1 hτ (primalProj d m z i)
  · ext i r; simp [warpedResolventFormula, map_sub]
  · simp only [warpedResolventFormula, dualProj_precondOp, map_sub, PiLp.sub_apply,
      dualProj_mkPrimalDual, PiLp.toLp_apply, ← smul_sub]
    exact smul_sub_nonnegOrthantProj_mem_convexNormalCone (inv_nonneg.mpr (hs.τ_pos i).le)
      (dualProj d m z i)

private lemma eq_of_precondOp_sub_mem_distributedSubdiffOp {G : CoupledCompositeGame N d m}
    {s : AgentStepSizes N} (hs : s.IsPositive) {z w₁ w₂ : PrimalDualSpace d m}
    (hw₁ : precondOp d m s (z - w₁) ∈ distributedSubdiffOp G w₁)
    (hw₂ : precondOp d m s (z - w₂) ∈ distributedSubdiffOp G w₂) : w₁ = w₂ := by
  obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_precondOp (d := d) (m := m) hs
  have hmono := isSetMonotone_distributedSubdiffOp G hw₁ hw₂
  rw [← map_sub, show (z - w₁) - (z - w₂) = -(w₁ - w₂) by abel, map_neg, inner_neg_right,
    ← MonotoneOperator.metricNorm_sq hM (w₁ - w₂)] at hmono
  exact sub_eq_zero.mp ((MonotoneOperator.metricNorm_eq_zero_iff hM).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

/-- Unique solvability of the warped-resolvent inclusion $\Psi(z - w) \in T(w)$ under Standing
Assumption 1 and positive step sizes. -/
theorem existsUnique_warpedResolvent_mem {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) :
    ∃! w : PrimalDualSpace d m, precondOp d m s (z - w) ∈ distributedSubdiffOp G w :=
  ⟨warpedResolventFormula G s hs z, warpedResolventFormula_mem h1 hs z,
    fun _ hw ↦ eq_of_precondOp_sub_mem_distributedSubdiffOp hs hw
      (warpedResolventFormula_mem h1 hs z)⟩

/-- Defining inclusion $\Psi(z - \mathrm{J}_{\Psi^{-1} T}(z)) \in T(\mathrm{J}_{\Psi^{-1} T}(z))$
for `warpedResolvent G s z`. -/
theorem warpedResolvent_mem {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) :
    precondOp d m s (z - warpedResolvent G s z) ∈
      distributedSubdiffOp G (warpedResolvent G s z) := by
  have hex : ∃ w : PrimalDualSpace d m,
      (1 / (1 : ℝ)) • precondOp d m s (z - w) ∈ distributedSubdiffOp G w :=
    ⟨warpedResolventFormula G s hs z, by simpa using warpedResolventFormula_mem h1 hs z⟩
  simpa [warpedResolvent_def] using MonotoneOperator.precondResolvent_spec_of_exists hex

/-- Characterization $w = \mathrm{J}_{\Psi^{-1} T}(z) \iff \Psi(z - w) \in T(w)$ under Standing
Assumption 1 and positive step sizes. -/
theorem eq_warpedResolvent_iff {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) {w z : PrimalDualSpace d m} :
    w = warpedResolvent G s z ↔ precondOp d m s (z - w) ∈ distributedSubdiffOp G w :=
  ⟨fun h ↦ h ▸ warpedResolvent_mem h1 hs z,
    fun hw ↦ eq_of_precondOp_sub_mem_distributedSubdiffOp hs hw (warpedResolvent_mem h1 hs z)⟩

private lemma warpedResolvent_eq_formula {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) :
    warpedResolvent G s z = warpedResolventFormula G s hs z :=
  ((eq_warpedResolvent_iff h1 hs).mpr (warpedResolventFormula_mem h1 hs z)).symm

/-- Agentwise primal block formula $(\Pi_{\mathbf{u}} \mathrm{J}_{\Psi^{-1} T}(z))_i =
\mathrm{prox}_{\gamma_i g_i}(z_{u,i})$ of `warpedResolvent G s z`. -/
theorem primalProj_warpedResolvent {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) (i : Fin N) :
    primalProj d m (warpedResolvent G s z) i =
      VariationalAnalysis.proximalOp (G.nonsmoothCost i) ⟨s.γ i, (hs.γ_pos i).le⟩
        (primalProj d m z i) := by
  simp [warpedResolvent_eq_formula h1 hs z, warpedResolventFormula]

/-- Auxiliary consensus block identity $\Pi_{\boldsymbol{\mu}} \mathrm{J}_{\Psi^{-1} T}(z) =
\Pi_{\boldsymbol{\mu}} z$ of `warpedResolvent G s z`. -/
theorem auxProj_warpedResolvent {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) :
    auxProj d m (warpedResolvent G s z) = auxProj d m z := by
  simp [warpedResolvent_eq_formula h1 hs z, warpedResolventFormula]

/-- Agentwise dual block formula $(\Pi_{\boldsymbol{\lambda}} \mathrm{J}_{\Psi^{-1} T}(z))_i =
\Pi_{\mathbb{R}^m_{\ge 0}}(z_{\lambda,i})$ of `warpedResolvent G s z`. -/
theorem dualProj_warpedResolvent {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z : PrimalDualSpace d m) (i : Fin N) :
    dualProj d m (warpedResolvent G s z) i =
      (ProperCone.nonnegOrthant (Fin m)).proj (dualProj d m z i) := by
  simp [warpedResolvent_eq_formula h1 hs z, warpedResolventFormula]

/-- $\Psi$-firm nonexpansiveness of `warpedResolvent G s`:
$\|\mathrm{J}_{\Psi^{-1} T}(z_1) - \mathrm{J}_{\Psi^{-1} T}(z_2)\|_\Psi^2 +
\|(z_1 - \mathrm{J}_{\Psi^{-1} T}(z_1)) - (z_2 - \mathrm{J}_{\Psi^{-1} T}(z_2))\|_\Psi^2 \le
\|z_1 - z_2\|_\Psi^2$. -/
theorem warpedResolvent_firm_nonexpansive {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z₁ z₂ : PrimalDualSpace d m) :
    MonotoneOperator.metricNorm (precondOp d m s)
        (warpedResolvent G s z₁ - warpedResolvent G s z₂) ^ 2 +
      MonotoneOperator.metricNorm (precondOp d m s)
        ((z₁ - warpedResolvent G s z₁) - (z₂ - warpedResolvent G s z₂)) ^ 2 ≤
      MonotoneOperator.metricNorm (precondOp d m s) (z₁ - z₂) ^ 2 := by
  obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_precondOp (d := d) (m := m) hs
  set p₁ := warpedResolvent G s z₁; set p₂ := warpedResolvent G s z₂
  have hmono := isSetMonotone_distributedSubdiffOp G
    (warpedResolvent_mem h1 hs z₁) (warpedResolvent_mem h1 hs z₂)
  rw [← map_sub] at hmono
  have hpol := MonotoneOperator.metricNorm_add_sq hM (p₁ - p₂) ((z₁ - p₁) - (z₂ - p₂))
  rw [show (p₁ - p₂) + ((z₁ - p₁) - (z₂ - p₂)) = z₁ - z₂ by abel] at hpol
  linarith

/-- $\Psi$-nonexpansiveness $\|\mathrm{J}_{\Psi^{-1} T}(z_1) - \mathrm{J}_{\Psi^{-1} T}(z_2)\|_\Psi
\le \|z_1 - z_2\|_\Psi$ of `warpedResolvent G s`. -/
theorem metricNorm_warpedResolvent_sub_le {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) (z₁ z₂ : PrimalDualSpace d m) :
    MonotoneOperator.metricNorm (precondOp d m s)
        (warpedResolvent G s z₁ - warpedResolvent G s z₂) ≤
      MonotoneOperator.metricNorm (precondOp d m s) (z₁ - z₂) := by
  have hfirm := warpedResolvent_firm_nonexpansive h1 hs z₁ z₂
  nlinarith [sq_nonneg (MonotoneOperator.metricNorm (precondOp d m s)
      ((z₁ - warpedResolvent G s z₁) - (z₂ - warpedResolvent G s z₂))),
    MonotoneOperator.metricNorm_nonneg (precondOp d m s)
      (warpedResolvent G s z₁ - warpedResolvent G s z₂),
    MonotoneOperator.metricNorm_nonneg (precondOp d m s) (z₁ - z₂)]

private lemma continuous_mkPrimalDual {α : Type*} [TopologicalSpace α]
    {fu : α → CollectivePrimalSpace d} {fmu flam : α → CollectiveDualSpace N m}
    (hu : Continuous fu) (hmu : Continuous fmu) (hlam : Continuous flam) :
    Continuous (fun a ↦ mkPrimalDual (fu a) (fmu a) (flam a)) := by
  simp only [mkPrimalDual_def]
  let eDual := WithLp.prodContinuousLinearEquiv 2 ℝ
    (CollectiveDualSpace N m) (CollectiveDualSpace N m)
  let eAll := WithLp.prodContinuousLinearEquiv 2 ℝ (CollectivePrimalSpace d)
    (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))
  exact eAll.symm.continuous.comp (hu.prodMk (eDual.symm.continuous.comp (hmu.prodMk hlam)))

/-- Continuity of `warpedResolvent G s` on `PrimalDualSpace d m` under Standing Assumption 1 and
positive step sizes. -/
theorem continuous_warpedResolvent {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) :
    Continuous (warpedResolvent G s) := by
  rw [funext (warpedResolvent_eq_formula h1 hs)]
  refine continuous_mkPrimalDual ?_ (auxProj d m).continuous ?_
  · refine (PiLp.continuous_toLp 2 (AgentSpace d)).comp (continuous_pi fun i ↦ ?_)
    have h1i := CoupledCompositeGame.isStandingAssumption1_iff.mp h1 i
    have hτ : (0 : ℝ≥0) < ⟨s.γ i, (hs.γ_pos i).le⟩ := Subtype.mk_lt_mk.mpr (hs.γ_pos i)
    exact (VariationalAnalysis.lipschitzWith_one_proximalOp
      h1i.1 h1i.2.1 h1i.2.2.1 hτ).continuous.comp
      ((PiLp.continuous_apply 2 (AgentSpace d) i).comp (primalProj d m).continuous)
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ CouplingSpace m)).comp
      (continuous_pi fun i ↦ ?_)
    exact (ProperCone.nonnegOrthant (Fin m)).continuous_proj.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ CouplingSpace m) i).comp
        (dualProj d m).continuous)

/-- Fixed points of `warpedResolvent G s` coincide with zeros of `distributedSubdiffOp G`. -/
theorem warpedResolvent_eq_self_iff {G : CoupledCompositeGame N d m} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) {z : PrimalDualSpace d m} :
    warpedResolvent G s z = z ↔ z ∈ MonotoneOperator.zeroSet (distributedSubdiffOp G) := by
  rw [eq_comm, eq_warpedResolvent_iff h1 hs, sub_self, map_zero, MonotoneOperator.mem_zeroSet_iff]

end WarpedResolventFormula

/-! ### Monotone-inclusion residual characterizations -/

section InclusionResiduals

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Nonnegativity $0 \le r_\Psi(x)$ of the $\Psi$-norm residual `metricResidualPsi`. -/
theorem metricResidualPsi_nonneg {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ}
    {s : AgentStepSizes N} (x : PrimalDualSpace d m) : 0 ≤ metricResidualPsi G W s x := by
  rw [metricResidualPsi_def]; exact MonotoneOperator.metricNorm_nonneg (precondOp d m s) _

/-- Nonnegativity of the unweighted Euclidean residual `euclResidualPsi`. -/
theorem euclResidualPsi_nonneg {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ}
    {s : AgentStepSizes N} (x : PrimalDualSpace d m) : 0 ≤ euclResidualPsi G W s x := by
  rw [euclResidualPsi_def]; exact norm_nonneg _

/-- Lower spectral comparison $\sqrt{\lambda_{\min}(\Psi)}\,\|x - \mathrm{J}_{\Psi^{-1} T}(x -
\Psi^{-1} V(x))\| \le r_\Psi(x)$ between `euclResidualPsi` and `metricResidualPsi`. -/
theorem sqrt_minEigenvalue_mul_euclResidualPsi_le_metricResidualPsi [NeZero N]
    {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (hs : s.IsPositive) (x : PrimalDualSpace d m) :
    Real.sqrt s.minEigenvalue * euclResidualPsi G W s x ≤ metricResidualPsi G W s x := by
  rw [euclResidualPsi_def, metricResidualPsi_def]
  exact MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm (isMetricOperator_precondOp hs) _

/-- Upper spectral comparison $r_\Psi(x) \le \sqrt{\lambda_{\max}(\Psi)}\,\|x -
\mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\|$ between `metricResidualPsi` and
`euclResidualPsi`. -/
theorem metricResidualPsi_le_sqrt_maxEigenvalue_mul_euclResidualPsi [NeZero N]
    {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (hs : s.IsPositive) (x : PrimalDualSpace d m) :
    metricResidualPsi G W s x ≤ Real.sqrt s.maxEigenvalue * euclResidualPsi G W s x := by
  rw [metricResidualPsi_def, euclResidualPsi_def]
  exact MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm (isMetricOperator_precondOp hs) _

private lemma sub_warpedResolvent_forward_eq_zero_iff {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) {x : PrimalDualSpace d m} :
    x - warpedResolvent G s (x - invPrecondOp d m s (distributedForwardOp G W x)) = 0 ↔
      x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W) := by
  rw [sub_eq_zero, eq_warpedResolvent_iff h1 hs, sub_sub_cancel_left, map_neg,
    precondOp_invPrecondOp hs, mem_zeroSet_distributedInclusionOp_iff]

/-- Residual zero characterization: for positive step sizes and Standing Assumption 1,
$r_\Psi(x) = 0 \iff x \in \mathrm{zer}(V + T)$. -/
theorem metricResidualPsi_eq_zero_iff_mem_zeroSet {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) {x : PrimalDualSpace d m} :
    metricResidualPsi G W s x = 0 ↔
      x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W) := by
  obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_precondOp (d := d) (m := m) hs
  rw [metricResidualPsi_def, MonotoneOperator.metricNorm_eq_zero_iff hM,
    sub_warpedResolvent_forward_eq_zero_iff h1 hs]

/-- Euclidean residual zero characterization: for positive step sizes and Standing Assumption 1,
$\|x - \mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\| = 0 \iff x \in \mathrm{zer}(V + T)$. -/
theorem euclResidualPsi_eq_zero_iff_mem_zeroSet {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
    (h1 : G.IsStandingAssumption1) (hs : s.IsPositive) {x : PrimalDualSpace d m} :
    euclResidualPsi G W s x = 0 ↔
      x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W) := by
  rw [euclResidualPsi_def, norm_eq_zero, sub_warpedResolvent_forward_eq_zero_iff h1 hs]

/-- Continuity of the distributed forward operator `distributedForwardOp G W` under Standing
Assumption 4. -/
theorem continuous_distributedForwardOp {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} (h4 : G.IsStandingAssumption4 ℓ) :
    Continuous (distributedForwardOp G W) := by
  rw [funext (distributedForwardOp_def G W)]
  exact continuous_mkPrimalDual
    ((h4.continuous.comp (primalProj d m).continuous).add
      (G.blockCouplingMap.adjoint.continuous.comp (dualProj d m).continuous))
    ((tensorizedLaplacian W m).continuous.comp (dualProj d m).continuous)
    ((continuous_const.add
        ((tensorizedLaplacian W m).continuous.comp
          ((dualProj d m).continuous.sub (auxProj d m).continuous))).sub
      (G.blockCouplingMap.continuous.comp (primalProj d m).continuous))

/-- Continuity of the $\Psi$-norm residual `metricResidualPsi G W s` under Standing Assumptions 1
and 4 and positive step sizes. -/
theorem continuous_metricResidualPsi {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N} {ℓ : ℝ≥0}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) :
    Continuous (metricResidualPsi G W s) := by
  rw [funext (metricResidualPsi_def G W s)]
  exact (MonotoneOperator.continuous_metricNorm (precondOp d m s)).comp
    (continuous_id.sub ((continuous_warpedResolvent h1 hs).comp
      (continuous_id.sub ((invPrecondOp d m s).continuous.comp
        (continuous_distributedForwardOp h4)))))

/-- Continuity of the unweighted Euclidean residual `euclResidualPsi G W s` under Standing
Assumptions 1 and 4 and positive step sizes. -/
theorem continuous_euclResidualPsi {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N} {ℓ : ℝ≥0}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive) :
    Continuous (euclResidualPsi G W s) := by
  rw [funext (euclResidualPsi_def G W s)]
  exact continuous_norm.comp
    (continuous_id.sub ((continuous_warpedResolvent h1 hs).comp
      (continuous_id.sub ((invPrecondOp d m s).continuous.comp
        (continuous_distributedForwardOp h4)))))

end InclusionResiduals

end Papers.arxiv_2103_13115
