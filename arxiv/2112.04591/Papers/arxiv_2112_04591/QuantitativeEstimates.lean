module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Burger, "Variational Regularization in Inverse Problems and Machine Learning",
arXiv:2112.04591 (v1), https://arxiv.org/abs/2112.04591. Original paper copyright (c) 2021
Martin Burger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_04591.RegularizationBasics
public import Papers.arxiv_2112_04591.VariationalWellPosedness
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Quantitative Error Estimates, Source Conditions, Debiasing, and Bregman Iteration

This module formalizes Section 3.2 of Martin Burger, *"Variational Regularization in Inverse
Problems and Machine Learning"* (`arXiv:2112.04591v1`, `main.tex`,
lines 402--477):

1. **Bregman stability, range/source equivalence, and error estimates (Theorem 3.6, Lemma 3.7,
   Corollary 3.8, lines 408--437)**:
   - Stability of output values and symmetric Bregman distances under data perturbations
     (`Papers.arxiv_2112_04591.bregman_stability_of_optimality`,
     `Papers.arxiv_2112_04591.bregman_stability_of_mem_tikhonovArgMin`).
   - Equivalence between the positive-parameter regularization range condition
     `Papers.arxiv_2112_04591.InPosRegRange (Papers.arxiv_2112_04591.tikhonovArgMin F J)` and
     the variational source condition $\exists z^* \in \mathcal{V},\, F^* z^* \in \partial J(u^*)$
     (`Papers.arxiv_2112_04591.inPosRegRange_tikhonovArgMin_iff_sourceCond`).
   - Deterministic and stochastic error bounds under the source condition
     (`Papers.arxiv_2112_04591.bregman_error_estimate_of_sourceCond`,
     `Papers.arxiv_2112_04591.symBregmanDist_le_of_sourceCond`,
     `Papers.arxiv_2112_04591.integral_symBregmanDist_le_of_sourceCond`).
2. **Higher-order and approximate source conditions (lines 443--455)**:
   - Resmerita's higher-order Bregman distance estimate under
     $p^* = F^* F \eta^* \in \partial J(u^*)$
     (`Papers.arxiv_2112_04591.resmerita_bregman_estimate_ereal`,
     `Papers.arxiv_2112_04591.resmerita_bregman_estimate`).
   - Distance function $D_\rho(p^*)$ (`Papers.arxiv_2112_04591.sourceDistFunc`) and dual
     approximate source measure $e_{\alpha,\nu}(p^*)$
     (`Papers.arxiv_2112_04591.dualApproxSourceMeasure`), together with the exact dual-norm
     identity (`Papers.arxiv_2112_04591.dualApproxSourceMeasure_norm_eq`) and a compiling
     counterexample (`Papers.arxiv_2112_04591.erratum_dual_approx_source_norm_counterexample`)
     for the missing factor $\frac{1}{2}$ and square in `main.tex` line 454.
3. **Bregman-face debiasing and Bregman iteration (lines 463--475)**:
   - Two-step Bregman-face debiasing (`Papers.arxiv_2112_04591.debiasArgMin`,
     `Papers.arxiv_2112_04591.data_discrepancy_le_of_mem_debiasArgMin`).
   - Exact equivalence between the shifted-data augmented Lagrangian iteration and the Bregman
     proximal iteration (`Papers.arxiv_2112_04591.bregmanStepArgMin`,
     `Papers.arxiv_2112_04591.bregmanStepArgMin_eq_tikhonovArgMin`,
     `Papers.arxiv_2112_04591.bregman_subgrad_update_mem_subdifferential`,
     `Papers.arxiv_2112_04591.bregman_residual_norm_le`).
4. **Infinite-dimensional intended-domain verification**:
   - Concrete instantiation on the compact diagonal operator $F(u)_k = u_k / (k + 1)$ on
     $\ell^2(\mathbb{N}, \mathbb{R})$ (`Papers.arxiv_2112_04591.l2_diagonal_sourceCond_witness`).

## Main declarations

- `Papers.arxiv_2112_04591.bregman_stability_of_optimality`,
  `Papers.arxiv_2112_04591.bregman_stability_of_mem_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.inPosRegRange_tikhonovArgMin_iff_sourceCond`,
  `Papers.arxiv_2112_04591.bregman_error_estimate_of_sourceCond`,
  `Papers.arxiv_2112_04591.symBregmanDist_le_of_sourceCond`,
  `Papers.arxiv_2112_04591.integral_symBregmanDist_le_of_sourceCond`.
- `Papers.arxiv_2112_04591.resmerita_bregman_estimate_ereal`,
  `Papers.arxiv_2112_04591.resmerita_bregman_estimate`,
  `Papers.arxiv_2112_04591.sourceDistFunc`,
  `Papers.arxiv_2112_04591.dualApproxSourceMeasure`,
  `Papers.arxiv_2112_04591.dualApproxSourceMeasure_norm_eq`,
  `Papers.arxiv_2112_04591.erratum_dual_approx_source_norm_counterexample`.
- `Papers.arxiv_2112_04591.debiasArgMin`,
  `Papers.arxiv_2112_04591.data_discrepancy_le_of_mem_debiasArgMin`,
  `Papers.arxiv_2112_04591.bregmanStepArgMin`,
  `Papers.arxiv_2112_04591.bregmanStepArgMin_eq_tikhonovArgMin`,
  `Papers.arxiv_2112_04591.bregman_subgrad_update_mem_subdifferential`,
  `Papers.arxiv_2112_04591.bregman_residual_norm_le`,
  `Papers.arxiv_2112_04591.l2_diagonal_sourceCond_witness`.

## Source correspondence

From `main.tex` (Section 3.2, lines 402--477):
- Theorem 3.6 (lines 408--413): `bregman_stability_of_optimality`,
  `bregman_stability_of_mem_tikhonovArgMin`.
- Lemma 3.7 (lines 416--420): `inPosRegRange_tikhonovArgMin_iff_sourceCond`,
  `inPosRegRange_tikhonovArgMin_iff_sourceCond_of_eq`.
- Corollary 3.8 and stochastic expectation bound (lines 426--437):
  `bregman_error_estimate_of_sourceCond`, `symBregmanDist_le_of_sourceCond`,
  `integral_symBregmanDist_le_of_sourceCond`.
- Resmerita's estimate (lines 443--444): `resmerita_bregman_estimate_ereal`,
  `resmerita_bregman_estimate`.
- Approximate source conditions (lines 449--455): `sourceDistFunc`, `dualApproxSourceMeasure`,
  `dualApproxSourceMeasure_norm_eq`, `erratum_dual_approx_source_norm_counterexample`.
- Debiasing and Bregman iteration (lines 463--475): `debiasArgMin`, `bregmanStepArgMin`,
  `bregmanStepArgMin_eq_tikhonovArgMin`, `bregman_subgrad_update_mem_subdifferential`,
  `bregman_residual_norm_le`.

## Formalization notes

One formula discrepancy in Section 3.2 of `arXiv:2112.04591v1` is repaired and documented:
1. **Dual approximate source measure for a Banach-space norm (`main.tex` line 454)**:
   When $J(u) = \|u\|$ on a real Banach space $\mathcal{U}$, its Fenchel conjugate $J^*$ is the
   indicator of the closed unit dual ball $\{q \in \mathcal{U}^* \mid \|q\|_* \le 1\}$, so for
   $\nu > 0$ and $\alpha > 0$ the infimum
   $e_{\alpha,\nu}(p^*) = \inf_{z \in \mathcal{V}} \bigl(\nu J^*(\nu^{-1}(F^* z - p^*)) +
   \frac{\alpha}{2}\|z\|^2\bigr)$ evaluates to
   $\frac{\alpha}{2} \bigl(\inf \{\|z\| \mid z \in \mathcal{V},\,
   \|F^* z - p^*\|_* \le \nu\}\bigr)^2$
   rather than $\alpha \inf \{\|z\| \mid z \in \mathcal{V},\, \|F^* z - p^*\|_* \le \nu\}$.
   On $\mathcal{U} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$, $J(u) = |u|$, $\alpha = 1$,
   $\nu = 1$, and $p^*(x) = 2x$, the left-hand side equals $1/2$ whereas the printed right-hand
   side equals $1$ (`Papers.arxiv_2112_04591.erratum_dual_approx_source_norm_counterexample`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04591

/-! ### Stability, Range Condition, and Source-Condition Error Estimates -/

section SourceConditionEstimates

/-- Bregman stability in optimality-condition form: if $u_\alpha$ and $\tilde{u}_\alpha$
satisfy the subdifferential optimality conditions $F^*(F u_\alpha - v) + \alpha p_\alpha = 0$ and
$F^*(F \tilde{u}_\alpha - \tilde{v}) + \alpha \tilde{p}_\alpha = 0$, then
$\frac{1}{2}\|F u_\alpha - F \tilde{u}_\alpha\|^2 + \alpha d_J^{p_\alpha, \tilde{p}_\alpha}
(u_\alpha, \tilde{u}_\alpha) \le \frac{1}{2}\|v - \tilde{v}\|^2$. -/
theorem bregman_stability_of_optimality {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {α : ℝ} {u_alpha u_tilde : 𝒰}
    {v_data v_tilde_data : 𝒱}
    {p_alpha p_tilde : StrongDual ℝ 𝒰}
    (hopt : hilbertBanachAdjoint F (F u_alpha - v_data) + α • p_alpha = 0)
    (hopt_tilde : hilbertBanachAdjoint F (F u_tilde - v_tilde_data) + α • p_tilde = 0) :
    (1 / 2 : ℝ) * ‖F u_alpha - F u_tilde‖ ^ 2 +
        α * symBregmanDist p_alpha p_tilde u_alpha u_tilde ≤
      (1 / 2 : ℝ) * ‖v_data - v_tilde_data‖ ^ 2 := by
  have hdiff : hilbertBanachAdjoint F ((F u_alpha - F u_tilde) - (v_data - v_tilde_data)) +
      α • (p_alpha - p_tilde) = 0 := by
    have hsub := congrArg₂ (· - ·) hopt hopt_tilde
    simp only [sub_self] at hsub
    rw [← hsub]
    ext w
    simp only [sub_apply, add_apply, smul_apply, hilbertBanachAdjoint_apply_apply, smul_eq_mul,
      inner_sub_right]
    ring
  have heq : ‖F u_alpha - F u_tilde‖ ^ 2 -
      inner ℝ (F u_alpha - F u_tilde) (v_data - v_tilde_data) +
      α * symBregmanDist p_alpha p_tilde u_alpha u_tilde = 0 := by
    have h0 := DFunLike.congr_fun hdiff (u_alpha - u_tilde)
    rw [add_apply, smul_apply, hilbertBanachAdjoint_apply_apply, map_sub, inner_sub_right,
      real_inner_self_eq_norm_sq, smul_eq_mul, zero_apply] at h0
    simpa [symBregmanDist_apply] using h0
  have hcs : inner ℝ (F u_alpha - F u_tilde) (v_data - v_tilde_data) ≤
      ‖F u_alpha - F u_tilde‖ * ‖v_data - v_tilde_data‖ :=
    real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖F u_alpha - F u_tilde‖ - ‖v_data - v_tilde_data‖)]

/-- Bregman stability for variational regularization minimizers: for $\alpha > 0$, any two
regularized solutions $u_\alpha \in \Phi_\alpha(v)$ and
$\tilde{u}_\alpha \in \Phi_\alpha(\tilde{v})$ admit optimal subgradients
$p_\alpha \in \partial J(u_\alpha)$ and $\tilde{p}_\alpha \in \partial J(\tilde{u}_\alpha)$
satisfying
$\frac{1}{2}\|F u_\alpha - F \tilde{u}_\alpha\|^2 +
\alpha d_J^{p_\alpha, \tilde{p}_\alpha}(u_\alpha, \tilde{u}_\alpha) \le
\frac{1}{2}\|v - \tilde{v}\|^2$. -/
theorem bregman_stability_of_mem_tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v v_tilde : 𝒱} {u_alpha u_tilde : 𝒰}
    (hu : u_alpha ∈ tikhonovArgMin F J α v)
    (hu_tilde : u_tilde ∈ tikhonovArgMin F J α v_tilde) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha,
      ∃ p_tilde ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_tilde,
        (1 / 2 : ℝ) * ‖F u_alpha - F u_tilde‖ ^ 2 +
            α * symBregmanDist p_alpha p_tilde u_alpha u_tilde ≤
          (1 / 2 : ℝ) * ‖v - v_tilde‖ ^ 2 := by
  obtain ⟨p_alpha, hp_alpha, hopt⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu
  obtain ⟨p_tilde, hp_tilde, hopt_tilde⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu_tilde
  exact ⟨p_alpha, hp_alpha, p_tilde, hp_tilde,
    bregman_stability_of_optimality (u_alpha := u_alpha) (u_tilde := u_tilde) hopt hopt_tilde⟩

/-- Equivalence between range and source conditions: an element $u^* \in \mathcal{U}$ satisfies
the positive-parameter range condition $u^* \in \Phi_\alpha(v_\alpha^*)$ for all $\alpha > 0$ if
and only if it satisfies the source condition
$\exists z^* \in \mathcal{V},\, F^* z^* \in \partial J(u^*)$. -/
theorem inPosRegRange_tikhonovArgMin_iff_sourceCond {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    (u_star : 𝒰) :
    InPosRegRange (tikhonovArgMin F J) u_star ↔
      ∃ z_star : 𝒱,
        hilbertBanachAdjoint F z_star ∈
          TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star := by
  constructor
  · intro hrange
    obtain ⟨v₁, hv₁⟩ := hrange 1 zero_lt_one
    obtain ⟨p₁, hp₁, hopt₁⟩ :=
      exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top zero_lt_one hv₁
    refine ⟨v₁ - F u_star, ?_⟩
    have hp_eq : hilbertBanachAdjoint F (v₁ - F u_star) = p₁ := by
      have h0 := congrArg (fun q : StrongDual ℝ 𝒰 ↦ q - hilbertBanachAdjoint F (F u_star - v₁))
        hopt₁
      rw [one_smul, add_sub_cancel_left, zero_sub] at h0
      rw [h0, ← map_neg, neg_sub]
    rwa [hp_eq]
  · rintro ⟨z_star, hz⟩ α hα
    refine ⟨F u_star + α • z_star, mem_tikhonovArgMin_of_subdifferential hα hz ?_⟩
    have hsub : F u_star - (F u_star + α • z_star) = (-α) • z_star := by
      rw [sub_add_cancel_left, neg_smul]
    rw [hsub, map_smul, neg_smul, neg_add_cancel]

/-- Range-to-source equivalence with explicit noiseless data $v^* = F u^*$: under $v^* = F u^*$,
$u^*$ satisfies the range condition if and only if $\exists z^* \in \mathcal{V}$ with
$F^* z^* \in \partial J(u^*)$, in which case $u^* \in \Phi_\alpha(v^* + \alpha z^*)$ for all
$\alpha > 0$. -/
theorem inPosRegRange_tikhonovArgMin_iff_sourceCond_of_eq {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {u_star : 𝒰} {v_star : 𝒱} (hv_star : F u_star = v_star) :
    InPosRegRange (tikhonovArgMin F J) u_star ↔
      ∃ z_star : 𝒱,
        hilbertBanachAdjoint F z_star ∈
            TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star ∧
          ∀ {α : ℝ}, 0 < α → u_star ∈ tikhonovArgMin F J α (v_star + α • z_star) := by
  rw [inPosRegRange_tikhonovArgMin_iff_sourceCond hJ_conv hJ_bot hJ_top u_star]
  refine ⟨fun ⟨z_star, hz⟩ ↦ ⟨z_star, hz, fun {α} hα ↦ ?_⟩, fun ⟨z_star, hz, _⟩ ↦ ⟨z_star, hz⟩⟩
  rw [← hv_star]
  refine mem_tikhonovArgMin_of_subdifferential hα hz ?_
  have hsub : F u_star - (F u_star + α • z_star) = (-α) • z_star := by
    rw [sub_add_cancel_left, neg_smul]
  rw [hsub, map_smul, neg_smul, neg_add_cancel]

/-- Source-condition Bregman error estimate in optimality-condition form: if $v^* = F u^*$ and
$u_\alpha$ satisfies $F^*(F u_\alpha - v) + \alpha p_\alpha = 0$, then for any
$z^* \in \mathcal{V}$,
$\frac{1}{2}\|F u_\alpha - F u^*\|^2 + \alpha d_J^{p_\alpha, F^* z^*}(u_\alpha, u^*) \le
\|v - v^*\|^2 + \alpha^2 \|z^*\|^2$. -/
theorem bregman_error_estimate_of_optimality {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {α : ℝ} {v : 𝒱} {u_alpha u_star : 𝒰} {v_star z_star : 𝒱}
    {p_alpha : StrongDual ℝ 𝒰}
    (hv_star : F u_star = v_star)
    (hopt : hilbertBanachAdjoint F (F u_alpha - v) + α • p_alpha = 0) :
    (1 / 2 : ℝ) * ‖F u_alpha - F u_star‖ ^ 2 +
        α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      ‖v - v_star‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
  let v_alpha_star : 𝒱 := v_star + α • z_star
  have hopt_star :
      hilbertBanachAdjoint F (F u_star - v_alpha_star) + α • hilbertBanachAdjoint F z_star = 0 := by
    have hsub : F u_star - v_alpha_star = (-α) • z_star := by
      simp only [v_alpha_star, hv_star, sub_add_cancel_left, neg_smul]
    rw [hsub, map_smul, neg_smul, neg_add_cancel]
  have hstab := bregman_stability_of_optimality (u_alpha := u_alpha) (u_tilde := u_star)
    hopt hopt_star
  have htri : ‖v - v_alpha_star‖ ≤ ‖v - v_star‖ + |α| * ‖z_star‖ := by
    have heq : v - v_alpha_star = (v - v_star) - α • z_star := by
      simp only [v_alpha_star]
      abel
    rw [heq]
    calc ‖(v - v_star) - α • z_star‖
        ≤ ‖v - v_star‖ + ‖α • z_star‖ := norm_sub_le _ _
      _ = ‖v - v_star‖ + |α| * ‖z_star‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : (1 / 2 : ℝ) * ‖v - v_alpha_star‖ ^ 2 ≤ ‖v - v_star‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
    have h1 : ‖v - v_alpha_star‖ ^ 2 ≤ (‖v - v_star‖ + |α| * ‖z_star‖) ^ 2 := by
      nlinarith [norm_nonneg (v - v_alpha_star), norm_nonneg (v - v_star),
        abs_nonneg α, norm_nonneg z_star]
    have h2 : (|α| * ‖z_star‖) ^ 2 = α ^ 2 * ‖z_star‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖v - v_star‖ - |α| * ‖z_star‖)]
  exact hstab.trans hsq

/-- Source-condition Bregman error estimate: let $u_\alpha \in \Phi_\alpha(v)$ with $\alpha > 0$
and let $v^* = F u^*$ with $u^*$ satisfying $p^* = F^* z^* \in \partial J(u^*)$.
Then there exists $p_\alpha \in \partial J(u_\alpha)$ such that
$0 \le d_J^{p_\alpha, p^*}(u_\alpha, u^*)$ and
$\frac{1}{2}\|F u_\alpha - F u^*\|^2 + \alpha d_J^{p_\alpha, p^*}(u_\alpha, u^*) \le
\|v - v^*\|^2 + \alpha^2 \|z^*\|^2$. -/
theorem bregman_error_estimate_of_sourceCond {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u_alpha u_star : 𝒰} {v_star z_star : 𝒱}
    (hv_star : F u_star = v_star)
    (hp_star : hilbertBanachAdjoint F z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star)
    (hu_alpha : u_alpha ∈ tikhonovArgMin F J α v) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha,
      0 ≤ symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ∧
      (1 / 2 : ℝ) * ‖F u_alpha - F u_star‖ ^ 2 +
          α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
        ‖v - v_star‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
  obtain ⟨p_alpha, hp_alpha, hopt⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu_alpha
  exact ⟨p_alpha, hp_alpha, symBregmanDist_nonneg hp_star hp_alpha,
    bregman_error_estimate_of_optimality hv_star hopt⟩

/-- Symmetric Bregman distance rate for $\alpha > 0$:
$0 \le d_J^{p_\alpha, p^*}(u_\alpha, u^*) \le \frac{\|v - v^*\|^2}{\alpha} + \alpha \|z^*\|^2$. -/
theorem symBregmanDist_le_of_sourceCond {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u_alpha u_star : 𝒰} {v_star z_star : 𝒱}
    (hv_star : F u_star = v_star)
    (hp_star : hilbertBanachAdjoint F z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star)
    (hu_alpha : u_alpha ∈ tikhonovArgMin F J α v) :
    ∃ p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha,
      0 ≤ symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ∧
      symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
        ‖v - v_star‖ ^ 2 / α + α * ‖z_star‖ ^ 2 := by
  obtain ⟨p_alpha, hp_alpha, hnonneg, hbound⟩ :=
    bregman_error_estimate_of_sourceCond hJ_conv hJ_bot hJ_top hα hv_star hp_star hu_alpha
  refine ⟨p_alpha, hp_alpha, hnonneg, ?_⟩
  have h1 : α * symBregmanDist p_alpha (hilbertBanachAdjoint F z_star) u_alpha u_star ≤
      ‖v - v_star‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
    nlinarith [sq_nonneg ‖F u_alpha - F u_star‖]
  have h2 := (le_div_iff₀' hα).mpr h1
  rw [add_div] at h2
  have hα0 : α ≠ 0 := hα.ne'
  have h3 : (α ^ 2 * ‖z_star‖ ^ 2) / α = α * ‖z_star‖ ^ 2 := by
    rw [sq, mul_assoc, mul_div_cancel_left₀ _ hα0]
  linarith

/-- Stochastic bias-variance Bregman bound: for random noisy data $v : \Omega \to \mathcal{V}$ on
a probability space $(\Omega, \mathcal{F}, \mathbb{P})$ with finite noise variance
$\mathbb{E}[\|v - v^*\|^2] < \infty$, the expected symmetric Bregman distance satisfies
$\mathbb{E}[d_J^{p_\alpha, p^*}(u_\alpha, u^*)] \le
\frac{\mathbb{E}[\|v - v^*\|^2]}{\alpha} + \alpha \|z^*\|^2$. -/
theorem integral_symBregmanDist_le_of_sourceCond {Ω 𝒰 𝒱 : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    {α : ℝ} (hα : 0 < α) {v : Ω → 𝒱} {u_alpha : Ω → 𝒰} {p_alpha : Ω → StrongDual ℝ 𝒰}
    {u_star : 𝒰} {v_star z_star : 𝒱}
    (hv_star : F u_star = v_star)
    (hp_star : hilbertBanachAdjoint F z_star ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star)
    (hp_alpha : ∀ ω : Ω,
      p_alpha ω ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J (u_alpha ω))
    (hopt : ∀ ω : Ω, hilbertBanachAdjoint F (F (u_alpha ω) - v ω) + α • p_alpha ω = 0)
    (hv_int : MeasureTheory.Integrable (fun ω : Ω ↦ ‖v ω - v_star‖ ^ 2))
    (hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω : Ω ↦ symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star)) :
    MeasureTheory.Integrable
        (fun ω : Ω ↦
          symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star) ∧
      (∫ ω : Ω, symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star) ≤
        (∫ ω : Ω, ‖v ω - v_star‖ ^ 2) / α + α * ‖z_star‖ ^ 2 := by
  have hpt : ∀ ω : Ω,
      symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star ≤
        ‖v ω - v_star‖ ^ 2 / α + α * ‖z_star‖ ^ 2 := by
    intro ω
    have hbound := bregman_error_estimate_of_optimality (z_star := z_star)
      hv_star (hopt ω)
    have h1 : α * symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star ≤
        ‖v ω - v_star‖ ^ 2 + α ^ 2 * ‖z_star‖ ^ 2 := by
      nlinarith [sq_nonneg ‖F (u_alpha ω) - F u_star‖]
    have h2 := (le_div_iff₀' hα).mpr h1
    rw [add_div] at h2
    have hα0 : α ≠ 0 := hα.ne'
    have h3 : (α ^ 2 * ‖z_star‖ ^ 2) / α = α * ‖z_star‖ ^ 2 := by
      rw [sq, mul_assoc, mul_div_cancel_left₀ _ hα0]
    linarith
  have hrhs_int : MeasureTheory.Integrable
      (fun ω : Ω ↦ ‖v ω - v_star‖ ^ 2 / α + α * ‖z_star‖ ^ 2) :=
    (hv_int.div_const α).add (MeasureTheory.integrable_const _)
  have hlhs_int : MeasureTheory.Integrable
      (fun ω : Ω ↦ symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star) :=
    hrhs_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (symBregmanDist_nonneg hp_star (hp_alpha ω))]
      exact hpt ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω : Ω, symBregmanDist (p_alpha ω) (hilbertBanachAdjoint F z_star) (u_alpha ω) u_star
      ≤ ∫ ω : Ω, (‖v ω - v_star‖ ^ 2 / α + α * ‖z_star‖ ^ 2) :=
        MeasureTheory.integral_mono hlhs_int hrhs_int hpt
    _ = (∫ ω : Ω, ‖v ω - v_star‖ ^ 2 / α) + ∫ _ : Ω, α * ‖z_star‖ ^ 2 :=
        MeasureTheory.integral_add (hv_int.div_const α) (MeasureTheory.integrable_const _)
    _ = (∫ ω : Ω, ‖v ω - v_star‖ ^ 2) / α + α * ‖z_star‖ ^ 2 := by
        rw [MeasureTheory.integral_div]
        simp [MeasureTheory.measureReal_def]

end SourceConditionEstimates

/-! ### Higher-Order and Approximate Source Conditions -/

section HigherOrderAndApproximateSource

/-- Higher-order Bregman error estimate (`EReal` form): under the stronger source condition
$p^* = F^*(F \eta^*) \in \partial J(u^*)$ with $v^* = F u^*$ and $\alpha > 0$, any
$u_\alpha \in \Phi_\alpha(v)$ satisfies
$d_J^{p^*}(u_\alpha, u^*) \le
d_J^{p^*}(u^* - \alpha \eta^*, u^*) + \frac{\|v - v^*\|^2}{2\alpha}$. -/
theorem resmerita_bregman_estimate_ereal {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u_alpha u_star eta_star : 𝒰} {v_star : 𝒱}
    (hv_star : F u_star = v_star)
    (hp_star : hilbertBanachAdjoint F (F eta_star) ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star)
    (hu_alpha : u_alpha ∈ tikhonovArgMin F J α v) :
    bregmanDist J (hilbertBanachAdjoint F (F eta_star)) u_alpha u_star ≤
      bregmanDist J (hilbertBanachAdjoint F (F eta_star)) (u_star - α • eta_star) u_star +
        (((‖v - v_star‖ ^ 2 / (2 * α) : ℝ) : EReal)) := by
  let p_star := hilbertBanachAdjoint F (F eta_star)
  let u_approx := u_star - α • eta_star
  rcases eq_or_ne (J u_approx) ⊤ with htop | happrox_top
  · have hbot : J u_star ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp_star
    have hustop : J u_star ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp_star
    have hb_top : bregmanDist J p_star u_approx u_star = ⊤ := by
      rw [bregmanDist_apply, htop, ← EReal.coe_toReal hustop hbot, EReal.top_sub_coe,
        EReal.top_sub_coe]
    rw [hb_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · have hmin := (mem_tikhonovArgMin_iff.mp hu_alpha) u_approx
    simp only [tikhonovFunctional_apply] at hmin
    have hbot : ∀ w : 𝒰, J w ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp_star
    have hustop : J u_star ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp_star
    have hualpha_top : J u_alpha ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hα,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmin
      rw [← EReal.coe_toReal happrox_top (hbot u_approx), ← EReal.coe_mul, ← EReal.coe_add] at hmin
      exact EReal.coe_ne_top _ hmin
    rw [← EReal.coe_toReal hualpha_top (hbot u_alpha),
      ← EReal.coe_toReal happrox_top (hbot u_approx), ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    rw [bregmanDist_eq_coe_of_ne_top hp_star hualpha_top,
      bregmanDist_eq_coe_of_ne_top hp_star happrox_top, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hp1 : p_star (u_alpha - u_star) = inner ℝ (F u_alpha - v_star) (F eta_star) := by
      dsimp only [p_star]
      rw [hilbertBanachAdjoint_apply_apply, map_sub, hv_star]
    have hp2 : p_star (u_approx - u_star) = -α * ‖F eta_star‖ ^ 2 := by
      have hsub : u_approx - u_star = (-α) • eta_star := by
        simp only [u_approx, sub_sub_cancel_left, neg_smul]
      rw [hsub, map_smul, smul_eq_mul, hilbertBanachAdjoint_apply_apply, real_inner_self_eq_norm_sq]
    have hF_approx : F u_approx - v = (v_star - v) - α • F eta_star := by
      simp only [u_approx, map_sub, map_smul, hv_star]
      abel
    have hF_alpha : F u_alpha - v = (F u_alpha - v_star) + (v_star - v) := by abel
    have hid :
        (1 / 2 : ℝ) * ‖(v_star - v) - α • F eta_star‖ ^ 2 - α ^ 2 * ‖F eta_star‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖(F u_alpha - v_star) + (v_star - v)‖ ^ 2 +
            α * inner ℝ (F u_alpha - v_star) (F eta_star)) =
        (1 / 2 : ℝ) * ‖v - v_star‖ ^ 2 -
          (1 / 2 : ℝ) * ‖(F u_alpha - v_star) + (v_star - v) + α • F eta_star‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev v v_star]
      simp only [inner_add_left, inner_smul_right]
      rw [real_inner_comm (v_star - v) (F u_alpha - v_star)]
      ring
    rw [hF_approx, hF_alpha] at hmin
    have hquad : α * ((J u_alpha).toReal - (J u_star).toReal -
          inner ℝ (F u_alpha - v_star) (F eta_star)) ≤
        α * ((J u_approx).toReal - (J u_star).toReal - (-α * ‖F eta_star‖ ^ 2)) +
          (1 / 2 : ℝ) * ‖v - v_star‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(F u_alpha - v_star) + (v_star - v) + α • F eta_star‖]
    rw [hp1, hp2]
    have hα0 : α ≠ 0 := hα.ne'
    have h1 := (le_div_iff₀' hα).mpr hquad
    rw [add_div, mul_div_cancel_left₀ _ hα0] at h1
    have hdiv_eq : ((1 / 2 : ℝ) * ‖v - v_star‖ ^ 2) / α = ‖v - v_star‖ ^ 2 / (2 * α) := by ring
    linarith

/-- Higher-order Bregman error estimate (real-valued form): when $J(u^* - \alpha \eta^*) < \infty$,
$J(u_\alpha)$ is finite and
$d_J^{p^*}(u_\alpha, u^*).\mathrm{toReal} \le
d_J^{p^*}(u^* - \alpha \eta^*, u^*).\mathrm{toReal} + \frac{\|v - v^*\|^2}{2\alpha}$. -/
theorem resmerita_bregman_estimate {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    {α : ℝ} (hα : 0 < α) {v : 𝒱} {u_alpha u_star eta_star : 𝒰} {v_star : 𝒱}
    (hv_star : F u_star = v_star)
    (hp_star : hilbertBanachAdjoint F (F eta_star) ∈
      TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_star)
    (hJ_approx : J (u_star - α • eta_star) ≠ ⊤)
    (hu_alpha : u_alpha ∈ tikhonovArgMin F J α v) :
    J u_alpha ≠ ⊤ ∧
      (bregmanDist J (hilbertBanachAdjoint F (F eta_star)) u_alpha u_star).toReal ≤
        (bregmanDist J (hilbertBanachAdjoint F (F eta_star))
          (u_star - α • eta_star) u_star).toReal + ‖v - v_star‖ ^ 2 / (2 * α) := by
  have hereal := resmerita_bregman_estimate_ereal hα hv_star hp_star hu_alpha
  let p_star := hilbertBanachAdjoint F (F eta_star)
  have hbot : ∀ w : 𝒰, J w ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp_star
  have hb_approx_top : bregmanDist J p_star (u_star - α • eta_star) u_star ≠ ⊤ := by
    rw [bregmanDist_eq_coe_of_ne_top hp_star hJ_approx]
    exact EReal.coe_ne_top _
  have hb_approx_bot : bregmanDist J p_star (u_star - α • eta_star) u_star ≠ ⊥ := by
    rw [bregmanDist_eq_coe_of_ne_top hp_star hJ_approx]
    exact EReal.coe_ne_bot _
  have hb_alpha_top : bregmanDist J p_star u_alpha u_star ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hereal
    rw [← EReal.coe_toReal hb_approx_top hb_approx_bot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hJ_alpha_top : J u_alpha ≠ ⊤ := by
    intro htop
    have hustop : J u_star ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp_star
    apply hb_alpha_top
    rw [bregmanDist_apply, htop, ← EReal.coe_toReal hustop (hbot u_star), EReal.top_sub_coe,
      EReal.top_sub_coe]
  refine ⟨hJ_alpha_top, ?_⟩
  have hb_alpha_bot : bregmanDist J p_star u_alpha u_star ≠ ⊥ := by
    rw [bregmanDist_eq_coe_of_ne_top hp_star hJ_alpha_top]
    exact EReal.coe_ne_bot _
  rw [← EReal.coe_toReal hb_alpha_top hb_alpha_bot,
    ← EReal.coe_toReal hb_approx_top hb_approx_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hereal
  exact hereal

/-- Approximate source condition distance function
$D_\rho(p^*) = \inf \{ \|F^* z - p^*\| \mid z \in \mathcal{V},\, \|z\| \le \rho \}$. -/
noncomputable def sourceDistFunc {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (ρ : ℝ) (p_star : StrongDual ℝ 𝒰) : ℝ :=
  sInf ((fun z : 𝒱 ↦ ‖hilbertBanachAdjoint F z - p_star‖) '' Metric.closedBall (0 : 𝒱) ρ)

/-- Definitional unfolding of `Papers.arxiv_2112_04591.sourceDistFunc`. -/
lemma sourceDistFunc_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (ρ : ℝ) (p_star : StrongDual ℝ 𝒰) :
    sourceDistFunc F ρ p_star =
      sInf ((fun z : 𝒱 ↦ ‖hilbertBanachAdjoint F z - p_star‖) '' Metric.closedBall (0 : 𝒱) ρ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.sourceDistFunc`. -/
@[simp, grind =]
lemma sourceDistFunc_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (ρ : ℝ) (p_star : StrongDual ℝ 𝒰) :
    sourceDistFunc F ρ p_star =
      sInf ((fun z : 𝒱 ↦ ‖hilbertBanachAdjoint F z - p_star‖) '' Metric.closedBall (0 : 𝒱) ρ) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2112_04591.sourceDistFunc`. -/
theorem sourceDistFunc_nonneg {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (ρ : ℝ) (p_star : StrongDual ℝ 𝒰) :
    0 ≤ sourceDistFunc F ρ p_star := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

/-- Any $z \in \mathcal{V}$ with $\|z\| \le \rho$ bounds $D_\rho(p^*) \le \|F^* z - p^*\|$. -/
theorem sourceDistFunc_le_norm {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) {ρ : ℝ} {z : 𝒱} (hz : ‖z‖ ≤ ρ) (p_star : StrongDual ℝ 𝒰) :
    sourceDistFunc F ρ p_star ≤ ‖hilbertBanachAdjoint F z - p_star‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact norm_nonneg _

/-- When $p^* = F^* z^*$ with $\|z^*\| \le \rho$, the approximate source distance vanishes:
$D_\rho(p^*) = 0$. -/
theorem sourceDistFunc_eq_zero_of_sourceCond {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) {ρ : ℝ} {z_star : 𝒱} (hz : ‖z_star‖ ≤ ρ) :
    sourceDistFunc F ρ (hilbertBanachAdjoint F z_star) = 0 := by
  refine le_antisymm ?_ (sourceDistFunc_nonneg F ρ _)
  simpa using sourceDistFunc_le_norm F hz (hilbertBanachAdjoint F z_star)

/-- Dual approximate source condition measure
$e_{\alpha,\nu}(p^*) = \inf_{z \in \mathcal{V}} \bigl(\nu J^*(\nu^{-1}(F^* z - p^*)) +
\frac{\alpha}{2}\|z\|^2\bigr)$. -/
noncomputable def dualApproxSourceMeasure {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α ν : ℝ) (p_star : StrongDual ℝ 𝒰) : EReal :=
  ⨅ z : 𝒱, ((ν : EReal) *
    TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip J
      (ν⁻¹ • (hilbertBanachAdjoint F z - p_star)) +
    (((α / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `Papers.arxiv_2112_04591.dualApproxSourceMeasure`. -/
lemma dualApproxSourceMeasure_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α ν : ℝ) (p_star : StrongDual ℝ 𝒰) :
    dualApproxSourceMeasure F J α ν p_star =
      ⨅ z : 𝒱, ((ν : EReal) *
        TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip J
          (ν⁻¹ • (hilbertBanachAdjoint F z - p_star)) +
        (((α / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2112_04591.dualApproxSourceMeasure`. -/
@[simp, grind =]
lemma dualApproxSourceMeasure_apply {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α ν : ℝ) (p_star : StrongDual ℝ 𝒰) :
    dualApproxSourceMeasure F J α ν p_star =
      ⨅ z : 𝒱, ((ν : EReal) *
        TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip J
          (ν⁻¹ • (hilbertBanachAdjoint F z - p_star)) +
        (((α / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) := rfl

/-- For the Banach-space norm $J(u) = \|u\|$, the Fenchel conjugate $J^*(q)$ vanishes on the
closed unit dual ball $\|q\|_* \le 1$. -/
theorem fenchelConjugate_norm_eq_zero_of_norm_le_one {𝒰 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] {q : StrongDual ℝ 𝒰} (hq : ‖q‖ ≤ 1) :
    TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) q =
      0 := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (topDualPairing ℝ 𝒰).flip fun u ↦ ?_
    rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have h1 : q u ≤ ‖q‖ * ‖u‖ :=
      (le_abs_self (q u)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm q u)
    nlinarith [norm_nonneg u]
  · have h0 := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ 𝒰).flip
      (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) 0 q
    simpa [LinearMap.flip_apply, topDualPairing_apply] using h0

/-- For the Banach-space norm $J(u) = \|u\|$, the Fenchel conjugate $J^*(q)$ equals $+\infty$
outside the closed unit dual ball ($\|q\|_* > 1$). -/
theorem fenchelConjugate_norm_eq_top_of_one_lt_norm {𝒰 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] {q : StrongDual ℝ 𝒰} (hq : 1 < ‖q‖) :
    TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) q =
      ⊤ := by
  have hex : ∃ w : 𝒰, ‖w‖ < q w := by
    have hnot : ¬ ∀ u : 𝒰, ‖q u‖ ≤ 1 * ‖u‖ :=
      fun h ↦ hq.not_ge ((ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr h)
    push Not at hnot
    rcases hnot with ⟨u, hu⟩
    rw [one_mul, Real.norm_eq_abs] at hu
    rcases le_or_gt 0 (q u) with hqu | hqu
    · exact ⟨u, by rwa [abs_of_nonneg hqu] at hu⟩
    · refine ⟨-u, ?_⟩
      rw [norm_neg, map_neg]
      rwa [abs_of_neg hqu] at hu
  rcases hex with ⟨w, hw⟩
  have hdiff : 0 < q w - ‖w‖ := sub_pos.mpr hw
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot =>
    exact bot_lt_iff_ne_bot.mpr
      (TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ 𝒰).flip (x := (0 : 𝒰))
        (EReal.coe_ne_top _) q)
  | top => exact (lt_irrefl ⊤ hc).elim
  | coe M =>
    let t : ℝ := max ((M + 1) / (q w - ‖w‖)) 0
    have ht_nonneg : 0 ≤ t := le_max_right _ _
    have ht_ge : (M + 1) / (q w - ‖w‖) ≤ t := le_max_left _ _
    have hlt : (M : EReal) <
        (((topDualPairing ℝ 𝒰).flip (t • w) q : ℝ) : EReal) - ((‖t • w‖ : ℝ) : EReal) := by
      rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff,
        map_smul, norm_smul, Real.norm_of_nonneg ht_nonneg, smul_eq_mul, ← mul_sub]
      have hmul : M + 1 ≤ t * (q w - ‖w‖) := (div_le_iff₀ hdiff).mp ht_ge
      linarith
    exact hlt.trans_le
      (TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ 𝒰).flip
        (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) (t • w) q)

/-- Exact formula for `Papers.arxiv_2112_04591.dualApproxSourceMeasure` when $J(u) = \|u\|$ is
a Banach-space norm: for $\alpha \ge 0$, $\nu > 0$, and nonempty feasible set
$\{z \in \mathcal{V} \mid \|F^* z - p^*\|_* \le \nu\}$,
$e_{\alpha,\nu}(p^*) = \frac{\alpha}{2}
\bigl(\inf \{\|z\| \mid z \in \mathcal{V},\, \|F^* z - p^*\|_* \le \nu\}\bigr)^2$. -/
theorem dualApproxSourceMeasure_norm_eq {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) {α ν : ℝ} (hα : 0 ≤ α) (hν : 0 < ν) (p_star : StrongDual ℝ 𝒰)
    (hne : {z : 𝒱 | ‖hilbertBanachAdjoint F z - p_star‖ ≤ ν}.Nonempty) :
    dualApproxSourceMeasure F (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) α ν p_star =
      (((α / 2 : ℝ) *
        (sInf (norm '' {z : 𝒱 | ‖hilbertBanachAdjoint F z - p_star‖ ≤ ν})) ^ 2 : ℝ) : EReal) := by
  let S : Set 𝒱 := {z : 𝒱 | ‖hilbertBanachAdjoint F z - p_star‖ ≤ ν}
  let s₀ : ℝ := sInf (norm '' S)
  have hbdd : BddBelow (norm '' S) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
  have hs₀_nonneg : 0 ≤ s₀ := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg z
  have hconj_zero : ∀ z ∈ S,
      TauCeti.fenchelConjugate (topDualPairing ℝ 𝒰).flip (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal))
        (ν⁻¹ • (hilbertBanachAdjoint F z - p_star)) = 0 := by
    intro z hz
    refine fenchelConjugate_norm_eq_zero_of_norm_le_one ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le), inv_mul_le_iff₀ hν, mul_one]
    exact hz
  have hlower :
      (((α / 2 : ℝ) * s₀ ^ 2 : ℝ) : EReal) ≤
        dualApproxSourceMeasure F (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) α ν p_star := by
    refine le_iInf fun z ↦ ?_
    by_cases hzS : z ∈ S
    · rw [hconj_zero z hzS, mul_zero, zero_add, EReal.coe_le_coe_iff]
      have hs₀_le : s₀ ≤ ‖z‖ := csInf_le hbdd ⟨z, hzS, rfl⟩
      have hsq : s₀ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    · have hgt : ν < ‖hilbertBanachAdjoint F z - p_star‖ := lt_of_not_ge hzS
      have hq : 1 < ‖ν⁻¹ • (hilbertBanachAdjoint F z - p_star)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hν.le), lt_inv_mul_iff₀ hν, mul_one]
        exact hgt
      rw [fenchelConjugate_norm_eq_top_of_one_lt_norm hq, EReal.coe_mul_top_of_pos hν,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  refine le_antisymm ?_ hlower
  rcases hne with ⟨z₀, hz₀⟩
  have hne' : S.Nonempty := ⟨z₀, hz₀⟩
  have hne_bot :
      dualApproxSourceMeasure F (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) α ν p_star ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlower
  have hne_top :
      dualApproxSourceMeasure F (fun u : 𝒰 ↦ ((‖u‖ : ℝ) : EReal)) α ν p_star ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top ((α / 2 : ℝ) * ‖z₀‖ ^ 2)) ?_
    refine (iInf_le _ z₀).trans ?_
    rw [hconj_zero z₀ hz₀, mul_zero, zero_add]
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot, EReal.coe_add]
  let δ : ℝ := min 1 (ε / ((α / 2 : ℝ) * (2 * s₀ + 2) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨_, ⟨z, hzS, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt (hne'.image norm)
    (lt_add_of_pos_right s₀ hδ_pos)
  refine (iInf_le _ z).trans ?_
  simp only [hconj_zero z hzS, mul_zero, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / ((α / 2 : ℝ) * (2 * s₀ + 2) + 1) := min_le_right _ _
  have hdenom_pos : 0 < (α / 2 : ℝ) * (2 * s₀ + 2) + 1 := by positivity
  have hmul : δ * ((α / 2 : ℝ) * (2 * s₀ + 2) + 1) ≤ ε :=
    (le_div_iff₀ hdenom_pos).mp hδ_le2
  have hnorm_sq : ‖z‖ ^ 2 ≤ (s₀ + δ) ^ 2 := by
    nlinarith [norm_nonneg z]
  have hsq_diff : (s₀ + δ) ^ 2 - s₀ ^ 2 ≤ δ * (2 * s₀ + 2) := by
    nlinarith [sq_nonneg δ]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ α / 2),
    mul_le_mul_of_nonneg_left hsq_diff (by positivity : 0 ≤ α / 2)]

/-- Counterexample for the Banach-space norm formula for $e_{\alpha,\nu}(p^*)$: on
$\mathcal{U} = \mathcal{V} = \mathbb{R}$ with $F = \mathrm{id}$, $J(u) = |u|$, $\alpha = 1$,
$\nu = 1$, and $p^*(x) = 2x$, the feasible set
$\{z \in \mathbb{R} \mid \|F^* z - p^*\|_* \le 1\} = [1, 3]$ has minimal norm $1$, so
$\alpha \inf \{\|z\| \mid \|F^* z - p^*\|_* \le \nu\}$ equals $1$ whereas $e_{1,1}(p^*) = 1/2$. -/
theorem erratum_dual_approx_source_norm_counterexample :
    let F : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let J : ℝ → EReal := fun u : ℝ ↦ ((‖u‖ : ℝ) : EReal)
    let p_star : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let S : Set ℝ := {z : ℝ | ‖hilbertBanachAdjoint F z - p_star‖ ≤ 1}
    S.Nonempty ∧
      dualApproxSourceMeasure F J 1 1 p_star = ((1 / 2 : ℝ) : EReal) ∧
      (1 : ℝ) * sInf (norm '' S) = 1 ∧
      dualApproxSourceMeasure F J 1 1 p_star ≠ (((1 : ℝ) * sInf (norm '' S) : ℝ) : EReal) := by
  dsimp only
  let F : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let J : ℝ → EReal := fun u : ℝ ↦ ((‖u‖ : ℝ) : EReal)
  let p_star : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let S : Set ℝ := {z : ℝ | ‖hilbertBanachAdjoint F z - p_star‖ ≤ 1}
  have hS_eq : S = Set.Icc (1 : ℝ) 3 := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_Icc]
    have hnorm : ‖hilbertBanachAdjoint F z - p_star‖ = |z - 2| := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
        simp only [sub_apply, hilbertBanachAdjoint_apply_apply, F, p_star,
          ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs]
        calc |z * x - 2 * x| = |(z - 2) * x| := by ring_nf
          _ ≤ |z - 2| * |x| := le_of_eq (abs_mul _ _)
      · have h1 := ContinuousLinearMap.le_opNorm (hilbertBanachAdjoint F z - p_star) (1 : ℝ)
        simpa [F, p_star, RCLike.inner_apply, conj_trivial, mul_one] using h1
    rw [hnorm, abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith
  have himg : norm '' S = Set.Icc (1 : ℝ) 3 := by
    rw [hS_eq]
    ext r
    simp only [Set.mem_image, Set.mem_Icc, Real.norm_eq_abs]
    refine ⟨?_, fun hr ↦ ⟨r, hr, abs_of_nonneg (by linarith)⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [abs_of_nonneg (by linarith)]
    exact hz
  have hsInf : sInf (norm '' S) = 1 := by
    rw [himg]
    exact csInf_Icc (by norm_num : (1 : ℝ) ≤ 3)
  have hne : S.Nonempty := ⟨2, by rw [hS_eq]; constructor <;> norm_num⟩
  have hmeas : dualApproxSourceMeasure F J 1 1 p_star = ((1 / 2 : ℝ) : EReal) := by
    rw [dualApproxSourceMeasure_norm_eq F zero_le_one zero_lt_one p_star hne, hsInf]
    norm_num
  refine ⟨hne, hmeas, by rw [hsInf, mul_one], ?_⟩
  rw [hmeas, hsInf, mul_one, ne_eq, EReal.coe_eq_coe_iff]
  norm_num

end HigherOrderAndApproximateSource

/-! ### Debiasing and Bregman Iteration -/

section DebiasingAndBregmanIteration

/-- Two-step Bregman-face debiasing operator: given a regularized solution $u_\alpha$ and an
optimality subgradient $p_\alpha \in \partial J(u_\alpha)$, minimize the unpenalized data
discrepancy $\frac{1}{2}\|F u - v\|^2$ over the Bregman face
$\{u \in \mathcal{U} \mid d_J^{p_\alpha}(u, u_\alpha) = 0\}$. -/
def debiasArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (p_alpha : StrongDual ℝ 𝒰) (u_alpha : 𝒰)
    (v : 𝒱) : Set 𝒰 :=
  {u : 𝒰 | bregmanDist J p_alpha u u_alpha = 0 ∧
    IsMinOn (fun w : 𝒰 ↦ (1 / 2 : ℝ) * ‖F w - v‖ ^ 2)
      {w : 𝒰 | bregmanDist J p_alpha w u_alpha = 0} u}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.debiasArgMin`. -/
lemma debiasArgMin_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (p_alpha : StrongDual ℝ 𝒰) (u_alpha : 𝒰) (v : 𝒱) :
    debiasArgMin F J p_alpha u_alpha v =
      {u : 𝒰 | bregmanDist J p_alpha u u_alpha = 0 ∧
        IsMinOn (fun w : 𝒰 ↦ (1 / 2 : ℝ) * ‖F w - v‖ ^ 2)
          {w : 𝒰 | bregmanDist J p_alpha w u_alpha = 0} u} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.debiasArgMin`. -/
@[simp, grind =]
lemma mem_debiasArgMin_iff {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {p_alpha : StrongDual ℝ 𝒰} {u_alpha u : 𝒰} {v : 𝒱} :
    u ∈ debiasArgMin F J p_alpha u_alpha v ↔
      bregmanDist J p_alpha u u_alpha = 0 ∧
        ∀ w : 𝒰, bregmanDist J p_alpha w u_alpha = 0 →
          (1 / 2 : ℝ) * ‖F u - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F w - v‖ ^ 2 :=
  Iff.rfl

/-- For $p_\alpha \in \partial J(u_\alpha)$, the global minimizers of
$u \mapsto d_J^{p_\alpha}(u, u_\alpha)$ form the zero-Bregman face
$\{u \in \mathcal{U} \mid d_J^{p_\alpha}(u, u_\alpha) = 0\}$. -/
theorem isMinOn_bregmanDist_univ_iff {𝒰 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    {J : 𝒰 → EReal} {p_alpha : StrongDual ℝ 𝒰} {u_alpha u : 𝒰}
    (hp : p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha) :
    IsMinOn (fun w : 𝒰 ↦ bregmanDist J p_alpha w u_alpha) Set.univ u ↔
      bregmanDist J p_alpha u u_alpha = 0 := by
  have hself : bregmanDist J p_alpha u_alpha u_alpha = 0 :=
    bregmanDist_self p_alpha (TauCeti.ne_bot_of_mem_subdifferential _ hp)
      (TauCeti.ne_top_of_mem_subdifferential _ hp)
  refine ⟨fun hmin ↦ ?_, fun h0 w _ ↦ ?_⟩
  · refine le_antisymm ?_ (bregmanDist_nonneg hp u)
    have h := hmin (mem_univ u_alpha)
    change bregmanDist J p_alpha u u_alpha ≤ bregmanDist J p_alpha u_alpha u_alpha at h
    rwa [hself] at h
  · dsimp only
    rw [h0]
    exact bregmanDist_nonneg hp w

/-- Any debiased solution $u \in \mathrm{debiasArgMin}(F, J, p_\alpha, u_\alpha, v)$ achieves
data discrepancy at most that of $u_\alpha$: $\frac{1}{2}\|F u - v\|^2 \le
\frac{1}{2}\|F u_\alpha - v\|^2$. -/
theorem data_discrepancy_le_of_mem_debiasArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {p_alpha : StrongDual ℝ 𝒰} {u_alpha u : 𝒰} {v : 𝒱}
    (hp : p_alpha ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_alpha)
    (hu : u ∈ debiasArgMin F J p_alpha u_alpha v) :
    (1 / 2 : ℝ) * ‖F u - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖F u_alpha - v‖ ^ 2 := by
  have hself : bregmanDist J p_alpha u_alpha u_alpha = 0 :=
    bregmanDist_self p_alpha (TauCeti.ne_bot_of_mem_subdifferential _ hp)
      (TauCeti.ne_top_of_mem_subdifferential _ hp)
  exact (mem_debiasArgMin_iff.mp hu).2 u_alpha hself

/-- One step of the Bregman proximal iteration:
$\arg\min_{u \in \mathcal{U}} \bigl(\frac{1}{2}\|F u - v\|^2 + \alpha d_J^{p^k}(u, u^k)\bigr)$. -/
def bregmanStepArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱)
    (p_k : StrongDual ℝ 𝒰) (u_k : 𝒰) : Set 𝒰 :=
  {u : 𝒰 | IsMinOn (fun w : 𝒰 ↦
    (((1 / 2 : ℝ) * ‖F w - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k w u_k)
    Set.univ u}

/-- Definitional unfolding of `Papers.arxiv_2112_04591.bregmanStepArgMin`. -/
lemma bregmanStepArgMin_def {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) (α : ℝ) (v : 𝒱) (p_k : StrongDual ℝ 𝒰) (u_k : 𝒰) :
    bregmanStepArgMin F J α v p_k u_k =
      {u : 𝒰 | IsMinOn (fun w : 𝒰 ↦
        (((1 / 2 : ℝ) * ‖F w - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k w u_k)
        Set.univ u} := rfl

/-- Membership characterization for `Papers.arxiv_2112_04591.bregmanStepArgMin`. -/
@[simp, grind =]
lemma mem_bregmanStepArgMin_iff {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {α : ℝ} {v : 𝒱} {p_k : StrongDual ℝ 𝒰} {u_k u : 𝒰} :
    u ∈ bregmanStepArgMin F J α v p_k u_k ↔
      ∀ w : 𝒰,
        (((1 / 2 : ℝ) * ‖F u - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k u u_k ≤
          (((1 / 2 : ℝ) * ‖F w - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k w u_k :=
  ⟨fun h w ↦ h (mem_univ w), fun h w _ ↦ h w⟩

/-- Equivalence of Bregman iteration formulations: whenever $\alpha > 0$, $p^k \in \partial J(u^k)$,
and $\alpha p^k = F^*(v^k - v)$, the Bregman proximal subproblem
$\arg\min_u \bigl(\frac{1}{2}\|F u - v\|^2 + \alpha d_J^{p^k}(u, u^k)\bigr)$ coincides with the
shifted-data Tikhonov subproblem $\Phi_\alpha(v^k) =
\arg\min_u \bigl(\frac{1}{2}\|F u - v^k\|^2 + \alpha J(u)\bigr)$. -/
theorem bregmanStepArgMin_eq_tikhonovArgMin {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    (F : 𝒰 →L[ℝ] 𝒱) (J : 𝒰 → EReal) {α : ℝ} (hα : 0 < α) (v v_k : 𝒱)
    {p_k : StrongDual ℝ 𝒰} {u_k : 𝒰}
    (hp_k : p_k ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_k)
    (hrel : α • p_k = hilbertBanachAdjoint F (v_k - v)) :
    bregmanStepArgMin F J α v p_k u_k = tikhonovArgMin F J α v_k := by
  have huk_bot : J u_k ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hp_k
  have huk_top : J u_k ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hp_k
  have hbot : ∀ w : 𝒰, J w ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential _ hp_k
  let c : ℝ := inner ℝ (v_k - v) (F u_k - v) - (1 / 2 : ℝ) * ‖v_k - v‖ ^ 2 - α * (J u_k).toReal
  have hshift : ∀ w : 𝒰,
      (((1 / 2 : ℝ) * ‖F w - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k w u_k =
        tikhonovFunctional F J α v_k w + (c : EReal) := by
    intro w
    rcases eq_or_ne (J w) ⊤ with hwt | hwt
    · have hb_top : bregmanDist J p_k w u_k = ⊤ := by
        rw [bregmanDist_apply, hwt, ← EReal.coe_toReal huk_top huk_bot, EReal.top_sub_coe,
          EReal.top_sub_coe]
      rw [hb_top, EReal.coe_mul_top_of_pos hα, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        tikhonovFunctional_apply, hwt, EReal.coe_mul_top_of_pos hα,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [tikhonovFunctional_apply, ← EReal.coe_toReal hwt (hbot w),
        bregmanDist_eq_coe_of_ne_top hp_k hwt, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hp_eval : α * p_k (w - u_k) = inner ℝ (v_k - v) (F w - F u_k) := by
        have h1 := DFunLike.congr_fun hrel (w - u_k)
        rw [smul_apply, smul_eq_mul, hilbertBanachAdjoint_apply_apply, real_inner_comm] at h1
        rwa [map_sub F w u_k] at h1
      have hFw : F w - v_k = (F w - v) - (v_k - v) := by abel
      have hinner_split :
          inner ℝ (F w - v) (v_k - v) =
            inner ℝ (v_k - v) (F w - F u_k) + inner ℝ (v_k - v) (F u_k - v) := by
        rw [real_inner_comm (v_k - v) (F w - v), ← inner_add_right]
        congr 1
        abel
      have hnorm_eq :
          ‖F w - v_k‖ ^ 2 =
            ‖F w - v‖ ^ 2 - 2 * inner ℝ (F w - v) (v_k - v) + ‖v_k - v‖ ^ 2 := by
        rw [hFw, norm_sub_sq_real]
      rw [hnorm_eq, hinner_split]
      dsimp only [c]
      linarith
  ext u
  simp only [mem_bregmanStepArgMin_iff, mem_tikhonovArgMin_iff, hshift]
  refine forall_congr' fun w ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
  have h1 := (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mpr h
  rwa [EReal.add_sub_cancel_right] at h1

/-- Subgradient update identity in Bregman iteration: if $\alpha > 0$, $\alpha p^k = F^*(v^k - v)$,
and $u^{k+1} \in \Phi_\alpha(v^k)$, then the updated subgradient
$p^{k+1} = p^k + \alpha^{-1} F^*(v - F u^{k+1})$ belongs to $\partial J(u^{k+1})$ and satisfies
$\alpha p^{k+1} = F^*(v^{k+1} - v)$ where $v^{k+1} = v^k + v - F u^{k+1}$. -/
theorem bregman_subgrad_update_mem_subdifferential {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰]
    [NormedSpace ℝ 𝒰] [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal}
    (hJ_conv : Convex ℝ {p : 𝒰 × ℝ | J p.1 ≤ (p.2 : EReal)})
    (hJ_bot : ∀ w : 𝒰, J w ≠ ⊥) (hJ_top : ∃ u₀ : 𝒰, J u₀ ≠ ⊤)
    {α : ℝ} (hα : 0 < α) {v v_k : 𝒱} {u_next : 𝒰} {p_k : StrongDual ℝ 𝒰}
    (hrel : α • p_k = hilbertBanachAdjoint F (v_k - v))
    (hu_next : u_next ∈ tikhonovArgMin F J α v_k) :
    let p_next := p_k + α⁻¹ • hilbertBanachAdjoint F (v - F u_next)
    let v_next := v_k + v - F u_next
    p_next ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_next ∧
      α • p_next = hilbertBanachAdjoint F (v_next - v) := by
  dsimp only
  have hα0 : α ≠ 0 := hα.ne'
  have hpk_eq : p_k = α⁻¹ • hilbertBanachAdjoint F (v_k - v) := by
    have h0 := congrArg (α⁻¹ • ·) hrel
    rw [smul_smul, inv_mul_cancel₀ hα0, one_smul] at h0
    exact h0
  have hp_next_eq :
      p_k + α⁻¹ • hilbertBanachAdjoint F (v - F u_next) =
        α⁻¹ • hilbertBanachAdjoint F (v_k - F u_next) := by
    rw [hpk_eq, ← smul_add, ← map_add]
    congr 2
    abel
  have hrel_next :
      α • (p_k + α⁻¹ • hilbertBanachAdjoint F (v - F u_next)) =
        hilbertBanachAdjoint F ((v_k + v - F u_next) - v) := by
    rw [hp_next_eq, smul_smul, mul_inv_cancel₀ hα0, one_smul]
    congr 1
    abel
  refine ⟨?_, hrel_next⟩
  obtain ⟨q, hq, hopt⟩ :=
    exists_subdifferential_of_mem_tikhonovArgMin hJ_conv hJ_bot hJ_top hα hu_next
  have hq_eq : α⁻¹ • hilbertBanachAdjoint F (v_k - F u_next) = q := by
    have h0 := congrArg (α⁻¹ • ·) hopt
    rw [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hα0, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    rw [h1, ← smul_neg, ← map_neg, neg_sub]
  rwa [hp_next_eq, hq_eq]

/-- Monotonicity of the data residual along a Bregman iteration step: if $\alpha \ge 0$,
$p^k \in \partial J(u^k)$, and $u^{k+1} \in \mathrm{bregmanStepArgMin}(F, J, \alpha, v, p^k, u^k)$,
then $\|F u^{k+1} - v\| \le \|F u^k - v\|$. -/
theorem bregman_residual_norm_le {𝒰 𝒱 : Type*} [NormedAddCommGroup 𝒰] [NormedSpace ℝ 𝒰]
    [NormedAddCommGroup 𝒱] [InnerProductSpace ℝ 𝒱]
    {F : 𝒰 →L[ℝ] 𝒱} {J : 𝒰 → EReal} {α : ℝ} (hα : 0 ≤ α) {v : 𝒱}
    {p_k : StrongDual ℝ 𝒰} {u_k u_next : 𝒰}
    (hp_k : p_k ∈ TauCeti.subdifferential (topDualPairing ℝ 𝒰).flip J u_k)
    (hu_next : u_next ∈ bregmanStepArgMin F J α v p_k u_k) :
    ‖F u_next - v‖ ≤ ‖F u_k - v‖ := by
  have hmin := (mem_bregmanStepArgMin_iff.mp hu_next) u_k
  have hself : bregmanDist J p_k u_k u_k = 0 :=
    bregmanDist_self p_k (TauCeti.ne_bot_of_mem_subdifferential _ hp_k)
      (TauCeti.ne_top_of_mem_subdifferential _ hp_k)
  have hb_nonneg : 0 ≤ (α : EReal) * bregmanDist J p_k u_next u_k :=
    mul_nonneg (EReal.coe_nonneg.mpr hα) (bregmanDist_nonneg hp_k u_next)
  have hle : (((1 / 2 : ℝ) * ‖F u_next - v‖ ^ 2 : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖F u_k - v‖ ^ 2 : ℝ) : EReal) := by
    calc (((1 / 2 : ℝ) * ‖F u_next - v‖ ^ 2 : ℝ) : EReal)
        = (((1 / 2 : ℝ) * ‖F u_next - v‖ ^ 2 : ℝ) : EReal) + 0 := (add_zero _).symm
      _ ≤ (((1 / 2 : ℝ) * ‖F u_next - v‖ ^ 2 : ℝ) : EReal) +
            (α : EReal) * bregmanDist J p_k u_next u_k := add_le_add_right hb_nonneg _
      _ ≤ (((1 / 2 : ℝ) * ‖F u_k - v‖ ^ 2 : ℝ) : EReal) + (α : EReal) * bregmanDist J p_k u_k u_k :=
          hmin
      _ = (((1 / 2 : ℝ) * ‖F u_k - v‖ ^ 2 : ℝ) : EReal) := by rw [hself, mul_zero, add_zero]
  rw [EReal.coe_le_coe_iff] at hle
  nlinarith [norm_nonneg (F u_next - v), norm_nonneg (F u_k - v)]

end DebiasingAndBregmanIteration

/-! ### Infinite-Dimensional Intended-Domain Witness -/

section InfiniteDimensionalWitness

/-- Intended-domain witness on $\mathcal{U} = \mathcal{V} = \ell^2(\mathbb{N}, \mathbb{R})$ with
the compact diagonal forward operator $(F u)_k = \frac{1}{k+1} u_k$, quadratic penalty
$J(u) = \frac{1}{2}\|u\|^2$, and source element $u^* = e_0$: verifies that the standing convexity,
properness, range-condition, source-condition, and error-estimate hypotheses are jointly inhabited
on an infinite-dimensional ill-posed inverse problem. -/
theorem l2_diagonal_sourceCond_witness :
    let d : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
      lp.ofAntitone ℝ (c := fun k : ℕ ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩) (fun m n hmn ↦ by
        change 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1))
    let F : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM d
    let J : lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
      fun u ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)
    let u_star : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | J p.1 ≤ (p.2 : EReal)} ∧
      (∀ w, J w ≠ ⊥) ∧ (∃ u₀, J u₀ ≠ ⊤) ∧
      InPosRegRange (tikhonovArgMin F J) u_star ∧
      (∃ z_star, hilbertBanachAdjoint F z_star ∈
        TauCeti.subdifferential (topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).flip J u_star) := by
  dsimp only
  let c : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hc : Antitone c := fun m n hmn ↦ by
    change 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  let d : lp (fun _ : ℕ ↦ ℝ) ⊤ := lp.ofAntitone ℝ hc
  let F : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM d
  let J : lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
    fun u ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)
  let u_star : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hconv : Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | J p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq_mem a b ha hb hab
    simp only [Set.mem_ofPred_eq, J, EReal.coe_le_coe_iff] at hp hq_mem ⊢
    have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hsq : ‖a • p.1 + b • q.1‖ ^ 2 ≤ (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 := by
      nlinarith [norm_nonneg (a • p.1 + b • q.1)]
    have hlin : (a * ‖p.1‖ + b * ‖q.1‖) ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
      have h1 : a * b * (‖p.1‖ - ‖q.1‖) ^ 2 ≥ 0 := by positivity
      calc (a * ‖p.1‖ + b * ‖q.1‖) ^ 2
          = (a + b) * (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2) - a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by ring
        _ = a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - a * b * (‖p.1‖ - ‖q.1‖) ^ 2 := by rw [hab, one_mul]
        _ ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by linarith
    change (1 / 2 : ℝ) * ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * p.2 + b * q.2
    nlinarith
  have hbot : ∀ w, J w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot _
  have htop : ∃ u₀, J u₀ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hsrc : hilbertBanachAdjoint F u_star ∈
      TauCeti.subdifferential (topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).flip J u_star := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [LinearMap.flip_apply, topDualPairing_apply, hilbertBanachAdjoint_apply_apply]
    have hinner : inner ℝ (F (w - u_star)) u_star = inner ℝ u_star (w - u_star) := by
      have hd0 : d 0 = 1 := by
        have h : lp.ofAntitone ℝ hc 0 = ((c 0 : ℝ) : ℝ) := lp.ofAntitone_apply ℝ hc 0
        change d 0 = ((c 0 : ℝ) : ℝ) at h
        rw [h]
        exact (by norm_num [c] : (c 0).1 = 1)
      rw [real_inner_comm, lp.inner_single_left, lp.diagonalCLM_apply, hd0, one_mul,
        lp.inner_single_left]
    rw [hinner, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : inner ℝ u_star w ≤ ‖u_star‖ * ‖w‖ := real_inner_le_norm u_star w
    nlinarith [sq_nonneg (‖w‖ - ‖u_star‖)]
  refine ⟨hconv, hbot, htop, ?_, u_star, hsrc⟩
  exact (inPosRegRange_tikhonovArgMin_iff_sourceCond hconv hbot htop u_star).mpr ⟨u_star, hsrc⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2112_04591
