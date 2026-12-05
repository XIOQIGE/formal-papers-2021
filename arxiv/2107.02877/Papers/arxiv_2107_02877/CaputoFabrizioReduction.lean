module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caterina Balzotti, Mirko D'Ovidio, Anna
   Chiara Lai, Paola Loreti, "Effects of fractional derivatives in epidemic models",
   arXiv:2107.02877, https://arxiv.org/abs/2107.02877. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02877.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Caputo–Fabrizio Fractional SIS Model: Reduction and Global Well-Posedness

Algebraic reduction, smoothness and convexity of the invariant manifold $S = g_\alpha(I)$,
equivalence between the Caputo–Fabrizio SIS system and its reduced scalar ODE, and global
forward existence, uniqueness, and invariant bounds for the reduced system in Caterina Balzotti,
Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti, *Effects of fractional derivatives in epidemic
models* (`arXiv:2107.02877`, 2021), formalized under standard Lean axioms.

## Main declarations

1. **Properties of $P_\alpha$ and $g_\alpha$**:
   - `alpha_pos_of_lt_div`: strict positivity of $\alpha$ and $\alpha - (1 - \alpha)\gamma$ under
     $\gamma < \alpha / (1 - \alpha)$.
   - `cfInvariantP_ge`, `cfInvariantP_pos`: lower bound and strict positivity of
     $P_\alpha(S_0, I_0)$.
   - `cfQuadEq`, `cfMapG_implicit_eq`, `cfMapG_unique_nonneg`: quadratic characterization, implicit
     invariant relation satisfied by $g_\alpha$, and uniqueness of the nonnegative branch.
   - `cfMapG_initial`, `cfMapG_zero`, `cfMapG_nonneg_iff`, `cfMapG_add_self_pos`: boundary values,
     nonnegativity threshold $x \le P_\alpha / (\alpha - (1 - \alpha)\gamma)$, and strict
     positivity of $g_\alpha(x) + x$.
2. **Smoothness, derivatives, and convexity of $g_\alpha$**:
   - `contDiff_cfMapG`: $C^\infty$ smoothness of $g_\alpha$ on $\mathbb{R}$.
   - `deriv_cfMapG_implicit`, `one_add_deriv_cfMapG_eq`, `one_add_deriv_cfMapG_zero`: implicit
     derivative formulas for $g_\alpha'$ and $1 + g_\alpha'$.
   - `deriv_deriv_cfMapG`, `deriv_deriv_cfMapG_pos`, `strictMono_deriv_cfMapG`: exact formula and
     strict positivity of $g_\alpha''$, and strict monotonicity of $g_\alpha'$.
3. **Reduction equivalence and global well-posedness**:
   - `theorem2_cf_equiv_differentiated`: equivalence between the differentiated Caputo–Fabrizio
     ODE system and the reduced scalar ODE with $S = g_\alpha \circ I$.
   - `caputoFabrizioDeriv_eq_of_reduced_sol`: $C^1$ regularity and compatibility-defect identity
     for the Caputo–Fabrizio derivative along any reduced solution.
   - `theorem2_cf_equiv_of_compat`: equivalence between the Caputo–Fabrizio SIS system and the
     reduced scalar ODE under the compatibility condition
     $\mathrm{cfFlux}(\beta, \gamma, S_0, I_0) = 0$.
   - `reducedCFSystemSol_unique`, `existsUnique_reducedCFSystemSolIci`,
     `reducedCFSystemSol_bounds`: global forward existence, uniqueness on $[0, \infty)$, and
     nonnegative invariant bounds for the reduced ODE.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s3}` (`\label{alphagamma}`, `\label{alphaMalpha}`): parameter positivity.
  - Subsection `\label{s31}`, `\label{charcf}`, `\label{algebraic2}`, `\label{sisI}`,
    `\label{SISordinary}`, `\label{algebraic}`: algebraic invariant, characterization theorem,
    reduced scalar ODE, and global invariant bounds.
  - Proof of `\label{pN}` (`\label{gconvex}`): derivatives and strict convexity of $g_\alpha$.

## Formalization notes

None recorded in this module; note that the differential-equation characterization holds
unconditionally for the differentiated ODE system (`theorem2_cf_equiv_differentiated`) and holds
for the integral Caputo–Fabrizio SIS system under the initial compatibility condition
$\mathrm{cfFlux}(\beta, \gamma, S_0, I_0) = 0$ (`theorem2_cf_equiv_of_compat`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Properties of $P_\alpha$ and $g_\alpha$ -/

/-- Under $\alpha \in [0, 1)$, $\gamma > 0$, and $\gamma < \alpha / (1 - \alpha)$, both $\alpha$
and $\alpha - (1 - \alpha)\gamma$ are strictly positive. -/
theorem alpha_pos_of_lt_div {α γ : ℝ} (hα : α ∈ Ico 0 1) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) :
    0 < α ∧ 0 < α - (1 - α) * γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdiv : 0 < α / (1 - α) := hγ.trans hαγ
  have hα_pos : 0 < α := (div_pos_iff_of_pos_right h1α).mp hdiv
  have hmul : γ * (1 - α) < α := (lt_div_iff₀ h1α).mp hαγ
  exact ⟨hα_pos, by linarith⟩

/-- Expansion of `cfInvariantP` separating the nonnegative residual flux term when
$S_0 + I_0 \ne 0$. -/
private lemma cfInvariantP_eq_decomp (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (hsum : S₀ + I₀ ≠ 0) :
    cfInvariantP M α β γ S₀ I₀ =
      M α * S₀ + (α - (1 - α) * γ) * I₀ + (1 - α) * β * S₀ * I₀ / (S₀ + I₀) := by
  rw [cfInvariantP_def]
  field_simp [hsum]
  ring

/-- Lower bound $(\alpha - (1 - \alpha)\gamma) I_0 \le P_\alpha(S_0, I_0)$ under nonnegative
parameters and initial data. -/
theorem cfInvariantP_ge {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hM : 0 ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) :
    (α - (1 - α) * γ) * I₀ ≤ cfInvariantP M α β γ S₀ I₀ := by
  rw [cfInvariantP_eq_decomp M α β γ S₀ I₀ hsum.ne']
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have h1 : 0 ≤ M α * S₀ := mul_nonneg hM hS₀
  have h2 : 0 ≤ (1 - α) * β * S₀ * I₀ / (S₀ + I₀) := by positivity
  linarith

/-- Strict positivity $P_\alpha(S_0, I_0) > 0$ under the standing Caputo–Fabrizio SIS parameter
assumptions. -/
theorem cfInvariantP_pos {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    0 < cfInvariantP M α β γ S₀ I₀ := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα.2).le
  rw [cfInvariantP_eq_decomp M α β γ S₀ I₀ hsum.ne']
  have hrem : 0 ≤ (1 - α) * β * S₀ * I₀ / (S₀ + I₀) := by positivity
  rcases eq_or_lt_of_le hS₀ with rfl | hS₀_pos
  · have hI₀_pos : 0 < I₀ := by linarith
    have h2 : 0 < (α - (1 - α) * γ) * I₀ := mul_pos hd_pos hI₀_pos
    linarith [mul_nonneg hM_pos.le (le_refl (0 : ℝ))]
  · have h1 : 0 < M α * S₀ := mul_pos hM_pos hS₀_pos
    have h2 : 0 ≤ (α - (1 - α) * γ) * I₀ := mul_nonneg hd_pos.le hI₀
    linarith

/-- Quadratic reformulation of the invariant equation
$M(\alpha) S + \alpha x + (1 - \alpha)\,\mathrm{cfFlux}(\beta, \gamma, S, x) = P_\alpha(S_0, I_0)$
when $M(\alpha) \ne 0$ and $S + x \ne 0$. -/
theorem cfQuadEq (M : ℝ → ℝ) {α β γ S₀ I₀ S x : ℝ} (hM : M α ≠ 0) (hsum : S + x ≠ 0) :
    M α * S + α * x + (1 - α) * cfFlux β γ S x = cfInvariantP M α β γ S₀ I₀ ↔
      M α * S ^ 2 + (2 * cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀) * S +
        (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x) = 0 := by
  have hid :
      (M α * S + α * x + (1 - α) * cfFlux β γ S x - cfInvariantP M α β γ S₀ I₀) * (S + x) =
        M α * S ^ 2 + (2 * cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀) * S +
          (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x) := by
    rw [cfFlux_def, cfParamB_def, cfParamC_def]
    field_simp [hM, hsum]
    ring
  rw [← sub_eq_zero, ← hid, mul_eq_zero]
  simp [hsum]

/-- The branch $S = g_\alpha(x)$ satisfies the implicit invariant equation wherever
$g_\alpha(x) + x \ne 0$. -/
theorem cfMapG_implicit_eq {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β)
    (hM : 0 < M α) (hsum : cfMapG M α β γ S₀ I₀ x + x ≠ 0) :
    M α * cfMapG M α β γ S₀ I₀ x + α * x +
        (1 - α) * cfFlux β γ (cfMapG M α β γ S₀ I₀ x) x =
      cfInvariantP M α β γ S₀ I₀ := by
  rw [cfQuadEq M hM.ne' hsum]
  let S := cfMapG M α β γ S₀ I₀ x
  have hQ_nn : 0 ≤ cfDiscPoly M α β γ S₀ I₀ x := cfDiscPoly_nonneg hα hβ hM.le
  have hS_eq :
      M α * S + cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 =
        Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) := by
    dsimp [S]
    rw [cfMapG_def]
    field_simp [hM.ne']
    ring
  have hsq :
      (M α * S + cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
        cfDiscPoly M α β γ S₀ I₀ x := by
    rw [hS_eq, Real.sq_sqrt hQ_nn]
  have hmul :
      M α * (M α * S ^ 2 + (2 * cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀) * S +
          (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x)) =
        (M α * S + cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
          cfDiscPoly M α β γ S₀ I₀ x := by
    rw [cfDiscPoly_def, cfParamC_def]
    field_simp [hM.ne']
    ring
  rw [hsq, sub_self, mul_eq_zero] at hmul
  exact hmul.resolve_left hM.ne'

/-- Uniqueness of the nonnegative branch: if $S \ge 0$, $x \ge 0$, $S + x > 0$, and $(S, x)$
satisfies the invariant equation, then $S = g_\alpha(x)$. -/
theorem cfMapG_unique_nonneg {M : ℝ → ℝ} {α β γ S₀ I₀ S x : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hM : 0 < M α) (hS : 0 ≤ S) (hx : 0 ≤ x) (hsum : 0 < S + x)
    (heq : M α * S + α * x + (1 - α) * cfFlux β γ S x = cfInvariantP M α β γ S₀ I₀) :
    S = cfMapG M α β γ S₀ I₀ x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hquad := (cfQuadEq M hM.ne' hsum.ne').mp heq
  have hsq :
      (M α * S + cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
        cfDiscPoly M α β γ S₀ I₀ x := by
    have hmul :
        M α * (M α * S ^ 2 + (2 * cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀) * S +
            (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x)) =
          (M α * S + cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
            cfDiscPoly M α β γ S₀ I₀ x := by
      rw [cfDiscPoly_def, cfParamC_def]
      field_simp [hM.ne']
      ring
    rw [hquad, mul_zero] at hmul
    linarith
  have hQ_nn : 0 ≤ cfDiscPoly M α β γ S₀ I₀ x := cfDiscPoly_nonneg hα.2.le hβ.le hM.le
  rw [← Real.sq_sqrt hQ_nn] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · rw [cfMapG_def]
    field_simp [hM.ne']
    linarith
  · exfalso
    have hFlux_decomp :
        cfInvariantP M α β γ S₀ I₀ - (α - (1 - α) * γ) * x =
          M α * S + (1 - α) * β * S * x / (S + x) := by
      rw [← heq, cfFlux_def]
      field_simp [hsum.ne']
      ring
    have hP_ge : (α - (1 - α) * γ) * x ≤ cfInvariantP M α β γ S₀ I₀ := by
      have hterm1 : 0 ≤ M α * S := mul_nonneg hM.le hS
      have hterm2 : 0 ≤ (1 - α) * β * S * x / (S + x) := by positivity
      linarith
    have hc_le : cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x ≤ 0 := by
      have hc_eq :
          cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x =
            ((α - (1 - α) * γ) * x - cfInvariantP M α β γ S₀ I₀) * x := by
        rw [cfParamC_def]
        field_simp [hM.ne']
      rw [hc_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hP_ge) hx
    have hQ_ge :
        (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 ≤
          cfDiscPoly M α β γ S₀ I₀ x := by
      have hdisc :
          cfDiscPoly M α β γ S₀ I₀ x -
              (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
            -(M α * (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x)) := by
        rw [cfDiscPoly_def, cfParamC_def]
        field_simp [hM.ne']
        ring
      have hneg_prod :
          0 ≤ -(M α * (cfParamC M α γ / M α * x ^ 2 - cfInvariantP M α β γ S₀ I₀ * x)) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hM.le hc_le)
      linarith
    have hsqrt_ge :
        |cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2| ≤
          Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hQ_ge
    have hMS_le : M α * S ≤ 0 := by
      have hlin :
          -(cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ≤
            |cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2| :=
        neg_le_abs _
      linarith
    have hS0 : S = 0 := by
      have hMS0 : M α * S = 0 := le_antisymm hMS_le (mul_nonneg hM.le hS)
      exact (mul_eq_zero.mp hMS0).resolve_left hM.ne'
    have hx_pos : 0 < x := by linarith
    have heq_zero : cfInvariantP M α β γ S₀ I₀ = (α - (1 - α) * γ) * x := by
      rw [hS0, cfFlux_def] at heq
      simp only [mul_zero, zero_add, zero_sub] at heq
      linarith
    have hBx_pos : 0 < cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 := by
      rw [heq_zero, cfParamB_def]
      have hdiff :
          1 / 2 * (α + M α + (1 - α) * (β - γ)) * x - (α - (1 - α) * γ) * x / 2 =
            (M α + (1 - α) * β) * x / 2 := by ring
      rw [hdiff]
      positivity
    have hsqrt_nn : 0 ≤ Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) := Real.sqrt_nonneg _
    have hMS_eq0 : M α * S = 0 := by rw [hS0, mul_zero]
    linarith

/-- Evaluation at the initial value: $g_\alpha(I_0) = S_0$. -/
theorem cfMapG_initial {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hM : 0 < M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) :
    cfMapG M α β γ S₀ I₀ I₀ = S₀ :=
  (cfMapG_unique_nonneg hα hβ hM hS₀ hI₀ hsum
    (cfInvariantP_eq_flux M α β γ S₀ I₀ hsum.ne').symm).symm

/-- Evaluation at $x = 0$: $g_\alpha(0) = P_\alpha(S_0, I_0) / M(\alpha)$ when
$P_\alpha(S_0, I_0) \ge 0$. -/
theorem cfMapG_zero {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hP : 0 ≤ cfInvariantP M α β γ S₀ I₀) :
    cfMapG M α β γ S₀ I₀ 0 = cfInvariantP M α β γ S₀ I₀ / M α := by
  rw [cfMapG_def, cfDiscPoly_def]
  simp only [mul_zero, zero_add, zero_sub, zero_pow two_ne_zero, sub_zero, add_zero, neg_sq]
  rw [Real.sqrt_sq (div_nonneg hP (by norm_num))]
  ring

/-- Nonnegativity threshold on $[0, \infty)$: $g_\alpha(x) \ge 0$ iff
$x \le P_\alpha(S_0, I_0) / (\alpha - (1 - \alpha)\gamma)$. -/
theorem cfMapG_nonneg_iff {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hx : 0 ≤ x) :
    0 ≤ cfMapG M α β γ S₀ I₀ x ↔
      x ≤ cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ) := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hB_gt : (α - (1 - α) * γ) / 2 < cfParamB M α β γ := by
    rw [cfParamB_def]
    have hpos : 0 < M α + (1 - α) * β := add_pos hM_pos (mul_pos h1α hβ)
    linarith
  have hg_iff :
      0 ≤ cfMapG M α β γ S₀ I₀ x ↔
        cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 ≤
          Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) := by
    rw [cfMapG_def, div_nonneg_iff]
    constructor
    · rintro (⟨hnum, _⟩ | ⟨_, hM_le⟩)
      · linarith
      · linarith
    · intro hle
      exact Or.inl ⟨by linarith, hM_pos.le⟩
  rw [hg_iff, le_div_iff₀ hd_pos]
  by_cases hsign : cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 ≤ 0
  · constructor
    · intro _
      have h1 : (α - (1 - α) * γ) / 2 * x ≤ cfParamB M α β γ * x :=
        mul_le_mul_of_nonneg_right hB_gt.le hx
      linarith
    · intro _
      exact hsign.trans (Real.sqrt_nonneg _)
  · have hpos_lhs : 0 < cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 :=
      not_le.mp hsign
    have hx_pos : 0 < x := by
      by_contra hle
      have hx0 : x = 0 := le_antisymm (not_lt.mp hle) hx
      rw [hx0, mul_zero, zero_sub] at hpos_lhs
      linarith
    have hQ_nn : 0 ≤ cfDiscPoly M α β γ S₀ I₀ x := cfDiscPoly_nonneg hα.2.le hβ.le hM_pos.le
    have hsq_iff :
        cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2 ≤
            Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) ↔
          (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 ≤
            cfDiscPoly M α β γ S₀ I₀ x := by
      constructor
      · intro h
        have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (cfDiscPoly M α β γ S₀ I₀ x)]) h
        rwa [Real.sq_sqrt hQ_nn] at hsq
      · intro h
        have hsqrt := Real.sqrt_le_sqrt h
        rwa [Real.sqrt_sq hpos_lhs.le] at hsqrt
    rw [hsq_iff]
    constructor
    · intro hle
      have hdiff :
          0 ≤ cfDiscPoly M α β γ S₀ I₀ x -
            (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 := sub_nonneg.mpr hle
      have hid :
          cfDiscPoly M α β γ S₀ I₀ x -
              (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
            M α * x * (cfInvariantP M α β γ S₀ I₀ - x * (α - (1 - α) * γ)) := by
        rw [cfDiscPoly_def, cfParamC_def]
        ring
      rw [hid] at hdiff
      have hMx_pos : 0 < M α * x := mul_pos hM_pos hx_pos
      have hfac := (mul_nonneg_iff_of_pos_left hMx_pos).mp hdiff
      linarith
    · intro hle
      have hdiff : 0 ≤ M α * x * (cfInvariantP M α β γ S₀ I₀ - x * (α - (1 - α) * γ)) :=
        mul_nonneg (mul_pos hM_pos hx_pos).le (sub_nonneg.mpr hle)
      have hid :
          cfDiscPoly M α β γ S₀ I₀ x -
              (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
            M α * x * (cfInvariantP M α β γ S₀ I₀ - x * (α - (1 - α) * γ)) := by
        rw [cfDiscPoly_def, cfParamC_def]
        ring
      linarith

/-- Unconditional strict positivity $g_\alpha(x) + x > 0$ for all $x \in \mathbb{R}$. -/
theorem cfMapG_add_self_pos_all {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (x : ℝ) :
    0 < cfMapG M α β γ S₀ I₀ x + x := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [cfMapG_def]
  have heq :
      (-cfParamB M α β γ * x + cfInvariantP M α β γ S₀ I₀ / 2 +
          Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x)) / M α + x =
        (Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) -
          ((cfParamB M α β γ - M α) * x - cfInvariantP M α β γ S₀ I₀ / 2)) / M α := by
    field_simp [hM_pos.ne']
    ring
  rw [heq]
  refine div_pos (sub_pos.mpr ?_) hM_pos
  rcases eq_or_ne x 0 with rfl | hx
  · rw [cfDiscPoly_def]
    simp only [mul_zero, zero_sub, zero_pow two_ne_zero, sub_zero, add_zero, neg_sq]
    rw [Real.sqrt_sq (div_pos hP_pos (by norm_num)).le]
    linarith
  · let u := (cfParamB M α β γ - M α) * x - cfInvariantP M α β γ S₀ I₀ / 2
    have hQ_gt : u ^ 2 < cfDiscPoly M α β γ S₀ I₀ x := by
      rw [cfDiscPoly_eq_sum_sq]
      have hpos : 0 < (1 - α) * β * M α * x ^ 2 := by positivity
      dsimp [u]
      linarith
    have hsqrt_gt : |u| < Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) hQ_gt
    exact (le_abs_self u).trans_lt hsqrt_gt

/-- Strict positivity $g_\alpha(x) + x > 0$ on the invariant interval
$[0, P_\alpha(S_0, I_0) / (\alpha - (1 - \alpha)\gamma)]$. -/
theorem cfMapG_add_self_pos {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hx0 : 0 ≤ x)
    (hxle : x ≤ cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ)) :
    0 < cfMapG M α β γ S₀ I₀ x + x := by
  have hg_nn : 0 ≤ cfMapG M α β γ S₀ I₀ x :=
    (cfMapG_nonneg_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum hx0).mpr hxle
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
    have hM_pos : 0 < M α := hα_pos.trans_le hM
    have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
      cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
    rw [cfMapG_zero hP_pos.le, add_zero]
    exact div_pos hP_pos hM_pos
  · linarith

/-! ### 2. Smoothness, Derivatives, and Convexity of $g_\alpha$ -/

/-- Smoothness ($C^\infty$) of $g_\alpha$ on $\mathbb{R}$. -/
theorem contDiff_cfMapG {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    ContDiff ℝ ⊤ (cfMapG M α β γ S₀ I₀) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hQ_contDiff : ContDiff ℝ ⊤ (cfDiscPoly M α β γ S₀ I₀) := by
    have hQ_eq :
        cfDiscPoly M α β γ S₀ I₀ =
          fun x ↦ (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
            cfParamC M α γ * x ^ 2 + M α * cfInvariantP M α β γ S₀ I₀ * x := by
      ext x
      rw [cfDiscPoly_def]
    rw [hQ_eq]
    exact (((contDiff_const.mul contDiff_id |>.sub contDiff_const).pow 2).sub
      (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)
  have hQ_ne : ∀ x : ℝ, cfDiscPoly M α β γ S₀ I₀ x ≠ 0 := fun x ↦
    (cfDiscPoly_pos hα.2 hβ hM_pos hP_pos.ne').ne'
  have hg_eq :
      cfMapG M α β γ S₀ I₀ =
        fun x ↦ (-cfParamB M α β γ * x + cfInvariantP M α β γ S₀ I₀ / 2 +
          Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x)) / M α := by
    ext x
    rw [cfMapG_def]
  rw [hg_eq]
  exact ((contDiff_const.mul contDiff_id |>.add contDiff_const).add
    (hQ_contDiff.sqrt hQ_ne)).div_const (M α)

/-- Implicit derivative formula for $g_\alpha'(x)$ at any point where $g_\alpha(x) + x \ne 0$. -/
theorem deriv_cfMapG_implicit {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hsum_x : cfMapG M α β γ S₀ I₀ x + x ≠ 0) :
    (M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2) *
        deriv (cfMapG M α β γ S₀ I₀) x =
      -α - (1 - α) * (β - γ) +
        (1 - α) * β * ((2 * x * cfMapG M α β γ S₀ I₀ x + x ^ 2) /
          (cfMapG M α β γ S₀ I₀ x + x) ^ 2) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  let g := cfMapG M α β γ S₀ I₀
  have hg_diff : DifferentiableAt ℝ g x :=
    (contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum).differentiable (by simp) x
  have hg_cont : Continuous (fun y : ℝ ↦ g y + y) := (continuous_cfMapG M α β γ S₀ I₀).add
    continuous_id
  have hne_ev : ∀ᶠ y in 𝓝 x, g y + y ≠ 0 := (isOpen_ne.preimage hg_cont).mem_nhds hsum_x
  let F : ℝ → ℝ := fun y ↦ M α * g y + α * y + (1 - α) * cfFlux β γ (g y) y
  have hF_ev : F =ᶠ[𝓝 x] fun _ ↦ cfInvariantP M α β γ S₀ I₀ :=
    hne_ev.mono fun y hy ↦ cfMapG_implicit_eq hα.2.le hβ.le hM_pos hy
  have hF_zero : HasDerivAt F 0 x :=
    (hasDerivAt_const x (cfInvariantP M α β γ S₀ I₀)).congr_of_eventuallyEq hF_ev
  have hS_d : HasDerivAt g (deriv g x) x := hg_diff.hasDerivAt
  have hI_d : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
  have hfrac_d :
      HasDerivAt (fun y ↦ g y * y / (g y + y))
        (((deriv g x * x + g x * 1) * (g x + x) - (g x * x) * (deriv g x + 1)) /
          (g x + x) ^ 2) x :=
    (hS_d.mul hI_d).div (hS_d.add hI_d) hsum_x
  have hF_d :
      HasDerivAt F
        (M α * deriv g x + α * 1 + (1 - α) * (β * (((deriv g x * x + g x * 1) * (g x + x) -
          (g x * x) * (deriv g x + 1)) / (g x + x) ^ 2) - γ * 1)) x := by
    have hF_eq :
        F = fun y ↦ M α * g y + α * y + (1 - α) * (β * (g y * y / (g y + y)) - γ * y) := by
      ext y
      dsimp [F]
      rw [cfFlux_def]
      ring
    rw [hF_eq]
    exact ((hS_d.const_mul (M α)).add (hI_d.const_mul α)).add
      (((hfrac_d.const_mul β).sub (hI_d.const_mul γ)).const_mul (1 - α))
  have hderiv_zero :
      M α * deriv g x + α * 1 + (1 - α) * (β * (((deriv g x * x + g x * 1) * (g x + x) -
        (g x * x) * (deriv g x + 1)) / (g x + x) ^ 2) - γ * 1) = 0 :=
    hF_d.unique hF_zero
  have hne2 : (g x + x) ^ 2 ≠ 0 := pow_ne_zero 2 hsum_x
  have hmul := congrArg (· * (g x + x) ^ 2) hderiv_zero
  dsimp [g] at hmul ⊢
  rw [div_pow]
  field_simp [hsum_x, hne2] at hmul ⊢
  linear_combination hmul

/-- Explicit expression for $1 + g_\alpha'(x)$ at any point where $g_\alpha(x) + x \ne 0$. -/
theorem one_add_deriv_cfMapG_eq {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hsum_x : cfMapG M α β γ S₀ I₀ x + x ≠ 0) :
    1 + deriv (cfMapG M α β γ S₀ I₀) x =
      ((M α - α) + (1 - α) * γ +
        (1 - α) * β * ((x - cfMapG M α β γ S₀ I₀ x) / (x + cfMapG M α β γ S₀ I₀ x))) /
        (M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hden_pos :
      0 < M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2 := by
    have hnonneg : 0 ≤ (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2 := by positivity
    linarith
  have himpl := deriv_cfMapG_implicit hα hβ hγ hαγ hM hS₀ hI₀ hsum hsum_x
  have hplus : x + cfMapG M α β γ S₀ I₀ x ≠ 0 := by rwa [add_comm]
  rw [eq_div_iff hden_pos.ne']
  have h1 :
      (1 + deriv (cfMapG M α β γ S₀ I₀) x) *
          (M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2) =
        (M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2) +
          (M α + (1 - α) * β * (x / (cfMapG M α β γ S₀ I₀ x + x)) ^ 2) *
            deriv (cfMapG M α β γ S₀ I₀) x := by ring
  rw [h1, himpl]
  field_simp [hsum_x, hplus]
  ring

/-- Evaluation of $1 + g_\alpha'(0)$. -/
theorem one_add_deriv_cfMapG_zero {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    1 + deriv (cfMapG M α β γ S₀ I₀) 0 = (M α - α + (1 - α) * (γ - β)) / M α := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have h0_pos : 0 < cfMapG M α β γ S₀ I₀ 0 := by
    rw [cfMapG_zero hP_pos.le]
    exact div_pos hP_pos hM_pos
  have hsum_0 : cfMapG M α β γ S₀ I₀ 0 + 0 ≠ 0 := by linarith
  rw [one_add_deriv_cfMapG_eq hα hβ hγ hαγ hM hS₀ hI₀ hsum hsum_0]
  have hdiv : (0 - cfMapG M α β γ S₀ I₀ 0) / (0 + cfMapG M α β γ S₀ I₀ 0) = -1 := by
    field_simp [h0_pos.ne']
    ring
  rw [hdiv]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  ring

/-- Exact second derivative formula for $g_\alpha$:
$g_\alpha''(x) = \frac{(1 - \alpha)\beta P_\alpha(S_0, I_0)^2}{4 Q(x)^{3/2}}$. -/
theorem deriv_deriv_cfMapG {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (x : ℝ) :
    deriv (deriv (cfMapG M α β γ S₀ I₀)) x =
      (1 - α) * β * (cfInvariantP M α β γ S₀ I₀) ^ 2 /
        (4 * (cfDiscPoly M α β γ S₀ I₀ x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  let B := cfParamB M α β γ
  let C := cfParamC M α γ
  let P := cfInvariantP M α β γ S₀ I₀
  let Q := cfDiscPoly M α β γ S₀ I₀
  let Q' : ℝ → ℝ := fun y ↦ 2 * (B ^ 2 - C) * y - (B - M α) * P
  have hQ_pos : ∀ y : ℝ, 0 < Q y := fun y ↦ cfDiscPoly_pos hα.2 hβ hM_pos hP_pos.ne'
  have hQ_deriv : ∀ y : ℝ, HasDerivAt Q (Q' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun r ↦ (B * r - P / 2) ^ 2) (2 * (B * y - P / 2) * B) y := by
      have hd := ((hasDerivAt_id' y).const_mul B |>.sub_const (P / 2)).pow 2
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    have h2 : HasDerivAt (fun r ↦ C * r ^ 2) (2 * C * y) y := by
      have hd := ((hasDerivAt_id' y).pow 2).const_mul C
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    have h3 : HasDerivAt (fun r ↦ M α * P * r) (M α * P) y := by
      simpa using (hasDerivAt_id' y).const_mul (M α * P)
    have hQ_eq : Q = fun r ↦ (B * r - P / 2) ^ 2 - C * r ^ 2 + M α * P * r := rfl
    rw [hQ_eq]
    refine ((h1.sub h2).add h3).congr_deriv ?_
    dsimp [Q']
    ring
  have hg_deriv_fn :
      deriv (cfMapG M α β γ S₀ I₀) =
        fun y ↦ (-B + Q' y / (2 * Real.sqrt (Q y))) / M α := by
    ext y
    have hsqrt := (hQ_deriv y).sqrt (hQ_pos y).ne'
    have hlin : HasDerivAt (fun r ↦ -B * r + P / 2) (-B) y := by
      simpa using ((hasDerivAt_id' y).const_mul (-B)).add_const (P / 2)
    have htot :
        HasDerivAt (cfMapG M α β γ S₀ I₀) ((-B + Q' y / (2 * Real.sqrt (Q y))) / M α) y := by
      refine (((hlin.add hsqrt).div_const (M α)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)).congr_deriv (by ring)
      simp only [Pi.add_apply, cfMapG_def]
      rfl
    exact htot.deriv
  have hQ'_deriv : HasDerivAt Q' (2 * (B ^ 2 - C)) x := by
    have hd := ((hasDerivAt_id' x).const_mul (2 * (B ^ 2 - C))).sub_const ((B - M α) * P)
    simpa [Q'] using hd
  have h2sqrt_deriv :
      HasDerivAt (fun y ↦ 2 * Real.sqrt (Q y)) (Q' x / Real.sqrt (Q x)) x := by
    have hd := ((hQ_deriv x).sqrt (hQ_pos x).ne').const_mul 2
    refine hd.congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr (hQ_pos x)).ne']
  have hsqrt_pos : 0 < Real.sqrt (Q x) := Real.sqrt_pos.mpr (hQ_pos x)
  have hquot :
      HasDerivAt (fun y ↦ (-B + Q' y / (2 * Real.sqrt (Q y))) / M α)
        (((2 * (B ^ 2 - C)) * (2 * Real.sqrt (Q x)) - Q' x * (Q' x / Real.sqrt (Q x))) /
          (2 * Real.sqrt (Q x)) ^ 2 / M α) x :=
    (((hQ'_deriv.div h2sqrt_deriv (by positivity)).const_add (-B))).div_const (M α)
  rw [hg_deriv_fn, hquot.deriv]
  have hrpow : Q x ^ (3 / 2 : ℝ) = Q x * Real.sqrt (Q x) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (hQ_pos x), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hnum_eq : 4 * (B ^ 2 - C) * Q x - Q' x ^ 2 = (1 - α) * β * M α * P ^ 2 := by
    dsimp [Q, Q', B, C]
    rw [cfDiscPoly_def, cfParamB_def, cfParamC_def]
    ring
  field_simp [hM_pos.ne', hsqrt_pos.ne', (hQ_pos x).ne']
  rw [Real.sq_sqrt (hQ_pos x).le]
  calc
    (2 ^ 2 * (B ^ 2 - C) * Q x - Q' x ^ 2) * 4 * Q x =
        (4 * (B ^ 2 - C) * Q x - Q' x ^ 2) * 4 * Q x := by ring
    _ = ((1 - α) * β * M α * P ^ 2) * 4 * Q x := by rw [hnum_eq]
    _ = 2 ^ 2 * Q x * M α * (1 - α) * β * P ^ 2 := by ring

/-- Strict positivity $g_\alpha''(x) > 0$ everywhere on $\mathbb{R}$. -/
theorem deriv_deriv_cfMapG_pos {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (x : ℝ) :
    0 < deriv (deriv (cfMapG M α β γ S₀ I₀)) x := by
  rw [deriv_deriv_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum x]
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hQ_pos : 0 < cfDiscPoly M α β γ S₀ I₀ x :=
    cfDiscPoly_pos hα.2 hβ hM_pos hP_pos.ne'
  positivity

/-- Strict monotonicity of $g_\alpha'$ (strict convexity of $g_\alpha$) on $\mathbb{R}$. -/
theorem strictMono_deriv_cfMapG {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    StrictMono (deriv (cfMapG M α β γ S₀ I₀)) :=
  strictMono_of_deriv_pos fun x ↦ deriv_deriv_cfMapG_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum x

/-! ### 3. Characterization Theorem and Global Well-Posedness -/

/-- Continuity on $[0, \infty)$ for a function locally absolutely continuous on $[0, T]$ for all
$T \ge 0$. -/
private lemma continuousOn_Ici_of_ac {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, AbsolutelyContinuousOnInterval f 0 T) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have ht1 : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn f (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le ht1] using (hf (t + 1) ht1).continuousOn
  have hsub : Ico 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  exact (hcont t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset hsub Ico_subset_Icc_self)

/-- Smoothness ($C^\infty$) of the reduced vector field `cfReducedField` on all of $\mathbb{R}$. -/
theorem contDiff_cfReducedField {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    ContDiff ℝ ⊤ (cfReducedField M α β γ S₀ I₀) := by
  have hg_cd : ContDiff ℝ ⊤ (cfMapG M α β γ S₀ I₀) :=
    contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hden_ne : ∀ x : ℝ, cfMapG M α β γ S₀ I₀ x + x ≠ 0 := fun x ↦
    (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x).ne'
  have hrf_eq :
      cfReducedField M α β γ S₀ I₀ =
        fun x ↦ (β - γ - β * x / (cfMapG M α β γ S₀ I₀ x + x)) * x := by
    ext x
    rw [cfReducedField_def]
  rw [hrf_eq]
  exact ((contDiff_const.sub ((contDiff_const.mul contDiff_id).div
    (hg_cd.add contDiff_id) hden_ne)).mul contDiff_id)

/-- Right-halfline `HasDerivWithinAt` on $[0, \infty)$ (including $t = 0$) for any solution of
`IsReducedCFSystemSolIci`. -/
private lemma hasDerivWithinAt_Ici_of_reduced_sol {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt I (cfReducedField M α β γ S₀ I₀ (I t)) (Ici 0) t := by
  rcases hred with ⟨hI_ac, -, hI_deriv⟩
  let f := cfReducedField M α β γ S₀ I₀
  have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_ac hI_ac
  have hf_cont : Continuous f :=
    (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).continuous
  have hfI_cont : ContinuousOn (fun t ↦ f (I t)) (Ici 0) :=
    hf_cont.continuousOn.comp hI_cont (mapsTo_univ _ _)
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff_s : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext s; simp [lt_iff_le_and_ne, ne_comm]
    rw [hdiff_s, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hfI_cont 0 self_mem_Ici) ε hε
    refine mem_of_superset (Ioo_mem_nhdsGT hδ) fun x hx ↦ ?_
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope I (fun s ↦ f (I s)) hx.1
      (hI_cont.mono Icc_subset_Ici_self) fun s hs ↦ hI_deriv s hs.1
    change dist (slope I 0 x) (f (I 0)) < ε
    rw [slope_def_field, ← hceq]
    exact hδ_ball hc.1.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hx.2)
  · exact (hI_deriv t ht_pos).hasDerivWithinAt

/-- Every solution of `IsReducedCFSystemSolIci` is $C^1$ on $[0, \infty)$. -/
theorem contDiffOn_of_isReducedCFSystemSolIci {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    ContDiffOn ℝ 1 I (Ici 0) := by
  have hderiv_Ici := hasDerivWithinAt_Ici_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀ hsum hred
  have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_ac hred.1
  have hf_cont : Continuous (cfReducedField M α β γ S₀ I₀) :=
    (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).continuous
  have hfI_cont : ContinuousOn (fun t ↦ cfReducedField M α β γ S₀ I₀ (I t)) (Ici 0) :=
    hf_cont.continuousOn.comp hI_cont (mapsTo_univ _ _)
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hderiv_Ici t ht).differentiableWithinAt, ?_⟩
  exact hfI_cont.congr fun t ht ↦ (hderiv_Ici t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- **Differentiated ODE characterization**: under the standing Caputo–Fabrizio SIS parameter
assumptions, a pair of nonnegative locally AC functions $(S, I)$ with $S + I > 0$ on $[0, \infty)$
solves the differentiated Caputo–Fabrizio ODE system iff $S(t) = g_\alpha(I(t))$ on $[0, \infty)$
and $I$ solves the reduced scalar ODE. -/
theorem theorem2_cf_equiv_differentiated {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t) :
    IsDifferentiatedCFSystemSolIci M α β γ S₀ I₀ S I ↔
      (∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t)) ∧
      IsReducedCFSystemSolIci M α β γ S₀ I₀ I := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  constructor
  · rintro ⟨hac, hS0, hI0, hd⟩
    let P : ℝ → ℝ := fun t ↦ M α * S t + α * I t + (1 - α) * cfFlux β γ (S t) (I t)
    have hS_cont : ContinuousOn S (Ici 0) := continuousOn_Ici_of_ac fun T hT ↦ (hac T hT).1
    have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_ac fun T hT ↦ (hac T hT).2
    have hflux_cont : ContinuousOn (fun t ↦ cfFlux β γ (S t) (I t)) (Ici 0) := by
      simp_rw [cfFlux_def]
      exact (((continuousOn_const.div (hS_cont.add hI_cont) fun t ht ↦
        (hpos t ht).2.2.ne').mul hS_cont).sub continuousOn_const).mul hI_cont
    have hP_cont : ContinuousOn P (Ici 0) :=
      ((continuousOn_const.mul hS_cont).add (continuousOn_const.mul hI_cont)).add
        (continuousOn_const.mul hflux_cont)
    have hP_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt P 0 t := by
      intro t ht
      obtain ⟨hS_diff, hI_d, hflux_d⟩ := hd t ht
      have hsum_d := ((hS_diff.hasDerivAt.const_mul (M α)).add
        (hI_d.const_mul α)).add (hflux_d.const_mul (1 - α))
      refine hsum_d.congr_deriv ?_
      field_simp [h1α.ne']
      ring
    have hP_const : ∀ t ∈ Ici (0 : ℝ), P t = cfInvariantP M α β γ S₀ I₀ := by
      intro t ht
      have hP0 : P 0 = cfInvariantP M α β γ S₀ I₀ := by
        dsimp [P]
        rw [hS0, hI0, cfInvariantP_eq_flux M α β γ S₀ I₀ hsum.ne']
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
      · exact hP0
      · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ ↦ 0) ht_pos
          (hP_cont.mono Icc_subset_Ici_self) fun s hs ↦ hP_deriv s hs.1
        have hPt : P t = P 0 := by
          have : (P t - P 0) / (t - 0) = 0 := hceq.symm
          exact sub_eq_zero.mp
            ((div_eq_zero_iff.mp this).resolve_right (sub_ne_zero.mpr ht_pos.ne'))
        exact hPt.trans hP0
    have hS_eq : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t) := fun t ht ↦
      cfMapG_unique_nonneg hα hβ hM_pos (hpos t ht).1 (hpos t ht).2.1 (hpos t ht).2.2
        (hP_const t ht)
    refine ⟨hS_eq, fun T hT ↦ (hac T hT).2, hI0, fun t ht ↦ ?_⟩
    have ht_ici : t ∈ Ici (0 : ℝ) := ht.le
    have hsum_ne : cfMapG M α β γ S₀ I₀ (I t) + I t ≠ 0 := by
      rw [← hS_eq t ht_ici]
      exact (hpos t ht_ici).2.2.ne'
    have hI_d := (hd t ht).2.1
    rwa [hS_eq t ht_ici, ← cfReducedField_eq_cfFlux M α β γ S₀ I₀ (I t) hsum_ne] at hI_d
  · rintro ⟨hS_eq, hred⟩
    have hI_c1 : ContDiffOn ℝ 1 I (Ici 0) :=
      contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum hred
    have hg_cd : ContDiff ℝ ⊤ (cfMapG M α β γ S₀ I₀) :=
      contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum
    have hS_c1 : ContDiffOn ℝ 1 S (Ici 0) :=
      ((hg_cd.of_le le_top).comp_contDiffOn hI_c1).congr fun t ht ↦ hS_eq t ht
    rcases hred with ⟨hI_ac, hI0, hI_deriv⟩
    have hS0 : S 0 = S₀ := by
      rw [hS_eq 0 self_mem_Ici, hI0, cfMapG_initial hα hβ hM_pos hS₀ hI₀ hsum]
    have hS_ac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T := fun T hT ↦
      (hS_c1.mono (by
        rw [uIcc_of_le hT]
        exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
    refine ⟨fun T hT ↦ ⟨hS_ac T hT, hI_ac T hT⟩, hS0, hI0, fun t ht ↦ ?_⟩
    have ht_ici : t ∈ Ici (0 : ℝ) := ht.le
    have hsum_ne : cfMapG M α β γ S₀ I₀ (I t) + I t ≠ 0 := by
      rw [← hS_eq t ht_ici]
      exact (hpos t ht_ici).2.2.ne'
    have hI_d : HasDerivAt I (cfFlux β γ (S t) (I t)) t := by
      have hd := hI_deriv t ht
      rwa [cfReducedField_eq_cfFlux M α β γ S₀ I₀ (I t) hsum_ne, ← hS_eq t ht_ici] at hd
    have hS_d : HasDerivAt S (deriv (cfMapG M α β γ S₀ I₀) (I t) * cfFlux β γ (S t) (I t)) t := by
      have hg_at :
          HasDerivAt (cfMapG M α β γ S₀ I₀) (deriv (cfMapG M α β γ S₀ I₀) (I t)) (I t) :=
        (hg_cd.differentiable (by simp) _).hasDerivAt
      have hev : S =ᶠ[𝓝 t] fun s ↦ cfMapG M α β γ S₀ I₀ (I s) :=
        eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hS_eq s hs.le
      exact (hg_at.comp t hI_d).congr_of_eventuallyEq hev
    have hflux_ev :
        (fun s ↦ cfFlux β γ (S s) (I s)) =ᶠ[𝓝 t]
          fun s ↦ (cfInvariantP M α β γ S₀ I₀ - M α * S s - α * I s) / (1 - α) := by
      refine eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ?_
      have hsum_s : cfMapG M α β γ S₀ I₀ (I s) + I s ≠ 0 := by
        rw [← hS_eq s hs.le]
        exact (hpos s hs.le).2.2.ne'
      have himpl := cfMapG_implicit_eq hα.2.le hβ.le hM_pos hsum_s
      rw [← hS_eq s hs.le] at himpl
      field_simp [h1α.ne']
      linarith
    have hflux_d :
        HasDerivAt (fun s ↦ cfFlux β γ (S s) (I s))
          (-((M α / (1 - α)) * deriv S t + (α / (1 - α)) * cfFlux β γ (S t) (I t))) t := by
      have hd_rhs := (((hasDerivAt_const t (cfInvariantP M α β γ S₀ I₀)).sub
        (hS_d.const_mul (M α))).sub (hI_d.const_mul α)).div_const (1 - α)
      refine (hd_rhs.congr_of_eventuallyEq hflux_ev).congr_deriv ?_
      rw [hS_d.deriv]
      field_simp [h1α.ne']
      ring
    exact ⟨hS_d.differentiableAt, hI_d, hflux_d⟩

/-- Along any reduced solution with $S = g_\alpha \circ I$ on $[0, \infty)$, $S$ is $C^1$ on
$[0, \infty)$ and its Caputo–Fabrizio derivative satisfies the exponential compatibility-defect
identity. -/
theorem caputoFabrizioDeriv_eq_of_reduced_sol {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hS_eq : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    ContDiffOn ℝ 1 S (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        caputoFabrizioDeriv M α 0 S t =
          -cfFlux β γ (S t) (I t) + cfFlux β γ S₀ I₀ * Real.exp (-(α / (1 - α)) * t) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hI_c1 : ContDiffOn ℝ 1 I (Ici 0) :=
    contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum hred
  have hg_cd : ContDiff ℝ ⊤ (cfMapG M α β γ S₀ I₀) :=
    contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hS_c1 : ContDiffOn ℝ 1 S (Ici 0) :=
    ((hg_cd.of_le le_top).comp_contDiffOn hI_c1).congr fun t ht ↦ hS_eq t ht
  refine ⟨hS_c1, fun t ht ↦ ?_⟩
  rcases hred with ⟨_, hI0, hI_deriv⟩
  let g : ℝ → ℝ := fun r ↦ -cfFlux β γ (S r) (I r)
  have hS_cont : ContinuousOn S (Ici 0) := hS_c1.continuousOn
  have hI_cont : ContinuousOn I (Ici 0) := hI_c1.continuousOn
  have hden_ne : ∀ r ∈ Ici (0 : ℝ), S r + I r ≠ 0 := fun r hr ↦ by
    rw [hS_eq r hr]
    exact (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum (I r)).ne'
  have hg_cont : ContinuousOn g (Ici 0) := by
    dsimp [g]
    simp_rw [cfFlux_def]
    exact ((((continuousOn_const.div (hS_cont.add hI_cont) hden_ne).mul hS_cont).sub
      continuousOn_const).mul hI_cont).neg
  have hS_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ S s := fun s hs ↦
    ((hS_c1 s hs.le).differentiableWithinAt one_ne_zero).differentiableAt (Ici_mem_nhds hs)
  have hg_ev : ∀ s ∈ Ioi (0 : ℝ),
      g =ᶠ[𝓝 s] fun r ↦ (M α * S r + α * I r - cfInvariantP M α β γ S₀ I₀) / (1 - α) := by
    intro s hs
    refine eventuallyEq_of_mem (Ioi_mem_nhds hs) fun r hr ↦ ?_
    have himpl := cfMapG_implicit_eq hα.2.le hβ.le hM_pos
      (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum (I r)).ne'
    dsimp [g]
    rw [← hS_eq r hr.le] at himpl
    field_simp [h1α.ne']
    linarith
  have hg_diff : ∀ s ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g s := by
    intro s hs
    have hI_diff : DifferentiableAt ℝ I s := (hI_deriv s hs).differentiableAt
    have hrhs_diff :
        DifferentiableAt ℝ
          (fun r ↦ (M α * S r + α * I r - cfInvariantP M α β γ S₀ I₀) / (1 - α)) s :=
      ((((hS_diff s hs).const_mul (M α)).add (hI_diff.const_mul α)).sub_const _).div_const _
    exact hrhs_diff.congr_of_eventuallyEq (hg_ev s hs)
  have hg_ode : ∀ s ∈ Ioi (0 : ℝ),
      deriv g s = (M α / (1 - α)) • deriv S s - (α / (1 - α)) • g s := by
    intro s hs
    have hS_at : HasDerivAt S (deriv S s) s := (hS_diff s hs).hasDerivAt
    have hI_at : HasDerivAt I (cfFlux β γ (S s) (I s)) s := by
      have hd := hI_deriv s hs
      rwa [cfReducedField_eq_cfFlux M α β γ S₀ I₀ (I s)
        (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum (I s)).ne',
        ← hS_eq s hs.le] at hd
    have hd_rhs := (((hS_at.const_mul (M α)).add (hI_at.const_mul α)).sub_const
      (cfInvariantP M α β γ S₀ I₀)).div_const (1 - α)
    rw [(hd_rhs.congr_of_eventuallyEq (hg_ev s hs)).deriv]
    dsimp [g]
    field_simp [h1α.ne']
    ring
  have hdef := caputoFabrizioDeriv_sub_eq_exp_smul_Ici hS_c1 hg_cont hg_diff hg_ode ht
  have hS0 : S 0 = S₀ := by
    rw [hS_eq 0 self_mem_Ici, hI0, cfMapG_initial hα hβ hM_pos hS₀ hI₀ hsum]
  have hg0 : g 0 = -cfFlux β γ S₀ I₀ := by dsimp [g]; rw [hS0, hI0]
  rw [sub_zero, smul_eq_mul, hg0] at hdef
  dsimp [g] at hdef
  linarith

/-- **Caputo–Fabrizio integral equivalence under compatibility**: under the standing
Caputo–Fabrizio SIS parameter assumptions and the initial compatibility condition
$\mathrm{cfFlux}(\beta, \gamma, S_0, I_0) = 0$, a pair of nonnegative locally AC functions
$(S, I)$ with $S + I > 0$ on $[0, \infty)$ solves the Caputo–Fabrizio SIS system iff
$S(t) = g_\alpha(I(t))$ on $[0, \infty)$ and $I$ solves the reduced scalar ODE. -/
theorem theorem2_cf_equiv_of_compat {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hcompat : cfFlux β γ S₀ I₀ = 0)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t) :
    IsCaputoFabrizioSISSolIci M α β γ S₀ I₀ S I ↔
      (∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t)) ∧
      IsReducedCFSystemSolIci M α β γ S₀ I₀ I := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  constructor
  · rintro ⟨hac, hS0, hI0, hCF, hI_deriv⟩
    have hS_cont : ContinuousOn S (Ici 0) := continuousOn_Ici_of_ac fun T hT ↦ (hac T hT).1
    have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_ac fun T hT ↦ (hac T hT).2
    let c := α / (1 - α)
    let S_ext : ℝ → ℝ := fun t ↦ S (max 0 t)
    have hS_ext_cont : Continuous S_ext :=
      hS_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hS_ext_eq : EqOn S_ext S (Ici 0) := fun t ht ↦ by
      dsimp [S_ext]
      rw [max_eq_right (mem_Ici.mp ht)]
    let F_ext : ℝ → ℝ := fun t ↦ Real.exp (c * t) * S_ext t
    have hF_ext_cont : Continuous F_ext :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hS_ext_cont
    let R : ℝ → ℝ := fun t ↦ M α * S t + (1 - α) * cfFlux β γ (S t) (I t)
    let R_int : ℝ → ℝ := fun t ↦ M α * Real.exp (-c * t) * (S₀ + c * ∫ s in 0..t, F_ext s)
    have hR_eq : ∀ t ∈ Ici (0 : ℝ), R t = R_int t := by
      intro t ht
      have ht_nn : 0 ≤ t := mem_Ici.mp ht
      have hCF_t := hCF t ht
      have hcap := caputoFabrizioDeriv_eq_exp_smul_integral M α 0 S t
      simp_rw [smul_eq_mul] at hcap
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_nn] at hcap
      have hexp_cd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.exp (c * s)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (c * s)) 0 t :=
        (hexp_cd.of_le le_top).contDiffOn.absolutelyContinuousOnInterval
      have hibp := hexp_ac.integral_mul_deriv_eq_deriv_mul (hac t ht_nn).1
      have hderiv_exp : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.exp (c * r)) s * S s) =
          fun s ↦ c * (Real.exp (c * s) * S s) := by
        ext s
        have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
          ((hasDerivAt_id' s).const_mul c).exp.congr_deriv (by simp [mul_comm])
        rw [hd.deriv]
        ring
      have hint_eq : (∫ s in 0..t, Real.exp (c * s) * S s) = ∫ s in 0..t, F_ext s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht_nn] at hs
        dsimp [F_ext]
        rw [hS_ext_eq hs.1]
      rw [hderiv_exp, intervalIntegral.integral_const_mul, hint_eq, mul_zero, Real.exp_zero,
        one_mul, hS0] at hibp
      have hcap' :
          (1 - α) * caputoFabrizioDeriv M α 0 S t =
            M α * Real.exp (-c * t) * (Real.exp (c * t) * S t - S₀ - c * ∫ s in 0..t, F_ext s) := by
        rw [hcap, hibp]
        dsimp [c]
        field_simp [h1α.ne']
      rw [hCF_t] at hcap'
      have hexp_cancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
        rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]
      dsimp [R, R_int]
      linear_combination -hcap' - M α * S t * hexp_cancel
    have hP_cont : ContinuousOn (fun t ↦ R_int t + α * I t) (Ici 0) := by
      have hR_int_cont : Continuous R_int := by
        have hint_cont : Continuous (fun t ↦ ∫ s in 0..t, F_ext s) :=
          Differentiable.continuous fun t ↦
            (hF_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt
        exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          continuous_id))).mul (continuous_const.add (continuous_const.mul hint_cont))
      exact hR_int_cont.continuousOn.add (continuousOn_const.mul hI_cont)
    have hP_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun r ↦ R_int r + α * I r) 0 t := by
      intro t ht
      have hI_at := hI_deriv t ht
      have hint_at : HasDerivAt (fun r ↦ ∫ s in 0..r, F_ext s) (F_ext t) t :=
        (hF_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
      have hexp_at : HasDerivAt (fun r ↦ M α * Real.exp (-c * r))
          (M α * (Real.exp (-c * t) * (-c))) t :=
        (((hasDerivAt_id' t).const_mul (-c)).exp.const_mul (M α)).congr_deriv (by simp)
      have hR_at := hexp_at.mul ((hasDerivAt_const t S₀).add (hint_at.const_mul c))
      have hcomb := hR_at.add (hI_at.const_mul α)
      refine hcomb.congr_deriv ?_
      simp only [Pi.add_apply, zero_add]
      have hR_val := hR_eq t ht.le
      have hexp_cancel : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
        rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]
      have hFt : F_ext t = Real.exp (c * t) * S t := by
        dsimp [F_ext]
        rw [hS_ext_eq ht.le]
      have hR_deriv_eq :
          M α * (Real.exp (-c * t) * -c) * (S₀ + c * ∫ s in 0..t, F_ext s) +
              M α * Real.exp (-c * t) * (c * F_ext t) =
            -c * R_int t + M α * c * S t := by
        dsimp [R_int]
        rw [hFt]
        linear_combination M α * c * S t * hexp_cancel
      rw [hR_deriv_eq, ← hR_val]
      dsimp [R, c]
      field_simp [h1α.ne']
      ring
    have hP_const : ∀ t ∈ Ici (0 : ℝ),
        M α * S t + α * I t + (1 - α) * cfFlux β γ (S t) (I t) =
          cfInvariantP M α β γ S₀ I₀ := by
      intro t ht
      have h0_eq : R_int 0 + α * I 0 = cfInvariantP M α β γ S₀ I₀ := by
        rw [← hR_eq 0 self_mem_Ici]
        dsimp [R]
        rw [hS0, hI0, cfInvariantP_eq_flux M α β γ S₀ I₀ hsum.ne']
        ring
      have hRt_eq : R_int t + α * I t = R_int 0 + α * I 0 := by
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
        · rfl
        · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun r ↦ R_int r + α * I r) (fun _ ↦ 0)
            ht_pos (hP_cont.mono Icc_subset_Ici_self) fun s hs ↦ hP_deriv s hs.1
          have hzero : ((R_int t + α * I t) - (R_int 0 + α * I 0)) / (t - 0) = 0 := hξ.symm
          exact sub_eq_zero.mp
            ((div_eq_zero_iff.mp hzero).resolve_right (sub_ne_zero.mpr ht_pos.ne'))
      rw [← hR_eq t ht] at hRt_eq
      dsimp [R] at hRt_eq
      linarith
    have hS_eq : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t) := fun t ht ↦
      cfMapG_unique_nonneg hα hβ hM_pos (hpos t ht).1 (hpos t ht).2.1 (hpos t ht).2.2
        (hP_const t ht)
    refine ⟨hS_eq, fun T hT ↦ (hac T hT).2, hI0, fun t ht ↦ ?_⟩
    have hsum_ne : cfMapG M α β γ S₀ I₀ (I t) + I t ≠ 0 := by
      rw [← hS_eq t ht.le]
      exact (hpos t ht.le).2.2.ne'
    have hd := hI_deriv t ht
    rwa [hS_eq t ht.le, ← cfReducedField_eq_cfFlux M α β γ S₀ I₀ (I t) hsum_ne] at hd
  · rintro ⟨hS_eq, hred⟩
    obtain ⟨hS_c1, hcap_eq⟩ :=
      caputoFabrizioDeriv_eq_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀ hsum hS_eq hred
    rcases hred with ⟨hI_ac, hI0, hI_deriv⟩
    have hS0 : S 0 = S₀ := by
      rw [hS_eq 0 self_mem_Ici, hI0, cfMapG_initial hα hβ hM_pos hS₀ hI₀ hsum]
    have hS_ac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T := fun T hT ↦
      (hS_c1.mono (by
        rw [uIcc_of_le hT]
        exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
    refine ⟨fun T hT ↦ ⟨hS_ac T hT, hI_ac T hT⟩, hS0, hI0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hcap_eq t ht, hcompat, zero_mul, add_zero]
    · have hsum_ne : cfMapG M α β γ S₀ I₀ (I t) + I t ≠ 0 := by
        rw [← hS_eq t ht.le]
        exact (hpos t ht.le).2.2.ne'
      have hd := hI_deriv t ht
      rwa [cfReducedField_eq_cfFlux M α β γ S₀ I₀ (I t) hsum_ne, ← hS_eq t ht.le] at hd

/-- For $x \ge P_\alpha(S_0, I_0) / (\alpha - (1 - \alpha)\gamma)$, the reduced vector field
satisfies $f_\alpha(x) \le -\gamma x < 0$. -/
private lemma cfReducedField_le_neg_mul_of_ge {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hx_ge : cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ) ≤ x) :
    cfReducedField M α β γ S₀ I₀ x ≤ -γ * x ∧ cfReducedField M α β γ S₀ I₀ x < 0 := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hImax_pos : 0 < cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ) := div_pos hP_pos hd_pos
  have hx_pos : 0 < x := hImax_pos.trans_le hx_ge
  have hden_pos : 0 < cfMapG M α β γ S₀ I₀ x + x :=
    cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hg_le : cfMapG M α β γ S₀ I₀ x ≤ 0 := by
    rcases eq_or_lt_of_le hx_ge with hx_eq | hx_gt
    · have hS_eq := cfMapG_implicit_eq hα.2.le hβ.le hM_pos hden_pos.ne'
      have hxP : cfInvariantP M α β γ S₀ I₀ - (α - (1 - α) * γ) * x = 0 := by
        rw [← hx_eq]
        field_simp [hd_pos.ne']
        ring
      have hid :
          cfInvariantP M α β γ S₀ I₀ - (α - (1 - α) * γ) * x =
            M α * cfMapG M α β γ S₀ I₀ x +
              (1 - α) * β * cfMapG M α β γ S₀ I₀ x * x / (cfMapG M α β γ S₀ I₀ x + x) := by
        rw [← hS_eq, cfFlux_def]
        field_simp [hden_pos.ne']
        ring
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      have hsum_zero :
          M α * cfMapG M α β γ S₀ I₀ x +
            (1 - α) * β * cfMapG M α β γ S₀ I₀ x * x / (cfMapG M α β γ S₀ I₀ x + x) = 0 :=
        hid.symm.trans hxP
      have hfac :
          cfMapG M α β γ S₀ I₀ x * (M α + (1 - α) * β * x / (cfMapG M α β γ S₀ I₀ x + x)) =
            0 := by
        linear_combination hsum_zero
      have hcoeff_pos : 0 < M α + (1 - α) * β * x / (cfMapG M α β γ S₀ I₀ x + x) := by
        have hterm : 0 ≤ (1 - α) * β * x / (cfMapG M α β γ S₀ I₀ x + x) := by positivity
        linarith
      exact ((mul_eq_zero.mp hfac).resolve_right hcoeff_pos.ne').le
    · exact (not_le.mp ((cfMapG_nonneg_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum hx_pos.le).not.mpr
        (not_le.mpr hx_gt))).le
  have hfrac_ge : 1 ≤ x / (cfMapG M α β γ S₀ I₀ x + x) :=
    (one_le_div hden_pos).mpr (by linarith)
  have hcoeff : β - γ - β * x / (cfMapG M α β γ S₀ I₀ x + x) ≤ -γ := by
    rw [mul_div_assoc]
    have hmul : β ≤ β * (x / (cfMapG M α β γ S₀ I₀ x + x)) := by
      simpa using mul_le_mul_of_nonneg_left hfrac_ge hβ.le
    linarith
  have hle : cfReducedField M α β γ S₀ I₀ x ≤ -γ * x := by
    rw [cfReducedField_def]
    exact mul_le_mul_of_nonneg_right hcoeff hx_pos.le
  exact ⟨hle, hle.trans_lt (by nlinarith)⟩

/-- Strict positivity on $[0, T)$ when $I_0 > 0$ for any local forward solution of the reduced
ODE. -/
private lemma pos_on_Ico_of_reduced_sol {M : ℝ → ℝ} {α β γ S₀ I₀ T : ℝ} {δ : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 < I₀) (hsum : 0 < S₀ + I₀) (hT : 0 < T) (hδ0 : δ 0 = I₀)
    (hδ : ∀ t ∈ Ico 0 T, HasDerivWithinAt δ (cfReducedField M α β γ S₀ I₀ (δ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, 0 < δ t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t, ht, hdt_le⟩ := hnot
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by linarith [h ▸ hδ0]
  have hδ_cont : ContinuousOn δ (Icc 0 t) := fun s hs ↦
    ((hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨t₀, ht₀, hdt₀⟩ :=
    intermediate_value_Icc' ht_pos.le hδ_cont ⟨hdt_le, hI₀.le.trans_eq hδ0.symm⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by linarith [h ▸ hδ0]
  let f := cfReducedField M α β γ S₀ I₀
  have hf_neg_c1 : ContDiffOn ℝ 1 (fun x ↦ -f x) univ :=
    ((contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀.le hsum).neg.of_le le_top).contDiffOn
  let δrev : ℝ → ℝ := fun s ↦ δ (t₀ - s)
  have hδrev0 : δrev 0 = 0 := by dsimp [δrev]; rwa [sub_zero]
  have hδrev_sol :
      ∀ s ∈ Ico 0 t₀, δrev s ∈ univ ∧ HasDerivWithinAt δrev (-f (δrev s)) (Ici 0) s := by
    intro s hs
    refine ⟨mem_univ _, ?_⟩
    have hrs : t₀ - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht₀.2, ht.2]⟩
    have hd_at : HasDerivAt δ (f (δ (t₀ - s))) (t₀ - s) :=
      (hδ (t₀ - s) ⟨hrs.1.le, hrs.2⟩).hasDerivAt (Ici_mem_nhds hrs.1)
    have hcomp : HasDerivAt (fun r ↦ δ (t₀ - r)) (f (δ (t₀ - s)) * (-1)) s :=
      hd_at.comp s ((hasDerivAt_id' s).const_sub t₀)
    exact (hcomp.congr_deriv (by ring)).hasDerivWithinAt
  have hzero_sol :
      ∀ s ∈ Ico 0 t₀,
        (0 : ℝ) ∈ univ ∧ HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-f 0) (Ici 0) s := by
    intro s _
    have hf0 : -f 0 = 0 := by dsimp [f]; simp [cfReducedField_def]
    rw [hf0]
    exact ⟨mem_univ _, (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt⟩
  obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hf_neg_c1 (mem_univ (0 : ℝ))
  have h1 := (huniq_Ico t₀ δrev ht₀_pos hδrev0 hδrev_sol).2
  have h2 := (huniq_Ico t₀ (fun _ ↦ (0 : ℝ)) ht₀_pos rfl hzero_sol).2
  have heq_Ico : EqOn δrev 0 (Ico 0 t₀) := h1.trans h2.symm
  have htend : Tendsto δrev (𝓝[<] t₀) (𝓝 (δ 0)) := by
    have h0_cont : ContinuousWithinAt δ (Ici 0) 0 := (hδ 0 ⟨le_rfl, hT⟩).continuousWithinAt
    have hsub_tend : Tendsto (fun s ↦ t₀ - s) (𝓝[<] t₀) (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun s ↦ t₀ - s) (𝓝[<] t₀) (𝓝 (t₀ - t₀)))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t₀)
        exact sub_nonneg.mpr hs.le
    exact h0_cont.tendsto.comp hsub_tend
  have hev_zero : δrev =ᶠ[𝓝[<] t₀] fun _ ↦ (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦ heq_Ico ⟨hs.1.le, hs.2⟩
  have htend_zero : Tendsto δrev (𝓝[<] t₀) (𝓝 0) := tendsto_const_nhds.congr' hev_zero.symm
  have hδ0_eq : δ 0 = 0 := tendsto_nhds_unique htend htend_zero
  linarith

/-- Forward uniqueness on $[0, \infty)$ for `IsReducedCFSystemSolIci`. -/
theorem reducedCFSystemSol_unique {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I₁ I₂ : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (h1 : IsReducedCFSystemSolIci M α β γ S₀ I₀ I₁)
    (h2 : IsReducedCFSystemSolIci M α β γ S₀ I₀ I₂) :
    EqOn I₁ I₂ (Ici 0) := by
  have hf_c1 : ContDiffOn ℝ 1 (cfReducedField M α β γ S₀ I₀) univ :=
    ((contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).of_le le_top).contDiffOn
  have hd1 := hasDerivWithinAt_Ici_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀ hsum h1
  have hd2 := hasDerivWithinAt_Ici_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀ hsum h2
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hf_c1
    (fun t ht ↦ ⟨mem_univ _, hd1 t ht⟩) (fun t ht ↦ ⟨mem_univ _, hd2 t ht⟩)
    (h1.2.1.trans h2.2.1.symm)

/-- **Global forward existence and uniqueness** for the reduced scalar Caputo–Fabrizio SIS ODE
$I'(t) = f_\alpha(I(t))$, $I(0) = I_0$. -/
theorem existsUnique_reducedCFSystemSolIci {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) :
    ∃ I : ℝ → ℝ,
      IsReducedCFSystemSolIci M α β γ S₀ I₀ I ∧
        ∀ J : ℝ → ℝ, IsReducedCFSystemSolIci M α β γ S₀ I₀ J → EqOn J I (Ici 0) := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  let Imax := cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ)
  have hImax_pos : 0 < Imax := div_pos hP_pos hd_pos
  have hI₀_le : I₀ ≤ Imax :=
    (le_div_iff₀ hd_pos).mpr (by
      rw [mul_comm]
      exact cfInvariantP_ge hα.2.le hβ.le hM_pos.le hS₀ hI₀ hsum)
  let U : Set ℝ := Ioo (-1) (Imax + 1)
  let K : Set ℝ := Icc 0 Imax
  have hU_open : IsOpen U := isOpen_Ioo
  have hK_comp : IsCompact K := isCompact_Icc
  have hKU : K ⊆ U := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₀U : I₀ ∈ U := hKU ⟨hI₀, hI₀_le⟩
  have hf_c1 : ContDiffOn ℝ 1 (cfReducedField M α β γ S₀ I₀) U :=
    ((contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).of_le le_top).contDiffOn
  have htrap : ∀ (T : ℝ) (δ : ℝ → ℝ), 0 < T → δ 0 = I₀ →
      (∀ t ∈ Ico 0 T,
        δ t ∈ U ∧ HasDerivWithinAt δ (cfReducedField M α β γ S₀ I₀ (δ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, δ t ∈ K := by
    intro T δ hT hδ0 hδ
    have hle : ∀ t ∈ Ico 0 T, δ t ≤ Imax := by
      refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt
        (fun s hs ↦ ((hδ s hs).2.continuousWithinAt).mono Ico_subset_Ici_self)
        (fun s hs ↦ (hδ s hs).2.mono (Ici_subset_Ici.mpr hs.1)) (by linarith [hδ0])
        (fun s _ hgt ↦ ?_)
      exact (cfReducedField_le_neg_mul_of_ge hα hβ hγ hαγ hM hS₀ hI₀ hsum hgt.le).2.le
    have hge : ∀ t ∈ Ico 0 T, 0 ≤ δ t := by
      rcases eq_or_lt_of_le hI₀ with rfl | hI₀_pos
      · obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
          ODE.exists_maximalSolutionOn_open hU_open hf_c1 hx₀U
        have hzero_sol : ∀ s ∈ Ico 0 T, (0 : ℝ) ∈ U ∧
            HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (cfReducedField M α β γ S₀ 0 0) (Ici 0) s := by
          intro s _
          refine ⟨hKU ⟨le_rfl, hImax_pos.le⟩, ?_⟩
          have hf0 : cfReducedField M α β γ S₀ 0 0 = 0 := by simp [cfReducedField_def]
          rw [hf0]
          exact (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt
        have h1 := (huniq_Ico T δ hT hδ0 hδ).2
        have h2 := (huniq_Ico T (fun _ ↦ (0 : ℝ)) hT rfl hzero_sol).2
        intro t ht
        rw [h1 ht, ← h2 ht]
      · intro t ht
        exact (pos_on_Ico_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀_pos hsum hT hδ0
          (fun s hs ↦ (hδ s hs).2) t ht).le
    exact fun t ht ↦ ⟨hge t ht, hle t ht⟩
  obtain ⟨I, hI0, hI_prop, -⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU_open hf_c1 hx₀U hK_comp hKU htrap
  have hI_ac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval I 0 T := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact AbsolutelyContinuousOnInterval.refl I 0
    · have hIc1 : ContDiffOn ℝ 1 I (Icc 0 T) := by
        rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT_pos)]
        have hf_cont : Continuous (cfReducedField M α β γ S₀ I₀) :=
          (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).continuous
        have hI_cont : ContinuousOn I (Icc 0 T) := fun t ht ↦
          (hI_prop t ht.1).2.2.continuousAt.continuousWithinAt
        refine ⟨fun t ht ↦ (hI_prop t ht.1).2.2.differentiableAt.differentiableWithinAt, ?_⟩
        refine (hf_cont.continuousOn.comp hI_cont (mapsTo_univ _ _)).congr fun t ht ↦ ?_
        exact (hI_prop t ht.1).2.2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT_pos t ht)
      rw [← uIcc_of_le hT] at hIc1
      exact hIc1.absolutelyContinuousOnInterval
  have hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I :=
    ⟨hI_ac, hI0, fun t ht ↦ (hI_prop t ht.le).2.2⟩
  exact ⟨I, hred, fun J hJ ↦
    reducedCFSystemSol_unique hα hβ hγ hαγ hM hS₀ hI₀ hsum hJ hred⟩

/-- Invariant bounds and positivity dichotomy on $[0, \infty)$ for any solution of the reduced
Caputo–Fabrizio SIS ODE:
$0 \le I(t) \le P_\alpha(S_0, I_0) / (\alpha - (1 - \alpha)\gamma)$, $g_\alpha(I(t)) \ge 0$,
$I(t) > 0$ for all $t \ge 0$ when $I_0 > 0$, and $I(t) = 0$ for all $t \ge 0$ when $I_0 = 0$. -/
theorem reducedCFSystemSol_bounds {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ I t) ∧
      (∀ t ∈ Ici (0 : ℝ), I t ≤ cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ)) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ cfMapG M α β γ S₀ I₀ (I t)) ∧
      (0 < I₀ → ∀ t ∈ Ici (0 : ℝ), 0 < I t) ∧
      (I₀ = 0 → ∀ t ∈ Ici (0 : ℝ), I t = 0) := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ :=
    cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  let Imax := cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ)
  have hI₀_le : I₀ ≤ Imax :=
    (le_div_iff₀ hd_pos).mpr (by
      rw [mul_comm]
      exact cfInvariantP_ge hα.2.le hβ.le hM_pos.le hS₀ hI₀ hsum)
  have hderiv_Ici := hasDerivWithinAt_Ici_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀ hsum hred
  have hI_cont : ContinuousOn I (Ici 0) := continuousOn_Ici_of_ac hred.1
  have hle : ∀ t ∈ Ici (0 : ℝ), I t ≤ Imax := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hI_cont
      (fun s hs ↦ (hderiv_Ici s hs).mono (Ici_subset_Ici.mpr hs)) (by linarith [hred.2.1])
      (fun s _ hgt ↦ ?_)
    exact (cfReducedField_le_neg_mul_of_ge hα hβ hγ hαγ hM hS₀ hI₀ hsum hgt.le).2.le
  have hpos_of_pos : 0 < I₀ → ∀ t ∈ Ici (0 : ℝ), 0 < I t := fun hI₀_pos t ht ↦
    pos_on_Ico_of_reduced_sol hα hβ hγ hαγ hM hS₀ hI₀_pos hsum (by linarith [mem_Ici.mp ht])
      hred.2.1 (fun s hs ↦ hderiv_Ici s hs.1) t ⟨ht, lt_add_one t⟩
  have hzero_of_zero : I₀ = 0 → ∀ t ∈ Ici (0 : ℝ), I t = 0 := by
    rintro rfl t ht
    have hzero_red : IsReducedCFSystemSolIci M α β γ S₀ 0 (fun _ ↦ 0) := by
      refine ⟨fun T hT ↦ (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval, rfl,
        fun s _ ↦ ?_⟩
      have hf0 : cfReducedField M α β γ S₀ 0 0 = 0 := by simp [cfReducedField_def]
      rw [hf0]
      exact hasDerivAt_const s (0 : ℝ)
    exact reducedCFSystemSol_unique hα hβ hγ hαγ hM hS₀ le_rfl hsum hred hzero_red ht
  have hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ I t := fun t ht ↦ by
    rcases eq_or_lt_of_le hI₀ with h0 | hpos
    · exact (hzero_of_zero h0.symm t ht).ge
    · exact (hpos_of_pos hpos t ht).le
  have hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ cfMapG M α β γ S₀ I₀ (I t) := fun t ht ↦
    (cfMapG_nonneg_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum (hnn t ht)).mpr (hle t ht)
  exact ⟨hnn, hle, hg_nn, hpos_of_pos, hzero_of_zero⟩

end Papers.arxiv_2107_02877
