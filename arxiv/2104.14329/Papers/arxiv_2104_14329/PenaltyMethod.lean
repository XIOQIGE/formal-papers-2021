module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao, "Distributional barycenter problem through
data-driven flows", arXiv:2104.14329 (v1), https://arxiv.org/abs/2104.14329. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Adaptive Penalty Method and Slaved-Center Gradient and Hessian Calculus

This module formalizes the adaptive penalty parameter selection, backtracking line search,
positive-semidefinite initial-penalty criterion, and slaved-center gradient and Hessian formulas
for the data-driven distributional barycenter algorithm.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_14329`:

- **Adaptive penalty parameter `λ` selection**:
  - `lambdaMin`: lower bound `α - ⟪gC, gF⟫ / ⟪gF, gF⟫` guaranteeing descent of `L_F`
    along the full gradient direction `gC + λ gF`.
  - `lambdaMin_le_iff_inner_ge`: exact equivalence
    `α * ⟪gF, gF⟫ ≤ ⟪gC + λ • gF, gF⟫ ↔ lambdaMin gC gF α ≤ λ` for `gF ≠ 0`, together with the
    specialization `lambdaMin_piLp_le_iff` on
    `PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`.
  - `lambdaNext`: clamped monotone update `min lamMax (max lamPrev lamMin)`, with
    `lambdaNext_eq_ite`, `lambdaNext_eq_strict_ite`, `le_lambdaNext`,
    `lambdaNext_le`, `le_lambdaNext_of_le`, and
    `penalizedObjective_mono_lambda`.
  - `inner_fullGrad_ge_and_pos` and `exists_step_lt_of_lambdaMin_le`: lower
    bound `α * ‖gF‖² ≤ ⟪gC + λ • gF, gF⟫` and strict local decrease of `L_F` along
    `y ↦ y - η • (gC + λ • gF)` when `lambdaMin gC gF α ≤ λ` and `α > 0`.
  - `lambdaMin_of_stationary` and `lambdaMin_of_stationary_prop`: stationarity
    identity `lambdaMin gC gF α = α + lamPrev` (and `(1 + ω) * lamPrev` for `α = ω * lamPrev`).
  - `posSemidef_one_add_smul_of_eigenvalues_le`, `exists_eigenvalue_neg_eq`,
    and `posSemidef_one_add_inv_max_abs_eigenvalues_neg_smul`: positive semidefiniteness
    of `1 + λ • H_F` for `0 ≤ λ ≤ 1 / M` when `|eigenvalues H_F i| ≤ M`, and exact initial
    criterion `λ₀ = 1 / max |eig(-H_F)|`.
- **Backtracking line search**:
  - `exists_step_lt_of_inner_pos` and `exists_dyadic_step_lt_of_hasGradientAt`:
    finite termination of halving `η ↦ η / 2` with strict decrease of a differentiable objective
    at any non-stationary point.
  - `exists_step_lt_slaved_center` and `exists_dyadic_step_lt_slaved_center`:
    strict slaved-center descent `L (y₀ - η • g_y) (y₀ - η • g_y) < L y₀ (y₀ - η • g_y)` (with
    kernel centers evaluated at the updated iterate on both sides) and finite termination of
    dyadic backtracking.
- **Slaved-center objectives, partial gradients, and implicit Hessian blocks**:
  - `slavedKernelObjective`, `slavedFeatureObjective`, and
    `slavedVecFeatureObjective`: two-argument objectives separating sample positions `y`
    from slaved centers `w`.
  - `hasGradientAt_slavedKernelObjective_coord`,
    `hasGradientAt_slavedFeatureObjective_coord`,
    `hasGradientAt_slavedVecFeatureObjective_coord`, and their joint `L²` Hilbert-space
    versions `hasGradientAt_slavedKernelObjective_piLp`,
    `hasGradientAt_slavedFeatureObjective_piLp`, and
    `hasGradientAt_slavedVecFeatureObjective_piLp`.
  - `hasFDerivAt_diag_of_hasFDerivAt_prod`,
    `implicitGDLinearized_iff_apply_eq`, and
    `implicitGDLinearized_iff_eq_sub_smul_symm`: diagonal chain rule `H_yy + H_yw` and
    exact algebraic rearrangement of the linearized implicit gradient step.
  - `gradL1`, `hessL1YY`, `hessL1YW`,
    `hasFDerivAt_gradL1_diag`: exact block-diagonal `L_1^{yy}` and off-diagonal
    `L_1^{yw}` Fréchet derivative decomposition of the slaved kernel gradient.
  - `gradL2`, `hessL2YY`, `hessL2YW`,
    `hasFDerivAt_gradL2_diag`, and vectorial analogues
    `gradL2Vec`, `hessL2VecYY`, `hessL2VecYW`,
    `hasFDerivAt_gradL2Vec_diag`: exact block-diagonal `L_2^{yy}` and rank-1 outer-product
    coupling `L_2^{yw}` Fréchet derivative decomposition of the slaved parametric gradient.
- **Non-vacuity witness**:
  - `penaltyMethod_twoPoint_witness`: concrete two-point real witness verifying all
    main results jointly.

## Source correspondence

Formalized from `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`),
Section 5 (Equations (23)–(26)) and Appendix A.

## Formalization notes

Three minor notational discrepancies in the compiled source are resolved faithfully:
- In Section 5, item 2(b) (Equation (23)), the three-branch prose rule
  (`λ^n < λ_min < λ^max`, `λ_min > λ^max`, else `λ^n`) falls into the `else` branch `λ^n` at
  the exact boundary `λ_min = λ^max` when `λ^n < λ^max`; we formalize the monotone clamping
  `min λ^max (max λ^n λ_min)` and prove exact agreement with the prose rule away from the
  boundary (and at all `λ_min` with `≤` on the upper branch).
- In Section 5, item 1 (initial `λ_0`), `I + λ H_F` is positive semidefinite for
  `0 ≤ λ ≤ 1 / max |eig(-H_F)|` under the standing assumption that the cost Hessian is the
  identity (matching the canonical squared Euclidean cost `c(x, y) = ‖x - y‖² / 2`) and
  `max |eig(-H_F)| > 0`.
- In Appendix A, the equation for `L_{2,ii}^{yy}` writes `f(y^n)`
  without the summation index `k`, and the equation for `L_{2,ik}^{yw}` writes the outer product
  of two gradients without a transpose symbol; the formalization uses `f(y_k^n)` and the rank-1
  operator `v_k ↦ ⟪∇f(y_k^n), v_k⟫ • ∇f(y_i^n)`.
-/

public section

namespace Papers.arxiv_2104_14329

open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ### Adaptive penalty parameter selection -/

section AdaptiveLambda

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower bound `α - ⟪gC, gF⟫ / ⟪gF, gF⟫` on the penalty parameter `λ` ensuring that the full
gradient `gC + λ • gF` aligns positively with `gF` at threshold `α`. -/
noncomputable def lambdaMin (gC gF : H) (α : ℝ) : ℝ :=
  α - ⟪gC, gF⟫ / ⟪gF, gF⟫

lemma lambdaMin_def (gC gF : H) (α : ℝ) :
    lambdaMin gC gF α = α - ⟪gC, gF⟫ / ⟪gF, gF⟫ := by
  rfl

/-- Clamped monotone penalty parameter update `min lamMax (max lamPrev lamMin)`. -/
def lambdaNext (lamPrev lamMin lamMax : ℝ) : ℝ :=
  min lamMax (max lamPrev lamMin)

lemma lambdaNext_def (lamPrev lamMin lamMax : ℝ) :
    lambdaNext lamPrev lamMin lamMax = min lamMax (max lamPrev lamMin) := by
  rfl

/-- Exact equivalence between the gradient-alignment inequality
`α * ⟪gF, gF⟫ ≤ ⟪gC + lam • gF, gF⟫` and the scalar lower bound `lambdaMin gC gF α ≤ lam`
whenever `gF ≠ 0`. -/
theorem lambdaMin_le_iff_inner_ge {gC gF : H} (hgF : gF ≠ 0) (α lam : ℝ) :
    α * ⟪gF, gF⟫ ≤ ⟪gC + lam • gF, gF⟫ ↔ lambdaMin gC gF α ≤ lam := by
  have hpos : 0 < ⟪gF, gF⟫ := real_inner_self_pos.mpr hgF
  rw [lambdaMin_def, inner_add_left, real_inner_smul_left]
  constructor
  · intro h
    have hdiv : (α - lam) ≤ ⟪gC, gF⟫ / ⟪gF, gF⟫ := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  · intro h
    have hdiv : (α - lam) ≤ ⟪gC, gF⟫ / ⟪gF, gF⟫ := by linarith
    rw [le_div_iff₀ hpos] at hdiv
    linarith

/-- Specialization of the gradient-alignment equivalence to the sample-space `L²` product
`PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`, where `⟪f, g⟫ = ∑ i, ⟪f i, g i⟫`. -/
theorem lambdaMin_piLp_le_iff {N d : ℕ}
    {gC gF : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))} (hgF : gF ≠ 0) (α lam : ℝ) :
    α * ∑ i, ⟪gF i, gF i⟫ ≤ ∑ i, ⟪gC i + lam • gF i, gF i⟫ ↔
      lambdaMin gC gF α ≤ lam := by
  have h1 : ⟪gF, gF⟫ = ∑ i, ⟪gF i, gF i⟫ := PiLp.inner_apply gF gF
  have h2 : ⟪gC + lam • gF, gF⟫ = ∑ i, ⟪gC i + lam • gF i, gF i⟫ := by
    rw [PiLp.inner_apply]
    rfl
  rw [← h1, ← h2]
  exact lambdaMin_le_iff_inner_ge hgF α lam

/-- The clamped monotone update `lambdaNext` agrees with the three-branch rule using `≤` on the
upper threshold whenever `lamPrev ≤ lamMax`. -/
theorem lambdaNext_eq_ite {lamPrev lamMin lamMax : ℝ} (h : lamPrev ≤ lamMax) :
    lambdaNext lamPrev lamMin lamMax =
      if lamPrev < lamMin ∧ lamMin < lamMax then lamMin
      else if lamMax ≤ lamMin then lamMax
      else lamPrev := by
  rw [lambdaNext_def]
  split_ifs with h1 h2
  · rw [max_eq_right h1.1.le, min_eq_right h1.2.le]
  · rw [max_eq_right (h.trans h2), min_eq_left h2]
  · push Not at h1 h2
    have hle : lamMin ≤ lamPrev := by
      by_contra hlt
      exact absurd (h1 (lt_of_not_ge hlt)) (not_le.mpr h2)
    rw [max_eq_left hle, min_eq_right h]

/-- Away from the boundary `lamMin = lamMax`, `lambdaNext` agrees verbatim with the strict
three-branch rule `if lamPrev < lamMin ∧ lamMin < lamMax then lamMin else if lamMax < lamMin
then lamMax else lamPrev`. -/
theorem lambdaNext_eq_strict_ite {lamPrev lamMin lamMax : ℝ}
    (h : lamPrev ≤ lamMax) (hne : lamMin ≠ lamMax) :
    lambdaNext lamPrev lamMin lamMax =
      if lamPrev < lamMin ∧ lamMin < lamMax then lamMin
      else if lamMax < lamMin then lamMax
      else lamPrev := by
  rw [lambdaNext_eq_ite h]
  have hiff : lamMax ≤ lamMin ↔ lamMax < lamMin :=
    ⟨fun hle ↦ lt_of_le_of_ne hle hne.symm, le_of_lt⟩
  simp [hiff]

/-- The penalty parameter update is non-decreasing whenever `lamPrev ≤ lamMax`. -/
theorem le_lambdaNext {lamPrev lamMin lamMax : ℝ} (h : lamPrev ≤ lamMax) :
    lamPrev ≤ lambdaNext lamPrev lamMin lamMax := by
  rw [lambdaNext_def]
  exact le_min h (le_max_left _ _)

/-- The penalty parameter update never exceeds `lamMax`. -/
theorem lambdaNext_le (lamPrev lamMin lamMax : ℝ) :
    lambdaNext lamPrev lamMin lamMax ≤ lamMax := by
  rw [lambdaNext_def]
  exact min_le_left _ _

/-- When `lamMin ≤ lamMax`, the penalty update dominates `lamMin`. -/
theorem le_lambdaNext_of_le {lamPrev lamMin lamMax : ℝ} (h : lamMin ≤ lamMax) :
    lamMin ≤ lambdaNext lamPrev lamMin lamMax := by
  rw [lambdaNext_def]
  exact le_min h (le_max_right _ _)

/-- Non-negativity of `L_F` implies monotonicity of the penalized objective `L_C + λ L_F` in `λ`. -/
theorem penalizedObjective_mono_lambda {L_C L_F lam₁ lam₂ : ℝ}
    (hLF : 0 ≤ L_F) (hlam : lam₁ ≤ lam₂) :
    L_C + lam₁ * L_F ≤ L_C + lam₂ * L_F := by
  nlinarith

/-- Lower bound `α * ‖gF‖² ≤ ⟪gC + lam • gF, gF⟫` and strict positivity of the directional
inner product whenever `gF ≠ 0`, `0 < α`, and `lambdaMin gC gF α ≤ lam`. -/
theorem inner_fullGrad_ge_and_pos {gC gF : H} {α lam : ℝ}
    (hgF : gF ≠ 0) (hα : 0 < α) (hlam : lambdaMin gC gF α ≤ lam) :
    α * ‖gF‖ ^ 2 ≤ ⟪gC + lam • gF, gF⟫ ∧ 0 < ⟪gC + lam • gF, gF⟫ := by
  have hge : α * ⟪gF, gF⟫ ≤ ⟪gC + lam • gF, gF⟫ :=
    (lambdaMin_le_iff_inner_ge hgF α lam).mpr hlam
  rw [real_inner_self_eq_norm_sq] at hge
  have hpos : 0 < α * ‖gF‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hgF))
  exact ⟨hge, hpos.trans_le hge⟩

/-- Stationarity identity: if `gC + lamPrev • gF = 0` and `gF ≠ 0`, then
`lambdaMin gC gF α = α + lamPrev`. -/
theorem lambdaMin_of_stationary {gC gF : H} {α lamPrev : ℝ}
    (hstat : gC + lamPrev • gF = 0) (hgF : gF ≠ 0) :
    lambdaMin gC gF α = α + lamPrev := by
  have hgC : gC = -(lamPrev • gF) := eq_neg_of_add_eq_zero_left hstat
  have hne : ⟪gF, gF⟫ ≠ 0 := (real_inner_self_pos.mpr hgF).ne'
  rw [lambdaMin_def, hgC, inner_neg_left, real_inner_smul_left, neg_div,
    mul_div_cancel_right₀ _ hne, sub_neg_eq_add]

/-- Adaptive proportional threshold rule at stationarity: setting `α = ω * lamPrev` gives
`lambdaMin gC gF (ω * lamPrev) = (1 + ω) * lamPrev`. -/
theorem lambdaMin_of_stationary_prop {gC gF : H} {ω lamPrev : ℝ}
    (hstat : gC + lamPrev • gF = 0) (hgF : gF ≠ 0) :
    lambdaMin gC gF (ω * lamPrev) = (1 + ω) * lamPrev := by
  rw [lambdaMin_of_stationary hstat hgF]
  ring

end AdaptiveLambda

/-! ### Strict descent along gradient directions and backtracking termination -/

section DescentAndBacktracking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `F : H → ℝ` has gradient `g` at `y` and `v : H` satisfies `0 < ⟪v, g⟫`, then `F` decreases
strictly along `y - η • v` for all sufficiently small positive step sizes `η`. -/
theorem exists_step_lt_of_inner_pos {F : H → ℝ} {g y v : H}
    (hF : HasGradientAt F g y) (hv : 0 < ⟪v, g⟫) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → F (y - η • v) < F y := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ F (y - t • v)) (-⟪g, v⟫) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_smul (hasDerivAt_const (0 : ℝ) v)
    have hline : HasDerivAt (fun t : ℝ ↦ y - t • v) (-v) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_sub hsmul
    have hFy : HasFDerivAt F (InnerProductSpace.toDual ℝ H g) (y - (0 : ℝ) • v) := by
      simpa using hF.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (y - t • v))
        (InnerProductSpace.toDual ℝ H g (-v)) (0 : ℝ) :=
      hFy.comp_hasDerivAt (0 : ℝ) hline
    simpa [InnerProductSpace.toDual_apply_apply, inner_neg_right] using hcomp
  have hneg : -⟪g, v⟫ < 0 := by
    rw [real_inner_comm]
    linarith
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (F (y - t • v) - F y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-⟪g, v⟫)) := by
    simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
  have hev : {t : ℝ | t⁻¹ * (F (y - t • v) - F y) < 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    hslope.eventually (gt_mem_nhds hneg)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨η₀, hη₀, hball⟩ := hev
  refine ⟨η₀, hη₀, fun η hη_pos hη_lt ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hη_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_lt
  have hlt : η⁻¹ * (F (y - η • v) - F y) < 0 := hball hmem
  have hsub : F (y - η • v) - F y < 0 := by
    nlinarith [inv_pos.mpr hη_pos, mul_inv_cancel₀ hη_pos.ne']
  linarith

/-- Descent property for `L_F` along the full gradient direction `gC + lam • gF`: when `gF ≠ 0`,
`0 < α`, `lambdaMin gC gF α ≤ lam`, and `HasGradientAt L_F gF y`, `L_F` decreases strictly for
all sufficiently small positive step sizes `η`. -/
theorem exists_step_lt_of_lambdaMin_le {L_F : H → ℝ} {gC gF y : H} {α lam : ℝ}
    (hgF : gF ≠ 0) (hα : 0 < α) (hlam : lambdaMin gC gF α ≤ lam)
    (hLF : HasGradientAt L_F gF y) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → L_F (y - η • (gC + lam • gF)) < L_F y :=
  exists_step_lt_of_inner_pos hLF (inner_fullGrad_ge_and_pos hgF hα hlam).2

/-- Finite termination of dyadic backtracking line search: at any point `y` where `L : H → ℝ` has
a nonzero gradient `g`, halving an initial step size `η₀ > 0` yields a strict decrease of `L` in
finitely many steps. -/
theorem exists_dyadic_step_lt_of_hasGradientAt {L : H → ℝ} {g y : H} {η₀ : ℝ}
    (hL : HasGradientAt L g y) (hg : g ≠ 0) (hη₀ : 0 < η₀) :
    ∃ k : ℕ, L (y - (η₀ / 2 ^ k) • g) < L y := by
  obtain ⟨δ, hδ, hdec⟩ := exists_step_lt_of_inner_pos hL (real_inner_self_pos.mpr hg)
  have htend : Filter.Tendsto (fun k : ℕ ↦ η₀ * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul η₀
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, ?_⟩
  have hstep_pos : 0 < η₀ / 2 ^ k := div_pos hη₀ (pow_pos (by norm_num) k)
  have hstep_lt : η₀ / 2 ^ k < δ := by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hk
  exact hdec (η₀ / 2 ^ k) hstep_pos hstep_lt

/-- Slaved-center strict descent: if `(y, w) ↦ L y w` has joint Fréchet derivative
`(g_y, g_w)` at `(y₀, y₀)` with `g_y ≠ 0`, then for all sufficiently small `η > 0`,
`L (y₀ - η • g_y) (y₀ - η • g_y) < L y₀ (y₀ - η • g_y)` (evaluating the slaved centers at
`y^{n+1}` on both sides). -/
theorem exists_step_lt_slaved_center {L : H → H → ℝ} {g_y g_w y₀ : H}
    (hL : HasFDerivAt (fun p : H × H ↦ L p.1 p.2)
      ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
       (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (y₀, y₀))
    (hg : g_y ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      L (y₀ - η • g_y) (y₀ - η • g_y) < L y₀ (y₀ - η • g_y) := by
  let Φ : ℝ → ℝ := fun t ↦ L (y₀ - t • g_y) (y₀ - t • g_y) - L y₀ (y₀ - t • g_y)
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • g_y) g_y (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_smul (hasDerivAt_const (0 : ℝ) g_y)
  have hline : HasDerivAt (fun t : ℝ ↦ y₀ - t • g_y) (-g_y) (0 : ℝ) := by
    simpa using (hasDerivAt_const (0 : ℝ) y₀).fun_sub hsmul
  have hpair1 : HasDerivAt (fun t : ℝ ↦ (y₀ - t • g_y, y₀ - t • g_y)) (-g_y, -g_y) (0 : ℝ) :=
    hline.prodMk hline
  have hpair2 : HasDerivAt (fun t : ℝ ↦ (y₀, y₀ - t • g_y)) (0, -g_y) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) y₀).prodMk hline
  have hL1 : HasFDerivAt (fun p : H × H ↦ L p.1 p.2)
      ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
       (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H))
      (y₀ - (0 : ℝ) • g_y, y₀ - (0 : ℝ) • g_y) := by
    simpa using hL
  have hL2 : HasFDerivAt (fun p : H × H ↦ L p.1 p.2)
      ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
       (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H))
      (y₀, y₀ - (0 : ℝ) • g_y) := by
    simpa using hL
  have hcomp1 := hL1.comp_hasDerivAt (0 : ℝ) hpair1
  have hcomp2 := hL2.comp_hasDerivAt (0 : ℝ) hpair2
  have hderiv : HasDerivAt Φ (-⟪g_y, g_y⟫) (0 : ℝ) := by
    have hsub : HasDerivAt Φ
        (((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
          (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (-g_y, -g_y) -
        ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
          (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (0, -g_y))
        (0 : ℝ) :=
      hcomp1.fun_sub hcomp2
    have hval :
        ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
          (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (-g_y, -g_y) -
        ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
          (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (0, -g_y) =
        -⟪g_y, g_y⟫ := by
      simp [InnerProductSpace.toDual_apply_apply, inner_neg_right]
    rw [hval] at hsub
    exact hsub
  have hneg : -⟪g_y, g_y⟫ < 0 := neg_lt_zero.mpr (real_inner_self_pos.mpr hg)
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Φ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-⟪g_y, g_y⟫)) := by
    simpa [Φ, smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
  have hev : {t : ℝ | t⁻¹ * Φ t < 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    hslope.eventually (gt_mem_nhds hneg)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨η₀, hη₀, hball⟩ := hev
  refine ⟨η₀, hη₀, fun η hη_pos hη_lt ↦ ?_⟩
  have hmem : η ∈ Metric.ball (0 : ℝ) η₀ ∩ Set.Ioi (0 : ℝ) := by
    refine ⟨?_, hη_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_lt
  have hlt : η⁻¹ * Φ η < 0 := hball hmem
  have hsub : Φ η < 0 := by
    nlinarith [inv_pos.mpr hη_pos, mul_inv_cancel₀ hη_pos.ne']
  exact sub_neg.mp hsub

/-- Finite termination of dyadic backtracking line search under the slaved-center descent
criterion: if `(y, w) ↦ L y w` has joint Fréchet derivative `(g_y, g_w)` at `(y₀, y₀)` with
`g_y ≠ 0`, then halving an initial step size `η₀ > 0` yields
`L (y₀ - (η₀ / 2 ^ k) • g_y) (y₀ - (η₀ / 2 ^ k) • g_y) < L y₀ (y₀ - (η₀ / 2 ^ k) • g_y)`
in finitely many steps. -/
theorem exists_dyadic_step_lt_slaved_center {L : H → H → ℝ} {g_y g_w y₀ : H} {η₀ : ℝ}
    (hL : HasFDerivAt (fun p : H × H ↦ L p.1 p.2)
      ((InnerProductSpace.toDual ℝ H g_y).comp (ContinuousLinearMap.fst ℝ H H) +
       (InnerProductSpace.toDual ℝ H g_w).comp (ContinuousLinearMap.snd ℝ H H)) (y₀, y₀))
    (hg : g_y ≠ 0) (hη₀ : 0 < η₀) :
    ∃ k : ℕ,
      L (y₀ - (η₀ / 2 ^ k) • g_y) (y₀ - (η₀ / 2 ^ k) • g_y) <
        L y₀ (y₀ - (η₀ / 2 ^ k) • g_y) := by
  obtain ⟨δ, hδ, hdec⟩ := exists_step_lt_slaved_center hL hg
  have htend : Filter.Tendsto (fun k : ℕ ↦ η₀ * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul η₀
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, ?_⟩
  have hstep_pos : 0 < η₀ / 2 ^ k := div_pos hη₀ (pow_pos (by norm_num) k)
  have hstep_lt : η₀ / 2 ^ k < δ := by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hk
  exact hdec (η₀ / 2 ^ k) hstep_pos hstep_lt

end DescentAndBacktracking

/-! ### Initial penalty parameter positive-semidefiniteness criterion -/

section InitialLambdaPSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `H_F` is a real symmetric matrix whose eigenvalues satisfy `|H_F.eigenvalues i| ≤ M` with
`0 < M`, then `1 + lam • H_F` is positive semidefinite for every `lam` with `0 ≤ lam ≤ 1 / M`. -/
theorem posSemidef_one_add_smul_of_eigenvalues_le {H_F : Matrix ι ι ℝ}
    (hHF : H_F.IsHermitian) {M lam : ℝ} (hM : 0 < M)
    (heig : ∀ i, |hHF.eigenvalues i| ≤ M) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / M) :
    (1 + lam • H_F).PosSemidef := by
  have hconj : 1 + lam • H_F =
      Unitary.conjStarAlgAut ℝ _ hHF.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ 1 + lam * hHF.eigenvalues i) := by
    simpa [neg_smul, sub_neg_eq_add, neg_mul] using
      hHF.one_sub_smul_eq_conjStarAlgAut_diagonal (-lam)
  rw [hconj, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posSemidef_diagonal_iff]
  intro i
  have h1 : -M ≤ hHF.eigenvalues i := neg_le_of_abs_le (heig i)
  have h2 : lam * M ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam hM.le
    simpa [one_div, inv_mul_cancel₀ hM.ne'] using this
  have h3 : -(lam * M) ≤ lam * hHF.eigenvalues i := by
    nlinarith
  linarith

/-- Eigenvalues of `-H_F` have the same absolute-value bound as those of `H_F`: every eigenvalue of
`H_F` is the negative of an eigenvalue of `-H_F`. -/
theorem exists_eigenvalue_neg_eq {H_F : Matrix ι ι ℝ} (hHF : H_F.IsHermitian) (i : ι) :
    ∃ j : ι, (-hHF.neg.eigenvalues j) = hHF.eigenvalues i := by
  have hmem : hHF.eigenvalues i ∈ spectrum ℝ H_F := hHF.eigenvalues_mem_spectrum_real i
  have hmem_neg : -hHF.eigenvalues i ∈ spectrum ℝ (-H_F) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem ⊢
    have heq : (-hHF.eigenvalues i) • (1 : Matrix ι ι ℝ) - (-H_F) =
        -(hHF.eigenvalues i • (1 : Matrix ι ι ℝ) - H_F) := by
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    intro hu
    exact hmem (by simpa using hu.neg)
  rw [hHF.neg.spectrum_real_eq_range_eigenvalues] at hmem_neg
  obtain ⟨j, hj⟩ := hmem_neg
  exact ⟨j, by linarith⟩

/-- Exact initial penalty criterion `λ₀ = 1 / max |eig(-H_F)|`: if `H_F` is a real symmetric matrix
on a nonempty finite index type `ι` with `M = sup_i |(-H_F).eigenvalues i| > 0`, then
`1 + (1 / M) • H_F` is positive semidefinite. -/
theorem posSemidef_one_add_inv_max_abs_eigenvalues_neg_smul [Nonempty ι]
    {H_F : Matrix ι ι ℝ} (hHF : H_F.IsHermitian)
    (hM : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hHF.neg.eigenvalues i|)) :
    (1 + (1 / Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hHF.neg.eigenvalues i|)) •
      H_F).PosSemidef := by
  refine posSemidef_one_add_smul_of_eigenvalues_le hHF hM (fun i ↦ ?_) (by positivity) le_rfl
  obtain ⟨j, hj⟩ := exists_eigenvalue_neg_eq hHF i
  rw [← hj, abs_neg]
  exact Finset.le_sup' (fun k ↦ |hHF.neg.eigenvalues k|) (Finset.mem_univ j)

end InitialLambdaPSD

/-! ### Slaved-center objectives and exact partial gradients -/

section SlavedObjectiveDefs

variable {N m : ℕ} {E : Type*}

/-- Two-argument kernel-density penalized objective `L_1(y, w)` separating sample positions `y`
from slaved kernel centers `w`:
`∑ i, c i (y i) + lam * ∑ i, ∑ k, Ka (y i) (w k) * C i k`. -/
def slavedKernelObjective (c : Fin N → E → ℝ) (Ka : E → E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) : ℝ :=
  ∑ i, c i (y i) + lam * ∑ i, ∑ k, Ka (y i) (w k) * C i k

lemma slavedKernelObjective_def (c : Fin N → E → ℝ) (Ka : E → E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) :
    slavedKernelObjective c Ka C lam y w =
      ∑ i, c i (y i) + lam * ∑ i, ∑ k, Ka (y i) (w k) * C i k := by
  rfl

/-- Two-argument scalar feature penalized objective `L_2(y, w)` separating sample positions `y`
from slaved feature evaluations at `w`:
`∑ i, c i (y i) + lam * ∑ i, ∑ k, f (y i) * f (w k) * C k i`. -/
def slavedFeatureObjective (c : Fin N → E → ℝ) (f : E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) : ℝ :=
  ∑ i, c i (y i) + lam * ∑ i, ∑ k, f (y i) * f (w k) * C k i

lemma slavedFeatureObjective_def (c : Fin N → E → ℝ) (f : E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) :
    slavedFeatureObjective c f C lam y w =
      ∑ i, c i (y i) + lam * ∑ i, ∑ k, f (y i) * f (w k) * C k i := by
  rfl

/-- Two-argument vectorial feature penalized objective `L_2(y, w)` with `m` feature components:
`∑ i, c i (y i) + lam * ∑ l, ∑ i, ∑ k, f l (y i) * f l (w k) * C k i`. -/
def slavedVecFeatureObjective (c : Fin N → E → ℝ) (f : Fin m → E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) : ℝ :=
  ∑ i, c i (y i) + lam * ∑ l, ∑ i, ∑ k, f l (y i) * f l (w k) * C k i

lemma slavedVecFeatureObjective_def (c : Fin N → E → ℝ) (f : Fin m → E → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) :
    slavedVecFeatureObjective c f C lam y w =
      ∑ i, c i (y i) + lam * ∑ l, ∑ i, ∑ k, f l (y i) * f l (w k) * C k i := by
  rfl

end SlavedObjectiveDefs

section SlavedObjectiveGradients

variable {N m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_add_grad {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun u ↦ f u + g u) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_const_mul_grad {f : E → ℝ} {f' x : E} (a : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun u ↦ a * f u) (a • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_smul a

private lemma hasGradientAt_mul_const_grad {f : E → ℝ} {f' x : E} (a : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun u ↦ f u * a) (a • f') x := by
  simpa [mul_comm] using hasGradientAt_const_mul_grad a hf

private lemma hasGradientAt_finset_sum_grad {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    {f' : ι → E} {x : E} (hf : ∀ j ∈ s, HasGradientAt (f j) (f' j) x) :
    HasGradientAt (fun u ↦ ∑ j ∈ s, f j u) (∑ j ∈ s, f' j) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum (fun j hj ↦ (hf j hj).hasFDerivAt)

private lemma hasGradientAt_sum_update_single {c : Fin N → E → ℝ} {i : Fin N} {y : Fin N → E}
    {gc : E} (hc : HasGradientAt (c i) gc (y i)) :
    HasGradientAt (fun u : E ↦ ∑ j, c j (Function.update y i u j)) gc (y i) := by
  have hsum : HasGradientAt (fun u : E ↦ ∑ j, c j (Function.update y i u j))
      (∑ j : Fin N, if j = i then gc else 0) (y i) := by
    refine hasGradientAt_finset_sum_grad Finset.univ fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa using hc
    · have hcongr : (fun u : E ↦ c j (Function.update y i u j)) = fun _ ↦ c j (y j) := by
        ext u
        simp [hji]
      rw [hcongr]
      simpa [hji] using hasGradientAt_const (𝕜 := ℝ) (y i) (c j (y j))
  simpa using hsum

/-- Exact partial gradient of the slaved kernel objective `L_1(y, w)` with respect to `y i`,
holding `w` and `{y j | j ≠ i}` fixed:
`∇_{y_i} L_1(y, w) = gc + lam • ∑ k, C i k • gKa k`. -/
theorem hasGradientAt_slavedKernelObjective_coord
    {c : Fin N → E → ℝ} {Ka : E → E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y w : Fin N → E} {i : Fin N} {gc : E} {gKa : Fin N → E}
    (hc : HasGradientAt (c i) gc (y i))
    (hKa : ∀ k, HasGradientAt (fun u ↦ Ka u (w k)) (gKa k) (y i)) :
    HasGradientAt (fun u ↦ slavedKernelObjective c Ka C lam (Function.update y i u) w)
      (gc + lam • ∑ k, C i k • gKa k) (y i) := by
  simp only [slavedKernelObjective_def]
  refine hasGradientAt_add_grad (hasGradientAt_sum_update_single hc) ?_
  refine hasGradientAt_const_mul_grad lam ?_
  have hinner : HasGradientAt (fun u ↦ ∑ k, Ka u (w k) * C i k) (∑ k, C i k • gKa k) (y i) :=
    hasGradientAt_finset_sum_grad Finset.univ fun k _ ↦
      hasGradientAt_mul_const_grad (C i k) (hKa k)
  exact hasGradientAt_sum_update_single (c := fun j u ↦ ∑ k, Ka u (w k) * C j k) hinner

/-- Exact partial gradient of the slaved scalar-feature objective `L_2(y, w)` with respect to `y i`,
holding `w` and `{y j | j ≠ i}` fixed:
`∇_{y_i} L_2(y, w) = gc + (lam * ∑ k, f (w k) * C k i) • gf`. -/
theorem hasGradientAt_slavedFeatureObjective_coord
    {c : Fin N → E → ℝ} {f : E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y w : Fin N → E} {i : Fin N} {gc gf : E}
    (hc : HasGradientAt (c i) gc (y i))
    (hf : HasGradientAt f gf (y i)) :
    HasGradientAt (fun u ↦ slavedFeatureObjective c f C lam (Function.update y i u) w)
      (gc + (lam * ∑ k, f (w k) * C k i) • gf) (y i) := by
  simp only [slavedFeatureObjective_def]
  refine hasGradientAt_add_grad (hasGradientAt_sum_update_single hc) ?_
  have hbase : HasGradientAt (fun u ↦ f u * ∑ k, f (w k) * C k i)
      ((∑ k, f (w k) * C k i) • gf) (y i) :=
    hasGradientAt_mul_const_grad (∑ k, f (w k) * C k i) hf
  have hgrad := hasGradientAt_const_mul_grad lam
    (hasGradientAt_sum_update_single (c := fun j u ↦ f u * ∑ k, f (w k) * C k j) hbase)
  have hfun : (fun u : E ↦ lam * ∑ j, ∑ k, f (Function.update y i u j) * f (w k) * C k j) =
      (fun u : E ↦ lam * ∑ j, f (Function.update y i u j) * ∑ k, f (w k) * C k j) := by
    ext u
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  simpa [smul_smul] using hgrad

/-- Exact partial gradient of the slaved vectorial-feature objective `L_2(y, w)` with respect to
`y i`, holding `w` and `{y j | j ≠ i}` fixed:
`∇_{y_i} L_2(y, w) = gc + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l`. -/
theorem hasGradientAt_slavedVecFeatureObjective_coord
    {c : Fin N → E → ℝ} {f : Fin m → E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y w : Fin N → E} {i : Fin N} {gc : E} {gf : Fin m → E}
    (hc : HasGradientAt (c i) gc (y i))
    (hf : ∀ l, HasGradientAt (f l) (gf l) (y i)) :
    HasGradientAt (fun u ↦ slavedVecFeatureObjective c f C lam (Function.update y i u) w)
      (gc + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l) (y i) := by
  simp only [slavedVecFeatureObjective_def]
  refine hasGradientAt_add_grad (hasGradientAt_sum_update_single hc) ?_
  refine hasGradientAt_const_mul_grad lam ?_
  refine hasGradientAt_finset_sum_grad Finset.univ fun l _ ↦ ?_
  have hbase : HasGradientAt (fun u ↦ f l u * ∑ k, f l (w k) * C k i)
      ((∑ k, f l (w k) * C k i) • gf l) (y i) :=
    hasGradientAt_mul_const_grad (∑ k, f l (w k) * C k i) (hf l)
  have hgrad := hasGradientAt_sum_update_single
    (c := fun j u ↦ f l u * ∑ k, f l (w k) * C k j) hbase
  have hfun : (fun u : E ↦ ∑ j, ∑ k, f l (Function.update y i u j) * f l (w k) * C k j) =
      (fun u : E ↦ ∑ j, f l (Function.update y i u j) * ∑ k, f l (w k) * C k j) := by
    ext u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hfun]

private lemma hasGradientAt_piLp_sum_coord {g : Fin N → E → ℝ} {y : PiLp 2 (fun _ : Fin N ↦ E)}
    {gg : Fin N → E} (hg : ∀ i, HasGradientAt (g i) (gg i) (y i)) :
    HasGradientAt (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ ∑ i, g i (z i))
      (WithLp.toLp 2 gg) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ ∑ i, g i (z i))
      (∑ i, (InnerProductSpace.toDual ℝ E (gg i)).comp
        (PiLp.proj (p := 2) (fun _ : Fin N ↦ E) i)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (hg i).hasFDerivAt.comp y (PiLp.proj (p := 2) (fun _ : Fin N ↦ E) i).hasFDerivAt
  have heq : InnerProductSpace.toDual ℝ (PiLp 2 (fun _ : Fin N ↦ E)) (WithLp.toLp 2 gg) =
      ∑ i, (InnerProductSpace.toDual ℝ E (gg i)).comp
        (PiLp.proj (p := 2) (fun _ : Fin N ↦ E) i) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  rw [heq]
  exact hsum

/-- Exact joint `L²` Hilbert-space gradient of `y ↦ slavedKernelObjective c Ka C lam y.ofLp w` on
`PiLp 2 (fun _ : Fin N ↦ E)` holding the slaved centers `w` fixed: its `i`-th component is
`gc i + lam • ∑ k, C i k • gKa i k`. -/
theorem hasGradientAt_slavedKernelObjective_piLp
    {c : Fin N → E → ℝ} {Ka : E → E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y : PiLp 2 (fun _ : Fin N ↦ E)} {w : Fin N → E} {gc : Fin N → E} {gKa : Fin N → Fin N → E}
    (hc : ∀ i, HasGradientAt (c i) (gc i) (y i))
    (hKa : ∀ i k, HasGradientAt (fun u ↦ Ka u (w k)) (gKa i k) (y i)) :
    HasGradientAt
      (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ slavedKernelObjective c Ka C lam z.ofLp w)
      (WithLp.toLp 2 fun i ↦ gc i + lam • ∑ k, C i k • gKa i k) y := by
  have hfun : (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ slavedKernelObjective c Ka C lam z.ofLp w) =
      fun z ↦ ∑ i, (c i (z i) + lam * ∑ k, Ka (z i) (w k) * C i k) := by
    ext z
    simp [slavedKernelObjective_def, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hfun]
  refine hasGradientAt_piLp_sum_coord
      (g := fun i u ↦ c i u + lam * ∑ k, Ka u (w k) * C i k) fun i ↦ ?_
  refine hasGradientAt_add_grad (hc i) ?_
  refine hasGradientAt_const_mul_grad lam ?_
  exact hasGradientAt_finset_sum_grad Finset.univ fun k _ ↦
    hasGradientAt_mul_const_grad (C i k) (hKa i k)

/-- Exact joint `L²` Hilbert-space gradient of `y ↦ slavedFeatureObjective c f C lam y.ofLp w` on
`PiLp 2 (fun _ : Fin N ↦ E)` holding `w` fixed: its `i`-th component is
`gc i + (lam * ∑ k, f (w k) * C k i) • gf i`. -/
theorem hasGradientAt_slavedFeatureObjective_piLp
    {c : Fin N → E → ℝ} {f : E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y : PiLp 2 (fun _ : Fin N ↦ E)} {w : Fin N → E} {gc gf : Fin N → E}
    (hc : ∀ i, HasGradientAt (c i) (gc i) (y i))
    (hf : ∀ i, HasGradientAt f (gf i) (y i)) :
    HasGradientAt
      (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ slavedFeatureObjective c f C lam z.ofLp w)
      (WithLp.toLp 2 fun i ↦ gc i + (lam * ∑ k, f (w k) * C k i) • gf i) y := by
  have hfun : (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ slavedFeatureObjective c f C lam z.ofLp w) =
      fun z ↦ ∑ i, (c i (z i) + (lam * ∑ k, f (w k) * C k i) * f (z i)) := by
    ext z
    simp only [slavedFeatureObjective_def, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  refine hasGradientAt_piLp_sum_coord
      (g := fun i u ↦ c i u + (lam * ∑ k, f (w k) * C k i) * f u) fun i ↦ ?_
  exact hasGradientAt_add_grad (hc i)
    (hasGradientAt_const_mul_grad (lam * ∑ k, f (w k) * C k i) (hf i))

/-- Exact joint `L²` Hilbert-space gradient of `y ↦ slavedVecFeatureObjective c f C lam y.ofLp w`
on `PiLp 2 (fun _ : Fin N ↦ E)` holding `w` fixed: its `i`-th component is
`gc i + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l i`. -/
theorem hasGradientAt_slavedVecFeatureObjective_piLp
    {c : Fin N → E → ℝ} {f : Fin m → E → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y : PiLp 2 (fun _ : Fin N ↦ E)} {w : Fin N → E} {gc : Fin N → E} {gf : Fin m → Fin N → E}
    (hc : ∀ i, HasGradientAt (c i) (gc i) (y i))
    (hf : ∀ l i, HasGradientAt (f l) (gf l i) (y i)) :
    HasGradientAt
      (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ slavedVecFeatureObjective c f C lam z.ofLp w)
      (WithLp.toLp 2 fun i ↦ gc i + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l i) y := by
  have hfun : (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦
      slavedVecFeatureObjective c f C lam z.ofLp w) =
      fun z ↦ ∑ i, (c i (z i) + lam * ∑ l, (∑ k, f l (w k) * C k i) * f l (z i)) := by
    ext z
    simp only [slavedVecFeatureObjective_def, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  refine hasGradientAt_piLp_sum_coord
      (g := fun i u ↦ c i u + lam * ∑ l, (∑ k, f l (w k) * C k i) * f l u) fun i ↦ ?_
  refine hasGradientAt_add_grad (hc i) ?_
  refine hasGradientAt_const_mul_grad lam ?_
  exact hasGradientAt_finset_sum_grad Finset.univ fun l _ ↦
    hasGradientAt_const_mul_grad (∑ k, f l (w k) * C k i) (hf l i)

end SlavedObjectiveGradients

/-! ### Implicit gradient descent linearization and algebraic rearrangement -/

section ImplicitGDLinearization

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Diagonal Fréchet derivative of a two-argument map `G : H → H → H`: if `(y, w) ↦ G y w` has
partial derivatives `H_yy` and `H_yw` at `(y₀, y₀)`, then `y ↦ G y y` has Fréchet derivative
`H_yy + H_yw` at `y₀`. -/
theorem hasFDerivAt_diag_of_hasFDerivAt_prod {G : H → H → H} {H_yy H_yw : H →L[ℝ] H} {y₀ : H}
    (hG : HasFDerivAt (fun p : H × H ↦ G p.1 p.2)
      (H_yy.comp (ContinuousLinearMap.fst ℝ H H) + H_yw.comp (ContinuousLinearMap.snd ℝ H H))
      (y₀, y₀)) :
    HasFDerivAt (fun y ↦ G y y) (H_yy + H_yw) y₀ := by
  have hdiag : HasFDerivAt (fun y : H ↦ (y, y))
      ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)) y₀ :=
    (hasFDerivAt_id y₀).prodMk (hasFDerivAt_id y₀)
  have hcomp :=
    HasFDerivAt.comp (g := fun p : H × H ↦ G p.1 p.2) (f := fun y : H ↦ (y, y)) y₀ hG hdiag
  have heq : H_yy + H_yw =
      (H_yy.comp (ContinuousLinearMap.fst ℝ H H) + H_yw.comp (ContinuousLinearMap.snd ℝ H H)).comp
        ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)) := by
    ext v
    simp
  rw [heq]
  exact hcomp

/-- Exact algebraic rearrangement of the linearized implicit gradient descent step
`y₁ = y₀ - η • (g₀ + A (y₁ - y₀))` into `(I + η • A) (y₁ - y₀) = -(η • g₀)`. -/
theorem implicitGDLinearized_iff_apply_eq (A : H →L[ℝ] H) (y₀ y₁ g₀ : H) (η : ℝ) :
    y₁ = y₀ - η • (g₀ + A (y₁ - y₀)) ↔
      (ContinuousLinearMap.id ℝ H + η • A) (y₁ - y₀) = -(η • g₀) := by
  have hA : (ContinuousLinearMap.id ℝ H + η • A) (y₁ - y₀) =
      (y₁ - y₀) + η • A (y₁ - y₀) := by simp
  rw [hA, smul_add]
  constructor
  · intro h
    have h1 : y₁ - y₀ = -(η • g₀ + η • A (y₁ - y₀)) := by
      have h0 := congrArg (fun z : H ↦ z - y₀) h
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
    calc
      (y₁ - y₀) + η • A (y₁ - y₀)
          = -(η • g₀ + η • A (y₁ - y₀)) + η • A (y₁ - y₀) :=
            congrArg (fun z : H ↦ z + η • A (y₁ - y₀)) h1
      _ = -(η • g₀) := by abel
  · intro h
    have h1 : y₁ - y₀ = -(η • g₀) - η • A (y₁ - y₀) := eq_sub_of_add_eq h
    calc
      y₁ = (y₁ - y₀) + y₀ := (sub_add_cancel y₁ y₀).symm
      _ = (-(η • g₀) - η • A (y₁ - y₀)) + y₀ := congrArg (fun z : H ↦ z + y₀) h1
      _ = y₀ - (η • g₀ + η • A (y₁ - y₀)) := by abel

/-- Explicit inversion of the linearized implicit gradient descent step: when `I + η • A` is
represented by a continuous linear equivalence `M : H ≃L[ℝ] H`,
`y₁ = y₀ - η • (g₀ + A (y₁ - y₀))` holds if and only if `y₁ = y₀ - η • M.symm g₀`. -/
theorem implicitGDLinearized_iff_eq_sub_smul_symm {A : H →L[ℝ] H} {M : H ≃L[ℝ] H} {η : ℝ}
    (hM : (M : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H + η • A) (y₀ y₁ g₀ : H) :
    y₁ = y₀ - η • (g₀ + A (y₁ - y₀)) ↔ y₁ = y₀ - η • M.symm g₀ := by
  rw [implicitGDLinearized_iff_apply_eq, ← hM]
  constructor
  · intro h
    have hdiff : y₁ - y₀ = -(η • M.symm g₀) := by
      apply M.injective
      simpa [ContinuousLinearEquiv.coe_coe, map_neg, map_smul] using h
    calc
      y₁ = (y₁ - y₀) + y₀ := (sub_add_cancel y₁ y₀).symm
      _ = -(η • M.symm g₀) + y₀ := by rw [hdiff]
      _ = y₀ - η • M.symm g₀ := by abel
  · intro h
    have hdiff : y₁ - y₀ = -(η • M.symm g₀) := by
      rw [h]
      abel
    rw [hdiff]
    simp [ContinuousLinearEquiv.coe_coe, map_neg, map_smul]

end ImplicitGDLinearization

/-! ### Exact block Hessian formulas for `L_1` and `L_2` -/

section BlockHessianDefs

variable {N m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinatewise partial gradient map `(y, w) ↦ ∇_y L_1(y, w)` for the kernel density objective:
`(gradL1 gc gKa C lam y w) i = gc i (y i) + lam • ∑ k, C i k • gKa (y i) (w k)`. -/
def gradL1 (gc : Fin N → E → E) (gKa : E → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) : Fin N → E :=
  fun i ↦ gc i (y i) + lam • ∑ k, C i k • gKa (y i) (w k)

lemma gradL1_def (gc : Fin N → E → E) (gKa : E → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) :
    gradL1 gc gKa C lam y w =
      fun i ↦ gc i (y i) + lam • ∑ k, C i k • gKa (y i) (w k) := by
  rfl

@[simp, grind =]
lemma gradL1_apply (gc : Fin N → E → E) (gKa : E → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) (i : Fin N) :
    gradL1 gc gKa C lam y w i = gc i (y i) + lam • ∑ k, C i k • gKa (y i) (w k) := by
  rfl

/-- Block-diagonal first-argument Hessian operator `L_1^{yy}` acting on `v : Fin N → E` by
`(hessL1YY Hc HKa_yy C lam v) i = Hc i (v i) + lam • ∑ k, C i k • HKa_yy i k (v i)`. -/
def hessL1YY (Hc : Fin N → (E →L[ℝ] E)) (HKa_yy : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    (Hc i + lam • ∑ k, C i k • HKa_yy i k).comp (ContinuousLinearMap.proj i)

lemma hessL1YY_def (Hc : Fin N → (E →L[ℝ] E)) (HKa_yy : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    hessL1YY Hc HKa_yy C lam =
      ContinuousLinearMap.pi fun i ↦
        (Hc i + lam • ∑ k, C i k • HKa_yy i k).comp (ContinuousLinearMap.proj i) := by
  rfl

@[simp, grind =]
lemma hessL1YY_apply (Hc : Fin N → (E →L[ℝ] E)) (HKa_yy : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (v : Fin N → E) (i : Fin N) :
    hessL1YY Hc HKa_yy C lam v i =
      Hc i (v i) + lam • ∑ k, C i k • HKa_yy i k (v i) := by
  simp [hessL1YY_def]

/-- Off-diagonal cross-argument Hessian operator `L_1^{yw}` acting on `v : Fin N → E` by
`(hessL1YW HKa_yw C lam v) i = lam • ∑ k, C i k • HKa_yw i k (v k)`. -/
def hessL1YW (HKa_yw : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    lam • ∑ k, C i k • (HKa_yw i k).comp (ContinuousLinearMap.proj k)

lemma hessL1YW_def (HKa_yw : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    hessL1YW HKa_yw C lam =
      ContinuousLinearMap.pi fun i ↦
        lam • ∑ k, C i k • (HKa_yw i k).comp (ContinuousLinearMap.proj k) := by
  rfl

@[simp, grind =]
lemma hessL1YW_apply (HKa_yw : Fin N → Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (v : Fin N → E) (i : Fin N) :
    hessL1YW HKa_yw C lam v i = lam • ∑ k, C i k • HKa_yw i k (v k) := by
  simp [hessL1YW_def]

/-- Exact block Hessian decomposition `∇_{yy} L_1 = L_1^{yy} + L_1^{yw}`: the Fréchet derivative
of the slaved kernel gradient `y ↦ gradL1 gc gKa C lam y y` at `y₀` splits into the block-diagonal
operator `hessL1YY` plus the off-diagonal coupling operator `hessL1YW`. -/
theorem hasFDerivAt_gradL1_diag
    {gc : Fin N → E → E} {gKa : E → E → E} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y₀ : Fin N → E}
    {Hc : Fin N → (E →L[ℝ] E)}
    {HKa_yy HKa_yw : Fin N → Fin N → (E →L[ℝ] E)}
    (hgc : ∀ i, HasFDerivAt (gc i) (Hc i) (y₀ i))
    (hgKa : ∀ i k, HasFDerivAt (fun p : E × E ↦ gKa p.1 p.2)
      ((HKa_yy i k).comp (ContinuousLinearMap.fst ℝ E E) +
        (HKa_yw i k).comp (ContinuousLinearMap.snd ℝ E E)) (y₀ i, y₀ k)) :
    HasFDerivAt (fun y ↦ gradL1 gc gKa C lam y y)
      (hessL1YY Hc HKa_yy C lam + hessL1YW HKa_yw C lam) y₀ := by
  have hpi : HasFDerivAt (fun y ↦ gradL1 gc gKa C lam y y)
      (ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        lam • ∑ k, C i k • ((HKa_yy i k).comp (ContinuousLinearMap.proj i) +
          (HKa_yw i k).comp (ContinuousLinearMap.proj k))) y₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 : HasFDerivAt (fun y : Fin N → E ↦ gc i (y i))
        ((Hc i).comp (ContinuousLinearMap.proj i)) y₀ :=
      (hgc i).comp y₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Fin N → E ↦ ∑ k, C i k • gKa (y i) (y k))
        (∑ k, C i k • ((HKa_yy i k).comp (ContinuousLinearMap.proj i) +
          (HKa_yw i k).comp (ContinuousLinearMap.proj k))) y₀ := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hpair : HasFDerivAt (fun y : Fin N → E ↦ (y i, y k))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).prod
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) k)) y₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt.prodMk
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) k).hasFDerivAt
      have hcomp := (hgKa i k).comp y₀ hpair
      have hsmul := hcomp.fun_const_smul (C i k)
      have hlin : C i k • ((HKa_yy i k).comp (ContinuousLinearMap.proj i) +
            (HKa_yw i k).comp (ContinuousLinearMap.proj k)) =
          C i k • (((HKa_yy i k).comp (ContinuousLinearMap.fst ℝ E E) +
            (HKa_yw i k).comp (ContinuousLinearMap.snd ℝ E E)).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).prod
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) k))) := by
        ext v
        simp
      rw [hlin]
      exact hsmul
    simpa [gradL1_def] using h1.fun_add (h2.fun_const_smul lam)
  have heq : hessL1YY Hc HKa_yy C lam + hessL1YW HKa_yw C lam =
      ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        lam • ∑ k, C i k • ((HKa_yy i k).comp (ContinuousLinearMap.proj i) +
          (HKa_yw i k).comp (ContinuousLinearMap.proj k)) := by
    ext v i
    simp [Finset.sum_add_distrib, smul_add]
    abel
  rw [heq]
  exact hpi

/-- Coordinatewise partial gradient map `(y, w) ↦ ∇_y L_2(y, w)` for the scalar parametric
feature objective:
`(gradL2 gc f gf C lam y w) i = gc i (y i) + (lam * ∑ k, f (w k) * C k i) • gf (y i)`. -/
def gradL2 (gc : Fin N → E → E) (f : E → ℝ) (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) : Fin N → E :=
  fun i ↦ gc i (y i) + (lam * ∑ k, f (w k) * C k i) • gf (y i)

lemma gradL2_def (gc : Fin N → E → E) (f : E → ℝ) (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) :
    gradL2 gc f gf C lam y w =
      fun i ↦ gc i (y i) + (lam * ∑ k, f (w k) * C k i) • gf (y i) := by
  rfl

@[simp, grind =]
lemma gradL2_apply (gc : Fin N → E → E) (f : E → ℝ) (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y w : Fin N → E) (i : Fin N) :
    gradL2 gc f gf C lam y w i = gc i (y i) + (lam * ∑ k, f (w k) * C k i) • gf (y i) := by
  rfl

/-- Block-diagonal first-argument Hessian operator `L_2^{yy}` for the scalar parametric objective:
`(hessL2YY Hc f Hf C lam y₀ v) i = Hc i (v i) + (lam * ∑ k, f (y₀ k) * C k i) • Hf i (v i)`. -/
def hessL2YY (Hc : Fin N → (E →L[ℝ] E)) (f : E → ℝ) (Hf : Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y₀ : Fin N → E) :
    (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    (Hc i + (lam * ∑ k, f (y₀ k) * C k i) • Hf i).comp (ContinuousLinearMap.proj i)

lemma hessL2YY_def (Hc : Fin N → (E →L[ℝ] E)) (f : E → ℝ) (Hf : Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y₀ : Fin N → E) :
    hessL2YY Hc f Hf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        (Hc i + (lam * ∑ k, f (y₀ k) * C k i) • Hf i).comp (ContinuousLinearMap.proj i) := by
  rfl

@[simp, grind =]
lemma hessL2YY_apply (Hc : Fin N → (E →L[ℝ] E)) (f : E → ℝ) (Hf : Fin N → (E →L[ℝ] E))
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y₀ v : Fin N → E) (i : Fin N) :
    hessL2YY Hc f Hf C lam y₀ v i =
      Hc i (v i) + (lam * ∑ k, f (y₀ k) * C k i) • Hf i (v i) := by
  simp [hessL2YY_def]

/-- Coordinatewise partial gradient map `(y, w) ↦ ∇_y L_2(y, w)` for the vectorial parametric
feature objective with `m` feature components. -/
def gradL2Vec (gc : Fin N → E → E) (f : Fin m → E → ℝ) (gf : Fin m → E → E)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) : Fin N → E :=
  fun i ↦ gc i (y i) + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l (y i)

lemma gradL2Vec_def (gc : Fin N → E → E) (f : Fin m → E → ℝ) (gf : Fin m → E → E)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) :
    gradL2Vec gc f gf C lam y w =
      fun i ↦ gc i (y i) + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l (y i) := by
  rfl

@[simp, grind =]
lemma gradL2Vec_apply (gc : Fin N → E → E) (f : Fin m → E → ℝ) (gf : Fin m → E → E)
    (C : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (y w : Fin N → E) (i : Fin N) :
    gradL2Vec gc f gf C lam y w i =
      gc i (y i) + lam • ∑ l, (∑ k, f l (w k) * C k i) • gf l (y i) := by
  rfl

/-- Block-diagonal first-argument Hessian operator `L_2^{yy}` for the vectorial parametric
objective, summing over the `m` feature components. -/
def hessL2VecYY (Hc : Fin N → (E →L[ℝ] E)) (f : Fin m → E → ℝ)
    (Hf : Fin m → Fin N → (E →L[ℝ] E)) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    (Hc i + lam • ∑ l, (∑ k, f l (y₀ k) * C k i) • Hf l i).comp (ContinuousLinearMap.proj i)

lemma hessL2VecYY_def (Hc : Fin N → (E →L[ℝ] E)) (f : Fin m → E → ℝ)
    (Hf : Fin m → Fin N → (E →L[ℝ] E)) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) :
    hessL2VecYY Hc f Hf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        (Hc i + lam • ∑ l, (∑ k, f l (y₀ k) * C k i) • Hf l i).comp
          (ContinuousLinearMap.proj i) := by
  rfl

@[simp, grind =]
lemma hessL2VecYY_apply (Hc : Fin N → (E →L[ℝ] E)) (f : Fin m → E → ℝ)
    (Hf : Fin m → Fin N → (E →L[ℝ] E)) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ v : Fin N → E) (i : Fin N) :
    hessL2VecYY Hc f Hf C lam y₀ v i =
      Hc i (v i) + lam • ∑ l, (∑ k, f l (y₀ k) * C k i) • Hf l i (v i) := by
  simp [hessL2VecYY_def]

end BlockHessianDefs

section BlockHessianHilbert

variable {N m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Off-diagonal rank-1 outer-product Hessian operator `L_2^{yw}` for the scalar parametric
objective:
`(hessL2YW gf C lam y₀ v) i = lam • ∑ k, (C k i * ⟪gf (y₀ k), v k⟫) • gf (y₀ i)`. -/
noncomputable def hessL2YW (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    lam • ∑ k, (C k i • ((InnerProductSpace.toDual ℝ E (gf (y₀ k))).comp
      (ContinuousLinearMap.proj k))).smulRight (gf (y₀ i))

lemma hessL2YW_def (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) :
    hessL2YW gf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        lam • ∑ k, (C k i • ((InnerProductSpace.toDual ℝ E (gf (y₀ k))).comp
          (ContinuousLinearMap.proj k))).smulRight (gf (y₀ i)) := by
  rfl

@[simp, grind =]
lemma hessL2YW_apply (gf : E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ v : Fin N → E) (i : Fin N) :
    hessL2YW gf C lam y₀ v i =
      lam • ∑ k, (C k i * ⟪gf (y₀ k), v k⟫) • gf (y₀ i) := by
  simp [hessL2YW_def, InnerProductSpace.toDual_apply_apply]

/-- Exact block Hessian decomposition `∇_{yy} L_2 = L_2^{yy} + L_2^{yw}` for the scalar parametric
objective: the Fréchet derivative of `y ↦ gradL2 gc f gf C lam y y` at `y₀` splits into the
block-diagonal operator `hessL2YY` plus the rank-1 outer-product coupling `hessL2YW`. -/
theorem hasFDerivAt_gradL2_diag
    {gc : Fin N → E → E} {f : E → ℝ} {gf : E → E} {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ}
    {y₀ : Fin N → E}
    {Hc Hf : Fin N → (E →L[ℝ] E)}
    (hgc : ∀ i, HasFDerivAt (gc i) (Hc i) (y₀ i))
    (hf : ∀ k, HasGradientAt f (gf (y₀ k)) (y₀ k))
    (hgf : ∀ i, HasFDerivAt gf (Hf i) (y₀ i)) :
    HasFDerivAt (fun y ↦ gradL2 gc f gf C lam y y)
      (hessL2YY Hc f Hf C lam y₀ + hessL2YW gf C lam y₀) y₀ := by
  have hpi : HasFDerivAt (fun y ↦ gradL2 gc f gf C lam y y)
      (ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        ((lam * ∑ k, f (y₀ k) * C k i) • (Hf i).comp (ContinuousLinearMap.proj i) +
          (lam • ∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf (y₀ k))).comp
            (ContinuousLinearMap.proj k))).smulRight (gf (y₀ i)))) y₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 : HasFDerivAt (fun y : Fin N → E ↦ gc i (y i))
        ((Hc i).comp (ContinuousLinearMap.proj i)) y₀ :=
      (hgc i).comp y₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt
    have hscalar : HasFDerivAt (fun y : Fin N → E ↦ lam * ∑ k, f (y k) * C k i)
        (lam • ∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf (y₀ k))).comp
          (ContinuousLinearMap.proj k))) y₀ := by
      refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).fun_const_smul lam
      have hk := (hf k).hasFDerivAt.comp y₀
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) k).hasFDerivAt
      simpa [mul_comm, smul_eq_mul] using hk.fun_const_smul (C k i)
    have hvec : HasFDerivAt (fun y : Fin N → E ↦ gf (y i))
        ((Hf i).comp (ContinuousLinearMap.proj i)) y₀ :=
      (hgf i).comp y₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt
    have hprod := hscalar.fun_smul hvec
    simpa [gradL2_def] using h1.fun_add hprod
  have heq : hessL2YY Hc f Hf C lam y₀ + hessL2YW gf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        ((lam * ∑ k, f (y₀ k) * C k i) • (Hf i).comp (ContinuousLinearMap.proj i) +
          (lam • ∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf (y₀ k))).comp
            (ContinuousLinearMap.proj k))).smulRight (gf (y₀ i))) := by
    ext v i
    simp [InnerProductSpace.toDual_apply_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
      mul_assoc, add_assoc]
  rw [heq]
  exact hpi

/-- Off-diagonal cross-argument Hessian operator `L_2^{yw}` for the vectorial parametric objective,
summing the rank-1 outer products over the `m` feature components. -/
noncomputable def hessL2VecYW (gf : Fin m → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun i ↦
    lam • ∑ l, ∑ k, (C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
      (ContinuousLinearMap.proj k))).smulRight (gf l (y₀ i))

lemma hessL2VecYW_def (gf : Fin m → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ : Fin N → E) :
    hessL2VecYW gf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        lam • ∑ l, ∑ k, (C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
          (ContinuousLinearMap.proj k))).smulRight (gf l (y₀ i)) := by
  rfl

@[simp, grind =]
lemma hessL2VecYW_apply (gf : Fin m → E → E) (C : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (y₀ v : Fin N → E) (i : Fin N) :
    hessL2VecYW gf C lam y₀ v i =
      lam • ∑ l, ∑ k, (C k i * ⟪gf l (y₀ k), v k⟫) • gf l (y₀ i) := by
  simp [hessL2VecYW_def, InnerProductSpace.toDual_apply_apply]

/-- Exact block Hessian decomposition `∇_{yy} L_2 = L_2^{yy} + L_2^{yw}` for the vectorial
parametric objective with `m` feature components. -/
theorem hasFDerivAt_gradL2Vec_diag
    {gc : Fin N → E → E} {f : Fin m → E → ℝ} {gf : Fin m → E → E}
    {C : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ} {y₀ : Fin N → E}
    {Hc : Fin N → (E →L[ℝ] E)} {Hf : Fin m → Fin N → (E →L[ℝ] E)}
    (hgc : ∀ i, HasFDerivAt (gc i) (Hc i) (y₀ i))
    (hf : ∀ l k, HasGradientAt (f l) (gf l (y₀ k)) (y₀ k))
    (hgf : ∀ l i, HasFDerivAt (gf l) (Hf l i) (y₀ i)) :
    HasFDerivAt (fun y ↦ gradL2Vec gc f gf C lam y y)
      (hessL2VecYY Hc f Hf C lam y₀ + hessL2VecYW gf C lam y₀) y₀ := by
  have hpi : HasFDerivAt (fun y ↦ gradL2Vec gc f gf C lam y y)
      (ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        lam • ∑ l, ((∑ k, f l (y₀ k) * C k i) • (Hf l i).comp (ContinuousLinearMap.proj i) +
          (∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
            (ContinuousLinearMap.proj k))).smulRight (gf l (y₀ i)))) y₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 : HasFDerivAt (fun y : Fin N → E ↦ gc i (y i))
        ((Hc i).comp (ContinuousLinearMap.proj i)) y₀ :=
      (hgc i).comp y₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt
    have hsum : HasFDerivAt
        (fun y : Fin N → E ↦ ∑ l, (∑ k, f l (y k) * C k i) • gf l (y i))
        (∑ l, ((∑ k, f l (y₀ k) * C k i) • (Hf l i).comp (ContinuousLinearMap.proj i) +
          (∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
            (ContinuousLinearMap.proj k))).smulRight (gf l (y₀ i)))) y₀ := by
      refine HasFDerivAt.fun_sum fun l _ ↦ ?_
      have hsc : HasFDerivAt (fun y : Fin N → E ↦ ∑ k, f l (y k) * C k i)
          (∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
            (ContinuousLinearMap.proj k))) y₀ := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        have hk := (hf l k).hasFDerivAt.comp y₀
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) k).hasFDerivAt
        simpa [mul_comm, smul_eq_mul] using hk.fun_const_smul (C k i)
      have hvc : HasFDerivAt (fun y : Fin N → E ↦ gf l (y i))
          ((Hf l i).comp (ContinuousLinearMap.proj i)) y₀ :=
        (hgf l i).comp y₀ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).hasFDerivAt
      exact hsc.fun_smul hvc
    simpa [gradL2Vec_def] using h1.fun_add (hsum.fun_const_smul lam)
  have heq : hessL2VecYY Hc f Hf C lam y₀ + hessL2VecYW gf C lam y₀ =
      ContinuousLinearMap.pi fun i ↦
        (Hc i).comp (ContinuousLinearMap.proj i) +
        lam • ∑ l, ((∑ k, f l (y₀ k) * C k i) • (Hf l i).comp (ContinuousLinearMap.proj i) +
          (∑ k, C k i • ((InnerProductSpace.toDual ℝ E (gf l (y₀ k))).comp
            (ContinuousLinearMap.proj k))).smulRight (gf l (y₀ i))) := by
    ext v i
    simp [InnerProductSpace.toDual_apply_apply, Finset.sum_add_distrib, smul_add,
      Finset.sum_smul, add_assoc]
  rw [heq]
  exact hpi

end BlockHessianHilbert

/-! ### Non-vacuity witness on two points in `ℝ` -/

section NonVacuityWitness

/-- Concrete two-point real witness verifying jointly:
1. the exact `lambdaMin` and `lambdaNext` formulas on `EuclideanSpace ℝ (Fin 2)`,
2. the initial penalty PSD Hessian criterion for a symmetric matrix with negative eigenvalue `-2`,
3. exact values of `gradL2` and `hessL2YY + hessL2YW` together with `hasFDerivAt_gradL2_diag` for
   the quadratic cost `c_i(u) = (u - x_i)² / 2` and linear feature `f(u) = u` with centered matrix
   `C = Matrix.of (fun i j ↦ if i = j then 1/2 else -1/2)`, and
4. strict local descent of `L_F` along the penalized gradient direction and finite dyadic
   backtracking termination. -/
theorem penaltyMethod_twoPoint_witness :
    let gC : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let gF : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let HF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -2 else 0
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2)
    let x : Fin 2 → ℝ := ![0, 2]
    let y₀ : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    let gc : Fin 2 → ℝ → ℝ := fun i u ↦ u - x i
    let f : ℝ → ℝ := id
    let gf : ℝ → ℝ := fun _ ↦ 1
    let Hc : Fin 2 → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let Hf : Fin 2 → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0
    lambdaMin gC gF (1 / 2) = 3 / 2 ∧
    lambdaNext 1 (lambdaMin gC gF (1 / 2)) 10 = 3 / 2 ∧
    (1 + (1 / 2 : ℝ) • HF).PosSemidef ∧
    gradL2 gc f gf C (3 / 2) y₀ y₀ = ![-1 / 4, 1 / 4] ∧
    (hessL2YY Hc f Hf C (3 / 2) y₀ + hessL2YW gf C (3 / 2) y₀) ![1, -1] = ![5 / 2, -5 / 2] ∧
    HasFDerivAt (fun y ↦ gradL2 gc f gf C (3 / 2) y y)
      (hessL2YY Hc f Hf C (3 / 2) y₀ + hessL2YW gf C (3 / 2) y₀) y₀ ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2)
        (!₂[1 / 2, -1 / 2] - η • (gC + (3 / 2 : ℝ) • gF)) <
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2) !₂[1 / 2, -1 / 2]) ∧
    ∃ k : ℕ, (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2)
        (!₂[1 / 2, -1 / 2] - (1 / 2 ^ k : ℝ) • gF) <
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2) !₂[1 / 2, -1 / 2] := by
  intro gC gF HF C x y₀ gc f gf Hc Hf
  have hinner_gC_gF : ⟪gC, gF⟫ = -2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [gC, gF]
  have hinner_gF_gF : ⟪gF, gF⟫ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [gF]
  have hlam : lambdaMin gC gF (1 / 2) = 3 / 2 := by
    rw [lambdaMin_def, hinner_gC_gF, hinner_gF_gF]
    norm_num
  have hnext : lambdaNext 1 (lambdaMin gC gF (1 / 2)) 10 = 3 / 2 := by
    rw [hlam, lambdaNext_def]
    norm_num
  have hpsd : (1 + (1 / 2 : ℝ) • HF).PosSemidef := by
    have hHF_herm : HF.IsHermitian := by
      ext i j
      simp [HF, eq_comm]
    have hHF_eq : HF = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      simp [HF, Matrix.one_apply]
    have heig : ∀ i : Fin 2, |hHF_herm.eigenvalues i| ≤ 2 := by
      intro i
      set v : Fin 2 → ℝ := ⇑(hHF_herm.eigenvectorBasis i)
      have hvec : HF.mulVec v = hHF_herm.eigenvalues i • v := hHF_herm.mulVec_eigenvectorBasis i
      have hne : v ≠ 0 := by
        intro h0
        have hn := hHF_herm.eigenvectorBasis.orthonormal.1 i
        have hzero : hHF_herm.eigenvectorBasis i = 0 := by
          ext j
          exact congrFun h0 j
        simp [hzero] at hn
      have hmul : HF.mulVec v = (-2 : ℝ) • v := by
        rw [hHF_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hsub : ((-2 : ℝ) - hHF_herm.eigenvalues i) • v = 0 := by
        rw [sub_smul, ← hmul, hvec, sub_self]
      have heval : hHF_herm.eigenvalues i = -2 := by
        have h0 := (smul_eq_zero.mp hsub).resolve_right hne
        linarith
      rw [heval]
      norm_num
    exact posSemidef_one_add_smul_of_eigenvalues_le hHF_herm (by norm_num : (0 : ℝ) < 2)
      heig (by norm_num) (by norm_num)
  have hgrad_val : gradL2 gc f gf C (3 / 2) y₀ y₀ = ![-1 / 4, 1 / 4] := by
    ext i
    fin_cases i <;> simp [gradL2_apply, gc, f, gf, C, x, y₀, Fin.sum_univ_two] <;> norm_num
  have hhess_val :
      (hessL2YY Hc f Hf C (3 / 2) y₀ + hessL2YW gf C (3 / 2) y₀) ![1, -1] = ![5 / 2, -5 / 2] := by
    ext i
    fin_cases i <;>
      simp [hessL2YY_apply, hessL2YW_apply, Hc, Hf, f, gf, C, y₀, Fin.sum_univ_two] <;>
      norm_num
  have hhess : HasFDerivAt (fun y ↦ gradL2 gc f gf C (3 / 2) y y)
      (hessL2YY Hc f Hf C (3 / 2) y₀ + hessL2YW gf C (3 / 2) y₀) y₀ := by
    refine hasFDerivAt_gradL2_diag (fun i ↦ ?_) (fun k ↦ ?_) (fun i ↦ ?_)
    · have hsub : HasFDerivAt (fun u : ℝ ↦ u - x i) (ContinuousLinearMap.id ℝ ℝ - 0) (y₀ i) :=
        (hasFDerivAt_id (y₀ i)).sub (hasFDerivAt_const (x i) (y₀ i))
      simpa [gc, Hc] using hsub
    · simpa [f, gf] using (hasDerivAt_id (y₀ k)).hasGradientAt'
    · simpa [gf, Hf] using hasFDerivAt_const (1 : ℝ) (y₀ i)
  have hgF_ne : gF ≠ 0 := by
    intro h0
    have hval : gF 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [gF] at hval
  have hgrad_LF : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2)
      gF !₂[1 / 2, -1 / 2] := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        !₂[1 / 2, -1 / 2] :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        !₂[1 / 2, -1 / 2] :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hdiff := ((h0.fun_sub h1).pow 2).fun_const_smul (1 / 2 : ℝ)
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 - u 1) ^ 2 / 2) =
        fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • (u 0 - u 1) ^ 2 := by
      ext u
      simp [div_eq_inv_mul]
    rw [hfun]
    have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gF =
        (1 / 2 : ℝ) • ((2 • ((!₂[1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[1 / 2, -1 / 2] : EuclideanSpace ℝ (Fin 2)) 1) ^ (2 - 1)) •
          ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) := by
      ext v
      simp [gF, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    rw [hlin]
    exact hdiff
  have hdesc := exists_step_lt_of_lambdaMin_le hgF_ne (by norm_num) hlam.le hgrad_LF
  have hbt := exists_dyadic_step_lt_of_hasGradientAt hgrad_LF hgF_ne (by norm_num : (0 : ℝ) < 1)
  exact ⟨hlam, hnext, hpsd, hgrad_val, hhess_val, hhess, hdesc, hbt⟩

end NonVacuityWitness

end Papers.arxiv_2104_14329
