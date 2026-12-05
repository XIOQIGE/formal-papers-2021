module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2105_12675.WithinHostDefs

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Within-Host Time-Scale and Bifurcation Analysis
Fast-slow time-scale and bifurcation analysis of the within-host cholera model from Section 2.3
of `arXiv:2105.12675v1`:
1. **Fast equilibria & stability (Proposition 2)**: `Cholera.fastDFE p` is stationary
   and locally asymptotically stable (`0 < p.μ`, `0 < Γ(W)`). Positive equilibria satisfy
   `T = Λ / (μ + α P²)` and Equation (5); for `2 Γ √(μ / α) < Λ`, `fastEndemicEquilibrium p W (-1)`
   is a saddle (`det < 0`, not Lyapunov stable) and `fastEndemicEquilibrium p W 1` has `det > 0`.
2. **Saddle-node bifurcation**: Equilibrium trichotomy across `p.Λ ⋚ 2 Γ √(μ / α)` and smooth
   subcritical fold curve via `Bifurcation.exists_saddleNode_subcritical` matching
   `Cholera.slowManifoldW p`.
3. **Hopf bifurcation & sharpness erratum (Proposition 3)**: `Cholera.IsFastHopfPoint` holds iff
   `p.μ = Γ - Γ⁴ / (α Λ²)` and `2 p.μ < Γ`, realized uniquely on `fastEndemicEquilibrium p W 1` with
   positive trace transversality in `W`, stability switch across `trace = 0`, and rational
   counterexample `Cholera.hopf_counterexample_gamma_between_mu_and_two_mu` when `μ < Γ < 2 μ`.
4. **Slow manifold (Section 2.3.2) & benchmark**: Critical manifold decomposition for System (10),
   global maximum of `slowManifoldW p` at `P_tip = √(μ / α)`, monotonicity on `[0, P_tip]` and
   `[P_tip, ∞)`, decreasing inverse `W ↦ fastEndemicP p W 1`, and benchmark verification on
   `Cholera.choleraSimParams` (`W = 0.9` and `W = 1.6`).
## Main declarations
- `Cholera.fastJacobian_fastDFE`, `Cholera.fastDFE_stationary_and_locallyAsymptoticallyStable`,
  `Cholera.fastDFE_stationary_and_locallyAsymptoticallyStable_of_isPos`,
  `Cholera.fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff`,
  `Cholera.fastWithinHostField_eq_zero_iff_of_ne_zero`, `Cholera.fastDiscriminant_pos_iff`,
  `Cholera.fastDiscriminant_eq_zero_iff`, `Cholera.fastDiscriminant_neg_iff`,
  `Cholera.fastDiscriminant_nonneg_iff`, `Cholera.fastEndemicP_pos`,
  `Cholera.fastEndemicEquilibrium_pos`, `Cholera.fastWithinHostField_fastEndemicEquilibrium`,
  `Cholera.fastEndemicEquilibrium_classification`,
  `Cholera.fastJacobian_det_fastEndemicEquilibrium`,
  `Cholera.fastEndemicEquilibrium_lower_det_neg_and_unstable`,
  `Cholera.fastEndemicEquilibrium_upper_det_pos`
- `Cholera.no_nontrivial_equilibrium_of_lt_saddleNode`, `Cholera.saddleNode_collision_of_eq`,
  `Cholera.fastEquilibria_trichotomy`, `Cholera.contDiff_slowManifoldW`,
  `Cholera.hasDerivAt_slowManifoldW`, `Cholera.deriv_slowManifoldW_tip`,
  `Cholera.deriv_deriv_slowManifoldW_tip`, `Cholera.fastWithinHostField_slowManifoldW`,
  `Cholera.fastWithinHostField_saddleNode_fold`
- `Cholera.IsFastHopfPoint`, `Cholera.isFastHopfPoint_def`, `Cholera.isFastHopfPoint_iff`,
  `Cholera.isFastHopfPoint_charpoly_roots`, `Cholera.isFastHopfPoint_iff_eq`,
  `Cholera.exists_isFastHopfPoint_iff`, `Cholera.fastEndemicEquilibrium_upper_eq_hopf`,
  `Cholera.fastEndemicEquilibrium_upper_trace_hasDerivAt_hopf`,
  `Cholera.fastEndemicEquilibrium_upper_trace_lt_zero_iff`,
  `Cholera.fastEndemicEquilibrium_upper_stability_switch`,
  `Cholera.hopf_counterexample_gamma_between_mu_and_two_mu`
- `Cholera.slowManifold_iff_fastWithinHostField_eq_zero`, `Cholera.slowManifold_eq_zero_iff`,
  `Cholera.slowManifoldW_tip_value`, `Cholera.slowManifoldW_sub_tip`,
  `Cholera.slowManifoldW_le_tip`, `Cholera.slowManifoldW_eq_tip_iff`,
  `Cholera.strictMonoOn_slowManifoldW_Icc`, `Cholera.strictAntiOn_slowManifoldW_Ici`,
  `Cholera.slowManifoldW_upper_inverse`, `Cholera.slowManifoldW_upper_inverse_zero`,
  `Cholera.choleraSimParams_fast_regime`, `Cholera.choleraSimParams_hopf_switch`
## Source correspondence
- `arXiv:2105.12675v1`, Section 2.3 (Proposition 2 `\label{a}`, Equations `\label{3}`–`\label{10}`,
  Proposition 3): fast/slow equilibria, saddle-node fold, Hopf condition & sharpness, slow manifold
  inversion, and numerical benchmark declarations listed above.
## Formalization Notes
- Proposition 3 of `arXiv:2105.12675v1` states `Γ > μ` with `μ = Γ - Γ⁴ / (α Λ²)`, which is
  insufficient when `μ < Γ < 2 μ`: the traceless equilibrium sits on the lower saddle branch with
  negative determinant (`Cholera.hopf_counterexample_gamma_between_mu_and_two_mu`), and `2 μ < Γ`
  is sharp (`Cholera.exists_isFastHopfPoint_iff`).
- Lines 238 and 246 of `template.tex` print `\sqrt{m / \alpha}` as a typo for `\sqrt{\mu / \alpha}`.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Equilibria and Stability of the Fast Subsystem (Proposition 2) -/

private lemma finTwo_eq_pair (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
/-- At `Cholera.fastDFE p`, the Jacobian is diagonal with entries `-p.μ` and `-fastGamma p W`. -/
theorem fastJacobian_fastDFE (p : WithinHostParams) (W : ℝ) :
    fastJacobian p W (fastDFE p 0) (fastDFE p 1) = Matrix.diagonal ![-p.μ, -fastGamma p W] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fastJacobian_apply_zero_zero, fastJacobian_apply_zero_one,
      fastJacobian_apply_one_zero, fastJacobian_apply_one_one, fastDFE_apply_one]
/-- **Proposition 2 (Infection-free equilibrium)**: under `0 < p.μ` and `0 < fastGamma p W`,
`Cholera.fastDFE p` is stationary and locally asymptotically stable, with diagonal Jacobian
`[[-p.μ, 0], [0, -Γ(W)]]`, negative trace, and positive determinant. -/
theorem fastDFE_stationary_and_locallyAsymptoticallyStable {p : WithinHostParams} (W : ℝ)
    (hμ : 0 < p.μ) (hΓ : 0 < fastGamma p W) :
    fastWithinHostField p W (fastDFE p) = 0 ∧
    fastJacobian p W (fastDFE p 0) (fastDFE p 1) = Matrix.diagonal ![-p.μ, -fastGamma p W] ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).trace = -p.μ - fastGamma p W ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).trace < 0 ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).det = p.μ * fastGamma p W ∧
    0 < (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).det ∧
    ODE.IsLocallyAsymptoticallyStable (fastWithinHostField p W) (fastDFE p) := by
  have hstat := fastWithinHostField_fastDFE hμ.ne' W
  have htr : (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).trace = -p.μ - fastGamma p W := by
    rw [fastJacobian_trace, fastDFE_apply_one]; ring
  have hdet : (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).det = p.μ * fastGamma p W := by
    rw [fastJacobian_det, fastDFE_apply_one]; ring
  exact ⟨hstat, fastJacobian_fastDFE p W, htr, by linarith, hdet, hdet ▸ mul_pos hμ hΓ,
    ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz hstat
      (hasFDerivAt_fastWithinHostField p W (fastDFE p)) (by linarith) (hdet ▸ mul_pos hμ hΓ)⟩
/-- Specialization of `Cholera.fastDFE_stationary_and_locallyAsymptoticallyStable` to `p.IsPos`
and `0 ≤ W`. -/
theorem fastDFE_stationary_and_locallyAsymptoticallyStable_of_isPos {p : WithinHostParams}
    (hp : p.IsPos) {W : ℝ} (hW : 0 ≤ W) :
    fastWithinHostField p W (fastDFE p) = 0 ∧
    fastJacobian p W (fastDFE p 0) (fastDFE p 1) = Matrix.diagonal ![-p.μ, -fastGamma p W] ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).trace = -p.μ - fastGamma p W ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).trace < 0 ∧
    (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).det = p.μ * fastGamma p W ∧
    0 < (fastJacobian p W (fastDFE p 0) (fastDFE p 1)).det ∧
    ODE.IsLocallyAsymptoticallyStable (fastWithinHostField p W) (fastDFE p) :=
  fastDFE_stationary_and_locallyAsymptoticallyStable W hp.μ_pos
    (fastGamma_pos hp.isDissipativePos hW)
/-- Any stationary point `x` of `Cholera.fastWithinHostField p W` with `x 1 = 0` (`p.μ ≠ 0`)
equals `Cholera.fastDFE p`. -/
theorem fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff {p : WithinHostParams}
    (hμ : p.μ ≠ 0) (W : ℝ) {x : Fin 2 → ℝ} (hx1 : x 1 = 0) :
    fastWithinHostField p W x = 0 ↔ x = fastDFE p := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ fastWithinHostField_fastDFE hμ W⟩
  have h0 : p.Λ - p.μ * x 0 - p.α * x 1 ^ 2 * x 0 = 0 := by
    simpa only [fastWithinHostField_apply_zero, Pi.zero_apply] using congrFun hx 0
  rw [hx1] at h0
  have hx0 : x 0 = p.Λ / p.μ := by rw [eq_div_iff hμ]; linarith
  ext i; fin_cases i <;> simp [hx0, hx1, fastDFE_apply_zero, fastDFE_apply_one]
/-- **Equilibrium characterization for `P ≠ 0` (Equation 5)**: when `0 ≤ p.α` and `0 < p.μ`,
`![T, P]` with `P ≠ 0` is stationary iff `T = p.Λ / (p.μ + p.α * P ^ 2)` and
`p.α * fastGamma p W * P ^ 2 - p.α * p.Λ * P + fastGamma p W * p.μ = 0`. -/
theorem fastWithinHostField_eq_zero_iff_of_ne_zero {p : WithinHostParams}
    (hα : 0 ≤ p.α) (hμ : 0 < p.μ) (W : ℝ) {T P : ℝ} (hP : P ≠ 0) :
    fastWithinHostField p W ![T, P] = 0 ↔
      T = p.Λ / (p.μ + p.α * P ^ 2) ∧
      p.α * fastGamma p W * P ^ 2 - p.α * p.Λ * P + fastGamma p W * p.μ = 0 := by
  have hden : p.μ + p.α * P ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hμ (mul_nonneg hα (sq_nonneg P))).ne'
  constructor
  · intro hzero
    have h0 : p.Λ - p.μ * T - p.α * P ^ 2 * T = 0 := by
      simpa only [fastWithinHostField_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply] using congrFun hzero 0
    have h1 : p.α * P ^ 2 * T - fastGamma p W * P = 0 := by
      simpa only [fastWithinHostField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        fastGamma_def, Pi.zero_apply] using congrFun hzero 1
    have hT : T = p.Λ / (p.μ + p.α * P ^ 2) := by rw [eq_div_iff hden]; linarith
    have hPT : p.α * P * T = fastGamma p W := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : P * (p.α * P * T - fastGamma p W) = 0)).resolve_left hP)
    rw [hT] at hPT; field_simp [hden] at hPT; exact ⟨hT, by linarith⟩
  · rintro ⟨hT, hquad⟩; ext i; fin_cases i
    · simp only [Fin.zero_eta, fastWithinHostField_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, hT]; field_simp [hden]; ring
    · simp only [Fin.mk_one, fastWithinHostField_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, ← fastGamma_def, hT]
      have hlin := (mul_eq_zero.mp (by linear_combination -P * hquad :
        P * (p.α * P * p.Λ - fastGamma p W * (p.μ + p.α * P ^ 2)) = 0)).resolve_left hP
      field_simp [hden]; linear_combination P * hlin
private lemma fastDiscriminant_eq_mul_sub_sq {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 ≤ p.μ) (W : ℝ) :
    fastDiscriminant p W =
      p.α ^ 2 * (p.Λ ^ 2 - (2 * fastGamma p W * Real.sqrt (p.μ / p.α)) ^ 2) := by
  rw [fastDiscriminant_def, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hμ hα.le)]
  field_simp [hα.ne']; ring
/-- `0 < Cholera.fastDiscriminant p W` iff `2 * fastGamma p W * √(p.μ / p.α) < p.Λ`. -/
theorem fastDiscriminant_pos_iff {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 ≤ p.μ)
    (hΛ : 0 ≤ p.Λ) (hΓ : 0 ≤ fastGamma p W) :
    0 < fastDiscriminant p W ↔ 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ := by
  rw [fastDiscriminant_eq_mul_sub_sq hα hμ W, mul_pos_iff_of_pos_left (sq_pos_of_pos hα),
    sub_pos, sq_lt_sq₀ (by positivity) hΛ]
/-- `Cholera.fastDiscriminant p W = 0` iff `p.Λ = 2 * fastGamma p W * √(p.μ / p.α)`. -/
theorem fastDiscriminant_eq_zero_iff {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 ≤ p.μ)
    (hΛ : 0 ≤ p.Λ) (hΓ : 0 ≤ fastGamma p W) :
    fastDiscriminant p W = 0 ↔ p.Λ = 2 * fastGamma p W * Real.sqrt (p.μ / p.α) := by
  rw [fastDiscriminant_eq_mul_sub_sq hα hμ W, mul_eq_zero, or_iff_right (sq_pos_of_pos hα).ne',
    sub_eq_zero, sq_eq_sq₀ hΛ (by positivity)]
/-- `Cholera.fastDiscriminant p W < 0` iff `p.Λ < 2 * fastGamma p W * √(p.μ / p.α)`. -/
theorem fastDiscriminant_neg_iff {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 ≤ p.μ)
    (hΛ : 0 ≤ p.Λ) (hΓ : 0 ≤ fastGamma p W) :
    fastDiscriminant p W < 0 ↔ p.Λ < 2 * fastGamma p W * Real.sqrt (p.μ / p.α) := by
  rw [fastDiscriminant_eq_mul_sub_sq hα hμ W, mul_neg_iff,
    or_iff_left (not_and.mpr fun h _ ↦ (sq_pos_of_pos hα).not_gt h),
    and_iff_right (sq_pos_of_pos hα), sub_neg, sq_lt_sq₀ hΛ (by positivity)]
/-- `0 ≤ Cholera.fastDiscriminant p W` iff `2 * fastGamma p W * √(p.μ / p.α) ≤ p.Λ`. -/
theorem fastDiscriminant_nonneg_iff {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 ≤ p.μ)
    (hΛ : 0 ≤ p.Λ) (hΓ : 0 ≤ fastGamma p W) :
    0 ≤ fastDiscriminant p W ↔ 2 * fastGamma p W * Real.sqrt (p.μ / p.α) ≤ p.Λ := by
  rw [← not_lt, fastDiscriminant_neg_iff hα hμ hΛ hΓ, not_lt]
private lemma sqrt_fastDiscriminant_lt {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) (hΔ : 0 ≤ fastDiscriminant p W) :
    Real.sqrt (fastDiscriminant p W) < p.α * p.Λ := by
  refine lt_of_pow_lt_pow_left₀ 2 (mul_pos hα hΛ).le ?_
  rw [Real.sq_sqrt hΔ, fastDiscriminant_def]
  linarith [show 0 < 4 * p.α * p.μ * fastGamma p W ^ 2 by positivity,
    show (p.α * p.Λ) ^ 2 = p.α ^ 2 * p.Λ ^ 2 by ring]
/-- Whenever `0 ≤ fastDiscriminant p W`, `0 < p.α, p.μ, p.Λ, fastGamma p W`, and `sgn ^ 2 = 1`,
`Cholera.fastEndemicP p W sgn` is strictly positive. -/
theorem fastEndemicP_pos {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) (hΔ : 0 ≤ fastDiscriminant p W) {sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) : 0 < fastEndemicP p W sgn := by
  have hsqrt_lt := sqrt_fastDiscriminant_lt hα hμ hΛ hΓ hΔ
  rw [fastEndemicP_def]; refine div_pos ?_ (by positivity)
  rcases sq_eq_one_iff.mp hsgn with rfl | rfl
  · linarith [Real.sqrt_nonneg (fastDiscriminant p W), mul_pos hα hΛ]
  · linarith
/-- Both coordinates of `Cholera.fastEndemicEquilibrium p W sgn` are positive when
`0 ≤ fastDiscriminant p W` and `sgn ^ 2 = 1`. -/
theorem fastEndemicEquilibrium_pos {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) (hΔ : 0 ≤ fastDiscriminant p W) {sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) :
    0 < fastEndemicEquilibrium p W sgn 0 ∧ 0 < fastEndemicEquilibrium p W sgn 1 := by
  have hP := fastEndemicP_pos hα hμ hΛ hΓ hΔ hsgn
  rw [fastEndemicEquilibrium_apply_zero, fastEndemicEquilibrium_apply_one]
  exact ⟨div_pos hΛ (add_pos hμ (mul_pos hα (sq_pos_of_pos hP))), hP⟩
private lemma fastEndemicP_satisfies_quad {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α)
    (hΓ : fastGamma p W ≠ 0) (hΔ : 0 ≤ fastDiscriminant p W) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    p.α * fastGamma p W * fastEndemicP p W sgn ^ 2 - p.α * p.Λ * fastEndemicP p W sgn +
      fastGamma p W * p.μ = 0 := by
  have hden : 2 * fastGamma p W * p.α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hΓ) hα.ne'
  have hsq : Real.sqrt (fastDiscriminant p W) ^ 2 =
      p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2 := by
    rw [Real.sq_sqrt hΔ, fastDiscriminant_def]
  rw [fastEndemicP_def]; field_simp [hden]
  rw [show (p.α * p.Λ + sgn * Real.sqrt (fastDiscriminant p W)) *
      (p.α * p.Λ + sgn * Real.sqrt (fastDiscriminant p W) - p.α * p.Λ * 2) =
      sgn ^ 2 * Real.sqrt (fastDiscriminant p W) ^ 2 - p.α ^ 2 * p.Λ ^ 2 by ring,
    hsgn, one_mul, hsq]; ring
/-- Whenever `0 ≤ fastDiscriminant p W` and `sgn ^ 2 = 1`, `Cholera.fastEndemicEquilibrium p W sgn`
is stationary for `Cholera.fastWithinHostField p W`. -/
theorem fastWithinHostField_fastEndemicEquilibrium {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hΔ : 0 ≤ fastDiscriminant p W) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    fastWithinHostField p W (fastEndemicEquilibrium p W sgn) = 0 := by
  rw [fastEndemicEquilibrium_def]
  exact (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W
    (fastEndemicP_pos hα hμ hΛ hΓ hΔ hsgn).ne').mpr
    ⟨rfl, fastEndemicP_satisfies_quad hα hΓ.ne' hΔ hsgn⟩
private lemma endemic_roots_exhaustive {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α)
    (hμ : 0 < p.μ) (hΓ : 0 < fastGamma p W) {x : Fin 2 → ℝ} (hx : fastWithinHostField p W x = 0)
    (hx1 : x 1 ≠ 0) :
    0 ≤ fastDiscriminant p W ∧
      (x = fastEndemicEquilibrium p W 1 ∨ x = fastEndemicEquilibrium p W (-1)) := by
  obtain ⟨hx0, hquad⟩ := (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W hx1).mp
    (by rwa [← finTwo_eq_pair x])
  have hdisc_eq : (2 * p.α * fastGamma p W * x 1 - p.α * p.Λ) ^ 2 = fastDiscriminant p W := by
    rw [fastDiscriminant_def]; linear_combination 4 * p.α * fastGamma p W * hquad
  have hΔ : 0 ≤ fastDiscriminant p W := hdisc_eq ▸ sq_nonneg _
  have hsq : (2 * p.α * fastGamma p W * x 1 - p.α * p.Λ) ^ 2 =
      Real.sqrt (fastDiscriminant p W) ^ 2 := by rw [hdisc_eq, Real.sq_sqrt hΔ]
  have hden : 2 * fastGamma p W * p.α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hΓ.ne') hα.ne'
  refine ⟨hΔ, (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim (fun hpos ↦ Or.inl ?_) (fun hneg ↦ Or.inr ?_)⟩
  · have hP1 : x 1 = fastEndemicP p W 1 := by
      rw [fastEndemicP_def, one_mul, eq_div_iff hden]; linarith
    ext i; fin_cases i <;> simp [hx0, hP1, fastEndemicEquilibrium_apply_zero,
      fastEndemicEquilibrium_apply_one]
  · have hPm : x 1 = fastEndemicP p W (-1) := by
      rw [fastEndemicP_def, neg_one_mul, eq_div_iff hden]; linarith
    ext i; fin_cases i <;> simp [hx0, hPm, fastEndemicEquilibrium_apply_zero,
      fastEndemicEquilibrium_apply_one]
/-- **Proposition 2 (Classification of positive equilibria)**: when
`2 * fastGamma p W * √(p.μ / p.α) < p.Λ`, `fastEndemicEquilibrium p W (-1)` and
`fastEndemicEquilibrium p W 1` are distinct positive equilibria exhausting all equilibria with
`x 1 ≠ 0`. -/
theorem fastEndemicEquilibrium_classification {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hthr : 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ) :
    0 < fastEndemicP p W (-1) ∧ fastEndemicP p W (-1) < fastEndemicP p W 1 ∧
    fastEndemicEquilibrium p W (-1) ≠ fastEndemicEquilibrium p W 1 ∧
    fastWithinHostField p W (fastEndemicEquilibrium p W 1) = 0 ∧
    fastWithinHostField p W (fastEndemicEquilibrium p W (-1)) = 0 ∧
    ∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 → x 1 ≠ 0 →
      x = fastEndemicEquilibrium p W 1 ∨ x = fastEndemicEquilibrium p W (-1) := by
  have hΔ : 0 < fastDiscriminant p W := (fastDiscriminant_pos_iff hα hμ.le hΛ.le hΓ.le).mpr hthr
  have hlt : fastEndemicP p W (-1) < fastEndemicP p W 1 := by
    rw [fastEndemicP_def, fastEndemicP_def]
    exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hΔ]) (by positivity)
  exact ⟨fastEndemicP_pos hα hμ hΛ hΓ hΔ.le (by norm_num : (-1 : ℝ) ^ 2 = 1), hlt,
    fun h ↦ hlt.ne (by simpa only [fastEndemicEquilibrium_apply_one] using congrFun h 1),
    fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1),
    fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le
      (by norm_num : (-1 : ℝ) ^ 2 = 1),
    fun x hx hx1 ↦ (endemic_roots_exhaustive hα hμ hΓ hx hx1).2⟩
private lemma fastJacobian_det_and_trace_of_eq_zero {p : WithinHostParams} (W : ℝ) {T P : ℝ}
    (hP : P ≠ 0) (heq : fastWithinHostField p W ![T, P] = 0) :
    (fastJacobian p W T P).det = (p.α * P ^ 2 - p.μ) * fastGamma p W ∧
    (fastJacobian p W T P).trace = fastGamma p W - p.μ - p.α * P ^ 2 := by
  have h1 : p.α * P ^ 2 * T - fastGamma p W * P = 0 := by
    simpa only [fastWithinHostField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      fastGamma_def, Pi.zero_apply] using congrFun heq 1
  have hPT : p.α * P * T = fastGamma p W := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : P * (p.α * P * T - fastGamma p W) = 0)).resolve_left hP)
  exact ⟨by rw [fastJacobian_det]; linear_combination -2 * p.μ * hPT,
    by rw [fastJacobian_trace]; linear_combination 2 * hPT⟩
/-- Exact determinant formula at `Cholera.fastEndemicEquilibrium p W sgn` (`sgn ^ 2 = 1`). -/
theorem fastJacobian_det_fastEndemicEquilibrium {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hΔ : 0 ≤ fastDiscriminant p W) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    (fastJacobian p W (fastEndemicEquilibrium p W sgn 0)
      (fastEndemicEquilibrium p W sgn 1)).det =
      Real.sqrt (fastDiscriminant p W) *
        (Real.sqrt (fastDiscriminant p W) + sgn * p.α * p.Λ) /
        (2 * fastGamma p W * p.α) := by
  have heq : fastWithinHostField p W
      ![fastEndemicEquilibrium p W sgn 0, fastEndemicEquilibrium p W sgn 1] = 0 := by
    rw [← finTwo_eq_pair]; exact fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ hsgn
  rw [(fastJacobian_det_and_trace_of_eq_zero W
    (fastEndemicEquilibrium_pos hα hμ hΛ hΓ hΔ hsgn).2.ne' heq).1, fastEndemicEquilibrium_apply_one]
  have hdet_lin : (p.α * fastEndemicP p W sgn ^ 2 - p.μ) * fastGamma p W =
      p.α * p.Λ * fastEndemicP p W sgn - 2 * fastGamma p W * p.μ := by
    linear_combination fastEndemicP_satisfies_quad hα hΓ.ne' hΔ hsgn
  have hden : 2 * fastGamma p W * p.α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hΓ.ne') hα.ne'
  have hsq : Real.sqrt (fastDiscriminant p W) ^ 2 =
      p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2 := by
    rw [Real.sq_sqrt hΔ, fastDiscriminant_def]
  rw [hdet_lin, fastEndemicP_def]; field_simp [hden]
  rw [show Real.sqrt (fastDiscriminant p W) * (Real.sqrt (fastDiscriminant p W) +
      p.α * p.Λ * sgn) = Real.sqrt (fastDiscriminant p W) ^ 2 +
      p.α * p.Λ * sgn * Real.sqrt (fastDiscriminant p W) by ring, hsq]; ring
/-- On `Cholera.fastEndemicEquilibrium p W (-1)`, `det < 0` and Lyapunov stability fails. -/
theorem fastEndemicEquilibrium_lower_det_neg_and_unstable {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hthr : 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ) :
    (fastJacobian p W (fastEndemicEquilibrium p W (-1) 0)
      (fastEndemicEquilibrium p W (-1) 1)).det < 0 ∧
    ¬ ODE.IsLyapunovStable (fastWithinHostField p W) (fastEndemicEquilibrium p W (-1)) := by
  have hΔ : 0 < fastDiscriminant p W := (fastDiscriminant_pos_iff hα hμ.le hΛ.le hΓ.le).mpr hthr
  have hsqrt_lt := sqrt_fastDiscriminant_lt hα hμ hΛ hΓ hΔ.le
  have hdet_neg : (fastJacobian p W (fastEndemicEquilibrium p W (-1) 0)
      (fastEndemicEquilibrium p W (-1) 1)).det < 0 := by
    rw [fastJacobian_det_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le (by norm_num : (-1 : ℝ) ^ 2 = 1)]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hΔ) (by linarith))
      (by positivity)
  exact ⟨hdet_neg, ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg
    (fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le (by norm_num : (-1 : ℝ) ^ 2 = 1))
    (contDiff_fastWithinHostField p W).contDiffAt
    (hasFDerivAt_fastWithinHostField p W (fastEndemicEquilibrium p W (-1))) hdet_neg⟩
/-- On `Cholera.fastEndemicEquilibrium p W 1`, the Jacobian determinant is strictly positive when
`2 * fastGamma p W * √(p.μ / p.α) < p.Λ`. -/
theorem fastEndemicEquilibrium_upper_det_pos {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hthr : 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ) :
    0 < (fastJacobian p W (fastEndemicEquilibrium p W 1 0)
      (fastEndemicEquilibrium p W 1 1)).det := by
  have hΔ : 0 < fastDiscriminant p W := (fastDiscriminant_pos_iff hα hμ.le hΛ.le hΓ.le).mpr hthr
  rw [fastJacobian_det_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1)]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hΔ) (by linarith [Real.sqrt_pos.mpr hΔ, mul_pos hα hΛ]))
    (by positivity)

/-! ## 2. Saddle-Node Bifurcation and Smooth Fold Curve -/

/-- Below `p.Λ < 2 * fastGamma p W * √(p.μ / p.α)`, `Cholera.fastDFE p` is the unique
stationary point of `Cholera.fastWithinHostField p W`. -/
theorem no_nontrivial_equilibrium_of_lt_saddleNode {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hlt : p.Λ < 2 * fastGamma p W * Real.sqrt (p.μ / p.α)) :
    ∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 → x = fastDFE p := by
  intro x hx
  by_cases hx1 : x 1 = 0
  · exact (fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff hμ.ne' W hx1).mp hx
  · linarith [(endemic_roots_exhaustive hα hμ hΓ hx hx1).1,
      (fastDiscriminant_neg_iff hα hμ.le hΛ.le hΓ.le).mpr hlt]
/-- At `p.Λ = 2 * fastGamma p W * √(p.μ / p.α)`, the two branches collide at
`P* = √(p.μ / p.α)`, `T* = p.Λ / (2 * p.μ)`, with zero Jacobian determinant and zero eigenvalue. -/
theorem saddleNode_collision_of_eq {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (heq : p.Λ = 2 * fastGamma p W * Real.sqrt (p.μ / p.α)) :
    let P_sn : ℝ := Real.sqrt (p.μ / p.α)
    let T_sn : ℝ := p.Λ / (2 * p.μ)
    fastEndemicP p W 1 = P_sn ∧ fastEndemicP p W (-1) = P_sn ∧
    fastEndemicEquilibrium p W 1 = fastEndemicEquilibrium p W (-1) ∧
    fastEndemicEquilibrium p W 1 = ![T_sn, P_sn] ∧ fastWithinHostField p W ![T_sn, P_sn] = 0 ∧
    (∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 → x 1 ≠ 0 → x = ![T_sn, P_sn]) ∧
    (fastJacobian p W T_sn P_sn).det = 0 ∧
    ((fastJacobian p W T_sn P_sn).map Complex.ofReal).charpoly.eval 0 = 0 := by
  intro P_sn T_sn
  have hΔ0 := (fastDiscriminant_eq_zero_iff hα hμ.le hΛ.le hΓ.le).mpr heq
  have hP1 : fastEndemicP p W 1 = P_sn := by
    rw [fastEndemicP_def, hΔ0, Real.sqrt_zero, mul_zero, add_zero, heq]
    dsimp [P_sn]; field_simp [hΓ.ne', hα.ne']
  have hPm : fastEndemicP p W (-1) = P_sn := by
    rw [fastEndemicP_def, hΔ0, Real.sqrt_zero, mul_zero, add_zero, heq]
    dsimp [P_sn]; field_simp [hΓ.ne', hα.ne']
  have hP_sq : P_sn ^ 2 = p.μ / p.α := Real.sq_sqrt (div_nonneg hμ.le hα.le)
  have hden_eq : p.μ + p.α * P_sn ^ 2 = 2 * p.μ := by
    rw [hP_sq, mul_div_cancel₀ _ hα.ne']; ring
  have hE1_eq : fastEndemicEquilibrium p W 1 = ![T_sn, P_sn] := by
    rw [fastEndemicEquilibrium_def, hP1, hden_eq]
  have hEm_eq : fastEndemicEquilibrium p W (-1) = ![T_sn, P_sn] := by
    rw [fastEndemicEquilibrium_def, hPm, hden_eq]
  have hdet0 : (fastJacobian p W T_sn P_sn).det = 0 := by
    rw [fastJacobian_det, hden_eq]; dsimp [T_sn]
    have hαP : p.α * P_sn ^ 2 = p.μ := by rw [hP_sq, mul_div_cancel₀ _ hα.ne']
    calc 2 * p.μ * fastGamma p W - 2 * p.μ * p.α * P_sn * (p.Λ / (2 * p.μ))
      _ = 2 * p.μ * fastGamma p W - p.α * P_sn * p.Λ := by field_simp [hμ.ne']
      _ = 2 * p.μ * fastGamma p W - 2 * fastGamma p W * (p.α * P_sn ^ 2) := by rw [heq]; ring
      _ = 0 := by rw [hαP]; ring
  refine ⟨hP1, hPm, hE1_eq.trans hEm_eq.symm, hE1_eq, hE1_eq ▸
      fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ0.ge (by norm_num : (1 : ℝ) ^ 2 = 1),
    fun x hx hx1 ↦ (endemic_roots_exhaustive hα hμ hΓ hx hx1).2.elim
      (fun h1 ↦ h1.trans hE1_eq) (fun hm ↦ hm.trans hEm_eq), hdet0, ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.det_fin_two, hdet0]
  simp
/-- **Saddle-node equilibrium trichotomy** across `p.Λ ⋚ 2 * fastGamma p W * √(p.μ / p.α)`. -/
theorem fastEquilibria_trichotomy {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) :
    (p.Λ < 2 * fastGamma p W * Real.sqrt (p.μ / p.α) ∧
      ∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 → x = fastDFE p) ∨
    (p.Λ = 2 * fastGamma p W * Real.sqrt (p.μ / p.α) ∧
      fastEndemicEquilibrium p W 1 = fastEndemicEquilibrium p W (-1) ∧
      fastEndemicP p W 1 = Real.sqrt (p.μ / p.α) ∧
      (fastJacobian p W (fastEndemicEquilibrium p W 1 0)
        (fastEndemicEquilibrium p W 1 1)).det = 0 ∧
      ∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 →
        x = fastDFE p ∨ x = fastEndemicEquilibrium p W 1) ∨
    (2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ ∧
      fastEndemicEquilibrium p W (-1) ≠ fastEndemicEquilibrium p W 1 ∧
      fastWithinHostField p W (fastEndemicEquilibrium p W (-1)) = 0 ∧
      fastWithinHostField p W (fastEndemicEquilibrium p W 1) = 0 ∧
      ∀ x : Fin 2 → ℝ, fastWithinHostField p W x = 0 →
        x = fastDFE p ∨ x = fastEndemicEquilibrium p W 1 ∨
          x = fastEndemicEquilibrium p W (-1)) := by
  rcases lt_trichotomy p.Λ (2 * fastGamma p W * Real.sqrt (p.μ / p.α)) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, no_nontrivial_equilibrium_of_lt_saddleNode hα hμ hΛ hΓ hlt⟩
  · right; left; have hsn := saddleNode_collision_of_eq hα hμ hΛ hΓ heq
    refine ⟨heq, hsn.2.2.1, hsn.1, by rw [hsn.2.2.2.1]; exact hsn.2.2.2.2.2.2.1, fun x hx ↦ ?_⟩
    by_cases hx1 : x 1 = 0
    · exact Or.inl ((fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff hμ.ne' W hx1).mp hx)
    · exact Or.inr ((hsn.2.2.2.2.2.1 x hx hx1).trans hsn.2.2.2.1.symm)
  · right; right; have hcl := fastEndemicEquilibrium_classification hα hμ hΛ hΓ hgt
    refine ⟨hgt, hcl.2.2.1, hcl.2.2.2.2.1, hcl.2.2.2.1, fun x hx ↦ ?_⟩
    by_cases hx1 : x 1 = 0
    · exact Or.inl ((fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff hμ.ne' W hx1).mp hx)
    · exact Or.inr (hcl.2.2.2.2.2 x hx hx1)
/-- `Cholera.slowManifoldW p` is `C^∞` smooth on `ℝ` whenever `0 ≤ p.α`, `0 < p.μ`, and
`p.δ ≠ 0`. -/
theorem contDiff_slowManifoldW {p : WithinHostParams} (hα : 0 ≤ p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (slowManifoldW p) := by
  rw [show slowManifoldW p = fun P ↦ -p.γ / p.δ + p.α * p.Λ * P / (p.δ * (p.α * P ^ 2 + p.μ))
    from funext (slowManifoldW_def p)]
  refine contDiff_const.add ((contDiff_const.mul contDiff_id).div
    (contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const))
    fun P ↦ mul_ne_zero hδ (add_pos_of_nonneg_of_pos (mul_nonneg hα (sq_nonneg P)) hμ).ne')
/-- Explicit first derivative of `Cholera.slowManifoldW p` at every `P : ℝ`. -/
theorem hasDerivAt_slowManifoldW {p : WithinHostParams} (hα : 0 ≤ p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) (P : ℝ) :
    HasDerivAt (slowManifoldW p)
      (p.α * p.Λ * (p.μ - p.α * P ^ 2) / (p.δ * (p.α * P ^ 2 + p.μ) ^ 2)) P := by
  rw [show slowManifoldW p = fun x ↦ -p.γ / p.δ + p.α * p.Λ * x / (p.δ * (p.α * x ^ 2 + p.μ))
    from funext (slowManifoldW_def p)]
  have hq : p.α * P ^ 2 + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα (sq_nonneg P)) hμ).ne'
  have hnum_d : HasDerivAt (fun x : ℝ ↦ p.α * p.Λ * x) (p.α * p.Λ) P := by
    simpa using (hasDerivAt_id P).const_mul (p.α * p.Λ)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * P) P := by simpa using hasDerivAt_pow 2 P
  have hden_d : HasDerivAt (fun x : ℝ ↦ p.δ * (p.α * x ^ 2 + p.μ)) (p.δ * (2 * p.α * P)) P :=
    (((hsq.const_mul p.α).add_const p.μ).const_mul p.δ).congr_deriv (by ring)
  refine ((hnum_d.div hden_d (mul_ne_zero hδ hq)).const_add (-p.γ / p.δ)).congr_deriv ?_
  field_simp [hδ, hq]; ring
/-- At `P_sn = √(p.μ / p.α)`, the derivative of `Cholera.slowManifoldW p` vanishes. -/
theorem deriv_slowManifoldW_tip {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) : deriv (slowManifoldW p) (Real.sqrt (p.μ / p.α)) = 0 := by
  rw [(hasDerivAt_slowManifoldW hα.le hμ hδ (Real.sqrt (p.μ / p.α))).deriv,
    Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne', sub_self, mul_zero, zero_div]
private lemma hasDerivAt_deriv_slowManifoldW_tip {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hδ : p.δ ≠ 0) :
    let P_sn : ℝ := Real.sqrt (p.μ / p.α)
    HasDerivAt (deriv (slowManifoldW p)) (-(p.α ^ 2 * p.Λ * P_sn) / (2 * p.δ * p.μ ^ 2)) P_sn := by
  intro P_sn
  rw [show deriv (slowManifoldW p) =
      fun P ↦ p.α * p.Λ * (p.μ - p.α * P ^ 2) / (p.δ * (p.α * P ^ 2 + p.μ) ^ 2)
    from funext fun P ↦ (hasDerivAt_slowManifoldW hα.le hμ hδ P).deriv]
  have hαP : p.α * P_sn ^ 2 = p.μ := by
    rw [Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne']
  have hden0 : p.δ * (p.α * P_sn ^ 2 + p.μ) ^ 2 = 4 * p.δ * p.μ ^ 2 := by rw [hαP]; ring
  have hsq : HasDerivAt (fun P : ℝ ↦ P ^ 2) (2 * P_sn) P_sn := by simpa using hasDerivAt_pow 2 P_sn
  have hnum_d : HasDerivAt (fun P : ℝ ↦ p.α * p.Λ * (p.μ - p.α * P ^ 2))
      (-2 * p.α ^ 2 * p.Λ * P_sn) P_sn :=
    (((hasDerivAt_const P_sn p.μ).sub (hsq.const_mul p.α)).const_mul (p.α * p.Λ)).congr_deriv
      (by ring)
  have hden_d : HasDerivAt (fun P : ℝ ↦ p.δ * (p.α * P ^ 2 + p.μ) ^ 2)
      (4 * p.δ * p.α * P_sn * (p.α * P_sn ^ 2 + p.μ)) P_sn :=
    ((((hsq.const_mul p.α).add_const p.μ).pow 2).const_mul p.δ).congr_deriv (by ring)
  refine (hnum_d.div hden_d (hden0 ▸ mul_ne_zero (mul_ne_zero (by norm_num) hδ)
    (pow_ne_zero 2 hμ.ne'))).congr_deriv ?_
  rw [show p.α * p.Λ * (p.μ - p.α * P_sn ^ 2) = 0 by rw [hαP, sub_self, mul_zero], hden0]
  field_simp [hδ, hμ.ne']; ring
/-- Second derivative of `Cholera.slowManifoldW p` at `P_sn = √(p.μ / p.α)`. -/
theorem deriv_deriv_slowManifoldW_tip {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) :
    let P_sn : ℝ := Real.sqrt (p.μ / p.α)
    deriv (deriv (slowManifoldW p)) P_sn = -(p.α ^ 2 * p.Λ * P_sn) / (2 * p.δ * p.μ ^ 2) ∧
    deriv (deriv (slowManifoldW p)) P_sn < 0 := by
  intro P_sn
  have hd := (hasDerivAt_deriv_slowManifoldW_tip hα hμ hδ.ne').deriv
  have hP_pos : 0 < P_sn := Real.sqrt_pos.mpr (div_pos hμ hα)
  refine ⟨hd, ?_⟩; rw [hd]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (mul_pos (sq_pos_of_pos hα) hΛ) hP_pos))
    (by positivity)
/-- Every point `(P, slowManifoldW p P)` with `T = p.Λ / (p.μ + p.α * P ^ 2)` is stationary for
`Cholera.fastWithinHostField p (slowManifoldW p P)`. -/
theorem fastWithinHostField_slowManifoldW {p : WithinHostParams} (hα : 0 ≤ p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) (P : ℝ) :
    fastWithinHostField p (slowManifoldW p P) ![p.Λ / (p.μ + p.α * P ^ 2), P] = 0 := by
  have hden : p.μ + p.α * P ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hμ (mul_nonneg hα (sq_nonneg P))).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, fastWithinHostField_apply_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]; field_simp [hden]; ring
  · simp only [Fin.mk_one, fastWithinHostField_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, slowManifoldW_def]; field_simp [hδ, hden]; ring
private lemma slowManifoldW_tip_sub_eq {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) (P : ℝ) :
    let P_tip : ℝ := Real.sqrt (p.μ / p.α)
    slowManifoldW p P_tip - slowManifoldW p P =
      p.α * p.Λ * (P - P_tip) ^ 2 / (2 * p.δ * P_tip * (p.α * P ^ 2 + p.μ)) := by
  intro P_tip
  have hP_pos : 0 < P_tip := Real.sqrt_pos.mpr (div_pos hμ hα)
  have hαP : p.α * P_tip ^ 2 = p.μ := by
    rw [Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne']
  have hden : p.α * P ^ 2 + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sq_nonneg P)) hμ).ne'
  have htip : slowManifoldW p P_tip = -p.γ / p.δ + p.Λ / (2 * p.δ * P_tip) := by
    rw [slowManifoldW_def, show p.α * P_tip ^ 2 + p.μ = 2 * p.α * P_tip ^ 2 by linarith]
    field_simp [hδ, hα.ne', hP_pos.ne']
  rw [htip, slowManifoldW_def]; field_simp [hδ, hP_pos.ne', hden]; linear_combination -p.Λ * hαP
private lemma reducedFoldField_eq {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : 0 < p.δ) (W P : ℝ) :
    fastWithinHostField p W ![p.Λ / (p.μ + p.α * P ^ 2), P] 1 =
      P * p.δ * (slowManifoldW p P - W) := by
  simp only [fastWithinHostField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    slowManifoldW_def]
  have hden : p.α * P ^ 2 + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sq_nonneg P)) hμ).ne'
  field_simp [hδ.ne', hden]; ring
private lemma fold_reduced_jets {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : 0 < p.δ) :
    let P_sn : ℝ := Real.sqrt (p.μ / p.α)
    let W_sn : ℝ := slowManifoldW p P_sn
    let f : ℝ × ℝ → ℝ := fun q ↦ fastWithinHostField p q.1 ![p.Λ / (p.μ + p.α * q.2 ^ 2), q.2] 1
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ W P : ℝ, HasDerivAt (fun y : ℝ ↦ f (W, y))
      (p.δ * (slowManifoldW p P - W) + P * p.δ * deriv (slowManifoldW p) P) P) ∧
    deriv (fun W ↦ f (W, P_sn)) W_sn = -P_sn * p.δ ∧
    deriv (deriv (fun P ↦ f (W_sn, P))) P_sn =
      P_sn * p.δ * deriv (deriv (slowManifoldW p)) P_sn := by
  intro P_sn W_sn f
  have hf_c : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [show f = fun q : ℝ × ℝ ↦ q.2 * p.δ * (slowManifoldW p q.2 - q.1)
      from funext fun q ↦ reducedFoldField_eq hα hμ hδ q.1 q.2]
    exact (contDiff_snd.mul contDiff_const).mul
      (((contDiff_slowManifoldW hα.le hμ hδ.ne').comp contDiff_snd).sub contDiff_fst)
  have hfP_d : ∀ W P : ℝ, HasDerivAt (fun y : ℝ ↦ f (W, y))
      (p.δ * (slowManifoldW p P - W) + P * p.δ * deriv (slowManifoldW p) P) P := fun W P ↦ by
    rw [show (fun y : ℝ ↦ f (W, y)) = fun y ↦ y * p.δ * (slowManifoldW p y - W)
      from funext fun y ↦ reducedFoldField_eq hα hμ hδ W y]
    have h1 : HasDerivAt (fun y : ℝ ↦ y * p.δ) p.δ P := by
      simpa using (hasDerivAt_id P).mul_const p.δ
    have h2 : HasDerivAt (fun y : ℝ ↦ slowManifoldW p y - W) (deriv (slowManifoldW p) P) P := by
      rw [(hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P).deriv]
      exact (hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P).sub_const W
    exact (h1.mul h2).congr_deriv (by ring)
  have hfW_d : deriv (fun W ↦ f (W, P_sn)) W_sn = -P_sn * p.δ := by
    rw [show (fun W : ℝ ↦ f (W, P_sn)) = fun W ↦ P_sn * p.δ * (slowManifoldW p P_sn - W)
      from funext fun W ↦ reducedFoldField_eq hα hμ hδ W P_sn]
    have hlin : HasDerivAt (fun W : ℝ ↦ slowManifoldW p P_sn - W) (-1) W_sn := by
      simpa using (hasDerivAt_id W_sn).const_sub (slowManifoldW p P_sn)
    exact ((hlin.const_mul (P_sn * p.δ)).congr_deriv (by ring)).deriv
  have hdd_f : deriv (deriv (fun P ↦ f (W_sn, P))) P_sn =
      P_sn * p.δ * deriv (deriv (slowManifoldW p)) P_sn := by
    rw [show deriv (fun P ↦ f (W_sn, P)) = fun P ↦
        p.δ * (slowManifoldW p P - W_sn) + P * p.δ * deriv (slowManifoldW p) P
      from funext fun P ↦ (hfP_d W_sn P).deriv]
    have h2 : HasDerivAt (fun P : ℝ ↦ slowManifoldW p P - W_sn) (deriv (slowManifoldW p) P_sn)
        P_sn := by
      rw [(hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P_sn).deriv]
      exact (hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P_sn).sub_const W_sn
    have hd_d' : HasDerivAt (deriv (slowManifoldW p))
        (deriv (deriv (slowManifoldW p)) P_sn) P_sn := by
      have hd_d := hasDerivAt_deriv_slowManifoldW_tip hα hμ hδ.ne'; rwa [hd_d.deriv]
    have h1 : HasDerivAt (fun P : ℝ ↦ P * p.δ) p.δ P_sn := by
      simpa using (hasDerivAt_id P_sn).mul_const p.δ
    have hsum := ((h2.const_mul p.δ).fun_add (h1.fun_mul hd_d')).deriv
    rw [deriv_slowManifoldW_tip hα hμ hδ.ne'] at hsum; linarith
  exact ⟨hf_c, hfP_d, hfW_d, hdd_f⟩
/-- **Smooth fold normal form at the slow-manifold tip**: applying
`Bifurcation.exists_saddleNode_subcritical` to `f (W, P) = fastWithinHostField p W ![T(P), P] 1`
at `(W_sn, P_sn)` recovers `Cholera.slowManifoldW p` as the `C^∞` fold curve. -/
theorem fastWithinHostField_saddleNode_fold {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) :
    let P_sn : ℝ := Real.sqrt (p.μ / p.α)
    let W_sn : ℝ := slowManifoldW p P_sn
    let f : ℝ × ℝ → ℝ := fun q ↦ fastWithinHostField p q.1 ![p.Λ / (p.μ + p.α * q.2 ^ 2), q.2] 1
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), Ioo (P_sn - ε) (P_sn + ε) ⊆ Ioi 0 ∧
      (∀ W : ℝ, ∀ P ∈ Ioo (P_sn - ε) (P_sn + ε),
        fastWithinHostField p W ![p.Λ / (p.μ + p.α * P ^ 2), P] = 0 ↔ W = slowManifoldW p P) ∧
      deriv (slowManifoldW p) P_sn = 0 ∧ deriv (deriv (slowManifoldW p)) P_sn < 0 ∧
      (∀ P ∈ Ioo (P_sn - ε) (P_sn + ε), P ≠ P_sn → slowManifoldW p P < W_sn) ∧
      (∀ W ∈ Ioo W_sn (W_sn + η), ∀ P ∈ Ioo (P_sn - ε) (P_sn + ε),
        ∀ T : ℝ, fastWithinHostField p W ![T, P] ≠ 0) ∧
      {P ∈ Ioo (P_sn - ε) (P_sn + ε) | f (W_sn, P) = 0} = {P_sn} ∧
      (∃ η₀ ∈ Ioo 0 η, ∀ W ∈ Ioo (W_sn - η₀) W_sn,
        ∃ P₁ ∈ Ioo (P_sn - ε) P_sn, ∃ P₂ ∈ Ioo P_sn (P_sn + ε),
          {P ∈ Ioo (P_sn - ε) (P_sn + ε) | f (W, P) = 0} = {P₁, P₂} ∧
          deriv (fun y ↦ f (slowManifoldW p P₁, y)) P₁ *
            deriv (fun y ↦ f (slowManifoldW p P₂, y)) P₂ < 0) := by
  intro P_sn W_sn f
  have hP_pos : 0 < P_sn := Real.sqrt_pos.mpr (div_pos hμ hα)
  obtain ⟨hf_c, hfP_d, hfW_d, hdd_f⟩ := fold_reduced_jets hα hμ hδ
  have hd_slow0 := deriv_slowManifoldW_tip hα hμ hδ.ne'
  have hdd_slow := deriv_deriv_slowManifoldW_tip hα hμ hΛ hδ
  have hturn :
      -deriv (deriv (fun P ↦ f (W_sn, P))) P_sn / deriv (fun W ↦ f (W, P_sn)) W_sn < 0 := by
    rw [hdd_f, hfW_d, show -(P_sn * p.δ * deriv (deriv (slowManifoldW p)) P_sn) /
        (-P_sn * p.δ) = deriv (deriv (slowManifoldW p)) P_sn by field_simp [hP_pos.ne', hδ.ne']]
    exact hdd_slow.2
  have hf0 : f (W_sn, P_sn) = 0 := by
    change fastWithinHostField p W_sn ![p.Λ / (p.μ + p.α * P_sn ^ 2), P_sn] 1 = 0
    rw [reducedFoldField_eq hα hμ hδ]; simp [W_sn]
  obtain ⟨ε, hε, η, hη, hsub, _, -, -, -, -, -, hno, huniq, ⟨η₀, hη₀, htwo⟩, -⟩ :=
    Bifurcation.exists_saddleNode_subcritical (isOpen_univ.prod isOpen_Ioi) ⟨mem_univ _, hP_pos⟩
      (by decide) hf_c.contDiffOn hf0
      (by rw [(hfP_d W_sn P_sn).deriv, hd_slow0]; simp [W_sn])
      (hfW_d ▸ mul_ne_zero (neg_ne_zero.mpr hP_pos.ne') hδ.ne') hturn
  have hIoo_pos : Ioo (P_sn - ε) (P_sn + ε) ⊆ Ioi (0 : ℝ) := fun P hP ↦
    (hsub (show (W_sn, P) ∈ Ioo (W_sn - η) (W_sn + η) ×ˢ Ioo (P_sn - ε) (P_sn + ε) from
      ⟨⟨by linarith, by linarith⟩, hP⟩)).2
  refine ⟨ε, hε, η, hη, hIoo_pos, fun W P hP ↦ ⟨fun heq' ↦ ?_, fun hW ↦
      hW ▸ fastWithinHostField_slowManifoldW hα.le hμ hδ.ne' P⟩,
    hd_slow0, hdd_slow.2, fun P _ hne ↦ ?_, fun W hW P hP T hzero ↦ ?_, huniq, ⟨η₀, hη₀, ?_⟩⟩
  · have hf0' : fastWithinHostField p W ![p.Λ / (p.μ + p.α * P ^ 2), P] 1 = 0 := by
      simpa only [Pi.zero_apply] using congrFun heq' 1
    rw [reducedFoldField_eq hα hμ hδ] at hf0'
    linarith [(mul_eq_zero.mp hf0').resolve_left (mul_ne_zero (hIoo_pos hP).ne' hδ.ne')]
  · have hpos : 0 < W_sn - slowManifoldW p P := by
      dsimp [W_sn]; rw [slowManifoldW_tip_sub_eq hα hμ hδ.ne' P]
      exact div_pos (mul_pos (mul_pos hα hΛ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
        (by positivity)
    linarith
  · obtain ⟨_, hquad⟩ :=
      (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W (hIoo_pos hP).ne').mp hzero
    have hzero' := (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W (hIoo_pos hP).ne').mpr
      ⟨rfl, hquad⟩
    exact hno W hW P hP (by simpa only [Pi.zero_apply] using congrFun hzero' 1)
  · intro W hW
    obtain ⟨P₁, hP₁, P₂, hP₂, hset⟩ := htwo W hW
    have hP₁_pos : 0 < P₁ := hIoo_pos ⟨hP₁.1, by linarith [hP₁.2]⟩
    have hP₂_pos : 0 < P₂ := hIoo_pos ⟨by linarith [hP₂.1], hP₂.2⟩
    have hαP : p.α * P_sn ^ 2 = p.μ := by
      rw [Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne']
    have hd_pos : 0 < deriv (slowManifoldW p) P₁ := by
      rw [(hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P₁).deriv]
      exact div_pos (mul_pos (mul_pos hα hΛ)
        (by nlinarith [(sq_lt_sq₀ hP₁_pos.le hP_pos.le).mpr hP₁.2])) (by positivity)
    have hd_neg : deriv (slowManifoldW p) P₂ < 0 := by
      rw [(hasDerivAt_slowManifoldW hα.le hμ hδ.ne' P₂).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hα hΛ)
        (by nlinarith [(sq_lt_sq₀ hP_pos.le hP₂_pos.le).mpr hP₂.1])) (by positivity)
    refine ⟨P₁, hP₁, P₂, hP₂, hset, ?_⟩
    rw [(hfP_d (slowManifoldW p P₁) P₁).deriv, sub_self, mul_zero, zero_add,
      (hfP_d (slowManifoldW p P₂) P₂).deriv, sub_self, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hP₁_pos hδ) hd_pos)
      (mul_neg_of_pos_of_neg (mul_pos hP₂_pos hδ) hd_neg)

/-! ## 3. Hopf Bifurcation, Stability Switch, and Sharpness Counterexample -/

/-- A state `(T, P)` is a **Hopf point** of `Cholera.fastWithinHostField p W` if `0 < P`,
`(T, P)` is stationary, and `Cholera.fastJacobian p W T P` has zero trace and positive
determinant. -/
def IsFastHopfPoint (p : WithinHostParams) (W T P : ℝ) : Prop :=
  0 < P ∧ fastWithinHostField p W ![T, P] = 0 ∧
    (fastJacobian p W T P).trace = 0 ∧ 0 < (fastJacobian p W T P).det
/-- Defining equality for `Cholera.IsFastHopfPoint`. -/
theorem isFastHopfPoint_def (p : WithinHostParams) (W T P : ℝ) :
    IsFastHopfPoint p W T P =
      (0 < P ∧ fastWithinHostField p W ![T, P] = 0 ∧
        (fastJacobian p W T P).trace = 0 ∧ 0 < (fastJacobian p W T P).det) := rfl
@[simp, grind =]
theorem isFastHopfPoint_iff {p : WithinHostParams} {W T P : ℝ} :
    IsFastHopfPoint p W T P ↔
      0 < P ∧ fastWithinHostField p W ![T, P] = 0 ∧
        (fastJacobian p W T P).trace = 0 ∧ 0 < (fastJacobian p W T P).det := Iff.rfl
/-- At `Cholera.IsFastHopfPoint p W T P`, the characteristic polynomial of
`Cholera.fastJacobian p W T P` over `ℂ` has conjugate purely imaginary roots
`± i √((fastJacobian p W T P).det)`. -/
theorem isFastHopfPoint_charpoly_roots {p : WithinHostParams} {W T P : ℝ}
    (h : IsFastHopfPoint p W T P) :
    let ω : ℝ := Real.sqrt (fastJacobian p W T P).det
    let μ₁ : ℂ := (ω : ℂ) * Complex.I
    let μ₂ : ℂ := -((ω : ℂ) * Complex.I)
    0 < ω ∧ μ₁.re = 0 ∧ μ₁.im ≠ 0 ∧ μ₂.re = 0 ∧ μ₂.im ≠ 0 ∧
      μ₂ = starRingEnd ℂ μ₁ ∧
      ∀ μ : ℂ, ((fastJacobian p W T P).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = μ₁ ∨ μ = μ₂ := by
  intro ω μ₁ μ₂
  have hω : 0 < ω := Real.sqrt_pos.mpr h.2.2.2
  have hω_sq : ω ^ 2 = (fastJacobian p W T P).det := Real.sq_sqrt h.2.2.2.le
  refine ⟨hω, by simp [μ₁], by simp [μ₁, hω.ne'], by simp [μ₂], by simp [μ₂, hω.ne'],
    by apply Complex.ext <;> simp [μ₁, μ₂], fun μ ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, h.2.2.1, ← hω_sq]
  have hfac : μ ^ 2 - ((0 : ℝ) : ℂ) * μ + ((ω ^ 2 : ℝ) : ℂ) = (μ - μ₁) * (μ - μ₂) := by
    dsimp [μ₁, μ₂]; push_cast; linear_combination ((ω : ℂ) ^ 2) * Complex.I_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- Necessary and sufficient characterization of `Cholera.IsFastHopfPoint p W T P`:
`p.μ = Γ - Γ ^ 4 / (p.α * p.Λ ^ 2)`, `2 * p.μ < Γ`, `T = p.Λ / Γ`, and
`P = Γ ^ 2 / (p.α * p.Λ)`. -/
theorem isFastHopfPoint_iff_eq {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) (T P : ℝ) :
    IsFastHopfPoint p W T P ↔
      p.μ = fastGamma p W - fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) ∧
      2 * p.μ < fastGamma p W ∧ T = p.Λ / fastGamma p W ∧
      P = fastGamma p W ^ 2 / (p.α * p.Λ) := by
  constructor
  · rintro ⟨hP, hstat, htr, hdet⟩
    obtain ⟨_, hquad⟩ := (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W hP.ne').mp hstat
    obtain ⟨hdet_eq, htr_eq⟩ := fastJacobian_det_and_trace_of_eq_zero W hP.ne' hstat
    have hαP : p.α * P ^ 2 = fastGamma p W - p.μ := by linarith [htr_eq.symm.trans htr]
    have h1 : p.α * P * T = fastGamma p W := by
      have hline := congrFun hstat 1
      simp only [fastWithinHostField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, ← fastGamma_def] at hline
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        P * (p.α * P * T - fastGamma p W) = 0)).resolve_left hP.ne')
    have hP_eq : P = fastGamma p W ^ 2 / (p.α * p.Λ) := by
      rw [eq_div_iff (mul_pos hα hΛ).ne']; linear_combination fastGamma p W * hαP - hquad
    have hT_eq : T = p.Λ / fastGamma p W := by
      rw [hP_eq] at h1; field_simp [hα.ne', hΛ.ne'] at h1
      rw [eq_div_iff hΓ.ne', mul_comm]; exact h1
    have hμ_eq : p.μ = fastGamma p W - fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) := by
      rw [hP_eq] at hαP
      have hpow : p.α * (fastGamma p W ^ 2 / (p.α * p.Λ)) ^ 2 =
          fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) := by field_simp [hα.ne', hΛ.ne']
      linarith
    rw [hdet_eq] at hdet
    exact ⟨hμ_eq, by linarith [pos_of_mul_pos_left hdet hΓ.le], hT_eq, hP_eq⟩
  · rintro ⟨hμ_eq, h2μ, hT, hP⟩
    have hP_pos : 0 < P := by rw [hP]; positivity
    have hαP_sq : p.α * P ^ 2 = fastGamma p W - p.μ := by
      rw [hP]
      have hpow : p.α * (fastGamma p W ^ 2 / (p.α * p.Λ)) ^ 2 =
          fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) := by field_simp [hα.ne', hΛ.ne']
      linarith
    have hstat : fastWithinHostField p W ![T, P] = 0 := by
      refine (fastWithinHostField_eq_zero_iff_of_ne_zero hα.le hμ W hP_pos.ne').mpr ⟨?_, ?_⟩
      · rw [hT, hαP_sq, add_sub_cancel]
      · have hprod : p.α * p.Λ * P = fastGamma p W ^ 2 := by
          rw [hP]; field_simp [hα.ne', hΛ.ne']
        linear_combination fastGamma p W * hαP_sq - hprod
    obtain ⟨hdet_eq, htr_eq⟩ := fastJacobian_det_and_trace_of_eq_zero W hP_pos.ne' hstat
    exact ⟨hP_pos, hstat, by rw [htr_eq, hαP_sq]; ring,
      by rw [hdet_eq, hαP_sq]; exact mul_pos (by linarith) hΓ⟩
/-- **Repaired Proposition 3 (Hopf bifurcation condition)**: under `0 < p.α`, `0 < p.μ`,
`0 < p.Λ`, and `0 < fastGamma p W`, a Hopf point exists at `W` iff
`p.μ = Γ - Γ ^ 4 / (p.α * p.Λ ^ 2)` and `2 * p.μ < Γ`. -/
theorem exists_isFastHopfPoint_iff {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W) :
    (∃ T P : ℝ, IsFastHopfPoint p W T P) ↔
      p.μ = fastGamma p W - fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) ∧ 2 * p.μ < fastGamma p W :=
  ⟨fun ⟨T, P, h⟩ ↦ ⟨((isFastHopfPoint_iff_eq hα hμ hΛ hΓ T P).mp h).1,
      ((isFastHopfPoint_iff_eq hα hμ hΛ hΓ T P).mp h).2.1⟩,
   fun ⟨hμ_eq, h2μ⟩ ↦ ⟨p.Λ / fastGamma p W, fastGamma p W ^ 2 / (p.α * p.Λ),
      (isFastHopfPoint_iff_eq hα hμ hΛ hΓ _ _).mpr ⟨hμ_eq, h2μ, rfl, rfl⟩⟩⟩
/-- When `p.μ = Γ - Γ ^ 4 / (p.α * p.Λ ^ 2)` and `2 * p.μ < Γ`, the unique Hopf equilibrium is
`Cholera.fastEndemicEquilibrium p W 1`, with `T = p.Λ / Γ` and `P = Γ ^ 2 / (p.α * p.Λ)`. -/
theorem fastEndemicEquilibrium_upper_eq_hopf {p : WithinHostParams} {W : ℝ} (hα : 0 < p.α)
    (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hμ_eq : p.μ = fastGamma p W - fastGamma p W ^ 4 / (p.α * p.Λ ^ 2))
    (h2μ : 2 * p.μ < fastGamma p W) :
    0 < fastDiscriminant p W ∧
    fastEndemicP p W 1 = fastGamma p W ^ 2 / (p.α * p.Λ) ∧
    fastEndemicEquilibrium p W 1 0 = p.Λ / fastGamma p W ∧
    IsFastHopfPoint p W (fastEndemicEquilibrium p W 1 0) (fastEndemicEquilibrium p W 1 1) := by
  have hclear : p.α * p.Λ ^ 2 * (fastGamma p W - p.μ) = fastGamma p W ^ 4 := by
    have hmul := congrArg (· * (p.α * p.Λ ^ 2)) hμ_eq
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : p.α * p.Λ ^ 2 ≠ 0)] at hmul; linarith
  have hsq_id : (2 * fastGamma p W ^ 3 - p.α * p.Λ ^ 2) ^ 2 =
      p.Λ ^ 2 * fastDiscriminant p W := by
    rw [fastDiscriminant_def]; linear_combination -4 * fastGamma p W ^ 2 * hclear
  have hgap : 0 < 2 * fastGamma p W ^ 3 - p.α * p.Λ ^ 2 := by
    have heq : (fastGamma p W - p.μ) * (2 * fastGamma p W ^ 3 - p.α * p.Λ ^ 2) =
        fastGamma p W ^ 3 * (fastGamma p W - 2 * p.μ) := by linear_combination -hclear
    exact pos_of_mul_pos_right (heq ▸ mul_pos (pow_pos hΓ 3) (by linarith)) (by linarith)
  have hΔ : 0 < fastDiscriminant p W :=
    pos_of_mul_pos_right (hsq_id ▸ sq_pos_of_pos hgap) (sq_nonneg p.Λ)
  have hsqrt_eq : p.Λ * Real.sqrt (fastDiscriminant p W) =
      2 * fastGamma p W ^ 3 - p.α * p.Λ ^ 2 := by
    rw [← sq_eq_sq₀ (mul_nonneg hΛ.le (Real.sqrt_nonneg _)) hgap.le, mul_pow, Real.sq_sqrt hΔ.le,
      hsq_id]
  have hP1 : fastEndemicP p W 1 = fastGamma p W ^ 2 / (p.α * p.Λ) := by
    rw [fastEndemicP_def, one_mul]; field_simp [hΓ.ne', hα.ne', hΛ.ne']; linarith
  have hT1 : fastEndemicEquilibrium p W 1 0 = p.Λ / fastGamma p W := by
    rw [fastEndemicEquilibrium_apply_zero, hP1]
    have hpow : p.α * (fastGamma p W ^ 2 / (p.α * p.Λ)) ^ 2 =
        fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) := by field_simp [hα.ne', hΛ.ne']
    rw [show p.μ + p.α * (fastGamma p W ^ 2 / (p.α * p.Λ)) ^ 2 = fastGamma p W by linarith]
  refine ⟨hΔ, hP1, hT1, ?_⟩; rw [fastEndemicEquilibrium_apply_one, hT1, hP1]
  exact (isFastHopfPoint_iff_eq hα hμ hΛ hΓ _ _).mpr ⟨hμ_eq, h2μ, rfl, rfl⟩
private lemma hasDerivAt_fastEndemicP_hopf {p : WithinHostParams} (hα : 0 < p.α) (hΛ : 0 < p.Λ)
    (hδ : 0 < p.δ) {W₀ : ℝ} (hΓ₀ : 0 < fastGamma p W₀) (hΔ₀ : 0 < fastDiscriminant p W₀)
    (hP₀ : fastEndemicP p W₀ 1 = fastGamma p W₀ ^ 2 / (p.α * p.Λ))
    (hμ_eq : p.μ = fastGamma p W₀ - fastGamma p W₀ ^ 4 / (p.α * p.Λ ^ 2)) :
    HasDerivAt (fun W ↦ fastEndemicP p W 1)
      (-p.δ * fastGamma p W₀ / Real.sqrt (fastDiscriminant p W₀)) W₀ := by
  have hs₀_pos : 0 < Real.sqrt (fastDiscriminant p W₀) := Real.sqrt_pos.mpr hΔ₀
  have hΓ_d : HasDerivAt (fastGamma p) p.δ W₀ := by
    rw [show fastGamma p = fun x ↦ p.γ + p.δ * x from funext (fastGamma_def p)]
    simpa using ((hasDerivAt_id W₀).const_mul p.δ).const_add p.γ
  have hΔ_d : HasDerivAt (fastDiscriminant p) (-8 * p.α * p.μ * fastGamma p W₀ * p.δ) W₀ := by
    rw [show fastDiscriminant p = fun W ↦ p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2
      from funext (fastDiscriminant_def p)]
    have hsq := (hΓ_d.fun_pow 2).congr_deriv (by push_cast; ring :
      ((2 : ℕ) : ℝ) * fastGamma p W₀ ^ (2 - 1) * p.δ = 2 * fastGamma p W₀ * p.δ)
    exact ((hsq.const_mul (4 * p.α * p.μ)).const_sub (p.α ^ 2 * p.Λ ^ 2)).congr_deriv (by ring)
  have hs_d := ((hΔ_d.sqrt hΔ₀.ne').congr_deriv (by ring) :
    HasDerivAt (fun W ↦ Real.sqrt (fastDiscriminant p W))
      (-4 * p.α * p.μ * fastGamma p W₀ * p.δ / Real.sqrt (fastDiscriminant p W₀)) W₀)
  rw [show (fun W ↦ fastEndemicP p W 1) = fun W ↦
      (p.α * p.Λ + 1 * Real.sqrt (fastDiscriminant p W)) / (2 * fastGamma p W * p.α)
    from funext fun W ↦ fastEndemicP_def p W 1]
  have hnum : HasDerivAt (fun W ↦ p.α * p.Λ + 1 * Real.sqrt (fastDiscriminant p W))
      (-4 * p.α * p.μ * fastGamma p W₀ * p.δ / Real.sqrt (fastDiscriminant p W₀)) W₀ := by
    simpa using (hs_d.const_mul 1).const_add (p.α * p.Λ)
  have hden : HasDerivAt (fun W ↦ 2 * fastGamma p W * p.α) (2 * p.δ * p.α) W₀ :=
    ((hΓ_d.const_mul 2).mul_const p.α).congr_deriv (by ring)
  refine (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hΓ₀.ne') hα.ne')).congr_deriv ?_
  have hsum_id : p.α * p.Λ + 1 * Real.sqrt (fastDiscriminant p W₀) =
      2 * fastGamma p W₀ * p.α * fastEndemicP p W₀ 1 := by
    rw [fastEndemicP_def]; field_simp [hΓ₀.ne', hα.ne']
  have hαP₀ : p.α * fastEndemicP p W₀ 1 ^ 2 = fastGamma p W₀ - p.μ := by
    rw [hP₀]
    have hpow : p.α * (fastGamma p W₀ ^ 2 / (p.α * p.Λ)) ^ 2 =
        fastGamma p W₀ ^ 4 / (p.α * p.Λ ^ 2) := by field_simp [hα.ne', hΛ.ne']
    linarith
  have hclear : p.α * p.Λ * fastEndemicP p W₀ 1 = fastGamma p W₀ ^ 2 := by
    rw [hP₀]; field_simp [hα.ne', hΛ.ne']
  have hrel : fastEndemicP p W₀ 1 * Real.sqrt (fastDiscriminant p W₀) + 2 * p.μ * fastGamma p W₀ =
      fastGamma p W₀ ^ 2 := by
    have h1 : Real.sqrt (fastDiscriminant p W₀) =
        2 * fastGamma p W₀ * p.α * fastEndemicP p W₀ 1 - p.α * p.Λ := by linarith
    calc fastEndemicP p W₀ 1 * Real.sqrt (fastDiscriminant p W₀) + 2 * p.μ * fastGamma p W₀
      _ = 2 * fastGamma p W₀ * (p.α * fastEndemicP p W₀ 1 ^ 2) -
          p.α * p.Λ * fastEndemicP p W₀ 1 + 2 * p.μ * fastGamma p W₀ := by rw [h1]; ring
      _ = fastGamma p W₀ ^ 2 := by rw [hαP₀, hclear]; ring
  rw [hsum_id]
  calc (-4 * p.α * p.μ * fastGamma p W₀ * p.δ / Real.sqrt (fastDiscriminant p W₀) *
        (2 * fastGamma p W₀ * p.α) -
        2 * fastGamma p W₀ * p.α * fastEndemicP p W₀ 1 * (2 * p.δ * p.α)) /
        (2 * fastGamma p W₀ * p.α) ^ 2
    _ = -p.δ * (fastEndemicP p W₀ 1 * Real.sqrt (fastDiscriminant p W₀) +
          2 * p.μ * fastGamma p W₀) / (fastGamma p W₀ * Real.sqrt (fastDiscriminant p W₀)) := by
        field_simp [hΓ₀.ne', hα.ne', hs₀_pos.ne']; ring
    _ = -p.δ * fastGamma p W₀ / Real.sqrt (fastDiscriminant p W₀) := by
        rw [hrel]; field_simp [hΓ₀.ne', hs₀_pos.ne']
/-- **Hopf transversality**: at a Hopf parameter `W₀` (`0 < p.δ`), the trace along the upper
branch has strictly positive derivative
`p.δ * (1 + 2 * fastGamma p W₀ ^ 3 / (p.Λ * √(fastDiscriminant p W₀)))`. -/
theorem fastEndemicEquilibrium_upper_trace_hasDerivAt_hopf {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) {W₀ : ℝ}
    (hΓ₀ : 0 < fastGamma p W₀)
    (hμ_eq : p.μ = fastGamma p W₀ - fastGamma p W₀ ^ 4 / (p.α * p.Λ ^ 2))
    (h2μ : 2 * p.μ < fastGamma p W₀) :
    let trBranch : ℝ → ℝ := fun W ↦
      (fastJacobian p W (fastEndemicEquilibrium p W 1 0)
        (fastEndemicEquilibrium p W 1 1)).trace
    0 < fastDiscriminant p W₀ ∧ trBranch W₀ = 0 ∧
    HasDerivAt trBranch
      (p.δ * (1 + 2 * fastGamma p W₀ ^ 3 / (p.Λ * Real.sqrt (fastDiscriminant p W₀)))) W₀ ∧
    0 < deriv trBranch W₀ := by
  intro trBranch
  obtain ⟨hΔ₀, hP₀, -, hhopf₀⟩ := fastEndemicEquilibrium_upper_eq_hopf hα hμ hΛ hΓ₀ hμ_eq h2μ
  have hP_d := hasDerivAt_fastEndemicP_hopf hα hΛ hδ hΓ₀ hΔ₀ hP₀ hμ_eq
  have hΓ_d : HasDerivAt (fastGamma p) p.δ W₀ := by
    rw [show fastGamma p = fun x ↦ p.γ + p.δ * x from funext (fastGamma_def p)]
    simpa using ((hasDerivAt_id W₀).const_mul p.δ).const_add p.γ
  have hev_eq : trBranch =ᶠ[𝓝 W₀] fun W ↦ fastGamma p W - p.μ - p.α * fastEndemicP p W 1 ^ 2 := by
    have hcontΓ : Continuous (fastGamma p) := by
      rw [show fastGamma p = fun W ↦ p.γ + p.δ * W from funext (fastGamma_def p)]; fun_prop
    have hcontΔ : Continuous (fastDiscriminant p) := by
      rw [show fastDiscriminant p = fun W ↦ p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2
        from funext (fastDiscriminant_def p)]; fun_prop
    filter_upwards [hcontΓ.continuousAt.eventually (lt_mem_nhds hΓ₀),
      hcontΔ.continuousAt.eventually (lt_mem_nhds hΔ₀)] with W hΓW hΔW
    dsimp only [trBranch]
    have hP_pos := fastEndemicP_pos hα hμ hΛ hΓW hΔW.le (by norm_num : (1 : ℝ) ^ 2 = 1)
    have heqW : fastWithinHostField p W
        ![fastEndemicEquilibrium p W 1 0, fastEndemicEquilibrium p W 1 1] = 0 := by
      rw [← finTwo_eq_pair]
      exact fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓW hΔW.le
        (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [(fastJacobian_det_and_trace_of_eq_zero W
      (by simpa only [fastEndemicEquilibrium_apply_one] using hP_pos.ne') heqW).2,
      fastEndemicEquilibrium_apply_one]
  have htr_d : HasDerivAt (fun W ↦ fastGamma p W - p.μ - p.α * fastEndemicP p W 1 ^ 2)
      (p.δ * (1 + 2 * fastGamma p W₀ ^ 3 / (p.Λ * Real.sqrt (fastDiscriminant p W₀)))) W₀ := by
    have hPsq_d := (hP_d.fun_pow 2).congr_deriv (by push_cast; ring :
      ((2 : ℕ) : ℝ) * fastEndemicP p W₀ 1 ^ (2 - 1) * (-p.δ * fastGamma p W₀ /
        Real.sqrt (fastDiscriminant p W₀)) =
      2 * fastEndemicP p W₀ 1 * (-p.δ * fastGamma p W₀ / Real.sqrt (fastDiscriminant p W₀)))
    refine (((hΓ_d.sub_const p.μ).sub (hPsq_d.const_mul p.α)).congr_deriv ?_)
    have hαP₀_div : p.α * fastEndemicP p W₀ 1 = fastGamma p W₀ ^ 2 / p.Λ := by
      rw [hP₀]; field_simp [hα.ne', hΛ.ne']
    calc p.δ - p.α * (2 * fastEndemicP p W₀ 1 *
          (-p.δ * fastGamma p W₀ / Real.sqrt (fastDiscriminant p W₀)))
      _ = p.δ * (1 + 2 * (p.α * fastEndemicP p W₀ 1) * fastGamma p W₀ /
            Real.sqrt (fastDiscriminant p W₀)) := by ring
      _ = p.δ * (1 + 2 * (fastGamma p W₀ ^ 2 / p.Λ) * fastGamma p W₀ /
            Real.sqrt (fastDiscriminant p W₀)) := by rw [hαP₀_div]
      _ = p.δ * (1 + 2 * fastGamma p W₀ ^ 3 / (p.Λ * Real.sqrt (fastDiscriminant p W₀))) := by ring
  have htr_branch_d := htr_d.congr_of_eventuallyEq hev_eq
  have hs₀_pos : 0 < Real.sqrt (fastDiscriminant p W₀) := Real.sqrt_pos.mpr hΔ₀
  exact ⟨hΔ₀, hhopf₀.2.2.1, htr_branch_d, by rw [htr_branch_d.deriv]; positivity⟩
/-- On `Cholera.fastEndemicEquilibrium p W 1`, `trace J < 0` iff
`fastGamma p W ^ 2 / (p.α * p.Λ) < fastEndemicP p W 1`. -/
theorem fastEndemicEquilibrium_upper_trace_lt_zero_iff {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hthr : 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ) :
    (fastJacobian p W (fastEndemicEquilibrium p W 1 0)
      (fastEndemicEquilibrium p W 1 1)).trace < 0 ↔
      fastGamma p W ^ 2 / (p.α * p.Λ) < fastEndemicP p W 1 := by
  have hΔ : 0 < fastDiscriminant p W := (fastDiscriminant_pos_iff hα hμ.le hΛ.le hΓ.le).mpr hthr
  have heq : fastWithinHostField p W
      ![fastEndemicEquilibrium p W 1 0, fastEndemicEquilibrium p W 1 1] = 0 := by
    rw [← finTwo_eq_pair]
    exact fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le
      (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hP_pos := (fastEndemicEquilibrium_pos hα hμ hΛ hΓ hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1)).2
  rw [(fastJacobian_det_and_trace_of_eq_zero W
    (by simpa [fastEndemicEquilibrium_apply_one] using hP_pos.ne') heq).2,
    fastEndemicEquilibrium_apply_one]
  have hquad := fastEndemicP_satisfies_quad hα hΓ.ne' hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hmul : fastGamma p W * (fastGamma p W - p.μ - p.α * fastEndemicP p W 1 ^ 2) =
      fastGamma p W ^ 2 - p.α * p.Λ * fastEndemicP p W 1 := by linear_combination -hquad
  rw [← mul_lt_mul_iff_right₀ hΓ, mul_zero, hmul, sub_lt_zero, div_lt_iff₀ (mul_pos hα hΛ),
    mul_comm (fastEndemicP p W 1) (p.α * p.Λ)]
private lemma not_isLyapunovStable_finTwo_of_contDiffAt_trace_pos_det_pos
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ ODE.IsLyapunovStable f x₀ := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ -f z
  have hg0 : g x₀ = 0 := by simp [g, hf0]
  have hg' : HasFDerivAt g (-M).mulVecLin.toContinuousLinearMap x₀ :=
    hf'.neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hg_las := ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz hg0 hg'
    (by simp [Matrix.trace_neg, htr]) (by simpa [Matrix.det_fin_two] using hdet)
  obtain ⟨K, U, hU, hK⟩ := hf_c1.neg.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₁, hδ₁, hstab₁⟩ := hg_las.1.2 (R / 2) (half_pos hR)
  obtain ⟨δ₂, hδ₂, hattr₂⟩ := hg_las.2
  let r : ℝ := min (δ₁ / 2) (min (δ₂ / 2) (R / 4))
  have hr : 0 < r := lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (by positivity))
  let y₀ : Fin 2 → ℝ := x₀ + ![r, 0]
  have hy₀_norm : ‖y₀ - x₀‖ = r := by
    rw [show y₀ - x₀ = ![r, 0] by simp [y₀]]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
      fin_cases i <;> simp [abs_of_pos hr, hr.le])
      (by simpa [abs_of_pos hr] using norm_le_pi_norm ![r, (0 : ℝ)] 0)
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → (Fin 2 → ℝ),
      ODE.IsLocalForwardODESol g (ball x₀ R) y₀ T y →
      ∀ t ∈ Icc 0 T, y t ∈ closedBall x₀ (R / 2) := fun T hT y hy t ht ↦
    mem_closedBall_iff_norm.mpr (hstab₁ T hT y (hy.apply_zero ▸ hy.mono_domain (subset_univ _))
      (by rw [hy.apply_zero, hy₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
      t ht).le
  obtain ⟨y, hy_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_ball
    (fun z hz ↦ ⟨K, ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall x₀ (R / 2)) (closedBall_subset_ball (half_lt_self hR))
    (by rw [mem_closedBall_iff_norm, hy₀_norm]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))) htrap
  have hy_lim : Tendsto y atTop (𝓝 x₀) :=
    hattr₂ y (hy_sol.apply_zero ▸ hy_sol.mono_domain (subset_univ _)) (by
      rw [hy_sol.apply_zero, hy₀_norm]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₂)))
  intro hf_stab
  obtain ⟨δ, hδ, hδ_stab⟩ := hf_stab.2 r hr
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy_lim δ hδ
  let T : ℝ := max T₀ 0; have hT_nn : 0 ≤ T := le_max_right T₀ 0
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ y (T - t)
  have hx_sol : ODE.IsLocalForwardODESol f univ (x 0) T x := ⟨hT_nn, rfl, fun _ _ ↦ mem_univ _,
    fun t ht ↦ by
      have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
      have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1 : ℝ) (Icc 0 T) t :=
        (by simpa only [zero_sub] using (hasDerivAt_id' t).const_sub T :
          HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t).hasDerivWithinAt
      simpa only [Function.comp_def, x, g, neg_one_smul, neg_neg] using
        (hy_sol.hasDerivWithinAt (sub_nonneg.mpr ht.2)).scomp t hd_sub hmaps⟩
  have hxT_lt := hδ_stab T hT_nn x hx_sol (by
    simpa only [x, sub_zero, dist_eq_norm] using hT₀ T (le_max_left T₀ 0)) T ⟨hT_nn, le_rfl⟩
  rw [show x T = y₀ by simp [x, hy_sol.apply_zero], hy₀_norm] at hxT_lt
  exact lt_irrefl r hxT_lt
/-- **Stability switch across the Hopf curve**: on `Cholera.fastEndemicEquilibrium p W 1`,
`0 < det J` holds unconditionally, `trace J < 0` yields local asymptotic stability, and
`0 < trace J` yields open right-half-plane eigenvalues and failure of Lyapunov stability. -/
theorem fastEndemicEquilibrium_upper_stability_switch {p : WithinHostParams} {W : ℝ}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hΓ : 0 < fastGamma p W)
    (hthr : 2 * fastGamma p W * Real.sqrt (p.μ / p.α) < p.Λ) :
    let E₁ := fastEndemicEquilibrium p W 1
    let J := fastJacobian p W (E₁ 0) (E₁ 1)
    0 < J.det ∧
    (fastGamma p W ^ 2 / (p.α * p.Λ) < fastEndemicP p W 1 →
      J.trace < 0 ∧ ODE.IsLocallyAsymptoticallyStable (fastWithinHostField p W) E₁) ∧
    (fastEndemicP p W 1 < fastGamma p W ^ 2 / (p.α * p.Λ) →
      0 < J.trace ∧ (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re) ∧
      ¬ ODE.IsLyapunovStable (fastWithinHostField p W) E₁) := by
  intro E₁ J
  have hΔ : 0 < fastDiscriminant p W := (fastDiscriminant_pos_iff hα hμ.le hΛ.le hΓ.le).mpr hthr
  have heq := fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓ hΔ.le
    (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hdet_pos : 0 < J.det := fastEndemicEquilibrium_upper_det_pos hα hμ hΛ hΓ hthr
  refine ⟨hdet_pos, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have htr_neg := (fastEndemicEquilibrium_upper_trace_lt_zero_iff hα hμ hΛ hΓ hthr).mpr hlt
    exact ⟨htr_neg, ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz heq
      (hasFDerivAt_fastWithinHostField p W E₁) htr_neg hdet_pos⟩
  · have heq' : fastWithinHostField p W ![E₁ 0, E₁ 1] = 0 := by rwa [← finTwo_eq_pair]
    have hP_pos := (fastEndemicEquilibrium_pos hα hμ hΛ hΓ hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1)).2
    have htr_pos : 0 < J.trace := by
      dsimp only [J]
      rw [(fastJacobian_det_and_trace_of_eq_zero W (by
        simpa only [E₁, fastEndemicEquilibrium_apply_one] using hP_pos.ne') heq').2]
      dsimp only [E₁]; rw [fastEndemicEquilibrium_apply_one]
      have hquad := fastEndemicP_satisfies_quad hα hΓ.ne' hΔ.le (by norm_num : (1 : ℝ) ^ 2 = 1)
      have hmul : fastGamma p W * (fastGamma p W - p.μ - p.α * fastEndemicP p W 1 ^ 2) =
          fastGamma p W ^ 2 - p.α * p.Λ * fastEndemicP p W 1 := by linear_combination -hquad
      have hsub_pos : 0 < fastGamma p W ^ 2 - p.α * p.Λ * fastEndemicP p W 1 :=
        sub_pos.mpr ((lt_div_iff₀' (mul_pos hα hΛ)).mp hgt)
      rw [← mul_lt_mul_iff_right₀ hΓ, mul_zero, hmul]; exact hsub_pos
    have heig_pos : ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re := by
      intro μ hμ_root
      have hneg_root : ((-J).map Complex.ofReal).charpoly.eval (-μ) = 0 := by
        rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
          ← Matrix.trace_fin_two, ← Matrix.det_fin_two] at hμ_root ⊢
        rw [Matrix.trace_neg J, show (-J).det = J.det by simp [Matrix.det_fin_two]]
        push_cast; linear_combination hμ_root
      have hre_neg := ((ODE.forall_re_neg_of_charpoly_finTwo_iff (-J)).mpr
        ⟨by simp [Matrix.trace_neg, htr_pos], by simpa [Matrix.det_fin_two] using hdet_pos⟩)
        (-μ) hneg_root
      simpa only [Complex.neg_re, neg_lt_zero] using hre_neg
    exact ⟨htr_pos, heig_pos, not_isLyapunovStable_finTwo_of_contDiffAt_trace_pos_det_pos heq
      (contDiff_fastWithinHostField p W).contDiffAt (hasFDerivAt_fastWithinHostField p W E₁)
      htr_pos hdet_pos⟩
/-- **Sharpness counterexample to unrepaired `Γ > μ` in Proposition 3**:
`(Λ = 9/4, μ = 1, α = 2, γ = 1, δ = 1, ε = 1/20, κ = 1, c = 1)` at `W = 1/2` satisfies
`p.IsPos`, `0 < W`, `p.μ = Γ - Γ⁴ / (p.α * p.Λ²)`, and `p.μ < Γ < 2 * p.μ`, yet no Hopf point
exists. -/
theorem hopf_counterexample_gamma_between_mu_and_two_mu :
    let p : WithinHostParams := ⟨9 / 4, 1, 2, 1, 1, 1 / 20, 1, 1⟩
    let W : ℝ := 1 / 2
    p.IsPos ∧ 0 < W ∧ fastGamma p W = 3 / 2 ∧
    p.μ = fastGamma p W - fastGamma p W ^ 4 / (p.α * p.Λ ^ 2) ∧
    p.μ < fastGamma p W ∧ fastGamma p W < 2 * p.μ ∧
    ¬ (∃ T P : ℝ, IsFastHopfPoint p W T P) ∧
    fastEndemicEquilibrium p W (-1) = ![3 / 2, 1 / 2] ∧
    fastWithinHostField p W (fastEndemicEquilibrium p W (-1)) = 0 ∧
    (fastJacobian p W (3 / 2) (1 / 2)).trace = 0 ∧
    (fastJacobian p W (3 / 2) (1 / 2)).det = -3 / 4 ∧
    ¬ ODE.IsLyapunovStable (fastWithinHostField p W) (fastEndemicEquilibrium p W (-1)) ∧
    fastEndemicEquilibrium p W 1 = ![3 / 4, 1] ∧
    fastWithinHostField p W (fastEndemicEquilibrium p W 1) = 0 ∧
    (fastJacobian p W (3 / 4) 1).trace = -3 / 2 ∧
    (fastJacobian p W (3 / 4) 1).det = 3 / 2 ∧
    ODE.IsLocallyAsymptoticallyStable (fastWithinHostField p W)
      (fastEndemicEquilibrium p W 1) := by
  intro p W
  have hp : p.IsPos := by rw [WithinHostParams.isPos_iff]; norm_num
  have hΓ : fastGamma p W = 3 / 2 := by rw [fastGamma_def]; norm_num
  have hΓ_pos : 0 < fastGamma p W := by rw [hΓ]; norm_num
  have hΔ_eq : fastDiscriminant p W = 9 / 4 := by rw [fastDiscriminant_def, hΓ]; norm_num
  have hsqrt_eq : Real.sqrt (fastDiscriminant p W) = 3 / 2 := by
    rw [hΔ_eq, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPm : fastEndemicP p W (-1) = 1 / 2 := by rw [fastEndemicP_def, hΓ, hsqrt_eq]; norm_num
  have hP1 : fastEndemicP p W 1 = 1 := by rw [fastEndemicP_def, hΓ, hsqrt_eq]; norm_num
  have hstat_m := fastWithinHostField_fastEndemicEquilibrium hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos
    (by rw [hΔ_eq]; norm_num) (by norm_num : (-1 : ℝ) ^ 2 = 1)
  have hstat_1 := fastWithinHostField_fastEndemicEquilibrium hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos
    (by rw [hΔ_eq]; norm_num) (by norm_num : (1 : ℝ) ^ 2 = 1)
  have htr_m : (fastJacobian p W (3 / 2) (1 / 2)).trace = 0 := by
    rw [fastJacobian_trace, hΓ]; norm_num
  have hdet_m : (fastJacobian p W (3 / 2) (1 / 2)).det = -3 / 4 := by
    rw [fastJacobian_det, hΓ]; norm_num
  have htr_1 : (fastJacobian p W (3 / 4) 1).trace = -3 / 2 := by
    rw [fastJacobian_trace, hΓ]; norm_num
  have hdet_1 : (fastJacobian p W (3 / 4) 1).det = 3 / 2 := by
    rw [fastJacobian_det, hΓ]; norm_num
  refine ⟨hp, by norm_num, hΓ, by rw [hΓ]; norm_num, by rw [hΓ]; norm_num, by rw [hΓ]; norm_num,
    fun ⟨T, P, h⟩ ↦ by
      have h2 := ((exists_isFastHopfPoint_iff hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos).mp
        ⟨T, P, h⟩).2
      rw [hΓ] at h2; norm_num at h2,
    by rw [fastEndemicEquilibrium_def, hPm]; ext i; fin_cases i <;> norm_num,
    hstat_m, htr_m, hdet_m,
    ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg hstat_m
      (contDiff_fastWithinHostField p W).contDiffAt
      (hasFDerivAt_fastWithinHostField p W (fastEndemicEquilibrium p W (-1))) (by
        rw [fastEndemicEquilibrium_apply_zero, fastEndemicEquilibrium_apply_one, hPm,
          show p.Λ / (p.μ + p.α * (1 / 2) ^ 2) = 3 / 2 by norm_num, hdet_m]; norm_num),
    by rw [fastEndemicEquilibrium_def, hP1]; ext i; fin_cases i <;> norm_num,
    hstat_1, htr_1, hdet_1,
    ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz hstat_1
      (hasFDerivAt_fastWithinHostField p W (fastEndemicEquilibrium p W 1))
      (by rw [fastEndemicEquilibrium_apply_zero, fastEndemicEquilibrium_apply_one, hP1,
        show p.Λ / (p.μ + p.α * 1 ^ 2) = 3 / 4 by norm_num, htr_1]; norm_num)
      (by rw [fastEndemicEquilibrium_apply_zero, fastEndemicEquilibrium_apply_one, hP1,
        show p.Λ / (p.μ + p.α * 1 ^ 2) = 3 / 4 by norm_num, hdet_1]; norm_num)⟩

/-! ## 4. Singular-Limit Slow Manifold (Section 2.3.2) and Numerical Benchmark -/

/-- The algebraic equations of System (10) match vanishing of `Cholera.fastWithinHostField p W`. -/
theorem slowManifold_iff_fastWithinHostField_eq_zero (p : WithinHostParams) (T P W : ℝ) :
    (0 = p.Λ - p.μ * T - p.α * P ^ 2 * T ∧ 0 = p.α * P ^ 2 * T - p.γ * P - p.δ * P * W) ↔
      fastWithinHostField p W ![T, P] = 0 := by
  constructor
  · rintro ⟨h0, h1⟩; ext i; fin_cases i
    · simp only [Fin.zero_eta, fastWithinHostField_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]; exact h0.symm
    · simp only [Fin.mk_one, fastWithinHostField_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]; linear_combination -h1
  · intro hzero
    refine ⟨by simpa only [fastWithinHostField_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply, eq_comm] using congrFun hzero 0, ?_⟩
    have h1 := congrFun hzero 1
    simp only [fastWithinHostField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h1
    linear_combination -h1
/-- **Slow-manifold decomposition for System (10)**: for `0 ≤ p.α`, `0 < p.μ`, and `0 < p.δ`,
`(T, P, W)` lies on the critical manifold iff `(P = 0 ∧ T = Λ / μ)` or
`(T = Λ / (μ + α P²) ∧ W = slowManifoldW p P)`. -/
theorem slowManifold_eq_zero_iff {p : WithinHostParams} (hα : 0 ≤ p.α) (hμ : 0 < p.μ)
    (hδ : 0 < p.δ) (T P W : ℝ) :
    (0 = p.Λ - p.μ * T - p.α * P ^ 2 * T ∧ 0 = p.α * P ^ 2 * T - p.γ * P - p.δ * P * W) ↔
      (P = 0 ∧ T = p.Λ / p.μ) ∨
      (T = p.Λ / (p.μ + p.α * P ^ 2) ∧ W = slowManifoldW p P) := by
  rw [slowManifold_iff_fastWithinHostField_eq_zero]
  constructor
  · intro hzero
    by_cases hP : P = 0
    · have hdfe := (fastWithinHostField_eq_zero_and_apply_one_eq_zero_iff hμ.ne' W
        (by simp [hP])).mp hzero
      refine Or.inl ⟨hP, ?_⟩
      simpa only [Matrix.cons_val_zero, fastDFE_apply_zero] using congrFun hdfe 0
    · obtain ⟨hT, hquad⟩ := (fastWithinHostField_eq_zero_iff_of_ne_zero hα hμ W hP).mp hzero
      refine Or.inr ⟨hT, ?_⟩; rw [slowManifoldW_def]
      have hden : p.α * P ^ 2 + p.μ ≠ 0 :=
        (add_pos_of_nonneg_of_pos (mul_nonneg hα (sq_nonneg P)) hμ).ne'
      have hfac := (mul_eq_zero.mp (by rw [fastGamma_def] at hquad; linear_combination P * hquad :
        P * (p.δ * (p.α * P ^ 2 + p.μ) * W + p.γ * (p.α * P ^ 2 + p.μ) - p.α * p.Λ * P) = 0)
        ).resolve_left hP
      field_simp [hδ.ne', hden]; linear_combination hfac
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [show ![p.Λ / p.μ, (0 : ℝ)] = fastDFE p from by
        ext i; fin_cases i <;> simp [fastDFE_apply_zero, fastDFE_apply_one]]
      exact fastWithinHostField_fastDFE hμ.ne' W
    · exact fastWithinHostField_slowManifoldW hα hμ hδ.ne' P
private lemma sqrt_div_mul_sqrt_div_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le), div_mul_div_comm, mul_comm a b,
    div_self (mul_pos hb ha).ne', Real.sqrt_one]
/-- Value of `Cholera.slowManifoldW p` at `P_tip = √(p.μ / p.α)`:
`(p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)`. -/
theorem slowManifoldW_tip_value {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) :
    slowManifoldW p (Real.sqrt (p.μ / p.α)) =
      (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) := by
  rw [slowManifoldW_def, Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne']
  have hsqrt_eq : p.α * Real.sqrt (p.μ / p.α) = p.μ * Real.sqrt (p.α / p.μ) := by
    calc p.α * Real.sqrt (p.μ / p.α)
      _ = p.α * Real.sqrt (p.μ / p.α) * (Real.sqrt (p.μ / p.α) * Real.sqrt (p.α / p.μ)) := by
          rw [sqrt_div_mul_sqrt_div_symm hμ hα, mul_one]
      _ = p.α * (Real.sqrt (p.μ / p.α) ^ 2) * Real.sqrt (p.α / p.μ) := by ring
      _ = p.μ * Real.sqrt (p.α / p.μ) := by
          rw [Real.sq_sqrt (div_nonneg hμ.le hα.le), mul_div_cancel₀ _ hα.ne']
  rw [show p.α * p.Λ * Real.sqrt (p.μ / p.α) = p.Λ * (p.α * Real.sqrt (p.μ / p.α)) by ring,
    hsqrt_eq]
  field_simp [hδ, hμ.ne']; ring
/-- Exact quadratic excess identity relative to the slow-manifold tip. -/
theorem slowManifoldW_sub_tip {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) (P : ℝ) :
    (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) - slowManifoldW p P =
      p.α * p.Λ * (P - Real.sqrt (p.μ / p.α)) ^ 2 /
        (2 * p.δ * Real.sqrt (p.μ / p.α) * (p.α * P ^ 2 + p.μ)) := by
  rw [← slowManifoldW_tip_value hα hμ hδ]; exact slowManifoldW_tip_sub_eq hα hμ hδ P
/-- Global upper bound of `Cholera.slowManifoldW p` on `ℝ` at `P_tip = √(p.μ / p.α)`. -/
theorem slowManifoldW_le_tip {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 ≤ p.Λ) (hδ : 0 < p.δ) (P : ℝ) :
    slowManifoldW p P ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) := by
  have hP_pos : 0 < Real.sqrt (p.μ / p.α) := Real.sqrt_pos.mpr (div_pos hμ hα)
  have hnn : 0 ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) - slowManifoldW p P := by
    rw [slowManifoldW_sub_tip hα hμ hδ.ne' P]; positivity
  linarith
/-- `Cholera.slowManifoldW p P` attains `(p.Λ * √(p.α / p.μ) - 2 * p.γ) / (2 * p.δ)` iff
`P = √(p.μ / p.α)`. -/
theorem slowManifoldW_eq_tip_iff {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) (P : ℝ) :
    slowManifoldW p P = (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) ↔
      P = Real.sqrt (p.μ / p.α) := by
  have hP_pos : 0 < Real.sqrt (p.μ / p.α) := Real.sqrt_pos.mpr (div_pos hμ hα)
  have hden : 2 * p.δ * Real.sqrt (p.μ / p.α) * (p.α * P ^ 2 + p.μ) ≠ 0 := by positivity
  rw [← sub_eq_zero, show slowManifoldW p P - (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) =
      -((p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) - slowManifoldW p P) by ring,
    neg_eq_zero, slowManifoldW_sub_tip hα hμ hδ.ne' P, div_eq_zero_iff, or_iff_left hden,
    mul_eq_zero, or_iff_right (mul_pos hα hΛ).ne', sq_eq_zero_iff, sub_eq_zero]
private lemma slowManifoldW_diff_factor {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hδ : p.δ ≠ 0) (P₁ P₂ : ℝ) :
    slowManifoldW p P₂ - slowManifoldW p P₁ =
      p.α * p.Λ * (P₂ - P₁) * (p.μ - p.α * P₁ * P₂) /
        (p.δ * (p.α * P₁ ^ 2 + p.μ) * (p.α * P₂ ^ 2 + p.μ)) := by
  have hd₁ : p.α * P₁ ^ 2 + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sq_nonneg P₁)) hμ).ne'
  have hd₂ : p.α * P₂ ^ 2 + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sq_nonneg P₂)) hμ).ne'
  rw [slowManifoldW_def, slowManifoldW_def]; field_simp [hδ, hd₁, hd₂]; ring
/-- `Cholera.slowManifoldW p` is strictly increasing on `[0, √(p.μ / p.α)]`. -/
theorem strictMonoOn_slowManifoldW_Icc {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) :
    StrictMonoOn (slowManifoldW p) (Icc 0 (Real.sqrt (p.μ / p.α))) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have hprod : P₁ * P₂ < p.μ / p.α := by
    have h1 : P₁ * P₂ < P₂ * P₂ := mul_lt_mul_of_pos_right hlt (hP₁.1.trans_lt hlt)
    have h2 : P₂ * P₂ ≤ Real.sqrt (p.μ / p.α) ^ 2 := by
      rw [← sq]; exact sq_le_sq₀ (hP₁.1.trans hlt.le) (Real.sqrt_nonneg _) |>.mpr hP₂.2
    linarith [Real.sq_sqrt (div_nonneg hμ.le hα.le)]
  have hfac : 0 < p.μ - p.α * P₁ * P₂ := by
    nlinarith [mul_lt_mul_of_pos_left hprod hα, mul_div_cancel₀ p.μ hα.ne']
  rw [← sub_pos, slowManifoldW_diff_factor hα hμ hδ.ne' P₁ P₂]
  exact div_pos (mul_pos (mul_pos (mul_pos hα hΛ) (sub_pos.mpr hlt)) hfac) (by positivity)
/-- `Cholera.slowManifoldW p` is strictly decreasing on `[√(p.μ / p.α), ∞)`. -/
theorem strictAntiOn_slowManifoldW_Ici {p : WithinHostParams} (hα : 0 < p.α) (hμ : 0 < p.μ)
    (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) :
    StrictAntiOn (slowManifoldW p) (Ici (Real.sqrt (p.μ / p.α))) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have hprod : p.μ / p.α < P₁ * P₂ := by
    have hP₁_pos : 0 < P₁ := (Real.sqrt_pos.mpr (div_pos hμ hα)).trans_le hP₁
    have h1 : P₁ * P₁ < P₁ * P₂ := mul_lt_mul_of_pos_left hlt hP₁_pos
    have h2 : Real.sqrt (p.μ / p.α) ^ 2 ≤ P₁ * P₁ := by
      rw [← sq]; exact sq_le_sq₀ (Real.sqrt_nonneg _) hP₁_pos.le |>.mpr hP₁
    linarith [Real.sq_sqrt (div_nonneg hμ.le hα.le)]
  have hfac : p.μ - p.α * P₁ * P₂ < 0 := by
    nlinarith [mul_lt_mul_of_pos_left hprod hα, mul_div_cancel₀ p.μ hα.ne']
  rw [← sub_neg, slowManifoldW_diff_factor hα hμ hδ.ne' P₁ P₂]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos hα hΛ) (sub_pos.mpr hlt)) hfac) (by positivity)
private lemma fastGamma_slowManifoldW {p : WithinHostParams} (hδ : p.δ ≠ 0) (P : ℝ) :
    fastGamma p (slowManifoldW p P) = p.α * p.Λ * P / (p.α * P ^ 2 + p.μ) := by
  rw [fastGamma_def, slowManifoldW_def]; field_simp [hδ]; ring
private lemma fastDiscriminant_nonneg_iff_le_tip {p : WithinHostParams} (hα : 0 < p.α)
    (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) {W : ℝ} (hΓ : 0 < fastGamma p W) :
    0 ≤ fastDiscriminant p W ↔ W ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) := by
  rw [fastDiscriminant_nonneg_iff hα hμ.le hΛ.le hΓ.le, fastGamma_def]
  have hprod := sqrt_div_mul_sqrt_div_symm hμ hα
  have hpos_r : 0 < Real.sqrt (p.μ / p.α) := Real.sqrt_pos.mpr (div_pos hμ hα)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (p.α / p.μ))
    rw [le_div_iff₀ (by positivity)]; nlinarith [hprod]
  · rw [le_div_iff₀ (by positivity)] at h
    have hmul := mul_le_mul_of_nonneg_right h hpos_r.le; nlinarith [hprod]
/-- **Continuous strictly decreasing upper slow-manifold inverse `P(W)`**: `W ↦ fastEndemicP p W 1`
maps `[ω₀_star, ω₀_max]` onto `[P_tip, fastEndemicP p ω₀_star 1]` as the inverse of
`Cholera.slowManifoldW p`. -/
theorem slowManifoldW_upper_inverse {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hδ : 0 < p.δ) {ω₀_star : ℝ}
    (hΓ_star : 0 < fastGamma p ω₀_star)
    (hω_le : ω₀_star ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ)) :
    let P_tip : ℝ := Real.sqrt (p.μ / p.α)
    let ω₀_max : ℝ := (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ)
    let P_init : ℝ := fastEndemicP p ω₀_star 1
    let P_inv : ℝ → ℝ := fun W ↦ fastEndemicP p W 1
    P_tip ≤ P_init ∧
    (∀ W ∈ Icc ω₀_star ω₀_max, P_inv W ∈ Icc P_tip P_init ∧ slowManifoldW p (P_inv W) = W) ∧
    (∀ P ∈ Icc P_tip P_init,
      slowManifoldW p P ∈ Icc ω₀_star ω₀_max ∧ P_inv (slowManifoldW p P) = P) ∧
    ContinuousOn P_inv (Icc ω₀_star ω₀_max) ∧ StrictAntiOn P_inv (Icc ω₀_star ω₀_max) := by
  intro P_tip ω₀_max P_init P_inv
  have hP_tip_pos : 0 < P_tip := Real.sqrt_pos.mpr (div_pos hμ hα)
  have hP_tip_sq : P_tip ^ 2 = p.μ / p.α := Real.sq_sqrt (div_nonneg hμ.le hα.le)
  have hΓ_ge : ∀ W : ℝ, ω₀_star ≤ W → 0 < fastGamma p W := fun W hW ↦ by
    rw [fastGamma_def] at hΓ_star ⊢; nlinarith
  have hprod_roots : ∀ W : ℝ, 0 < fastGamma p W → 0 ≤ fastDiscriminant p W →
      fastEndemicP p W (-1) * fastEndemicP p W 1 = P_tip ^ 2 := fun W hΓ hΔ ↦ by
    have hsq : Real.sqrt (fastDiscriminant p W) ^ 2 = fastDiscriminant p W := Real.sq_sqrt hΔ
    rw [fastEndemicP_def, fastEndemicP_def, hP_tip_sq]; field_simp [hΓ.ne', hα.ne']
    rw [show (p.α * p.Λ + -Real.sqrt (fastDiscriminant p W)) *
        (p.α * p.Λ + Real.sqrt (fastDiscriminant p W)) =
        p.α ^ 2 * p.Λ ^ 2 - Real.sqrt (fastDiscriminant p W) ^ 2 by ring, hsq,
      fastDiscriminant_def]; ring
  have hle_roots : ∀ W : ℝ, 0 < fastGamma p W → 0 ≤ fastDiscriminant p W →
      fastEndemicP p W (-1) ≤ fastEndemicP p W 1 := fun W hΓ _ ↦ by
    rw [fastEndemicP_def, fastEndemicP_def]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (fastDiscriminant p W)])
      (by positivity)
  have htip_le_upper : ∀ W : ℝ, 0 < fastGamma p W → 0 ≤ fastDiscriminant p W →
      P_tip ≤ fastEndemicP p W 1 := fun W hΓ hΔ ↦ by
    by_contra hlt; push Not at hlt
    have hm_pos := fastEndemicP_pos hα hμ hΛ hΓ hΔ (by norm_num : (-1 : ℝ) ^ 2 = 1)
    have h1_pos := fastEndemicP_pos hα hμ hΛ hΓ hΔ (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hmul := mul_lt_mul'' ((hle_roots W hΓ hΔ).trans_lt hlt) hlt hm_pos.le h1_pos.le
    linarith [hprod_roots W hΓ hΔ, show P_tip * P_tip = P_tip ^ 2 by ring]
  have htip_le_init := htip_le_upper ω₀_star hΓ_star
    ((fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓ_star).mpr hω_le)
  have hright_inv : ∀ W ∈ Icc ω₀_star ω₀_max, slowManifoldW p (P_inv W) = W := fun W hW ↦ by
    have hΓW := hΓ_ge W hW.1
    have hΔW := (fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓW).mpr hW.2
    have hP_pos := fastEndemicP_pos hα hμ hΛ hΓW hΔW (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hstat := fastWithinHostField_fastEndemicEquilibrium hα hμ hΛ hΓW hΔW
      (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [fastEndemicEquilibrium_def] at hstat
    rcases (slowManifold_eq_zero_iff hα.le hμ hδ _ (P_inv W) W).mp
      ((slowManifold_iff_fastWithinHostField_eq_zero p _ (P_inv W) W).mpr hstat) with
      ⟨hP0, _⟩ | ⟨_, hW_eq⟩
    · exact False.elim (hP_pos.ne' hP0)
    · exact hW_eq.symm
  have hleft_inv : ∀ P ∈ Ici P_tip, P_inv (slowManifoldW p P) = P := fun P hP ↦ by
    have hP_pos : 0 < P := hP_tip_pos.trans_le hP
    have hΓP : 0 < fastGamma p (slowManifoldW p P) := by
      rw [fastGamma_slowManifoldW hδ.ne' P]; positivity
    have hΔP := (fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓP).mpr
      (slowManifoldW_le_tip hα hμ hΛ.le hδ P)
    rcases (endemic_roots_exhaustive hα hμ hΓP
      (fastWithinHostField_slowManifoldW hα.le hμ hδ.ne' P) hP_pos.ne').2 with h1 | hm
    · have h1P := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fastEndemicEquilibrium_apply_one] at h1P
      exact h1P.symm
    · have hmP := congrFun hm 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fastEndemicEquilibrium_apply_one] at hmP
      have hP_eq_tip : P = P_tip := by
        refine le_antisymm ?_ hP; by_contra hgt; push Not at hgt
        have hmul := mul_lt_mul'' (hmP ▸ hgt) ((hmP ▸ hgt).trans_le (hle_roots _ hΓP hΔP))
          hP_tip_pos.le hP_tip_pos.le
        linarith [hprod_roots (slowManifoldW p P) hΓP hΔP, show P_tip * P_tip = P_tip ^ 2 by ring]
      have hΔ0 : fastDiscriminant p (slowManifoldW p P) = 0 := by
        rw [fastDiscriminant_eq_zero_iff hα hμ.le hΛ.le hΓP.le, hP_eq_tip,
          slowManifoldW_tip_value hα hμ hδ.ne', fastGamma_def]
        field_simp [hδ.ne']; nlinarith [sqrt_div_mul_sqrt_div_symm hμ hα]
      have hP_eq : fastEndemicP p (slowManifoldW p P) 1 =
          fastEndemicP p (slowManifoldW p P) (-1) := by
        rw [fastEndemicP_def, fastEndemicP_def, hΔ0, Real.sqrt_zero, mul_zero, mul_zero]
      exact hP_eq.trans hmP.symm
  have hanti_slow := strictAntiOn_slowManifoldW_Ici hα hμ hΛ hδ
  have hinit_map : slowManifoldW p P_init = ω₀_star := hright_inv ω₀_star ⟨le_rfl, hω_le⟩
  have hanti_inv : StrictAntiOn P_inv (Icc ω₀_star ω₀_max) := fun W₁ hW₁ W₂ hW₂ hlt ↦ by
    have hΓ₁ := hΓ_ge W₁ hW₁.1; have hΓ₂ := hΓ_ge W₂ hW₂.1
    have h1_mem := htip_le_upper W₁ hΓ₁
      ((fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓ₁).mpr hW₁.2)
    have h2_mem := htip_le_upper W₂ hΓ₂
      ((fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓ₂).mpr hW₂.2)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq' | hlt'
    · have h1 := hright_inv W₁ hW₁; rw [heq', hright_inv W₂ hW₂] at h1; exact hlt.ne h1.symm
    · have hs := hanti_slow h1_mem h2_mem hlt'
      rw [hright_inv W₁ hW₁, hright_inv W₂ hW₂] at hs; exact hlt.not_gt hs
  have hcont : ContinuousOn P_inv (Icc ω₀_star ω₀_max) := by
    rw [show P_inv = fun W ↦ (p.α * p.Λ + 1 * Real.sqrt (fastDiscriminant p W)) /
        (2 * fastGamma p W * p.α) from funext fun W ↦ fastEndemicP_def p W 1]
    have hcontΓ : Continuous (fastGamma p) := by
      rw [show fastGamma p = fun W ↦ p.γ + p.δ * W from funext (fastGamma_def p)]; fun_prop
    have hcontΔ : Continuous (fastDiscriminant p) := by
      rw [show fastDiscriminant p = fun W ↦ p.α ^ 2 * p.Λ ^ 2 - 4 * p.α * p.μ * fastGamma p W ^ 2
        from funext (fastDiscriminant_def p)]; fun_prop
    exact ContinuousOn.div ((continuous_const.add (continuous_const.mul hcontΔ.sqrt)).continuousOn)
      (((continuous_const.mul hcontΓ).mul continuous_const).continuousOn)
      fun W hW ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hΓ_ge W hW.1).ne') hα.ne'
  refine ⟨htip_le_init, fun W hW ↦ ⟨⟨htip_le_upper W (hΓ_ge W hW.1)
      ((fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ (hΓ_ge W hW.1)).mpr hW.2),
      hW.1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hanti_inv ⟨le_rfl, hω_le⟩ hW h).le⟩,
      hright_inv W hW⟩,
    fun P hP ↦ ⟨⟨hP.2.eq_or_lt.elim (fun h ↦ h ▸ hinit_map.ge) fun h ↦
        hinit_map ▸ (hanti_slow hP.1 htip_le_init h).le, slowManifoldW_le_tip hα hμ hΛ.le hδ P⟩,
      hleft_inv P hP.1⟩, hcont, hanti_inv⟩
/-- Specialization of `Cholera.slowManifoldW_upper_inverse` to `ω₀_star = 0`. -/
theorem slowManifoldW_upper_inverse_zero {p : WithinHostParams}
    (hα : 0 < p.α) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) (hγ : 0 < p.γ) (hδ : 0 < p.δ)
    (hthr : 2 * p.γ * Real.sqrt (p.μ / p.α) ≤ p.Λ) :
    let P_tip : ℝ := Real.sqrt (p.μ / p.α)
    let ω₀_max : ℝ := (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ)
    let P_init : ℝ := fastEndemicP p 0 1
    let P_inv : ℝ → ℝ := fun W ↦ fastEndemicP p W 1
    P_tip ≤ P_init ∧
    (∀ W ∈ Icc 0 ω₀_max, P_inv W ∈ Icc P_tip P_init ∧ slowManifoldW p (P_inv W) = W) ∧
    (∀ P ∈ Icc P_tip P_init,
      slowManifoldW p P ∈ Icc 0 ω₀_max ∧ P_inv (slowManifoldW p P) = P) ∧
    ContinuousOn P_inv (Icc 0 ω₀_max) ∧ StrictAntiOn P_inv (Icc 0 ω₀_max) := by
  have hΓ0 : 0 < fastGamma p 0 := by rw [fastGamma_def, mul_zero, add_zero]; exact hγ
  have hω0 : 0 ≤ (p.Λ * Real.sqrt (p.α / p.μ) - 2 * p.γ) / (2 * p.δ) := by
    rw [← fastDiscriminant_nonneg_iff_le_tip hα hμ hΛ hδ hΓ0,
      fastDiscriminant_nonneg_iff hα hμ.le hΛ.le hΓ0.le, fastGamma_def, mul_zero, add_zero]
    exact hthr
  exact slowManifoldW_upper_inverse hα hμ hΛ hδ hΓ0 hω0
/-- **Numerical simulation benchmark (`W = 0.9`)**: on `Cholera.choleraSimParams` at `W = 0.9`,
`2 Γ √(μ / α) < Λ` holds, with unstable lower equilibrium and locally asymptotically stable upper
equilibrium. -/
theorem choleraSimParams_fast_regime :
    0 < fastGamma choleraSimParams 0.9 ∧
    2 * fastGamma choleraSimParams 0.9 *
        Real.sqrt (choleraSimParams.μ / choleraSimParams.α) < choleraSimParams.Λ ∧
    0 < fastEndemicP choleraSimParams 0.9 (-1) ∧
    fastEndemicP choleraSimParams 0.9 (-1) < fastEndemicP choleraSimParams 0.9 1 ∧
    fastWithinHostField choleraSimParams 0.9
      (fastEndemicEquilibrium choleraSimParams 0.9 (-1)) = 0 ∧
    fastWithinHostField choleraSimParams 0.9 (fastEndemicEquilibrium choleraSimParams 0.9 1) = 0 ∧
    ¬ ODE.IsLyapunovStable (fastWithinHostField choleraSimParams 0.9)
        (fastEndemicEquilibrium choleraSimParams 0.9 (-1)) ∧
    ODE.IsLocallyAsymptoticallyStable (fastWithinHostField choleraSimParams 0.9)
      (fastEndemicEquilibrium choleraSimParams 0.9 1) := by
  have hp := choleraSimParams_isPos
  have hΓ : fastGamma choleraSimParams 0.9 = 0.77 := by
    rw [fastGamma_def, choleraSimParams_γ, choleraSimParams_δ]; norm_num
  have hΓ_pos : 0 < fastGamma choleraSimParams 0.9 := by rw [hΓ]; norm_num
  have hthr : 2 * fastGamma choleraSimParams 0.9 *
      Real.sqrt (choleraSimParams.μ / choleraSimParams.α) < choleraSimParams.Λ := by
    rw [hΓ, choleraSimParams_μ, choleraSimParams_α, choleraSimParams_Λ,
      ← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcl := fastEndemicEquilibrium_classification hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos hthr
  have hlow := fastEndemicEquilibrium_lower_det_neg_and_unstable hp.α_pos hp.μ_pos hp.Λ_pos
    hΓ_pos hthr
  have hhopf_cond : fastGamma choleraSimParams 0.9 ^ 2 /
      (choleraSimParams.α * choleraSimParams.Λ) < fastEndemicP choleraSimParams 0.9 1 := by
    rw [fastEndemicP_def, hΓ, choleraSimParams_α, choleraSimParams_Λ]
    have hsqrt_nn : 0 ≤ Real.sqrt (fastDiscriminant choleraSimParams 0.9) := Real.sqrt_nonneg _
    exact lt_of_lt_of_le (by norm_num : (0.77 : ℝ) ^ 2 / (1 * 1) < (1 * 1 + 0) / (2 * 0.77 * 1))
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have hsw := fastEndemicEquilibrium_upper_stability_switch hp.α_pos hp.μ_pos hp.Λ_pos hΓ_pos hthr
  exact ⟨hΓ_pos, hthr, hcl.1, hcl.2.1, hcl.2.2.2.2.1, hcl.2.2.2.1, hlow.2, (hsw.2.1 hhopf_cond).2⟩
/-- **Numerical simulation Hopf switch (`W = 1.6`)**: on `Cholera.choleraSimParams` at `W = 1.6`,
the upper equilibrium has positive Jacobian trace and loses Lyapunov stability. -/
theorem choleraSimParams_hopf_switch :
    2 * fastGamma choleraSimParams 1.6 *
        Real.sqrt (choleraSimParams.μ / choleraSimParams.α) < choleraSimParams.Λ ∧
    0 < (fastJacobian choleraSimParams 1.6 (fastEndemicEquilibrium choleraSimParams 1.6 1 0)
      (fastEndemicEquilibrium choleraSimParams 1.6 1 1)).trace ∧
    ¬ ODE.IsLyapunovStable (fastWithinHostField choleraSimParams 1.6)
      (fastEndemicEquilibrium choleraSimParams 1.6 1) := by
  have hp := choleraSimParams_isPos
  have hΓ : fastGamma choleraSimParams 1.6 = 0.98 := by
    rw [fastGamma_def, choleraSimParams_γ, choleraSimParams_δ]; norm_num
  have hΓ_pos : 0 < fastGamma choleraSimParams 1.6 := by rw [hΓ]; norm_num
  have hthr : 2 * fastGamma choleraSimParams 1.6 *
      Real.sqrt (choleraSimParams.μ / choleraSimParams.α) < choleraSimParams.Λ := by
    rw [hΓ, choleraSimParams_μ, choleraSimParams_α, choleraSimParams_Λ,
      ← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hΔ_eq : fastDiscriminant choleraSimParams 1.6 = 0.61584 := by
    rw [fastDiscriminant_def, hΓ, choleraSimParams_α, choleraSimParams_Λ, choleraSimParams_μ]
    norm_num
  have hsqrt_lt : Real.sqrt (fastDiscriminant choleraSimParams 1.6) < 0.8 := by
    rw [hΔ_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt : fastEndemicP choleraSimParams 1.6 1 <
      fastGamma choleraSimParams 1.6 ^ 2 / (choleraSimParams.α * choleraSimParams.Λ) := by
    rw [fastEndemicP_def, hΓ, choleraSimParams_α, choleraSimParams_Λ,
      show (2 * 0.98 * 1 : ℝ) = 1.96 by norm_num]
    have hup : (1 * 1 + 1 * Real.sqrt (fastDiscriminant choleraSimParams 1.6)) / 1.96 <
        (1 + 0.8) / 1.96 := div_lt_div_of_pos_right (by linarith) (by norm_num)
    exact hup.trans (by norm_num)
  have hsw := (fastEndemicEquilibrium_upper_stability_switch hp.α_pos hp.μ_pos hp.Λ_pos
    hΓ_pos hthr).2.2 hgt
  exact ⟨hthr, hsw.1, hsw.2.2⟩

end

end Papers.arxiv_2105_12675.Cholera

end
