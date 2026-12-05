module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.DivSqrtFma
public import PaperLib.NumericalAnalysis.FloatingPoint.MixedPrecision
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctly Rounded Newton Step for the Reciprocal Square Root (`arXiv:2112.14321v1`)

Formalization of Sections 1 and 2 (through Subsection 2.1) of Carlos F. Borges,
*A Correctly Rounded Newton Step for the Reciprocal Square Root* (`arXiv:2112.14321v1`):

- **Naive algorithm** (`rsqrtNaive`, `flRsqrtNaive`, Algorithm 1): reciprocal followed by square
  root, together with the relative error $\nu$ satisfying $\sqrt{1/x} = y(1 + \nu)$ and
  $|\nu| < \frac{3}{2}\mathbf{u} + O(\mathbf{u}^2)$ under both IEEE-754 round-to-nearest-even
  (`rnBinade p`) and the standard relative-error model.
- **Exact algebraic and asymptotic identities**: Equations (2.3)–(2.7), expressing
  $x y^2 = (1 + \nu)^{-2}$, $\nu = \bar{\nu} + \nu^2 \frac{3 + 2\nu}{2(1+\nu)^2}$ where
  $\bar{\nu} = \frac{1 - x y^2}{2}$, the Newton iteration $y - f(y)/f'(y) = y + y\bar{\nu}$ for
  $f(y) = x - y^{-2}$, the residual decomposition $\bar{\nu} = \frac{1}{2}(1 - x r - x(y^2 - r))$,
  and $\sqrt{1/x} = y + y\bar{\nu} + O(y\nu^2)$.
- **FMA Newton step** (`rsqrtNewton`, Algorithm 2): using Markstein's exact FMA division and
  square-root residual theorems (`FloatingPoint.isBinaryFloat_half_one_sub_mul_rnDiv`,
  `FloatingPoint.isBinaryFloat_sq_rnSqrt_sub`), both $\sigma = (1 - x r)/2$ and $\tau = y^2 - r$
  are exact in $\mathbb{F}_p$, so $\hat{\bar{\nu}} = \mathrm{rn}_p(\bar{\nu})$ is **correctly
  rounded** (`rsqrtNewton_nubar_eq`), giving relative error $\le \mathbf{u} + O(\mathbf{u}^2)$
  (Equation (2.8)).

## Main declarations

- `Papers.arxiv_2112_14321.rsqrtNaive`, `Papers.arxiv_2112_14321.flRsqrtNaive`,
  `Papers.arxiv_2112_14321.invSqrtRelErr`, `Papers.arxiv_2112_14321.newtonCorrection`,
  `Papers.arxiv_2112_14321.rsqrtNewtonApprox`, `Papers.arxiv_2112_14321.newtonObjective`,
  `Papers.arxiv_2112_14321.rsqrtNewton`.
- `Papers.arxiv_2112_14321.sqrt_inv_eq_mul_one_add_invSqrtRelErr`,
  `Papers.arxiv_2112_14321.mul_sq_eq_inv_one_add_sq`,
  `Papers.arxiv_2112_14321.nu_eq_newtonCorrection_add`,
  `Papers.arxiv_2112_14321.sqrt_inv_eq_newtonApprox_add`,
  `Papers.arxiv_2112_14321.abs_rsqrtNewtonApprox_sub_sqrt_inv_le`,
  `Papers.arxiv_2112_14321.isBigO_rsqrtNewtonApprox_sub_sqrt_inv`,
  `Papers.arxiv_2112_14321.newton_step_newtonObjective_eq`,
  `Papers.arxiv_2112_14321.newtonCorrection_eq_half_sub_residual`.
- `Papers.arxiv_2112_14321.rsqrtNaive_pos`,
  `Papers.arxiv_2112_14321.abs_invSqrtRelErr_rsqrtNaive_lt`,
  `Papers.arxiv_2112_14321.invSqrtRelErr_rsqrtNaive_excess_le`,
  `Papers.arxiv_2112_14321.abs_invSqrtRelErr_flRsqrtNaive_le`,
  `Papers.arxiv_2112_14321.isBigO_invSqrtRelErr_flRsqrtNaive_excess`.
- `Papers.arxiv_2112_14321.flFma_newtonStep_relErr_eq`,
  `Papers.arxiv_2112_14321.abs_flFma_newtonStep_relErr_le`,
  `Papers.arxiv_2112_14321.isBigO_flFma_newtonStep_excess`.
- `Papers.arxiv_2112_14321.rsqrtNewton_sigma_eq`,
  `Papers.arxiv_2112_14321.rsqrtNewton_tau_eq`,
  `Papers.arxiv_2112_14321.rsqrtNewton_nubar_eq`,
  `Papers.arxiv_2112_14321.abs_rsqrtNewton_nubar_sub_le`,
  `Papers.arxiv_2112_14321.abs_rsqrtNewton_sub_sqrt_inv_rel_le`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`):
  - Section 1 (`line 64`): `FloatingPoint.IsBinaryFloat`, `FloatingPoint.rnBinade`,
    `FloatingPoint.binadeUlp`, `FloatingPoint.unitRoundoff`.
  - Algorithm 1 (`lines 70–79`): `rsqrtNaive`, `flRsqrtNaive`.
  - Equations `\ref{recip1}`–`\ref{bigone}` (`lines 82–111`, Equations (2.1)–(2.5)):
    `invSqrtRelErr`, `sqrt_inv_eq_mul_one_add_invSqrtRelErr`, `abs_invSqrtRelErr_rsqrtNaive_lt`,
    `invSqrtRelErr_rsqrtNaive_excess_le`, `abs_invSqrtRelErr_flRsqrtNaive_le`,
    `isBigO_invSqrtRelErr_flRsqrtNaive_excess`, `mul_sq_eq_inv_one_add_sq`,
    `nu_eq_newtonCorrection_add`, `sqrt_inv_eq_newtonApprox_add`,
    `abs_rsqrtNewtonApprox_sub_sqrt_inv_le`, `isBigO_rsqrtNewtonApprox_sub_sqrt_inv`.
  - Equations `\ref{nu}`–`\ref{goodbound}` (`lines 113–155`, Equations (2.6)–(2.8)):
    `newtonCorrection`, `rsqrtNewtonApprox`, `newtonObjective`,
    `newton_step_newtonObjective_eq`, `newtonCorrection_eq_half_sub_residual`,
    `flFma_newtonStep_relErr_eq`, `abs_flFma_newtonStep_relErr_le`,
    `isBigO_flFma_newtonStep_excess`.
  - Algorithm 2 (`lines 159–172`) & Subsection 2.1 (`line 176`):
    `rsqrtNewton`, `rsqrtNewton_sigma_eq`, `rsqrtNewton_tau_eq`, `rsqrtNewton_nubar_eq`,
    `abs_rsqrtNewton_nubar_sub_le`, `abs_rsqrtNewton_sub_sqrt_inv_rel_le`.

## Formalization notes

- Section 2 (`line 151`): Eq. (2.8) (`\ref{goodbound}`) alone does not imply faithfulness;
  `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtNewton` (`NewtonFaithful.lean`) establishes
  faithfulness directly via pre-rounding half-ULP proximity (`Errata.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2112_14321

open Filter Topology FloatingPoint

/-! ### Definitions: Algorithms 1 and 2 and Newton step quantities -/

section Defs

/-- IEEE-754 precision-$p$ round-to-nearest-even naive reciprocal square root computed by
`r = rnDiv p 1 x`, `y = rnSqrt p r`. -/
noncomputable def rsqrtNaive (p : ℕ) (x : ℝ) : ℝ :=
  rnSqrt p (rnDiv p 1 x)

/-- Definitional expansion of `rsqrtNaive`. -/
theorem rsqrtNaive_def (p : ℕ) (x : ℝ) :
    rsqrtNaive p x = rnSqrt p (rnDiv p 1 x) := by rfl

/-- Standard relative-error model of the naive reciprocal square root with division rounding error
`δr` and square-root rounding error `δy`. -/
noncomputable def flRsqrtNaive (x δr δy : ℝ) : ℝ :=
  flSqrt ((1 / x) * (1 + δr)) δy

/-- Definitional expansion of `flRsqrtNaive`. -/
theorem flRsqrtNaive_def (x δr δy : ℝ) :
    flRsqrtNaive x δr δy = flSqrt ((1 / x) * (1 + δr)) δy := by rfl

/-- Relative error $\nu$ defined by $\sqrt{1/x} = y(1 + \nu)$, i.e.,
$\nu = \sqrt{1/x} / y - 1$. -/
noncomputable def invSqrtRelErr (x y : ℝ) : ℝ :=
  Real.sqrt (1 / x) / y - 1

/-- Definitional expansion of `invSqrtRelErr`. -/
theorem invSqrtRelErr_def (x y : ℝ) :
    invSqrtRelErr x y = Real.sqrt (1 / x) / y - 1 := by rfl

/-- Exact Newton step relative correction $\bar{\nu} = (1 - x y^2) / 2$. -/
noncomputable def newtonCorrection (x y : ℝ) : ℝ :=
  (1 - x * y ^ 2) / 2

/-- Definitional expansion of `newtonCorrection`. -/
theorem newtonCorrection_def (x y : ℝ) :
    newtonCorrection x y = (1 - x * y ^ 2) / 2 := by rfl

/-- Exact unrounded Newton-compensated approximation $y_C = y + y \bar{\nu}$. -/
noncomputable def rsqrtNewtonApprox (x y : ℝ) : ℝ :=
  y + y * newtonCorrection x y

/-- Definitional expansion of `rsqrtNewtonApprox`. -/
theorem rsqrtNewtonApprox_def (x y : ℝ) :
    rsqrtNewtonApprox x y = y + y * newtonCorrection x y := by rfl

/-- Objective function $f(y) = x - y^{-2}$ whose root is $y = \sqrt{1/x}$. -/
noncomputable def newtonObjective (x y : ℝ) : ℝ :=
  x - 1 / y ^ 2

/-- Definitional expansion of `newtonObjective`. -/
theorem newtonObjective_def (x y : ℝ) :
    newtonObjective x y = x - 1 / y ^ 2 := by rfl

/-- IEEE-754 precision-$p$ round-to-nearest-even FMA-compensated reciprocal square root using
Markstein's exact residuals $\sigma = (1 - x r)/2$ and $\tau = y^2 - r$. -/
noncomputable def rsqrtNewton (p : ℕ) (x : ℝ) : ℝ :=
  let r := rnDiv p 1 x
  let y := rnSqrt p r
  let mxhalf := rnBinade p (-0.5 * x)
  let sigma := fma p mxhalf r 0.5
  let tau := fma p y y (-r)
  let nubar := fma p mxhalf tau sigma
  fma p y nubar y

/-- Definitional expansion of `rsqrtNewton`. -/
theorem rsqrtNewton_def (p : ℕ) (x : ℝ) :
    rsqrtNewton p x =
      let r := rnDiv p 1 x
      let y := rnSqrt p r
      let mxhalf := rnBinade p (-0.5 * x)
      let sigma := fma p mxhalf r 0.5
      let tau := fma p y y (-r)
      let nubar := fma p mxhalf tau sigma
      fma p y nubar y := by rfl

end Defs

/-! ### Exact algebraic identities -/

section AlgebraicIdentities

/-- Multiplicative relative-error identity: for `y ≠ 0`, `√(1 / x) = y * (1 + invSqrtRelErr x y)`.
-/
theorem sqrt_inv_eq_mul_one_add_invSqrtRelErr (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Real.sqrt (1 / x) = y * (1 + invSqrtRelErr x y) := by
  rw [invSqrtRelErr_def]
  field_simp [hy]
  ring

/-- Squared residual identity: if `0 < x`, `1 + ν ≠ 0`, and `√(1 / x) = y * (1 + ν)`, then
`x * y ^ 2 = 1 / (1 + ν) ^ 2`. -/
theorem mul_sq_eq_inv_one_add_sq {x y ν : ℝ} (hx : 0 < x) (h1ν : 1 + ν ≠ 0)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    x * y ^ 2 = 1 / (1 + ν) ^ 2 := by
  have hsq : (Real.sqrt (1 / x)) ^ 2 = (y * (1 + ν)) ^ 2 := by rw [h]
  rw [Real.sq_sqrt (one_div_nonneg.mpr hx.le), mul_pow] at hsq
  have hsq' : 1 = x * y ^ 2 * (1 + ν) ^ 2 := by
    field_simp [hx.ne'] at hsq
    linarith
  field_simp [h1ν]
  linarith

/-- Exact Newton correction identity: if `0 < x`, `1 + ν ≠ 0`, and `√(1 / x) = y * (1 + ν)`, then
`ν = newtonCorrection x y + ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2)`. -/
theorem nu_eq_newtonCorrection_add {x y ν : ℝ} (hx : 0 < x) (h1ν : 1 + ν ≠ 0)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    ν = newtonCorrection x y + ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2) := by
  have hxy2 := mul_sq_eq_inv_one_add_sq hx h1ν h
  rw [newtonCorrection_def, hxy2]
  field_simp [h1ν]
  ring

/-- Exact residual of the unrounded Newton step:
`√(1 / x) = rsqrtNewtonApprox x y + y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2))`. -/
theorem sqrt_inv_eq_newtonApprox_add {x y ν : ℝ} (hx : 0 < x) (h1ν : 1 + ν ≠ 0)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    Real.sqrt (1 / x) =
      rsqrtNewtonApprox x y + y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
  have hnu := nu_eq_newtonCorrection_add hx h1ν h
  rw [h, rsqrtNewtonApprox_def]
  linear_combination y * hnu

/-- Newton iteration identification: for `y ≠ 0`, one exact Newton step `y - f(y) / f'(y)` on
`f(y) = x - 1 / y ^ 2` (with `f'(y) = 2 / y ^ 3`) equals
`rsqrtNewtonApprox x y = y + y * newtonCorrection x y`. -/
theorem newton_step_newtonObjective_eq (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    y - newtonObjective x y / (2 / y ^ 3) = rsqrtNewtonApprox x y := by
  rw [newtonObjective_def, rsqrtNewtonApprox_def, newtonCorrection_def]
  field_simp [hy]
  ring

/-- Residual decomposition: for any `r : ℝ`,
`newtonCorrection x y = (1 - x * r - x * (y ^ 2 - r)) / 2`. -/
theorem newtonCorrection_eq_half_sub_residual (x y r : ℝ) :
    newtonCorrection x y = (1 - x * r - x * (y ^ 2 - r)) / 2 := by
  rw [newtonCorrection_def]
  ring

private lemma three_add_two_mul_div_le_four {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    (3 + 2 * ν) / (2 * (1 + ν) ^ 2) ≤ 4 := by
  have h1 : 0 ≤ 2 * ν + 1 := by linarith [(abs_le.mp hν).1]
  have h2 : 0 ≤ 4 * ν + 5 := by linarith [(abs_le.mp hν).1]
  have h1ν : 1 / 2 ≤ 1 + ν := by linarith [(abs_le.mp hν).1]
  rw [div_le_iff₀ (by positivity)]
  have hpoly : 4 * (2 * (1 + ν) ^ 2) - (3 + 2 * ν) = (2 * ν + 1) * (4 * ν + 5) := by ring
  nlinarith

/-- Explicit quadratic bound for the unrounded Newton step: whenever `0 < x`,
`√(1 / x) = y * (1 + ν)`, and `|ν| ≤ 1 / 2`, we have
`|rsqrtNewtonApprox x y - √(1 / x)| ≤ 4 * |y| * ν ^ 2`. -/
theorem abs_rsqrtNewtonApprox_sub_sqrt_inv_le {x y ν : ℝ} (hx : 0 < x)
    (hν : |ν| ≤ 1 / 2) (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    |rsqrtNewtonApprox x y - Real.sqrt (1 / x)| ≤ 4 * |y| * ν ^ 2 := by
  have h1ν : 1 / 2 ≤ 1 + ν := by linarith [(abs_le.mp hν).1]
  have hex := sqrt_inv_eq_newtonApprox_add hx (by linarith) h
  have hdiff : rsqrtNewtonApprox x y - Real.sqrt (1 / x) =
      -(y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2))) := by linarith
  rw [hdiff, abs_neg, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ν),
    abs_of_nonneg (show 0 ≤ 3 + 2 * ν by linarith [(abs_le.mp hν).1]),
    abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
  calc |y| * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2))
      = |y| * (ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) := by ring
    _ ≤ |y| * (ν ^ 2 * 4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (three_add_two_mul_div_le_four hν) (sq_nonneg ν))
          (abs_nonneg y)
    _ = 4 * |y| * ν ^ 2 := by ring

/-- Asymptotic quadratic residual: for fixed `y`, as `ν → 0`, the residual of `y + y * ν̄` around
`y * (1 + ν)` is `O(y * ν ^ 2)`. -/
theorem isBigO_rsqrtNewtonApprox_sub_sqrt_inv (y : ℝ) :
    (fun ν : ℝ ↦ y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2)))
      =O[𝓝 (0 : ℝ)] fun ν : ℝ ↦ y * ν ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  have hmem : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  filter_upwards [hmem] with ν hν
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hν
  have hle := hν.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg ν),
    abs_of_nonneg (show 0 ≤ 3 + 2 * ν by linarith [(abs_le.mp hle).1]),
    abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg ν)]
  calc |y| * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2))
      = |y| * (ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) := by ring
    _ ≤ |y| * (ν ^ 2 * 4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (three_add_two_mul_div_le_four hle) (sq_nonneg ν))
          (abs_nonneg y)
    _ = 4 * (|y| * ν ^ 2) := by ring

end AlgebraicIdentities

/-! ### Error analysis of naive rsqrt (Algorithm 1, Equation (2.2)) -/

section NaiveAnalysis

/-- `rsqrtNaive p x` belongs to `IsBinaryFloat p` for all `1 ≤ p`. -/
theorem isBinaryFloat_rsqrtNaive {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (rsqrtNaive p x) := by
  rw [rsqrtNaive_def]
  exact isBinaryFloat_rnSqrt hp (rnDiv p 1 x)

/-- `rsqrtNaive p x` is strictly positive whenever `1 ≤ p` and `0 < x`. -/
theorem rsqrtNaive_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    0 < rsqrtNaive p x := by
  rw [rsqrtNaive_def]
  exact rnSqrt_pos hp (rnDiv_pos hp one_pos hx)

/-- Scaling equivariance for `rsqrtNaive` under `4 ^ k` (`k : ℤ`) when `0 < x`. -/
theorem rsqrtNaive_mul_four_zpow (p : ℕ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    rsqrtNaive p (x * (4 : ℝ) ^ k) = rsqrtNaive p x * (2 : ℝ) ^ (-k) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hinv : 1 / (x * (4 : ℝ) ^ k) = (1 / x) * (2 : ℝ) ^ (-2 * k) := by
    rw [← h4neg, zpow_neg]
    field_simp [hx.ne', h4pos.ne']
  rw [rsqrtNaive_def, rsqrtNaive_def, rnDiv_def, rnDiv_def, hinv, rnBinade_mul_zpow_two, ← h4neg]
  exact rnSqrt_mul_four_zpow p (by
    have hpos1x : 0 < 1 / x := one_div_pos.mpr hx
    rw [rnBinade_def, ite_eq_right hpos1x.ne']
    have hu := binadeUlp_pos p hpos1x.ne'
    have hfl : (0 : ℤ) ≤ roundEven ((1 / x) / binadeUlp p (1 / x)) := by
      simpa only [roundEven_zero] using roundEven_mono (div_nonneg hpos1x.le hu.le)
    exact mul_nonneg (by exact_mod_cast hfl) hu.le) (-k)

private lemma rnBinade_ratio_bounds {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) :
    z / (1 + unitRoundoff p) ≤ rnBinade p z ∧ rnBinade p z ≤ z * (1 + unitRoundoff p) := by
  have hd := abs_rnBinade_sub_le_damped_unitRoundoff_mul hp z
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  rw [abs_of_pos hz, abs_le] at hd
  have h1u : 0 < 1 + unitRoundoff p := by positivity
  refine ⟨?_, ?_⟩
  · have hlo : z - (unitRoundoff p / (1 + unitRoundoff p)) * z ≤ rnBinade p z := by linarith [hd.1]
    have heq : z - (unitRoundoff p / (1 + unitRoundoff p)) * z = z / (1 + unitRoundoff p) := by
      field_simp [h1u.ne']; ring
    linarith [heq]
  · have hhi : rnBinade p z ≤ z + (unitRoundoff p / (1 + unitRoundoff p)) * z := by linarith [hd.2]
    have hle : unitRoundoff p / (1 + unitRoundoff p) ≤ unitRoundoff p := by
      rw [div_le_iff₀ h1u]; nlinarith
    have hmul : (unitRoundoff p / (1 + unitRoundoff p)) * z ≤ unitRoundoff p * z :=
      mul_le_mul_of_nonneg_right hle hz.le
    linarith

/-- Two-sided relative error bounds for IEEE-754 `rsqrtNaive p x` (`1 ≤ p`, `0 < x`). -/
theorem invSqrtRelErr_rsqrtNaive_bounds {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    -(3 / 2 * unitRoundoff p) < invSqrtRelErr x (rsqrtNaive p x) ∧
      invSqrtRelErr x (rsqrtNaive p x) < 3 / 2 * unitRoundoff p + (unitRoundoff p) ^ 2 := by
  set u : ℝ := unitRoundoff p
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 2 := unitRoundoff_le_half hp
  have h1u_pos : 0 < 1 + u := by positivity
  set r : ℝ := rnDiv p 1 x
  set y : ℝ := rsqrtNaive p x
  have hr_pos : 0 < r := rnDiv_pos hp one_pos hx
  have hy_pos : 0 < y := rsqrtNaive_pos hp hx
  have hr_bounds := rnBinade_ratio_bounds hp (one_div_pos.mpr hx)
  rw [← rnDiv_def] at hr_bounds
  have hy_bounds := rnBinade_ratio_bounds hp (Real.sqrt_pos.mpr hr_pos)
  rw [← rnSqrt_def, ← rsqrtNaive_def] at hy_bounds
  set s : ℝ := Real.sqrt (1 / x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have hsqr_lo : s / Real.sqrt (1 + u) ≤ Real.sqrt r := by
    rw [← Real.sqrt_div (one_div_nonneg.mpr hx.le)]
    exact Real.sqrt_le_sqrt hr_bounds.1
  have hsqr_hi : Real.sqrt r ≤ s * Real.sqrt (1 + u) := by
    rw [← Real.sqrt_mul (one_div_nonneg.mpr hx.le)]
    exact Real.sqrt_le_sqrt hr_bounds.2
  have hratio_lo : 1 / ((1 + u) * Real.sqrt (1 + u)) ≤ y / s := by
    rw [le_div_iff₀ hs_pos]
    calc 1 / ((1 + u) * Real.sqrt (1 + u)) * s = (s / Real.sqrt (1 + u)) / (1 + u) := by field_simp
      _ ≤ Real.sqrt r / (1 + u) := div_le_div_of_nonneg_right hsqr_lo h1u_pos.le
      _ ≤ y := hy_bounds.1
  have hratio_hi : y / s ≤ (1 + u) * Real.sqrt (1 + u) := by
    rw [div_le_iff₀ hs_pos]
    calc y ≤ Real.sqrt r * (1 + u) := hy_bounds.2
      _ ≤ (s * Real.sqrt (1 + u)) * (1 + u) := mul_le_mul_of_nonneg_right hsqr_hi h1u_pos.le
      _ = (1 + u) * Real.sqrt (1 + u) * s := by ring
  have hs_div_y : s / y = (y / s)⁻¹ := by field_simp [hy_pos.ne', hs_pos.ne']
  have hinv_lo : 1 / ((1 + u) * Real.sqrt (1 + u)) ≤ s / y := by
    rw [hs_div_y, one_div]
    exact (inv_le_inv₀ (mul_pos h1u_pos (Real.sqrt_pos.mpr h1u_pos))
      (div_pos hy_pos hs_pos)).mpr hratio_hi
  have hinv_hi : s / y ≤ (1 + u) * Real.sqrt (1 + u) := by
    rw [hs_div_y]
    have hpos_l : 0 < 1 / ((1 + u) * Real.sqrt (1 + u)) := by positivity
    simpa only [one_div, inv_inv] using (inv_le_inv₀ (div_pos hy_pos hs_pos) hpos_l).mpr hratio_lo
  have hsqrt_sq : (Real.sqrt (1 + u)) ^ 2 = 1 + u := Real.sq_sqrt h1u_pos.le
  have hup_strict : (1 + u) * Real.sqrt (1 + u) < 1 + 3 / 2 * u + u ^ 2 := by
    have hsq_lt : ((1 + u) * Real.sqrt (1 + u)) ^ 2 < (1 + 3 / 2 * u + u ^ 2) ^ 2 := by
      rw [mul_pow, hsqrt_sq]
      have hdiff : (1 + 3 / 2 * u + u ^ 2) ^ 2 - (1 + u) ^ 2 * (1 + u) =
          5 / 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by ring
      have hpos : 0 < 5 / 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by positivity
      linarith
    nlinarith [sq_nonneg ((1 + 3 / 2 * u + u ^ 2) - (1 + u) * Real.sqrt (1 + u))]
  have hlo_strict : 1 - 3 / 2 * u < 1 / ((1 + u) * Real.sqrt (1 + u)) := by
    have hprod_lt : (1 - 3 / 2 * u) * ((1 + u) * Real.sqrt (1 + u)) < 1 := by
      have hsq_lt : ((1 - 3 / 2 * u) * ((1 + u) * Real.sqrt (1 + u))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_sq]
        have hdiff : 1 - (1 - 3 / 2 * u) ^ 2 * ((1 + u) ^ 2 * (1 + u)) =
            u ^ 2 * (15 / 4 + 5 / 4 * u - 15 / 4 * u ^ 2 - 9 / 4 * u ^ 3) := by ring
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have hpoly : 0 < 15 / 4 + 5 / 4 * u - 15 / 4 * u ^ 2 - 9 / 4 * u ^ 3 := by
          nlinarith [sq_nonneg u]
        have hpos : 0 < u ^ 2 * (15 / 4 + 5 / 4 * u - 15 / 4 * u ^ 2 - 9 / 4 * u ^ 3) :=
          mul_pos (sq_pos_of_pos hu_pos) hpoly
        nlinarith
      nlinarith [sq_nonneg (1 - (1 - 3 / 2 * u) * ((1 + u) * Real.sqrt (1 + u)))]
    exact (lt_div_iff₀ (mul_pos h1u_pos (Real.sqrt_pos.mpr h1u_pos))).mpr hprod_lt
  rw [invSqrtRelErr_def]
  exact ⟨by linarith, by linarith⟩

/-- Naive reciprocal square root relative-error bound under IEEE-754 round-to-nearest-even:
for every precision `p ≥ 1` and every `x > 0`, the relative error
`ν = invSqrtRelErr x (rsqrtNaive p x)` satisfies
`|ν| < (3 / 2) * unitRoundoff p + (unitRoundoff p) ^ 2`. -/
theorem abs_invSqrtRelErr_rsqrtNaive_lt {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    |invSqrtRelErr x (rsqrtNaive p x)| < 3 / 2 * unitRoundoff p + (unitRoundoff p) ^ 2 := by
  have hb := invSqrtRelErr_rsqrtNaive_bounds hp hx
  have hu2 : 0 ≤ (unitRoundoff p) ^ 2 := sq_nonneg _
  rw [abs_lt]
  exact ⟨by linarith [hb.1], hb.2⟩

/-- Excess relative-error bound over `(3 / 2) * unitRoundoff p` for IEEE-754 `rsqrtNaive`:
for all `1 ≤ p` and `0 < x`,
`|invSqrtRelErr x (rsqrtNaive p x)| - (3 / 2) * unitRoundoff p ≤ (unitRoundoff p) ^ 2`. -/
theorem invSqrtRelErr_rsqrtNaive_excess_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    |invSqrtRelErr x (rsqrtNaive p x)| - 3 / 2 * unitRoundoff p ≤ (unitRoundoff p) ^ 2 := by
  linarith [abs_invSqrtRelErr_rsqrtNaive_lt hp hx]

/-- Standard relative-error model bound for naive reciprocal square root: if `0 < x`,
`0 ≤ u ≤ 1 / 4`, `|δr| ≤ u`, and `|δy| ≤ u`, then
`|invSqrtRelErr x (flRsqrtNaive x δr δy)| ≤ 3 / 2 * u + 4 * u ^ 2`. -/
theorem abs_invSqrtRelErr_flRsqrtNaive_le {x δr δy u : ℝ} (hx : 0 < x)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hδr : |δr| ≤ u) (hδy : |δy| ≤ u) :
    |invSqrtRelErr x (flRsqrtNaive x δr δy)| ≤ 3 / 2 * u + 4 * u ^ 2 := by
  have hδr_b := abs_le.mp hδr
  have hδy_b := abs_le.mp hδy
  have h1r_pos : 0 < 1 + δr := by linarith
  have h1y_pos : 0 < 1 + δy := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hy_eq : flRsqrtNaive x δr δy =
      Real.sqrt (1 / x) * (Real.sqrt (1 + δr) * (1 + δy)) := by
    rw [flRsqrtNaive_def, flSqrt_def, Real.sqrt_mul (one_div_nonneg.mpr hx.le)]; ring
  have hs_pos : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have hinv_eq : 1 + invSqrtRelErr x (flRsqrtNaive x δr δy) =
      1 / (Real.sqrt (1 + δr) * (1 + δy)) := by
    rw [invSqrtRelErr_def, hy_eq]
    have hsq_pos : 0 < Real.sqrt (1 + δr) := Real.sqrt_pos.mpr h1r_pos
    field_simp [hs_pos.ne', hsq_pos.ne', h1y_pos.ne']; ring
  have hlo : 1 - (3 / 2 * u + 4 * u ^ 2) ≤ 1 / (Real.sqrt (1 + δr) * (1 + δy)) := by
    have hprod_le : Real.sqrt (1 + δr) * (1 + δy) ≤ Real.sqrt (1 + u) * (1 + u) :=
      mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by linarith) h1y_pos.le (by positivity)
    by_cases hneg : 1 - (3 / 2 * u + 4 * u ^ 2) ≤ 0
    · exact le_trans hneg (by positivity)
    · have hnn : 0 ≤ 1 - (3 / 2 * u + 4 * u ^ 2) := (not_le.mp hneg).le
      rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr h1r_pos) h1y_pos)]
      have hsqrt_le : Real.sqrt (1 + u) ≤ 1 + u / 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg u]
      have hprod_bound : Real.sqrt (1 + u) * (1 + u) ≤ 1 + 3 / 2 * u + 1 / 2 * u ^ 2 := by
        calc Real.sqrt (1 + u) * (1 + u) ≤ (1 + u / 2) * (1 + u) :=
              mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
          _ = 1 + 3 / 2 * u + 1 / 2 * u ^ 2 := by ring
      have hpoly : 1 - (1 - (3 / 2 * u + 4 * u ^ 2)) * (1 + 3 / 2 * u + 1 / 2 * u ^ 2) =
          u ^ 2 * (23 / 4 + 27 / 4 * u + 2 * u ^ 2) := by ring
      have hpoly_nn : 0 ≤ u ^ 2 * (23 / 4 + 27 / 4 * u + 2 * u ^ 2) := by positivity
      calc (1 - (3 / 2 * u + 4 * u ^ 2)) * (Real.sqrt (1 + δr) * (1 + δy))
          ≤ (1 - (3 / 2 * u + 4 * u ^ 2)) * (Real.sqrt (1 + u) * (1 + u)) :=
            mul_le_mul_of_nonneg_left hprod_le hnn
        _ ≤ (1 - (3 / 2 * u + 4 * u ^ 2)) * (1 + 3 / 2 * u + 1 / 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_bound hnn
        _ ≤ 1 := by linarith
  have hhi : 1 / (Real.sqrt (1 + δr) * (1 + δy)) ≤ 1 + 3 / 2 * u + 4 * u ^ 2 := by
    have hprod_ge : Real.sqrt (1 - u) * (1 - u) ≤ Real.sqrt (1 + δr) * (1 + δy) :=
      mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by linarith) h1u_pos.le (by positivity)
    rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr h1r_pos) h1y_pos)]
    have hsqrt_ge : 1 - u / 2 - u ^ 2 / 2 ≤ Real.sqrt (1 - u) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (1 - u) - (1 - u / 2 - u ^ 2 / 2) ^ 2 =
          u ^ 2 * (3 / 4 - 1 / 2 * u - 1 / 4 * u ^ 2) := by ring
      have hpos : 0 ≤ 3 / 4 - 1 / 2 * u - 1 / 4 * u ^ 2 := by nlinarith
      linarith [mul_nonneg (sq_nonneg u) hpos]
    have hprod_bound : 1 - 3 / 2 * u + 1 / 2 * u ^ 3 ≤ Real.sqrt (1 - u) * (1 - u) := by
      calc 1 - 3 / 2 * u + 1 / 2 * u ^ 3 = (1 - u / 2 - u ^ 2 / 2) * (1 - u) := by ring
        _ ≤ Real.sqrt (1 - u) * (1 - u) := mul_le_mul_of_nonneg_right hsqrt_ge h1u_pos.le
    have hpoly : (1 + 3 / 2 * u + 4 * u ^ 2) * (1 - 3 / 2 * u + 1 / 2 * u ^ 3) - 1 =
        u ^ 2 * (7 / 4 - 11 / 2 * u + 3 / 4 * u ^ 2 + 2 * u ^ 3) := by ring
    have hlin : 0 ≤ 7 / 4 - 11 / 2 * u + 3 / 4 * u ^ 2 + 2 * u ^ 3 := by
      have h34 : 0 ≤ 3 / 4 * u ^ 2 + 2 * u ^ 3 := by positivity
      linarith
    have hpoly_nn : 0 ≤ u ^ 2 * (7 / 4 - 11 / 2 * u + 3 / 4 * u ^ 2 + 2 * u ^ 3) :=
      mul_nonneg (sq_nonneg u) hlin
    calc 1 ≤ (1 + 3 / 2 * u + 4 * u ^ 2) * (1 - 3 / 2 * u + 1 / 2 * u ^ 3) := by linarith
      _ ≤ (1 + 3 / 2 * u + 4 * u ^ 2) * (Real.sqrt (1 - u) * (1 - u)) :=
          mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ ≤ (1 + 3 / 2 * u + 4 * u ^ 2) * (Real.sqrt (1 + δr) * (1 + δy)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic $O(u ^ 2)$ bound for the standard relative-error model of naive reciprocal square
root: whenever `0 < x`, `|δr u| ≤ u`, and `|δy u| ≤ u` for all `0 ≤ u`, the excess of
`|invSqrtRelErr x (flRsqrtNaive x (δr u) (δy u))|` above `(3 / 2) * u` is
`=O[𝓝[≥] 0] (fun u ↦ u ^ 2)`. -/
theorem isBigO_invSqrtRelErr_flRsqrtNaive_excess {x : ℝ} (hx : 0 < x)
    (δr δy : ℝ → ℝ) (hδr : ∀ u, 0 ≤ u → |δr u| ≤ u) (hδy : ∀ u, 0 ≤ u → |δy u| ≤ u) :
    (fun u : ℝ ↦ max 0 (|invSqrtRelErr x (flRsqrtNaive x (δr u) (δy u))| - 3 / 2 * u))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  have hmem : Set.Icc (0 : ℝ) (1 / 4) ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (1 / 4), isOpen_Iio, by norm_num, fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
  filter_upwards [hmem] with u hu
  have hbound := abs_invSqrtRelErr_flRsqrtNaive_le hx hu.1 hu.2 (hδr u hu.1) (hδy u hu.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_nonneg (sq_nonneg u)]
  exact max_le (by positivity) (by linarith)

end NaiveAnalysis

/-! ### Error analysis of the FMA Newton step -/

section FmaNewtonAnalysis

/-- Exact relative-error identity for a single FMA Newton step
`yC = flFma y (newtonCorrection x y * (1 + ε)) y δ₁`: if `0 < x`, `y ≠ 0`,
`√(1 / x) = y * (1 + ν)` with `1 + ν ≠ 0`, then
`|yC - √(1 / x)| / √(1 / x) =
  |δ₁ + (newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) * (1 + δ₁) /
    (1 + ν)|`. -/
theorem flFma_newtonStep_relErr_eq {x y ν ε δ₁ : ℝ} (hx : 0 < x) (hy : y ≠ 0)
    (h1ν : 1 + ν ≠ 0) (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    |flFma y (newtonCorrection x y * (1 + ε)) y δ₁ - Real.sqrt (1 / x)| / Real.sqrt (1 / x) =
      |δ₁ + (newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) *
        (1 + δ₁) / (1 + ν)| := by
  set s : ℝ := Real.sqrt (1 / x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have happrox := sqrt_inv_eq_newtonApprox_add hx h1ν h
  have hydiff : y + y * newtonCorrection x y =
      s - y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
    rw [← rsqrtNewtonApprox_def]; linarith
  have hfl : flFma y (newtonCorrection x y * (1 + ε)) y δ₁ - s =
      s * (δ₁ + (newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) *
        (1 + δ₁) / (1 + ν)) := by
    rw [flFma_def]
    calc (y * (newtonCorrection x y * (1 + ε)) + y) * (1 + δ₁) - s
        = (y + y * newtonCorrection x y) * (1 + δ₁) +
            y * newtonCorrection x y * ε * (1 + δ₁) - s := by ring
      _ = (s - y * (ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2))) * (1 + δ₁) +
            y * newtonCorrection x y * ε * (1 + δ₁) - s := by rw [hydiff]
      _ = s * δ₁ + y * ((newtonCorrection x y * ε -
            ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) * (1 + δ₁)) := by ring
      _ = s * (δ₁ + (newtonCorrection x y * ε -
            ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) * (1 + δ₁) / (1 + ν)) := by
          rw [h]; field_simp [h1ν]
  rw [hfl, abs_mul, abs_of_pos hs_pos, mul_div_cancel_left₀ _ hs_pos.ne']

private lemma newtonStep_err_aux {x y ν : ℝ} (hx : 0 < x) (hν : |ν| ≤ 1 / 2)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    1 + ν ≠ 0 ∧ 0 ≤ ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) ∧
      ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) ≤ 4 * ν ^ 2 ∧
      |newtonCorrection x y| ≤ 3 * |ν| ∧ (|1 + ν|)⁻¹ ≤ 2 := by
  have h1ν_ge : 1 / 2 ≤ 1 + ν := by linarith [(abs_le.mp hν).1]
  have h1ν_ne : 1 + ν ≠ 0 := by linarith
  have hrem_nn : 0 ≤ ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
    have : 0 ≤ 3 + 2 * ν := by linarith [(abs_le.mp hν).1]
    positivity
  have hrem_le : ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) ≤ 4 * ν ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (three_add_two_mul_div_le_four hν) (sq_nonneg ν)]
  have hnc_le : |newtonCorrection x y| ≤ 3 * |ν| := by
    have hnc_eq : newtonCorrection x y = ν * ((2 + ν) / (2 * (1 + ν) ^ 2)) := by
      have hxy2 := mul_sq_eq_inv_one_add_sq hx h1ν_ne h
      rw [newtonCorrection_def, hxy2]; field_simp [h1ν_ne]; ring
    have h2ν_nn : 0 ≤ 2 + ν := by linarith [(abs_le.mp hν).1]
    have hfrac : (2 + ν) / (2 * (1 + ν) ^ 2) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 0 ≤ 2 * ν + 1 := by linarith [(abs_le.mp hν).1]
      have h2 : 0 ≤ 3 * ν + 4 := by linarith [(abs_le.mp hν).1]
      nlinarith [show 3 * (2 * (1 + ν) ^ 2) - (2 + ν) = (2 * ν + 1) * (3 * ν + 4) by ring]
    rw [hnc_eq, abs_mul, abs_div, abs_of_nonneg h2ν_nn,
      abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
    linarith [mul_le_mul_of_nonneg_left hfrac (abs_nonneg ν)]
  have hinv_1ν : (|1 + ν|)⁻¹ ≤ 2 := by
    rw [abs_of_pos (by linarith : 0 < 1 + ν), inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨h1ν_ne, hrem_nn, hrem_le, hnc_le, hinv_1ν⟩

/-- Explicit relative-error bound for the FMA Newton step: if `0 < x`, `y ≠ 0`, `0 ≤ u ≤ 1 / 4`,
`√(1 / x) = y * (1 + ν)` with `|ν| ≤ 2 * u`, `|ε| ≤ u`, and `|δ₁| ≤ u`, then
`|flFma y (newtonCorrection x y * (1 + ε)) y δ₁ - √(1 / x)| / √(1 / x) ≤ u + 55 * u ^ 2`. -/
theorem abs_flFma_newtonStep_relErr_le {x y ν ε δ₁ u : ℝ} (hx : 0 < x) (hy : y ≠ 0)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hν : |ν| ≤ 2 * u) (hε : |ε| ≤ u) (hδ₁ : |δ₁| ≤ u)
    (h : Real.sqrt (1 / x) = y * (1 + ν)) :
    |flFma y (newtonCorrection x y * (1 + ε)) y δ₁ - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
      u + 55 * u ^ 2 := by
  have hν_half : |ν| ≤ 1 / 2 := le_trans hν (by linarith)
  obtain ⟨h1ν_ne, hrem_nn, hrem_le, hnc_le, hinv_1ν⟩ := newtonStep_err_aux hx hν_half h
  rw [flFma_newtonStep_relErr_eq hx hy h1ν_ne h]
  have h1δ₁ : |1 + δ₁| ≤ 5 / 4 := by
    calc |1 + δ₁| ≤ |1| + |δ₁| := abs_add_le 1 δ₁
      _ ≤ 1 + u := by simpa using hδ₁
      _ ≤ 5 / 4 := by linarith
  have hnum_le : |newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| ≤
      22 * u ^ 2 := by
    have hsq : ν ^ 2 ≤ (2 * u) ^ 2 := by nlinarith [abs_nonneg ν, sq_abs ν]
    calc |newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))|
        ≤ |newtonCorrection x y| * |ε| + ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
          calc _ ≤ |newtonCorrection x y * ε| +
                |ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_of_nonneg hrem_nn]
      _ ≤ (3 * |ν|) * u + 4 * ν ^ 2 := by gcongr
      _ ≤ 3 * (2 * u) * u + 4 * (2 * u) ^ 2 := by gcongr
      _ = 22 * u ^ 2 := by ring
  calc |δ₁ + (newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) *
          (1 + δ₁) / (1 + ν)|
      ≤ |δ₁| + |newtonCorrection x y * ε - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| *
          |1 + δ₁| * (|1 + ν|)⁻¹ := by
        calc _ ≤ |δ₁| + |(newtonCorrection x y * ε -
                ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) * (1 + δ₁) / (1 + ν)| :=
              abs_add_le _ _
          _ = _ := by rw [div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
    _ ≤ u + (22 * u ^ 2) * (5 / 4) * 2 := by gcongr
    _ = u + 55 * u ^ 2 := by ring

/-- Asymptotic $O(\mathbf{u}^2)$ relative-error bound for the FMA Newton step as `u → 0⁺`:
whenever `|ν u| ≤ C₁ * u`, `|ε u| ≤ C₂ * u`, `|δ₁ u| ≤ u`, and `√(1 / x) = y u * (1 + ν u)`,
the excess relative error above `u` is `O(u ^ 2)` on `𝓝[≥] 0`. -/
theorem isBigO_flFma_newtonStep_excess {x : ℝ} (hx : 0 < x)
    (y ν ε δ₁ : ℝ → ℝ) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hy : ∀ u, 0 ≤ u → y u ≠ 0)
    (hν : ∀ u, 0 ≤ u → |ν u| ≤ C₁ * u)
    (hε : ∀ u, 0 ≤ u → |ε u| ≤ C₂ * u)
    (hδ₁ : ∀ u, 0 ≤ u → |δ₁ u| ≤ u)
    (hrel : ∀ u, 0 ≤ u → Real.sqrt (1 / x) = y u * (1 + ν u)) :
    (fun u : ℝ ↦ max 0
      (|flFma (y u) (newtonCorrection x (y u) * (1 + ε u)) (y u) (δ₁ u) - Real.sqrt (1 / x)| /
        Real.sqrt (1 / x) - u))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  set r₀ : ℝ := min (1 / 4) (1 / (2 * (C₁ + 1)))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  set K : ℝ := 5 / 2 * (3 * C₁ * C₂ + 4 * C₁ ^ 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨K, ?_⟩
  have hmem : Set.Icc (0 : ℝ) r₀ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio r₀, isOpen_Iio, hr₀, fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
  filter_upwards [hmem] with u hu
  have hu0 : 0 ≤ u := hu.1
  have hu14 : u ≤ 1 / 4 := le_trans hu.2 (min_le_left _ _)
  have hC1u : C₁ * u ≤ 1 / 2 := by
    have h2 : u ≤ 1 / (2 * (C₁ + 1)) := le_trans hu.2 (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₁ + 1)
    have h1 : (C₁ + 1) * (1 / (2 * (C₁ + 1))) = 1 / 2 := by
      field_simp [show C₁ + 1 ≠ 0 by linarith]
    nlinarith
  have hν_half : |ν u| ≤ 1 / 2 := le_trans (hν u hu0) hC1u
  obtain ⟨h1ν_ne, hrem_nn, hrem_le, hnc_le, hinv_1ν⟩ :=
    newtonStep_err_aux hx hν_half (hrel u hu0)
  have h_eq := flFma_newtonStep_relErr_eq (ε := ε u) (δ₁ := δ₁ u) hx (hy u hu0) h1ν_ne
    (hrel u hu0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_nonneg (sq_nonneg u)]
  refine max_le (mul_nonneg hK (sq_nonneg u)) ?_
  rw [h_eq]
  have h1δ₁ : |1 + δ₁ u| ≤ 5 / 4 := by
    calc |1 + δ₁ u| ≤ |1| + |δ₁ u| := abs_add_le 1 (δ₁ u)
      _ ≤ 1 + u := by simpa using hδ₁ u hu0
      _ ≤ 5 / 4 := by linarith
  have hnum_le : |newtonCorrection x (y u) * ε u -
      (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))| ≤
      (3 * C₁ * C₂ + 4 * C₁ ^ 2) * u ^ 2 := by
    have hsq : (ν u) ^ 2 ≤ (C₁ * u) ^ 2 := by
      have := hν u hu0; nlinarith [abs_nonneg (ν u), sq_abs (ν u)]
    have := hν u hu0; have := hε u hu0
    calc |newtonCorrection x (y u) * ε u -
            (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))|
        ≤ |newtonCorrection x (y u)| * |ε u| +
            (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2)) := by
          calc _ ≤ |newtonCorrection x (y u) * ε u| +
                |(ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_of_nonneg hrem_nn]
      _ ≤ (3 * |ν u|) * (C₂ * u) + 4 * (ν u) ^ 2 := by gcongr
      _ ≤ 3 * (C₁ * u) * (C₂ * u) + 4 * (C₁ * u) ^ 2 := by gcongr
      _ = (3 * C₁ * C₂ + 4 * C₁ ^ 2) * u ^ 2 := by ring
  have hbound : |δ₁ u + (newtonCorrection x (y u) * ε u -
      (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))) * (1 + δ₁ u) / (1 + ν u)| ≤
      u + K * u ^ 2 := by
    have := hδ₁ u hu0
    calc |δ₁ u + (newtonCorrection x (y u) * ε u -
            (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))) * (1 + δ₁ u) / (1 + ν u)|
        ≤ |δ₁ u| + |newtonCorrection x (y u) * ε u -
            (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))| * |1 + δ₁ u| * (|1 + ν u|)⁻¹ := by
          calc _ ≤ |δ₁ u| + |(newtonCorrection x (y u) * ε u -
                  (ν u) ^ 2 * ((3 + 2 * ν u) / (2 * (1 + ν u) ^ 2))) * (1 + δ₁ u) / (1 + ν u)| :=
                abs_add_le _ _
            _ = _ := by rw [div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
      _ ≤ u + ((3 * C₁ * C₂ + 4 * C₁ ^ 2) * u ^ 2) * (5 / 4) * 2 := by gcongr
      _ = u + K * u ^ 2 := by dsimp [K]; ring
  linarith

end FmaNewtonAnalysis

/-! ### Algorithm 2 (`rsqrtNewton`), exact residuals, and relative-error bound -/

section RsqrtNewtonAlgorithm

/-- `rsqrtNewton p x` always lies in `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_rsqrtNewton {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    IsBinaryFloat p (rsqrtNewton p x) := by
  rw [rsqrtNewton_def]
  exact isBinaryFloat_fma hp _ _ _

/-- Exact scaling equivariance for `rsqrtNewton` under powers of four (`4 ^ k`) when `0 < x`. -/
theorem rsqrtNewton_mul_four_zpow (p : ℕ) {x : ℝ} (hx : 0 < x) (k : ℤ) :
    rsqrtNewton p (x * (4 : ℝ) ^ k) = rsqrtNewton p x * (2 : ℝ) ^ (-k) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
  have hpow_add : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
    rw [← zpow_add₀ h2ne, show 2 * k + -2 * k = 0 by ring, zpow_zero]
  have hr_eq : rnDiv p 1 (x * (4 : ℝ) ^ k) = rnDiv p 1 x * (2 : ℝ) ^ (-2 * k) := by
    rw [rnDiv_def, rnDiv_def, show 1 / (x * (4 : ℝ) ^ k) = (1 / x) * (4 : ℝ) ^ (-k) by
      rw [zpow_neg]; field_simp [hx.ne', h4pos.ne'], h4neg, rnBinade_mul_zpow_two]
  have hy_eq : rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)) =
      rnSqrt p (rnDiv p 1 x) * (2 : ℝ) ^ (-k) := by
    simpa [rsqrtNaive_def] using rsqrtNaive_mul_four_zpow p hx k
  have hm_eq : rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)) =
      rnBinade p (-0.5 * x) * (2 : ℝ) ^ (2 * k) := by
    rw [h4eq, show -0.5 * (x * (2 : ℝ) ^ (2 * k)) = (-0.5 * x) * (2 : ℝ) ^ (2 * k) by ring,
      rnBinade_mul_zpow_two]
  have hsig_eq : fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)))
      (rnDiv p 1 (x * (4 : ℝ) ^ k)) 0.5 =
      fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 := by
    rw [fma_def, fma_def, hm_eq, hr_eq]
    congr 1; linear_combination (rnBinade p (-0.5 * x) * rnDiv p 1 x) * hpow_add
  have htau_eq : fma p (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)))
      (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k))) (-rnDiv p 1 (x * (4 : ℝ) ^ k)) =
      fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x) *
        (2 : ℝ) ^ (-2 * k) := by
    have h2neg : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [← zpow_add₀ h2ne]; congr 1; ring
    rw [hy_eq, hr_eq, fma_def, fma_def, ← rnBinade_mul_zpow_two]
    congr 1
    linear_combination (rnSqrt p (rnDiv p 1 x) ^ 2) * h2neg
  have hnubar_eq : fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)))
      (fma p (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k)))
        (rnSqrt p (rnDiv p 1 (x * (4 : ℝ) ^ k))) (-rnDiv p 1 (x * (4 : ℝ) ^ k)))
      (fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k))) (rnDiv p 1 (x * (4 : ℝ) ^ k)) 0.5) =
      fma p (rnBinade p (-0.5 * x))
        (fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x))
        (fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5) := by
    rw [hsig_eq, htau_eq, hm_eq, fma_def]
    conv_rhs => rw [fma_def]
    congr 1
    linear_combination (rnBinade p (-0.5 * x) *
      fma p (rnSqrt p (rnDiv p 1 x)) (rnSqrt p (rnDiv p 1 x)) (-rnDiv p 1 x)) * hpow_add
  rw [rsqrtNewton_def, rsqrtNewton_def]
  dsimp only
  rw [hnubar_eq, hy_eq]
  exact fma_mul_zpow_two p _ _ _ (-k)

/-- Exact floating-point identity for `σ`: for `1 ≤ p`, `x ∈ IsBinaryFloat p`, and `x ≠ 0`,
`fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 = (1 - x * rnDiv p 1 x) / 2` and lies in
`IsBinaryFloat p`. -/
theorem rsqrtNewton_sigma_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : x ≠ 0) :
    fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 = (1 - x * rnDiv p 1 x) / 2 ∧
      IsBinaryFloat p ((1 - x * rnDiv p 1 x) / 2) := by
  have hm : rnBinade p (-0.5 * x) = -0.5 * x :=
    rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_neg_half_mul hp hx)
  rw [hm]
  exact ⟨fma_neg_half_mul_rnDiv_half_eq hp hx hx0, isBinaryFloat_half_one_sub_mul_rnDiv hp hx hx0⟩

/-- Exact floating-point identity for `τ`: for `1 ≤ p` and `0 < x`,
`fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x) = (rsqrtNaive p x) ^ 2 - rnDiv p 1 x`
and lies in `IsBinaryFloat p`. -/
theorem rsqrtNewton_tau_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x) =
        (rsqrtNaive p x) ^ 2 - rnDiv p 1 x ∧
      IsBinaryFloat p ((rsqrtNaive p x) ^ 2 - rnDiv p 1 x) := by
  have hr_bin : IsBinaryFloat p (rnDiv p 1 x) := isBinaryFloat_rnDiv hp 1 x
  have hr_pos : 0 < rnDiv p 1 x := rnDiv_pos hp one_pos hx
  rw [rsqrtNaive_def]
  exact ⟨fma_rnSqrt_sq_sub_eq hp hr_bin hr_pos.le,
    isBinaryFloat_sq_rnSqrt_sub hp hr_bin hr_pos.le⟩

/-- Correctly rounded Newton step: for every precision `p ≥ 1`, `x ∈ IsBinaryFloat p`, and
`0 < x`, the computed Newton correction `nubar` in `rsqrtNewton p x` equals
`rnBinade p (newtonCorrection x (rsqrtNaive p x))` — the exact IEEE-754 correctly rounded
Newton step. -/
theorem rsqrtNewton_nubar_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    let r := rnDiv p 1 x
    let y := rnSqrt p r
    let mxhalf := rnBinade p (-0.5 * x)
    let sigma := fma p mxhalf r 0.5
    let tau := fma p y y (-r)
    fma p mxhalf tau sigma = rnBinade p (newtonCorrection x (rsqrtNaive p x)) := by
  dsimp only
  have hm : rnBinade p (-0.5 * x) = -0.5 * x :=
    rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_neg_half_mul hp hx)
  have hsig := (rsqrtNewton_sigma_eq hp hx hx0.ne').1
  have htau := (rsqrtNewton_tau_eq hp hx0).1
  rw [hsig, ← rsqrtNaive_def, htau, hm, fma_def]
  congr 1
  rw [newtonCorrection_def]
  ring

/-- Relative error of the computed Newton step `nubar` in `rsqrtNewton p x`:
`|nubar - ν̄| ≤ (unitRoundoff p / (1 + unitRoundoff p)) * |ν̄|`. -/
theorem abs_rsqrtNewton_nubar_sub_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    let r := rnDiv p 1 x
    let y := rnSqrt p r
    let mxhalf := rnBinade p (-0.5 * x)
    let sigma := fma p mxhalf r 0.5
    let tau := fma p y y (-r)
    let nubar := fma p mxhalf tau sigma
    |nubar - newtonCorrection x (rsqrtNaive p x)| ≤
      (unitRoundoff p / (1 + unitRoundoff p)) * |newtonCorrection x (rsqrtNaive p x)| := by
  dsimp only
  rw [rsqrtNewton_nubar_eq hp hx hx0]
  exact abs_rnBinade_sub_le_damped_unitRoundoff_mul hp _

/-- Explicit relative-error bound for `rsqrtNewton`: for every precision `p ≥ 2`,
`x ∈ IsBinaryFloat p`, and `0 < x`,
`|rsqrtNewton p x - √(1 / x)| / √(1 / x) ≤ unitRoundoff p + 55 * (unitRoundoff p) ^ 2`. -/
theorem abs_rsqrtNewton_sub_sqrt_inv_rel_le {p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) :
    |rsqrtNewton p x - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
      unitRoundoff p + 55 * (unitRoundoff p) ^ 2 := by
  set u : ℝ := unitRoundoff p
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 4 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 4 := by norm_num
  set y : ℝ := rsqrtNaive p x
  have hy_pos : 0 < y := rsqrtNaive_pos (by omega) hx0
  set ν : ℝ := invSqrtRelErr x y
  have hrel : Real.sqrt (1 / x) = y * (1 + ν) :=
    sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy_pos.ne'
  have hν_lt := abs_invSqrtRelErr_rsqrtNaive_lt (by omega : 1 ≤ p) hx0
  have hν_le : |ν| ≤ 2 * u := by
    have : u ^ 2 ≤ 1 / 2 * u := by nlinarith
    linarith
  set νbar : ℝ := newtonCorrection x y
  set nubar : ℝ := rnBinade p νbar
  have hnubar_eq := rsqrtNewton_nubar_eq (by omega : 1 ≤ p) hx hx0
  dsimp only at hnubar_eq
  have halg_eq : rsqrtNewton p x = fma p y nubar y := by
    rw [rsqrtNewton_def]
    dsimp only
    rw [hnubar_eq]; rfl
  set w : ℝ := y * nubar + y
  obtain ⟨δ₁, hδ₁, hrn_eq⟩ := (isFloatRound_iff (unitRoundoff p) w (fma p y nubar y)).mp
    (isFloatRound_fma p y nubar y)
  have hε_ex : ∃ ε : ℝ, |ε| ≤ u ∧ nubar = νbar * (1 + ε) := by
    rw [← isFloatRound_iff]
    exact isFloatRound_rnBinade p νbar
  obtain ⟨ε, hε, hnubar_mul⟩ := hε_ex
  have hfl_eq : rsqrtNewton p x = flFma y (νbar * (1 + ε)) y δ₁ := by
    rw [halg_eq, hrn_eq, flFma_def]
    dsimp only [w]
    rw [hnubar_mul]
  rw [hfl_eq]
  exact abs_flFma_newtonStep_relErr_le hx0 hy_pos.ne' hu_pos.le hu_le hν_le hε hδ₁ hrel

end RsqrtNewtonAlgorithm

end Papers.arxiv_2112_14321
