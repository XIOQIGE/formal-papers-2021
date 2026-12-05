module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_05860.DoubleExpMinimax
public import Papers.arxiv_2107_05860.OperatorSpectral

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimal Scaling $\tau^*$ and Uniform Double-Exponential Operator Convergence (Section 4.5)

This module formalizes Section 4.5 (lines 1050–1135) and the uniform operator convergence theorem
for the double-exponential trapezoidal rule from Lidia Aceto and Paolo Novati, *"Exponentially
convergent trapezoidal rules to approximate fractional powers of operators"* (`arXiv:2107.05860v1`),
under standard Lean axioms.

While the heuristic estimate (``) uses a $\lambda$-dependent step formula at the
local error maximum, an operator quadrature rule `opFracQuad` requires a single scalar step size
$h_n$ independent of $\lambda \in [1, +\infty)$. Choosing $h_n = \mathrm{deUnifStepSize}\,\alpha\,
r\,c\,n$ from the cutoff strip width at $\Lambda_n = \tau_n \exp(\max(4, c + 1) s_n /
\sqrt{\alpha})$ yields a genuine uniform spectral error decay $\le C \exp(-c_{\mathrm{target}}
\sqrt{\alpha}\,s_n)$ valid for every self-adjoint $\mathcal{L}$ with $\sigma(\mathcal{L})
\subseteq [1, +\infty)$ (and $N_0$ independent of $\mathcal{H}$ and $\mathcal{L}$).

## Main declarations

* `Papers.arxiv_2107_05860.deQuadBalance_unique_pos`, `deQuadBalance_true_unique_pos`,
  `three_div_ten_lt_quadRoot`, `quadRoot_lt`: quadratic minimax balance equations (``).
* `Papers.arxiv_2107_05860.deTauOpt`, `deTauOptExact`, `deOpPrefactor`, `deUnifStepSize`:
  $\tau^*$ (``), exact quadratic root $\tau_{\mathrm{exact}}^*$, operator prefactor
  $\overline{K}_\alpha$ (``), and uniform operator step size.
* `Papers.arxiv_2107_05860.tendsto_log_deErrorFactor_approxLocalMax_deTauOpt`,
  `tendsto_log_deErrorFactor_crit_deTauOpt`, `eventually_deErrorFactor_crit_gt_approxLocalMax`:
  asymptotics along $\tau^*$ (``) and comparison against the minimax peak ray
  $\beta = \sqrt{2}$.
* `Papers.arxiv_2107_05860.scalarFracError_deIntegrand_unif_eventually_le`,
  `opFracError_deScaledTransform_exp_tau_eventually_le`,
  `opFracError_deScaledTransform_tauOpt_le_prefactor`,
  `opFracError_deScaledTransform_balanced_eventually_le`,
  `opFracError_benchmarkOp_deScaledTransform_le`,
  `opFracError_unboundedSeqOp_deScaledTransform_le`: uniform operator convergence theorems and
  concrete specializations to `benchmarkOp` (``) and `unboundedSeqOp`.

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L1050–1074 (``): `deQuadBalance_unique_pos`,
  `deTauOpt`, `deTauOptExact`.
* `Aceto_Novati_ArXiv2021.tex` L1098–1135 (``, ``, ``):
  `deOpPrefactor`, `tendsto_log_deErrorFactor_approxLocalMax_deTauOpt`,
  `opFracError_deScaledTransform_tauOpt_le_prefactor`,
  `opFracError_benchmarkOp_deScaledTransform_le`.

## Formalization Notes

* In Section 4.5 (L1100–1112), the paper plugs $\lambda^*$ and $\tau^*$ (`0.3`) into the
  heuristic `` (`-3` instead of the exact peak rate `-(0.3 + 2\sqrt{2}) \approx
  -3.1284 > -3.3`, proved in `eventually_deErrorFactor_crit_gt_approxLocalMax`), and writes
  $E_{n,h}(\mathcal{L}) \approx \overline{K}_\alpha \exp(-3.3\sqrt{\alpha} s_n)$ with
  `\approx`. With a single $\lambda$-independent operator step size `deUnifStepSize`, we prove
  rigorous uniform operator convergence for all $c_{\mathrm{target}} < \min(2/c, c + 2\sqrt{2})$
  (including $c_{\mathrm{target}} = 3$ at $\tau^*$, and $c_{\mathrm{target}} = 3.3$ at the
  balanced scale $c = 2 - \sqrt{2}$).
-/

public section

namespace Papers.arxiv_2107_05860

open Filter Set
open scoped Topology

/-! ### Section 4.5: Quadratic balance equations, $\tau^*$, $\overline{K}_\alpha$, `` -/

/-- Quadratic minimax balance equation from Section 4.5 (L1062): for $\alpha, s, L > 0$,
$-s^2 / L = -3\sqrt{\alpha}\,s - \alpha L$ holds iff
$L = \frac{-3 + \sqrt{13}}{2}\frac{s}{\sqrt{\alpha}}$. -/
theorem deQuadBalance_unique_pos {α s L : ℝ} (hα : 0 < α) (hs : 0 < s) (hL : 0 < L) :
    -(s ^ 2) / L = -3 * Real.sqrt α * s - α * L ↔
      L = ((-3 + Real.sqrt 13) / 2) * s / Real.sqrt α := by
  have hsqrt_α : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt_13 : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hlhs_pos : 0 < 2 * Real.sqrt α * L + 3 * s := by positivity
  have hrhs_pos : 0 < Real.sqrt 13 * s := by positivity
  have hsq_eq : -(s ^ 2) / L = -3 * Real.sqrt α * s - α * L ↔
      (2 * Real.sqrt α * L + 3 * s) ^ 2 = (Real.sqrt 13 * s) ^ 2 := by
    rw [div_eq_iff hL.ne', mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    constructor <;> intro h
    · linear_combination 4 * h + 4 * L ^ 2 * hα_sq
    · have h0 : 4 * (α * L ^ 2 + 3 * Real.sqrt α * s * L - s ^ 2) = 0 := by
        linear_combination h - 4 * L ^ 2 * hα_sq
      linarith
  rw [hsq_eq]
  constructor
  · intro h
    have heq : 2 * Real.sqrt α * L + 3 * s = Real.sqrt 13 * s := by nlinarith
    have h2 : 2 * Real.sqrt α * L = (-3 + Real.sqrt 13) * s := by linarith
    field_simp [hsqrt_α.ne']
    linarith
  · intro h
    have heq : 2 * Real.sqrt α * L + 3 * s = Real.sqrt 13 * s := by
      rw [h]; field_simp [hsqrt_α.ne']; ring
    rw [heq]

/-- Exact asymptotic balance equation using the true $\lambda = 1$ exponent `-2` along
$\tau_n = \exp(c s_n)$: $-2 s^2 / L = -3\sqrt{\alpha}\,s - \alpha L$ holds iff
$L = \frac{-3 + \sqrt{17}}{2}\frac{s}{\sqrt{\alpha}}$. -/
theorem deQuadBalance_true_unique_pos {α s L : ℝ} (hα : 0 < α) (hs : 0 < s) (hL : 0 < L) :
    -(2 * s ^ 2) / L = -3 * Real.sqrt α * s - α * L ↔
      L = ((-3 + Real.sqrt 17) / 2) * s / Real.sqrt α := by
  have hsqrt_α : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt_17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hlhs_pos : 0 < 2 * Real.sqrt α * L + 3 * s := by positivity
  have hrhs_pos : 0 < Real.sqrt 17 * s := by positivity
  have hsq_eq : -(2 * s ^ 2) / L = -3 * Real.sqrt α * s - α * L ↔
      (2 * Real.sqrt α * L + 3 * s) ^ 2 = (Real.sqrt 17 * s) ^ 2 := by
    rw [div_eq_iff hL.ne', mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
    have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    constructor <;> intro h
    · linear_combination 4 * h + 4 * L ^ 2 * hα_sq
    · have h0 : 4 * (α * L ^ 2 + 3 * Real.sqrt α * s * L - 2 * s ^ 2) = 0 := by
        linear_combination h - 4 * L ^ 2 * hα_sq
      linarith
  rw [hsq_eq]
  constructor
  · intro h
    have heq : 2 * Real.sqrt α * L + 3 * s = Real.sqrt 17 * s := by nlinarith
    field_simp [hsqrt_α.ne']; linarith
  · intro h
    have heq : 2 * Real.sqrt α * L + 3 * s = Real.sqrt 17 * s := by
      rw [h]; field_simp [hsqrt_α.ne']; ring
    rw [heq]

/-- Lower numerical bracket $0.3 < \frac{-3 + \sqrt{13}}{2}$ (L1068). -/
theorem three_div_ten_lt_quadRoot : (3 / 10 : ℝ) < (-3 + Real.sqrt 13) / 2 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hgt : (36 / 10 : ℝ) < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  linarith

/-- Upper numerical bracket $\frac{-3 + \sqrt{13}}{2} < 0.31$ (L1068). -/
theorem quadRoot_lt : (-3 + Real.sqrt 13) / 2 < (31 / 100 : ℝ) := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 13 < (362 / 100 : ℝ) := by nlinarith [Real.sqrt_nonneg 13]
  linarith

/-- Approximate optimal scaling parameter $\tau^* = \exp\!\left(0.3\frac{s_n}{\sqrt{\alpha}}\right)$
(``, L1072). -/
noncomputable def deTauOpt (α r : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((3 / 10 : ℝ) * deSn r (deC2 (deMu α) r) n / Real.sqrt α)

theorem deTauOpt_def (α r : ℝ) :
    deTauOpt α r = fun n : ℕ ↦
      Real.exp ((3 / 10 : ℝ) * deSn r (deC2 (deMu α) r) n / Real.sqrt α) := by rfl

@[simp, grind =] theorem deTauOpt_apply (α r : ℝ) (n : ℕ) :
    deTauOpt α r n = Real.exp ((3 / 10 : ℝ) * deSn r (deC2 (deMu α) r) n / Real.sqrt α) := by rfl

/-- Exact quadratic-root scaling parameter
$\tau_{\mathrm{exact}}^* = \exp\!\left(\frac{-3+\sqrt{13}}{2}\frac{s_n}{\sqrt{\alpha}}\right)$
(L1066). -/
noncomputable def deTauOptExact (α r : ℝ) (n : ℕ) : ℝ :=
  Real.exp (((-3 + Real.sqrt 13) / 2) * deSn r (deC2 (deMu α) r) n / Real.sqrt α)

theorem deTauOptExact_def (α r : ℝ) :
    deTauOptExact α r = fun n : ℕ ↦
      Real.exp (((-3 + Real.sqrt 13) / 2) * deSn r (deC2 (deMu α) r) n / Real.sqrt α) := by rfl

@[simp, grind =] theorem deTauOptExact_apply (α r : ℝ) (n : ℕ) :
    deTauOptExact α r n =
      Real.exp (((-3 + Real.sqrt 13) / 2) * deSn r (deC2 (deMu α) r) n / Real.sqrt α) := by rfl

/-- Operator prefactor $\overline{K}_\alpha = \frac{4\sin(\alpha\pi)}{\pi} K_\alpha$
(``, L1116). -/
noncomputable def deOpPrefactor (α : ℝ) : ℝ :=
  4 * Real.sin (α * Real.pi) / Real.pi * deConstK α

theorem deOpPrefactor_def :
    deOpPrefactor = fun α : ℝ ↦ 4 * Real.sin (α * Real.pi) / Real.pi * deConstK α := by rfl

@[simp, grind =] theorem deOpPrefactor_apply (α : ℝ) :
    deOpPrefactor α = 4 * Real.sin (α * Real.pi) / Real.pi * deConstK α := by rfl

/-- Expanded formula for $\overline{K}_\alpha$ matching L1116–1119. -/
theorem deOpPrefactor_eq (α : ℝ) :
    deOpPrefactor α = 4 * Real.sin (α * Real.pi) / Real.pi *
      (1 / (α * (1 - α))) * (1 / (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))) := by
  rw [deOpPrefactor_apply, deConstK_apply]; ring

/-- Uniform $\lambda$-independent operator step size $h_n$ chosen from the strip width at the
spectral cutoff $\Lambda_n = \tau_n \exp(\max(4, c + 1) s_n / \sqrt{\alpha})$ for
$\tau_n = \exp(c s_n / \sqrt{\alpha})$. -/
noncomputable def deUnifStepSize (α r c : ℝ) (n : ℕ) : ℝ :=
  let s := deSn r (deC2 (deMu α) r) n
  let τ := Real.exp (c * s / Real.sqrt α)
  let Λ := τ * Real.exp (max 4 (c + 1) * s / Real.sqrt α)
  deStepSize (deStripWidth r Λ τ) (deMu α) n

theorem deUnifStepSize_def (α r c : ℝ) :
    deUnifStepSize α r c = fun n : ℕ ↦
      let s := deSn r (deC2 (deMu α) r) n
      let τ := Real.exp (c * s / Real.sqrt α)
      let Λ := τ * Real.exp (max 4 (c + 1) * s / Real.sqrt α)
      deStepSize (deStripWidth r Λ τ) (deMu α) n := by rfl

@[simp, grind =] theorem deUnifStepSize_apply (α r c : ℝ) (n : ℕ) :
    deUnifStepSize α r c n =
      deStepSize (deStripWidth r
        (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α) *
          Real.exp (max 4 (c + 1) * deSn r (deC2 (deMu α) r) n / Real.sqrt α))
        (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) (deMu α) n := by rfl

theorem deTauOpt_pos (α r : ℝ) (n : ℕ) : 0 < deTauOpt α r n := Real.exp_pos _

theorem deTauOptExact_pos (α r : ℝ) (n : ℕ) : 0 < deTauOptExact α r n := Real.exp_pos _

theorem deOpPrefactor_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < deOpPrefactor α := by
  rw [deOpPrefactor_apply]
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  exact mul_pos (div_pos (mul_pos (by norm_num) hsin) Real.pi_pos) (deConstK_pos hα0 hα1)

theorem deTauOpt_gt_one {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r)
    {n : ℕ} (hn : 1 / deC2 (deMu α) r < (n : ℝ)) : 1 < deTauOpt α r n := by
  rw [deTauOpt_apply, Real.one_lt_exp_iff]
  have hc₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have hsn := deSn_pos hr0 hc₂ hn
  positivity

theorem tendsto_deTauOpt_atTop {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) :
    Tendsto (deTauOpt α r) atTop atTop := by
  have hc₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  exact Real.tendsto_exp_atTop.comp
    (((tendsto_deSn_atTop hr0 hc₂).const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 10)).atTop_div_const
      (Real.sqrt_pos.mpr hα0))

private lemma tendsto_log_deErrorFactor_ray_exp_tau {α r c β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦
      Real.log (deErrorFactor α r n
        (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α) *
          Real.exp (β * deSn r (deC2 (deMu α) r) n / Real.sqrt α))
        (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) /
      (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(c + β + 2 / β))) := by
  set c₂ := deC2 (deMu α) r
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  let τ : ℕ → ℝ := fun n ↦ Real.exp (c * deSn r c₂ n / Real.sqrt α)
  have hray := tendsto_log_deErrorFactor_exp_sn_ray hα0 hα1 hr0 hr1 hβ τ
    (Eventually.of_forall fun n ↦ Real.exp_pos _)
  have hsub := hray.sub_const c
  rw [show -(β + 2 / β) - c = -(c + β + 2 / β) by ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hsn_ne : deSn r c₂ n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
  have hlogτ : Real.log (τ n ^ α) = c * (Real.sqrt α * deSn r c₂ n) := by
    dsimp [τ]; rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]
    have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    calc α * (c * deSn r c₂ n / Real.sqrt α)
        = (Real.sqrt α ^ 2 / Real.sqrt α) * c * deSn r c₂ n := by rw [hα_sq]; ring
      _ = c * (Real.sqrt α * deSn r c₂ n) := by field_simp [hsqrt_ne]
  dsimp only [τ] at hlogτ ⊢
  rw [hlogτ, add_div, mul_div_cancel_right₀ _ (mul_ne_zero hsqrt_ne hsn_ne)]; ring

/-- Section 4.5 logarithmic rate at $\lambda^*$ for $\tau^*$ (``, L1100):
$\frac{\ln \varphi(\lambda^*, \tau^*(n))}{\sqrt{\alpha}\,s_n} \to -3.3 = -\frac{33}{10}$. -/
theorem tendsto_log_deErrorFactor_approxLocalMax_deTauOpt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦
      Real.log (deErrorFactor α r n (deApproxLocalMax α r n (deTauOpt α r n)) (deTauOpt α r n)) /
        (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(33 / 10 : ℝ))) := by
  have h := tendsto_log_deErrorFactor_ray_exp_tau hα0 hα1 hr0 hr1
    (by norm_num : (0 : ℝ) < 3 / 10) one_pos
  rw [show -((3 / 10 : ℝ) + 1 + 2 / 1) = -(33 / 10 : ℝ) by norm_num] at h
  refine h.congr fun n ↦ ?_
  rw [deTauOpt_apply, deApproxLocalMax_eq_deSn hα0.le, one_mul]

/-- Section 4.5 logarithmic rate at $\lambda^*$ for $\tau_{\mathrm{exact}}^*$ (L1066, L1100):
$\frac{\ln \varphi(\lambda^*, \tau_{\mathrm{exact}}^*(n))}{\sqrt{\alpha}\,s_n} \to
-\frac{3 + \sqrt{13}}{2}$. -/
theorem tendsto_log_deErrorFactor_approxLocalMax_deTauOptExact {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦
      Real.log (deErrorFactor α r n (deApproxLocalMax α r n (deTauOptExact α r n))
        (deTauOptExact α r n)) / (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-((3 + Real.sqrt 13) / 2))) := by
  have hc : (0 : ℝ) < (-3 + Real.sqrt 13) / 2 :=
    (by norm_num : (0 : ℝ) < 3 / 10).trans three_div_ten_lt_quadRoot
  have h := tendsto_log_deErrorFactor_ray_exp_tau hα0 hα1 hr0 hr1 hc one_pos
  rw [show -((-3 + Real.sqrt 13) / 2 + 1 + 2 / 1) = -((3 + Real.sqrt 13) / 2) by ring] at h
  refine h.congr fun n ↦ ?_
  rw [deTauOptExact_apply, deApproxLocalMax_eq_deSn hα0.le, one_mul]

/-- Section 4.5 exact $\lambda = 1$ logarithmic rate for $\tau^*$ (`deTauOpt`):
$\frac{\ln \varphi(1, \tau^*(n))}{\sqrt{\alpha}\,s_n} \to -\frac{20}{3}$. -/
theorem tendsto_log_deErrorFactor_one_deTauOpt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n 1 (deTauOpt α r n)) /
      (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(20 / 3 : ℝ))) := by
  set c₂ := deC2 (deMu α) r
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
  have hτ_lim : Tendsto (fun n : ℕ ↦ Real.log (deTauOpt α r n) / deSn r c₂ n) atTop
      (𝓝 ((3 / 10 : ℝ) / Real.sqrt α)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_ne : deSn r c₂ n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
    dsimp only [c₂] at hsn_ne ⊢
    rw [deTauOpt_apply, Real.log_exp]; field_simp [hsn_ne, hsqrt_ne]
  have h1 := tendsto_log_deErrorFactor_one_of_sn_tau hα0 hα1 hr0 hr1
    (by positivity : 0 < (3 / 10 : ℝ) / Real.sqrt α) (deTauOpt α r)
    (Eventually.of_forall fun _ ↦ deTauOpt_pos _ _ _) hτ_lim
  have hmul := h1.const_mul (10 / 3 : ℝ)
  rw [show (10 / 3 : ℝ) * (-2) = -(20 / 3 : ℝ) by norm_num] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hsn_ne : deSn r c₂ n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
  dsimp only [c₂] at hsn_ne ⊢
  rw [deTauOpt_apply, Real.log_exp]
  calc (10 / 3 : ℝ) * (Real.log (deErrorFactor α r n 1 (Real.exp ((3 / 10 : ℝ) *
        deSn r (deC2 (deMu α) r) n / Real.sqrt α))) /
        (deSn r (deC2 (deMu α) r) n ^ 2 /
          ((3 / 10 : ℝ) * deSn r (deC2 (deMu α) r) n / Real.sqrt α)))
      = Real.log (deErrorFactor α r n 1 (Real.exp ((3 / 10 : ℝ) *
          deSn r (deC2 (deMu α) r) n / Real.sqrt α))) /
          (Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by field_simp [hsn_ne, hsqrt_ne]

/-- Section 4.5 exact $\lambda = 1$ logarithmic rate for $\tau_{\mathrm{exact}}^*$
(`deTauOptExact`):
$\frac{\ln \varphi(1, \tau_{\mathrm{exact}}^*(n))}{\sqrt{\alpha}\,s_n} \to -(3 + \sqrt{13})$. -/
theorem tendsto_log_deErrorFactor_one_deTauOptExact {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n 1 (deTauOptExact α r n)) /
      (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(3 + Real.sqrt 13))) := by
  set c₂ := deC2 (deMu α) r
  set c₀ := (-3 + Real.sqrt 13) / 2
  have hc₀ : 0 < c₀ := (by norm_num : (0 : ℝ) < 3 / 10).trans three_div_ten_lt_quadRoot
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα0).ne'
  have hτ_lim : Tendsto (fun n : ℕ ↦ Real.log (deTauOptExact α r n) / deSn r c₂ n) atTop
      (𝓝 (c₀ / Real.sqrt α)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_ne : deSn r c₂ n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
    dsimp only [c₂, c₀] at hsn_ne ⊢
    rw [deTauOptExact_apply, Real.log_exp]; field_simp [hsn_ne, hsqrt_ne]
  have h1 := tendsto_log_deErrorFactor_one_of_sn_tau hα0 hα1 hr0 hr1
    (div_pos hc₀ (Real.sqrt_pos.mpr hα0)) (deTauOptExact α r)
    (Eventually.of_forall fun _ ↦ deTauOptExact_pos _ _ _) hτ_lim
  have hmul := h1.const_mul (1 / c₀)
  have hval : (1 / c₀) * (-2) = -(3 + Real.sqrt 13) := by
    have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hpos13 : 0 < -3 + Real.sqrt 13 := by
      have : (3 : ℝ) < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
      linarith
    have hprod : (-3 + Real.sqrt 13) * (3 + Real.sqrt 13) = 4 := by linarith
    dsimp [c₀]; field_simp [hpos13.ne']; linarith
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hsn_ne : deSn r c₂ n ≠ 0 := (deSn_pos hr0 hc₂ hn').ne'
  dsimp only [c₂, c₀]
  rw [deTauOptExact_apply, Real.log_exp]
  have hpos13 : (-3 + Real.sqrt 13) ≠ 0 := by
    have : (3 : ℝ) < Real.sqrt 13 := by
      nlinarith [Real.sqrt_nonneg 13, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    linarith
  field_simp [hsn_ne, hsqrt_ne, hpos13]

/-- Along the true minimax peak ray $\lambda_{\mathrm{peak}} = \tau^* \exp(\sqrt{2}\,s_n /
\sqrt{\alpha})$, $\frac{\ln \varphi(\lambda_{\mathrm{peak}}, \tau^*(n))}{\sqrt{\alpha}\,s_n}
\to -(0.3 + 2\sqrt{2}) \approx -3.1284 > -3.3$. -/
theorem tendsto_log_deErrorFactor_crit_deTauOpt {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (deErrorFactor α r n
        (deTauOpt α r n * Real.exp (Real.sqrt 2 * deSn r (deC2 (deMu α) r) n / Real.sqrt α))
        (deTauOpt α r n)) / (Real.sqrt α * deSn r (deC2 (deMu α) r) n))
      atTop (𝓝 (-(3 / 10 + 2 * Real.sqrt 2))) := by
  have h := tendsto_log_deErrorFactor_ray_exp_tau hα0 hα1 hr0 hr1
    (by norm_num : (0 : ℝ) < 3 / 10) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hrat : Real.sqrt 2 + 2 / Real.sqrt 2 = 2 * Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
  rw [show -((3 / 10 : ℝ) + Real.sqrt 2 + 2 / Real.sqrt 2) = -(3 / 10 + 2 * Real.sqrt 2) by
    linarith] at h
  refine h.congr fun n ↦ ?_
  rw [deTauOpt_apply]

/-- Eventually in $n$, $\varphi(\lambda_{\mathrm{peak}}, \tau^*(n)) >
\varphi(\lambda^*, \tau^*(n))$ because $-(0.3 + 2\sqrt{2}) > -3.3$. -/
theorem eventually_deErrorFactor_crit_gt_approxLocalMax {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop,
      deErrorFactor α r n (deApproxLocalMax α r n (deTauOpt α r n)) (deTauOpt α r n) <
        deErrorFactor α r n
          (deTauOpt α r n * Real.exp (Real.sqrt 2 * deSn r (deC2 (deMu α) r) n / Real.sqrt α))
          (deTauOpt α r n) := by
  set c₂ := deC2 (deMu α) r
  have hc₂ : 0 < c₂ := deC2_pos (deMu_pos hα0 hα1) hr0
  have h1 := tendsto_log_deErrorFactor_approxLocalMax_deTauOpt hα0 hα1 hr0 hr1
  have h2 := tendsto_log_deErrorFactor_crit_deTauOpt hα0 hα1 hr0 hr1
  have hgap : -(33 / 10 : ℝ) < -(3 / 10 + 2 * Real.sqrt 2) := by
    have : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hdiff : Tendsto (fun n : ℕ ↦
      Real.log (deErrorFactor α r n
        (deTauOpt α r n * Real.exp (Real.sqrt 2 * deSn r c₂ n / Real.sqrt α)) (deTauOpt α r n)) /
        (Real.sqrt α * deSn r c₂ n) -
      Real.log (deErrorFactor α r n (deApproxLocalMax α r n (deTauOpt α r n)) (deTauOpt α r n)) /
        (Real.sqrt α * deSn r c₂ n))
      atTop (𝓝 (-(3 / 10 + 2 * Real.sqrt 2) - -(33 / 10 : ℝ))) := h2.sub h1
  filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hgap)),
    eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hpos hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hsn : 0 < Real.sqrt α * deSn r c₂ n := mul_pos (Real.sqrt_pos.mpr hα0) (deSn_pos hr0 hc₂ hn')
  have hlt_log : Real.log (deErrorFactor α r n (deApproxLocalMax α r n (deTauOpt α r n))
      (deTauOpt α r n)) <
      Real.log (deErrorFactor α r n
        (deTauOpt α r n * Real.exp (Real.sqrt 2 * deSn r c₂ n / Real.sqrt α))
        (deTauOpt α r n)) := by
    rw [← sub_div, div_pos_iff] at hpos
    rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  exact (Real.log_lt_log_iff (deErrorFactor_pos hr0 hr1 n (deApproxLocalMax_pos _ _ _
    (deTauOpt_pos _ _ _)) _) (deErrorFactor_pos hr0 hr1 n (mul_pos (deTauOpt_pos _ _ _)
    (Real.exp_pos _)) _)).mp hlt_log

/-! ### Uniform strip-width monotonicity, large-$\lambda$ cutoff, and operator convergence -/

/-- Monotonicity of `(dePrincipalPole lam τ).im` with respect to `|log (lam / τ)|`. -/
theorem dePrincipalPole_im_ge_of_abs_log_le {lam₁ τ₁ lam₂ τ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hτ₁ : 0 < τ₁) (hlam₂ : 0 < lam₂) (hτ₂ : 0 < τ₂)
    (hne₁ : lam₁ ≠ τ₁) (hlog : |Real.log (lam₂ / τ₂)| ≤ |Real.log (lam₁ / τ₁)|) :
    (dePrincipalPole lam₁ τ₁).im ≤ (dePrincipalPole lam₂ τ₂).im := by
  by_cases hne₂ : lam₂ = τ₂
  · rw [(dePrincipalPole_im_eq_pi_div_two_iff hlam₂ hτ₂).mpr hne₂]
    exact dePrincipalPole_im_le_pi_div_two lam₁ τ₁
  · have hy₁_pos : 0 < (dePrincipalPole lam₁ τ₁).im := dePrincipalPole_im_pos lam₁ τ₁
    have hy₂_pos : 0 < (dePrincipalPole lam₂ τ₂).im := dePrincipalPole_im_pos lam₂ τ₂
    have hy₁_lt : (dePrincipalPole lam₁ τ₁).im < Real.pi / 2 :=
      (dePrincipalPole_im_lt_pi_div_two_iff hlam₁ hτ₁).mpr hne₁
    have hy₂_lt : (dePrincipalPole lam₂ τ₂).im < Real.pi / 2 :=
      (dePrincipalPole_im_lt_pi_div_two_iff hlam₂ hτ₂).mpr hne₂
    set s₁ := Real.log (τ₁ / lam₁) / Real.pi
    set s₂ := Real.log (τ₂ / lam₂) / Real.pi
    have hs_sq : s₂ ^ 2 ≤ s₁ ^ 2 := by
      dsimp [s₁, s₂]
      rw [div_pow, div_pow, show Real.log (τ₂ / lam₂) = -Real.log (lam₂ / τ₂) by
          rw [← inv_div, Real.log_inv],
        show Real.log (τ₁ / lam₁) = -Real.log (lam₁ / τ₁) by rw [← inv_div, Real.log_inv],
        neg_sq, neg_sq, ← sq_abs (Real.log (lam₂ / τ₂)), ← sq_abs (Real.log (lam₁ / τ₁))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hlog 2) (sq_nonneg _)
    have hid₁ := sin_sq_add_tan_sq_dePrincipalPole_im hlam₁ hτ₁
    have hid₂ := sin_sq_add_tan_sq_dePrincipalPole_im hlam₂ hτ₂
    by_contra hlt; push Not at hlt
    have hsm := strictMonoOn_sin_sq_add_tan_sq s₂ ⟨hy₂_pos.le, hy₂_lt⟩ ⟨hy₁_pos.le, hy₁_lt⟩ hlt
    have hle : s₂ ^ 2 * Real.tan (dePrincipalPole lam₁ τ₁).im ^ 2 ≤
        s₁ ^ 2 * Real.tan (dePrincipalPole lam₁ τ₁).im ^ 2 :=
      mul_le_mul_of_nonneg_right hs_sq (sq_nonneg _)
    linarith

/-- Pointwise upper bound $g_{\lambda,\psi_{DE}}(x) \le \frac{\pi}{2}\lambda^{-\alpha}\cosh x$
for all $\alpha \in (0, 1)$, $\lambda, \tau > 0$, and $x \in \mathbb{R}$. -/
theorem deIntegrand_le_pi_div_two_mul_rpow_cosh {α lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    deIntegrand α lam τ x ≤ Real.pi / 2 * lam ^ (-α) * Real.cosh x := by
  rw [deIntegrand_eq_lam_rpow hlam hτ x]
  set u := lam / τ * Real.exp (Real.pi * Real.sinh x)
  have hu : 0 < u := mul_pos (div_pos hlam hτ) (Real.exp_pos _)
  have hfrac : u ^ α / (1 + u) ≤ 1 := by
    rw [div_le_one (by linarith)]
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (Real.rpow_le_one hu.le hu1 hα0.le).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hu1.le hα1.le).trans (by rw [Real.rpow_one]; linarith)
  have hpre : 0 ≤ Real.pi / 2 * lam ^ (-α) :=
    mul_nonneg (half_pos Real.pi_pos).le (Real.rpow_pos_of_pos hlam (-α)).le
  calc Real.pi / 2 * lam ^ (-α) * (u ^ α / (1 + u)) * Real.cosh x
      ≤ Real.pi / 2 * lam ^ (-α) * 1 * Real.cosh x := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hpre) (Real.cosh_pos x).le
    _ = Real.pi / 2 * lam ^ (-α) * Real.cosh x := by ring

/-- Tail bound for large $\lambda \ge \Lambda > 0$ at any positive step size $h > 0$:
$E_{n,n,h}(\lambda) \le \Lambda^{-\alpha}\bigl(1 + (2n + 1) h e^{n h}\bigr)$. -/
theorem scalarFracError_deIntegrand_ge_cutoff_le {α Λ lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΛ : 0 < Λ) (hlam : Λ ≤ lam) (hτ : 0 < τ) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    scalarFracError α n n h (deIntegrand α lam τ) lam ≤
      Λ ^ (-α) * (1 + (2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h)) := by
  have hlam0 : 0 < lam := hΛ.trans_le hlam
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hsin_le : Real.sin (α * Real.pi) ≤ 1 := Real.sin_le_one _
  have hquad_nn : 0 ≤ scalarFracQuad α n n h (deIntegrand α lam τ) := by
    rw [scalarFracQuad_def, Quadrature.sincQuadTrunc_def]
    exact mul_nonneg (by positivity)
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ (deIntegrand_pos hlam0 hτ _).le))
  have hquad_le : scalarFracQuad α n n h (deIntegrand α lam τ) ≤
      lam ^ (-α) * ((2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h)) := by
    rw [scalarFracQuad_def, Quadrature.sincQuadTrunc_def]
    have hterm : ∀ ℓ ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        deIntegrand α lam τ ((ℓ : ℝ) * h) ≤ Real.pi / 2 * lam ^ (-α) * Real.exp ((n : ℝ) * h) := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have habs_ℓ : |(ℓ : ℝ)| ≤ (n : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hℓ.1, by exact_mod_cast hℓ.2⟩
      have harg_le : |(ℓ : ℝ) * h| ≤ (n : ℝ) * h := by
        rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right habs_ℓ hh.le
      have hcosh : Real.cosh ((ℓ : ℝ) * h) ≤ Real.exp ((n : ℝ) * h) := by
        calc Real.cosh ((ℓ : ℝ) * h) = Real.cosh |(ℓ : ℝ) * h| := by
              rcases le_total 0 ((ℓ : ℝ) * h) with h0 | h0 <;>
                simp [abs_of_nonneg, abs_of_nonpos, h0, Real.cosh_neg]
          _ ≤ Real.cosh ((n : ℝ) * h) := Real.cosh_le_cosh.mpr
              (by rw [abs_of_nonneg (abs_nonneg _),
                    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)]; exact harg_le)
          _ ≤ Real.exp ((n : ℝ) * h) := by
              rw [Real.cosh_eq]
              have hnn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
              linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn), Real.one_le_exp hnn]
      exact (deIntegrand_le_pi_div_two_mul_rpow_cosh hα0 hα1 hlam0 hτ _).trans
        (mul_le_mul_of_nonneg_left hcosh
          (mul_nonneg (half_pos Real.pi_pos).le (Real.rpow_pos_of_pos hlam0 (-α)).le))
    have hcard : ((Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) = 2 * (n : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hc : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [hc]; push_cast; ring
    calc (2 * Real.sin (α * Real.pi) / Real.pi) *
          (h * ∑ ℓ ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), deIntegrand α lam τ ((ℓ : ℝ) * h))
        ≤ (2 * Real.sin (α * Real.pi) / Real.pi) *
            (h * ((2 * (n : ℝ) + 1) * (Real.pi / 2 * lam ^ (-α) * Real.exp ((n : ℝ) * h)))) := by
          gcongr
          simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using Finset.sum_le_sum hterm
      _ = Real.sin (α * Real.pi) *
            (lam ^ (-α) * ((2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h))) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ 1 * (lam ^ (-α) * ((2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h))) := by
          exact mul_le_mul_of_nonneg_right hsin_le (by
            have := Real.rpow_pos_of_pos hlam0 (-α); positivity)
      _ = _ := one_mul _
  have hrpow_le : lam ^ (-α) ≤ Λ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hΛ hlam (neg_nonpos.mpr hα0.le)
  rw [scalarFracError_def]
  calc |lam ^ (-α) - scalarFracQuad α n n h (deIntegrand α lam τ)|
      ≤ lam ^ (-α) + scalarFracQuad α n n h (deIntegrand α lam τ) := by
        rw [abs_sub_le_iff]; constructor <;> linarith [(Real.rpow_pos_of_pos hlam0 (-α)).le]
    _ ≤ lam ^ (-α) + lam ^ (-α) * ((2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h)) := by
        linarith
    _ = lam ^ (-α) * (1 + (2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h)) := by ring
    _ ≤ Λ ^ (-α) * (1 + (2 * (n : ℝ) + 1) * h * Real.exp ((n : ℝ) * h)) := by
        exact mul_le_mul_of_nonneg_right hrpow_le (by positivity)

private lemma exp_neg_div_two_sinh_le_step {d_min d μ : ℝ} {n : ℕ}
    (hd_min : 0 < d_min) (hd : d_min ≤ d) (hμ : 0 < μ)
    (hn : μ * Real.exp 1 ≤ 4 * d_min * (n : ℝ)) :
    let h := deStepSize d_min μ n
    Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) ≤
      (1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1))⁻¹ *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min * (n : ℝ) / μ)) := by
  intro h
  have hh : 0 < h := deStepSize_pos hd_min hμ hn
  have hn_pos : 0 < (n : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hμ (Real.exp_pos 1)) hn) (by positivity)
  set x := 4 * d_min * (n : ℝ) / μ
  have hx_ge : Real.exp 1 ≤ x := (le_div_iff₀ hμ).mpr (by linarith)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge
  have hlog_pos : 0 < Real.log x := by
    have : 1 ≤ Real.log x := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hx_ge; linarith
  have hlog_le : Real.log x ≤ x / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
    rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1; linarith
  set y := Real.pi * d / h
  have h2y_eq : 2 * y = 2 * Real.pi * d * (n : ℝ) / Real.log x := by
    dsimp [y, h, x]; rw [deStepSize_apply]; field_simp [hn_pos.ne', hlog_pos.ne']
  have h2y_ge_min : 2 * Real.pi * d_min * (n : ℝ) / Real.log x ≤ 2 * y := by
    rw [h2y_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hn_pos.le)
      hlog_pos.le
  have h2y_ge : Real.pi / 2 * μ * Real.exp 1 ≤ 2 * y := by
    refine le_trans ?_ h2y_ge_min
    rw [le_div_iff₀ hlog_pos]
    refine (mul_le_mul_of_nonneg_left hlog_le
      (mul_pos (mul_pos (half_pos Real.pi_pos) hμ) (Real.exp_pos 1)).le).trans_eq ?_
    dsimp [x]; field_simp [hμ.ne', (Real.exp_pos 1).ne']; ring
  have hrewrite : Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) =
      (1 - Real.exp (-2 * y))⁻¹ * Real.exp (-2 * y) := by
    rw [show -Real.pi * d / h = -y by dsimp [y]; ring, Real.sinh_eq]
    have hden_eq : 2 * ((Real.exp y - Real.exp (-y)) / 2) =
        Real.exp y * (1 - Real.exp (-2 * y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show y + -2 * y = -y by ring]; ring
    rw [hden_eq, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    calc Real.exp (-y) * (Real.exp (-y) * (1 - Real.exp (-2 * y))⁻¹)
        = (1 - Real.exp (-2 * y))⁻¹ * (Real.exp (-y) * Real.exp (-y)) := by ring
      _ = (1 - Real.exp (-2 * y))⁻¹ * Real.exp (-2 * y) := by rw [← Real.exp_add]; congr 2; ring
  have hden_pos : 0 < 1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      have := mul_pos (mul_pos (half_pos Real.pi_pos) hμ) (Real.exp_pos 1); linarith))
  have hden_le : 1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1) ≤ 1 - Real.exp (-2 * y) := by
    linarith [Real.exp_le_exp.mpr (show -2 * y ≤ -(Real.pi / 2) * μ * Real.exp 1 by linarith)]
  have hneg_eq : -2 * y = -2 * Real.pi * d * (n : ℝ) / Real.log x := by
    have := congr_arg Neg.neg h2y_eq; simpa [neg_div, neg_mul] using this
  rw [hrewrite, ← hneg_eq]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hden_le) (Real.exp_pos _).le

private lemma tendsto_nat_sq_mul_exp_neg_mul_deSn {r c₂ b : ℝ} (hr0 : 0 < r) (hc₂ : 0 < c₂)
    (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-b * deSn r c₂ n)) atTop (𝓝 0) := by
  have hc₁ : 0 < deC1 r := deC1_pos hr0
  have hsqrt_c₁ : 0 < Real.sqrt (deC1 r) := Real.sqrt_pos.mpr hc₁
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
    have htm := ht.const_mul (Real.sqrt c₂)
    rw [mul_zero] at htm
    refine htm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hc₂.le]; field_simp [Real.sqrt_pos.mpr hc₂]
  have hbound := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 : ℝ) (b * Real.sqrt (deC1 r))
    (mul_pos hb hsqrt_c₁)).comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
  filter_upwards [hlog_div.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hle hn
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hlog_pos : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
  have hsn_ge : Real.sqrt (deC1 r) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ deSn r c₂ n := by
    rw [deSn_apply, ← Real.sqrt_sq (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)),
      ← Real.sqrt_mul hc₁.le]
    have hpow4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [hpow4]
    refine Real.sqrt_le_sqrt ?_
    have hlog_le : Real.log (c₂ * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hle (Real.sqrt_pos.mpr hn_pos).le
      rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne', one_mul] at hmul
    have hdiv : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
      rw [le_div_iff₀ hlog_pos]
      calc Real.sqrt (n : ℝ) * Real.log (c₂ * (n : ℝ))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc deC1 r * Real.sqrt (n : ℝ) ≤ deC1 r * ((n : ℝ) / Real.log (c₂ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv hc₁.le
      _ = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by ring
  have hpow8 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hn_pos.le]; norm_num
  dsimp only [Function.comp_def]
  rw [hpow8]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  nlinarith

private lemma mul_div_mul_mul_le_of_le_one {lam d e₁ e₂ e₃ : ℝ} (hlam : lam⁻¹ ≤ 1)
    (hd : 0 < d) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) :
    lam⁻¹ * e₁ / d * e₂ * e₃ ≤ 1 * e₁ / d * e₂ * e₃ :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam he₁) hd.le) he₂) he₃

private lemma exp_L_factor_eq {p e₁ e₂ e₃ e₁₃ : ℝ} (d : ℝ) (hd : d ≠ 0)
    (h13 : e₁ * e₃ = e₁₃) :
    p * (e₁ / d * e₂ * e₃) = (p * (1 / d * e₂)) * e₁₃ := by
  rw [← h13]; field_simp [hd]

private lemma exp_R_factor_eq {p e₁ e₂ e₃ e₁₃ : ℝ} (d : ℝ) (hd : d ≠ 0)
    (h13 : e₁ * e₃ = e₁₃) :
    p * (1 * e₁ / d * e₂ * e₃) = (p * (1 / d * e₂)) * e₁₃ := by
  rw [← h13]; field_simp [hd]

/-- Uniform scalar error convergence across ALL $\lambda \ge 1$ using a single $\lambda$-independent
step size $h_n = \mathrm{deUnifStepSize}\,\alpha\,r\,c\,n$: for any $c > 0$,
$c_{\mathrm{target}} < \min(2 / c,\, c + 2\sqrt{2})$, and $C > 0$, eventually in $n$
(uniformly in $\lambda \ge 1$),
$E_{n,n,h_n}(\lambda) \le C \exp(-c_{\mathrm{target}}\sqrt{\alpha}\,s_n)$. -/
theorem scalarFracError_deIntegrand_unif_eventually_le {α r c c_target C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (htarg : c_target < min (2 / c) (c + 2 * Real.sqrt 2)) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam →
      scalarFracError α n n (deUnifStepSize α r c n)
          (deIntegrand α lam (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) lam ≤
        C * Real.exp (-c_target * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  set c₂ := deC2 (deMu α) r
  set β : ℝ := max 4 (c + 1)
  have hβ_ge4 : 4 ≤ β := le_max_left 4 (c + 1)
  have hβ_gt_c : c < β := lt_of_lt_of_le (by linarith) (le_max_right 4 (c + 1))
  have hβ : 0 < β := by linarith
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hc₂ : 0 < c₂ := deC2_pos hμ hr0
  have hsqrt_α : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsn_top : Tendsto (deSn r c₂) atTop atTop := tendsto_deSn_atTop hr0 hc₂
  let τ : ℕ → ℝ := fun n ↦ Real.exp (c * deSn r c₂ n / Real.sqrt α)
  let Λ : ℕ → ℝ := fun n ↦ τ n * Real.exp (β * deSn r c₂ n / Real.sqrt α)
  let d_min : ℕ → ℝ := fun n ↦ deStripWidth r (Λ n) (τ n)
  let d_asy : ℕ → ℝ := fun n ↦ r * Real.pi * Real.sqrt α / (β * deSn r c₂ n)
  let d₁ : ℕ → ℝ := fun n ↦ deStripWidth r 1 (τ n)
  let d₁_asy : ℕ → ℝ := fun n ↦ r * Real.pi * Real.sqrt α / (c * deSn r c₂ n)
  have hΛ_ratio : Tendsto (fun n : ℕ ↦ Λ n / τ n) atTop atTop := by
    have ht := Real.tendsto_exp_atTop.comp ((hsn_top.const_mul_atTop hβ).atTop_div_const hsqrt_α)
    refine ht.congr' ?_
    filter_upwards with n; dsimp only [Function.comp_def, Λ, τ]; rw [mul_div_cancel_left₀ _
      (Real.exp_pos _).ne']
  have hnat_div_sn : Tendsto (fun n : ℕ ↦ (n : ℝ) / deSn r c₂ n) atTop atTop := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
    refine ((hsn_top.atTop_mul_atTop₀ hlog_top).atTop_div_const
      (deC1_pos hr0)).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hlog_p : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
      rw [deSn_apply,
        Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
    field_simp [(deC1_pos hr0).ne', hsn_pos.ne', hlog_p.ne']
    rw [hsn_sq, div_mul_cancel₀ _ hlog_p.ne', mul_comm]
  have hd_min_ratio : Tendsto (fun n : ℕ ↦ d_min n / d_asy n) atTop (𝓝 1) := by
    refine (tendsto_deStripWidth_div_of_tendsto_div hr0
      (Eventually.of_forall fun _ ↦ Real.exp_pos _) hΛ_ratio).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    dsimp only [d_min, d_asy, Λ, τ]
    rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', Real.log_exp]
    congr 1; field_simp [hsqrt_α.ne', hsn_pos.ne']
  have harg_asy_top : Tendsto (fun n : ℕ ↦ 4 * d_asy n * (n : ℝ) / deMu α) atTop atTop :=
    (hnat_div_sn.const_mul_atTop
      (show 0 < 4 * r * Real.pi * Real.sqrt α / (β * deMu α) by positivity)).congr
      fun n ↦ by dsimp [d_asy]; ring
  have harg_top : Tendsto (fun n : ℕ ↦ 4 * d_min n * (n : ℝ) / deMu α) atTop atTop := by
    refine (hd_min_ratio.pos_mul_atTop zero_lt_one harg_asy_top).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hd_asy_pos : 0 < d_asy n := by have := deSn_pos hr0 hc₂ hn'; dsimp [d_asy]; positivity
    field_simp [hd_asy_pos.ne', hμ.ne']
  have hlog_min_top : Tendsto (fun n : ℕ ↦ Real.log (4 * d_min n * (n : ℝ) / deMu α))
      atTop atTop := Real.tendsto_log_atTop.comp harg_top
  have hlog_c2_div : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) /
      Real.log (4 * d_min n * (n : ℝ) / deMu α)) atTop (𝓝 2) := by
    have hlog_asy_top := Real.tendsto_log_atTop.comp harg_asy_top
    have hlog_diff : Tendsto (fun n : ℕ ↦ Real.log (d_min n / d_asy n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hd_min_ratio
    have hden_ratio : Tendsto (fun n : ℕ ↦
        Real.log (4 * d_asy n * (n : ℝ) / deMu α) / Real.log (4 * d_min n * (n : ℝ) / deMu α))
        atTop (𝓝 1) := by
      have hinner : Tendsto (fun n : ℕ ↦ Real.log (4 * d_min n * (n : ℝ) / deMu α) /
          Real.log (4 * d_asy n * (n : ℝ) / deMu α)) atTop (𝓝 1) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_diff.div_atTop hlog_asy_top)
        rw [add_zero] at ht
        refine ht.congr' ?_
        filter_upwards [hlog_asy_top.eventually_gt_atTop 0, harg_asy_top.eventually_gt_atTop 0,
          eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hlog_p harg_p hn
        dsimp only [Function.comp_def] at hlog_p ⊢
        have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
        have hd_asy_pos : 0 < d_asy n := by have := deSn_pos hr0 hc₂ hn'; dsimp [d_asy]; positivity
        have hd_pos : 0 < d_min n := deStripWidth_pos hr0 _ _
        have harg_eq : 4 * d_min n * (n : ℝ) / deMu α =
            (4 * d_asy n * (n : ℝ) / deMu α) * (d_min n / d_asy n) := by
          field_simp [hd_asy_pos.ne', hμ.ne']
        rw [harg_eq, Real.log_mul harg_p.ne' (div_pos hd_pos hd_asy_pos).ne',
          one_add_div hlog_p.ne']
      simpa only [inv_one] using (hinner.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
    have hlog_asy_c2 : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ)) /
        Real.log (4 * d_asy n * (n : ℝ) / deMu α)) atTop (𝓝 2) := by
      refine (tendsto_log_div_log_sn_const hr0 hc₂ (div_pos hsqrt_α hβ)).congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
      have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
      have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
      congr 2; dsimp [d_asy, c₂]; rw [deC2_apply]; field_simp [hμ.ne', hβ.ne', hsn_pos.ne']
    have hm := hlog_asy_c2.mul hden_ratio
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [hlog_asy_top.eventually_gt_atTop 0] with n hlog_p
    dsimp only [Function.comp_def] at hlog_p
    exact div_mul_div_cancel₀ hlog_p.ne'
  have hd₁_ratio : Tendsto (fun n : ℕ ↦ d₁ n / d₁_asy n) atTop (𝓝 1) := by
    have hτ_top : Tendsto τ atTop atTop :=
      Real.tendsto_exp_atTop.comp ((hsn_top.const_mul_atTop hc).atTop_div_const hsqrt_α)
    refine (tendsto_dePrincipalPole_one_im_div_atTop_tau.comp hτ_top).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    dsimp only [Function.comp_def, d₁, d₁_asy, τ]
    rw [deStripWidth_apply, Real.log_exp]
    field_simp [hr0.ne', Real.pi_ne_zero, hc.ne', hsn_pos.ne', hsqrt_α.ne']
  let θ : ℕ → ℝ := fun n ↦
    (1 / (1 + 2 * (Real.pi * Real.sqrt α / (c * deSn r c₂ n)) ^ 2)) *
      (Real.log (c₂ * (n : ℝ)) / (2 * Real.log (4 * d_min n * (n : ℝ) / deMu α)))
  have hθ_lim : Tendsto θ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (1 + 2 * (Real.pi * Real.sqrt α / (c * deSn r c₂ n)) ^ 2))
        atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x := Real.pi * Real.sqrt α)).div_atTop
        (hsn_top.const_mul_atTop hc)
      simpa only [one_div, sq, zero_mul, mul_zero, add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((h0.pow 2).const_mul 2)).inv₀
          (by norm_num : (1 : ℝ) + 2 * 0 ^ 2 ≠ 0)
    have h2 : Tendsto (fun n : ℕ ↦
        Real.log (c₂ * (n : ℝ)) / (2 * Real.log (4 * d_min n * (n : ℝ) / deMu α)))
        atTop (𝓝 1) := by
      have h2' := hlog_c2_div.div_const (2 : ℝ)
      rw [div_self two_ne_zero] at h2'
      exact h2'.congr fun n ↦ by ring
    simpa only [one_mul] using h1.mul h2
  have hc_mid_gt : c_target < min (2 / c) (c + 2 * Real.sqrt 2) := htarg
  set c_mid : ℝ := (c_target + min (2 / c) (c + 2 * Real.sqrt 2)) / 2
  have hc_mid_pos_gap : 0 < c_mid - c_target := by dsimp [c_mid]; linarith
  have hc_mid_lt1 : c_mid < 2 / c := by
    dsimp [c_mid]; linarith [min_le_left (2 / c) (c + 2 * Real.sqrt 2)]
  have hc_mid_lt2 : c_mid < c + 2 * Real.sqrt 2 := by
    dsimp [c_mid]; linarith [min_le_right (2 / c) (c + 2 * Real.sqrt 2)]
  have hrate1_lim : Tendsto (fun n : ℕ ↦ (d₁ n / d₁_asy n) *
      (Real.log (c₂ * (n : ℝ)) / Real.log (4 * d_min n * (n : ℝ) / deMu α)) / c)
      atTop (𝓝 (2 / c)) := by
    have ht := (hd₁_ratio.mul hlog_c2_div).div_const c
    rw [one_mul] at ht
    exact ht.congr fun n ↦ by ring
  have hrate2_lim : Tendsto (fun n : ℕ ↦ c + 2 * Real.sqrt (2 * θ n))
      atTop (𝓝 (c + 2 * Real.sqrt 2)) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hθ_lim.const_mul 2)
    simpa only [Function.comp_def, mul_one] using tendsto_const_nhds.add (hs.const_mul 2)
  have hdn_div_sn_top : Tendsto (fun n : ℕ ↦ d_min n * (n : ℝ) / deSn r c₂ n) atTop atTop := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (c₂ * (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)
    have hmul := (hd_min_ratio.pos_mul_atTop zero_lt_one hlog_top).const_mul_atTop
      (show 0 < Real.sqrt α / (2 * Real.pi * β) by positivity)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
    have hlog_p : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    have hd_asy_pos : 0 < d_asy n := by dsimp [d_asy]; positivity
    have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
      rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le) hlog_p.le)]
    have hc1 : 2 * Real.pi ^ 2 * r * (n : ℝ) = Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2 := by
      rw [← deC1_apply, hsn_sq, mul_div_cancel₀ _ hlog_p.ne']
    dsimp only [d_asy] at hd_asy_pos ⊢
    field_simp [hd_asy_pos.ne', Real.pi_ne_zero, hβ.ne', hsn_pos.ne']
    rw [show d_min n * deSn r c₂ n ^ 2 * Real.log (c₂ * (n : ℝ)) =
        d_min n * (Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2) by ring, ← hc1]
    ring
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα1)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  let K_dis : ℝ := (2 * Real.sin (α * Real.pi) / Real.pi) * (1 / (α * (1 - α))) *
    deStripBoundConst r * (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))⁻¹
  let K_L : ℝ := (2 * Real.sin (α * Real.pi) / Real.pi) *
    (1 / (2 * α) * Real.exp (α * Real.pi / 2))
  let K_R : ℝ := (2 * Real.sin (α * Real.pi) / Real.pi) *
    (1 / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2))
  have hK_dis : 0 ≤ K_dis := by
    have hdc := deStripBoundConst_pos hr0 hr1
    have hexp : Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1) < 1 := Real.exp_lt_one_iff.mpr
      (by have := mul_pos (mul_pos (half_pos Real.pi_pos) hμ) (Real.exp_pos 1); linarith)
    positivity
  have hK_L : 0 ≤ K_L := by positivity
  have hK_R : 0 ≤ K_R := by positivity
  have hK_poly : ∀ᶠ n : ℕ in atTop,
      (1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
        (2 * Real.pi * r * (n : ℝ) / deMu α)) *
        Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n) ≤ C := by
    have hgap_cut : 0 < (c + β - c_target) * Real.sqrt α := by
      have : c_target < c + 2 * Real.sqrt 2 := lt_of_lt_of_le htarg (min_le_right _ _)
      have : 2 * Real.sqrt 2 < 4 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_pos (by linarith) hsqrt_α
    have hev0 : Tendsto (fun n : ℕ ↦
        Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n)) atTop (𝓝 0) :=
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ)
        ((c + β - c_target) * Real.sqrt α) hgap_cut).comp hsn_top).congr fun n ↦ by
          dsimp only [Function.comp_def]; rw [Real.rpow_zero, one_mul, neg_mul]; congr 2; ring
    have hpoly_all : Tendsto (fun n : ℕ ↦
        (1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
          (2 * Real.pi * r * (n : ℝ) / deMu α)) *
          Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n)) atTop (𝓝 0) := by
      have h2 := hev0.add ((tendsto_nat_sq_mul_exp_neg_mul_deSn hr0 hc₂ hgap_cut).const_mul
        (3 * (2 * Real.pi * r / deMu α) ^ 2))
      rw [mul_zero, add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hexp : 0 ≤ Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n) :=
        (Real.exp_pos _).le
      have hbound_poly : 1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
          (2 * Real.pi * r * (n : ℝ) / deMu α) ≤
          1 + 3 * (2 * Real.pi * r / deMu α) ^ 2 * (n : ℝ) ^ 2 := by
        have hsq_p : (2 * (n : ℝ) + 1) * (n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
        have hc2_nn : 0 ≤ (2 * Real.pi * r / deMu α) ^ 2 := sq_nonneg _
        calc 1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
              (2 * Real.pi * r * (n : ℝ) / deMu α)
            = 1 + (2 * Real.pi * r / deMu α) ^ 2 * ((2 * (n : ℝ) + 1) * (n : ℝ)) := by ring
          _ ≤ 1 + (2 * Real.pi * r / deMu α) ^ 2 * (3 * (n : ℝ) ^ 2) := by gcongr
          _ = 1 + 3 * (2 * Real.pi * r / deMu α) ^ 2 * (n : ℝ) ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_right hbound_poly hexp).trans_eq (by ring)
    exact hpoly_all (Iic_mem_nhds hC)
  have hmid_exp : ∀ᶠ n : ℕ in atTop,
      (K_dis + K_L + K_R) * Real.exp (-(c_mid - c_target) * Real.sqrt α * deSn r c₂ n) ≤ C := by
    have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ)
      ((c_mid - c_target) * Real.sqrt α) (mul_pos hc_mid_pos_gap hsqrt_α)).comp
      hsn_top).const_mul (K_dis + K_L + K_R)
    rw [mul_zero] at h0
    have h1 : ∀ᶠ n : ℕ in atTop,
        (K_dis + K_L + K_R) * (deSn r c₂ n ^ (0 : ℝ) *
          Real.exp (-((c_mid - c_target) * Real.sqrt α) * deSn r c₂ n)) ≤ C :=
      h0 (Iic_mem_nhds hC)
    filter_upwards [h1] with n hn
    rw [Real.rpow_zero, one_mul,
      show -((c_mid - c_target) * Real.sqrt α) * deSn r c₂ n =
        -(c_mid - c_target) * Real.sqrt α * deSn r c₂ n by ring] at hn
    exact hn
  have hL_tail_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * Real.sqrt α * deSn r c₂ n) -
        4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) ≤
        Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
    have hdn_ge := (hdn_div_sn_top.const_mul_atTop
      (show 0 < 2 * α * Real.pi / deMu α by positivity)).eventually_ge_atTop
      ((c_mid - c) * Real.sqrt α)
    filter_upwards [hdn_ge, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn_tail hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    refine Real.exp_le_exp.mpr ?_
    have hn_tail' : (c_mid - c) * Real.sqrt α ≤
        (2 * α * Real.pi / deMu α * (d_min n * (n : ℝ))) / deSn r c₂ n := by
      simpa only [mul_div_assoc] using hn_tail
    have h1 : (c_mid - c) * Real.sqrt α * deSn r c₂ n ≤
        2 * α * Real.pi / deMu α * (d_min n * (n : ℝ)) := (le_div_iff₀ hsn_pos).mp hn_tail'
    linarith [show 4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α =
        2 * α * Real.pi / deMu α * (d_min n * (n : ℝ)) by ring]
  have hR_tail_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α -
        4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) ≤
        Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
    have h1mα : 0 < 1 - α := by linarith
    have hdn_ge := (hdn_div_sn_top.const_mul_atTop
      (show 0 < 2 * (1 - α) * Real.pi / deMu α by positivity)).eventually_ge_atTop
      ((1 - α) * c / Real.sqrt α + c_mid * Real.sqrt α)
    filter_upwards [hdn_ge, eventually_gt_atTop (Nat.ceil (1 / c₂) + 1)] with n hn_tail hn
    have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
    have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
    refine Real.exp_le_exp.mpr ?_
    have hn_tail' : (1 - α) * c / Real.sqrt α + c_mid * Real.sqrt α ≤
        (2 * (1 - α) * Real.pi / deMu α * (d_min n * (n : ℝ))) / deSn r c₂ n := by
      simpa only [mul_div_assoc] using hn_tail
    have h1 : ((1 - α) * c / Real.sqrt α + c_mid * Real.sqrt α) * deSn r c₂ n ≤
        2 * (1 - α) * Real.pi / deMu α * (d_min n * (n : ℝ)) := (le_div_iff₀ hsn_pos).mp hn_tail'
    nlinarith [show 4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α =
        2 * (1 - α) * Real.pi / deMu α * (d_min n * (n : ℝ)) by ring,
      show (1 - α) * c * deSn r c₂ n / Real.sqrt α =
        (1 - α) * c / Real.sqrt α * deSn r c₂ n by ring]
  filter_upwards [eventually_gt_atTop (Nat.ceil (1 / c₂) + 1),
    harg_top.eventually_ge_atTop (Real.exp 1),
    hlog_min_top.eventually_ge_atTop (Real.arsinh (1 / (α * Real.pi))),
    hlog_min_top.eventually_ge_atTop (Real.arsinh (1 / ((1 - α) * Real.pi))),
    hlog_min_top.eventually_gt_atTop 0,
    hrate1_lim.eventually (lt_mem_nhds hc_mid_lt1),
    hrate2_lim.eventually (lt_mem_nhds hc_mid_lt2),
    hθ_lim.eventually (lt_mem_nhds zero_lt_one),
    hK_poly, hmid_exp, hL_tail_ev, hR_tail_ev]
    with n hn hstep_cond hL_ars hR_ars hlog_min_pos hrate1 hrate2
      hθ_pos hcut_bd hmid_bd hL_tail hR_tail
  have hn' : 1 / c₂ < (n : ℝ) := Nat.lt_of_ceil_lt (by omega : Nat.ceil (1 / c₂) < n)
  have hn_pos : (0 : ℝ) < n := (div_pos one_pos hc₂).trans hn'
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  have hsn_pos : 0 < deSn r c₂ n := deSn_pos hr0 hc₂ hn'
  have hlog_c2_pos : 0 < Real.log (c₂ * (n : ℝ)) := Real.log_pos ((div_lt_iff₀' hc₂).mp hn')
  have hd_min_pos : 0 < d_min n := deStripWidth_pos hr0 _ _
  have hstep_cond' : deMu α * Real.exp 1 ≤ 4 * d_min n * (n : ℝ) := by
    linarith [(le_div_iff₀ hμ).mp hstep_cond]
  have hh_pos : 0 < deUnifStepSize α r c n := by
    simpa only [deUnifStepSize_apply] using deStepSize_pos hd_min_pos hμ hstep_cond'
  have hτ_pos : 0 < τ n := Real.exp_pos _
  have hτ_gt1 : 1 < τ n := Real.one_lt_exp_iff.mpr (by positivity)
  have hΛ_pos : 0 < Λ n := mul_pos hτ_pos (Real.exp_pos _)
  have hτ2_le_Λ : τ n ^ 2 ≤ Λ n := by
    dsimp [Λ, τ]; rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ_gt_c.le hsn_pos.le)
        hsqrt_α.le)) (Real.exp_pos _).le
  intro lam hlam
  rcases le_or_gt (Λ n) lam with hlam_cut | hlam_le
  · -- Tail region: `Λ n ≤ lam`
    have h4d : 4 * d_min n ≤ 2 * Real.pi * r := by
      have hsub := deStripWidth_le_substrip hr0.le (Λ n) (τ n)
      change 4 * deStripWidth r (Λ n) (τ n) ≤ _; linarith
    have hh_le : deUnifStepSize α r c n ≤ 2 * Real.pi * r / deMu α := by
      rw [deUnifStepSize_apply, deStepSize_apply]
      have harg_le : 4 * d_min n * (n : ℝ) / deMu α ≤ 2 * Real.pi * r * (n : ℝ) / deMu α :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4d hn_pos.le) hμ.le
      have hlog_le : Real.log (4 * d_min n * (n : ℝ) / deMu α) ≤
          2 * Real.pi * r * (n : ℝ) / deMu α :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      exact (div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_eq (by
        field_simp [hn_pos.ne', hμ.ne'])
    have hexp_nh : Real.exp ((n : ℝ) * deUnifStepSize α r c n) ≤
        2 * Real.pi * r * (n : ℝ) / deMu α := by
      rw [deUnifStepSize_apply, deStepSize_apply, mul_div_cancel₀ _ hn_pos.ne',
        Real.exp_log (by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4d hn_pos.le) hμ.le
    have hΛ_rpow : Λ n ^ (-α) = Real.exp (-(c + β) * Real.sqrt α * deSn r c₂ n) := by
      dsimp [Λ, τ]
      rw [← Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
      field_simp [hsqrt_α.ne']; rw [hα_sq]
    refine (scalarFracError_deIntegrand_ge_cutoff_le hα0 hα1 hΛ_pos hlam_cut
      hτ_pos n hh_pos).trans ?_
    rw [hΛ_rpow]
    calc Real.exp (-(c + β) * Real.sqrt α * deSn r c₂ n) *
          (1 + (2 * (n : ℝ) + 1) * deUnifStepSize α r c n *
            Real.exp ((n : ℝ) * deUnifStepSize α r c n))
        ≤ Real.exp (-(c + β) * Real.sqrt α * deSn r c₂ n) *
            (1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
              (2 * Real.pi * r * (n : ℝ) / deMu α)) := by
          gcongr
      _ = (1 + (2 * (n : ℝ) + 1) * (2 * Real.pi * r / deMu α) *
            (2 * Real.pi * r * (n : ℝ) / deMu α)) *
            Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n) *
            Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) := by
          have hexp_eq : Real.exp (-(c + β) * Real.sqrt α * deSn r c₂ n) =
              Real.exp (-(c + β - c_target) * Real.sqrt α * deSn r c₂ n) *
                Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq]; ring
      _ ≤ C * Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) :=
          mul_le_mul_of_nonneg_right hcut_bd (Real.exp_pos _).le
  · -- Core spectral region: `1 ≤ lam < Λ n`
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    have hlam_le_Λ : lam ≤ Λ n := hlam_le.le
    set d := deStripWidth r lam (τ n)
    have hd_pos : 0 < d := deStripWidth_pos hr0 lam (τ n)
    have hd_ge_min : d_min n ≤ d := by
      dsimp [d_min, d]; rw [deStripWidth_apply, deStripWidth_apply]
      refine mul_le_mul_of_nonneg_left (dePrincipalPole_im_ge_of_abs_log_le hΛ_pos hτ_pos hlam0
        hτ_pos (by dsimp [Λ, τ]; exact (lt_mul_of_one_lt_right hτ_pos (Real.one_lt_exp_iff.mpr
          (by positivity))).ne') ?_) hr0.le
      have hlog_Λ : Real.log (Λ n / τ n) = β * deSn r c₂ n / Real.sqrt α := by
        dsimp [Λ, τ]; rw [mul_div_cancel_left₀ _ hτ_pos.ne', Real.log_exp]
      have hlog_Λ_pos : 0 < Real.log (Λ n / τ n) := by rw [hlog_Λ]; positivity
      rw [abs_of_pos hlog_Λ_pos, hlog_Λ, abs_le]
      have hlog_ge : -(c * deSn r c₂ n / Real.sqrt α) ≤ Real.log (lam / τ n) := by
        rw [Real.log_div hlam0.ne' hτ_pos.ne']
        have hlam_nn : 0 ≤ Real.log lam := Real.log_nonneg hlam
        have hτ_eq : Real.log (τ n) = c * deSn r c₂ n / Real.sqrt α := by
          dsimp [τ]; rw [Real.log_exp]
        linarith
      have hlog_le : Real.log (lam / τ n) ≤ β * deSn r c₂ n / Real.sqrt α := by
        calc Real.log (lam / τ n) ≤ Real.log (Λ n / τ n) :=
              Real.log_le_log (div_pos hlam0 hτ_pos)
                (div_le_div_of_nonneg_right hlam_le_Λ hτ_pos.le)
          _ = β * deSn r c₂ n / Real.sqrt α := hlog_Λ
      have hneg_le : -(β * deSn r c₂ n / Real.sqrt α) ≤ -(c * deSn r c₂ n / Real.sqrt α) := by
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hβ_gt_c.le hsn_pos.le) hsqrt_α.le
        linarith
      exact ⟨by linarith, hlog_le⟩
    have hq_const := quadError_deIntegrand_le_const_of_large_MN hα0 hα1 hlam0 hτ_pos hr0 hr1
      hd_pos (by dsimp [d]; rw [deStripWidth_apply]) n n hh_pos
      (by simpa only [deUnifStepSize_apply, deStepSize_apply,
        mul_div_cancel₀ _ hn_pos.ne'] using hL_ars)
      (by simpa only [deUnifStepSize_apply, deStepSize_apply,
        mul_div_cancel₀ _ hn_pos.ne'] using hR_ars)
    have hkk : Real.exp (-Real.pi * d / deUnifStepSize α r c n) /
        (2 * Real.sinh (Real.pi * d / deUnifStepSize α r c n)) ≤
        (1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))⁻¹ *
          Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α)) := by
      simpa only [deUnifStepSize_apply] using
        exp_neg_div_two_sinh_le_step hd_min_pos hd_ge_min hμ hstep_cond'
    have hdis_bound : (2 * Real.sin (α * Real.pi) / Real.pi) *
        (1 / (α * (1 - α)) * deStripBoundConst r * lam ^ (-α) *
          (Real.exp (-Real.pi * d / deUnifStepSize α r c n) /
            (2 * Real.sinh (Real.pi * d / deUnifStepSize α r c n)))) ≤
        K_dis * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
      have hdc : 0 < deStripBoundConst r := deStripBoundConst_pos hr0 hr1
      have hexp_main : lam ^ (-α) *
          Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α)) ≤
          Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
        rcases le_or_gt lam (τ n ^ 2) with hlow | hhigh
        · -- Subregion 1: `1 ≤ lam ≤ τ n ^ 2`
          have hlam_rpow1 : lam ^ (-α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith)
          have hd_ge_1 : d₁ n ≤ d := by
            dsimp [d₁, d]; rw [deStripWidth_apply, deStripWidth_apply]
            refine mul_le_mul_of_nonneg_left (dePrincipalPole_im_ge_of_abs_log_le one_pos hτ_pos
              hlam0 hτ_pos hτ_gt1.ne ?_) hr0.le
            rw [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hτ_gt1), abs_le]
            rw [Real.log_div hlam0.ne' hτ_pos.ne']
            have h1 : 0 ≤ Real.log lam := Real.log_nonneg hlam
            have h2 : Real.log lam ≤ 2 * Real.log (τ n) := by
              rw [sq] at hlow
              have hlog_sq := Real.log_le_log hlam0 hlow
              rw [Real.log_mul hτ_pos.ne' hτ_pos.ne'] at hlog_sq; linarith
            exact ⟨by linarith, by linarith⟩
          have hexp_eq : 2 * Real.pi * d₁ n * (n : ℝ) /
              Real.log (4 * d_min n * (n : ℝ) / deMu α) =
              ((d₁ n / d₁_asy n) *
                (Real.log (c₂ * (n : ℝ)) / Real.log (4 * d_min n * (n : ℝ) / deMu α)) / c) *
                (Real.sqrt α * deSn r c₂ n) := by
            have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
              rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le)
                hlog_c2_pos.le)]
            have hc1 : 2 * Real.pi ^ 2 * r * (n : ℝ) =
                Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2 := by
              rw [← deC1_apply, hsn_sq, mul_div_cancel₀ _ hlog_c2_pos.ne']
            have hd1_asy_pos : 0 < d₁_asy n := by dsimp [d₁_asy]; positivity
            dsimp [d₁_asy]
            field_simp [hd1_asy_pos.ne', hlog_min_pos.ne', hc.ne', hsqrt_α.ne', hsn_pos.ne',
              Real.pi_ne_zero, hr0.ne']
            congr 1
            rw [show 2 * Real.pi ^ 2 * d₁ n * (n : ℝ) * r =
                d₁ n * (2 * Real.pi ^ 2 * r * (n : ℝ)) by ring, hc1]
            ring
          have hmid_le : c_mid * Real.sqrt α * deSn r c₂ n ≤
              2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) := by
            have h1 : c_mid * (Real.sqrt α * deSn r c₂ n) ≤
                2 * Real.pi * d₁ n * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) := by
              rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hrate1.le (mul_pos hsqrt_α hsn_pos).le
            have h2 : 2 * Real.pi * d₁ n * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) ≤
                2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd_ge_1 (by positivity)) hn_pos.le)
                hlog_min_pos.le
            linarith
          have hneg_mid : -2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) ≤
              -c_mid * Real.sqrt α * deSn r c₂ n := by
            simpa only [neg_div, neg_mul] using neg_le_neg hmid_le
          calc lam ^ (-α) * Real.exp (-2 * Real.pi * d * (n : ℝ) /
                Real.log (4 * d_min n * (n : ℝ) / deMu α))
              ≤ 1 * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) :=
                mul_le_mul hlam_rpow1 (Real.exp_le_exp.mpr hneg_mid) (Real.exp_pos _).le zero_le_one
            _ = _ := one_mul _
        · -- Subregion 2: `τ n ^ 2 < lam ≤ Λ n`
          set u := Real.sqrt α * Real.log (lam / τ n) / deSn r c₂ n
          have hτ2_eq : τ n ^ 2 = τ n * Real.exp (c * deSn r c₂ n / Real.sqrt α) := by
            dsimp [τ]; rw [sq, ← Real.exp_add]
          have hlam_gt_τ : τ n < lam :=
            lt_of_le_of_lt (by rw [sq]; exact le_mul_of_one_le_right hτ_pos.le hτ_gt1.le) hhigh
          have hlog_u_gt : c * deSn r c₂ n / Real.sqrt α < Real.log (lam / τ n) := by
            have hdiv : Real.exp (c * deSn r c₂ n / Real.sqrt α) < lam / τ n := by
              rw [lt_div_iff₀ hτ_pos, mul_comm]; exact hτ2_eq ▸ hhigh
            rw [← Real.log_exp (c * deSn r c₂ n / Real.sqrt α)]
            exact Real.log_lt_log (Real.exp_pos _) hdiv
          have hc_lt_u : c < u := by
            dsimp [u]
            rw [lt_div_iff₀ hsn_pos]
            have h1 := mul_lt_mul_of_pos_left hlog_u_gt hsqrt_α
            have h2 : Real.sqrt α * (c * deSn r c₂ n / Real.sqrt α) = c * deSn r c₂ n := by
              field_simp [hsqrt_α.ne']
            linarith
          have hu_pos : 0 < u := hc.trans hc_lt_u
          have hlam_rpow_eq : lam ^ (-α) = Real.exp (-(c + u) * Real.sqrt α * deSn r c₂ n) := by
            have hlam_eq : lam = Real.exp ((c + u) * deSn r c₂ n / Real.sqrt α) := by
              have hlog_eq : Real.log lam = (c + u) * deSn r c₂ n / Real.sqrt α := by
                have hdiv : Real.log (lam / τ n) = u * deSn r c₂ n / Real.sqrt α := by
                  dsimp [u]; field_simp [hsn_pos.ne', hsqrt_α.ne']
                rw [Real.log_div hlam0.ne' hτ_pos.ne'] at hdiv
                have hlogτ : Real.log (τ n) = c * deSn r c₂ n / Real.sqrt α := by
                  dsimp [τ]; rw [Real.log_exp]
                calc Real.log lam = Real.log (τ n) + (Real.log lam - Real.log (τ n)) := by ring
                  _ = c * deSn r c₂ n / Real.sqrt α + u * deSn r c₂ n / Real.sqrt α := by
                      rw [hdiv, hlogτ]
                  _ = (c + u) * deSn r c₂ n / Real.sqrt α := by ring
              rw [← Real.exp_log hlam0, hlog_eq]
            rw [hlam_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1; have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
            field_simp [hsqrt_α.ne']; rw [hα_sq]
          set ρ := Real.pi / Real.log (lam / τ n)
          set ρ₀ := Real.pi * Real.sqrt α / (c * deSn r c₂ n)
          have hρ_pos : 0 < ρ :=
            div_pos Real.pi_pos (Real.log_pos ((one_lt_div hτ_pos).mpr hlam_gt_τ))
          have hρ_le : ρ ≤ ρ₀ := by
            dsimp [ρ, ρ₀]
            have h1 : c * deSn r c₂ n / Real.sqrt α ≤ Real.log (lam / τ n) := hlog_u_gt.le
            exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1).trans_eq (by
              field_simp [hsqrt_α.ne', hc.ne', hsn_pos.ne'])
          have hd_lb : r * ρ / (1 + 2 * ρ₀ ^ 2) ≤ d := by
            have hbnd := (dePrincipalPole_im_bounds_of_gt hτ_pos hlam_gt_τ).1
            dsimp [d]; rw [deStripWidth_apply]
            have hden_le : 1 + 2 * ρ ^ 2 ≤ 1 + 2 * ρ₀ ^ 2 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hρ_pos.le hρ_le 2) (by norm_num : (0 : ℝ) ≤ 2))
            have h1 : ρ / (1 + 2 * ρ₀ ^ 2) ≤ ρ / (1 + 2 * ρ ^ 2) :=
              div_le_div_of_nonneg_left hρ_pos.le (by positivity) hden_le
            calc r * ρ / (1 + 2 * ρ₀ ^ 2) = r * (ρ / (1 + 2 * ρ₀ ^ 2)) := by ring
              _ ≤ r * (dePrincipalPole lam (τ n)).im :=
                  mul_le_mul_of_nonneg_left (h1.trans hbnd.le) hr0.le
          have hd_lb_u : (2 * θ n / u) * Real.sqrt α * deSn r c₂ n ≤
              2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) := by
            have hsn_sq : deSn r c₂ n ^ 2 = deC1 r * (n : ℝ) / Real.log (c₂ * (n : ℝ)) := by
              rw [deSn_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (deC1_pos hr0).le hn_pos.le)
                hlog_c2_pos.le)]
            have hc1 : 2 * Real.pi ^ 2 * r * (n : ℝ) =
                Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2 := by
              rw [← deC1_apply, hsn_sq, mul_div_cancel₀ _ hlog_c2_pos.ne']
            have hlog_div_eq : Real.log (lam / τ n) = u * deSn r c₂ n / Real.sqrt α := by
              dsimp [u]; field_simp [hsn_pos.ne', hsqrt_α.ne']
            have h_rhs : (2 * θ n / u) * Real.sqrt α * deSn r c₂ n =
                2 * Real.pi * (r * ρ / (1 + 2 * ρ₀ ^ 2)) * (n : ℝ) /
                  Real.log (4 * d_min n * (n : ℝ) / deMu α) := by
              dsimp [θ, ρ, ρ₀]; rw [hlog_div_eq]
              have hden1 :
                  (1 : ℝ) + 2 * (Real.pi * Real.sqrt α / (c * deSn r c₂ n)) ^ 2 ≠ 0 := by
                positivity
              field_simp [hu_pos.ne', hsn_pos.ne', hsqrt_α.ne', hlog_min_pos.ne', hden1]
              congr 1
              rw [show deSn r c₂ n ^ 2 * Real.log (c₂ * (n : ℝ)) =
                  Real.log (c₂ * (n : ℝ)) * deSn r c₂ n ^ 2 by ring, ← hc1]
              ring
            exact h_rhs ▸ div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_lb
                (by positivity)) hn_pos.le) hlog_min_pos.le
          have ham_gm : 2 * Real.sqrt (2 * θ n) ≤ u + 2 * θ n / u := by
            have hsq := sq_nonneg (u - Real.sqrt (2 * θ n))
            have h2θ : Real.sqrt (2 * θ n) ^ 2 = 2 * θ n := Real.sq_sqrt (by positivity)
            have hexp : (u - Real.sqrt (2 * θ n)) ^ 2 =
                u * u - 2 * Real.sqrt (2 * θ n) * u + Real.sqrt (2 * θ n) ^ 2 := by ring
            have hmul : 2 * Real.sqrt (2 * θ n) * u ≤ u * u + 2 * θ n := by
              linarith [hsq, h2θ, hexp]
            have hdiv := (le_div_iff₀ hu_pos).mpr hmul
            rw [add_div, mul_div_cancel_right₀ _ hu_pos.ne'] at hdiv
            exact hdiv
          have hcomb_rate : c_mid ≤ c + u + 2 * θ n / u := by linarith
          have hneg_u : -2 * Real.pi * d * (n : ℝ) / Real.log (4 * d_min n * (n : ℝ) / deMu α) ≤
              -(2 * θ n / u) * Real.sqrt α * deSn r c₂ n := by
            simpa only [neg_div, neg_mul] using neg_le_neg hd_lb_u
          calc lam ^ (-α) * Real.exp (-2 * Real.pi * d * (n : ℝ) /
                Real.log (4 * d_min n * (n : ℝ) / deMu α))
              = Real.exp (-(c + u) * Real.sqrt α * deSn r c₂ n) *
                  Real.exp (-2 * Real.pi * d * (n : ℝ) /
                    Real.log (4 * d_min n * (n : ℝ) / deMu α)) := by
                rw [hlam_rpow_eq]
            _ ≤ Real.exp (-(c + u) * Real.sqrt α * deSn r c₂ n) *
                  Real.exp (-(2 * θ n / u) * Real.sqrt α * deSn r c₂ n) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_u) (Real.exp_pos _).le
            _ = Real.exp (-(c + u + 2 * θ n / u) * Real.sqrt α * deSn r c₂ n) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
                refine Real.exp_le_exp.mpr ?_
                have := mul_le_mul_of_nonneg_right hcomb_rate (mul_pos hsqrt_α hsn_pos).le
                linarith
      have hpre_nn : 0 ≤ 2 * Real.sin (α * Real.pi) / Real.pi := by positivity
      have hmid_nn : 0 ≤ 1 / (α * (1 - α)) * deStripBoundConst r * lam ^ (-α) := by positivity
      calc (2 * Real.sin (α * Real.pi) / Real.pi) *
            (1 / (α * (1 - α)) * deStripBoundConst r * lam ^ (-α) *
              (Real.exp (-Real.pi * d / deUnifStepSize α r c n) /
                (2 * Real.sinh (Real.pi * d / deUnifStepSize α r c n))))
          ≤ (2 * Real.sin (α * Real.pi) / Real.pi) *
              (1 / (α * (1 - α)) * deStripBoundConst r * lam ^ (-α) *
                ((1 - Real.exp (-(Real.pi / 2) * deMu α * Real.exp 1))⁻¹ *
                  Real.exp (-2 * Real.pi * d * (n : ℝ) /
                    Real.log (4 * d_min n * (n : ℝ) / deMu α)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkk hmid_nn) hpre_nn
        _ = K_dis * (lam ^ (-α) *
              Real.exp (-2 * Real.pi * d * (n : ℝ) /
                Real.log (4 * d_min n * (n : ℝ) / deMu α))) := by
            dsimp [K_dis]; ring
        _ ≤ K_dis * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
            exact mul_le_mul_of_nonneg_left hexp_main hK_dis
    have hL_bound : (2 * Real.sin (α * Real.pi) / Real.pi) *
        deLeftTailBound (τ n) α n (deUnifStepSize α r c n) ≤
        K_L * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
      rw [deLeftTailBound_apply]
      have hτ_rpow : τ n ^ (-α) = Real.exp (-(c * Real.sqrt α * deSn r c₂ n)) := by
        dsimp [τ]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
        congr 1; field_simp [hsqrt_α.ne']; rw [hα_sq]
      have hexp_tail : Real.exp (-(α * Real.pi / 2) *
          Real.exp ((n : ℝ) * deUnifStepSize α r c n)) =
          Real.exp (-4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
        simpa only [deUnifStepSize_apply] using
          exp_neg_mul_exp_mul_deStepSize hd_min_pos hμ hn_nat_pos (α * Real.pi / 2)
      rw [hτ_rpow, hexp_tail]
      calc (2 * Real.sin (α * Real.pi) / Real.pi) *
            (Real.exp (-(c * Real.sqrt α * deSn r c₂ n)) / (2 * α) * Real.exp (α * Real.pi / 2) *
              Real.exp (-4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α))
          = K_L * Real.exp (-(c * Real.sqrt α * deSn r c₂ n) -
              4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
            have hexp_eq : Real.exp (-(c * Real.sqrt α * deSn r c₂ n)) *
                Real.exp (-4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) =
                Real.exp (-(c * Real.sqrt α * deSn r c₂ n) -
                  4 * (α * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
              rw [← Real.exp_add]; congr 1; ring
            dsimp [K_L]; exact exp_L_factor_eq (2 * α) (by positivity) hexp_eq
        _ ≤ K_L * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) :=
            mul_le_mul_of_nonneg_left hL_tail hK_L
    have hR_bound : (2 * Real.sin (α * Real.pi) / Real.pi) *
        deRightTailBound lam (τ n) α n (deUnifStepSize α r c n) ≤
        K_R * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
      rw [deRightTailBound_apply]
      have hlam_inv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
      have hτ_rpow : τ n ^ (1 - α) = Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α) := by
        dsimp [τ]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
      have hexp_tail : Real.exp (-((1 - α) * Real.pi / 2) *
          Real.exp ((n : ℝ) * deUnifStepSize α r c n)) =
          Real.exp (-4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
        simpa only [deUnifStepSize_apply] using
          exp_neg_mul_exp_mul_deStepSize hd_min_pos hμ hn_nat_pos ((1 - α) * Real.pi / 2)
      rw [hτ_rpow, hexp_tail]
      calc (2 * Real.sin (α * Real.pi) / Real.pi) *
            (lam⁻¹ * Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α) / (2 * (1 - α)) *
              Real.exp ((1 - α) * Real.pi / 2) *
              Real.exp (-4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α))
          ≤ (2 * Real.sin (α * Real.pi) / Real.pi) *
              (1 * Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α) / (2 * (1 - α)) *
                Real.exp ((1 - α) * Real.pi / 2) *
                Real.exp (-4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α)) :=
            mul_le_mul_of_nonneg_left (mul_div_mul_mul_le_of_le_one hlam_inv
              (by linarith : 0 < 2 * (1 - α)) (Real.exp_pos _).le (Real.exp_pos _).le
              (Real.exp_pos _).le) (by positivity)
        _ = K_R * Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α -
              4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
            have hexp_eq : Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α) *
                Real.exp (-4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) =
                Real.exp ((1 - α) * c * deSn r c₂ n / Real.sqrt α -
                  4 * ((1 - α) * Real.pi / 2) * d_min n * (n : ℝ) / deMu α) := by
              rw [← Real.exp_add]; congr 1; ring
            dsimp [K_R]; exact exp_R_factor_eq (2 * (1 - α)) (by linarith) hexp_eq
        _ ≤ K_R * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) :=
            mul_le_mul_of_nonneg_left hR_tail hK_R
    rw [scalarFracError_deIntegrand hα0 hα1 hlam0 hτ_pos n n (deUnifStepSize α r c n)]
    have hsin_nn : 0 ≤ 2 * Real.sin (α * Real.pi) / Real.pi := by positivity
    calc (2 * Real.sin (α * Real.pi) / Real.pi) *
          quadError n n (deUnifStepSize α r c n) (deIntegrand α lam (τ n))
        ≤ (2 * Real.sin (α * Real.pi) / Real.pi) *
            (1 / (α * (1 - α)) * deStripBoundConst r * lam ^ (-α) *
              (Real.exp (-Real.pi * d / deUnifStepSize α r c n) /
                (2 * Real.sinh (Real.pi * d / deUnifStepSize α r c n))) +
              deLeftTailBound (τ n) α n (deUnifStepSize α r c n) +
              deRightTailBound lam (τ n) α n (deUnifStepSize α r c n)) :=
          mul_le_mul_of_nonneg_left hq_const hsin_nn
      _ ≤ (K_dis + K_L + K_R) * Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) := by
          rw [mul_add, mul_add, add_mul, add_mul]
          exact add_le_add (add_le_add hdis_bound hL_bound) hR_bound
      _ = (K_dis + K_L + K_R) * Real.exp (-(c_mid - c_target) * Real.sqrt α * deSn r c₂ n) *
            Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) := by
          have hexp_eq : Real.exp (-c_mid * Real.sqrt α * deSn r c₂ n) =
              Real.exp (-(c_mid - c_target) * Real.sqrt α * deSn r c₂ n) *
                Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq, ← mul_assoc]
      _ ≤ C * Real.exp (-c_target * Real.sqrt α * deSn r c₂ n) :=
          mul_le_mul_of_nonneg_right hmid_bd (Real.exp_pos _).le

/-- **Master Uniform DE Operator Convergence Theorem**: for any $\alpha \in (0, 1)$, $r \in (0, 1)$,
$c > 0$, $c_{\mathrm{target}} < \min(2/c, c + 2\sqrt{2})$, and $C > 0$, there exists an index
$N_0 \in \mathbb{N}$ independent of the Hilbert space $\mathcal{H}$ and of the unbounded
self-adjoint operator $\mathcal{L}$ (depending only on $\alpha, r, c, c_{\mathrm{target}}, C$) such
that for all $n \ge N_0$ and every self-adjoint $\mathcal{L} : \mathcal{H} \to_L \mathcal{H}$
with $\sigma(\mathcal{L}) \subseteq [1, +\infty)$,
$E_{n,n,h_n}(\mathcal{L}) \le C \exp(-c_{\mathrm{target}}\sqrt{\alpha}\,s_n)$. -/
theorem opFracError_deScaledTransform_exp_tau_eventually_le {α r c c_target C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (htarg : c_target < min (2 / c) (c + 2 * Real.sqrt 2)) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1),
        opFracError L hL hL_lb α n n (deUnifStepSize α r c n)
            (deScaledTransform (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) ≤
          C * Real.exp (-c_target * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (scalarFracError_deIntegrand_unif_eventually_le hα0 hα1 hr0 hr1 hc htarg hC)
  refine ⟨N₀, fun n hn {H} _ _ _ {L} hL hL_lb ↦ ?_⟩
  refine opFracError_le_of_scalarFracError_le hL hL_lb hα0.le n n (deUnifStepSize α r c n)
    (deScaledTransform (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) fun lam hlam ↦ ?_
  rw [show transformedIntegrand (scalarResolventIntegrand α lam)
      (deScaledTransform (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α))) =
      deIntegrand α lam (Real.exp (c * deSn r (deC2 (deMu α) r) n / Real.sqrt α)) from
    funext (transformedIntegrand_deScaledTransform (Real.exp_pos _))]
  exact hN₀ n hn lam hlam

/-- Uniform DE operator convergence along $\tau^*$ (`deTauOpt`, $c = 3/10$) for any
$c_{\mathrm{target}} < \frac{3}{10} + 2\sqrt{2} \approx 3.1284$. -/
theorem opFracError_deScaledTransform_tauOpt_eventually_le {α r c_target C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (htarg : c_target < 3 / 10 + 2 * Real.sqrt 2) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1),
        opFracError L hL hL_lb α n n (deUnifStepSize α r (3 / 10) n)
            (deScaledTransform (deTauOpt α r n)) ≤
          C * Real.exp (-c_target * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  have hmin : c_target < min (2 / (3 / 10 : ℝ)) (3 / 10 + 2 * Real.sqrt 2) := by
    have : 3 / 10 + 2 * Real.sqrt 2 < 2 / (3 / 10 : ℝ) := by
      have : Real.sqrt 2 < 3 / 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact lt_min (htarg.trans this) htarg
  simpa only [deTauOpt_apply] using
    opFracError_deScaledTransform_exp_tau_eventually_le hα0 hα1 hr0 hr1
      (by norm_num : (0 : ℝ) < 3 / 10) hmin hC

/-- Explicit `` prefactor bound at $\tau^*$: eventually in $n$ (uniformly in
$\mathcal{H}$ and $\mathcal{L}$),
$E_{n,n,h_n}(\mathcal{L}) \le \overline{K}_\alpha \exp(-3\sqrt{\alpha}\,s_n)$. -/
theorem opFracError_deScaledTransform_tauOpt_le_prefactor {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1),
        opFracError L hL hL_lb α n n (deUnifStepSize α r (3 / 10) n)
            (deScaledTransform (deTauOpt α r n)) ≤
          deOpPrefactor α * Real.exp (-3 * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  have h3 : (3 : ℝ) < 3 / 10 + 2 * Real.sqrt 2 := by
    have : (14 / 10 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact opFracError_deScaledTransform_tauOpt_eventually_le hα0 hα1 hr0 hr1 h3
    (deOpPrefactor_pos hα0 hα1)

/-- Uniform DE operator convergence along the balanced scale $c = 2 - \sqrt{2}$, achieving the
Section 4.5 `` exponent $-3.3\sqrt{\alpha}\,s_n$ with prefactor $\overline{K}_\alpha$
rigorously under standard Lean axioms. -/
theorem opFracError_deScaledTransform_balanced_eventually_le {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_lb : L.HasLowerBound 1),
        opFracError L hL hL_lb α n n (deUnifStepSize α r (2 - Real.sqrt 2) n)
            (deScaledTransform (Real.exp ((2 - Real.sqrt 2) * deSn r (deC2 (deMu α) r) n /
              Real.sqrt α))) ≤
          deOpPrefactor α *
            Real.exp (-(33 / 10 : ℝ) * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hsqrt2_lt : Real.sqrt 2 < (15 / 10 : ℝ) := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hc : 0 < 2 - Real.sqrt 2 := by linarith
  have hbal : 2 / (2 - Real.sqrt 2) = 2 + Real.sqrt 2 := by
    have hmul : (2 - Real.sqrt 2) * (2 + Real.sqrt 2) = 2 := by linarith
    field_simp [hc.ne']; linarith
  have htarg : (33 / 10 : ℝ) <
      min (2 / (2 - Real.sqrt 2)) ((2 - Real.sqrt 2) + 2 * Real.sqrt 2) := by
    rw [hbal, show (2 - Real.sqrt 2) + 2 * Real.sqrt 2 = 2 + Real.sqrt 2 by ring, min_self]
    linarith
  exact opFracError_deScaledTransform_exp_tau_eventually_le hα0 hα1 hr0 hr1 hc htarg
    (deOpPrefactor_pos hα0 hα1)

/-- DE operator bound on `benchmarkOp` (``, L476, L1122). -/
theorem opFracError_benchmarkOp_deScaledTransform_le {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop,
      opFracError benchmarkOp isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp α n n
          (deUnifStepSize α r (3 / 10) n) (deScaledTransform (deTauOpt α r n)) ≤
        deOpPrefactor α * Real.exp (-3 * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  obtain ⟨N₀, hN₀⟩ := opFracError_deScaledTransform_tauOpt_le_prefactor hα0 hα1 hr0 hr1
  exact eventually_atTop.mpr ⟨N₀, fun n hn ↦
    hN₀ n hn isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp⟩

/-- DE operator bound on the genuinely unbounded operator `unboundedSeqOp` on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem opFracError_unboundedSeqOp_deScaledTransform_le {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop,
      opFracError unboundedSeqOp isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp α n n
          (deUnifStepSize α r (3 / 10) n) (deScaledTransform (deTauOpt α r n)) ≤
        deOpPrefactor α * Real.exp (-3 * Real.sqrt α * deSn r (deC2 (deMu α) r) n) := by
  obtain ⟨N₀, hN₀⟩ := opFracError_deScaledTransform_tauOpt_le_prefactor hα0 hα1 hr0 hr1
  exact eventually_atTop.mpr ⟨N₀, fun n hn ↦
    hN₀ n hn isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp⟩

end Papers.arxiv_2107_05860
