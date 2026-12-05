module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2101_05532.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Invariance Equation, Fraser Iteration, and Asymptotic Small-Parameter Regimes

Formalization of Section 5 of Eilertsen, Roussel, Schnell, and Walcher (`arXiv:2101.05532` v1,
`openMM1.tex`):

1. **Section 5.1 — Invariance equation and Fraser functional operator**:
   - Equivalence between the invariance equation $\dot{c}(s, \mathcal{C}(s)) = \mathcal{C}'(s)
     \dot{s}(s, \mathcal{C}(s))$ (eq. \eqref{eq:invar0}) and the Fraser functional equation
     (eq. \eqref{eq:invar}):
     $$
       \mathcal{C}(s) = \frac{k_1 e_T s (1 + \mathcal{C}'(s)) - k_0 \mathcal{C}'(s)}
         {(k_1 s + k_{-1})(1 + \mathcal{C}'(s)) + k_2}.
     $$
   - First iterate $\mathcal{C}_1(s)$ from $\mathcal{C}_0(s) = 0$ is the sQSSA / $c$-nullcline
     $w(s) = k_1 e_T s / (k_1 s + k_{-1} + k_2)$.
   - Formal limit $d\mathcal{C}/ds \to \infty$ of the Fraser operator recovers the $s$-nullcline
     $\mathcal{N}_s(s) = (k_1 e_T s - k_0) / (k_1 s + k_{-1})$, whose $s$-intercept is
     $\tilde{s} = k_0 / (k_1 e_T)$.
   - Rescaling only $e_T \mapsto \varepsilon e_T^*$ with $\mathcal{C}(s) = \chi_1(s) \varepsilon +
     O(\varepsilon^2)$ yields a differential equation $k_0 \chi_1'(s) = k_1 e_T^* s -
     \chi_1(s)(k_1 s + k_{-1} + k_2)$ rather than an algebraic equation (eq. line 585).
   - Rescaling $(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$ gives the $\varepsilon^0$
     invariance equation $[k_1 s (e_T - \zeta_0) - k_{-1} \zeta_0](1 + \zeta_0') = 0$
     (eq. \eqref{zeta0eq}).
2. **Section 5.2 — TFPV $(k_0, e_T)$ second-order expansion and error bound**:
   - Exact $O(\varepsilon^3)$ asymptotic expansion of the second Fraser iterate $\mathcal{C}_2(s)$
     along $(k_0, e_T) \mapsto \varepsilon (k_0^*, e_T^*)$ (eq. \eqref{eq:expank0eT}):
     $$
       \frac{\mathcal{C}_2(s)}{e_T^*} = \frac{s}{s + K_M} \varepsilon +
         \frac{K_M (s (k_2 e_T^* - k_0^*) - k_0^* K_M)}{k_1 (s + K_M)^4} \varepsilon^2 +
         O(\varepsilon^3).
     $$
   - Exact global maximization on $s \in [0, \infty)$ of the dimensionless error coefficient
     $\delta(s)$ (eq. \eqref{eq:delta}):
     - When $k_2 e_T \le k_0$, $\delta(s) \le \delta(0) = k_0 / (k_1 K_M^2) = \varepsilon^* / e_T$
       for all $s \ge 0$.
     - When $k_2 e_T > k_0$, $\delta(s) \le \max(\delta_m, \delta(0))$ for all $s \ge 0$,
       attaining $\delta_m = \frac{27 k_2 e_T (1 - \alpha)^4}{256 k_1 K_M^2}$ at
       $s_* = K_M \frac{k_2 e_T + 3 k_0}{3 (k_2 e_T - k_0)} > 0$ (eq. \eqref{def:deltam}).
     - Strict monotonicity and threshold bracketing of $\frac{27}{256} (1 - \alpha)^4 > \alpha$
       around $\alpha_* \in (0.0766, 0.0768)$ (paper's numerical value $0.0767$), and the bound
       $\delta_m < \frac{27}{256} \varepsilon_o$.
3. **Section 5.3 — TFPV $(k_0, k_2)$ and the equilibrium approximation (QEA)**:
   - Exact $O(\varepsilon^2)$ expansion along $(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$
     (eq. \eqref{eq:expank0k2}) showing the QEA is only accurate to $O(\varepsilon^0)$.
   - Ordering $w(s) < \mathcal{C}_{\mathrm{QEA}}(s)$ for all $s > 0$.
4. **Section 5.4 — TFPV $(k_0, k_1)$ and the linear regime**:
   - Exact $O(\varepsilon^3)$ expansion along $(k_0, k_1) \mapsto \varepsilon (k_0^*, k_1^*)$
     (eq. line 672) and recovery of the linear limiting law $\dot{s} = (k_0^* -
     k_2 e_T s / K_M^*) \varepsilon + O(\varepsilon^2)$ (eq. line 676).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.fraserOp`,
  `Papers.arxiv_2101_05532.ReactionRates.invarianceEq_iff_fraserOp`,
  `Papers.arxiv_2101_05532.ReactionRates.fraserOp_zero`,
  `Papers.arxiv_2101_05532.ReactionRates.fraserIterOne`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_fraserOp_atTop`: Section 5.1.
* `Papers.arxiv_2101_05532.ReactionRates.cNullclineDeriv`,
  `Papers.arxiv_2101_05532.ReactionRates.hasDerivAt_cNullcline`,
  `Papers.arxiv_2101_05532.ReactionRates.fraserIterTwo`,
  `Papers.arxiv_2101_05532.ReactionRates.fraserIterTwo_k0eT_expansion`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaError`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaMax`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaError_le_zero_of_k0_ge`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaError_le_max_of_k0_lt`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaError_attains_deltaMax`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaMax_gt_deltaZero_iff`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaThreshold_bounds`,
  `Papers.arxiv_2101_05532.ReactionRates.deltaMax_lt_const_mul_epsO`: Section 5.2.
* `Papers.arxiv_2101_05532.ReactionRates.fraserIterTwo_k0k2_expansion`,
  `Papers.arxiv_2101_05532.ReactionRates.invariance_k0k2_first_order_cancel`,
  `Papers.arxiv_2101_05532.ReactionRates.cNullcline_lt_qeaCurve`: Section 5.3.
* `Papers.arxiv_2101_05532.ReactionRates.fraserIterTwo_k0k1_expansion`,
  `Papers.arxiv_2101_05532.ReactionRates.sDot_k0k1_linear_limit`: Section 5.4.

## Source correspondence

* `openMM1.tex` §5.1, eqs. \eqref{eq:invar0}, \eqref{zeta0eq}, \eqref{eq:invar} (lines 576--617).
* `openMM1.tex` §5.2, eqs. \eqref{eq:expank0eT}--\eqref{def:deltam} (lines 618--655).
* `openMM1.tex` §5.3, eq. \eqref{eq:expank0k2} (lines 658--664).
* `openMM1.tex` §5.4, eqs. \eqref{eq:k0k1eps}--line 682 (lines 665--683).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Real Set Topology

namespace ReactionRates

/-! ### 1. Section 5.1: Invariance Equation and Fraser Functional Operator -/

/-- Fraser's functional operator (eq. \eqref{eq:invar}) mapping slope `m = dC/ds` at `s` to the
updated complex concentration value:
$(k_1 e_T s (1 + m) - k_0 m) / ((k_1 s + k_{-1}) (1 + m) + k_2)$. -/
noncomputable def fraserOp (r : ReactionRates) (s m : ℝ) : ℝ :=
  (r.k1 * r.eT * s * (1 + m) - r.k0 * m) / ((r.k1 * s + r.km1) * (1 + m) + r.k2)

theorem fraserOp_def (r : ReactionRates) :
    r.fraserOp = fun s m ↦
      (r.k1 * r.eT * s * (1 + m) - r.k0 * m) / ((r.k1 * s + r.km1) * (1 + m) + r.k2) := by rfl

@[simp, grind =]
theorem fraserOp_apply (r : ReactionRates) (s m : ℝ) :
    r.fraserOp s m =
      (r.k1 * r.eT * s * (1 + m) - r.k0 * m) / ((r.k1 * s + r.km1) * (1 + m) + r.k2) := by rfl

/-- **Section 5.1, eqs. \eqref{eq:invar0} & \eqref{eq:invar}**: Equivalence between the invariance
equation $\dot{c}(s, c) = m \dot{s}(s, c)$ and $c = \mathrm{fraserOp}(s, m)$ whenever
$(k_1 s + k_{-1})(1 + m) + k_2 \neq 0$. -/
theorem invarianceEq_iff_fraserOp (r : ReactionRates) {s c m : ℝ}
    (hden : (r.k1 * s + r.km1) * (1 + m) + r.k2 ≠ 0) :
    r.cDot s c = m * r.sDot s c ↔ c = r.fraserOp s m := by
  rw [cDot_apply, sDot_apply, fraserOp_apply, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Starting Fraser iteration from $\mathcal{C}_0(s) = 0$ (slope $m = 0$) yields the sQSSA /
$c$-nullcline $\mathcal{C}_1(s) = w(s)$ (Section 5.1, line 607). -/
theorem fraserOp_zero (r : ReactionRates) (s : ℝ) :
    r.fraserOp s 0 = r.cNullcline s := by
  simp only [fraserOp_apply, cNullcline_apply, add_zero, mul_one, mul_zero, sub_zero]

/-- First Fraser iterate $\mathcal{C}_1(s) = \mathrm{fraserOp}(s, 0)$ starting from the
horizontal initial guess $\mathcal{C}_0(s) = 0$. -/
noncomputable def fraserIterOne (r : ReactionRates) (s : ℝ) : ℝ :=
  r.fraserOp s 0

theorem fraserIterOne_def (r : ReactionRates) :
    r.fraserIterOne = fun s ↦ r.fraserOp s 0 := by rfl

@[simp, grind =]
theorem fraserIterOne_apply (r : ReactionRates) (s : ℝ) :
    r.fraserIterOne s = r.fraserOp s 0 := by rfl

/-- Equivalence $\mathcal{C}_1(s) = w(s)$ between the first Fraser iterate and the
$c$-nullcline. -/
theorem fraserIterOne_eq_cNullcline (r : ReactionRates) (s : ℝ) :
    r.fraserIterOne s = r.cNullcline s := by
  rw [fraserIterOne_apply, fraserOp_zero]

/-- **Section 5.1, lines 615--616**: In the vertical-slope limit $m \to +\infty$, the Fraser
operator converges to the $s$-nullcline $\mathcal{N}_s(s) = (k_1 e_T s - k_0) / (k_1 s + k_{-1})$
whenever $k_1 s + k_{-1} \neq 0$. -/
theorem tendsto_fraserOp_atTop (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 ≠ 0) :
    Tendsto (fun m : ℝ ↦ r.fraserOp s m) atTop (𝓝 (r.sNullcline s)) := by
  have hinv : Tendsto (fun m : ℝ ↦ m⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun m : ℝ ↦ r.k1 * r.eT * s * (m⁻¹ + 1) - r.k0) atTop
      (𝓝 (r.k1 * r.eT * s - r.k0)) := by
    have h1 := ((hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
      (r.k1 * r.eT * s)).sub (tendsto_const_nhds (x := r.k0))
    simpa only [zero_add, mul_one] using h1
  have hden_lim : Tendsto (fun m : ℝ ↦ (r.k1 * s + r.km1) * (m⁻¹ + 1) + r.k2 * m⁻¹) atTop
      (𝓝 (r.k1 * s + r.km1)) := by
    have h1 := ((hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
      (r.k1 * s + r.km1)).add (hinv.const_mul r.k2)
    simpa only [zero_add, mul_one, mul_zero, add_zero] using h1
  have hdiv := hnum.div hden_lim hden
  rw [← sNullcline_apply] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hden_lim.eventually_ne hden, eventually_gt_atTop (0 : ℝ)] with m hd1 hm
  have hd2 : (r.k1 * s + r.km1) * (1 + m) + r.k2 ≠ 0 := by
    intro h0
    apply hd1
    have heq : (r.k1 * s + r.km1) * (m⁻¹ + 1) + r.k2 * m⁻¹ =
        ((r.k1 * s + r.km1) * (1 + m) + r.k2) / m := by field_simp [hm.ne']
    rw [heq, h0, zero_div]
  rw [fraserOp_apply, Pi.div_apply, div_eq_div_iff hd1 hd2]
  field_simp [hm.ne']

/-- The $s$-intercept of the $s$-nullcline is $\tilde{s} = k_0 / (k_1 e_T)$ (Section 4.3 & 5.1). -/
theorem sNullcline_eq_zero_at_intercept (r : ReactionRates) (hk1 : r.k1 ≠ 0) (heT : r.eT ≠ 0) :
    r.sNullcline (r.k0 / (r.k1 * r.eT)) = 0 := by
  rw [sNullcline_apply]
  have hnum : r.k1 * r.eT * (r.k0 / (r.k1 * r.eT)) - r.k0 = 0 := by
    field_simp [hk1, heT]; ring
  rw [hnum, zero_div]

/-- **Section 5.1, eq. line 585**: Under non-TFPV rescaling $e_T \mapsto \varepsilon e_T^*$ with
fixed $k_0$, substituting $\mathcal{C}(s) = \varepsilon \chi_1(s)$ into the invariance equation
$\dot{c} - \mathcal{C}' \dot{s}$ leaves an $O(\varepsilon)$ residual equal to
$\varepsilon [k_1 e_T^* s - \chi_1(s)(k_1 s + k_{-1} + k_2) - k_0 \chi_1'(s)] + O(\varepsilon^2)$,
showing that $\chi_1$ obeys a differential equation rather than an algebraic equation. -/
theorem non_tfpv_eT_invariance_residual (r : ReactionRates) (ε s χ₁ dχ₁ : ℝ) :
    let q : ReactionRates := { r with eT := ε * r.eT }
    q.cDot s (ε * χ₁) - (ε * dχ₁) * q.sDot s (ε * χ₁) =
      ε * (r.k1 * r.eT * s - χ₁ * (r.k1 * s + r.km1 + r.k2) - r.k0 * dχ₁) +
        ε ^ 2 * (dχ₁ * (r.k1 * r.eT * s - (r.k1 * s + r.km1) * χ₁)) := by
  intro q; simp only [q, cDot_apply, sDot_apply]; ring

/-- **Section 5.1, eq. \eqref{zeta0eq}**: At $\varepsilon = 0$ under the TFPV rescaling
$(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$, the invariance equation factors as
$[k_1 s (e_T - \zeta_0) - k_{-1} \zeta_0] (1 + \zeta_0') = 0$. -/
theorem tfpv_k0k2_zeroth_invariance (r : ReactionRates) (s ζ₀ dζ₀ : ℝ) :
    let q : ReactionRates := { r with k0 := 0, k2 := 0 }
    q.cDot s ζ₀ - dζ₀ * q.sDot s ζ₀ =
      (r.k1 * s * (r.eT - ζ₀) - r.km1 * ζ₀) * (1 + dζ₀) := by
  intro q; simp only [q, cDot_apply, sDot_apply]; ring

/-! ### 2. Section 5.2: Second Fraser Iterate, $(k_0, e_T)$ Expansion, and Sharp Error Bounds -/

/-- Exact derivative of the first Fraser iterate $w(s) = k_1 e_T s / (k_1 s + k_{-1} + k_2)$:
$w'(s) = k_1 e_T (k_{-1} + k_2) / (k_1 s + k_{-1} + k_2)^2$. -/
noncomputable def cNullclineDeriv (r : ReactionRates) (s : ℝ) : ℝ :=
  r.k1 * r.eT * (r.km1 + r.k2) / (r.k1 * s + r.km1 + r.k2) ^ 2

theorem cNullclineDeriv_def (r : ReactionRates) :
    r.cNullclineDeriv =
      fun s ↦ r.k1 * r.eT * (r.km1 + r.k2) / (r.k1 * s + r.km1 + r.k2) ^ 2 := by rfl

@[simp, grind =]
theorem cNullclineDeriv_apply (r : ReactionRates) (s : ℝ) :
    r.cNullclineDeriv s = r.k1 * r.eT * (r.km1 + r.k2) / (r.k1 * s + r.km1 + r.k2) ^ 2 := by rfl

/-- The derivative of `r.cNullcline` equals `r.cNullclineDeriv` wherever
$k_1 s + k_{-1} + k_2 \neq 0$. -/
theorem hasDerivAt_cNullcline (r : ReactionRates) {s : ℝ} (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    HasDerivAt r.cNullcline (r.cNullclineDeriv s) s := by
  rw [cNullcline_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ r.k1 * r.eT * x) (r.k1 * r.eT) s := by
    simpa using (hasDerivAt_id' s).const_mul (r.k1 * r.eT)
  have h2 : HasDerivAt (fun x : ℝ ↦ r.k1 * x + r.km1 + r.k2) r.k1 s := by
    simpa using (((hasDerivAt_id' s).const_mul r.k1).add_const r.km1).add_const r.k2
  refine (h1.div h2 hden).congr_deriv ?_
  rw [cNullclineDeriv_apply]
  field_simp [hden]
  ring

/-- The second Fraser iterate $\mathcal{C}_2(s) = \mathrm{fraserOp}(s, w'(s))$ starting from
$\mathcal{C}_0(s) = 0$. -/
noncomputable def fraserIterTwo (r : ReactionRates) (s : ℝ) : ℝ :=
  r.fraserOp s (r.cNullclineDeriv s)

theorem fraserIterTwo_def (r : ReactionRates) :
    r.fraserIterTwo = fun s ↦ r.fraserOp s (r.cNullclineDeriv s) := by rfl

@[simp, grind =]
theorem fraserIterTwo_apply (r : ReactionRates) (s : ℝ) :
    r.fraserIterTwo s = r.fraserOp s (r.cNullclineDeriv s) := by rfl

/-- Exact algebraic difference between the second Fraser iterate $\mathcal{C}_2(s)$ and the
sQSSA $w(s)$:
$$
  \mathcal{C}_2(s) - w(s) =
    \frac{w'(s) \left(k_2 w(s) - k_0\right)}{(k_1 s + k_{-1})(1 + w'(s)) + k_2}.
$$ -/
theorem fraserIterTwo_sub_cNullcline (r : ReactionRates) {s : ℝ}
    (h1 : r.k1 * s + r.km1 + r.k2 ≠ 0)
    (h2 : (r.k1 * s + r.km1) * (1 + r.cNullclineDeriv s) + r.k2 ≠ 0) :
    r.fraserIterTwo s - r.cNullcline s =
      r.cNullclineDeriv s * (r.k2 * r.cNullcline s - r.k0) /
        ((r.k1 * s + r.km1) * (1 + r.cNullclineDeriv s) + r.k2) := by
  simp only [fraserIterTwo_apply, fraserOp_apply, cNullcline_apply]
  set D1 : ℝ := r.k1 * s + r.km1 + r.k2
  set D2 : ℝ := (r.k1 * s + r.km1) * (1 + r.cNullclineDeriv s) + r.k2
  field_simp [h1, h2]
  dsimp only [D1, D2]
  ring

/-- **Section 5.2, eq. \eqref{eq:expank0eT}**: Along the TFPV ray
$(k_0, e_T) \mapsto \varepsilon (k_0^*, e_T^*)$, the dimensionless second Fraser iterate
$\mathcal{C}_2(s) / e_T^*$ satisfies the exact $O(\varepsilon^3)$ asymptotic expansion as
$\varepsilon \to 0$:
$$
  \frac{\mathcal{C}_2(s)}{e_T^*} = \frac{s}{s + K_M} \varepsilon +
    \frac{K_M \left(s (k_2 e_T^* - k_0^*) - k_0^* K_M\right)}{k_1 (s + K_M)^4} \varepsilon^2 +
    O(\varepsilon^3).
$$ -/
theorem fraserIterTwo_k0eT_expansion (r : ReactionRates) (hk1 : r.k1 ≠ 0) (heT : r.eT ≠ 0)
    {s : ℝ} (hden : r.k1 * s + r.km1 + r.k2 ≠ 0) :
    (fun ε : ℝ ↦
      ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).fraserIterTwo s / r.eT -
        (s / (s + r.km) * ε +
          r.km * (s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (s + r.km) ^ 4) * ε ^ 2))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  let D : ℝ := r.k1 * s + r.km1 + r.k2
  let α : ℝ := (r.k1 * s + r.km1) * (r.k1 * r.eT * (r.km1 + r.k2)) / D ^ 2
  have hD_ne : D ≠ 0 := hden
  have hkm_s : s + r.km = D / r.k1 := by rw [km_def]; dsimp only [D]; field_simp [hk1]; ring
  have hden_cont : Continuous fun ε : ℝ ↦ D + α * ε := by fun_prop
  have hden_lim : Tendsto (fun ε : ℝ ↦ D + α * ε) (𝓝 0) (𝓝 D) := by
    simpa using hden_cont.tendsto 0
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝 0, D + α * ε ≠ 0 :=
    hden_lim.eventually_ne hD_ne
  have hev_big : ∀ᶠ ε : ℝ in 𝓝 0, |D| / 2 ≤ |D + α * ε| :=
    hden_lim.norm.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hD_ne)))
  let A : ℝ := r.k1 * (r.km1 + r.k2) * (r.k2 * r.k1 * r.eT * s - r.k0 * D) / D ^ 4
  have hcoeff : r.km * (s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (s + r.km) ^ 4) =
      A := by
    rw [hkm_s, km_def]; dsimp only [A, D]; field_simp [hk1, hD_ne]; ring
  have hident : ∀ᶠ ε : ℝ in 𝓝 0,
      ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).fraserIterTwo s / r.eT -
        (s / (s + r.km) * ε + A * ε ^ 2) =
      (-(A * α) / (D + α * ε)) * ε ^ 3 := by
    filter_upwards [hev_ne] with ε hε
    have hq_den : (r.k1 * s + r.km1) *
        (1 + ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).cNullclineDeriv s) +
          r.k2 = D + α * ε := by
      simp only [cNullclineDeriv_apply, D, α]
      field_simp [hD_ne]; ring
    have hq_ne : (r.k1 * s + r.km1) *
        (1 + ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).cNullclineDeriv s) +
          r.k2 ≠ 0 :=
      hq_den ▸ hε
    have hdiff :=
      ({ r with k0 := ε * r.k0, eT := ε * r.eT } :
        ReactionRates).fraserIterTwo_sub_cNullcline hD_ne hq_ne
    have hc1 :
        ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).cNullcline s / r.eT =
          s / (s + r.km) * ε := by
      rw [cNullcline_apply, hkm_s]; dsimp only [D]; field_simp [hk1, heT, hD_ne]
    have hc2 :
        ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).fraserIterTwo s / r.eT -
          s / (s + r.km) * ε =
        (({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).fraserIterTwo s -
          ({ r with k0 := ε * r.k0, eT := ε * r.eT } : ReactionRates).cNullcline s) / r.eT := by
      rw [sub_div, hc1]
    rw [sub_add_eq_sub_sub, hc2, hdiff, hq_den]
    simp only [cNullclineDeriv_apply, cNullcline_apply]
    have hD_eq : r.k1 * s + r.km1 + r.k2 = D := rfl
    rw [hD_eq]
    set Dε : ℝ := D + α * ε
    have hε' : Dε ≠ 0 := hε
    field_simp [heT, hD_ne, hε']
    dsimp only [A, α, Dε]
    field_simp [hD_ne]
    dsimp only [D]
    ring
  rw [isBigO_iff]
  refine ⟨2 * |A * α| / |D|, ?_⟩
  filter_upwards [hident, hev_big] with ε hε_eq hε_bd
  rw [hcoeff, hε_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_neg]
  have hD_pos : 0 < |D| := abs_pos.mpr hD_ne
  have hdiv_le : |A * α| / |D + α * ε| ≤ 2 * |A * α| / |D| := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (half_pos hD_pos) hε_bd) hD_pos]
    nlinarith [abs_nonneg (A * α)]
  exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg (ε ^ 3))

/-- Dimensionless second-order sQSSA error coefficient $\delta(s)$ (Section 5.2, eq.
\eqref{eq:delta}):
$$
  \delta(s) = \left| \frac{K_M \left(s (k_2 e_T - k_0) - k_0 K_M\right)}{k_1 (s + K_M)^4} \right|.
$$ -/
noncomputable def deltaError (r : ReactionRates) (s : ℝ) : ℝ :=
  |r.km * (s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (s + r.km) ^ 4)|

theorem deltaError_def (r : ReactionRates) :
    r.deltaError = fun s ↦
      |r.km * (s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (s + r.km) ^ 4)| := by rfl

@[simp, grind =]
theorem deltaError_apply (r : ReactionRates) (s : ℝ) :
    r.deltaError s =
      |r.km * (s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (s + r.km) ^ 4)| := by rfl

/-- Boundary error value $\delta(0) = k_0 / (k_1 K_M^2)$ (Section 5.2, eq. line 636). -/
theorem deltaError_zero {r : ReactionRates} (hr : r.IsPos) :
    r.deltaError 0 = r.k0 / (r.k1 * r.km ^ 2) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, _, hk1, hk2, hkm1⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  rw [deltaError_apply]
  have heq : r.km * (0 * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (0 + r.km) ^ 4) =
      -(r.k0 / (r.k1 * r.km ^ 2)) := by
    field_simp [hk1.ne', hkm.ne']; ring
  rw [heq, abs_neg, abs_of_pos (div_pos hk0 (mul_pos hk1 (sq_pos_of_pos hkm)))]

/-- Interior local maximum value
$\delta_m = \frac{27 k_2 e_T (1 - k_0 / (k_2 e_T))^4}{256 k_1 K_M^2}$
(Section 5.2, eq. \eqref{def:deltam}). -/
noncomputable def deltaMax (r : ReactionRates) : ℝ :=
  27 * r.k2 * r.eT * (1 - r.k0 / (r.k2 * r.eT)) ^ 4 / (256 * r.k1 * r.km ^ 2)

theorem deltaMax_def (r : ReactionRates) :
    r.deltaMax =
      27 * r.k2 * r.eT * (1 - r.k0 / (r.k2 * r.eT)) ^ 4 / (256 * r.k1 * r.km ^ 2) := by rfl

/-- Exact elementary quartic maximum inequality: for $u \ge 1$ and $0 < c \le 1$,
$c u - 1 \le \frac{27}{256} c^4 u^4$ (with equality at $u = 4 / (3 c)$). -/
private theorem quartic_max_bound {c u : ℝ} :
    c * u - 1 ≤ (27 / 256 : ℝ) * c ^ 4 * u ^ 4 := by
  set x : ℝ := c * u
  have hpoly : (27 / 256 : ℝ) * x ^ 4 - x + 1 =
      (1 / 256 : ℝ) * (3 * x - 4) ^ 2 * (3 * x ^ 2 + 8 * x + 16) := by ring
  have hnonneg : 0 ≤ (1 / 256 : ℝ) * (3 * x - 4) ^ 2 * (3 * x ^ 2 + 8 * x + 16) := by
    nlinarith [sq_nonneg (3 * x - 4), sq_nonneg (x + 4 / 3)]
  have hpow : (27 / 256 : ℝ) * c ^ 4 * u ^ 4 = (27 / 256 : ℝ) * x ^ 4 := by
    dsimp only [x]; ring
  rw [hpow]
  linarith [hpoly]

/-- **Section 5.2 (inflow exceeding or matching clearance capacity, $k_0 \ge k_2 e_T$)**:
For all $s \ge 0$, $\delta(s) \le \delta(0) = k_0 / (k_1 K_M^2)$. -/
theorem deltaError_le_zero_of_k0_ge {r : ReactionRates} (hr : r.IsPos) (hcap : r.k2 * r.eT ≤ r.k0)
    {s : ℝ} (hs : 0 ≤ s) :
    r.deltaError s ≤ r.deltaError 0 := by
  have hr' := hr
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  have hskm : 0 < s + r.km := by linarith
  rw [deltaError_apply, deltaError_zero hr']
  have hnum_neg : s * (r.k2 * r.eT - r.k0) - r.k0 * r.km ≤ 0 := by
    nlinarith [mul_pos hk0 hkm]
  rw [abs_div, abs_of_pos (mul_pos hk1 (pow_pos hskm 4)), abs_mul, abs_of_pos hkm,
    abs_of_nonpos hnum_neg, div_le_div_iff₀ (mul_pos hk1 (pow_pos hskm 4))
      (mul_pos hk1 (sq_pos_of_pos hkm))]
  have hbound : -(s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) ≤ r.k0 * (s + r.km) := by
    nlinarith [mul_pos hk2 heT]
  have hstep1 : r.km * -(s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) * (r.k1 * r.km ^ 2) ≤
      r.km * (r.k0 * (s + r.km)) * (r.k1 * r.km ^ 2) := by
    have hpos : 0 ≤ r.km * (r.k1 * r.km ^ 2) := by positivity
    nlinarith
  have hstep2 : r.km * (r.k0 * (s + r.km)) * (r.k1 * r.km ^ 2) ≤
      r.k0 * (r.k1 * (s + r.km) ^ 4) := by
    have hpow : r.km ^ 3 ≤ (s + r.km) ^ 3 := pow_le_pow_left₀ hkm.le (by linarith) 3
    have : r.k0 * r.k1 * (s + r.km) * r.km ^ 3 ≤
        r.k0 * r.k1 * (s + r.km) * (s + r.km) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith [this]
  exact hstep1.trans hstep2

/-- **Section 5.2 (finite positive equilibrium, $k_2 e_T > k_0$)**:
For every $s \ge 0$, $\delta(s) \le \max(\delta_m, \delta(0))$, and $\delta(s)$ attains $\delta_m$
at $s_* = K_M \frac{k_2 e_T + 3 k_0}{3 (k_2 e_T - k_0)} > 0$. -/
theorem deltaError_le_max_of_k0_lt {r : ReactionRates} (hr : r.IsPos) (hcap : r.k0 < r.k2 * r.eT)
    {s : ℝ} (hs : 0 ≤ s) :
    r.deltaError s ≤ max r.deltaMax (r.deltaError 0) := by
  have hr' := hr
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  have hskm : 0 < s + r.km := by linarith
  have hdiff : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  rw [deltaError_apply]
  have hden_pos : 0 < r.k1 * (s + r.km) ^ 4 := mul_pos hk1 (pow_pos hskm 4)
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos hkm]
  by_cases hsign : 0 ≤ s * (r.k2 * r.eT - r.k0) - r.k0 * r.km
  · refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonneg hsign, deltaMax_def]
    set u : ℝ := (s + r.km) / r.km
    set c : ℝ := (r.k2 * r.eT - r.k0) / (r.k2 * r.eT)
    have hq := quartic_max_bound (c := c) (u := u)
    have h1mc : 1 - r.k0 / (r.k2 * r.eT) = c := by
      dsimp only [c]; field_simp [(mul_pos hk2 heT).ne']
    rw [h1mc]
    have hnum_eq : s * (r.k2 * r.eT - r.k0) - r.k0 * r.km =
        r.k2 * r.eT * r.km * (c * u - 1) := by
      dsimp only [c, u]; field_simp [hkm.ne', (mul_pos hk2 heT).ne']; ring
    rw [hnum_eq, div_le_div_iff₀ hden_pos (by positivity)]
    have hu4 : u ^ 4 = (s + r.km) ^ 4 / r.km ^ 4 := by dsimp only [u]; rw [div_pow]
    rw [hu4] at hq
    have hq' : (c * u - 1) * r.km ^ 4 ≤ (27 / 256 : ℝ) * c ^ 4 * (s + r.km) ^ 4 := by
      have hmul' := mul_le_mul_of_nonneg_right hq (pow_pos hkm 4).le
      rwa [mul_assoc, div_mul_cancel₀ _ (pow_pos hkm 4).ne'] at hmul'
    have hmul := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 256 * r.k1 * r.k2 * r.eT by positivity)
    linarith [hmul]
  · refine le_trans ?_ (le_max_right _ _)
    rw [deltaError_zero hr', abs_of_neg (not_le.mp hsign),
      div_le_div_iff₀ hden_pos (mul_pos hk1 (sq_pos_of_pos hkm))]
    have hbound : -(s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) ≤ r.k0 * r.km := by nlinarith
    have hpow : r.km ^ 4 ≤ (s + r.km) ^ 4 := pow_le_pow_left₀ hkm.le (by linarith) 4
    have h1 : r.km * -(s * (r.k2 * r.eT - r.k0) - r.k0 * r.km) * (r.k1 * r.km ^ 2) ≤
        r.k0 * r.k1 * r.km ^ 4 := by
      have hpos : 0 ≤ r.km * (r.k1 * r.km ^ 2) := by positivity
      nlinarith
    have h2 : r.k0 * r.k1 * r.km ^ 4 ≤ r.k0 * (r.k1 * (s + r.km) ^ 4) := by
      have := mul_le_mul_of_nonneg_left hpow (mul_pos hk0 hk1).le
      linarith
    exact h1.trans h2

/-- Attainment of the local maximum $\delta_m$ at
$s_* = K_M \frac{k_2 e_T + 3 k_0}{3 (k_2 e_T - k_0)} > 0$ when $k_2 e_T > k_0$
(Section 5.2, eq. \eqref{def:deltam}). -/
theorem deltaError_attains_deltaMax {r : ReactionRates} (hr : r.IsPos)
    (hcap : r.k0 < r.k2 * r.eT) :
    let sStar : ℝ := r.km * (r.k2 * r.eT + 3 * r.k0) / (3 * (r.k2 * r.eT - r.k0))
    0 < sStar ∧ r.deltaError sStar = r.deltaMax := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  have hdiff : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  have hk2eT : 0 < r.k2 * r.eT := mul_pos hk2 heT
  intro sStar
  refine ⟨div_pos (mul_pos hkm (by linarith)) (by linarith), ?_⟩
  rw [deltaError_apply, deltaMax_def]
  have hs_add : sStar + r.km = 4 * r.km * (r.k2 * r.eT) / (3 * (r.k2 * r.eT - r.k0)) := by
    dsimp only [sStar]; field_simp [hdiff.ne']; ring
  have hval : r.km * (sStar * (r.k2 * r.eT - r.k0) - r.k0 * r.km) / (r.k1 * (sStar + r.km) ^ 4) =
      27 * r.k2 * r.eT * (1 - r.k0 / (r.k2 * r.eT)) ^ 4 / (256 * r.k1 * r.km ^ 2) := by
    rw [hs_add]; dsimp only [sStar]; field_simp [hdiff.ne', hk2eT.ne', hk1.ne', hkm.ne']; ring
  rw [hval, abs_of_pos]
  have h1m : 0 < 1 - r.k0 / (r.k2 * r.eT) := by
    rw [sub_pos, div_lt_one hk2eT]; exact hcap
  positivity

/-- **Section 5.2, eq. line 646**: For positive parameters with $k_0 < k_2 e_T$, $\delta_m >
\delta(0)$ holds if and only if $\frac{27}{256} (1 - \alpha)^4 > \alpha$ where
$\alpha = k_0 / (k_2 e_T)$. -/
theorem deltaMax_gt_deltaZero_iff {r : ReactionRates} (hr : r.IsPos)
    (hcap : r.k0 < r.k2 * r.eT) :
    let α : ℝ := r.k0 / (r.k2 * r.eT)
    r.deltaMax > r.deltaError 0 ↔ (27 / 256 : ℝ) * (1 - α) ^ 4 > α := by
  have hr' := hr
  rw [isPos_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, _⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  have hk2eT : 0 < r.k2 * r.eT := mul_pos hk2 heT
  have hdiff : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hcap
  intro α
  rw [deltaMax_def, deltaError_zero hr']
  have hscale : 0 < r.k2 * r.eT / (r.k1 * r.km ^ 2) := by positivity
  have h1 : 27 * r.k2 * r.eT * (1 - α) ^ 4 / (256 * r.k1 * r.km ^ 2) =
      ((27 / 256 : ℝ) * (1 - α) ^ 4) * (r.k2 * r.eT / (r.k1 * r.km ^ 2)) := by
    field_simp [hk1.ne', hkm.ne', hdiff.ne']
  have h2 : r.k0 / (r.k1 * r.km ^ 2) = α * (r.k2 * r.eT / (r.k1 * r.km ^ 2)) := by
    dsimp only [α]; field_simp [hk2eT.ne', hk1.ne', hkm.ne']
  rw [h1, h2]
  exact mul_lt_mul_iff_left₀ hscale

/-- **Section 5.2, line 649**: Bracketing of $\alpha_* \approx 0.0767$ solving
$\frac{27}{256} (1 - \alpha)^4 = \alpha$: for $\alpha \in [0, 0.0766]$ we have $\delta_m >
\delta(0)$ and for $\alpha \in [0.0768, 1]$ we have $\delta_m < \delta(0)$. -/
theorem deltaThreshold_bounds :
    (∀ α : ℝ, 0 ≤ α → α ≤ 766 / 10000 → (27 / 256 : ℝ) * (1 - α) ^ 4 > α) ∧
    (∀ α : ℝ, 768 / 10000 ≤ α → α ≤ 1 → (27 / 256 : ℝ) * (1 - α) ^ 4 < α) := by
  constructor
  · intro α _ hle
    have hpow : (1 - (766 / 10000 : ℝ)) ^ 4 ≤ (1 - α) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hnum : (766 / 10000 : ℝ) < (27 / 256 : ℝ) * (1 - (766 / 10000 : ℝ)) ^ 4 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 27 / 256 by norm_num)]
  · intro α hge h1
    have hpow : (1 - α) ^ 4 ≤ (1 - (768 / 10000 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hnum : (27 / 256 : ℝ) * (1 - (768 / 10000 : ℝ)) ^ 4 < (768 / 10000 : ℝ) := by norm_num
    linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 27 / 256 by norm_num)]

/-- **Section 5.2, line 652**: When $0 < k_0 < k_2 e_T$, $\delta_m < \frac{27}{256} \varepsilon_o$
where $\varepsilon_o = k_2 e_T / (K_M (k_{-1} + k_2))$. -/
theorem deltaMax_lt_const_mul_epsO {r : ReactionRates} (hr : r.IsPos) (hcap : r.k0 < r.k2 * r.eT) :
    r.deltaMax < (27 / 256 : ℝ) * (r.k2 * r.eT / (r.km * (r.km1 + r.k2))) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨hk0, heT, hk1, hk2, hkm1⟩
  have hkm : 0 < r.km := by rw [km_def]; exact div_pos (by linarith) hk1
  have hk2eT : 0 < r.k2 * r.eT := mul_pos hk2 heT
  have h1m_lt : (1 - r.k0 / (r.k2 * r.eT)) ^ 4 < 1 :=
    pow_lt_one₀ (by rw [sub_nonneg, div_le_one hk2eT]; exact hcap.le)
      (by rw [sub_lt_self_iff]; exact div_pos hk0 hk2eT) (by norm_num)
  have heq : r.k2 * r.eT / (r.km * (r.km1 + r.k2)) = r.k2 * r.eT / (r.k1 * r.km ^ 2) := by
    rw [km_def]; field_simp [hk1.ne', (show r.km1 + r.k2 ≠ 0 by linarith)]
  rw [deltaMax_def, heq]
  have hpos : 0 < 27 * r.k2 * r.eT / (256 * r.k1 * r.km ^ 2) := by positivity
  calc 27 * r.k2 * r.eT * (1 - r.k0 / (r.k2 * r.eT)) ^ 4 / (256 * r.k1 * r.km ^ 2)
      = (27 * r.k2 * r.eT / (256 * r.k1 * r.km ^ 2)) * (1 - r.k0 / (r.k2 * r.eT)) ^ 4 := by ring
    _ < (27 * r.k2 * r.eT / (256 * r.k1 * r.km ^ 2)) * 1 :=
        mul_lt_mul_of_pos_left h1m_lt hpos
    _ = (27 / 256 : ℝ) * (r.k2 * r.eT / (r.k1 * r.km ^ 2)) := by ring

/-! ### 3. Section 5.3: TFPV $(k_0, k_2)$ Expansion and QEA vs sQSSA Ordering -/

/-- **Section 5.3, eq. \eqref{eq:expank0k2}**: Along the TFPV ray
$(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$, the dimensionless second Fraser iterate
$\mathcal{C}_2(s) / e_T$ satisfies the exact $O(\varepsilon^2)$ asymptotic expansion as
$\varepsilon \to 0$:
$$
  \frac{\mathcal{C}_2(s)}{e_T} = \frac{s}{s + K_E} -
    \frac{K_E (k_2^* s + k_0^*) + k_2^* s^2}{k_1 (s + K_E)((s + K_E)^2 + K_E e_T)}
    \varepsilon + O(\varepsilon^2).
$$ -/
theorem fraserIterTwo_k0k2_expansion (r : ReactionRates) (hk1 : r.k1 ≠ 0) (heT : r.eT ≠ 0)
    {s : ℝ} (hsKE : s + r.ks ≠ 0) (hden : (s + r.ks) ^ 2 + r.ks * r.eT ≠ 0) :
    (fun ε : ℝ ↦
      ({ r with k0 := ε * r.k0, k2 := ε * r.k2 } : ReactionRates).fraserIterTwo s / r.eT -
        (s / (s + r.ks) -
          (r.ks * (r.k2 * s + r.k0) + r.k2 * s ^ 2) /
            (r.k1 * (s + r.ks) * ((s + r.ks) ^ 2 + r.ks * r.eT)) * ε))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let D1 : ℝ := r.k1 * s + r.km1
  let D2 : ℝ := D1 ^ 2 + r.k1 * r.km1 * r.eT
  have hD1 : D1 ≠ 0 := by
    intro h0
    apply hsKE
    rw [ks_def]
    have : s + r.km1 / r.k1 = D1 / r.k1 := by dsimp only [D1]; field_simp [hk1]
    rw [this, h0, zero_div]
  have hD2 : D2 ≠ 0 := by
    intro h0
    apply hden
    rw [ks_def]
    have : (s + r.km1 / r.k1) ^ 2 + r.km1 / r.k1 * r.eT = D2 / r.k1 ^ 2 := by
      dsimp only [D2, D1]; field_simp [hk1]
    rw [this, h0, zero_div]
  have hP0_ne : D1 * D2 ≠ 0 := mul_ne_zero hD1 hD2
  let c0 : ℝ := r.k1 * s / D1
  let c1 : ℝ := -(r.k1 * (r.km1 * (r.k2 * s + r.k0) + r.k1 * r.k2 * s ^ 2) / (D1 * D2))
  have hc0_eq : s / (s + r.ks) = c0 := by
    rw [ks_def]
    have hsKE' : s + r.km1 / r.k1 = D1 / r.k1 := by dsimp only [D1]; field_simp [hk1]
    rw [hsKE']
    dsimp only [c0]
    field_simp [hk1, hD1]
  have hc1_eq : -((r.ks * (r.k2 * s + r.k0) + r.k2 * s ^ 2) /
      (r.k1 * (s + r.ks) * ((s + r.ks) ^ 2 + r.ks * r.eT))) = c1 := by
    rw [ks_def]
    have hsKE' : s + r.km1 / r.k1 = D1 / r.k1 := by dsimp only [D1]; field_simp [hk1]
    have hden' : (s + r.km1 / r.k1) ^ 2 + r.km1 / r.k1 * r.eT = D2 / r.k1 ^ 2 := by
      dsimp only [D2, D1]; field_simp [hk1]
    rw [hden', hsKE']
    dsimp only [c1]
    have hD1k : D1 / r.k1 ≠ 0 := div_ne_zero hD1 hk1
    have hD2k : D2 / r.k1 ^ 2 ≠ 0 := div_ne_zero hD2 (pow_ne_zero 2 hk1)
    have hden'' : r.k1 * (D1 / r.k1) * (D2 / r.k1 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk1 hD1k) hD2k
    field_simp [hk1, hD1, hD2, hden'']
  let P_den : ℝ → ℝ := fun ε ↦
    D1 * ((D1 + ε * r.k2) ^ 2 + r.k1 * r.eT * (r.km1 + ε * r.k2)) +
      ε * r.k2 * (D1 + ε * r.k2) ^ 2
  have hP0 : P_den 0 = D1 * D2 := by dsimp only [P_den, D1, D2]; ring
  have hP_cont : Continuous P_den := by fun_prop
  have hP_lim : Tendsto P_den (𝓝 0) (𝓝 (D1 * D2)) := hP0 ▸ hP_cont.tendsto 0
  have hP_ne : ∀ᶠ ε : ℝ in 𝓝 0, P_den ε ≠ 0 := hP_lim.eventually_ne hP0_ne
  have hP_bd : ∀ᶠ ε : ℝ in 𝓝 0, |D1 * D2| / 2 ≤ |P_den ε| :=
    hP_lim.norm.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hP0_ne)))
  have hD_lim : Tendsto (fun ε : ℝ ↦ D1 + ε * r.k2) (𝓝 0) (𝓝 D1) := by
    simpa using (by fun_prop : Continuous fun ε : ℝ ↦ D1 + ε * r.k2).tendsto 0
  have hD_ne : ∀ᶠ ε : ℝ in 𝓝 0, D1 + ε * r.k2 ≠ 0 := hD_lim.eventually_ne hD1
  have hexact : ∃ Q : ℝ → ℝ, Continuous Q ∧ ∀ᶠ ε : ℝ in 𝓝 0,
      ({ r with k0 := ε * r.k0, k2 := ε * r.k2 } : ReactionRates).fraserIterTwo s / r.eT -
        (c0 + c1 * ε) = (Q ε / P_den ε) * ε ^ 2 := by
    let N : ℝ → ℝ := fun ε ↦
      r.k1 * s * ((D1 + ε * r.k2) ^ 2 + r.k1 * r.eT * (r.km1 + ε * r.k2)) -
        ε * r.k0 * (r.k1 * (r.km1 + ε * r.k2))
    let p0 : ℝ := D1 * D2
    let p1 : ℝ := D1 * (2 * D1 * r.k2 + r.k1 * r.eT * r.k2) + r.k2 * D1 ^ 2
    let p2 : ℝ := 3 * D1 * r.k2 ^ 2
    let p3 : ℝ := r.k2 ^ 3
    have hP_exp : ∀ ε : ℝ, P_den ε = p0 + p1 * ε + p2 * ε ^ 2 + p3 * ε ^ 3 := fun ε ↦ by
      dsimp only [P_den, p0, p1, p2, p3, D2]; ring
    let n0 : ℝ := r.k1 * s * D2
    let n1 : ℝ := r.k1 * s * (2 * D1 * r.k2 + r.k1 * r.eT * r.k2) - r.k0 * r.k1 * r.km1
    let n2 : ℝ := r.k1 * s * r.k2 ^ 2 - r.k0 * r.k1 * r.k2
    have hN_exp : ∀ ε : ℝ, N ε = n0 + n1 * ε + n2 * ε ^ 2 := fun ε ↦ by
      dsimp only [N, n0, n1, n2, D2]; ring
    have hcoeff0 : n0 - c0 * p0 = 0 := by
      dsimp only [n0, c0, p0]; field_simp [hD1]; ring
    have hcoeff1 : n1 - c0 * p1 - c1 * p0 = 0 := by
      dsimp only [n1, c0, p1, c1, p0]; field_simp [hD1, hD2]; ring
    let Qpoly : ℝ → ℝ := fun ε ↦
      (n2 - c0 * p2 - c1 * p1) + (-c0 * p3 - c1 * p2) * ε + (-c1 * p3) * ε ^ 2
    refine ⟨Qpoly, by fun_prop, ?_⟩
    filter_upwards [hP_ne, hD_ne] with ε hPε hDε
    have hfras :
        ({ r with k0 := ε * r.k0, k2 := ε * r.k2 } : ReactionRates).fraserIterTwo s / r.eT =
          N ε / P_den ε := by
      simp only [fraserIterTwo_apply, fraserOp_apply, cNullclineDeriv_apply]
      have hD_eq : r.k1 * s + r.km1 + ε * r.k2 = D1 + ε * r.k2 := rfl
      have hD1_eq : r.k1 * s + r.km1 = D1 := rfl
      rw [hD_eq, hD1_eq]
      have hnum_eq : r.k1 * r.eT * s *
            (1 + r.k1 * r.eT * (r.km1 + ε * r.k2) / (D1 + ε * r.k2) ^ 2) -
            ε * r.k0 * (r.k1 * r.eT * (r.km1 + ε * r.k2) / (D1 + ε * r.k2) ^ 2) =
          r.eT * N ε / (D1 + ε * r.k2) ^ 2 := by
        dsimp only [N]; field_simp [hDε]
      have hden_eq : D1 * (1 + r.k1 * r.eT * (r.km1 + ε * r.k2) / (D1 + ε * r.k2) ^ 2) +
            ε * r.k2 =
          P_den ε / (D1 + ε * r.k2) ^ 2 := by
        dsimp only [P_den]; field_simp [hDε]
      rw [hnum_eq, hden_eq]
      field_simp [heT, hPε, hDε]
    rw [hfras, div_sub' hPε, mul_comm (Qpoly ε / P_den ε), ← mul_div_assoc,
      div_eq_div_iff hPε hPε]
    have hnum_id : N ε - (c0 + c1 * ε) * P_den ε = ε ^ 2 * Qpoly ε := by
      rw [hN_exp, hP_exp]
      dsimp only [Qpoly]
      linear_combination hcoeff0 + ε * hcoeff1
    linear_combination P_den ε * hnum_id
  rcases hexact with ⟨Q, hQ_cont, hQ_eq⟩
  have hQ_bd : ∀ᶠ ε : ℝ in 𝓝 0, |Q ε| ≤ |Q 0| + 1 :=
    (hQ_cont.continuousAt.norm.tendsto).eventually (ge_mem_nhds (lt_add_one |Q 0|))
  rw [isBigO_iff]
  refine ⟨2 * (|Q 0| + 1) / |D1 * D2|, ?_⟩
  filter_upwards [hQ_eq, hQ_bd, hP_bd] with ε hε_eq hε_Q hε_P
  have hP0_pos : 0 < |D1 * D2| := abs_pos.mpr hP0_ne
  have hP_pos : 0 < |P_den ε| := lt_of_lt_of_le (half_pos hP0_pos) hε_P
  have hlin : s / (s + r.ks) - (r.ks * (r.k2 * s + r.k0) + r.k2 * s ^ 2) /
      (r.k1 * (s + r.ks) * ((s + r.ks) ^ 2 + r.ks * r.eT)) * ε = c0 + c1 * ε := by
    rw [hc0_eq, sub_eq_add_neg, ← neg_mul, hc1_eq]
  rw [hlin, hε_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div]
  have hdiv : |Q ε| / |P_den ε| ≤ 2 * (|Q 0| + 1) / |D1 * D2| := by
    rw [div_le_div_iff₀ hP_pos hP0_pos]
    have : |Q ε| * |D1 * D2| ≤ (|Q 0| + 1) * |D1 * D2| :=
      mul_le_mul_of_nonneg_right hε_Q hP0_pos.le
    nlinarith [abs_nonneg (Q 0)]
  exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg (ε ^ 2))

/-- **Section 5.3, eq. \eqref{eq:expank0k2}**: Under the TFPV rescaling
$(k_0, k_2) \mapsto \varepsilon (k_0^*, k_2^*)$, substituting the $O(\varepsilon)$ ansatz
$$
  \frac{\mathcal{C}(s)}{e_T} = \frac{s}{s + K_E} -
    \frac{K_E (k_2^* s + k_0^*) + k_2^* s^2}{k_1 (s + K_E)((s + K_E)^2 + K_E e_T)} \varepsilon
$$
into the invariance equation $\dot{c}(s, \mathcal{C}) - \mathcal{C}'(s) \dot{s}(s, \mathcal{C})$
cancels both the $O(\varepsilon^0)$ and $O(\varepsilon^1)$ terms identically
(leaving $O(\varepsilon^2)$). -/
theorem invariance_k0k2_first_order_cancel (r : ReactionRates) (hk1 : r.k1 ≠ 0) {s : ℝ}
    (hsKE : s + r.ks ≠ 0) (hden : (s + r.ks) ^ 2 + r.ks * r.eT ≠ 0) :
    let ζ0 : ℝ := r.eT * s / (s + r.ks)
    let dζ0 : ℝ := r.eT * r.ks / (s + r.ks) ^ 2
    let ζ1 : ℝ := -r.eT * (r.ks * (r.k2 * s + r.k0) + r.k2 * s ^ 2) /
      (r.k1 * (s + r.ks) * ((s + r.ks) ^ 2 + r.ks * r.eT))
    ∀ dζ1 : ℝ,
      (fun ε : ℝ ↦
        let q : ReactionRates := { r with k0 := ε * r.k0, k2 := ε * r.k2 }
        q.cDot s (ζ0 + ε * ζ1) - (dζ0 + ε * dζ1) * q.sDot s (ζ0 + ε * ζ1))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  intro ζ0 dζ0 ζ1 dζ1
  set D1 : ℝ := r.k1 * s + r.km1
  set D2 : ℝ := D1 ^ 2 + r.k1 * r.km1 * r.eT
  have hD1 : D1 ≠ 0 := by
    intro h0
    apply hsKE
    rw [ks_def]
    have : s + r.km1 / r.k1 = D1 / r.k1 := by dsimp only [D1]; field_simp [hk1]
    rw [this, h0, zero_div]
  have hD2 : D2 ≠ 0 := by
    intro h0
    apply hden
    rw [ks_def]
    have : (s + r.km1 / r.k1) ^ 2 + r.km1 / r.k1 * r.eT = D2 / r.k1 ^ 2 := by
      dsimp only [D2, D1]; field_simp [hk1]
    rw [this, h0, zero_div]
  have hζ0 : ζ0 = r.k1 * r.eT * s / D1 := by
    dsimp only [ζ0, D1]; rw [ks_def]; field_simp [hk1, hD1]
  have hdζ0 : dζ0 = r.k1 * r.km1 * r.eT / D1 ^ 2 := by
    dsimp only [dζ0, D1]; rw [ks_def]; field_simp [hk1, hD1]
  have hζ1 : ζ1 = -r.eT * r.k1 * (r.km1 * (r.k2 * s + r.k0) + r.k1 * r.k2 * s ^ 2) /
      (D1 * D2) := by
    dsimp only [ζ1]
    have hsKE' : s + r.ks = D1 / r.k1 := by rw [ks_def]; dsimp only [D1]; field_simp [hk1]
    have hden' : (s + r.ks) ^ 2 + r.ks * r.eT = D2 / r.k1 ^ 2 := by
      rw [ks_def]; dsimp only [D2, D1]; field_simp [hk1]
    rw [hden', hsKE', ks_def]
    have hD1k : D1 / r.k1 ≠ 0 := div_ne_zero hD1 hk1
    have hD2k : D2 / r.k1 ^ 2 ≠ 0 := div_ne_zero hD2 (pow_ne_zero 2 hk1)
    have hden'' : r.k1 * (D1 / r.k1) * (D2 / r.k1 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk1 hD1k) hD2k
    field_simp [hk1, hD1, hD2, hden'']
  have hpoly : ∀ ε : ℝ,
      let q : ReactionRates := { r with k0 := ε * r.k0, k2 := ε * r.k2 }
      q.cDot s (ζ0 + ε * ζ1) - (dζ0 + ε * dζ1) * q.sDot s (ζ0 + ε * ζ1) =
        (-r.k2 * ζ1 - dζ1 * (r.k0 + r.k1 * s * ζ1 + r.km1 * ζ1)) * ε ^ 2 := by
    intro ε q
    have h0 : r.k1 * (r.eT - ζ0) * s - r.km1 * ζ0 = 0 := by
      rw [hζ0]; field_simp [hD1]; dsimp only [D1]; ring
    have h1 : -(r.k1 * s + r.km1) * ζ1 * (1 + dζ0) - r.k2 * ζ0 - dζ0 * r.k0 = 0 := by
      rw [hζ0, hdζ0, hζ1]
      field_simp [hD1, hD2]
      dsimp only [D2, D1]
      ring
    simp only [q, cDot_apply, sDot_apply]
    linear_combination (1 + dζ0 + ε * dζ1) * h0 + ε * h1
  simp_rw [hpoly]
  exact isBigO_const_mul_self _ _ _

/-- **Section 5.3, line 663**: For positive parameters and every $s > 0$, the sQSSA $w(s)$ lies
strictly below the quasi-equilibrium approximation (QEA) $k_1 e_T s / (k_1 s + k_{-1})$. -/
theorem cNullcline_lt_qeaCurve {r : ReactionRates} (hr : r.IsPos) {s : ℝ} (hs : 0 < s) :
    r.cNullcline s < r.k1 * r.eT * s / (r.k1 * s + r.km1) := by
  rw [isPos_iff] at hr
  rcases hr with ⟨_, heT, hk1, hk2, hkm1⟩
  rw [cNullcline_apply]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-! ### 4. Section 5.4: TFPV $(k_0, k_1)$ Expansion and Linear Regime -/

/-- **Section 5.4, eq. line 672**: Along $(k_0, k_1) \mapsto \varepsilon (k_0^*, k_1^*)$, the
dimensionless second Fraser iterate $\mathcal{C}_2(s) / e_T$ satisfies the exact $O(\varepsilon^3)$
expansion
$$
  \frac{\mathcal{C}_2(s)}{e_T} = \frac{k_1^* s}{k_{-1} + k_2} \varepsilon -
    \frac{k_1^* (k_1^* s (s (k_{-1} + k_2) - k_2 e_T) + k_0^* (k_{-1} + k_2))}{(k_{-1} + k_2)^3}
    \varepsilon^2 + O(\varepsilon^3).
$$ -/
theorem fraserIterTwo_k0k1_expansion (r : ReactionRates) (heT : r.eT ≠ 0)
    (hsum : r.km1 + r.k2 ≠ 0) (s : ℝ) :
    (fun ε : ℝ ↦
      ({ r with k0 := ε * r.k0, k1 := ε * r.k1 } : ReactionRates).fraserIterTwo s / r.eT -
        (r.k1 * s / (r.km1 + r.k2) * ε -
          r.k1 * (r.k1 * s * (s * (r.km1 + r.k2) - r.k2 * r.eT) + r.k0 * (r.km1 + r.k2)) /
            (r.km1 + r.k2) ^ 3 * ε ^ 2))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  let S : ℝ := r.km1 + r.k2
  have hS : S ≠ 0 := hsum
  let c1 : ℝ := r.k1 * s / S
  let c2 : ℝ := -(r.k1 * (r.k1 * s * (s * S - r.k2 * r.eT) + r.k0 * S) / S ^ 3)
  let P_den : ℝ → ℝ := fun ε ↦
    (ε * r.k1 * s + r.km1) * ((ε * r.k1 * s + S) ^ 2 + ε * r.k1 * r.eT * S) +
      r.k2 * (ε * r.k1 * s + S) ^ 2
  have hP0 : P_den 0 = S ^ 3 := by dsimp only [P_den, S]; ring
  have hP_cont : Continuous P_den := by fun_prop
  have hP_lim : Tendsto P_den (𝓝 0) (𝓝 (S ^ 3)) := hP0 ▸ hP_cont.tendsto 0
  have hP_ne : ∀ᶠ ε : ℝ in 𝓝 0, P_den ε ≠ 0 := hP_lim.eventually_ne (pow_ne_zero 3 hS)
  have hP_bd : ∀ᶠ ε : ℝ in 𝓝 0, |S ^ 3| / 2 ≤ |P_den ε| :=
    hP_lim.norm.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr (pow_ne_zero 3 hS))))
  have hD_lim : Tendsto (fun ε : ℝ ↦ ε * r.k1 * s + S) (𝓝 0) (𝓝 S) := by
    simpa using (by fun_prop : Continuous fun ε : ℝ ↦ ε * r.k1 * s + S).tendsto 0
  have hD_ne : ∀ᶠ ε : ℝ in 𝓝 0, ε * r.k1 * s + S ≠ 0 := hD_lim.eventually_ne hS
  have hexact : ∃ Q : ℝ → ℝ, Continuous Q ∧ ∀ᶠ ε : ℝ in 𝓝 0,
      ({ r with k0 := ε * r.k0, k1 := ε * r.k1 } : ReactionRates).fraserIterTwo s / r.eT -
        (c1 * ε + c2 * ε ^ 2) = (Q ε / P_den ε) * ε ^ 3 := by
    let N : ℝ → ℝ := fun ε ↦
      ε * r.k1 * s * ((ε * r.k1 * s + S) ^ 2 + ε * r.k1 * r.eT * S) -
        ε * r.k0 * (ε * r.k1 * S)
    let p1 : ℝ := 3 * r.k1 * s * S ^ 2 + r.km1 * r.k1 * r.eT * S
    let p2 : ℝ := 3 * r.k1 ^ 2 * s ^ 2 * S + r.k1 ^ 2 * s * r.eT * S
    let p3 : ℝ := r.k1 ^ 3 * s ^ 3
    have hP_exp : ∀ ε : ℝ, P_den ε = S ^ 3 + p1 * ε + p2 * ε ^ 2 + p3 * ε ^ 3 := fun ε ↦ by
      dsimp only [P_den, p1, p2, p3, S]; ring
    let n1 : ℝ := r.k1 * s * S ^ 2
    let n2 : ℝ := 2 * r.k1 ^ 2 * s ^ 2 * S + r.k1 ^ 2 * s * r.eT * S - r.k0 * r.k1 * S
    let n3 : ℝ := r.k1 ^ 3 * s ^ 3
    have hN_exp : ∀ ε : ℝ, N ε = n1 * ε + n2 * ε ^ 2 + n3 * ε ^ 3 := fun ε ↦ by
      dsimp only [N, n1, n2, n3, S]; ring
    have hcoeff1 : n1 - c1 * S ^ 3 = 0 := by
      dsimp only [n1, c1]; field_simp [hS]; ring
    have hcoeff2 : n2 - c1 * p1 - c2 * S ^ 3 = 0 := by
      dsimp only [n2, c1, p1, c2, S]; field_simp [hS]; ring
    let Qpoly : ℝ → ℝ := fun ε ↦ (n3 - c1 * p2 - c2 * p1) + (-c1 * p3 - c2 * p2) * ε +
      (-c2 * p3) * ε ^ 2
    refine ⟨Qpoly, by fun_prop, ?_⟩
    filter_upwards [hP_ne, hD_ne] with ε hPε hDε
    have hfras :
        ({ r with k0 := ε * r.k0, k1 := ε * r.k1 } : ReactionRates).fraserIterTwo s / r.eT =
          N ε / P_den ε := by
      simp only [fraserIterTwo_apply, fraserOp_apply, cNullclineDeriv_apply]
      have hD_eq : ε * r.k1 * s + r.km1 + r.k2 = ε * r.k1 * s + S := by dsimp only [S]; ring
      rw [hD_eq]
      have hnum_eq : ε * r.k1 * r.eT * s *
            (1 + ε * r.k1 * r.eT * S / (ε * r.k1 * s + S) ^ 2) -
            ε * r.k0 * (ε * r.k1 * r.eT * S / (ε * r.k1 * s + S) ^ 2) =
          r.eT * N ε / (ε * r.k1 * s + S) ^ 2 := by
        dsimp only [N]; field_simp [hDε]
      have hden_eq : (ε * r.k1 * s + r.km1) *
            (1 + ε * r.k1 * r.eT * S / (ε * r.k1 * s + S) ^ 2) + r.k2 =
          P_den ε / (ε * r.k1 * s + S) ^ 2 := by
        dsimp only [P_den]; field_simp [hDε]
      have hS_eq : r.km1 + r.k2 = S := rfl
      rw [hS_eq, hnum_eq, hden_eq]
      field_simp [heT, hPε, hDε]
    rw [hfras, div_sub' hPε, mul_comm (Qpoly ε / P_den ε), ← mul_div_assoc,
      div_eq_div_iff hPε hPε]
    have hnum_id : N ε - (c1 * ε + c2 * ε ^ 2) * P_den ε = ε ^ 3 * Qpoly ε := by
      rw [hN_exp, hP_exp]
      dsimp only [Qpoly]
      linear_combination ε * hcoeff1 + ε ^ 2 * hcoeff2
    linear_combination P_den ε * hnum_id
  rcases hexact with ⟨Q, hQ_cont, hQ_eq⟩
  have hQ_bd : ∀ᶠ ε : ℝ in 𝓝 0, |Q ε| ≤ |Q 0| + 1 :=
    (hQ_cont.continuousAt.norm.tendsto).eventually (ge_mem_nhds (lt_add_one |Q 0|))
  rw [isBigO_iff]
  refine ⟨2 * (|Q 0| + 1) / |S ^ 3|, ?_⟩
  filter_upwards [hQ_eq, hQ_bd, hP_bd] with ε hε_eq hε_Q hε_P
  have hS3_pos : 0 < |S ^ 3| := abs_pos.mpr (pow_ne_zero 3 hS)
  have hP_pos : 0 < |P_den ε| := lt_of_lt_of_le (half_pos hS3_pos) hε_P
  rw [show r.k1 * s / (r.km1 + r.k2) * ε -
      r.k1 * (r.k1 * s * (s * (r.km1 + r.k2) - r.k2 * r.eT) + r.k0 * (r.km1 + r.k2)) /
        (r.km1 + r.k2) ^ 3 * ε ^ 2 = c1 * ε + c2 * ε ^ 2 by dsimp only [c1, c2, S]; ring]
  rw [hε_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div]
  have hdiv : |Q ε| / |P_den ε| ≤ 2 * (|Q 0| + 1) / |S ^ 3| := by
    rw [div_le_div_iff₀ hP_pos hS3_pos]
    have : |Q ε| * |S ^ 3| ≤ (|Q 0| + 1) * |S ^ 3| := mul_le_mul_of_nonneg_right hε_Q hS3_pos.le
    nlinarith [abs_nonneg (Q 0)]
  exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg (ε ^ 3))

/-- **Section 5.4, eq. line 676**: Substituting $c = \varepsilon \frac{k_1^* e_T s}{k_{-1} + k_2} +
O(\varepsilon^2)$ into $\dot{s}$ under $(k_0, k_1) \mapsto \varepsilon (k_0^*, k_1^*)$ gives
$\dot{s} = \varepsilon \left(k_0^* - \frac{k_2 e_T s}{(k_{-1} + k_2) / k_1^*}\right) +
O(\varepsilon^2)$. -/
theorem sDot_k0k1_linear_limit (r : ReactionRates) (hk1 : r.k1 ≠ 0) (hsum : r.km1 + r.k2 ≠ 0)
    (s : ℝ) {cFun : ℝ → ℝ}
    (hc : (fun ε : ℝ ↦ cFun ε - r.eT * (r.k1 * s / (r.km1 + r.k2)) * ε) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2)) :
    (fun ε : ℝ ↦
      ({ r with k0 := ε * r.k0, k1 := ε * r.k1 } : ReactionRates).sDot s (cFun ε) -
        (r.k0 - r.k2 * r.eT * s / r.km) * ε)
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let c0 : ℝ := r.eT * (r.k1 * s / (r.km1 + r.k2))
  have hkm_ne : r.km ≠ 0 := by rw [km_def]; exact div_ne_zero hsum hk1
  have hkm_mul : r.km * r.k1 = r.km1 + r.k2 := by rw [km_def, div_mul_cancel₀ _ hk1]
  have hdecomp : ∀ ε : ℝ,
      ({ r with k0 := ε * r.k0, k1 := ε * r.k1 } : ReactionRates).sDot s (cFun ε) -
        (r.k0 - r.k2 * r.eT * s / r.km) * ε =
      (r.km1 + ε * r.k1 * s) * (cFun ε - c0 * ε) + (r.k1 * s * c0) * ε ^ 2 := by
    intro ε
    simp only [sDot_apply, c0]
    field_simp [hkm_ne, hsum]
    linear_combination -r.k2 * r.eT * s * ε * hkm_mul
  simp_rw [hdecomp]
  have h1 : (fun ε : ℝ ↦ (r.km1 + ε * r.k1 * s) * (cFun ε - c0 * ε)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
    have hbdd : (fun ε : ℝ ↦ r.km1 + ε * r.k1 * s) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (by fun_prop : Continuous fun ε : ℝ ↦ r.km1 + ε * r.k1 * s).continuousAt.isBigO_one ℝ
    simpa only [one_mul] using hbdd.mul hc
  have h2 : (fun ε : ℝ ↦ (r.k1 * s * c0) * ε ^ 2) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
    isBigO_const_mul_self _ _ _
  exact h1.add h2

end ReactionRates

end Papers.arxiv_2101_05532
