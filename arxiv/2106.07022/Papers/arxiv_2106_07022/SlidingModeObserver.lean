module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Al-Jodah, Marwah Alwan, "Robust Speed
   Control Methodology for Variable Speed Wind Turbines", arXiv:2106.07022 (v1),
   https://arxiv.org/abs/2106.07022. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2106_07022.TurbineModel

/-!
# PI Sliding-Mode Control and Adaptive Fuzzy Disturbance Observer Stability

Formalizes the proportional-integral sliding-mode controller, normalized fuzzy basis functions,
adaptive fuzzy disturbance observer (AFDO), and Lyapunov stability conditions from Section III
of Ammar Al-Jodah and Marwah Alwan, *Robust Speed Control Methodology for Variable Speed Wind
Turbines* (`arXiv:2106.07022v1`).

## Main declarations

- `Papers.arxiv_2106_07022.SlidingModeGains`: Controller gains $(k_p, k_i, k_1, k_2)$.
- `Papers.arxiv_2106_07022.piSlidingSurface` and
  `Papers.arxiv_2106_07022.piSlidingSurface_hasDerivAt`: PI sliding variable
  $s = k_p e + k_i \int e$ and its time derivative
  $\dot{s} = k_p(\dot{\omega}_{\mathrm{rot}} - \dot{\omega}_{\mathrm{ref}}) + k_i e$.
- `Papers.arxiv_2106_07022.realSign`,
  `Papers.arxiv_2106_07022.equivalentControl`,
  `Papers.arxiv_2106_07022.switchingControl`, and
  `Papers.arxiv_2106_07022.smoothSwitchingControl`: Signum function, equivalent control
  $u_{\mathrm{eq}}$, discontinuous switching control $u_{\mathrm{sw}}$, and boundary-layer
  $\tanh$ approximation.
- `Papers.arxiv_2106_07022.smcLyapunov`,
  `Papers.arxiv_2106_07022.smc_lyapunov_deriv_bound`,
  `Papers.arxiv_2106_07022.smc_lyapunov_antitone`, and
  `Papers.arxiv_2106_07022.smc_finite_time_reaching`: Lyapunov derivative bound
  $\dot{V}_1 \le -k_1 s^2 - \frac{k_p}{J_t}|s|\left(\frac{J_t k_2}{k_p} - |\tilde{d}|\right)$,
  monotonicity of $V_1 = \frac{1}{2}s^2$, and finite-time reaching of the sliding manifold $s = 0$
  under the gain condition $J_t k_2 / k_p > |\tilde{d}|$.
- `Papers.arxiv_2106_07022.fuzzyBasis`, `Papers.arxiv_2106_07022.sum_fuzzyBasis_eq_one`, and
  `Papers.arxiv_2106_07022.fuzzyDisturbanceEstimate`: Two-input product-inference normalized
  fuzzy basis on `EuclideanSpace ℝ (Fin m × Fin m)` and disturbance approximation
  $\hat{d}(\bar{\omega} \mid \hat{\theta}) = \langle \hat{\theta}, \psi(\bar{\omega}) \rangle$.
- `Papers.arxiv_2106_07022.afdo_error_dynamics_state`,
  `Papers.arxiv_2106_07022.compositeLyapunov`,
  `Papers.arxiv_2106_07022.composite_lyapunov_deriv_identity_and_bound`, and
  `Papers.arxiv_2106_07022.composite_lyapunov_deriv_nonpos_outside_ball`: AFDO error dynamics,
  parameter adaptation law $\dot{\hat{\theta}} = -\bar{\gamma}\zeta\psi(\bar{\omega})$, composite
  Lyapunov bound
  $\dot{V}_2 \le -(k_p/J_t)|s|(J_t k_2/k_p - |\tilde{d}|)$
  $- (\sigma/2)(\zeta^2 - \epsilon^2/\sigma^2)$,
  and negative semi-definiteness outside the residual ball $\zeta^2 \le \epsilon^2/\sigma^2$.
- `Papers.arxiv_2106_07022.wind_turbine_closed_loop_nonvacuous`: Concrete instantiation of Table I
  turbine parameters, controller gains, and fuzzy basis verifying joint satisfiability of all
  hypotheses on a non-degenerate closed-loop trajectory.

## Source correspondence

- `conference_101719.tex`, Section III (`Control method design`, lines 129-239, Eqs. (17)-(43)).
- `conference_101719.tex`, Section IV (`Results`, line 254, boundary-layer smoothing
  $\tanh(s/0.001)$).

## Formalization Notes

- In `conference_101719.tex`, Eq. (17) writes $s = k_p \dot{e} + k_i e$, whereas Eq. (18) writes
  $\dot{s} = k_p(\dot{\omega}_{\mathrm{rot}} - \dot{\omega}_{\mathrm{ref}}) + k_i e$, which is
  the time derivative of the PI sliding surface $s = k_p e + k_i \int e$ (matching Fig.
  `smc_bd.pdf`). Formalized in `piSlidingSurface` and `piSlidingSurface_hasDerivAt` with
  counterexample `sliding_surface_definition_erratum_counterexample`.
- In `conference_101719.tex`, Eq. (25) writes $k_s \mathrm{sgn}(s)$ for
  $k_2 \mathrm{sgn}(s)$ (cf. Eqs. (24), (26)-(27)) and writes $+\frac{k_p}{J_t}\tilde{d}$ (which
  matches $\tilde{d} = d - \hat{d}$).
- In `conference_101719.tex`, Eqs. (32)-(33) define $\zeta = x_2 - z$ with
  $x_2 = \omega_2 = \dot{\omega}_{\mathrm{rot}}$ and
  $\dot{z} = -\sigma z + p(\bar{\omega}, u, \hat{\theta})$ containing $+\sigma \omega_2$, which
  yields $\dot{\zeta} = \dot{\omega}_2 - \dot{z} = -\sigma \zeta + (\dot{\omega}_2 - \omega_2) +
  \frac{1}{J_t}(\hat{d} - d)$
  rather than Eq. (35)'s $\dot{\zeta} = -\sigma \zeta + \frac{1}{J_t}(\hat{d} - d)$. Formalized
  directly from Eq. (35) in `afdo_error_dynamics_state` with counterexample
  `afdo_observer_definition_erratum_counterexample`.
- In `conference_101719.tex`, Eq. (40) writes $\dot{\tilde{\theta}} = -\bar{\gamma}\zeta\psi$
  while Eq. (41) drops the minus sign and prints $\dot{\hat{\theta}} = \bar{\gamma}\zeta\psi$;
  Eq. (40)'s sign is required for the cross-term cancellation in Eq. (39) yielding Eqs. (42)-(43).
-/

public section

namespace Papers.arxiv_2106_07022

open scoped RealInnerProductSpace

noncomputable section

/-- Real-valued signum function $\mathrm{sgn}(s) \in \{-1, 0, 1\}$. -/
def realSign (s : ℝ) : ℝ :=
  if s < 0 then -1 else if 0 < s then 1 else 0

theorem realSign_def (s : ℝ) :
    realSign s = if s < 0 then -1 else if 0 < s then 1 else 0 := by
  unfold realSign; rfl

@[simp]
theorem realSign_of_neg {s : ℝ} (hs : s < 0) : realSign s = -1 := by
  unfold realSign
  split_ifs
  rfl

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  unfold realSign
  simp

@[simp]
theorem realSign_of_pos {s : ℝ} (hs : 0 < s) : realSign s = 1 := by
  unfold realSign
  split_ifs
  · linarith
  · rfl

@[simp]
theorem mul_realSign (s : ℝ) : s * realSign s = |s| := by
  rcases lt_trichotomy s 0 with hNeg | rfl | hPos
  · rw [realSign_of_neg hNeg, abs_of_neg hNeg]
    ring
  · simp
  · rw [realSign_of_pos hPos, abs_of_pos hPos]
    ring

/-- Proportional-integral sliding-mode controller gains $(k_p, k_i, k_1, k_2)$. -/
@[ext]
structure SlidingModeGains where
  /-- Proportional sliding-surface gain $k_p$. -/
  kp : ℝ
  /-- Integral sliding-surface gain $k_i$. -/
  ki : ℝ
  /-- Linear reaching gain $k_1$. -/
  k1 : ℝ
  /-- Discontinuous switching gain $k_2$. -/
  k2 : ℝ

/-- Proportional-integral sliding variable $s = k_p e + k_i \int e$, where
$e = \omega_{\mathrm{rot}} - \omega_{\mathrm{ref}}$ is the rotor speed tracking error and
`intE` is an antiderivative of $e$. -/
def piSlidingSurface (g : SlidingModeGains) (e intE : ℝ) : ℝ :=
  g.kp * e + g.ki * intE

theorem piSlidingSurface_def (g : SlidingModeGains) (e intE : ℝ) :
    piSlidingSurface g e intE = g.kp * e + g.ki * intE := by
  unfold piSlidingSurface; rfl

/-- Derivative-type expression $k_p \dot{e} + k_i e$ printed in Eq. (17). -/
def erratumDerivativeSlidingSurface (g : SlidingModeGains) (e de : ℝ) : ℝ :=
  g.kp * de + g.ki * e

/-- Counterexample showing that differentiating Eq. (17)'s
$s(t) = k_p \dot{e}(t) + k_i e(t)$ for $e(t) = t^2$ at $t = 1$ with $k_p = 1, k_i = 1$ gives
$\dot{s}(1) = 4 \ne 3 = k_p \dot{e}(1) + k_i e(1)$, whereas `piSlidingSurface` satisfies
Eq. (18). -/
theorem sliding_surface_definition_erratum_counterexample :
    ∃ (g : SlidingModeGains) (e de d2e : ℝ → ℝ) (t : ℝ),
      HasDerivAt e (de t) t ∧
      HasDerivAt de (d2e t) t ∧
      HasDerivAt (fun τ ↦ erratumDerivativeSlidingSurface g (e τ) (de τ))
        (g.kp * d2e t + g.ki * de t) t ∧
      g.kp * d2e t + g.ki * de t ≠ g.kp * de t + g.ki * e t := by
  refine ⟨⟨1, 1, 0, 0⟩, fun τ ↦ τ ^ 2, fun τ ↦ 2 * τ, fun _ ↦ 2, 1, ?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_pow 2 (1 : ℝ))
  · simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ))
  · unfold erratumDerivativeSlidingSurface
    have he : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ))
    have hde : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ))
    exact (hde.const_mul (1 : ℝ)).add (he.const_mul (1 : ℝ))
  · norm_num

/-- Time derivative of the PI sliding variable
$s(t) = k_p (\omega_{\mathrm{rot}}(t) - \omega_{\mathrm{ref}}(t)) + k_i I_e(t)$:
$\dot{s}(t) = k_p(\dot{\omega}_{\mathrm{rot}}(t) - \dot{\omega}_{\mathrm{ref}}(t)) + k_i e(t)$. -/
theorem piSlidingSurface_hasDerivAt (g : SlidingModeGains) (ωRot ωRef intE : ℝ → ℝ)
    (t dωRot dωRef : ℝ)
    (hRot : HasDerivAt ωRot dωRot t)
    (hRef : HasDerivAt ωRef dωRef t)
    (hInt : HasDerivAt intE (ωRot t - ωRef t) t) :
    HasDerivAt (fun τ ↦ piSlidingSurface g (ωRot τ - ωRef τ) (intE τ))
      (g.kp * (dωRot - dωRef) + g.ki * (ωRot t - ωRef t)) t := by
  unfold piSlidingSurface
  exact ((hRot.sub hRef).const_mul g.kp).add (hInt.const_mul g.ki)

/-- Equivalent control law
$u_{\mathrm{eq}} = \tau_{\mathrm{aero}} - B_t\omega_{\mathrm{rot}} - J_t\dot{\omega}_{\mathrm{ref}}$
$+ (J_t k_i/k_p) e + \hat{d}$
designed to cancel known dynamics and estimated disturbance on the sliding surface. -/
def equivalentControl (Jt Bt : ℝ) (g : SlidingModeGains)
    (τAero ωRot dωRef e dHat : ℝ) : ℝ :=
  τAero - Bt * ωRot - Jt * dωRef + (Jt * g.ki / g.kp) * e + dHat

theorem equivalentControl_def (Jt Bt : ℝ) (g : SlidingModeGains)
    (τAero ωRot dωRef e dHat : ℝ) :
    equivalentControl Jt Bt g τAero ωRot dωRef e dHat =
      τAero - Bt * ωRot - Jt * dωRef + (Jt * g.ki / g.kp) * e + dHat := by
  unfold equivalentControl; rfl

/-- Discontinuous sliding-mode switching control law
$u_{\mathrm{sw}} = \frac{J_t}{k_p}(k_1 s + k_2 \mathrm{sgn}(s))$. -/
def switchingControl (Jt : ℝ) (g : SlidingModeGains) (s : ℝ) : ℝ :=
  (Jt / g.kp) * (g.k1 * s + g.k2 * realSign s)

theorem switchingControl_def (Jt : ℝ) (g : SlidingModeGains) (s : ℝ) :
    switchingControl Jt g s = (Jt / g.kp) * (g.k1 * s + g.k2 * realSign s) := by
  unfold switchingControl; rfl

/-- Boundary-layer smooth switching control law replacing $\mathrm{sgn}(s)$ with
$\tanh(s / \delta)$ (with $\delta = 0.001$ in Section IV) to eliminate chattering. -/
def smoothSwitchingControl (Jt δ : ℝ) (g : SlidingModeGains) (s : ℝ) : ℝ :=
  (Jt / g.kp) * (g.k1 * s + g.k2 * Real.tanh (s / δ))

theorem smoothSwitchingControl_def (Jt δ : ℝ) (g : SlidingModeGains) (s : ℝ) :
    smoothSwitchingControl Jt δ g s = (Jt / g.kp) * (g.k1 * s + g.k2 * Real.tanh (s / δ)) := by
  unfold smoothSwitchingControl; rfl

/-- Closed-loop sliding variable dynamics under
$\tau_{\mathrm{gen}} = u_{\mathrm{eq}} + u_{\mathrm{sw}}$:
$\dot{s} = -k_1 s - k_2 \mathrm{sgn}(s) + \frac{k_p}{J_t}\tilde{d}$, where
$\tilde{d} = d - \hat{d}$. -/
theorem smc_sliding_dynamics (Jt Bt : ℝ) (hJt : Jt ≠ 0) (g : SlidingModeGains) (hkp : g.kp ≠ 0)
    (τAero ωRot dωRot dωRef e s d dHat : ℝ)
    (hDyn : dωRot = (1 / Jt) * τAero - (Bt / Jt) * ωRot -
      (1 / Jt) * (equivalentControl Jt Bt g τAero ωRot dωRef e dHat +
        switchingControl Jt g s) + (1 / Jt) * d) :
    g.kp * (dωRot - dωRef) + g.ki * e =
      -g.k1 * s - g.k2 * realSign s + (g.kp / Jt) * (d - dHat) := by
  rw [hDyn]
  unfold equivalentControl switchingControl
  field_simp
  ring

/-- Quadratic Lyapunov candidate $V_1(s) = \frac{1}{2} s^2$ for the sliding variable. -/
def smcLyapunov (s : ℝ) : ℝ :=
  (1 / 2) * s ^ 2

theorem smcLyapunov_def (s : ℝ) : smcLyapunov s = (1 / 2) * s ^ 2 := by
  unfold smcLyapunov; rfl

/-- Time derivative of $V_1(s(t)) = \frac{1}{2} s(t)^2$ along a differentiable sliding
trajectory: $\dot{V}_1(t) = s(t)\dot{s}(t)$. -/
theorem smcLyapunov_hasDerivAt (s : ℝ → ℝ) (t ds : ℝ) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun τ ↦ smcLyapunov (s τ)) (s t * ds) t := by
  unfold smcLyapunov
  have hSq : HasDerivAt (fun τ ↦ s τ ^ 2) (2 * s t ^ 1 * ds) t := hs.pow 2
  convert hSq.const_mul (1 / 2 : ℝ) using 1
  ring

/-- Lyapunov derivative upper bound for the PI sliding-mode controller:
$\dot{V}_1 = s\dot{s} \le -k_1 s^2 - (k_p/J_t)|s|(J_t k_2/k_p - |\tilde{d}|)$. -/
theorem smc_lyapunov_deriv_bound (Jt : ℝ) (hJt : 0 < Jt) (g : SlidingModeGains) (hkp : 0 < g.kp)
    (s ds dTilde : ℝ)
    (hSlide : ds = -g.k1 * s - g.k2 * realSign s + (g.kp / Jt) * dTilde) :
    s * ds ≤ -g.k1 * s ^ 2 - (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) := by
  have hCross : s * dTilde ≤ |s| * |dTilde| := by
    calc
      s * dTilde ≤ |s * dTilde| := le_abs_self _
      _ = |s| * |dTilde| := abs_mul s dTilde
  calc
    s * ds = s * (-g.k1 * s - g.k2 * realSign s + (g.kp / Jt) * dTilde) := by rw [hSlide]
    _ = -g.k1 * s ^ 2 - g.k2 * (s * realSign s) + (g.kp / Jt) * (s * dTilde) := by ring
    _ = -g.k1 * s ^ 2 - g.k2 * |s| + (g.kp / Jt) * (s * dTilde) := by rw [mul_realSign]
    _ ≤ -g.k1 * s ^ 2 - g.k2 * |s| + (g.kp / Jt) * (|s| * |dTilde|) := by gcongr
    _ = -g.k1 * s ^ 2 - (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) := by
      have hkpNe : g.kp ≠ 0 := ne_of_gt hkp
      have hJtNe : Jt ≠ 0 := ne_of_gt hJt
      field_simp
      ring

/-- Under $k_1 \ge 0$ and the gain condition $\frac{J_t k_2}{k_p} > |\tilde{d}|$, the Lyapunov
derivative satisfies $\dot{V}_1 \le 0$ everywhere and $\dot{V}_1 < 0$ whenever $s \ne 0$. -/
theorem smc_lyapunov_nonpos_of_gain_cond (Jt : ℝ) (hJt : 0 < Jt)
    (g : SlidingModeGains) (hkp : 0 < g.kp) (hk1 : 0 ≤ g.k1)
    (s ds dTilde : ℝ)
    (hSlide : ds = -g.k1 * s - g.k2 * realSign s + (g.kp / Jt) * dTilde)
    (hGain : |dTilde| < Jt * g.k2 / g.kp) :
    s * ds ≤ 0 ∧ (s ≠ 0 → s * ds < 0) := by
  have hBound := smc_lyapunov_deriv_bound Jt hJt g hkp s ds dTilde hSlide
  have hMargin : 0 < Jt * g.k2 / g.kp - |dTilde| := sub_pos.mpr hGain
  have hTerm1 : 0 ≤ g.k1 * s ^ 2 := mul_nonneg hk1 (sq_nonneg s)
  have hTerm2 : 0 ≤ (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) :=
    mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hkp) (le_of_lt hJt)) (abs_nonneg s))
      (le_of_lt hMargin)
  refine ⟨by linarith, fun hs ↦ ?_⟩
  have hAbsPos : 0 < |s| := abs_pos.mpr hs
  have hStrict : 0 < (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) :=
    mul_pos (mul_pos (div_pos hkp hJt) hAbsPos) hMargin
  linarith

/-- Monotonicity of $V_1(s(t)) = \frac{1}{2}s(t)^2$ on a convex interval $D$ whenever the
switching gain condition $|d(t) - \hat{d}(t)| < J_t k_2 / k_p$ holds throughout $D$. -/
theorem smc_lyapunov_antitone (Jt : ℝ) (hJt : 0 < Jt) (g : SlidingModeGains)
    (hkp : 0 < g.kp) (hk1 : 0 ≤ g.k1)
    (D : Set ℝ) (hConv : Convex ℝ D) (s ds dTilde : ℝ → ℝ)
    (hs : ∀ t ∈ D, HasDerivAt s (ds t) t)
    (hSlide : ∀ t ∈ D, ds t = -g.k1 * s t - g.k2 * realSign (s t) + (g.kp / Jt) * dTilde t)
    (hGain : ∀ t ∈ D, |dTilde t| < Jt * g.k2 / g.kp) :
    AntitoneOn (fun t ↦ smcLyapunov (s t)) D := by
  refine antitoneOn_of_deriv_nonpos hConv ?_ ?_ ?_
  · intro t ht
    exact (smcLyapunov_hasDerivAt s t (ds t) (hs t ht)).continuousAt.continuousWithinAt
  · intro t ht
    have htD : t ∈ D := interior_subset ht
    exact (smcLyapunov_hasDerivAt s t (ds t) (hs t htD)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htD : t ∈ D := interior_subset ht
    have hD := smcLyapunov_hasDerivAt s t (ds t) (hs t htD)
    rw [hD.deriv]
    exact (smc_lyapunov_nonpos_of_gain_cond Jt hJt g hkp hk1 (s t) (ds t) (dTilde t)
      (hSlide t htD) (hGain t htD)).1

/-- Finite-time reaching bound on any interval $[t_0, t_1]$ where the sliding variable keeps
strict sign ($s(t) \ne 0$ for all $t \in [t_0, t_1]$) and a uniform gain margin
$J_t k_2 / k_p - |\tilde{d}(t)| \ge \eta_0 > 0$ holds:
$|s(t_1)| \le |s(t_0)| - \frac{k_p \eta_0}{J_t}(t_1 - t_0)$, so $s$ reaches $0$ within
$t_1 - t_0 \le \frac{J_t |s(t_0)|}{k_p \eta_0}$. -/
theorem smc_finite_time_reaching (Jt : ℝ) (hJt : 0 < Jt) (g : SlidingModeGains)
    (hkp : 0 < g.kp) (hk1 : 0 ≤ g.k1) (η₀ t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (s ds dTilde : ℝ → ℝ)
    (hs : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt s (ds t) t)
    (hSlide : ∀ t ∈ Set.Icc t₀ t₁,
      ds t = -g.k1 * s t - g.k2 * realSign (s t) + (g.kp / Jt) * dTilde t)
    (hMargin : ∀ t ∈ Set.Icc t₀ t₁, η₀ ≤ Jt * g.k2 / g.kp - |dTilde t|)
    (hNonzero : ∀ t ∈ Set.Icc t₀ t₁, s t ≠ 0) :
    |s t₁| ≤ |s t₀| - (g.kp * η₀ / Jt) * (t₁ - t₀) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · have hCont : ContinuousOn s (Set.Icc t₀ t₁) := fun t ht' ↦
      (hs t ht').continuousAt.continuousWithinAt
    obtain ⟨c, hc, hMVT⟩ :=
      exists_hasDerivAt_eq_slope s ds hlt hCont (fun t ht' ↦ hs t (Set.Ioo_subset_Icc_self ht'))
    have hcIcc : c ∈ Set.Icc t₀ t₁ := Set.Ioo_subset_Icc_self hc
    have hSameSign : ∀ a ∈ Set.Icc t₀ t₁, ∀ b ∈ Set.Icc t₀ t₁, 0 < s a * s b := by
      intro a ha b hb
      rcases lt_or_gt_of_ne (hNonzero a ha) with haNeg | haPos
      · rcases lt_or_gt_of_ne (hNonzero b hb) with hbNeg | hbPos
        · exact mul_pos_of_neg_of_neg haNeg hbNeg
        · exfalso
          rcases le_total a b with hab | hba
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hab
              (hCont.mono (Set.Icc_subset_Icc ha.1 hb.2))
              ⟨le_of_lt haNeg, le_of_lt hbPos⟩
            exact hNonzero z ⟨le_trans ha.1 hz.1, le_trans hz.2 hb.2⟩ hz0
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hba
              (hCont.mono (Set.Icc_subset_Icc hb.1 ha.2))
              ⟨le_of_lt haNeg, le_of_lt hbPos⟩
            exact hNonzero z ⟨le_trans hb.1 hz.1, le_trans hz.2 ha.2⟩ hz0
      · rcases lt_or_gt_of_ne (hNonzero b hb) with hbNeg | hbPos
        · exfalso
          rcases le_total a b with hab | hba
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab
              (hCont.mono (Set.Icc_subset_Icc ha.1 hb.2))
              ⟨le_of_lt hbNeg, le_of_lt haPos⟩
            exact hNonzero z ⟨le_trans ha.1 hz.1, le_trans hz.2 hb.2⟩ hz0
          · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hba
              (hCont.mono (Set.Icc_subset_Icc hb.1 ha.2))
              ⟨le_of_lt hbNeg, le_of_lt haPos⟩
            exact hNonzero z ⟨le_trans hb.1 hz.1, le_trans hz.2 ha.2⟩ hz0
        · exact mul_pos haPos hbPos
    have hIVT0 := hSameSign t₀ ⟨le_rfl, ht⟩ c hcIcc
    have hIVT1 := hSameSign c hcIcc t₁ ⟨ht, le_rfl⟩
    have hBoundC := smc_lyapunov_deriv_bound Jt hJt g hkp (s c) (ds c) (dTilde c) (hSlide c hcIcc)
    have hMarginC : (g.kp / Jt) * |s c| * η₀ ≤
        (g.kp / Jt) * |s c| * (Jt * g.k2 / g.kp - |dTilde c|) :=
      mul_le_mul_of_nonneg_left (hMargin c hcIcc)
        (mul_nonneg (div_nonneg (le_of_lt hkp) (le_of_lt hJt)) (abs_nonneg (s c)))
    have hk1Sq : 0 ≤ g.k1 * (s c) ^ 2 := mul_nonneg hk1 (sq_nonneg (s c))
    have hSds : s c * ds c ≤ -((g.kp * η₀ / Jt) * |s c|) := by
      have hMulEq : (g.kp / Jt) * |s c| * η₀ = (g.kp * η₀ / Jt) * |s c| := by ring
      linarith
    have hSlopeEq : s t₁ - s t₀ = ds c * (t₁ - t₀) := by
      rw [hMVT, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))]
    rcases lt_or_gt_of_ne (hNonzero c hcIcc) with hcNeg | hcPos
    · have ht0Neg : s t₀ < 0 := by
        by_contra hGe
        rw [not_lt] at hGe
        linarith [mul_nonpos_of_nonneg_of_nonpos hGe (le_of_lt hcNeg)]
      have ht1Neg : s t₁ < 0 := by
        by_contra hGe
        rw [not_lt] at hGe
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcNeg) hGe]
      rw [abs_of_neg ht1Neg, abs_of_neg ht0Neg]
      have hAbsC : |s c| = -s c := abs_of_neg hcNeg
      rw [hAbsC] at hSds
      have hPosSc : 0 < -s c := neg_pos.mpr hcNeg
      have hDsGe : g.kp * η₀ / Jt ≤ ds c := by
        have : (-s c) * (g.kp * η₀ / Jt) ≤ (-s c) * ds c := by linarith
        exact le_of_mul_le_mul_left this hPosSc
      nlinarith [sub_pos.mpr hlt]
    · have ht0Pos : 0 < s t₀ := by
        by_contra hLe
        rw [not_lt] at hLe
        linarith [mul_nonpos_of_nonpos_of_nonneg hLe (le_of_lt hcPos)]
      have ht1Pos : 0 < s t₁ := by
        by_contra hLe
        rw [not_lt] at hLe
        linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcPos) hLe]
      rw [abs_of_pos ht1Pos, abs_of_pos ht0Pos]
      have hAbsC : |s c| = s c := abs_of_pos hcPos
      rw [hAbsC] at hSds
      have hDsLe : ds c ≤ -(g.kp * η₀ / Jt) := by
        have : s c * ds c ≤ s c * (-(g.kp * η₀ / Jt)) := by linarith
        exact le_of_mul_le_mul_left this hcPos
      nlinarith [sub_pos.mpr hlt]

/-- Product-inference rule firing strength $\prod_{i=1}^2 \mu_{A_i^{l_i}}(\bar{\omega}_i)$ for a
two-input fuzzy system with $m$ membership functions per input. -/
def fuzzyBasisProduct {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) (l : Fin m × Fin m) : ℝ :=
  μ₁ l.1 * μ₂ l.2

theorem fuzzyBasisProduct_def {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) (l : Fin m × Fin m) :
    fuzzyBasisProduct μ₁ μ₂ l = μ₁ l.1 * μ₂ l.2 := by
  unfold fuzzyBasisProduct; rfl

/-- Normalized two-input fuzzy basis vector $\psi(\bar{\omega}) \in \mathbb{R}^{m \times m}$ with
product-inference components
$\psi_{l_1, l_2}(\bar{\omega}) = \mu_{A_1^{l_1}}(\bar{\omega}_1)\mu_{A_2^{l_2}}(\bar{\omega}_2)$
$/ \sum_{j_1, j_2} \mu_{A_1^{j_1}}(\bar{\omega}_1)\mu_{A_2^{j_2}}(\bar{\omega}_2)$. -/
def fuzzyBasis {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m × Fin m) :=
  (WithLp.equiv 2 (Fin m × Fin m → ℝ)).symm fun l ↦
    fuzzyBasisProduct μ₁ μ₂ l / ∑ k : Fin m × Fin m, fuzzyBasisProduct μ₁ μ₂ k

@[simp]
theorem fuzzyBasis_apply {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) (l : Fin m × Fin m) :
    fuzzyBasis μ₁ μ₂ l =
      fuzzyBasisProduct μ₁ μ₂ l / ∑ k : Fin m × Fin m, fuzzyBasisProduct μ₁ μ₂ k := by
  unfold fuzzyBasis; rfl

/-- Non-negativity of every normalized fuzzy basis coordinate when membership grades are
non-negative. -/
theorem fuzzyBasis_nonneg {m : ℕ} (μ₁ μ₂ : Fin m → ℝ)
    (hμ₁ : ∀ i, 0 ≤ μ₁ i) (hμ₂ : ∀ j, 0 ≤ μ₂ j) (l : Fin m × Fin m) :
    0 ≤ fuzzyBasis μ₁ μ₂ l := by
  rw [fuzzyBasis_apply]
  refine div_nonneg (mul_nonneg (hμ₁ l.1) (hμ₂ l.2)) ?_
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ₁ k.1) (hμ₂ k.2)

/-- Partition-of-unity property $\sum_{l_1, l_2} \psi_{l_1, l_2}(\bar{\omega}) = 1$ whenever the
denominator of total rule firing strengths is nonzero. -/
theorem sum_fuzzyBasis_eq_one {m : ℕ} (μ₁ μ₂ : Fin m → ℝ)
    (hDenom : (∑ k : Fin m × Fin m, fuzzyBasisProduct μ₁ μ₂ k) ≠ 0) :
    (∑ l : Fin m × Fin m, fuzzyBasis μ₁ μ₂ l) = 1 := by
  simp only [fuzzyBasis_apply]
  rw [← Finset.sum_div, div_self hDenom]

/-- Upper bound $\psi_{l_1, l_2}(\bar{\omega}) \le 1$ for non-negative membership grades with
strictly positive total firing strength. -/
theorem fuzzyBasis_le_one {m : ℕ} (μ₁ μ₂ : Fin m → ℝ)
    (hμ₁ : ∀ i, 0 ≤ μ₁ i) (hμ₂ : ∀ j, 0 ≤ μ₂ j)
    (hDenomPos : 0 < ∑ k : Fin m × Fin m, fuzzyBasisProduct μ₁ μ₂ k) (l : Fin m × Fin m) :
    fuzzyBasis μ₁ μ₂ l ≤ 1 := by
  rw [fuzzyBasis_apply, div_le_one hDenomPos]
  exact Finset.single_le_sum (f := fuzzyBasisProduct μ₁ μ₂)
    (fun k _ ↦ mul_nonneg (hμ₁ k.1) (hμ₂ k.2)) (Finset.mem_univ l)

/-- Adaptive fuzzy disturbance observer estimate
$\hat{d}(\bar{\omega} \mid \hat{\theta}) = \langle \hat{\theta}, \psi(\bar{\omega}) \rangle$. -/
def fuzzyDisturbanceEstimate {m : ℕ}
    (θHat ψ : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  inner ℝ θHat ψ

theorem fuzzyDisturbanceEstimate_def {m : ℕ}
    (θHat ψ : EuclideanSpace ℝ (Fin m × Fin m)) :
    fuzzyDisturbanceEstimate θHat ψ = inner ℝ θHat ψ := by
  unfold fuzzyDisturbanceEstimate; rfl

/-- Counterexample showing that under Eqs. (32)-(33) with
$x_2 = \omega_2 = \dot{\omega}_{\mathrm{rot}}$, $\zeta = \omega_2 - z$, and
$\dot{z} = -\sigma z + p(\bar{\omega}, u, \hat{\theta})$ where
$p(\bar{\omega}, u, \hat{\theta}) = \sigma \omega_2 + \omega_2 + \frac{1}{J_t}(d - \hat{d})$,
the true derivative $\dot{\zeta} = \dot{\omega}_2 - \dot{z}$ differs from Eq. (35)'s
$-\sigma\zeta + \frac{1}{J_t}(\hat{d} - d)$ whenever $\dot{\omega}_2 \ne \omega_2$
(for example, $\sigma = J_t = \omega_2 = 1$, $\dot{\omega}_2 = 0$, $z = d = \hat{d} = 0$ gives
$\dot{\zeta} = -2 \ne -1$). -/
theorem afdo_observer_definition_erratum_counterexample :
    ∃ (σ Jt ω₂ dω₂ z d dHat : ℝ),
      let ζ := ω₂ - z
      let dz := -σ * z + (σ * ω₂ + ω₂ + (1 / Jt) * (d - dHat))
      dω₂ - dz ≠ -σ * ζ + (1 / Jt) * (dHat - d) := by
  refine ⟨1, 1, 1, 0, 0, 0, 0, ?_⟩
  dsimp only
  norm_num

/-- Disturbance estimation error dynamics
$\dot{\zeta} = -\sigma \zeta + (1/J_t)\langle \tilde{\theta}, \psi(\bar{\omega}) \rangle + \epsilon$
from $\dot{\zeta} = -\sigma \zeta + \frac{1}{J_t}(\hat{d}(\bar{\omega}\mid\hat{\theta}) - d)$
and the optimal fuzzy approximation $d = \langle \theta^*, \psi(\bar{\omega}) \rangle + \varepsilon$
with $\tilde{\theta} = \hat{\theta} - \theta^*$ and $\epsilon = -\varepsilon / J_t$. -/
theorem afdo_error_dynamics_state {m : ℕ} (σ Jt ζ : ℝ)
    (θHat θStar ψ : EuclideanSpace ℝ (Fin m × Fin m)) (d ε dζ : ℝ)
    (hObs : dζ = -σ * ζ + (1 / Jt) * (fuzzyDisturbanceEstimate θHat ψ - d))
    (hApprox : d = inner ℝ θStar ψ + ε) :
    dζ = -σ * ζ + (1 / Jt) * inner ℝ (θHat - θStar) ψ + (-(1 / Jt) * ε) := by
  rw [hObs, hApprox, fuzzyDisturbanceEstimate_def, inner_sub_left]
  ring

/-- Composite Lyapunov function
$V_2 = V_1 + \frac{1}{2}\zeta^2 + \frac{1}{2\gamma}\langle \tilde{\theta}, \tilde{\theta} \rangle$
for the combined PI sliding-mode controller and adaptive fuzzy disturbance observer. -/
def compositeLyapunov {m : ℕ} (s ζ : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin m × Fin m)) (γ : ℝ) : ℝ :=
  smcLyapunov s + (1 / 2) * ζ ^ 2 + (1 / (2 * γ)) * inner ℝ θTilde θTilde

theorem compositeLyapunov_def {m : ℕ} (s ζ : ℝ)
    (θTilde : EuclideanSpace ℝ (Fin m × Fin m)) (γ : ℝ) :
    compositeLyapunov s ζ θTilde γ =
      smcLyapunov s + (1 / 2) * ζ ^ 2 + (1 / (2 * γ)) * inner ℝ θTilde θTilde := by
  unfold compositeLyapunov; rfl

/-- Time derivative of the composite Lyapunov function $V_2$ along trajectories satisfying the
AFDO error dynamics and parameter adaptation law
$\dot{\hat{\theta}} = -\bar{\gamma} \zeta \psi(\bar{\omega})$ with $\bar{\gamma} = \gamma / J_t$,
together with its complete-the-square identity and composite upper bound:
1. $\dot{V}_2 = s\dot{s} - \sigma \zeta^2 + \zeta \epsilon$,
2. $\dot{V}_2 = s\dot{s} - (\sigma/2)\zeta^2 + \epsilon^2/(2\sigma)$
   $- (\sqrt{\sigma/2}\,\zeta - \sqrt{1/(2\sigma)}\,\epsilon)^2$,
3. $\dot{V}_2 \le -(k_p/J_t)|s|(J_t k_2/k_p - |\tilde{d}|)$
   $- (\sigma/2)(\zeta^2 - \epsilon^2/\sigma^2)$. -/
theorem composite_lyapunov_deriv_identity_and_bound {m : ℕ}
    (Jt γ σ epsScaled dTilde : ℝ) (hJt : 0 < Jt) (hγ : 0 < γ) (hσ : 0 < σ)
    (g : SlidingModeGains) (hkp : 0 < g.kp) (hk1 : 0 ≤ g.k1)
    (s ζ : ℝ → ℝ) (ds dζ : ℝ)
    (θHat : ℝ → EuclideanSpace ℝ (Fin m × Fin m))
    (θStar ψ : EuclideanSpace ℝ (Fin m × Fin m)) (t : ℝ)
    (hs : HasDerivAt s ds t)
    (hζ : HasDerivAt ζ dζ t)
    (hθ : HasDerivAt θHat (-((γ / Jt) * ζ t) • ψ) t)
    (hSlide : ds = -g.k1 * s t - g.k2 * realSign (s t) + (g.kp / Jt) * dTilde)
    (hErr : dζ = -σ * ζ t + (1 / Jt) * inner ℝ (θHat t - θStar) ψ + epsScaled) :
    HasDerivAt (fun τ ↦ compositeLyapunov (s τ) (ζ τ) (θHat τ - θStar) γ)
      (s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled) t ∧
    s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled =
      s t * ds - (σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 -
        (Real.sqrt (σ / 2) * ζ t - Real.sqrt (1 / (2 * σ)) * epsScaled) ^ 2 ∧
    s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled ≤
      -(g.kp / Jt) * |s t| * (Jt * g.k2 / g.kp - |dTilde|) -
        (σ / 2) * ((ζ t) ^ 2 - epsScaled ^ 2 / σ ^ 2) := by
  have hθTilde : HasDerivAt (fun τ ↦ θHat τ - θStar) (-((γ / Jt) * ζ t) • ψ) t :=
    hθ.sub_const θStar
  have hInner :
      HasDerivAt (fun τ ↦ inner ℝ (θHat τ - θStar) (θHat τ - θStar))
        (inner ℝ (θHat t - θStar) (-((γ / Jt) * ζ t) • ψ) +
          inner ℝ (-((γ / Jt) * ζ t) • ψ) (θHat t - θStar)) t :=
    HasDerivAt.inner ℝ hθTilde hθTilde
  have hV1 : HasDerivAt (fun τ ↦ smcLyapunov (s τ)) (s t * ds) t :=
    smcLyapunov_hasDerivAt s t ds hs
  have hZetaSq : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (ζ τ) ^ 2) (ζ t * dζ) t := by
    have hSq : HasDerivAt (fun τ ↦ (ζ τ) ^ 2) (2 * ζ t ^ 1 * dζ) t := hζ.pow 2
    convert hSq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hParamTerm :
      HasDerivAt (fun τ ↦ (1 / (2 * γ)) * inner ℝ (θHat τ - θStar) (θHat τ - θStar))
        (-((1 / Jt) * ζ t * inner ℝ (θHat t - θStar) ψ)) t := by
    convert hInner.const_mul (1 / (2 * γ)) using 1
    rw [real_inner_smul_right, real_inner_smul_left,
      real_inner_comm ψ (θHat t - θStar)]
    have hγNe : γ ≠ 0 := ne_of_gt hγ
    field_simp
    ring
  have hV2Raw := (hV1.add hZetaSq).add hParamTerm
  have hDerivVal :
      s t * ds + ζ t * dζ + -((1 / Jt) * ζ t * inner ℝ (θHat t - θStar) ψ) =
        s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled := by
    rw [hErr]
    ring
  have hV2 :
      HasDerivAt (fun τ ↦ compositeLyapunov (s τ) (ζ τ) (θHat τ - θStar) γ)
        (s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled) t := by
    unfold compositeLyapunov
    rwa [hDerivVal] at hV2Raw
  have hσNe : σ ≠ 0 := ne_of_gt hσ
  have hSq1 : Real.sqrt (σ / 2) ^ 2 = σ / 2 :=
    Real.sq_sqrt (by positivity)
  have hSq2 : Real.sqrt (1 / (2 * σ)) ^ 2 = 1 / (2 * σ) :=
    Real.sq_sqrt (by positivity)
  have hProdSqrt : Real.sqrt (σ / 2) * Real.sqrt (1 / (2 * σ)) = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hProd : (σ / 2) * (1 / (2 * σ)) = (1 / 2) ^ 2 := by
      field_simp
    rw [hProd, Real.sqrt_sq (by positivity)]
  have hSquareId :
      s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled =
        s t * ds - (σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 -
          (Real.sqrt (σ / 2) * ζ t - Real.sqrt (1 / (2 * σ)) * epsScaled) ^ 2 := by
    calc
      s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled
        = s t * ds - (σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 -
            ((σ / 2) * (ζ t) ^ 2 - 2 * (1 / 2) * (ζ t * epsScaled) +
              (1 / (2 * σ)) * epsScaled ^ 2) := by ring
      _ = s t * ds - (σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 -
            (Real.sqrt (σ / 2) ^ 2 * (ζ t) ^ 2 -
              2 * (Real.sqrt (σ / 2) * Real.sqrt (1 / (2 * σ))) * (ζ t * epsScaled) +
              Real.sqrt (1 / (2 * σ)) ^ 2 * epsScaled ^ 2) := by
          rw [hSq1, hSq2, hProdSqrt]
      _ = s t * ds - (σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 -
            (Real.sqrt (σ / 2) * ζ t - Real.sqrt (1 / (2 * σ)) * epsScaled) ^ 2 := by ring
  have hNonnegSq :
      0 ≤ (Real.sqrt (σ / 2) * ζ t - Real.sqrt (1 / (2 * σ)) * epsScaled) ^ 2 :=
    sq_nonneg _
  have hV1Bound := smc_lyapunov_deriv_bound Jt hJt g hkp (s t) ds dTilde hSlide
  have hk1Sq : 0 ≤ g.k1 * (s t) ^ 2 := mul_nonneg hk1 (sq_nonneg (s t))
  have hFinalBound :
      s t * ds - σ * (ζ t) ^ 2 + ζ t * epsScaled ≤
        -(g.kp / Jt) * |s t| * (Jt * g.k2 / g.kp - |dTilde|) -
          (σ / 2) * ((ζ t) ^ 2 - epsScaled ^ 2 / σ ^ 2) := by
    have hTail :
        -(σ / 2) * (ζ t) ^ 2 + (1 / (2 * σ)) * epsScaled ^ 2 =
          -(σ / 2) * ((ζ t) ^ 2 - epsScaled ^ 2 / σ ^ 2) := by
      field_simp
      ring
    linarith
  exact ⟨hV2, hSquareId, hFinalBound⟩

/-- Negative semi-definiteness of the composite Lyapunov derivative outside the residual ball
$\zeta^2 \le \epsilon^2 / \sigma^2$ when the switching gain satisfies
$J_t k_2 / k_p > |\tilde{d}|$: $\dot{V}_2 \le 0$ whenever $\zeta^2 \ge \epsilon^2 / \sigma^2$,
and $\dot{V}_2 < 0$ whenever either $s \ne 0$ or $\zeta^2 > \epsilon^2 / \sigma^2$. -/
theorem composite_lyapunov_deriv_nonpos_outside_ball
    (Jt σ epsScaled dTilde s ζ rhs : ℝ)
    (hJt : 0 < Jt) (hσ : 0 < σ) (g : SlidingModeGains) (hkp : 0 < g.kp)
    (hBound : rhs ≤ -(g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) -
      (σ / 2) * (ζ ^ 2 - epsScaled ^ 2 / σ ^ 2))
    (hGain : |dTilde| < Jt * g.k2 / g.kp)
    (hBall : epsScaled ^ 2 / σ ^ 2 ≤ ζ ^ 2) :
    rhs ≤ 0 ∧ ((s ≠ 0 ∨ epsScaled ^ 2 / σ ^ 2 < ζ ^ 2) → rhs < 0) := by
  have hMargin : 0 < Jt * g.k2 / g.kp - |dTilde| := sub_pos.mpr hGain
  have hTerm1 : 0 ≤ (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) :=
    mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hkp) (le_of_lt hJt)) (abs_nonneg s))
      (le_of_lt hMargin)
  have hTerm2 : 0 ≤ (σ / 2) * (ζ ^ 2 - epsScaled ^ 2 / σ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hBall)
  refine ⟨by linarith, fun hOr ↦ ?_⟩
  rcases hOr with hs | hζ
  · have hStrict1 : 0 < (g.kp / Jt) * |s| * (Jt * g.k2 / g.kp - |dTilde|) :=
      mul_pos (mul_pos (div_pos hkp hJt) (abs_pos.mpr hs)) hMargin
    linarith
  · have hStrict2 : 0 < (σ / 2) * (ζ ^ 2 - epsScaled ^ 2 / σ ^ 2) :=
      mul_pos (by positivity) (sub_pos.mpr hζ)
    linarith

/-- Non-vacuity witness showing that the Table I turbine parameters ($J_t = 1.5$), positive
sliding-mode gains ($k_p = 1, k_i = 1, k_1 = 2, k_2 = 2$), observer rate $\sigma = 2$,
adaptation gain $\gamma = 1$, and $2 \times 2$ normalized fuzzy basis jointly satisfy all
hypotheses of `smc_lyapunov_nonpos_of_gain_cond` and
`composite_lyapunov_deriv_nonpos_outside_ball` on a non-degenerate trajectory ($s(t) \ne 0$,
$\zeta(t) \ne 0$). -/
theorem wind_turbine_closed_loop_nonvacuous :
    ∃ (g : SlidingModeGains) (μ₁ μ₂ : Fin 2 → ℝ) (s ζ : ℝ → ℝ) (ds dζ : ℝ),
      0 < tableOneParams.Jt ∧
      0 < g.kp ∧
      0 ≤ g.k1 ∧
      (∑ l : Fin 2 × Fin 2, fuzzyBasis μ₁ μ₂ l) = 1 ∧
      HasDerivAt s ds 0 ∧
      HasDerivAt ζ dζ 0 ∧
      |1 - 1 / 4| < tableOneParams.Jt * g.k2 / g.kp ∧
      (-(1 / tableOneParams.Jt) * (1 / 2)) ^ 2 / (2 : ℝ) ^ 2 ≤ (ζ 0) ^ 2 ∧
      s 0 * ds < 0 := by
  let g : SlidingModeGains := ⟨1, 1, 2, 2⟩
  let μ₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let dTilde : ℝ := 1 - 1 / 4
  let ds : ℝ := -g.k1 * 1 - g.k2 * realSign 1 + (g.kp / tableOneParams.Jt) * dTilde
  let s : ℝ → ℝ := fun τ ↦ 1 + ds * τ
  let ζ : ℝ → ℝ := fun τ ↦ 1 - 2 * τ
  refine ⟨g, μ₁, μ₂, s, ζ, ds, -2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tableOneParams_Jt]; norm_num
  · dsimp [g]; norm_num
  · dsimp [g]; norm_num
  · apply sum_fuzzyBasis_eq_one
    simp [fuzzyBasisProduct, μ₁, μ₂]
  · simpa [s] using ((hasDerivAt_id (0 : ℝ)).const_mul ds).const_add (1 : ℝ)
  · simpa [ζ, sub_eq_add_neg] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).const_add (1 : ℝ)
  · rw [tableOneParams_Jt]; dsimp [g]; norm_num
  · rw [tableOneParams_Jt]; dsimp [ζ]; norm_num
  · have hPos : 0 < tableOneParams.Jt := by rw [tableOneParams_Jt]; norm_num
    have hNonpos := smc_lyapunov_nonpos_of_gain_cond tableOneParams.Jt hPos g
      (by dsimp [g]; norm_num) (by dsimp [g]; norm_num) (s 0) ds dTilde
      (by simp [s, ds]) (by rw [tableOneParams_Jt]; dsimp [g, dTilde]; norm_num)
    exact hNonpos.2 (by simp [s])

end

end Papers.arxiv_2106_07022

end
