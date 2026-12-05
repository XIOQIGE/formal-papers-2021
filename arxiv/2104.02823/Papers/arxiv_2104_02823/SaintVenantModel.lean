module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Saint-Venant Shallow-Water Model and Manning-Coefficient Least Squares

This module formalizes the one-dimensional Saint-Venant shallow-water channel model, its explicit
Lax-Friedrichs finite-difference propagation, and the nonlinear least-squares parameter-estimation,
stopping-tolerance, and prediction-acceptability framework for spatially varying Manning
coefficients from Section 4 of E. G. Birgin and J. M. Martínez, *Accelerated derivative-free
nonlinear least-squares applied to the estimation of Manning coefficients* (`arXiv:2104.02823v1`).

## Main declarations

- **One-dimensional Saint-Venant shallow-water PDEs**:
  - `Papers.arxiv_2104_02823.bedSlopeFactor`, `Papers.arxiv_2104_02823.bedSlopeFactor_zero`,
    `Papers.arxiv_2104_02823.bedSlopeFactor_neg`,
    `Papers.arxiv_2104_02823.abs_bedSlopeFactor_le_half`,
    `Papers.arxiv_2104_02823.contDiff_bedSlopeFactor`: regularized free-surface slope factor
    $\widehat{z} = z_x / (1 + z_x^2)$, its oddness, uniform bound $|\widehat{z}| \le 1/2$, and
    $C^n$ smoothness.
  - `Papers.arxiv_2104_02823.flowRate`, `Papers.arxiv_2104_02823.rectWettedArea`,
    `Papers.arxiv_2104_02823.rectWettedPerimeter`,
    `Papers.arxiv_2104_02823.freeSurfaceElev`,
    `Papers.arxiv_2104_02823.deriv_freeSurfaceElev_x`: discharge $Q = A V$,
    rectangular channel geometry ($A = w h$, $P = w + 2 h$), and free-surface elevation
    $z(x, t) = h(x, t) + z_b(x)$ with spatial derivative $z_x = h_x + (z_b)_x$.
  - `Papers.arxiv_2104_02823.saintVenantMassResidual`,
    `Papers.arxiv_2104_02823.saintVenantMomentumResidual`,
    `Papers.arxiv_2104_02823.IsSaintVenantClassicalSolOn`,
    `Papers.arxiv_2104_02823.uniformManningCoeff`,
    `Papers.arxiv_2104_02823.isSaintVenantClassicalSolOn_steady_uniform`: classical residuals of
    conservation
    of mass and momentum with Manning friction $\xi P V |V| / 8$, the pointwise classical solution
    predicate on open or general space-time subsets, and exact steady uniform equilibrium solutions
    in inclined rectangular channels.
- **Lax-Friedrichs finite-difference discretization and forward map**:
  - `Papers.arxiv_2104_02823.manningSpaceGrid`, `Papers.arxiv_2104_02823.manningTimeGrid`:
    uniform spatial and temporal
    meshes $x_j = x_{\min} + j \Delta x$ and $t_i = t_{\min} + i \Delta t$.
  - `Papers.arxiv_2104_02823.laxFriedrichsChannelStep`,
    `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory`,
    `Papers.arxiv_2104_02823.uniformChannelState`,
    `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory_zero_indep`,
    `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory_steady_uniform`,
    `Papers.arxiv_2104_02823.contDiff_laxFriedrichsChannelTrajectory`: explicit Lax-Friedrichs
    finite-difference update and time-stepping trajectory, independence of the initial time level
    from $\xi$, exact preservation of steady uniform equilibria across all time steps, and
    $C^\infty$ smoothness with respect to the discrete Manning vector $\xi \in \mathbb{R}^{n_x}$.
- **Manning-coefficient least squares, stopping criterion, and prediction acceptability**:
  - `Papers.arxiv_2104_02823.FullObsIndex`, `Papers.arxiv_2104_02823.card_fullObsIndex`,
    `Papers.arxiv_2104_02823.laxFriedrichsForwardObs`: full observation index set
    $\widehat{S} = \{1, \dots, n_t\} \times \{0, \dots, n_x\} \times \{1, 2\}$ of cardinality
    $2 n_t (n_x + 1)$ and the Lax-Friedrichs space-time observation operator.
  - `Papers.arxiv_2104_02823.manningSumSq`, `Papers.arxiv_2104_02823.manningSumSq_univ`,
    `Papers.arxiv_2104_02823.manningResidualVec`,
    `Papers.arxiv_2104_02823.norm_sq_manningResidualVec`,
    `Papers.arxiv_2104_02823.contDiff_manningResidualVec`,
    `Papers.arxiv_2104_02823.contDiff_manningResidualVec_laxFriedrichs`: subsampled and full
    least-squares
    sum-of-squares objectives, Euclidean residual vector $F(\xi) \in \mathbb{R}^{|S|}$ satisfying
    $\|F(\xi)\|_2^2 = \sum_{(i,j,k) \in S} (y(\xi, t_i, x_j, k) - y_{ijk}^{\mathrm{obs}})^2$, and
    $C^n$ smoothness of $F$.
  - `Papers.arxiv_2104_02823.MeetsStoppingTolerance`,
    `Papers.arxiv_2104_02823.meetsStoppingTolerance_iff_half_norm_sq_le`,
    `Papers.arxiv_2104_02823.predictionRelError`,
    `Papers.arxiv_2104_02823.IsAcceptablePrediction`,
    `Papers.arxiv_2104_02823.isAcceptablePrediction_of_exact`,
    `Papers.arxiv_2104_02823.isAcceptablePrediction_laxFriedrichs_steady_uniform`: relative
    residual stopping
    tolerance, exact equivalence with the half-squared-norm target
    $\frac{1}{2}\|F(\bar{\xi})\|_2^2 \le f_{\mathrm{target}}$, denominator-guarded out-of-sample
    relative prediction error $\eta(\bar{\xi})$, and exact recovery acceptability.

## Source correspondence

Anchored to `bmsesem.tex` (`arXiv:2104.02823v1`, Section 4,
``, lines 747–944):
- ``: `Papers.arxiv_2104_02823.flowRate`,
  `Papers.arxiv_2104_02823.saintVenantMassResidual`,
  `Papers.arxiv_2104_02823.IsSaintVenantClassicalSolOn`.
- ``: `Papers.arxiv_2104_02823.bedSlopeFactor`,
  `Papers.arxiv_2104_02823.abs_bedSlopeFactor_le_half`,
  `Papers.arxiv_2104_02823.rectWettedArea`, `Papers.arxiv_2104_02823.rectWettedPerimeter`,
  `Papers.arxiv_2104_02823.freeSurfaceElev`, `Papers.arxiv_2104_02823.deriv_freeSurfaceElev_x`,
  `Papers.arxiv_2104_02823.saintVenantMomentumResidual`,
  `Papers.arxiv_2104_02823.uniformManningCoeff`,
  `Papers.arxiv_2104_02823.isSaintVenantClassicalSolOn_steady_uniform`.
- `` (Lax-Friedrichs finite-difference discretization, lines 813–845):
  `Papers.arxiv_2104_02823.manningSpaceGrid`, `Papers.arxiv_2104_02823.manningTimeGrid`,
  `Papers.arxiv_2104_02823.laxFriedrichsChannelStep`,
  `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory`,
  `Papers.arxiv_2104_02823.uniformChannelState`,
  `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory_zero_indep`,
  `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory_steady_uniform`,
  `Papers.arxiv_2104_02823.contDiff_laxFriedrichsChannelTrajectory`,
  `Papers.arxiv_2104_02823.laxFriedrichsForwardObs`.
- ``: `Papers.arxiv_2104_02823.FullObsIndex`,
  `Papers.arxiv_2104_02823.card_fullObsIndex`,
  `Papers.arxiv_2104_02823.manningSumSq_univ`.
- ``: `Papers.arxiv_2104_02823.manningSumSq`,
  `Papers.arxiv_2104_02823.manningResidualVec`,
  `Papers.arxiv_2104_02823.norm_sq_manningResidualVec`,
  `Papers.arxiv_2104_02823.contDiff_manningResidualVec`,
  `Papers.arxiv_2104_02823.contDiff_manningResidualVec_laxFriedrichs`.
- ``: `Papers.arxiv_2104_02823.MeetsStoppingTolerance`,
  `Papers.arxiv_2104_02823.meetsStoppingTolerance_iff_half_norm_sq_le`.
- ``: `Papers.arxiv_2104_02823.predictionRelError` (evaluating $y$ at `ξBar`, where
  equation
  `` on line 941 prints $\bar{c}$ as a typographical slip for $\bar{\xi}$),
  `Papers.arxiv_2104_02823.IsAcceptablePrediction`,
  `Papers.arxiv_2104_02823.isAcceptablePrediction_of_exact`,
  `Papers.arxiv_2104_02823.isAcceptablePrediction_laxFriedrichs_steady_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02823

/-! ### One-dimensional Saint-Venant shallow-water equations -/

section SaintVenantPDE

/-- Regularized free-surface slope factor $\widehat{z} = z_x / (1 + z_x^2)$ appearing in the
gravitational pressure-slope term of the one-dimensional Saint-Venant momentum equation. Because
$1 + z_x^2 \ge 1 > 0$ for every $z_x \in \mathbb{R}$, the denominator never vanishes. -/
noncomputable def bedSlopeFactor (zx : ℝ) : ℝ :=
  zx / (1 + zx ^ 2)

/-- Definitional expansion of `Papers.arxiv_2104_02823.bedSlopeFactor`. -/
theorem bedSlopeFactor_def (zx : ℝ) : bedSlopeFactor zx = zx / (1 + zx ^ 2) :=
  rfl

@[simp, grind =]
theorem bedSlopeFactor_zero : bedSlopeFactor 0 = 0 := by
  simp [bedSlopeFactor_def]

@[simp, grind =]
theorem bedSlopeFactor_neg (zx : ℝ) : bedSlopeFactor (-zx) = -bedSlopeFactor zx := by
  rw [bedSlopeFactor_def, bedSlopeFactor_def, neg_sq, neg_div]

@[simp, grind =]
theorem bedSlopeFactor_one : bedSlopeFactor 1 = 1 / 2 := by
  norm_num [bedSlopeFactor_def]

/-- `Papers.arxiv_2104_02823.bedSlopeFactor` is strictly positive if and only if the slope `zx` is
strictly
positive. -/
theorem bedSlopeFactor_pos_iff {zx : ℝ} : 0 < bedSlopeFactor zx ↔ 0 < zx := by
  rw [bedSlopeFactor_def, div_pos_iff_of_pos_right (by positivity)]

/-- Uniform magnitude bound $|\widehat{z}| \le 1/2$ for all slopes $z_x \in \mathbb{R}$, attained
at $z_x = \pm 1$. -/
theorem abs_bedSlopeFactor_le_half (zx : ℝ) : |bedSlopeFactor zx| ≤ 1 / 2 := by
  have hden : 0 < 1 + zx ^ 2 := by positivity
  rw [bedSlopeFactor_def, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hsq : 0 ≤ (|zx| - 1) ^ 2 := sq_nonneg (|zx| - 1)
  have habs_sq : |zx| ^ 2 = zx ^ 2 := sq_abs zx
  linarith

/-- Smoothness ($C^n$ for arbitrary $n$, including $C^\infty$ at $n = \top$) of
`Papers.arxiv_2104_02823.bedSlopeFactor` on $\mathbb{R}$. -/
theorem contDiff_bedSlopeFactor {n : WithTop ℕ∞} : ContDiff ℝ n bedSlopeFactor := by
  have heq : bedSlopeFactor = fun zx : ℝ ↦ zx / (1 + zx ^ 2) := rfl
  rw [heq]
  exact contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun zx ↦ by positivity

/-- Volumetric channel flow rate (discharge) $Q = A V$ given wetted cross-sectional area $A$ and
mean velocity $V$. -/
def flowRate (A V : ℝ) : ℝ :=
  A * V

/-- Definitional expansion of `Papers.arxiv_2104_02823.flowRate`. -/
theorem flowRate_def (A V : ℝ) : flowRate A V = A * V :=
  rfl

@[simp, grind =]
theorem flowRate_zero_left (V : ℝ) : flowRate 0 V = 0 := by
  simp [flowRate_def]

@[simp, grind =]
theorem flowRate_zero_right (A : ℝ) : flowRate A 0 = 0 := by
  simp [flowRate_def]

/-- Wetted cross-sectional area $A = w h$ of a rectangular channel of width $w$ and depth $h$. -/
def rectWettedArea (width depth : ℝ) : ℝ :=
  width * depth

/-- Definitional expansion of `Papers.arxiv_2104_02823.rectWettedArea`. -/
theorem rectWettedArea_def (width depth : ℝ) : rectWettedArea width depth = width * depth :=
  rfl

@[simp, grind =]
theorem rectWettedArea_zero_left (depth : ℝ) : rectWettedArea 0 depth = 0 := by
  simp [rectWettedArea_def]

@[simp, grind =]
theorem rectWettedArea_zero_right (width : ℝ) : rectWettedArea width 0 = 0 := by
  simp [rectWettedArea_def]

/-- Strict positivity of the wetted area $w h$ of a rectangular channel of positive width and
positive depth. -/
theorem rectWettedArea_pos {width depth : ℝ} (hw : 0 < width) (hd : 0 < depth) :
    0 < rectWettedArea width depth :=
  mul_pos hw hd

/-- Wetted perimeter $P = w + 2 h$ of a rectangular channel of bottom width $w$ and water depth
$h$ (excluding the top air-contact surface). -/
def rectWettedPerimeter (width depth : ℝ) : ℝ :=
  width + 2 * depth

/-- Definitional expansion of `Papers.arxiv_2104_02823.rectWettedPerimeter`. -/
theorem rectWettedPerimeter_def (width depth : ℝ) :
    rectWettedPerimeter width depth = width + 2 * depth :=
  rfl

@[simp, grind =]
theorem rectWettedPerimeter_zero_depth (width : ℝ) : rectWettedPerimeter width 0 = width := by
  simp [rectWettedPerimeter_def]

/-- Strict positivity of the wetted perimeter $w + 2 h$ of a rectangular channel of positive width
and nonnegative depth. -/
theorem rectWettedPerimeter_pos {width depth : ℝ} (hw : 0 < width) (hd : 0 ≤ depth) :
    0 < rectWettedPerimeter width depth := by
  rw [rectWettedPerimeter_def]
  linarith

/-- Free-surface vertical coordinate $z(x, t) = h(x, t) + z_b(x)$, equal to the sum of channel
depth $h(x, t)$ and bed elevation $z_b(x)$. -/
def freeSurfaceElev (h : ℝ → ℝ → ℝ) (zb : ℝ → ℝ) (x t : ℝ) : ℝ :=
  h x t + zb x

/-- Definitional expansion of `Papers.arxiv_2104_02823.freeSurfaceElev`. -/
theorem freeSurfaceElev_def (h : ℝ → ℝ → ℝ) (zb : ℝ → ℝ) (x t : ℝ) :
    freeSurfaceElev h zb x t = h x t + zb x :=
  rfl

@[simp, grind =]
theorem freeSurfaceElev_zero_bed (h : ℝ → ℝ → ℝ) (x t : ℝ) :
    freeSurfaceElev h 0 x t = h x t := by
  simp [freeSurfaceElev_def]

/-- When both the depth profile $y \mapsto h(y, t)$ and the bed profile $z_b$ are differentiable at
$x$, the spatial derivative of the free-surface elevation satisfies $z_x = h_x + (z_b)_x$. -/
theorem deriv_freeSurfaceElev_x {h : ℝ → ℝ → ℝ} {zb : ℝ → ℝ} {x t : ℝ}
    (hh : DifferentiableAt ℝ (fun y ↦ h y t) x) (hzb : DifferentiableAt ℝ zb x) :
    deriv (fun y ↦ freeSurfaceElev h zb y t) x =
      deriv (fun y ↦ h y t) x + deriv zb x :=
  deriv_add hh hzb

/-- Pointwise residual $A_t + Q_x$ of the Saint-Venant conservation-of-mass equation at $(x, t)$,
where $Q(y, t) = A(y, t) V(y, t)$. -/
noncomputable def saintVenantMassResidual (A V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ A x s) t + deriv (fun y ↦ flowRate (A y t) (V y t)) x

/-- Definitional expansion of `Papers.arxiv_2104_02823.saintVenantMassResidual`. -/
theorem saintVenantMassResidual_def (A V : ℝ → ℝ → ℝ) (x t : ℝ) :
    saintVenantMassResidual A V x t =
      deriv (fun s ↦ A x s) t + deriv (fun y ↦ flowRate (A y t) (V y t)) x :=
  rfl

@[simp]
theorem saintVenantMassResidual_const (A₀ V₀ x t : ℝ) :
    saintVenantMassResidual (fun _ _ ↦ A₀) (fun _ _ ↦ V₀) x t = 0 := by
  simp [saintVenantMassResidual_def]

/-- Pointwise residual $Q_t + (Q V)_x + g A \widehat{z} + \xi P V |V| / 8$ of the one-dimensional
Saint-Venant momentum equation at $(x, t)$ with gravitational acceleration $g$, spatially varying
Manning coefficient $\xi(x)$, wetted area $A$, mean velocity $V$, wetted perimeter $P$, depth $h$,
and bed elevation $z_b$. -/
noncomputable def saintVenantMomentumResidual (g : ℝ) (ξ : ℝ → ℝ) (A V P h : ℝ → ℝ → ℝ)
    (zb : ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ flowRate (A x s) (V x s)) t +
    deriv (fun y ↦ flowRate (A y t) (V y t) * V y t) x +
    g * A x t * bedSlopeFactor (deriv (fun y ↦ freeSurfaceElev h zb y t) x) +
    ξ x * P x t * V x t * |V x t| / 8

/-- Definitional expansion of `Papers.arxiv_2104_02823.saintVenantMomentumResidual`. -/
theorem saintVenantMomentumResidual_def (g : ℝ) (ξ : ℝ → ℝ) (A V P h : ℝ → ℝ → ℝ)
    (zb : ℝ → ℝ) (x t : ℝ) :
    saintVenantMomentumResidual g ξ A V P h zb x t =
      deriv (fun s ↦ flowRate (A x s) (V x s)) t +
        deriv (fun y ↦ flowRate (A y t) (V y t) * V y t) x +
        g * A x t * bedSlopeFactor (deriv (fun y ↦ freeSurfaceElev h zb y t) x) +
        ξ x * P x t * V x t * |V x t| / 8 :=
  rfl

@[simp, grind =]
theorem saintVenantMomentumResidual_zero_vel (g : ℝ) (ξ : ℝ → ℝ) (A P h : ℝ → ℝ → ℝ)
    (zb : ℝ → ℝ) (x t : ℝ) :
    saintVenantMomentumResidual g ξ A (fun _ _ ↦ 0) P h zb x t =
      g * A x t * bedSlopeFactor (deriv (fun y ↦ freeSurfaceElev h zb y t) x) := by
  simp [saintVenantMomentumResidual_def]

/-- Classical pointwise solution predicate for the one-dimensional Saint-Venant system on a
space-time domain $U \subseteq \mathbb{R} \times \mathbb{R}$, requiring partial differentiability
of every differentiated state field together with vanishing mass and momentum residuals at all
$(x, t) \in U$. -/
def IsSaintVenantClassicalSolOn (U : Set (ℝ × ℝ)) (g : ℝ) (ξ : ℝ → ℝ)
    (A V P h : ℝ → ℝ → ℝ) (zb : ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    DifferentiableAt ℝ (fun s ↦ A p.1 s) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ A y p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ V p.1 s) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ V y p.2) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
      DifferentiableAt ℝ zb p.1 ∧
      saintVenantMassResidual A V p.1 p.2 = 0 ∧
      saintVenantMomentumResidual g ξ A V P h zb p.1 p.2 = 0

/-- Definitional characterization of `Papers.arxiv_2104_02823.IsSaintVenantClassicalSolOn`. -/
theorem isSaintVenantClassicalSolOn_def (U : Set (ℝ × ℝ)) (g : ℝ) (ξ : ℝ → ℝ)
    (A V P h : ℝ → ℝ → ℝ) (zb : ℝ → ℝ) :
    IsSaintVenantClassicalSolOn U g ξ A V P h zb ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun s ↦ A p.1 s) p.2 ∧
          DifferentiableAt ℝ (fun y ↦ A y p.2) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ V p.1 s) p.2 ∧
          DifferentiableAt ℝ (fun y ↦ V y p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
          DifferentiableAt ℝ zb p.1 ∧
          saintVenantMassResidual A V p.1 p.2 = 0 ∧
          saintVenantMomentumResidual g ξ A V P h zb p.1 p.2 = 0 :=
  Iff.rfl

@[simp]
theorem isSaintVenantClassicalSolOn_empty (g : ℝ) (ξ : ℝ → ℝ)
    (A V P h : ℝ → ℝ → ℝ) (zb : ℝ → ℝ) :
    IsSaintVenantClassicalSolOn ∅ g ξ A V P h zb := by
  intro p hp
  exact False.elim (Set.notMem_empty p hp)

/-- Restriction monotonicity of `Papers.arxiv_2104_02823.IsSaintVenantClassicalSolOn` to smaller
space-time
subsets. -/
theorem IsSaintVenantClassicalSolOn.mono {U₁ U₂ : Set (ℝ × ℝ)} {g : ℝ} {ξ : ℝ → ℝ}
    {A V P h : ℝ → ℝ → ℝ} {zb : ℝ → ℝ}
    (hSol : IsSaintVenantClassicalSolOn U₂ g ξ A V P h zb) (hSub : U₁ ⊆ U₂) :
    IsSaintVenantClassicalSolOn U₁ g ξ A V P h zb :=
  fun p hp ↦ hSol p (hSub hp)

/-- Calibrated steady uniform Manning friction coefficient
$\xi_0 = 8 g A_0 \widehat{z}(s_0) / (P_0 V_0^2)$ balancing gravitational bed slope $s_0$ against
wall friction in a rectangular channel of width $w$, depth $h_0$, and velocity $V_0$. -/
noncomputable def uniformManningCoeff (g w h₀ V₀ s₀ : ℝ) : ℝ :=
  8 * g * rectWettedArea w h₀ * bedSlopeFactor s₀ / (rectWettedPerimeter w h₀ * V₀ ^ 2)

/-- Definitional expansion of `Papers.arxiv_2104_02823.uniformManningCoeff`. -/
theorem uniformManningCoeff_def (g w h₀ V₀ s₀ : ℝ) :
    uniformManningCoeff g w h₀ V₀ s₀ =
      8 * g * rectWettedArea w h₀ * bedSlopeFactor s₀ / (rectWettedPerimeter w h₀ * V₀ ^ 2) :=
  rfl

@[simp, grind =]
theorem uniformManningCoeff_zero_slope (g w h₀ V₀ : ℝ) :
    uniformManningCoeff g w h₀ V₀ 0 = 0 := by
  simp [uniformManningCoeff_def]

/-- Steady uniform open-channel equilibrium in a rectangular channel of width $w > 0$, constant
depth $h_0 > 0$, positive downstream velocity $V_0 > 0$, gravitational acceleration $g > 0$, and
constant downward bed slope $s_0 > 0$ ($z_b(x) = -s_0 x$):
`Papers.arxiv_2104_02823.uniformManningCoeff` is
strictly positive and yields a global classical solution of the Saint-Venant PDEs on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isSaintVenantClassicalSolOn_steady_uniform {g w h₀ V₀ s₀ : ℝ}
    (hg : 0 < g) (hw : 0 < w) (hh₀ : 0 < h₀) (hV₀ : 0 < V₀) (hs₀ : 0 < s₀) :
    0 < uniformManningCoeff g w h₀ V₀ s₀ ∧
      IsSaintVenantClassicalSolOn Set.univ g (fun _ ↦ uniformManningCoeff g w h₀ V₀ s₀)
        (fun _ _ ↦ rectWettedArea w h₀) (fun _ _ ↦ V₀)
        (fun _ _ ↦ rectWettedPerimeter w h₀) (fun _ _ ↦ h₀)
        (fun x ↦ -s₀ * x) := by
  have hA : 0 < rectWettedArea w h₀ := rectWettedArea_pos hw hh₀
  have hP : 0 < rectWettedPerimeter w h₀ := rectWettedPerimeter_pos hw hh₀.le
  have hBs : 0 < bedSlopeFactor s₀ := bedSlopeFactor_pos_iff.mpr hs₀
  have hVsq : 0 < V₀ ^ 2 := sq_pos_of_pos hV₀
  have hξ₀ : 0 < uniformManningCoeff g w h₀ V₀ s₀ := by
    rw [uniformManningCoeff_def]
    exact div_pos (by positivity) (mul_pos hP hVsq)
  refine ⟨hξ₀, fun p _ ↦ ?_⟩
  have hzbDiff : DifferentiableAt ℝ (fun x : ℝ ↦ -s₀ * x) p.1 :=
    differentiableAt_id.const_mul (-s₀)
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, hzbDiff,
    saintVenantMassResidual_const _ _ _ _, ?_⟩
  rw [saintVenantMomentumResidual_def]
  have hElev : deriv (fun y ↦ freeSurfaceElev (fun _ _ ↦ h₀) (fun x ↦ -s₀ * x) y p.2) p.1 =
      -s₀ := by
    rw [deriv_freeSurfaceElev_x (differentiableAt_const h₀) hzbDiff, deriv_const, zero_add]
    simp
  rw [hElev, bedSlopeFactor_neg, abs_of_pos hV₀]
  have hConstT : deriv (fun _ : ℝ ↦ flowRate (rectWettedArea w h₀) V₀) p.2 = 0 := deriv_const _ _
  have hConstX : deriv (fun _ : ℝ ↦ flowRate (rectWettedArea w h₀) V₀ * V₀) p.1 = 0 :=
    deriv_const _ _
  rw [hConstT, hConstX, uniformManningCoeff_def]
  have hPne : rectWettedPerimeter w h₀ ≠ 0 := hP.ne'
  have hVne : V₀ ≠ 0 := hV₀.ne'
  field_simp
  ring

end SaintVenantPDE

/-! ### Lax-Friedrichs finite-difference discretization and forward map -/

section LaxFriedrichsScheme

/-- Uniform spatial grid node $x_j = x_{\min} + j \Delta x$ ($j \in \mathbb{N}$). -/
def manningSpaceGrid (xMin dx : ℝ) (j : ℕ) : ℝ :=
  xMin + (j : ℝ) * dx

/-- Definitional expansion of `Papers.arxiv_2104_02823.manningSpaceGrid`. -/
theorem manningSpaceGrid_def (xMin dx : ℝ) (j : ℕ) :
    manningSpaceGrid xMin dx j = xMin + (j : ℝ) * dx :=
  rfl

@[simp, grind =]
theorem manningSpaceGrid_zero (xMin dx : ℝ) : manningSpaceGrid xMin dx 0 = xMin := by
  simp [manningSpaceGrid_def]

/-- Stepping one spatial index right increments `Papers.arxiv_2104_02823.manningSpaceGrid` by
`dx`. -/
theorem manningSpaceGrid_succ (xMin dx : ℝ) (j : ℕ) :
    manningSpaceGrid xMin dx (j + 1) = manningSpaceGrid xMin dx j + dx := by
  rw [manningSpaceGrid_def, manningSpaceGrid_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform temporal grid instant $t_i = t_{\min} + i \Delta t$ ($i \in \mathbb{N}$). -/
def manningTimeGrid (tMin dt : ℝ) (i : ℕ) : ℝ :=
  tMin + (i : ℝ) * dt

/-- Definitional expansion of `Papers.arxiv_2104_02823.manningTimeGrid`. -/
theorem manningTimeGrid_def (tMin dt : ℝ) (i : ℕ) :
    manningTimeGrid tMin dt i = tMin + (i : ℝ) * dt :=
  rfl

@[simp, grind =]
theorem manningTimeGrid_zero (tMin dt : ℝ) : manningTimeGrid tMin dt 0 = tMin := by
  simp [manningTimeGrid_def]

/-- Stepping one time index forward increments `Papers.arxiv_2104_02823.manningTimeGrid` by
`dt`. -/
theorem manningTimeGrid_succ (tMin dt : ℝ) (i : ℕ) :
    manningTimeGrid tMin dt (i + 1) = manningTimeGrid tMin dt i + dt := by
  rw [manningTimeGrid_def, manningTimeGrid_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Explicit Lax-Friedrichs finite-difference time step for the discretized rectangular-channel
Saint-Venant state `state : Fin (nx + 1) → Fin 2 → ℝ` (`0` for wetted area $A$, `1` for velocity
$V$) with artificial diffusion coefficient $\theta$, mesh spacings $\Delta x, \Delta t$, gravity
$g$, rectangular width `width`, reference friction depth `hRef`, bed slope `zbSlope`, and spatial
Manning-coefficient vector $\xi \in \mathbb{R}^{n_x}$ using clamped boundary neighbors. -/
noncomputable def laxFriedrichsChannelStep {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (ξ : EuclideanSpace ℝ (Fin nx))
    (state : Fin (nx + 1) → Fin 2 → ℝ) (j : Fin (nx + 1)) (k : Fin 2) : ℝ :=
  let jLeft : Fin (nx + 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  let jRight : Fin (nx + 1) := ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let mSeg : Fin nx :=
    ⟨min j.val (nx - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hnx Nat.zero_lt_one)⟩
  Fin.cases
    ((1 - θ) * state j 0 + (θ / 2) * (state jLeft 0 + state jRight 0) -
      (dt / (2 * dx)) * (state jRight 0 * state jRight 1 - state jLeft 0 * state jLeft 1))
    (fun _ ↦
      (1 - θ) * state j 1 + (θ / 2) * (state jLeft 1 + state jRight 1) -
        dt * ((state jRight 1 ^ 2 - state jLeft 1 ^ 2) / (4 * dx) +
          g * bedSlopeFactor
            (zbSlope + (state jRight 0 - state jLeft 0) / (2 * width * dx)) +
          ξ mSeg * rectWettedPerimeter width hRef * state j 1 ^ 2 /
            (8 * rectWettedArea width hRef)))
    k

/-- Definitional expansion of `Papers.arxiv_2104_02823.laxFriedrichsChannelStep`. -/
theorem laxFriedrichsChannelStep_def {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (ξ : EuclideanSpace ℝ (Fin nx))
    (state : Fin (nx + 1) → Fin 2 → ℝ) (j : Fin (nx + 1)) (k : Fin 2) :
    laxFriedrichsChannelStep hnx θ dx dt g width hRef zbSlope ξ state j k =
      let jLeft : Fin (nx + 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      let jRight : Fin (nx + 1) := ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      let mSeg : Fin nx :=
        ⟨min j.val (nx - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hnx Nat.zero_lt_one)⟩
      Fin.cases
        ((1 - θ) * state j 0 + (θ / 2) * (state jLeft 0 + state jRight 0) -
          (dt / (2 * dx)) * (state jRight 0 * state jRight 1 - state jLeft 0 * state jLeft 1))
        (fun _ ↦
          (1 - θ) * state j 1 + (θ / 2) * (state jLeft 1 + state jRight 1) -
            dt * ((state jRight 1 ^ 2 - state jLeft 1 ^ 2) / (4 * dx) +
              g * bedSlopeFactor
                (zbSlope + (state jRight 0 - state jLeft 0) / (2 * width * dx)) +
              ξ mSeg * rectWettedPerimeter width hRef * state j 1 ^ 2 /
                (8 * rectWettedArea width hRef)))
        k :=
  rfl

@[simp, grind =]
theorem laxFriedrichsChannelStep_zero {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (ξ : EuclideanSpace ℝ (Fin nx))
    (state : Fin (nx + 1) → Fin 2 → ℝ) (j : Fin (nx + 1)) :
    laxFriedrichsChannelStep hnx θ dx dt g width hRef zbSlope ξ state j 0 =
      let jLeft : Fin (nx + 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      let jRight : Fin (nx + 1) := ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      (1 - θ) * state j 0 + (θ / 2) * (state jLeft 0 + state jRight 0) -
        (dt / (2 * dx)) * (state jRight 0 * state jRight 1 - state jLeft 0 * state jLeft 1) :=
  rfl

@[simp, grind =]
theorem laxFriedrichsChannelStep_one {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (ξ : EuclideanSpace ℝ (Fin nx))
    (state : Fin (nx + 1) → Fin 2 → ℝ) (j : Fin (nx + 1)) :
    laxFriedrichsChannelStep hnx θ dx dt g width hRef zbSlope ξ state j 1 =
      let jLeft : Fin (nx + 1) := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      let jRight : Fin (nx + 1) := ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      let mSeg : Fin nx :=
        ⟨min j.val (nx - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hnx Nat.zero_lt_one)⟩
      (1 - θ) * state j 1 + (θ / 2) * (state jLeft 1 + state jRight 1) -
        dt * ((state jRight 1 ^ 2 - state jLeft 1 ^ 2) / (4 * dx) +
          g * bedSlopeFactor
            (zbSlope + (state jRight 0 - state jLeft 0) / (2 * width * dx)) +
          ξ mSeg * rectWettedPerimeter width hRef * state j 1 ^ 2 /
            (8 * rectWettedArea width hRef)) :=
  rfl

/-- Explicit Lax-Friedrichs space-time trajectory starting from `initState` at $i = 0$
($t = t_{\min}$) and advancing iteratively via `Papers.arxiv_2104_02823.laxFriedrichsChannelStep`.
-/
noncomputable def laxFriedrichsChannelTrajectory {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) : ℕ → Fin (nx + 1) → Fin 2 → ℝ
  | 0 => initState
  | i + 1 =>
      laxFriedrichsChannelStep hnx θ dx dt g width hRef zbSlope ξ
        (laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i)

@[simp, grind =]
theorem laxFriedrichsChannelTrajectory_zero {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) :
    laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ 0 = initState :=
  rfl

/-- At the initial time index $i = 0$ ($t = t_{\min}$), the Lax-Friedrichs state trajectory is
independent of the Manning-coefficient vector $\xi$. -/
theorem laxFriedrichsChannelTrajectory_zero_indep {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin nx)) :
    laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ₁ 0 =
      laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ₂ 0 :=
  rfl

@[simp, grind =]
theorem laxFriedrichsChannelTrajectory_succ {nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) (i : ℕ) :
    laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ (i + 1) =
      laxFriedrichsChannelStep hnx θ dx dt g width hRef zbSlope ξ
        (laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i) :=
  rfl

/-- Spatially constant discrete rectangular-channel state assigning wetted area
`rectWettedArea width hRef` to channel `0` and velocity `V₀` to channel `1` at every grid node
`j : Fin (nx + 1)`. -/
def uniformChannelState {nx : ℕ} (width hRef V₀ : ℝ) : Fin (nx + 1) → Fin 2 → ℝ :=
  fun _ k ↦ Fin.cases (rectWettedArea width hRef) (fun _ ↦ V₀) k

/-- Definitional expansion of `Papers.arxiv_2104_02823.uniformChannelState`. -/
theorem uniformChannelState_def {nx : ℕ} (width hRef V₀ : ℝ) (j : Fin (nx + 1)) (k : Fin 2) :
    uniformChannelState width hRef V₀ j k =
      Fin.cases (rectWettedArea width hRef) (fun _ ↦ V₀) k :=
  rfl

@[simp, grind =]
theorem uniformChannelState_zero {nx : ℕ} (width hRef V₀ : ℝ) (j : Fin (nx + 1)) :
    uniformChannelState width hRef V₀ j 0 = rectWettedArea width hRef :=
  rfl

@[simp, grind =]
theorem uniformChannelState_one {nx : ℕ} (width hRef V₀ : ℝ) (j : Fin (nx + 1)) :
    uniformChannelState width hRef V₀ j 1 = V₀ :=
  rfl

/-- Well-balanced fixed-point property of `Papers.arxiv_2104_02823.laxFriedrichsChannelStep`: the
spatially
constant steady uniform state `Papers.arxiv_2104_02823.uniformChannelState` on a channel of
downward bed slope
`zbSlope = -s₀` is preserved identically when every entry of `ξ` equals
`Papers.arxiv_2104_02823.uniformManningCoeff`. -/
theorem laxFriedrichsChannelStep_steady_uniform {nx : ℕ} (hnx : 0 < nx)
    {θ dx dt g width hRef V₀ s₀ : ℝ}
    (hw : 0 < width) (hhRef : 0 < hRef) (hV₀ : 0 < V₀) :
    laxFriedrichsChannelStep hnx θ dx dt g width hRef (-s₀)
      (WithLp.toLp 2 fun _ ↦ uniformManningCoeff g width hRef V₀ s₀)
      (uniformChannelState width hRef V₀) =
      uniformChannelState width hRef V₀ := by
  ext j k
  fin_cases k
  · simp only [Fin.zero_eta, laxFriedrichsChannelStep_zero, uniformChannelState_zero,
      uniformChannelState_one]
    ring
  · simp only [Fin.mk_one, laxFriedrichsChannelStep_one, uniformChannelState_zero,
      uniformChannelState_one]
    change (1 - θ) * V₀ + θ / 2 * (V₀ + V₀) -
      dt * ((V₀ ^ 2 - V₀ ^ 2) / (4 * dx) +
        g * bedSlopeFactor
          (-s₀ + (rectWettedArea width hRef - rectWettedArea width hRef) / (2 * width * dx)) +
        uniformManningCoeff g width hRef V₀ s₀ * rectWettedPerimeter width hRef * V₀ ^ 2 /
          (8 * rectWettedArea width hRef)) = V₀
    have hSubA :
        (rectWettedArea width hRef - rectWettedArea width hRef) / (2 * width * dx) = 0 := by
      simp
    rw [hSubA, add_zero, bedSlopeFactor_neg, uniformManningCoeff_def]
    have hAne : rectWettedArea width hRef ≠ 0 := (rectWettedArea_pos hw hhRef).ne'
    have hPne : rectWettedPerimeter width hRef ≠ 0 :=
      (rectWettedPerimeter_pos hw hhRef.le).ne'
    have hVne : V₀ ≠ 0 := hV₀.ne'
    field_simp
    ring

/-- Across all discrete time levels $i \in \mathbb{N}$,
`Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory` preserves the steady uniform
rectangular-channel
equilibrium identically. -/
theorem laxFriedrichsChannelTrajectory_steady_uniform {nx : ℕ} (hnx : 0 < nx)
    {θ dx dt g width hRef V₀ s₀ : ℝ}
    (hw : 0 < width) (hhRef : 0 < hRef) (hV₀ : 0 < V₀) (i : ℕ) :
    laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef (-s₀)
      (uniformChannelState width hRef V₀)
      (WithLp.toLp 2 fun _ ↦ uniformManningCoeff g width hRef V₀ s₀) i =
      uniformChannelState width hRef V₀ := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [laxFriedrichsChannelTrajectory_succ, ih]
      exact laxFriedrichsChannelStep_steady_uniform hnx hw hhRef hV₀

/-- Every state component $(j, k)$ of `Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory` at
every time
step $i \in \mathbb{N}$ depends smoothly ($C^n$ for all $n$, in particular $C^\infty$ for
$n = \top$) on the Manning-coefficient vector $\xi \in \mathbb{R}^{n_x}$. -/
theorem contDiff_laxFriedrichsChannelTrajectory {nx : ℕ} (hnx : 0 < nx)
    {n : WithTop ℕ∞} (θ dx dt g width hRef zbSlope : ℝ)
    (initState : Fin (nx + 1) → Fin 2 → ℝ) (i : ℕ) (j : Fin (nx + 1)) (k : Fin 2) :
    ContDiff ℝ n
      (fun ξ ↦
        laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i j k) := by
  induction i generalizing j k with
  | zero => exact contDiff_const
  | succ i ih =>
      fin_cases k
      · simp only [Fin.zero_eta, laxFriedrichsChannelTrajectory_succ,
          laxFriedrichsChannelStep_zero]
        exact ((contDiff_const.mul (ih j 0)).add
          (contDiff_const.mul ((ih _ 0).add (ih _ 0)))).sub
            (contDiff_const.mul (((ih _ 0).mul (ih _ 1)).sub ((ih _ 0).mul (ih _ 1))))
      · simp only [Fin.mk_one, laxFriedrichsChannelTrajectory_succ,
          laxFriedrichsChannelStep_one]
        have hConv :
            ContDiff ℝ n (fun ξ ↦
              ((laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i
                  ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ 1 ^ 2 -
                laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i
                  ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ 1 ^ 2) /
                (4 * dx))) :=
          (((ih _ 1).pow 2).sub ((ih _ 1).pow 2)).div_const (4 * dx)
        have hSlope :
            ContDiff ℝ n (fun ξ ↦
              g * bedSlopeFactor (zbSlope +
                (laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i
                    ⟨min (j.val + 1) nx, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ 0 -
                  laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i
                    ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ 0) /
                  (2 * width * dx))) :=
          contDiff_const.mul (contDiff_bedSlopeFactor.comp
            (contDiff_const.add (((ih _ 0).sub (ih _ 0)).div_const (2 * width * dx))))
        have hFric :
            ContDiff ℝ n (fun ξ : EuclideanSpace ℝ (Fin nx) ↦
              ξ ⟨min j.val (nx - 1),
                  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hnx Nat.zero_lt_one)⟩ *
                rectWettedPerimeter width hRef *
                laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ i j 1
                  ^ 2 / (8 * rectWettedArea width hRef)) :=
          ((((contDiff_piLp_apply 2).mul contDiff_const).mul ((ih j 1).pow 2)).div_const
            (8 * rectWettedArea width hRef))
        exact ((contDiff_const.mul (ih j 1)).add
          (contDiff_const.mul ((ih _ 1).add (ih _ 1)))).sub
            (contDiff_const.mul ((hConv.add hSlope).add hFric))

end LaxFriedrichsScheme

/-! ### Manning-coefficient least squares, stopping criterion, and acceptability -/

section ManningLeastSquares

/-- Full space-time-channel observation index type $\widehat{S}$, where `Fin nt` indexes positive
observation time steps $i = 1, \dots, n_t$, `Fin (nx + 1)` indexes spatial grid nodes
$j = 0, \dots, n_x$, and `Fin 2` indexes observed physical state channels ($0$ for wetted area,
$1$ for velocity). -/
abbrev FullObsIndex (nt nx : ℕ) : Type :=
  Fin nt × Fin (nx + 1) × Fin 2

/-- The full observation index set $\widehat{S}$ has cardinality $2 n_t (n_x + 1)$. -/
theorem card_fullObsIndex (nt nx : ℕ) :
    Fintype.card (FullObsIndex nt nx) = 2 * nt * (nx + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Space-time forward observation map associated with
`Papers.arxiv_2104_02823.laxFriedrichsChannelTrajectory`, evaluating time step $i + 1 \in \{1,
\dots, n_t\}$,
spatial node $j \in \{0, \dots, n_x\}$, and channel $k \in \{0, 1\}$. -/
noncomputable def laxFriedrichsForwardObs {nt nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) (idx : FullObsIndex nt nx) : ℝ :=
  laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ
    (idx.1.val + 1) idx.2.1 idx.2.2

/-- Definitional expansion of `Papers.arxiv_2104_02823.laxFriedrichsForwardObs`. -/
theorem laxFriedrichsForwardObs_def {nt nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) (idx : FullObsIndex nt nx) :
    laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState ξ idx =
      laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ
        (idx.1.val + 1) idx.2.1 idx.2.2 :=
  rfl

@[simp, grind =]
theorem laxFriedrichsForwardObs_mk {nt nx : ℕ} (hnx : 0 < nx)
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin nx)) (i : Fin nt) (j : Fin (nx + 1)) (k : Fin 2) :
    laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState ξ (i, j, k) =
      laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState ξ
        (i.val + 1) j k :=
  rfl

/-- Every observation coordinate of `Papers.arxiv_2104_02823.laxFriedrichsForwardObs` is $C^n$
smooth (and in
particular $C^\infty$) in $\xi \in \mathbb{R}^{n_x}$. -/
theorem contDiff_laxFriedrichsForwardObs {nt nx : ℕ} (hnx : 0 < nx)
    {n : WithTop ℕ∞} (θ dx dt g width hRef zbSlope : ℝ)
    (initState : Fin (nx + 1) → Fin 2 → ℝ) (idx : FullObsIndex nt nx) :
    ContDiff ℝ n
      (fun ξ ↦ laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState ξ idx) :=
  contDiff_laxFriedrichsChannelTrajectory hnx θ dx dt g width hRef zbSlope initState
    (idx.1.val + 1) idx.2.1 idx.2.2

/-- Subsampled Manning-coefficient least-squares sum-of-squares objective
$\sum_{(i, j, k) \in S} (y(\xi, t_i, x_j, k) - y_{ijk}^{\mathrm{obs}})^2$ over an observation
subset $S \subseteq \widehat{S}$. -/
def manningSumSq {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ∑ idx ∈ S, (y ξ idx - yObs idx) ^ 2

/-- Definitional expansion of `Papers.arxiv_2104_02823.manningSumSq`. -/
theorem manningSumSq_def {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningSumSq S y yObs ξ = ∑ idx ∈ S, (y ξ idx - yObs idx) ^ 2 :=
  rfl

@[simp, grind =]
theorem manningSumSq_empty {nt nx : ℕ}
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningSumSq ∅ y yObs ξ = 0 := by
  simp [manningSumSq_def]

/-- Nonnegativity of the sum-of-squares objective `Papers.arxiv_2104_02823.manningSumSq`. -/
theorem manningSumSq_nonneg {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    0 ≤ manningSumSq S y yObs ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Papers.arxiv_2104_02823.manningSumSq` vanishes at `ξ` if and only if `y ξ` matches `yObs` at
every index
in `S`. -/
theorem manningSumSq_eq_zero_iff {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningSumSq S y yObs ξ = 0 ↔ ∀ idx ∈ S, y ξ idx = yObs idx := by
  rw [manningSumSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun idx _ ↦ ?_
  rw [sq_eq_zero_iff, sub_eq_zero]

/-- On the complete observation set $S = \widehat{S}$ (`Finset.univ`),
`Papers.arxiv_2104_02823.manningSumSq`
expands to the full triple sum over time steps, spatial grid nodes, and channels. -/
theorem manningSumSq_univ {nt nx : ℕ}
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningSumSq Finset.univ y yObs ξ =
      ∑ i : Fin nt, ∑ j : Fin (nx + 1), ∑ k : Fin 2,
        (y ξ (i, j, k) - yObs (i, j, k)) ^ 2 := by
  rw [manningSumSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Fintype.sum_prod_type _

/-- Euclidean residual vector $F(\xi) \in \mathbb{R}^{|S|}$ enumerating the observation residuals
$y(\xi, t_i, x_j, k) - y_{ijk}^{\mathrm{obs}}$ across $(i, j, k) \in S$. -/
noncomputable def manningResidualVec {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin S.card) :=
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  WithLp.toLp 2 fun r : Fin S.card ↦ y ξ (e r).1 - yObs (e r).1

/-- Definitional expansion of `Papers.arxiv_2104_02823.manningResidualVec`. -/
theorem manningResidualVec_def {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningResidualVec S y yObs ξ =
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      WithLp.toLp 2 fun r : Fin S.card ↦ y ξ (e r).1 - yObs (e r).1 :=
  rfl

/-- The squared Euclidean norm $\|F(\xi)\|_2^2$ of `Papers.arxiv_2104_02823.manningResidualVec`
equals the
subsampled sum-of-squares objective `Papers.arxiv_2104_02823.manningSumSq`. -/
@[simp, grind =]
theorem norm_sq_manningResidualVec {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    ‖manningResidualVec S y yObs ξ‖ ^ 2 = manningSumSq S y yObs ξ := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [manningResidualVec_def, PiLp.norm_sq_eq_of_L2]
  have hNorm :
      (∑ r : Fin S.card, ‖y ξ (e r).1 - yObs (e r).1‖ ^ 2) =
        ∑ r : Fin S.card, (y ξ (e r).1 - yObs (e r).1) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hNorm, Equiv.sum_comp e (fun x : S ↦ (y ξ x.1 - yObs x.1) ^ 2),
    Finset.sum_coe_sort S (fun idx ↦ (y ξ idx - yObs idx) ^ 2), manningSumSq_def]

/-- Smoothness transfer for `Papers.arxiv_2104_02823.manningResidualVec`: if $\xi \mapsto y(\xi,
\mathrm{idx})$
is $C^n$ for every $\mathrm{idx} \in S$, then $\xi \mapsto F(\xi)$ is $C^n$ into
$\mathbb{R}^{|S|}$. -/
theorem contDiff_manningResidualVec {nt nx : ℕ} {n : WithTop ℕ∞}
    (S : Finset (FullObsIndex nt nx))
    {y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ}
    (yObs : FullObsIndex nt nx → ℝ)
    (hy : ∀ idx ∈ S, ContDiff ℝ n (fun ξ ↦ y ξ idx)) :
    ContDiff ℝ n (manningResidualVec S y yObs) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine contDiff_piLp' 2 fun r ↦ ?_
  exact (hy (e r).1 (e r).2).sub contDiff_const

/-- The residual vector formed from `Papers.arxiv_2104_02823.laxFriedrichsForwardObs` is
$C^\infty$ smooth on
$\mathbb{R}^{n_x}$ for every observation subset $S \subseteq \widehat{S}$. -/
theorem contDiff_manningResidualVec_laxFriedrichs {nt nx : ℕ} (hnx : 0 < nx)
    {n : WithTop ℕ∞} (S : Finset (FullObsIndex nt nx))
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) :
    ContDiff ℝ n
      (manningResidualVec S
        (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs) :=
  contDiff_manningResidualVec S yObs fun idx _ ↦
    contDiff_laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState idx

/-- Relative residual stopping criterion
$\sum_{\mathrm{idx} \in S} (y(\bar{\xi}, \mathrm{idx}) - y_{\mathrm{idx}}^{\mathrm{obs}})^2 \le
\varepsilon \sum_{\mathrm{idx} \in S} (y_{\mathrm{idx}}^{\mathrm{obs}})^2$ for an estimated
Manning-coefficient vector $\bar{\xi}$. -/
def MeetsStoppingTolerance {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ε : ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) : Prop :=
  manningSumSq S y yObs ξBar ≤ ε * ∑ idx ∈ S, (yObs idx) ^ 2

/-- Definitional characterization of `Papers.arxiv_2104_02823.MeetsStoppingTolerance`. -/
@[simp, grind =]
theorem meetsStoppingTolerance_iff {nt nx : ℕ} (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ε : ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    MeetsStoppingTolerance S y yObs ε ξBar ↔
      manningSumSq S y yObs ξBar ≤ ε * ∑ idx ∈ S, (yObs idx) ^ 2 :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2104_02823.MeetsStoppingTolerance` and the half-squared-norm
target test
$\frac{1}{2} \|F(\bar{\xi})\|_2^2 \le \frac{1}{2} \varepsilon \sum_{\mathrm{idx} \in S}
(y_{\mathrm{idx}}^{\mathrm{obs}})^2$. -/
theorem meetsStoppingTolerance_iff_half_norm_sq_le {nt nx : ℕ}
    (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ε : ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    MeetsStoppingTolerance S y yObs ε ξBar ↔
      (1 / 2 : ℝ) * ‖manningResidualVec S y yObs ξBar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ε * ∑ idx ∈ S, (yObs idx) ^ 2 := by
  rw [meetsStoppingTolerance_iff, norm_sq_manningResidualVec]
  constructor <;> intro h <;> linarith

/-- Relative squared error $\eta(\bar{\xi})$ over the combined training and prediction index set
$S \cup S^+$. -/
noncomputable def predictionRelError {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  manningSumSq (S ∪ SPlus) y yObs ξBar / ∑ idx ∈ S ∪ SPlus, (yObs idx) ^ 2

/-- Definitional expansion of `Papers.arxiv_2104_02823.predictionRelError`. -/
theorem predictionRelError_def {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    predictionRelError S SPlus y yObs ξBar =
      manningSumSq (S ∪ SPlus) y yObs ξBar / ∑ idx ∈ S ∪ SPlus, (yObs idx) ^ 2 :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2104_02823.predictionRelError`. -/
theorem predictionRelError_nonneg {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    0 ≤ predictionRelError S SPlus y yObs ξBar :=
  div_nonneg (manningSumSq_nonneg (S ∪ SPlus) y yObs ξBar)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Out-of-sample prediction acceptability criterion $\eta(\bar{\xi}) \le 10^{-4}$, guarded by
strict positivity of the observed squared-data denominator on $S \cup S^+$. -/
def IsAcceptablePrediction {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) : Prop :=
  0 < (∑ idx ∈ S ∪ SPlus, (yObs idx) ^ 2) ∧
    predictionRelError S SPlus y yObs ξBar ≤ (10 : ℝ) ^ (-4 : ℤ)

/-- Definitional characterization of `Papers.arxiv_2104_02823.IsAcceptablePrediction`. -/
@[simp, grind =]
theorem isAcceptablePrediction_iff {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    IsAcceptablePrediction S SPlus y yObs ξBar ↔
      0 < (∑ idx ∈ S ∪ SPlus, (yObs idx) ^ 2) ∧
        predictionRelError S SPlus y yObs ξBar ≤ (10 : ℝ) ^ (-4 : ℤ) :=
  Iff.rfl

/-- Exact recovery acceptability: whenever $S \cup S^+$ contains at least one nonzero observation
and the forward model at $\bar{\xi}$ reproduces $y^{\mathrm{obs}}$ on $S \cup S^+$, the estimate
$\bar{\xi}$ satisfies `Papers.arxiv_2104_02823.IsAcceptablePrediction` with zero relative
prediction error. -/
theorem isAcceptablePrediction_of_exact {nt nx : ℕ}
    (S SPlus : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξBar : EuclideanSpace ℝ (Fin nx))
    (hObs : ∃ idx ∈ S ∪ SPlus, yObs idx ≠ 0)
    (hExact : ∀ idx ∈ S ∪ SPlus, y ξBar idx = yObs idx) :
    predictionRelError S SPlus y yObs ξBar = 0 ∧
      IsAcceptablePrediction S SPlus y yObs ξBar := by
  rcases hObs with ⟨idx₀, hMem₀, hNe₀⟩
  have hDenPos : 0 < ∑ idx ∈ S ∪ SPlus, (yObs idx) ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hNe₀) ?_
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hMem₀
  have hNumZero : manningSumSq (S ∪ SPlus) y yObs ξBar = 0 :=
    (manningSumSq_eq_zero_iff (S ∪ SPlus) y yObs ξBar).mpr hExact
  have hRelZero : predictionRelError S SPlus y yObs ξBar = 0 := by
    rw [predictionRelError_def, hNumZero, zero_div]
  refine ⟨hRelZero, hDenPos, ?_⟩
  rw [hRelZero]
  positivity

/-- On any nonempty combined observation-prediction set $S \cup S^+$, synthetic observations
generated by the Lax-Friedrichs forward solver from `Papers.arxiv_2104_02823.uniformChannelState`
with
positive width, depth, and velocity are strictly nonzero at every index and satisfy
`Papers.arxiv_2104_02823.IsAcceptablePrediction` at the true uniform Manning vector. -/
theorem isAcceptablePrediction_laxFriedrichs_steady_uniform {nt nx : ℕ} (hnx : 0 < nx)
    (S SPlus : Finset (FullObsIndex nt nx)) (hNonempty : (S ∪ SPlus).Nonempty)
    {θ dx dt g width hRef V₀ s₀ : ℝ}
    (hw : 0 < width) (hhRef : 0 < hRef) (hV₀ : 0 < V₀) :
    IsAcceptablePrediction S SPlus
      (laxFriedrichsForwardObs (nt := nt) hnx θ dx dt g width hRef (-s₀)
        (uniformChannelState width hRef V₀))
      (laxFriedrichsForwardObs (nt := nt) hnx θ dx dt g width hRef (-s₀)
        (uniformChannelState width hRef V₀)
        (WithLp.toLp 2 fun _ ↦ uniformManningCoeff g width hRef V₀ s₀))
      (WithLp.toLp 2 fun _ ↦ uniformManningCoeff g width hRef V₀ s₀) := by
  let ξConst : EuclideanSpace ℝ (Fin nx) :=
    WithLp.toLp 2 fun _ ↦ uniformManningCoeff g width hRef V₀ s₀
  let y := laxFriedrichsForwardObs (nt := nt) hnx θ dx dt g width hRef (-s₀)
    (uniformChannelState width hRef V₀)
  rcases hNonempty with ⟨⟨i₀, j₀, k₀⟩, hMem₀⟩
  have hNe : y ξConst (i₀, j₀, k₀) ≠ 0 := by
    have hEq := laxFriedrichsChannelTrajectory_steady_uniform hnx
      (θ := θ) (dx := dx) (dt := dt) (g := g) (s₀ := s₀) hw hhRef hV₀ (i₀.val + 1)
    dsimp only [y]
    rw [laxFriedrichsForwardObs_mk, hEq]
    fin_cases k₀
    · exact (rectWettedArea_pos hw hhRef).ne'
    · exact hV₀.ne'
  exact (isAcceptablePrediction_of_exact S SPlus y (y ξConst) ξConst
    ⟨(i₀, j₀, k₀), hMem₀, hNe⟩ (fun _ _ ↦ rfl)).2

end ManningLeastSquares

end Papers.arxiv_2104_02823

