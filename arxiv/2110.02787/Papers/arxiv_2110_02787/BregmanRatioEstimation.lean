module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xingdong Feng, Yuan Gao, Jian Huang, Yuling Jiao, Xu Liu,
"Relative Entropy Gradient Sampler for Unnormalized Distributions",
arXiv:2110.02787 (v1), https://arxiv.org/abs/2110.02787.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Papers.arxiv_2110_02787.RelativeEntropyFlow
import Mathlib.Analysis.Convex.Deriv

/-!
# Logarithmic Density Ratio Estimation and the Relative Entropy Gradient Sampler

This module formalizes the forward Euler particle discretization, the separable Bregman score
and its logarithmic reparameterization for unnormalized density ratio estimation, the population
optimality and almost-everywhere identifiability of the true density ratio (for general strictly
convex generators and for $g(x) = x\log x - x$) and true logarithmic density ratio, and the
empirical Bregman objective and multi-step particle update loop of the Relative Entropy Gradient
Sampler (REGS), together with the Hilbert-space velocity bridge to `RelativeEntropyFlow`.

## Main declarations

* `Papers.arxiv_2110_02787.trueDensityRatio`: the true density ratio $R^\star_{uq}(x) = u(x)/q(x)$
  between an unnormalized target density $u$ and a base density $q$.
* `Papers.arxiv_2110_02787.trueLogDensityRatio`: the true logarithmic density ratio
  $D^\star_{uq}(x) = \log(u(x)/q(x))$.
* `Papers.arxiv_2110_02787.eulerStep`: a single forward Euler particle step
  $x \mapsto x + s v(x)$.
* `Papers.arxiv_2110_02787.logRatioGrad`: the Fréchet derivative $\nabla D^\star_{uq}(x)$ of the
  logarithmic density ratio, together with scale invariance under target normalization
  (`logRatioGrad_smul_eq`), vanishing at equilibrium (`logRatioGrad_self_smul_eq_zero`), and
  identification with `velocityField` (`logRatioGrad_eq_velocityField`).
* `Papers.arxiv_2110_02787.logRatioVelocity`: the Hilbert-space velocity vector field
  `velocityVectorField u q x` driving REGS updates, bridged via `toDual_logRatioVelocity`,
  `logRatioVelocity_eq_neg_wassersteinGradVec`, `logRatioVelocity_normalizedDensity_eq`,
  `logRatioVelocity_smul_eq`, `logRatioVelocity_self_smul_eq_zero`, and
  `eulerStep_logRatioVelocity_smul_eq`.
* `Papers.arxiv_2110_02787.generalBregmanScore`: the general separable Bregman score with convex
  generator $g$ and reference distribution $w$, together with general-$g$ excess score and
  population optimality (`generalBregmanScore_sub_trueDensityRatio`,
  `generalBregmanScore_trueDensityRatio_le`, `generalBregmanScore_eq_trueDensityRatio_iff_ae_eq`).
* `Papers.arxiv_2110_02787.bregmanGenerator`: the strictly convex generator
  $g(x) = x \log x - x = \mathrm{klFun}(x) - 1$.
* `Papers.arxiv_2110_02787.bregmanScore`: the specialized Bregman score for density ratio
  estimation and its population optimality (`bregmanScore_trueDensityRatio_le`,
  `bregmanScore_eq_trueDensityRatio_iff_ae_eq`).
* `Papers.arxiv_2110_02787.bregmanLogScore`: the logarithmic Bregman score $\mathfrak{B}(D)$ for
  estimating $D^\star_{uq} = \log(u/q)$.
* `Papers.arxiv_2110_02787.thm1_bregmanLogScore_ge` and
  `Papers.arxiv_2110_02787.thm1_bregmanLogScore_eq_iff_ae_eq`: population optimality and
  almost-everywhere uniqueness of $D^\star_{uq}$ as a minimizer of $\mathfrak{B}(D)$.
* `Papers.arxiv_2110_02787.empiricalBregmanLogScore`: the sample-average Bregman objective on
  particle samples $X$ and reference samples $Y$.
* `Papers.arxiv_2110_02787.regsUpdateParticles` and `Papers.arxiv_2110_02787.regsRun`: the
  $n$-particle single-step and $K$-step REGS evolution operators, with normalizing-constant
  invariance and equilibrium stationarity (`regsUpdateParticles_logRatioVelocity_smul_eq`,
  `regsRun_logRatioVelocity_smul_eq`, `regsRun_logRatioVelocity_self_smul`).

## Source correspondence

* Section 4 (``), Equations (10)–(14) (``,
  ``, ``, ``,
  ``): `eulerStep`, `logRatioGrad`, `logRatioGrad_smul_eq`,
  `logRatioGrad_self_smul_eq_zero`, `logRatioGrad_eq_velocityField`, `logRatioVelocity`,
  `toDual_logRatioVelocity`, `logRatioVelocity_eq_neg_wassersteinGradVec`,
  `logRatioVelocity_normalizedDensity_eq`, `logRatioVelocity_smul_eq`,
  `logRatioVelocity_self_smul_eq_zero`, `eulerStep_logRatioVelocity_smul_eq`.
* Section 5 (``), general-$g$ Bregman score (`regs_2021.tex` lines 421–431) and
  Equation (15) (``): `trueDensityRatio`, `trueDensityRatio_eq_mul_ratio`,
  `generalBregmanScore`, `integral_reference_importance_weight`,
  `generalBregmanScore_sub_trueDensityRatio`, `generalBregmanScore_trueDensityRatio_le`,
  `generalBregmanScore_eq_trueDensityRatio_iff_ae_eq`, `bregmanGenerator`, `bregmanScore`,
  `generalBregmanScore_eq_bregmanScore`.
* Section 5, Equation (16) (``), Theorem 1 (``), and Appendix B:
  `trueLogDensityRatio`, `bregmanLogScore`, `bregmanLogScore_eq_bregmanScore_exp`,
  `bregmanScore_sub_trueDensityRatio`, `bregmanScore_trueDensityRatio_le`,
  `bregmanScore_eq_trueDensityRatio_iff_ae_eq`, `bregmanLogScore_sub_trueLogDensityRatio`,
  `thm1_bregmanLogScore_ge`, `thm1_bregmanLogScore_eq_iff_ae_eq`.
* Section 5, Equations (17)–(18) (``, ``) and
  Algorithm 1 (``): `empiricalBregmanLogScore`,
  `hasDerivAt_empiricalBregmanLogScore_const`, `regsUpdateParticles`, `regsRun`,
  `regsRun_eq_self_of_velocity_eq_zero`, `regsUpdateParticles_logRatioVelocity_smul_eq`,
  `regsRun_logRatioVelocity_smul_eq`, `regsRun_logRatioVelocity_self_smul`.
-/

public section

open Real MeasureTheory Filter Set
open scoped BigOperators

namespace Papers.arxiv_2110_02787

/-! ### True density ratio and logarithmic density ratio -/

section DensityRatios

variable {α : Type*}

/-- The true density ratio $R^\star_{uq}(x) = u(x) / q(x)$ between an unnormalized target density
$u$ and a base density $q$. -/
noncomputable def trueDensityRatio (u q : α → ℝ) (x : α) : ℝ :=
  u x / q x

lemma trueDensityRatio_def (u q : α → ℝ) :
    trueDensityRatio u q = fun x ↦ u x / q x := by rfl

lemma trueDensityRatio_apply (u q : α → ℝ) (x : α) :
    trueDensityRatio u q x = u x / q x := by rfl

/-- The true density ratio is strictly positive at any point where both $u$ and $q$ are strictly
positive. -/
lemma trueDensityRatio_pos {u q : α → ℝ} {x : α} (hu : 0 < u x) (hq : 0 < q x) :
    0 < trueDensityRatio u q x :=
  div_pos hu hq

/-- Multiplying the base density $q(x)$ by the true density ratio $R^\star_{uq}(x)$ recovers the
unnormalized target density $u(x)$ whenever $q(x) \neq 0$. -/
lemma mul_trueDensityRatio {u q : α → ℝ} {x : α} (hq : q x ≠ 0) :
    q x * trueDensityRatio u q x = u x := by
  rw [trueDensityRatio_apply, mul_div_cancel₀ (u x) hq]

/-- Factorizing an unnormalized density as $u(x) = Z p(x)$ factors the true density ratio as
$R^\star_{uq}(x) = Z (p(x) / q(x))$. -/
lemma trueDensityRatio_eq_mul_ratio (Z : ℝ) (p q : α → ℝ) (x : α) :
    trueDensityRatio (fun y ↦ Z * p y) q x = Z * (p x / q x) := by
  rw [trueDensityRatio_apply, mul_div_assoc]

/-- The true logarithmic density ratio $D^\star_{uq}(x) = \log(R^\star_{uq}(x)) = \log(u(x)/q(x))$
between an unnormalized target density $u$ and a base density $q$. -/
noncomputable def trueLogDensityRatio (u q : α → ℝ) (x : α) : ℝ :=
  Real.log (trueDensityRatio u q x)

lemma trueLogDensityRatio_def (u q : α → ℝ) :
    trueLogDensityRatio u q = fun x ↦ Real.log (trueDensityRatio u q x) := by rfl

lemma trueLogDensityRatio_apply (u q : α → ℝ) (x : α) :
    trueLogDensityRatio u q x = Real.log (u x / q x) := by rfl

/-- Exponentiating the true logarithmic density ratio recovers the true density ratio at any point
where both $u$ and $q$ are strictly positive. -/
lemma exp_trueLogDensityRatio {u q : α → ℝ} {x : α} (hu : 0 < u x) (hq : 0 < q x) :
    Real.exp (trueLogDensityRatio u q x) = trueDensityRatio u q x :=
  Real.exp_log (trueDensityRatio_pos hu hq)

/-- Multiplying the base density $q(x)$ by the exponential of the true logarithmic density ratio
recovers $u(x)$ whenever $u(x) > 0$ and $q(x) > 0$. -/
lemma mul_exp_trueLogDensityRatio {u q : α → ℝ} {x : α} (hu : 0 < u x) (hq : 0 < q x) :
    q x * Real.exp (trueLogDensityRatio u q x) = u x := by
  rw [exp_trueLogDensityRatio hu hq, mul_trueDensityRatio hq.ne']

end DensityRatios

/-! ### Forward Euler particle evolution and log-ratio velocity gradient -/

section ParticleEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single forward Euler particle update $x \mapsto x + s v(x)$ with step size $s \in \mathbb{R}$
and velocity field $v : E \to E$. -/
def eulerStep (s : ℝ) (v : E → E) (x : E) : E :=
  x + s • v x

lemma eulerStep_def (s : ℝ) (v : E → E) :
    eulerStep s v = fun x ↦ x + s • v x := by rfl

lemma eulerStep_apply (s : ℝ) (v : E → E) (x : E) :
    eulerStep s v x = x + s • v x := by rfl

lemma eulerStep_zero_step (v : E → E) (x : E) :
    eulerStep 0 v x = x := by
  simp [eulerStep]

lemma eulerStep_zero_velocity (s : ℝ) (x : E) :
    eulerStep s (0 : E → E) x = x := by
  simp [eulerStep]

/-- The log-density-ratio velocity functional $\nabla D^\star_{uq}(x)$, represented as the Fréchet
derivative of `trueLogDensityRatio u q` at $x$. -/
noncomputable def logRatioGrad (u q : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (trueLogDensityRatio u q) x

lemma logRatioGrad_def (u q : E → ℝ) (x : E) :
    logRatioGrad u q x = fderiv ℝ (trueLogDensityRatio u q) x := by rfl

/-- Rescaling the target density by an unknown positive normalizing constant $Z$ leaves the
Fréchet derivative of the logarithmic density ratio invariant:
$\nabla \log((Z^{-1} u) / q) = \nabla \log(u / q)$. -/
theorem logRatioGrad_smul_eq {u q : E → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) (x : E) :
    logRatioGrad (fun y ↦ Z⁻¹ * u y) q x = logRatioGrad u q x := by
  unfold logRatioGrad
  have hfun : trueLogDensityRatio (fun y ↦ Z⁻¹ * u y) q =
      fun y ↦ trueLogDensityRatio u q y + Real.log Z⁻¹ := by
    ext y
    have hZne : Z⁻¹ ≠ 0 := inv_ne_zero hZ.ne'
    have hratio : u y / q y ≠ 0 := (div_pos (hu y) (hq y)).ne'
    rw [trueLogDensityRatio_apply, trueLogDensityRatio_apply, mul_div_assoc,
      Real.log_mul hZne hratio, add_comm]
  rw [hfun, fderiv_add_const]

/-- When the current particle density equals the normalized target density $p = Z^{-1} u$ with
$Z > 0$ and $u > 0$ everywhere, the logarithmic density ratio is identically $\log Z$ and its
Fréchet derivative vanishes everywhere. -/
theorem logRatioGrad_self_smul_eq_zero {u : E → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hu : ∀ y, 0 < u y) (x : E) :
    logRatioGrad u (fun y ↦ Z⁻¹ * u y) x = 0 := by
  unfold logRatioGrad
  have hfun : trueLogDensityRatio u (fun y ↦ Z⁻¹ * u y) = fun _ ↦ Real.log Z := by
    ext y
    have hdiv : u y / (Z⁻¹ * u y) = Z := by
      field_simp [hZ.ne', (hu y).ne']
    rw [trueLogDensityRatio_apply, hdiv]
  rw [hfun, fderiv_const_apply]

/-- Identification of `logRatioGrad` with `RelativeEntropyFlow.velocityField`:
$\nabla D^\star_{uq}(x) = \nabla \log(u(x)/q(x)) = \mathbf{v}(u, q)(x)$. -/
lemma logRatioGrad_eq_velocityField (u q : E → ℝ) (x : E) :
    logRatioGrad u q x = velocityField u q x := by
  have h : trueLogDensityRatio u q = fun y ↦ Real.log (u y / q y) :=
    funext fun y ↦ trueLogDensityRatio_apply u q y
  rw [logRatioGrad_def, velocityField_def, h]

end ParticleEvolution

/-! ### Hilbert-space log-ratio velocity vector field and Euler step bridge -/

section LogRatioVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hilbert-space log-density-ratio velocity vector field
$\mathbf{v}(u, q)(x) = \nabla \log(u(x)/q(x)) \in E$ representing `logRatioGrad u q x` via the
Fréchet–Riesz isomorphism, identical to `velocityVectorField u q x`. -/
noncomputable def logRatioVelocity (u q : E → ℝ) (x : E) : E :=
  velocityVectorField u q x

lemma logRatioVelocity_def (u q : E → ℝ) (x : E) :
    logRatioVelocity u q x = velocityVectorField u q x := by
  rfl

/-- Fréchet–Riesz dual correspondence identifying `logRatioVelocity` with `logRatioGrad`. -/
lemma toDual_logRatioVelocity (u q : E → ℝ) (x : E) :
    (InnerProductSpace.toDual ℝ E) (logRatioVelocity u q x) = logRatioGrad u q x := by
  rw [logRatioVelocity_def, toDual_velocityVectorField, logRatioGrad_eq_velocityField]

/-- Equation (11) (``) bridge: for positive densities $p, q > 0$,
`logRatioVelocity p q x` equals the negative vector-valued Wasserstein gradient
`- wassersteinGradVec p q x`. -/
theorem logRatioVelocity_eq_neg_wassersteinGradVec {p q : E → ℝ}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (x : E) :
    logRatioVelocity p q x = - wassersteinGradVec p q x := by
  rw [logRatioVelocity_def, velocityVectorField_eq_neg_wassersteinGradVec hp hq x]

/-- Equation (13) (``) bridge via `normalizedDensity`: for
$p = u / Z$ with normalizing constant $Z = \int u\,\mathrm{d}\mu > 0$ and $u, q > 0$,
`logRatioVelocity (normalizedDensity μ u) q x = logRatioVelocity u q x`. -/
theorem logRatioVelocity_normalizedDensity_eq [MeasurableSpace E] {μ : Measure E}
    {u q : E → ℝ} (x : E) (hZ : 0 < normalizingConstant μ u)
    (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) :
    logRatioVelocity (normalizedDensity μ u) q x = logRatioVelocity u q x := by
  rw [logRatioVelocity_def, logRatioVelocity_def,
    velocityVectorField_normalizedDensity_eq x hZ hu hq]

/-- Rescaling the target density by an unknown positive normalizing constant $Z$ leaves the
Hilbert-space log-ratio velocity vector field invariant:
`logRatioVelocity (fun y ↦ Z⁻¹ * u y) q x = logRatioVelocity u q x`. -/
theorem logRatioVelocity_smul_eq {u q : E → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) (x : E) :
    logRatioVelocity (fun y ↦ Z⁻¹ * u y) q x = logRatioVelocity u q x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_logRatioVelocity, toDual_logRatioVelocity, logRatioGrad_smul_eq hZ hu hq x]

/-- When the current particle density equals the normalized target density $p = Z^{-1} u$ with
$Z > 0$ and $u > 0$ everywhere, the Hilbert-space log-ratio velocity vector field vanishes
identically. -/
theorem logRatioVelocity_self_smul_eq_zero {u : E → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hu : ∀ y, 0 < u y) (x : E) :
    logRatioVelocity u (fun y ↦ Z⁻¹ * u y) x = 0 := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_logRatioVelocity, logRatioGrad_self_smul_eq_zero hZ hu x, map_zero]

/-- Normalizing-constant invariance inside `eulerStep`: rescaling the unnormalized target density
$u$ by $Z^{-1}$ ($Z > 0$) leaves the forward Euler particle update driven by `logRatioVelocity`
unchanged. -/
theorem eulerStep_logRatioVelocity_smul_eq (s : ℝ) {u q : E → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) (x : E) :
    eulerStep s (logRatioVelocity (fun y ↦ Z⁻¹ * u y) q) x =
      eulerStep s (logRatioVelocity u q) x := by
  rw [eulerStep_apply, eulerStep_apply, logRatioVelocity_smul_eq hZ hu hq x]

end LogRatioVelocity

/-! ### Convex generator $g(x) = x \log x - x$ and Bregman discrepancy $\psi(z) = e^z - 1 - z$ -/

section BregmanGenerator

/-- The convex generator $g(x) = x \log x - x$ used to construct the density-ratio Bregman score. -/
noncomputable def bregmanGenerator (x : ℝ) : ℝ :=
  x * Real.log x - x

lemma bregmanGenerator_def :
    bregmanGenerator = fun x : ℝ ↦ x * Real.log x - x := by rfl

lemma bregmanGenerator_apply (x : ℝ) :
    bregmanGenerator x = x * Real.log x - x := by rfl

/-- The generator $g(x) = x \log x - x$ differs from `InformationTheory.klFun` by the additive
constant $-1$. -/
lemma bregmanGenerator_eq_klFun_sub_one (x : ℝ) :
    bregmanGenerator x = InformationTheory.klFun x - 1 := by
  rw [bregmanGenerator_apply, InformationTheory.klFun_apply]
  ring

/-- The generator $g(x) = x \log x - x$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_bregmanGenerator : StrictConvexOn ℝ (Ici 0) bregmanGenerator := by
  have hfun : bregmanGenerator = fun x ↦ InformationTheory.klFun x + (-1) := by
    ext x
    rw [bregmanGenerator_eq_klFun_sub_one, sub_eq_add_neg]
  rw [hfun]
  exact InformationTheory.strictConvexOn_klFun.add_convexOn (convexOn_const (-1) (convex_Ici 0))

/-- For any $x > 0$, `bregmanGenerator` has derivative $\log x$ at $x$. -/
lemma hasDerivAt_bregmanGenerator {x : ℝ} (hx : 0 < x) :
    HasDerivAt bregmanGenerator (Real.log x) x := by
  have hfun : bregmanGenerator = fun y ↦ InformationTheory.klFun y - 1 := by
    ext y
    exact bregmanGenerator_eq_klFun_sub_one y
  rw [hfun]
  exact (InformationTheory.hasDerivAt_klFun hx.ne').sub_const 1

/-- For any $x > 0$, the derivative of `bregmanGenerator` at $x$ is $\log x$. -/
lemma deriv_bregmanGenerator {x : ℝ} (hx : 0 < x) :
    deriv bregmanGenerator x = Real.log x :=
  (hasDerivAt_bregmanGenerator hx).deriv

/-- Pointwise algebraic identity `Real.log x * x - bregmanGenerator x = x`, matching the
Legendre transform term $g'(x) x - g(x)$ for $g(x) = x \log x - x$ on $(0, \infty)$ where
$g'(x) = \log x$. -/
lemma legendre_bregmanGenerator (x : ℝ) :
    Real.log x * x - bregmanGenerator x = x := by
  rw [bregmanGenerator_apply]
  ring

/-- The nonnegative Bregman discrepancy function $\psi(z) = e^z - 1 - z$ governing the pointwise
excess risk of logarithmic and standard density ratio estimators. -/
noncomputable def expSubOneSub (z : ℝ) : ℝ :=
  Real.exp z - 1 - z

lemma expSubOneSub_def :
    expSubOneSub = fun z : ℝ ↦ Real.exp z - 1 - z := by rfl

lemma expSubOneSub_apply (z : ℝ) :
    expSubOneSub z = Real.exp z - 1 - z := by rfl

lemma expSubOneSub_zero : expSubOneSub 0 = 0 := by
  simp [expSubOneSub]

/-- For every $z \in \mathbb{R}$, $\psi(z) = e^z - 1 - z \ge 0$. -/
lemma expSubOneSub_nonneg (z : ℝ) : 0 ≤ expSubOneSub z := by
  have h := Real.add_one_le_exp z
  linarith [expSubOneSub_apply z]

/-- The discrepancy $\psi(z) = e^z - 1 - z$ vanishes if and only if $z = 0$. -/
lemma expSubOneSub_eq_zero_iff (z : ℝ) : expSubOneSub z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    have hlt := Real.add_one_lt_exp hz
    linarith [expSubOneSub_apply z]
  · rintro rfl
    exact expSubOneSub_zero

end BregmanGenerator

/-! ### Separable Bregman score and density ratio optimality -/

section BregmanScore

variable {α : Type*}

private lemma pointwise_bregmanScore_diff {q u w R : α → ℝ} {x : α}
    (hqx : 0 < q x) (hux : 0 < u x) (hwx : 0 < w x) (hRx : 0 < R x) :
    (q x * R x - q x * trueDensityRatio u q x) -
        (w x * (u x / w x * Real.log (R x)) -
          w x * (u x / w x * Real.log (trueDensityRatio u q x))) =
      u x * expSubOneSub (Real.log (R x / trueDensityRatio u q x)) := by
  have hRstar : 0 < trueDensityRatio u q x := trueDensityRatio_pos hux hqx
  have hdiv : 0 < R x / trueDensityRatio u q x := div_pos hRx hRstar
  have hqRstar : q x * trueDensityRatio u q x = u x := mul_trueDensityRatio hqx.ne'
  have hqR : q x * R x = u x * (R x / trueDensityRatio u q x) := by
    have hqne : q x ≠ 0 := hqx.ne'
    have hune : u x ≠ 0 := hux.ne'
    rw [trueDensityRatio_apply]
    field_simp
  have hw1 : w x * (u x / w x * Real.log (R x)) = u x * Real.log (R x) := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  have hw2 : w x * (u x / w x * Real.log (trueDensityRatio u q x)) =
      u x * Real.log (trueDensityRatio u q x) := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  rw [hqRstar, hqR, hw1, hw2, expSubOneSub_apply, Real.exp_log hdiv,
    Real.log_div hRx.ne' hRstar.ne']
  ring

private lemma pointwise_generalBregmanScore_diff {g g' : ℝ → ℝ} {q u w R : α → ℝ} {x : α}
    (hqx : 0 < q x) (hwx : 0 < w x) :
    (q x * (g' (R x) * R x - g (R x)) -
        q x * (g' (trueDensityRatio u q x) * trueDensityRatio u q x -
          g (trueDensityRatio u q x))) -
      (w x * (u x / w x * g' (R x)) -
        w x * (u x / w x * g' (trueDensityRatio u q x))) =
      q x * (g (trueDensityRatio u q x) - g (R x) -
        g' (R x) * (trueDensityRatio u q x - R x)) := by
  have hqRstar : q x * trueDensityRatio u q x = u x := mul_trueDensityRatio hqx.ne'
  have hw1 : w x * (u x / w x * g' (R x)) = u x * g' (R x) := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  have hw2 : w x * (u x / w x * g' (trueDensityRatio u q x)) =
      u x * g' (trueDensityRatio u q x) := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  rw [hw1, hw2, ← hqRstar]
  ring

private lemma bregmanDiv_pos_of_ne {g g' : ℝ → ℝ}
    (hg_conv : StrictConvexOn ℝ (Ici 0) g) (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g' y) y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < g a - g b - g' b * (a - b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hslope := hg_conv.slope_lt_of_hasDerivAt ha.le hb.le hlt (hg_deriv b hb)
    rw [slope_def_field] at hslope
    have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hslope
    linarith
  · have hslope := hg_conv.lt_slope_of_hasDerivAt hb.le ha.le hgt (hg_deriv b hb)
    rw [slope_def_field] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.mpr hgt)).mp hslope
    linarith

private lemma bregmanDiv_nonneg {g g' : ℝ → ℝ}
    (hg_conv : StrictConvexOn ℝ (Ici 0) g) (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g' y) y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ g a - g b - g' b * (a - b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · exact (bregmanDiv_pos_of_ne hg_conv hg_deriv ha hb hab).le

private lemma bregmanDiv_eq_zero_iff {g g' : ℝ → ℝ}
    (hg_conv : StrictConvexOn ℝ (Ici 0) g) (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g' y) y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    g a - g b - g' b * (a - b) = 0 ↔ a = b := by
  constructor
  · intro hzero
    by_contra hab
    exact (bregmanDiv_pos_of_ne hg_conv hg_deriv ha hb hab).ne' hzero
  · rintro rfl
    simp

variable [MeasurableSpace α]

/-- The general separable Bregman score for fitting a model ratio $R$ to $u / q$ under a base
density $q$ and importance-sampling reference density $w$, using convex generator $g$ with
derivative $g'$:
$$\mathfrak{B}(R) = \int q(x)\bigl(g'(R(x))R(x) - g(R(x))\bigr)\,d\mu(x)
  - \int w(x)\left(\frac{u(x)}{w(x)} g'(R(x))\right)d\mu(x).$$ -/
noncomputable def generalBregmanScore (μ : Measure α) (g g' : ℝ → ℝ) (q u w R : α → ℝ) : ℝ :=
  (∫ x, q x * (g' (R x) * R x - g (R x)) ∂μ) - ∫ x, w x * (u x / w x * g' (R x)) ∂μ

lemma generalBregmanScore_def (μ : Measure α) (g g' : ℝ → ℝ) (q u w R : α → ℝ) :
    generalBregmanScore μ g g' q u w R =
      (∫ x, q x * (g' (R x) * R x - g (R x)) ∂μ) - ∫ x, w x * (u x / w x * g' (R x)) ∂μ := by
  rfl

/-- When the support of $u$ is contained in the support of the reference density $w$ almost
everywhere with respect to $\mu$, importance weighting by $u(x)/w(x)$ against $w(x)$ integrates
to the expectation against $u(x)$. -/
lemma integral_reference_importance_weight (μ : Measure α) {u w : α → ℝ} (f : α → ℝ)
    (hsupp : ∀ᵐ x ∂μ, u x ≠ 0 → w x ≠ 0) :
    (∫ x, w x * (u x / w x * f x) ∂μ) = ∫ x, u x * f x ∂μ := by
  refine integral_congr_ae (hsupp.mono fun x hx ↦ ?_)
  dsimp only
  by_cases hu : u x = 0
  · simp [hu]
  · have hw : w x ≠ 0 := hx hu
    rw [← mul_assoc, mul_div_cancel₀ (u x) hw]

/-- Excess score identity for the general separable Bregman score (`regs_2021.tex` lines 421–431):
under almost-everywhere positive densities `q, w`, the excess score
`generalBregmanScore μ g g' q u w R - generalBregmanScore μ g g' q u w (trueDensityRatio u q)`
equals the `q`-weighted integral of the pointwise Bregman divergence
`g (R^\star_{uq}) - g (R) - g'(R) (R^\star_{uq} - R)`. -/
theorem generalBregmanScore_sub_trueDensityRatio (μ : Measure α) {g g' : ℝ → ℝ} {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hInt_qR : Integrable (fun x ↦ q x * (g' (R x) * R x - g (R x))) μ)
    (hInt_qRstar : Integrable
      (fun x ↦ q x * (g' (trueDensityRatio u q x) * trueDensityRatio u q x -
        g (trueDensityRatio u q x))) μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * g' (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * g' (trueDensityRatio u q x))) μ) :
    generalBregmanScore μ g g' q u w R -
        generalBregmanScore μ g g' q u w (trueDensityRatio u q) =
      ∫ x, q x * (g (trueDensityRatio u q x) - g (R x) -
        g' (R x) * (trueDensityRatio u q x - R x)) ∂μ := by
  have hdiff1 : Integrable
      (fun x ↦ q x * (g' (R x) * R x - g (R x)) -
        q x * (g' (trueDensityRatio u q x) * trueDensityRatio u q x -
          g (trueDensityRatio u q x))) μ :=
    hInt_qR.sub hInt_qRstar
  have hdiff2 : Integrable
      (fun x ↦ w x * (u x / w x * g' (R x)) -
        w x * (u x / w x * g' (trueDensityRatio u q x))) μ :=
    hInt_wR.sub hInt_wRstar
  rw [generalBregmanScore_def, generalBregmanScore_def, sub_sub_sub_comm,
    ← integral_sub hInt_qR hInt_qRstar, ← integral_sub hInt_wR hInt_wRstar,
    ← integral_sub hdiff1 hdiff2]
  refine integral_congr_ae ?_
  filter_upwards [hq, hw] with x hqx hwx
  exact pointwise_generalBregmanScore_diff hqx hwx

/-- Population optimality for the general separable Bregman score (`regs_2021.tex` lines 429–431):
when `g` is strictly convex on `[0, ∞)` and differentiable with derivative `g'` on `(0, ∞)`, the
true density ratio $R^\star_{uq} = u / q$ minimizes `generalBregmanScore`. -/
theorem generalBregmanScore_trueDensityRatio_le (μ : Measure α) {g g' : ℝ → ℝ} {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hR : ∀ᵐ x ∂μ, 0 < R x)
    (hInt_qR : Integrable (fun x ↦ q x * (g' (R x) * R x - g (R x))) μ)
    (hInt_qRstar : Integrable
      (fun x ↦ q x * (g' (trueDensityRatio u q x) * trueDensityRatio u q x -
        g (trueDensityRatio u q x))) μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * g' (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * g' (trueDensityRatio u q x))) μ)
    (hg_conv : StrictConvexOn ℝ (Ici 0) g)
    (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g' y) y) :
    generalBregmanScore μ g g' q u w (trueDensityRatio u q) ≤
      generalBregmanScore μ g g' q u w R := by
  rw [← sub_nonneg, generalBregmanScore_sub_trueDensityRatio μ hq hw
    hInt_qR hInt_qRstar hInt_wR hInt_wRstar]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hq, hu, hR] with x hqx hux hRx
  exact mul_nonneg hqx.le
    (bregmanDiv_nonneg hg_conv hg_deriv (trueDensityRatio_pos hux hqx) hRx)

/-- Almost-everywhere identifiability for the general separable Bregman score (`regs_2021.tex`
lines 429–431): when `g` is strictly convex on `[0, ∞)` and differentiable with derivative `g'` on
`(0, ∞)`, equality `generalBregmanScore μ g g' q u w R = generalBregmanScore μ g g' q u w
(trueDensityRatio u q)` holds if and only if $R = R^\star_{uq}$ almost everywhere with respect to
$\mu$. -/
theorem generalBregmanScore_eq_trueDensityRatio_iff_ae_eq (μ : Measure α) {g g' : ℝ → ℝ}
    {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hR : ∀ᵐ x ∂μ, 0 < R x)
    (hInt_qR : Integrable (fun x ↦ q x * (g' (R x) * R x - g (R x))) μ)
    (hInt_qRstar : Integrable
      (fun x ↦ q x * (g' (trueDensityRatio u q x) * trueDensityRatio u q x -
        g (trueDensityRatio u q x))) μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * g' (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * g' (trueDensityRatio u q x))) μ)
    (hg_conv : StrictConvexOn ℝ (Ici 0) g)
    (hg_deriv : ∀ y, 0 < y → HasDerivAt g (g' y) y) :
    generalBregmanScore μ g g' q u w R =
        generalBregmanScore μ g g' q u w (trueDensityRatio u q) ↔
      R =ᵐ[μ] trueDensityRatio u q := by
  have hInt_diff : Integrable
      (fun x ↦ q x * (g (trueDensityRatio u q x) - g (R x) -
        g' (R x) * (trueDensityRatio u q x - R x))) μ := by
    refine ((hInt_qR.sub hInt_qRstar).sub (hInt_wR.sub hInt_wRstar)).congr ?_
    filter_upwards [hq, hw] with x hqx hwx
    exact pointwise_generalBregmanScore_diff hqx hwx
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ q x * (g (trueDensityRatio u q x) - g (R x) -
      g' (R x) * (trueDensityRatio u q x - R x)) := by
    filter_upwards [hq, hu, hR] with x hqx hux hRx
    exact mul_nonneg hqx.le
      (bregmanDiv_nonneg hg_conv hg_deriv (trueDensityRatio_pos hux hqx) hRx)
  rw [← sub_eq_zero, generalBregmanScore_sub_trueDensityRatio μ hq hw
    hInt_qR hInt_qRstar hInt_wR hInt_wRstar,
    integral_eq_zero_iff_of_nonneg_ae hnonneg hInt_diff]
  constructor
  · intro hzero
    filter_upwards [hzero, hq, hu, hR] with x hx hqx hux hRx
    have hRstar : 0 < trueDensityRatio u q x := trueDensityRatio_pos hux hqx
    simp only [Pi.zero_apply, mul_eq_zero, hqx.ne', false_or] at hx
    exact ((bregmanDiv_eq_zero_iff hg_conv hg_deriv hRstar hRx).mp hx).symm
  · intro hae
    filter_upwards [hae] with x hx
    simp [hx]

/-- The specialized Bregman score for density ratio estimation associated with
$g(x) = x \log x - x$:
$$\mathfrak{B}(R) = \int q(x) R(x)\,d\mu(x)
  - \int w(x)\left(\frac{u(x)}{w(x)} \log(R(x))\right)d\mu(x).$$ -/
noncomputable def bregmanScore (μ : Measure α) (q u w R : α → ℝ) : ℝ :=
  (∫ x, q x * R x ∂μ) - ∫ x, w x * (u x / w x * Real.log (R x)) ∂μ

lemma bregmanScore_def (μ : Measure α) (q u w R : α → ℝ) :
    bregmanScore μ q u w R =
      (∫ x, q x * R x ∂μ) - ∫ x, w x * (u x / w x * Real.log (R x)) ∂μ := by rfl

/-- Specializing `generalBregmanScore` to $g(x) = x \log x - x$ and $g'(x) = \log x$ yields
`bregmanScore`. -/
theorem generalBregmanScore_eq_bregmanScore (μ : Measure α) (q u w R : α → ℝ) :
    generalBregmanScore μ bregmanGenerator Real.log q u w R = bregmanScore μ q u w R := by
  simp only [generalBregmanScore_def, bregmanScore_def, legendre_bregmanGenerator]

/-- Evaluating `bregmanScore` at the true density ratio $R^\star_{uq} = u / q$ under almost
everywhere positive densities $q, u, w$ simplifies to
$\int u(x)\,d\mu(x) - \int u(x)\log(u(x)/q(x))\,d\mu(x)$. -/
lemma bregmanScore_trueDensityRatio_eq (μ : Measure α) {q u w : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hw : ∀ᵐ x ∂μ, 0 < w x) :
    bregmanScore μ q u w (trueDensityRatio u q) =
      (∫ x, u x ∂μ) - ∫ x, u x * Real.log (trueDensityRatio u q x) ∂μ := by
  rw [bregmanScore_def]
  congr 1
  · refine integral_congr_ae (hq.mono fun x hqx ↦ ?_)
    exact mul_trueDensityRatio hqx.ne'
  · exact integral_reference_importance_weight μ (fun x ↦ Real.log (trueDensityRatio u q x))
      (hw.mono fun x hwx _ ↦ hwx.ne')

/-- The excess Bregman score $\mathfrak{B}(R) - \mathfrak{B}(R^\star_{uq})$ of a positive model
ratio $R$ equals the $u$-weighted integral of $\psi(\log(R(x)/R^\star_{uq}(x)))$. -/
theorem bregmanScore_sub_trueDensityRatio (μ : Measure α) {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hR : ∀ᵐ x ∂μ, 0 < R x)
    (hInt_qR : Integrable (fun x ↦ q x * R x) μ)
    (hInt_u : Integrable u μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * Real.log (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * Real.log (trueDensityRatio u q x))) μ) :
    bregmanScore μ q u w R - bregmanScore μ q u w (trueDensityRatio u q) =
      ∫ x, u x * expSubOneSub (Real.log (R x / trueDensityRatio u q x)) ∂μ := by
  have hInt_qRstar : Integrable (fun x ↦ q x * trueDensityRatio u q x) μ :=
    hInt_u.congr (hq.mono fun x hqx ↦ (mul_trueDensityRatio hqx.ne').symm)
  have hdiff1 : Integrable (fun x ↦ q x * R x - q x * trueDensityRatio u q x) μ :=
    hInt_qR.sub hInt_qRstar
  have hdiff2 : Integrable
      (fun x ↦ w x * (u x / w x * Real.log (R x)) -
        w x * (u x / w x * Real.log (trueDensityRatio u q x))) μ :=
    hInt_wR.sub hInt_wRstar
  rw [bregmanScore_def, bregmanScore_def, sub_sub_sub_comm,
    ← integral_sub hInt_qR hInt_qRstar, ← integral_sub hInt_wR hInt_wRstar,
    ← integral_sub hdiff1 hdiff2]
  refine integral_congr_ae ?_
  filter_upwards [hq, hu, hw, hR] with x hqx hux hwx hRx
  exact pointwise_bregmanScore_diff hqx hux hwx hRx

/-- For any almost-everywhere positive model ratio $R$ satisfying the integrability conditions, the
true density ratio $R^\star_{uq}$ minimizes `bregmanScore`:
$\mathfrak{B}(R^\star_{uq}) \le \mathfrak{B}(R)$. -/
theorem bregmanScore_trueDensityRatio_le (μ : Measure α) {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hR : ∀ᵐ x ∂μ, 0 < R x)
    (hInt_qR : Integrable (fun x ↦ q x * R x) μ)
    (hInt_u : Integrable u μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * Real.log (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * Real.log (trueDensityRatio u q x))) μ) :
    bregmanScore μ q u w (trueDensityRatio u q) ≤ bregmanScore μ q u w R := by
  rw [← sub_nonneg,
    bregmanScore_sub_trueDensityRatio μ hq hu hw hR hInt_qR hInt_u hInt_wR hInt_wRstar]
  refine integral_nonneg_of_ae (hu.mono fun x hux ↦ ?_)
  exact mul_nonneg hux.le (expSubOneSub_nonneg _)

/-- For any almost-everywhere positive model ratio $R$ satisfying the integrability conditions,
$\mathfrak{B}(R) = \mathfrak{B}(R^\star_{uq})$ holds if and only if $R = R^\star_{uq}$ almost
everywhere with respect to $\mu$. -/
theorem bregmanScore_eq_trueDensityRatio_iff_ae_eq (μ : Measure α) {q u w R : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hR : ∀ᵐ x ∂μ, 0 < R x)
    (hInt_qR : Integrable (fun x ↦ q x * R x) μ)
    (hInt_u : Integrable u μ)
    (hInt_wR : Integrable (fun x ↦ w x * (u x / w x * Real.log (R x))) μ)
    (hInt_wRstar : Integrable (fun x ↦ w x * (u x / w x * Real.log (trueDensityRatio u q x))) μ) :
    bregmanScore μ q u w R = bregmanScore μ q u w (trueDensityRatio u q) ↔
      R =ᵐ[μ] trueDensityRatio u q := by
  have hInt_qRstar : Integrable (fun x ↦ q x * trueDensityRatio u q x) μ :=
    hInt_u.congr (hq.mono fun x hqx ↦ (mul_trueDensityRatio hqx.ne').symm)
  have hInt_diff : Integrable
      (fun x ↦ u x * expSubOneSub (Real.log (R x / trueDensityRatio u q x))) μ := by
    refine ((hInt_qR.sub hInt_qRstar).sub (hInt_wR.sub hInt_wRstar)).congr ?_
    filter_upwards [hq, hu, hw, hR] with x hqx hux hwx hRx
    exact pointwise_bregmanScore_diff hqx hux hwx hRx
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ u x * expSubOneSub (Real.log (R x / trueDensityRatio u q x)) :=
    hu.mono fun x hux ↦ mul_nonneg hux.le (expSubOneSub_nonneg _)
  rw [← sub_eq_zero,
    bregmanScore_sub_trueDensityRatio μ hq hu hw hR hInt_qR hInt_u hInt_wR hInt_wRstar,
    integral_eq_zero_iff_of_nonneg_ae hnonneg hInt_diff]
  constructor
  · intro hzero
    filter_upwards [hzero, hq, hu, hR] with x hx hqx hux hRx
    have hRstar : 0 < trueDensityRatio u q x := trueDensityRatio_pos hux hqx
    have hdiv : 0 < R x / trueDensityRatio u q x := div_pos hRx hRstar
    simp only [Pi.zero_apply, mul_eq_zero, hux.ne', false_or, expSubOneSub_eq_zero_iff] at hx
    have hexp : Real.exp (Real.log (R x / trueDensityRatio u q x)) = Real.exp 0 := by rw [hx]
    rw [Real.exp_log hdiv, Real.exp_zero, div_eq_one_iff_eq hRstar.ne'] at hexp
    exact hexp
  · intro hae
    filter_upwards [hae] with x hx
    simp [hx, expSubOneSub_zero]

end BregmanScore

/-! ### Logarithmic Bregman score and population optimality -/

section LogarithmicBregmanScore

variable {α : Type*}

private lemma pointwise_bregmanLogScore_diff {q u w D : α → ℝ} {x : α}
    (hqx : 0 < q x) (hux : 0 < u x) (hwx : 0 < w x) :
    (q x * Real.exp (D x) - q x * Real.exp (trueLogDensityRatio u q x)) -
        (w x * (u x / w x * D x) - w x * (u x / w x * trueLogDensityRatio u q x)) =
      u x * expSubOneSub (D x - trueLogDensityRatio u q x) := by
  have hqDstar : q x * Real.exp (trueLogDensityRatio u q x) = u x :=
    mul_exp_trueLogDensityRatio hux hqx
  have hqD : q x * Real.exp (D x) = u x * Real.exp (D x - trueLogDensityRatio u q x) := by
    have hqne : q x ≠ 0 := hqx.ne'
    have hune : u x ≠ 0 := hux.ne'
    rw [Real.exp_sub, exp_trueLogDensityRatio hux hqx, trueDensityRatio_apply]
    field_simp
  have hw1 : w x * (u x / w x * D x) = u x * D x := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  have hw2 : w x * (u x / w x * trueLogDensityRatio u q x) =
      u x * trueLogDensityRatio u q x := by
    rw [← mul_assoc, mul_div_cancel₀ (u x) hwx.ne']
  rw [hqDstar, hqD, hw1, hw2, expSubOneSub_apply]
  ring

variable [MeasurableSpace α]

/-- The logarithmic Bregman score for fitting a model log-ratio $D : \alpha \to \mathbb{R}$ to the
true logarithmic density ratio $D^\star_{uq} = \log(u/q)$:
$$\mathfrak{B}(D) = \int q(x) \exp(D(x))\,d\mu(x)
  - \int w(x)\left(\frac{u(x)}{w(x)} D(x)\right)d\mu(x).$$ -/
noncomputable def bregmanLogScore (μ : Measure α) (q u w D : α → ℝ) : ℝ :=
  (∫ x, q x * Real.exp (D x) ∂μ) - ∫ x, w x * (u x / w x * D x) ∂μ

lemma bregmanLogScore_def (μ : Measure α) (q u w D : α → ℝ) :
    bregmanLogScore μ q u w D =
      (∫ x, q x * Real.exp (D x) ∂μ) - ∫ x, w x * (u x / w x * D x) ∂μ := by rfl

/-- Reparameterizing $R(x) = \exp(D(x))$ identifies `bregmanLogScore` with `bregmanScore` applied to
$\exp \circ D$. -/
theorem bregmanLogScore_eq_bregmanScore_exp (μ : Measure α) (q u w D : α → ℝ) :
    bregmanLogScore μ q u w D = bregmanScore μ q u w (fun x ↦ Real.exp (D x)) := by
  simp only [bregmanLogScore_def, bregmanScore_def, Real.log_exp]

/-- Evaluating `bregmanLogScore` at the true logarithmic density ratio $D^\star_{uq} = \log(u/q)$
under almost everywhere positive densities $q, u, w$ simplifies to
$\int u(x)\,d\mu(x) - \int u(x) D^\star_{uq}(x)\,d\mu(x)$. -/
lemma bregmanLogScore_trueLogDensityRatio_eq (μ : Measure α) {q u w : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x) :
    bregmanLogScore μ q u w (trueLogDensityRatio u q) =
      (∫ x, u x ∂μ) - ∫ x, u x * trueLogDensityRatio u q x ∂μ := by
  rw [bregmanLogScore_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hq, hu] with x hqx hux
    exact mul_exp_trueLogDensityRatio hux hqx
  · exact integral_reference_importance_weight μ (trueLogDensityRatio u q)
      (hw.mono fun x hwx _ ↦ hwx.ne')

/-- The excess logarithmic Bregman score $\mathfrak{B}(D) - \mathfrak{B}(D^\star_{uq})$ equals the
$u$-weighted integral of $\psi(D(x) - D^\star_{uq}(x))$. -/
theorem bregmanLogScore_sub_trueLogDensityRatio (μ : Measure α) {q u w D : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hInt_qD : Integrable (fun x ↦ q x * Real.exp (D x)) μ)
    (hInt_u : Integrable u μ)
    (hInt_wD : Integrable (fun x ↦ w x * (u x / w x * D x)) μ)
    (hInt_wDstar : Integrable (fun x ↦ w x * (u x / w x * trueLogDensityRatio u q x)) μ) :
    bregmanLogScore μ q u w D - bregmanLogScore μ q u w (trueLogDensityRatio u q) =
      ∫ x, u x * expSubOneSub (D x - trueLogDensityRatio u q x) ∂μ := by
  have hInt_qDstar : Integrable (fun x ↦ q x * Real.exp (trueLogDensityRatio u q x)) μ := by
    refine hInt_u.congr ?_
    filter_upwards [hq, hu] with x hqx hux
    exact (mul_exp_trueLogDensityRatio hux hqx).symm
  have hdiff1 :
      Integrable (fun x ↦ q x * Real.exp (D x) - q x * Real.exp (trueLogDensityRatio u q x)) μ :=
    hInt_qD.sub hInt_qDstar
  have hdiff2 : Integrable
      (fun x ↦ w x * (u x / w x * D x) - w x * (u x / w x * trueLogDensityRatio u q x)) μ :=
    hInt_wD.sub hInt_wDstar
  rw [bregmanLogScore_def, bregmanLogScore_def, sub_sub_sub_comm,
    ← integral_sub hInt_qD hInt_qDstar, ← integral_sub hInt_wD hInt_wDstar,
    ← integral_sub hdiff1 hdiff2]
  refine integral_congr_ae ?_
  filter_upwards [hq, hu, hw] with x hqx hux hwx
  exact pointwise_bregmanLogScore_diff hqx hux hwx

/-- Population optimality of the true logarithmic density ratio $D^\star_{uq} = \log(u/q)$: for any
candidate $D$ satisfying the integrability conditions under almost-everywhere positive densities
$q, u, w$, $\mathfrak{B}(D^\star_{uq}) \le \mathfrak{B}(D)$. -/
theorem thm1_bregmanLogScore_ge (μ : Measure α) {q u w D : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hInt_qD : Integrable (fun x ↦ q x * Real.exp (D x)) μ)
    (hInt_u : Integrable u μ)
    (hInt_wD : Integrable (fun x ↦ w x * (u x / w x * D x)) μ)
    (hInt_wDstar : Integrable (fun x ↦ w x * (u x / w x * trueLogDensityRatio u q x)) μ) :
    bregmanLogScore μ q u w (trueLogDensityRatio u q) ≤ bregmanLogScore μ q u w D := by
  rw [← sub_nonneg,
    bregmanLogScore_sub_trueLogDensityRatio μ hq hu hw hInt_qD hInt_u hInt_wD hInt_wDstar]
  refine integral_nonneg_of_ae (hu.mono fun x hux ↦ ?_)
  exact mul_nonneg hux.le (expSubOneSub_nonneg _)

/-- Almost-everywhere identifiability of the true logarithmic density ratio $D^\star_{uq}$: under
almost-everywhere positive densities $q, u, w$ and the integrability conditions,
$\mathfrak{B}(D) = \mathfrak{B}(D^\star_{uq})$ if and only if $D = D^\star_{uq}$ almost everywhere
with respect to $\mu$. -/
theorem thm1_bregmanLogScore_eq_iff_ae_eq (μ : Measure α) {q u w D : α → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x) (hu : ∀ᵐ x ∂μ, 0 < u x) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hInt_qD : Integrable (fun x ↦ q x * Real.exp (D x)) μ)
    (hInt_u : Integrable u μ)
    (hInt_wD : Integrable (fun x ↦ w x * (u x / w x * D x)) μ)
    (hInt_wDstar : Integrable (fun x ↦ w x * (u x / w x * trueLogDensityRatio u q x)) μ) :
    bregmanLogScore μ q u w D = bregmanLogScore μ q u w (trueLogDensityRatio u q) ↔
      D =ᵐ[μ] trueLogDensityRatio u q := by
  have hInt_qDstar : Integrable (fun x ↦ q x * Real.exp (trueLogDensityRatio u q x)) μ := by
    refine hInt_u.congr ?_
    filter_upwards [hq, hu] with x hqx hux
    exact (mul_exp_trueLogDensityRatio hux hqx).symm
  have hInt_diff : Integrable
      (fun x ↦ u x * expSubOneSub (D x - trueLogDensityRatio u q x)) μ := by
    refine ((hInt_qD.sub hInt_qDstar).sub (hInt_wD.sub hInt_wDstar)).congr ?_
    filter_upwards [hq, hu, hw] with x hqx hux hwx
    exact pointwise_bregmanLogScore_diff hqx hux hwx
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ u x * expSubOneSub (D x - trueLogDensityRatio u q x) :=
    hu.mono fun x hux ↦ mul_nonneg hux.le (expSubOneSub_nonneg _)
  rw [← sub_eq_zero,
    bregmanLogScore_sub_trueLogDensityRatio μ hq hu hw hInt_qD hInt_u hInt_wD hInt_wDstar,
    integral_eq_zero_iff_of_nonneg_ae hnonneg hInt_diff]
  constructor
  · intro hzero
    filter_upwards [hzero, hu] with x hx hux
    simp only [Pi.zero_apply, mul_eq_zero, hux.ne', false_or, expSubOneSub_eq_zero_iff,
      sub_eq_zero] at hx
    exact hx
  · intro hae
    filter_upwards [hae] with x hx
    simp [hx, expSubOneSub_zero]

end LogarithmicBregmanScore

/-! ### Empirical Bregman objective and REGS particle update loop -/

section EmpiricalObjectiveAndREGS

variable {α : Type*}

/-- The empirical logarithmic Bregman objective evaluated on $n$ particle samples
$X : \mathrm{Fin}\,n \to \alpha$ from the current distribution and $n$ reference samples
$Y : \mathrm{Fin}\,n \to \alpha$ from $w$:
$$\widehat{\mathfrak{B}}(D) = \frac{1}{n} \sum_{i=1}^n
  \left(\exp(D(X_i)) - \frac{u(Y_i)}{w(Y_i)} D(Y_i)\right).$$ -/
noncomputable def empiricalBregmanLogScore {n : ℕ} (u w : α → ℝ) (X Y : Fin n → α)
    (D : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.exp (D (X i)) - u (Y i) / w (Y i) * D (Y i))

lemma empiricalBregmanLogScore_def {n : ℕ} (u w : α → ℝ) (X Y : Fin n → α) :
    empiricalBregmanLogScore u w X Y =
      fun D ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.exp (D (X i)) - u (Y i) / w (Y i) * D (Y i)) := by
  rfl

lemma empiricalBregmanLogScore_apply {n : ℕ} (u w : α → ℝ) (X Y : Fin n → α) (D : α → ℝ) :
    empiricalBregmanLogScore u w X Y D =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.exp (D (X i)) - u (Y i) / w (Y i) * D (Y i)) := by rfl

/-- The derivative of the empirical Bregman score with respect to an additive constant shift
$c \in \mathbb{R}$ on $D$ is
$\frac{1}{n}\sum_{i=1}^n \bigl(\exp(D(X_i) + c) - u(Y_i)/w(Y_i)\bigr)$. -/
theorem hasDerivAt_empiricalBregmanLogScore_const {n : ℕ} (u w : α → ℝ) (X Y : Fin n → α)
    (D : α → ℝ) (c : ℝ) :
    HasDerivAt (fun t ↦ empiricalBregmanLogScore u w X Y (fun x ↦ D x + t))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (Real.exp (D (X i) + c) - u (Y i) / w (Y i))) c := by
  unfold empiricalBregmanLogScore
  refine HasDerivAt.const_mul (n : ℝ)⁻¹ ?_
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hexp : HasDerivAt (fun t ↦ Real.exp (D (X i) + t)) (Real.exp (D (X i) + c)) c := by
    simpa using ((hasDerivAt_id c).const_add (D (X i))).exp
  have hlin : HasDerivAt (fun t ↦ u (Y i) / w (Y i) * (D (Y i) + t)) (u (Y i) / w (Y i)) c := by
    simpa using ((hasDerivAt_id c).const_add (D (Y i))).const_mul (u (Y i) / w (Y i))
  exact hexp.sub hlin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-iteration REGS particle ensemble update applying the forward Euler step with step size
$s$ and estimated velocity field $v$ to each of the $n$ particles. -/
def regsUpdateParticles {n : ℕ} (s : ℝ) (v : E → E) (X : Fin n → E) : Fin n → E :=
  fun i ↦ eulerStep s v (X i)

lemma regsUpdateParticles_def {n : ℕ} (s : ℝ) (v : E → E) :
    regsUpdateParticles (n := n) s v = fun X i ↦ eulerStep s v (X i) := by rfl

lemma regsUpdateParticles_apply {n : ℕ} (s : ℝ) (v : E → E) (X : Fin n → E) (i : Fin n) :
    regsUpdateParticles s v X i = eulerStep s v (X i) := by rfl

/-- Multi-step $K$-iteration REGS particle evolution loop driven by a sequence of velocity fields
`vSeq : ℕ → E → E` and step size `s : ℝ`. -/
def regsRun {n : ℕ} (s : ℝ) (vSeq : ℕ → E → E) : ℕ → (Fin n → E) → (Fin n → E)
  | 0, X₀ => X₀
  | k + 1, X₀ => regsUpdateParticles s (vSeq k) (regsRun s vSeq k X₀)

@[simp, grind =]
lemma regsRun_zero {n : ℕ} (s : ℝ) (vSeq : ℕ → E → E) (X₀ : Fin n → E) :
    regsRun s vSeq 0 X₀ = X₀ := by rfl

@[simp, grind =]
lemma regsRun_succ {n : ℕ} (s : ℝ) (vSeq : ℕ → E → E) (k : ℕ) (X₀ : Fin n → E) :
    regsRun s vSeq (k + 1) X₀ = regsUpdateParticles s (vSeq k) (regsRun s vSeq k X₀) := by rfl

lemma regsRun_one {n : ℕ} (s : ℝ) (vSeq : ℕ → E → E) (X₀ : Fin n → E) :
    regsRun s vSeq 1 X₀ = regsUpdateParticles s (vSeq 0) X₀ := by rfl

/-- If every velocity field in the sequence vanishes on the initial particle configuration
$X_0$ up to step $K$, the $K$-step REGS evolution leaves $X_0$ stationary. -/
theorem regsRun_eq_self_of_velocity_eq_zero {n : ℕ} (s : ℝ) (vSeq : ℕ → E → E) (K : ℕ)
    (X₀ : Fin n → E) (hv : ∀ k < K, ∀ i, vSeq k (X₀ i) = 0) :
    regsRun s vSeq K X₀ = X₀ := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have hprev : regsRun s vSeq k X₀ = X₀ :=
      ih fun j hj i ↦ hv j (Nat.lt_succ_of_lt hj) i
    rw [regsRun_succ, hprev]
    ext i
    simp [regsUpdateParticles, eulerStep, hv k (Nat.lt_succ_self k) i]

end EmpiricalObjectiveAndREGS

section REGSVelocityBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normalizing-constant invariance of a single REGS particle ensemble update driven by
`logRatioVelocity`: rescaling the unnormalized target density $u$ by $Z^{-1}$ ($Z > 0$) leaves
the particle update `regsUpdateParticles` unchanged. -/
theorem regsUpdateParticles_logRatioVelocity_smul_eq {n : ℕ} (s : ℝ) {u q : E → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) (X : Fin n → E) :
    regsUpdateParticles s (logRatioVelocity (fun y ↦ Z⁻¹ * u y) q) X =
      regsUpdateParticles s (logRatioVelocity u q) X := by
  ext i
  rw [regsUpdateParticles_apply, regsUpdateParticles_apply,
    eulerStep_logRatioVelocity_smul_eq s hZ hu hq (X i)]

/-- Normalizing-constant invariance of the $K$-step REGS particle evolution driven by
`logRatioVelocity` along any sequence of positive densities $q_k$: replacing $u$ by
$Z^{-1} u$ ($Z > 0$) leaves every iterate unchanged. -/
theorem regsRun_logRatioVelocity_smul_eq {n : ℕ} (s : ℝ) {u : E → ℝ} {q : ℕ → E → ℝ}
    {Z : ℝ} (hZ : 0 < Z) (hu : ∀ y, 0 < u y) (K : ℕ)
    (hq : ∀ k < K, ∀ y, 0 < q k y) (X₀ : Fin n → E) :
    regsRun s (fun k ↦ logRatioVelocity (fun y ↦ Z⁻¹ * u y) (q k)) K X₀ =
      regsRun s (fun k ↦ logRatioVelocity u (q k)) K X₀ := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have hprev :
        regsRun s (fun j ↦ logRatioVelocity (fun y ↦ Z⁻¹ * u y) (q j)) k X₀ =
          regsRun s (fun j ↦ logRatioVelocity u (q j)) k X₀ :=
      ih fun j hj y ↦ hq j (Nat.lt_succ_of_lt hj) y
    rw [regsRun_succ, regsRun_succ, hprev]
    exact regsUpdateParticles_logRatioVelocity_smul_eq s hZ hu (hq k (Nat.lt_succ_self k)) _

/-- Stationarity of the $K$-step REGS particle evolution when the particle density equals
the normalized target $q = Z^{-1} u$ with $Z > 0$ and $u > 0$ everywhere. -/
theorem regsRun_logRatioVelocity_self_smul {n : ℕ} (s : ℝ) {u : E → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (hu : ∀ y, 0 < u y) (K : ℕ) (X₀ : Fin n → E) :
    regsRun s (fun _ ↦ logRatioVelocity u (fun y ↦ Z⁻¹ * u y)) K X₀ = X₀ :=
  regsRun_eq_self_of_velocity_eq_zero s _ K X₀
    fun _ _ i ↦ logRatioVelocity_self_smul_eq_zero hZ hu (X₀ i)

end REGSVelocityBridge

end Papers.arxiv_2110_02787
