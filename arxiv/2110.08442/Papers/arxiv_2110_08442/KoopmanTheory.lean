module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Snyder and Zhuoyuan Song,
   "Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
   arXiv:2110.08442v1 (2021-10-15), https://arxiv.org/abs/2110.08442v1.
   Original paper copyright (c) 2021 Gregory Snyder and Zhuoyuan Song, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Koopman Operator Theory: Flows, Eigenfunctions, and Hilbert-Space Mode Decomposition

Formalization of Section II and Section II-A (Equations (1)–(10)) of Gregory Snyder and
Zhuoyuan Song, *"Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode
Decomposition"*, `arXiv:2110.08442v1` (`2021-10-15`).

The module connects continuous- and discrete-time dynamical systems, Koopman composition operators
(`PaperLib.Dynamics.Semigroup.Koopman`), discrete Koopman eigenfunctions, and Hilbert-space
Koopman mode decomposition via `HilbertBasis`:

1. **Discrete-time flow sampling and trajectory evolution** (Eqs. (1)–(6)):
   - `sampledOrbit` samples a semiflow $\Phi : \mathbb{R} \to X \to X$ at times $k \Delta t$ and
     matches discrete iteration $(\Phi_{\Delta t})^{[k]}(x_0)$ (`sampledOrbit_succ`,
     `sampledOrbit_eq_iterate`).
   - Along any discrete orbit $x_{k+1} = f(x_k)$, the discrete Koopman operator advances
     observables by one step (`discreteKoopmanOp_apply_orbit`) and by $k$ steps via iteration
     (`discreteKoopmanOp_iterate_apply_orbit`).
   - Along a continuous-time ODE trajectory $\dot{x}(t) = F(x(t))$, a differentiable observable
     evolves via the chain-rule Lie derivative (`hasDerivAt_comp_ode`), and along a semiflow with
     infinitesimal generator $L$ via `hasDerivWithinAt_koopmanOrbit_of_generator`.
   - `koopmanOp_stationary_ne_comp_vectorField` clarifies the notation in Eq. (3) by showing that
     for the stationary vector field $F = 0$ (whose flow is $\Phi_t = \mathrm{id}$), the flow
     composition $K_t g(x) = g(\Phi_t(x))$ disagrees with $g(F(x))$ on $g = \mathrm{id}$ at $x = 1$.
2. **Discrete Koopman eigenfunctions** (Eq. (7)):
   - `IsDiscreteKoopmanEigenfun` defines the pointwise discrete Koopman eigenfunction relation
     $U_f \varphi = \lambda \varphi$.
   - Algebraic closure under zero, scalar multiplication, addition for a common eigenvalue,
     pointwise multiplication ($\lambda_1 \lambda_2$), and natural powers ($\lambda^m$).
   - Iterated Koopman action (`IsDiscreteKoopmanEigenfun.iterate_apply`), discrete orbit evolution
     (`IsDiscreteKoopmanEigenfun.apply_orbit`), and the exponential bridge from continuous-time
     generator eigenfunctions (`isDiscreteKoopmanEigenfun_of_isKoopmanGenEigenfunction`).
3. **Hilbert-space Koopman mode decomposition and projection** (Eqs. (8)–(10)):
   - Given a `HilbertBasis ι 𝕜 H` of Koopman eigenfunctions of a continuous linear operator
     $K : H \to_L H$ with eigenvalues $\lambda_j$, `koopmanMode` defines the mode coefficients
     $v_j(i) = \langle \varphi_j, g_i \rangle$.
   - Exact unconditional Hilbert-space expansion (`hasSum_koopmanMode_smul`,
     `tsum_koopmanMode_smul`), Koopman operator action (`hasSum_koopmanOp_mode_decomp`,
     `koopmanOp_eq_tsum_mode_decomp`), and iterated action
     (`hasSum_koopmanOp_pow_mode_decomp`, `koopmanOp_pow_eq_tsum_mode_decomp`).
   - Finite-sum pointwise mode decomposition (`discreteKoopmanOp_sum_eigenfun`,
     `sum_eigenfun_iterate`).

## Main declarations

- `Papers.arxiv_2110_08442.sampledOrbit`, `Papers.arxiv_2110_08442.sampledOrbit_succ`,
  `Papers.arxiv_2110_08442.sampledOrbit_eq_iterate`,
  `Papers.arxiv_2110_08442.discreteKoopmanOp_apply_orbit`,
  `Papers.arxiv_2110_08442.discreteKoopmanOp_iterate_apply_orbit`,
  `Papers.arxiv_2110_08442.koopmanOp_sampledOrbit_eq_iterate`,
  `Papers.arxiv_2110_08442.hasDerivAt_comp_ode`,
  `Papers.arxiv_2110_08442.hasDerivWithinAt_koopmanOrbit_of_generator`,
  `Papers.arxiv_2110_08442.koopmanOp_stationary_ne_comp_vectorField`.
- `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_zero`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_const`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.smul`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.add`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.mul`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.pow`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.iterate_apply`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.apply_orbit`,
  `Papers.arxiv_2110_08442.IsDiscreteKoopmanEigenfun.linearMap_apply`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_of_isKoopmanGenEigenfunction`.
- `Papers.arxiv_2110_08442.koopmanMode`,
  `Papers.arxiv_2110_08442.hasSum_koopmanMode_smul`,
  `Papers.arxiv_2110_08442.tsum_koopmanMode_smul`,
  `Papers.arxiv_2110_08442.hasSum_koopmanOp_mode_decomp`,
  `Papers.arxiv_2110_08442.koopmanOp_eq_tsum_mode_decomp`,
  `Papers.arxiv_2110_08442.hasSum_koopmanOp_pow_mode_decomp`,
  `Papers.arxiv_2110_08442.koopmanOp_pow_eq_tsum_mode_decomp`,
  `Papers.arxiv_2110_08442.discreteKoopmanOp_sum_eigenfun`,
  `Papers.arxiv_2110_08442.sum_eigenfun_iterate`.

## Source correspondence

Corresponds to Section II and Section II-A of `arXiv:2110.08442v1`:
- Eq. (1): `hasDerivAt_comp_ode`.
- Eq. (2): `sampledOrbit`, `sampledOrbit_succ`, `sampledOrbit_eq_iterate`.
- Eq. (3): `koopmanOp_stationary_ne_comp_vectorField`.
- Eqs. (4) and (6): `discreteKoopmanOp_apply_orbit`,
  `discreteKoopmanOp_iterate_apply_orbit`.
- Eq. (5): `hasDerivWithinAt_koopmanOrbit_of_generator`.
- Eq. (7): `IsDiscreteKoopmanEigenfun`, algebraic closure lemmas,
  `IsDiscreteKoopmanEigenfun.iterate_apply`, `IsDiscreteKoopmanEigenfun.apply_orbit`,
  `isDiscreteKoopmanEigenfun_of_isKoopmanGenEigenfunction`.
- Eq. (8): `hasSum_koopmanMode_smul`, `tsum_koopmanMode_smul`.
- Eq. (9): `koopmanMode`.
- Eq. (10): `hasSum_koopmanOp_mode_decomp`, `koopmanOp_eq_tsum_mode_decomp`,
  `hasSum_koopmanOp_pow_mode_decomp`, `koopmanOp_pow_eq_tsum_mode_decomp`,
  `discreteKoopmanOp_sum_eigenfun`, `sum_eigenfun_iterate`.
-/

public section

namespace Papers.arxiv_2110_08442

open Dynamics.Semigroup

/-! ### 1. Discrete-time flow sampling and trajectory evolution -/

section FlowSampling

variable {X F : Type*}

/-- Discrete-time sampling of a continuous semiflow $\Phi : \mathbb{R} \to X \to X$ at uniform
step size $\Delta t$ starting from $x_0$: `sampledOrbit Φ Δt x₀ k = Φ (k * Δt) x₀`. -/
@[expose, nolint defsWithUnderscore]
def sampledOrbit (Φ : ℝ → X → X) (Δt : ℝ) (x₀ : X) (k : ℕ) : X :=
  Φ ((k : ℝ) * Δt) x₀

lemma sampledOrbit_def (Φ : ℝ → X → X) (Δt : ℝ) (x₀ : X) (k : ℕ) :
    sampledOrbit Φ Δt x₀ k = Φ ((k : ℝ) * Δt) x₀ := rfl

@[simp, grind =]
lemma sampledOrbit_zero_apply (Φ : ℝ → X → X) (Δt : ℝ) (x₀ : X) :
    sampledOrbit Φ Δt x₀ 0 = Φ 0 x₀ := by
  simp [sampledOrbit_def]

lemma sampledOrbit_zero {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) (Δt : ℝ) (x₀ : X) :
    sampledOrbit Φ Δt x₀ 0 = x₀ := by
  rw [sampledOrbit_zero_apply, hΦ.map_zero]

/-- One-step discrete evolution of a uniformly sampled semiflow orbit:
$x_{k+1} = \Phi_{\Delta t}(x_k)$ for $\Delta t \ge 0$. -/
theorem sampledOrbit_succ {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (x₀ : X) (k : ℕ) :
    sampledOrbit Φ Δt x₀ (k + 1) = Φ Δt (sampledOrbit Φ Δt x₀ k) := by
  simp only [sampledOrbit_def, Nat.cast_succ, add_mul, one_mul]
  rw [add_comm, hΦ.map_add hΔt (mul_nonneg (Nat.cast_nonneg k) hΔt)]

/-- Uniformly sampling a semiflow at times $k \Delta t$ agrees with $k$-fold discrete iteration
of the time-$\Delta t$ flow map $\Phi_{\Delta t}$ whenever $\Delta t \ge 0$. -/
theorem sampledOrbit_eq_iterate {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (x₀ : X) (k : ℕ) :
    sampledOrbit Φ Δt x₀ k = (Φ Δt)^[k] x₀ :=
  hΦ.iterate_eq k hΔt x₀

/-- Along a discrete-time orbit satisfying $x_{k+1} = f(x_k)$, the discrete Koopman operator
advances any observable $g : X \to F$ by one step: $(U_f g)(x_k) = g(x_{k+1})$. -/
theorem discreteKoopmanOp_apply_orbit {f : X → X} {x : ℕ → X}
    (hx : ∀ k, x (k + 1) = f (x k)) (g : X → F) (k : ℕ) :
    discreteKoopmanOp f g (x k) = g (x (k + 1)) := by
  rw [discreteKoopmanOp_apply, hx k]

/-- Along a discrete-time orbit satisfying $x_{k+1} = f(x_k)$, the $k$-th iterate of the
discrete Koopman operator evaluates an observable at step $k$: $(U_f^{[k]} g)(x_0) = g(x_k)$. -/
theorem discreteKoopmanOp_iterate_apply_orbit {f : X → X} {x : ℕ → X}
    (hx : ∀ k, x (k + 1) = f (x k)) (g : X → F) (k : ℕ) :
    ((discreteKoopmanOp f)^[k] g) (x 0) = g (x k) := by
  rw [discreteKoopmanOp_iterate, discreteKoopmanOp_apply]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hx k]

/-- Along a uniformly sampled semiflow orbit, the $k$-th iterate of the discrete Koopman operator
for $\Phi_{\Delta t}$ agrees with the continuous Koopman operator at time $k \Delta t$. -/
theorem koopmanOp_sampledOrbit_eq_iterate {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (g : X → F) (x₀ : X) (k : ℕ) :
    g (sampledOrbit Φ Δt x₀ k) = ((discreteKoopmanOp (Φ Δt))^[k] g) x₀ := by
  rw [sampledOrbit_eq_iterate hΦ hΔt x₀ k, discreteKoopmanOp_iterate, discreteKoopmanOp_apply]

end FlowSampling

section ContinuousEvolution

/-- Chain-rule Lie derivative along an autonomous ODE trajectory: if $\dot{x}(t) = F(x(t))$ and
$g$ is Fréchet differentiable at $x(t)$, then $\frac{d}{dt}(g \circ x)(t) = Dg(x(t))(F(x(t)))$. -/
theorem hasDerivAt_comp_ode {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {F : E → E} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (F (x t)) t) {g : E → F'} (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivAt (g ∘ x) (fderiv ℝ g (x t) (F (x t))) t :=
  hg.hasFDerivAt.comp_hasDerivAt t hx

/-- Continuous-time Koopman evolution equation along a semiflow: if an observable $g$ has
infinitesimal Koopman generator $L$, then along every forward orbit $s \mapsto g(\Phi_s(x))$ the
right derivative at any $t \ge 0$ equals $L(\Phi_t(x)) = (K_\Phi^t L)(x)$. -/
theorem hasDerivWithinAt_koopmanOrbit_of_generator {X F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) {g L : X → F'}
    (hgen : HasKoopmanGenerator Φ g L) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ koopmanOp Φ s g x) (koopmanOp Φ t L x) (Set.Ici t) t :=
  hΦ.hasDerivWithinAt_of_hasKoopmanGenerator hgen x ht

/-- Notation clarification for continuous-time Koopman composition vs. vector-field composition:
for the stationary ODE $\dot{x} = F(x) = 0$ on $\mathbb{R}$, the induced semiflow is
$\Phi_t = \mathrm{id}$, so the Koopman operator $K_\Phi^t g(x) = g(\Phi_t(x))$ satisfies
$(K_\Phi^t \mathrm{id})(1) = 1 \ne 0 = \mathrm{id}(F(1))$. -/
theorem koopmanOp_stationary_ne_comp_vectorField (t : ℝ) :
    let Φ : ℝ → ℝ → ℝ := fun _ x ↦ x
    let F : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := id
    IsSemiflow Φ ∧ koopmanOp Φ t g 1 ≠ g (F 1) := by
  refine ⟨isSemiflow_id, ?_⟩
  simp

end ContinuousEvolution

/-! ### 2. Discrete Koopman eigenfunctions -/

section DiscreteEigenfunctions

variable {𝕜 X : Type*}

/-- A scalar observable $\varphi : X \to \mathbb{K}$ is a discrete Koopman eigenfunction of a
map $f : X \to X$ with eigenvalue $\lambda \in \mathbb{K}$ if
$(U_f \varphi)(x) = \lambda \varphi(x)$ for every $x \in X$. -/
@[expose, nolint defsWithUnderscore]
def IsDiscreteKoopmanEigenfun [CommSemiring 𝕜] (f : X → X) (φ : X → 𝕜) (lam : 𝕜) : Prop :=
  ∀ x : X, discreteKoopmanOp f φ x = lam * φ x

lemma isDiscreteKoopmanEigenfun_def [CommSemiring 𝕜] (f : X → X) (φ : X → 𝕜) (lam : 𝕜) :
    IsDiscreteKoopmanEigenfun f φ lam = ∀ x : X, discreteKoopmanOp f φ x = lam * φ x := rfl

@[simp, grind =]
lemma isDiscreteKoopmanEigenfun_iff [CommSemiring 𝕜] {f : X → X} {φ : X → 𝕜} {lam : 𝕜} :
    IsDiscreteKoopmanEigenfun f φ lam ↔ ∀ x : X, φ (f x) = lam * φ x := Iff.rfl

section EigenfunAlgebra

variable [CommSemiring 𝕜] {f : X → X} {φ ψ : X → 𝕜} {lam lam₁ lam₂ : 𝕜}

/-- The zero observable satisfies the discrete Koopman eigenfunction relation for any scalar. -/
theorem isDiscreteKoopmanEigenfun_zero (f : X → X) (lam : 𝕜) :
    IsDiscreteKoopmanEigenfun f (0 : X → 𝕜) lam := by
  intro x
  simp

/-- Any constant observable is a discrete Koopman eigenfunction with eigenvalue $1$. -/
theorem isDiscreteKoopmanEigenfun_const (f : X → X) (c : 𝕜) :
    IsDiscreteKoopmanEigenfun f (fun _ ↦ c) 1 := by
  intro x
  simp

/-- Scalar multiples of a discrete Koopman eigenfunction remain eigenfunctions with the same
eigenvalue. -/
theorem IsDiscreteKoopmanEigenfun.smul (hφ : IsDiscreteKoopmanEigenfun f φ lam) (c : 𝕜) :
    IsDiscreteKoopmanEigenfun f (c • φ) lam := by
  intro x
  simp only [discreteKoopmanOp_apply, Pi.smul_apply, smul_eq_mul]
  rw [isDiscreteKoopmanEigenfun_iff.mp hφ x]
  ring

/-- The sum of two discrete Koopman eigenfunctions with a common eigenvalue $\lambda$ is an
eigenfunction with eigenvalue $\lambda$. -/
theorem IsDiscreteKoopmanEigenfun.add (hφ : IsDiscreteKoopmanEigenfun f φ lam)
    (hψ : IsDiscreteKoopmanEigenfun f ψ lam) :
    IsDiscreteKoopmanEigenfun f (φ + ψ) lam := by
  intro x
  simp only [discreteKoopmanOp_apply, Pi.add_apply, mul_add]
  rw [isDiscreteKoopmanEigenfun_iff.mp hφ x, isDiscreteKoopmanEigenfun_iff.mp hψ x]

/-- The pointwise product of discrete Koopman eigenfunctions with eigenvalues $\lambda_1$ and
$\lambda_2$ is a discrete Koopman eigenfunction with eigenvalue $\lambda_1 \lambda_2$. -/
theorem IsDiscreteKoopmanEigenfun.mul (hφ : IsDiscreteKoopmanEigenfun f φ lam₁)
    (hψ : IsDiscreteKoopmanEigenfun f ψ lam₂) :
    IsDiscreteKoopmanEigenfun f (φ * ψ) (lam₁ * lam₂) := by
  intro x
  simp only [discreteKoopmanOp_apply, Pi.mul_apply]
  rw [isDiscreteKoopmanEigenfun_iff.mp hφ x, isDiscreteKoopmanEigenfun_iff.mp hψ x]
  ring

/-- The $m$-th pointwise power of a discrete Koopman eigenfunction with eigenvalue $\lambda$ is
a discrete Koopman eigenfunction with eigenvalue $\lambda^m$. -/
theorem IsDiscreteKoopmanEigenfun.pow (hφ : IsDiscreteKoopmanEigenfun f φ lam) (m : ℕ) :
    IsDiscreteKoopmanEigenfun f (φ ^ m) (lam ^ m) := by
  induction m with
  | zero =>
    intro x
    simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hφ

/-- Iterated action of the discrete Koopman operator on an eigenfunction:
$(U_f^{[k]} \varphi)(x) = \lambda^k \varphi(x)$. -/
theorem IsDiscreteKoopmanEigenfun.iterate_apply (hφ : IsDiscreteKoopmanEigenfun f φ lam)
    (k : ℕ) (x : X) :
    ((discreteKoopmanOp f)^[k] φ) x = lam ^ k * φ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', discreteKoopmanOp_apply, ih (f x),
      show φ (f x) = lam * φ x from hφ x, pow_succ, mul_assoc]

/-- Evaluation of a discrete Koopman eigenfunction along any orbit $x_{k+1} = f(x_k)$:
$\varphi(x_k) = \lambda^k \varphi(x_0)$. -/
theorem IsDiscreteKoopmanEigenfun.apply_orbit (hφ : IsDiscreteKoopmanEigenfun f φ lam)
    {x : ℕ → X} (hx : ∀ j, x (j + 1) = f (x j)) (k : ℕ) :
    φ (x k) = lam ^ k * φ (x 0) := by
  rw [← discreteKoopmanOp_iterate_apply_orbit hx φ k, hφ.iterate_apply k (x 0)]

/-- Bundled linear-map form of the discrete Koopman eigenfunction equation. -/
theorem IsDiscreteKoopmanEigenfun.linearMap_apply (hφ : IsDiscreteKoopmanEigenfun f φ lam) :
    discreteKoopmanLinearMap 𝕜 f φ = lam • φ := by
  ext x
  exact hφ x

end EigenfunAlgebra

/-- Bridge from continuous-time generator eigenfunctions to discrete-time Koopman eigenfunctions:
if $\varphi : X \to \mathbb{K}$ has continuous forward Koopman orbits along a semiflow $\Phi$ and
is a generator eigenfunction with eigenvalue $c$, then for every $\Delta t \ge 0$, $\varphi$ is a
discrete Koopman eigenfunction of $\Phi_{\Delta t}$ with eigenvalue $\exp(\Delta t \cdot c)$. -/
theorem isDiscreteKoopmanEigenfun_of_isKoopmanGenEigenfunction [RCLike 𝕜] {Φ : ℝ → X → X}
    (hΦ : IsSemiflow Φ) {φ : X → 𝕜} {c : 𝕜} (hcont : HasContinuousKoopmanOrbit Φ φ)
    (hgen : IsKoopmanGenEigenfunction Φ φ c) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsDiscreteKoopmanEigenfun (Φ Δt) φ (NormedSpace.exp (Δt • c)) :=
  fun x ↦ hΦ.apply_eq_exp_smul_of_isKoopmanGenEigenfunction hcont hgen hΔt x

end DiscreteEigenfunctions

/-! ### 3. Hilbert-space Koopman mode decomposition and projection -/

section HilbertModeDecomposition

open scoped InnerProductSpace

variable {𝕜 H ι ι_obs : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The $j$-th Koopman mode vector of a vector-valued observable $g : \iota_{\mathrm{obs}} \to H$
relative to a Hilbert basis $\varphi : \mathrm{HilbertBasis}\,\iota\,\mathbb{K}\,H$ of Koopman
eigenfunctions, defined componentwise by orthogonal projection
$(v_j)_i = \langle \varphi_j, g_i \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def koopmanMode (φ : HilbertBasis ι 𝕜 H) (g : ι_obs → H) (j : ι)
    (i : ι_obs) : 𝕜 :=
  ⟪φ j, g i⟫_𝕜

lemma koopmanMode_def (φ : HilbertBasis ι 𝕜 H) (g : ι_obs → H) (j : ι) (i : ι_obs) :
    koopmanMode φ g j i = ⟪φ j, g i⟫_𝕜 := rfl

@[simp, grind =]
lemma koopmanMode_eq_repr (φ : HilbertBasis ι 𝕜 H) (g : ι_obs → H) (j : ι) (i : ι_obs) :
    koopmanMode φ g j i = φ.repr (g i) j :=
  (φ.repr_apply_apply (g i) j).symm

/-- Exact unconditional Hilbert-space Koopman mode expansion: every observable component $g_i$
is the unconditional sum $\sum_j (v_j)_i \varphi_j$. -/
theorem hasSum_koopmanMode_smul (φ : HilbertBasis ι 𝕜 H) (g : ι_obs → H) (i : ι_obs) :
    HasSum (fun j ↦ koopmanMode φ g j i • φ j) (g i) := by
  simpa only [koopmanMode_eq_repr] using φ.hasSum_repr (g i)

/-- Exact Hilbert-space Koopman mode reconstruction identity
$g_i = \sum'_j (v_j)_i \varphi_j$. -/
theorem tsum_koopmanMode_smul (φ : HilbertBasis ι 𝕜 H) (g : ι_obs → H) (i : ι_obs) :
    (∑' j, koopmanMode φ g j i • φ j) = g i :=
  (hasSum_koopmanMode_smul φ g i).tsum_eq

/-- Exact unconditional convergence of the Koopman mode decomposition under a continuous linear
Koopman operator $K : H \to_L H$ diagonalized by $\varphi$ with eigenvalues $\lambda_j$:
$K(g_i) = \sum_j (\lambda_j (v_j)_i) \varphi_j$. -/
theorem hasSum_koopmanOp_mode_decomp (φ : HilbertBasis ι 𝕜 H) (K : H →L[𝕜] H) (lam : ι → 𝕜)
    (hK : ∀ j, K (φ j) = lam j • φ j) (g : ι_obs → H) (i : ι_obs) :
    HasSum (fun j ↦ (lam j * koopmanMode φ g j i) • φ j) (K (g i)) := by
  have hmap := K.hasSum (hasSum_koopmanMode_smul φ g i)
  refine hmap.congr_fun fun j ↦ ?_
  rw [map_smul, hK j, smul_smul, mul_comm]

/-- Exact Koopman mode decomposition identity for the action of $K$:
$K(g_i) = \sum'_j (\lambda_j (v_j)_i) \varphi_j$. -/
theorem koopmanOp_eq_tsum_mode_decomp (φ : HilbertBasis ι 𝕜 H) (K : H →L[𝕜] H) (lam : ι → 𝕜)
    (hK : ∀ j, K (φ j) = lam j • φ j) (g : ι_obs → H) (i : ι_obs) :
    K (g i) = ∑' j, (lam j * koopmanMode φ g j i) • φ j :=
  (hasSum_koopmanOp_mode_decomp φ K lam hK g i).tsum_eq.symm

private lemma koopmanOp_pow_eigenbasis (K : H →L[𝕜] H) {v : H} {lam : 𝕜}
    (hK : K v = lam • v) (k : ℕ) : (K ^ k) v = lam ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul, hK,
      smul_smul, pow_succ, mul_comm]

/-- Exact unconditional convergence of the $k$-step iterated Koopman mode decomposition:
$K^k(g_i) = \sum_j (\lambda_j^k (v_j)_i) \varphi_j$. -/
theorem hasSum_koopmanOp_pow_mode_decomp (φ : HilbertBasis ι 𝕜 H) (K : H →L[𝕜] H) (lam : ι → 𝕜)
    (hK : ∀ j, K (φ j) = lam j • φ j) (g : ι_obs → H) (k : ℕ) (i : ι_obs) :
    HasSum (fun j ↦ (lam j ^ k * koopmanMode φ g j i) • φ j) ((K ^ k) (g i)) :=
  hasSum_koopmanOp_mode_decomp φ (K ^ k) (fun j ↦ lam j ^ k)
    (fun j ↦ koopmanOp_pow_eigenbasis K (hK j) k) g i

/-- Exact $k$-step iterated Koopman mode decomposition identity:
$K^k(g_i) = \sum'_j (\lambda_j^k (v_j)_i) \varphi_j$. -/
theorem koopmanOp_pow_eq_tsum_mode_decomp (φ : HilbertBasis ι 𝕜 H) (K : H →L[𝕜] H) (lam : ι → 𝕜)
    (hK : ∀ j, K (φ j) = lam j • φ j) (g : ι_obs → H) (k : ℕ) (i : ι_obs) :
    (K ^ k) (g i) = ∑' j, (lam j ^ k * koopmanMode φ g j i) • φ j :=
  (hasSum_koopmanOp_pow_mode_decomp φ K lam hK g k i).tsum_eq.symm

end HilbertModeDecomposition

section FinitePointwiseModeDecomposition

variable {𝕜 X ι p : Type*} [CommSemiring 𝕜] [Fintype ι]

/-- Finite-sum pointwise Koopman mode decomposition: if a vector-valued observable
$g : X \to (p \to \mathbb{K})$ admits a finite expansion $g(x) = \sum_j \varphi_j(x) v_j$ in
discrete Koopman eigenfunctions $\varphi_j$ with eigenvalues $\lambda_j$, then
$(U_f g)(x) = \sum_j (\lambda_j \varphi_j(x)) v_j$. -/
theorem discreteKoopmanOp_sum_eigenfun {f : X → X} {g : X → (p → 𝕜)} {φ : ι → X → 𝕜}
    {lam : ι → 𝕜} {v : ι → (p → 𝕜)}
    (hφ : ∀ j, IsDiscreteKoopmanEigenfun f (φ j) (lam j))
    (hg : ∀ x, g x = ∑ j : ι, φ j x • v j) (x : X) :
    discreteKoopmanOp f g x = ∑ j : ι, (lam j * φ j x) • v j := by
  rw [discreteKoopmanOp_apply, hg (f x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [isDiscreteKoopmanEigenfun_iff.mp (hφ j) x]

/-- Iterated finite-sum pointwise Koopman mode decomposition: along $k$-fold iteration of $f$,
$g(f^{[k]}(x)) = \sum_j (\lambda_j^k \varphi_j(x)) v_j$. -/
theorem sum_eigenfun_iterate {f : X → X} {g : X → (p → 𝕜)} {φ : ι → X → 𝕜}
    {lam : ι → 𝕜} {v : ι → (p → 𝕜)}
    (hφ : ∀ j, IsDiscreteKoopmanEigenfun f (φ j) (lam j))
    (hg : ∀ x, g x = ∑ j : ι, φ j x • v j) (k : ℕ) (x : X) :
    g (f^[k] x) = ∑ j : ι, (lam j ^ k * φ j x) • v j := by
  rw [hg (f^[k] x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiter : φ j (f^[k] x) = lam j ^ k * φ j x := by
    simpa only [discreteKoopmanOp_iterate, discreteKoopmanOp_apply] using
      (hφ j).iterate_apply k x
  rw [hiter]

end FinitePointwiseModeDecomposition

end Papers.arxiv_2110_08442
