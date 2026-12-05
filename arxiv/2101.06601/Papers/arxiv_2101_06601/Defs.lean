module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Creedon, Bernard Deconinck, Olga
   Trichtchenko, "High-Frequency Instabilities of the Kawahara Equation: A Perturbative
   Approach", arXiv:2101.06601, https://arxiv.org/abs/2101.06601. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kawahara Equation, Small-Amplitude Stokes Waves, and the Bloch-Floquet Spectrum

This module formalizes Sections 1, 2, and 3.1 of Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Section 1 (Introduction)**: The Kawahara equation (1.1), its laboratory-frame linear
   dispersion relation $\omega(k) = \alpha k^3 - \beta k^5$ (1.2), and Hamiltonian density
   and functional $\mathcal{H}$ (1.4).
2. **Section 2 (Small-Amplitude Stokes Waves)**: Moving to a traveling frame (2.1), steady-state
   integration (2.2), Galilean shift eliminating the constant of integration (2.3), nondimensional
   $2\pi$-periodic scaling (2.4), Fourier coefficient normalization (2.5), the nonresonance
   condition $\beta \neq 1/(1 + N^2)$ for integers $N > 1$ (2.12) versus Wilton-ripple resonant
   modes, the traveling-frame dispersion relation $\Omega(k) = -c_0 k + k^3 - \beta k^5$ (2.14)
   and group velocity $c_g(k) = \Omega'(k)$, and the third-order Poincaré-Lindstedt Stokes wave
   expansion $u_1, u_2, u_3, c_0, c_2$ (2.9)–(2.13b) together with proofs that they satisfy the
   order-by-order profile differential equations and parity/periodicity requirements.
3. **Section 3.1 (The Stability Spectrum)**: The linearized Kawahara operator $\mathcal{L}$
(3.3)–(3.4),
   complex-conjugation spectral symmetry (Remark 3.1), the Bloch-Floquet operator $\mathcal{L}^\mu$
   (3.6), the unperturbed operator $\mathcal{L}^\mu_0$ (3.7) and its purely imaginary Fourier
   eigenvalues $\lambda^\mu_{0,n} = -i\Omega(\mu + n)$ (3.8), the nonzero eigenvalue collision
   condition (3.9), and the opposite-sign Krein signature condition $(\mu_0 + n)(\mu_0 + m) < 0$
   (3.12).
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex MeasureTheory

/-! ## Section 1: The Kawahara Equation, Linear Dispersion, and Hamiltonian -/

/-- The spatial right-hand side $\alpha u_{xxx} + \beta u_{5x} + \sigma (u^2)_x$ of the
Kawahara equation (1.1), evaluated on a spatial profile $u : \mathbb{R} \to \mathbb{R}$ at $x$. -/
noncomputable def kawaharaSpatialRHS (α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * iteratedDeriv 3 u x + β * iteratedDeriv 5 u x +
    σ * deriv (fun y => u y ^ 2) x

theorem kawaharaSpatialRHS_def (α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    kawaharaSpatialRHS α β σ u x =
      α * iteratedDeriv 3 u x + β * iteratedDeriv 5 u x +
        σ * deriv (fun y => u y ^ 2) x := by rfl

/-- A space-time field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (with arguments $(t, x)$)
solves the Kawahara equation $u_t = \alpha u_{xxx} + \beta u_{5x} + \sigma (u^2)_x$ (1.1). -/
def IsKawaharaSolution (α β σ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
    (∀ t x : ℝ, DifferentiableAt ℝ (fun s => u s x) t) ∧
    ∀ t x : ℝ, deriv (fun s => u s x) t = kawaharaSpatialRHS α β σ (u t) x

@[simp]
theorem isKawaharaSolution_iff (α β σ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKawaharaSolution α β σ u ↔
      (∀ t : ℝ, ContDiff ℝ 5 (u t)) ∧
        (∀ t x : ℝ, DifferentiableAt ℝ (fun s => u s x) t) ∧
        ∀ t x : ℝ, deriv (fun s => u s x) t = kawaharaSpatialRHS α β σ (u t) x := by rfl

/-- The laboratory-frame linear dispersion relation $\omega(k) = \alpha k^3 - \beta k^5$ (1.2). -/
def labDispersion (α β k : ℝ) : ℝ :=
  α * k ^ 3 - β * k ^ 5

theorem labDispersion_def (α β k : ℝ) :
    labDispersion α β k = α * k ^ 3 - β * k ^ 5 := by rfl

/-- The laboratory-frame dispersion relation $\omega(k)$ is an odd function of wavenumber $k$. -/
@[simp]
theorem labDispersion_neg (α β k : ℝ) :
    labDispersion α β (-k) = -labDispersion α β k := by
  unfold labDispersion
  ring

/-- The integrand $-\frac{\alpha}{2} u_x^2 + \frac{\beta}{2} u_{xx}^2 + \frac{\sigma}{3} u^3$ of the
Kawahara Hamiltonian (1.4). -/
noncomputable def kawaharaHamiltonianDensity (α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(α / 2) * (deriv u x) ^ 2 + (β / 2) * (iteratedDeriv 2 u x) ^ 2 +
    (σ / 3) * (u x) ^ 3

theorem kawaharaHamiltonianDensity_def (α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    kawaharaHamiltonianDensity α β σ u x =
      -(α / 2) * (deriv u x) ^ 2 + (β / 2) * (iteratedDeriv 2 u x) ^ 2 +
        (σ / 3) * (u x) ^ 3 := by rfl

/-- The Kawahara Hamiltonian functional $\mathcal{H}(u)$ on $[0, L]$ (1.4). -/
noncomputable def kawaharaHamiltonian (α β σ L : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, kawaharaHamiltonianDensity α β σ u x

theorem kawaharaHamiltonian_def (α β σ L : ℝ) (u : ℝ → ℝ) :
    kawaharaHamiltonian α β σ L u =
      ∫ x in (0 : ℝ)..L, kawaharaHamiltonianDensity α β σ u x := by rfl

/-! ## Section 2: Traveling-Wave Reduction and Small-Amplitude Stokes Waves -/

/-- The integrated steady-state Kawahara profile expression
$c u + \alpha u_{xx} + \beta u_{4x} + \sigma u^2$ appearing on the left-hand side of (2.2)–(2.3). -/
noncomputable def steadyKawaharaLHS (c α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * u x + α * iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2

theorem steadyKawaharaLHS_def (c α β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    steadyKawaharaLHS c α β σ u x =
      c * u x + α * iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2 := by rfl

/-- Galilean shift identity reducing (2.2) to (2.3): shifting $u(x) = \tilde{u}(x) + \xi$ and
$c = \tilde{c} - 2\sigma\xi$ keeps all derivatives of $\tilde{u}$ unchanged and shifts the
constant of integration by $(c - \sigma \xi)\xi$. -/
theorem steadyKawaharaLHS_galilean_shift (c α β σ ξ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    (c - 2 * σ * ξ) * (u x + ξ) + α * iteratedDeriv 2 u x +
        β * iteratedDeriv 4 u x + σ * (u x + ξ) ^ 2 =
      steadyKawaharaLHS c α β σ u x + (c - σ * ξ) * ξ := by
  unfold steadyKawaharaLHS
  ring

/-- The normalized $2\pi$-periodic steady-state Kawahara profile equation (2.4) with $\alpha = 1$:
$c u + u_{xx} + \beta u_{4x} + \sigma u^2 = 0$. -/
noncomputable def normalizedSteadyKawahara (c β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * u x + iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2

theorem normalizedSteadyKawahara_def (c β σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    normalizedSteadyKawahara c β σ u x =
      c * u x + iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2 := by rfl

/-- The $k$-th complex Fourier coefficient
$\widehat{f}_k = \frac{1}{2\pi}\int_0^{2\pi} f(x) e^{-ikx} dx$ on $(0, 2\pi)$. -/
noncomputable def fourierCoeff2Pi (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-I * (k : ℂ) * (x : ℂ))

theorem fourierCoeff2Pi_def (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff2Pi f k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-I * (k : ℂ) * (x : ℂ)) := by rfl

/-- The small-amplitude parameter $\varepsilon := \frac{1}{\pi}\int_0^{2\pi} u_S(x) \cos(x) dx$
for an even real $2\pi$-periodic profile (2.5). -/
noncomputable def smallAmplitudeParam (u : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * Real.cos x

theorem smallAmplitudeParam_def (u : ℝ → ℝ) :
    smallAmplitudeParam u =
      (1 / Real.pi) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * Real.cos x := by rfl

/-- The leading-order Stokes wave velocity $c_0(\beta) = 1 - \beta$ (2.9). -/
def stokesC0 (β : ℝ) : ℝ :=
  1 - β

theorem stokesC0_def (β : ℝ) : stokesC0 β = 1 - β := by rfl

/-- The linear dispersion relation $\Omega(k) = -c_0 k + k^3 - \beta k^5$ of the Kawahara equation
($\alpha = 1$) in the frame traveling at leading-order velocity $c_0 = 1 - \beta$ (2.14). -/
def kawaharaOmega (β k : ℝ) : ℝ :=
  -stokesC0 β * k + k ^ 3 - β * k ^ 5

theorem kawaharaOmega_def (β k : ℝ) :
    kawaharaOmega β k = -(1 - β) * k + k ^ 3 - β * k ^ 5 := by rfl

/-- $\Omega(k)$ is an odd function of $k$: $\Omega(-k) = -\Omega(k)$. -/
@[simp]
theorem kawaharaOmega_neg (β k : ℝ) :
    kawaharaOmega β (-k) = -kawaharaOmega β k := by
  unfold kawaharaOmega stokesC0
  ring

/-- $\Omega(0) = 0$. -/
@[simp]
theorem kawaharaOmega_zero (β : ℝ) : kawaharaOmega β 0 = 0 := by
  unfold kawaharaOmega stokesC0
  ring

/-- $\Omega(1) = 0$, reflecting that $u_1(x) = \cos(x)$ lies in the kernel of
$c_0 + \partial_x^2 + \beta \partial_x^4$. -/
@[simp]
theorem kawaharaOmega_one (β : ℝ) : kawaharaOmega β 1 = 0 := by
  unfold kawaharaOmega stokesC0
  ring

/-- $\Omega(-1) = 0$. -/
theorem kawaharaOmega_neg_one (β : ℝ) : kawaharaOmega β (-1) = 0 := by
  unfold kawaharaOmega stokesC0
  ring

/-- Exact factorization $\Omega(k) = k(k - 1)(k + 1)(1 - \beta(1 + k^2))$. -/
theorem kawaharaOmega_factor (β k : ℝ) :
    kawaharaOmega β k = k * (k - 1) * (k + 1) * (1 - β * (1 + k ^ 2)) := by
  unfold kawaharaOmega stokesC0
  ring

/-- Characterization of all real roots of $\Omega(k) = 0$: either $k = 0$, $k = 1$, $k = -1$,
or $\beta(1 + k^2) = 1$ (equivalently $k^2 = (1 - \beta)/\beta$ when $\beta \neq 0$, as used
in the Appendix proof of Theorem 1). -/
theorem kawaharaOmega_eq_zero_iff (β k : ℝ) :
    kawaharaOmega β k = 0 ↔ k = 0 ∨ k = 1 ∨ k = -1 ∨ β * (1 + k ^ 2) = 1 := by
  rw [kawaharaOmega_factor]
  simp only [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((hk | hk) | hk) | hk)
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr hk.symm))
  · rintro (hk | hk | hk | hk)
    · exact Or.inl (Or.inl (Or.inl hk))
    · exact Or.inl (Or.inl (Or.inr hk))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr hk.symm

/-- The group velocity $c_g(k) = \Omega'(k) = -c_0 + 3k^2 - 5\beta k^4$ (Section 4.1, line 298). -/
def kawaharaGroupVelocity (β k : ℝ) : ℝ :=
  -stokesC0 β + 3 * k ^ 2 - 5 * β * k ^ 4

theorem kawaharaGroupVelocity_def (β k : ℝ) :
    kawaharaGroupVelocity β k = -(1 - β) + 3 * k ^ 2 - 5 * β * k ^ 4 := by rfl

/-- The group velocity $c_g(k)$ is an even function of $k$. -/
@[simp]
theorem kawaharaGroupVelocity_neg (β k : ℝ) :
    kawaharaGroupVelocity β (-k) = kawaharaGroupVelocity β k := by
  unfold kawaharaGroupVelocity stokesC0
  ring

/-- $c_g(k)$ is the derivative $\Omega'(k)$ of the dispersion relation $\Omega(k)$. -/
theorem hasDerivAt_kawaharaOmega (β k : ℝ) :
    HasDerivAt (kawaharaOmega β) (kawaharaGroupVelocity β k) k := by
  unfold kawaharaOmega kawaharaGroupVelocity
  have h1 : HasDerivAt (fun x : ℝ => -stokesC0 β * x) (-stokesC0 β * 1) k :=
    (hasDerivAt_id' k).const_mul (-stokesC0 β)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * k ^ (3 - 1)) k :=
    hasDerivAt_pow 3 k
  have h3 : HasDerivAt (fun x : ℝ => β * x ^ 5) (β * ((5 : ℕ) * k ^ (5 - 1))) k :=
    (hasDerivAt_pow 5 k).const_mul β
  convert (h1.add h2).sub h3 using 1
  push_cast
  ring

@[simp]
theorem deriv_kawaharaOmega (β k : ℝ) :
    deriv (kawaharaOmega β) k = kawaharaGroupVelocity β k :=
  (hasDerivAt_kawaharaOmega β k).deriv

/-! ## Nonresonance Condition, Wilton Ripples, and Stokes Wave Coefficients -/

/-- The nonresonance condition $\beta \neq \frac{1}{1 + N^2}$ for all integers $N > 1$ (2.12),
which rules out Wilton-ripple resonances at higher harmonics. -/
def IsNonresonantBeta (β : ℝ) : Prop :=
  ∀ N : ℤ, 1 < N → β ≠ 1 / (1 + (N : ℝ) ^ 2)

@[simp]
theorem isNonresonantBeta_iff (β : ℝ) :
    IsNonresonantBeta β ↔ ∀ N : ℤ, 1 < N → β ≠ 1 / (1 + (N : ℝ) ^ 2) := by rfl

/-- Under the nonresonance condition (2.12), $\Omega(N) \neq 0$ for every integer $N > 1$. -/
theorem kawaharaOmega_int_ne_zero_of_isNonresonantBeta {β : ℝ} (hβ : IsNonresonantBeta β)
    {N : ℤ} (hN : 1 < N) : kawaharaOmega β (N : ℝ) ≠ 0 := by
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  intro h0
  rw [kawaharaOmega_eq_zero_iff] at h0
  rcases h0 with h0 | h1 | hm1 | hres
  · linarith
  · linarith
  · linarith
  · have hpos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
    apply hβ N hN
    rw [eq_div_iff (ne_of_gt hpos)]
    linarith

/-- In particular, under (2.12), $\Omega(2) \neq 0$ and $\Omega(3) \neq 0$, so the harmonic
denominators in the third-order Stokes wave expansion (2.13a)–(2.13b) are nonzero. -/
theorem kawaharaOmega_two_ne_zero {β : ℝ} (hβ : IsNonresonantBeta β) :
    kawaharaOmega β 2 ≠ 0 := by
  simpa using kawaharaOmega_int_ne_zero_of_isNonresonantBeta hβ (by decide : (1 : ℤ) < 2)

theorem kawaharaOmega_three_ne_zero {β : ℝ} (hβ : IsNonresonantBeta β) :
    kawaharaOmega β 3 ≠ 0 := by
  simpa using kawaharaOmega_int_ne_zero_of_isNonresonantBeta hβ (by decide : (1 : ℤ) < 3)

/-- The leading-order linear differential operator
$L_{\text{lead}} u = c_0 u + u_{xx} + \beta u_{4x}$ from (2.7). -/
noncomputable def stokesLeadingOp (β : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  stokesC0 β * u x + iteratedDeriv 2 u x + β * iteratedDeriv 4 u x

theorem stokesLeadingOp_def (β : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    stokesLeadingOp β u x = (1 - β) * u x + iteratedDeriv 2 u x + β * iteratedDeriv 4 u x := by
  rfl

private theorem hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) (k * 1) x := (hasDerivAt_id' x).const_mul k
  have h2 := h1.cos
  convert h2 using 1
  ring

private theorem hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => k * y) (k * 1) x := (hasDerivAt_id' x).const_mul k
  have h2 := h1.sin
  convert h2 using 1
  ring

private theorem deriv_cos_mul (k : ℝ) :
    deriv (fun x : ℝ => Real.cos (k * x)) = fun x : ℝ => -k * Real.sin (k * x) := by
  ext x
  exact (hasDerivAt_cos_mul k x).deriv

private theorem deriv_sin_mul (k : ℝ) :
    deriv (fun x : ℝ => Real.sin (k * x)) = fun x : ℝ => k * Real.cos (k * x) := by
  ext x
  exact (hasDerivAt_sin_mul k x).deriv

/-- Second derivative of $\cos(kx)$ is $-k^2 \cos(kx)$. -/
theorem iteratedDeriv_two_cos_mul (k x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => Real.cos (k * y)) x = -(k ^ 2) * Real.cos (k * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cos_mul]
  have h := (hasDerivAt_sin_mul k x).const_mul (-k)
  rw [h.deriv]
  ring

/-- Fourth derivative of $\cos(kx)$ is $k^4 \cos(kx)$. -/
theorem iteratedDeriv_four_cos_mul (k x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ => Real.cos (k * y)) x = k ^ 4 * Real.cos (k * x) := by
  have h2 : iteratedDeriv 2 (fun y : ℝ => Real.cos (k * y)) =
      fun y : ℝ => -(k ^ 2) * Real.cos (k * y) := by
    ext y
    exact iteratedDeriv_two_cos_mul k y
  have h3 : iteratedDeriv 3 (fun y : ℝ => Real.cos (k * y)) =
      fun y : ℝ => k ^ 3 * Real.sin (k * y) := by
    ext y
    rw [iteratedDeriv_succ, h2]
    have hd := (hasDerivAt_cos_mul k y).const_mul (-(k ^ 2))
    rw [hd.deriv]
    ring
  rw [iteratedDeriv_succ, h3]
  have hd := (hasDerivAt_sin_mul k x).const_mul (k ^ 3)
  rw [hd.deriv]
  ring

/-- Action of the leading-order Stokes operator $c_0 + \partial_x^2 + \beta \partial_x^4$ on a
cosine harmonic $\cos(kx)$: it multiplies $\cos(kx)$ by $c_0 - k^2 + \beta k^4 = -\Omega(k)/k$
(for $k \neq 0$). -/
theorem stokesLeadingOp_cos_mul (β k x : ℝ) :
    stokesLeadingOp β (fun y : ℝ => Real.cos (k * y)) x =
      (1 - β - k ^ 2 + β * k ^ 4) * Real.cos (k * x) := by
  rw [stokesLeadingOp_def, iteratedDeriv_two_cos_mul, iteratedDeriv_four_cos_mul]
  ring

/-- Note that $k (1 - \beta - k^2 + \beta k^4) = -\Omega(k)$. -/
theorem mul_stokesLeadingSymbol_eq_neg_kawaharaOmega (β k : ℝ) :
    k * (1 - β - k ^ 2 + β * k ^ 4) = -kawaharaOmega β k := by
  unfold kawaharaOmega stokesC0
  ring

/-- The leading-order Stokes profile $u_1(x) = \cos(x)$ (2.10). -/
noncomputable def stokesU1 (x : ℝ) : ℝ :=
  Real.cos x

theorem stokesU1_def (x : ℝ) : stokesU1 x = Real.cos x := by rfl

/-- $u_1(x) = \cos(x)$ is $2\pi$-periodic, even, and solves the $O(\varepsilon)$ problem
$[c_0 + \partial_x^2 + \beta \partial_x^4] u_1(x) = 0$ (2.7). -/
theorem stokesU1_periodic : Function.Periodic stokesU1 (2 * Real.pi) :=
  Real.cos_periodic

theorem stokesU1_even : Function.Even stokesU1 := by
  intro x
  unfold stokesU1
  exact Real.cos_neg x

theorem stokesLeadingOp_stokesU1 (β x : ℝ) :
    stokesLeadingOp β stokesU1 x = 0 := by
  have heq : stokesU1 = fun y : ℝ => Real.cos (1 * y) := by
    ext y
    simp [stokesU1_def]
  rw [heq, stokesLeadingOp_cos_mul]
  ring

/-- Wilton-ripple resonance characterization (lines 167–175): for any $N > 1$, the superposed
profile $u_1(x) = \cos(x) + C_N \cos(Nx)$ (2.11) with $C_N \neq 0$ solves the leading-order equation
(2.7) for all $x$ if and only if $\beta = \frac{1}{1 + N^2}$. -/
theorem wiltonRipple_solves_leading_iff (β C_N : ℝ) (hC : C_N ≠ 0) {N : ℤ} (hN : 1 < N) :
    (∀ x : ℝ, (1 - β - 1 ^ 2 + β * 1 ^ 4) * Real.cos x +
      C_N * (1 - β - (N : ℝ) ^ 2 + β * (N : ℝ) ^ 4) * Real.cos ((N : ℝ) * x) = 0) ↔
        β = 1 / (1 + (N : ℝ) ^ 2) := by
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_sq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpos : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
  have hfac : 1 - β - (N : ℝ) ^ 2 + β * (N : ℝ) ^ 4 =
      ((N : ℝ) ^ 2 - 1) * (β * (1 + (N : ℝ) ^ 2) - 1) := by ring
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    have h1 : C_N * (1 - β - (N : ℝ) ^ 2 + β * (N : ℝ) ^ 4) = 0 := by linarith
    rw [hfac] at h1
    rcases mul_eq_zero.mp h1 with hC0 | hfac0
    · exact False.elim (hC hC0)
    · rcases mul_eq_zero.mp hfac0 with hN0 | hβ0
      · exact False.elim (hN_sq hN0)
      · rw [eq_div_iff (ne_of_gt hpos)]
        linarith
  · intro hβ x
    have hβ' : β * (1 + (N : ℝ) ^ 2) - 1 = 0 := by
      rw [hβ, div_mul_cancel₀ 1 (ne_of_gt hpos), sub_self]
    rw [hfac, hβ']
    ring

/-- The second-order Stokes wave profile correction
$u_2(x) = \frac{\sigma}{2}\left(-\frac{1}{c_0} + \frac{2}{\Omega(2)}\cos(2x)\right)$ (2.13a). -/
noncomputable def stokesU2 (β σ x : ℝ) : ℝ :=
  (σ / 2) * (-1 / stokesC0 β + (2 / kawaharaOmega β 2) * Real.cos (2 * x))

theorem stokesU2_def (β σ x : ℝ) :
    stokesU2 β σ x =
      (σ / 2) * (-1 / (1 - β) + (2 / kawaharaOmega β 2) * Real.cos (2 * x)) := by rfl

theorem stokesU2_periodic (β σ : ℝ) : Function.Periodic (stokesU2 β σ) (2 * Real.pi) := by
  intro x
  rw [stokesU2_def, stokesU2_def]
  have hcos : Real.cos (2 * (x + 2 * Real.pi)) = Real.cos (2 * x) := by
    have h1 : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h1, Real.cos_periodic.nat_mul 2]
  rw [hcos]

theorem stokesU2_even (β σ : ℝ) : Function.Even (stokesU2 β σ) := by
  intro x
  rw [stokesU2_def, stokesU2_def]
  have h : 2 * (-x) = -(2 * x) := by ring
  rw [h, Real.cos_neg]

/-- The zeroth Fourier coefficient $\widehat{u_2}_0 = -\frac{\sigma}{2 c_0}$ of $u_2(x)$
used in Sections 4.2, 4.3, and 5.2. -/
noncomputable def stokesU2Mode0 (β σ : ℝ) : ℝ :=
  -σ / (2 * stokesC0 β)

/-- The second Fourier coefficient
$\widehat{u_2}_2 = \widehat{u_2}_{-2} = \frac{\sigma}{2\Omega(2)}$
of $u_2(x)$ used in Sections 4.2, 4.3, and 5.2. -/
noncomputable def stokesU2Mode2 (β σ : ℝ) : ℝ :=
  σ / (2 * kawaharaOmega β 2)

theorem stokesU2Mode0_def (β σ : ℝ) : stokesU2Mode0 β σ = -σ / (2 * (1 - β)) := by rfl

theorem stokesU2Mode2_def (β σ : ℝ) :
    stokesU2Mode2 β σ = σ / (2 * kawaharaOmega β 2) := by rfl

/-- Decomposition of $u_2(x)$ into its Fourier harmonics
$\widehat{u_2}_0 + 2\widehat{u_2}_2 \cos(2x)$. -/
theorem stokesU2_eq_modes (β σ x : ℝ) :
    stokesU2 β σ x = stokesU2Mode0 β σ + 2 * stokesU2Mode2 β σ * Real.cos (2 * x) := by
  rw [stokesU2_def, stokesU2Mode0_def, stokesU2Mode2_def, div_mul_eq_div_div, div_mul_eq_div_div]
  ring

/-- The second-order Stokes velocity correction
$c_2 = \sigma^2\left(\frac{1}{c_0} - \frac{1}{\Omega(2)}\right)$ (2.13b). -/
noncomputable def stokesC2 (β σ : ℝ) : ℝ :=
  σ ^ 2 * (1 / stokesC0 β - 1 / kawaharaOmega β 2)

theorem stokesC2_def (β σ : ℝ) :
    stokesC2 β σ = σ ^ 2 * (1 / (1 - β) - 1 / kawaharaOmega β 2) := by rfl

/-- The third-order Stokes wave profile correction
$u_3(x) = \frac{3\sigma^2}{\Omega(2)\Omega(3)}\cos(3x)$ (2.13a). -/
noncomputable def stokesU3 (β σ x : ℝ) : ℝ :=
  (3 * σ ^ 2 / (kawaharaOmega β 2 * kawaharaOmega β 3)) * Real.cos (3 * x)

theorem stokesU3_def (β σ x : ℝ) :
    stokesU3 β σ x =
      (3 * σ ^ 2 / (kawaharaOmega β 2 * kawaharaOmega β 3)) * Real.cos (3 * x) := by rfl

theorem stokesU3_periodic (β σ : ℝ) : Function.Periodic (stokesU3 β σ) (2 * Real.pi) := by
  intro x
  rw [stokesU3_def, stokesU3_def]
  have hcos : Real.cos (3 * (x + 2 * Real.pi)) = Real.cos (3 * x) := by
    have h1 : 3 * (x + 2 * Real.pi) = 3 * x + (3 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h1, Real.cos_periodic.nat_mul 3]
  rw [hcos]

theorem stokesU3_even (β σ : ℝ) : Function.Even (stokesU3 β σ) := by
  intro x
  rw [stokesU3_def, stokesU3_def]
  have h : 3 * (-x) = -(3 * x) := by ring
  rw [h, Real.cos_neg]

/-- The third Fourier coefficient $\widehat{u_3}_3 = \frac{3\sigma^2}{2\Omega(2)\Omega(3)}$ of
$u_3(x)$ used in Section 4.3 (4.36). -/
noncomputable def stokesU3Mode3 (β σ : ℝ) : ℝ :=
  3 * σ ^ 2 / (2 * (kawaharaOmega β 2 * kawaharaOmega β 3))

theorem stokesU3Mode3_def (β σ : ℝ) :
    stokesU3Mode3 β σ = 3 * σ ^ 2 / (2 * (kawaharaOmega β 2 * kawaharaOmega β 3)) := by rfl

theorem stokesU3_eq_mode3 (β σ x : ℝ) :
    stokesU3 β σ x = 2 * stokesU3Mode3 β σ * Real.cos (3 * x) := by
  rw [stokesU3_def, stokesU3Mode3_def, div_mul_eq_div_div]
  ring

/-- The truncated third-order Stokes wave profile
$u_S^{(3)}(x;\varepsilon) = \varepsilon u_1(x) + \varepsilon^2 u_2(x) + \varepsilon^3 u_3(x)$
(2.13a). -/
noncomputable def stokesWaveTrunc3 (β σ ε x : ℝ) : ℝ :=
  ε * stokesU1 x + ε ^ 2 * stokesU2 β σ x + ε ^ 3 * stokesU3 β σ x

/-- The truncated second-order Stokes wave velocity
$c^{(2)}(\varepsilon) = c_0 + c_2 \varepsilon^2$ (2.13b). -/
noncomputable def stokesVelocityTrunc2 (β σ ε : ℝ) : ℝ :=
  stokesC0 β + stokesC2 β σ * ε ^ 2

theorem stokesWaveTrunc3_def (β σ ε x : ℝ) :
    stokesWaveTrunc3 β σ ε x =
      ε * stokesU1 x + ε ^ 2 * stokesU2 β σ x + ε ^ 3 * stokesU3 β σ x := by rfl

theorem stokesVelocityTrunc2_def (β σ ε : ℝ) :
    stokesVelocityTrunc2 β σ ε = (1 - β) + stokesC2 β σ * ε ^ 2 := by rfl

/-- Exact Poincaré-Lindstedt verification at $O(\varepsilon^2)$:
$[c_0 + \partial_x^2 + \beta \partial_x^4] u_2(x) + \sigma u_1(x)^2 = 0$. -/
theorem stokesU2_poincare_lindstedt_eq {β : ℝ} (σ : ℝ) (hc0 : stokesC0 β ≠ 0)
    (hΩ2 : kawaharaOmega β 2 ≠ 0) (x : ℝ) :
    (1 - β) * stokesU2Mode0 β σ +
      2 * stokesU2Mode2 β σ * (1 - β - 2 ^ 2 + β * 2 ^ 4) * Real.cos (2 * x) +
        σ * (stokesU1 x) ^ 2 = 0 := by
  have hcos2 : Real.cos (2 * x) = 2 * (Real.cos x) ^ 2 - 1 := Real.cos_two_mul x
  have hsym2 : 2 * (1 - β - 2 ^ 2 + β * 2 ^ 4) = -kawaharaOmega β 2 :=
    mul_stokesLeadingSymbol_eq_neg_kawaharaOmega β 2
  rw [stokesU2Mode0_def, stokesU2Mode2_def, stokesU1_def]
  rw [stokesC0_def] at hc0
  have h1 : (1 - β) * (-σ / (2 * (1 - β))) = -σ / 2 := by
    field_simp [hc0]
  have h2 : 2 * (σ / (2 * kawaharaOmega β 2)) * (1 - β - 2 ^ 2 + β * 2 ^ 4) = -σ / 2 := by
    calc 2 * (σ / (2 * kawaharaOmega β 2)) * (1 - β - 2 ^ 2 + β * 2 ^ 4)
        = (σ / (2 * kawaharaOmega β 2)) * (2 * (1 - β - 2 ^ 2 + β * 2 ^ 4)) := by ring
      _ = (σ / (2 * kawaharaOmega β 2)) * (-kawaharaOmega β 2) := by rw [hsym2]
      _ = -σ / 2 := by field_simp [hΩ2]
  rw [h1, h2, hcos2]
  ring

/-- Exact Poincaré-Lindstedt verification at $O(\varepsilon^3)$:
$[c_0 + \partial_x^2 + \beta \partial_x^4] u_3(x) + c_2 u_1(x) + 2\sigma u_1(x) u_2(x) = 0$. -/
theorem stokesU3_poincare_lindstedt_eq {β : ℝ} (σ : ℝ) (hc0 : stokesC0 β ≠ 0)
    (hΩ2 : kawaharaOmega β 2 ≠ 0) (hΩ3 : kawaharaOmega β 3 ≠ 0) (x : ℝ) :
    2 * stokesU3Mode3 β σ * (1 - β - 3 ^ 2 + β * 3 ^ 4) * Real.cos (3 * x) +
      stokesC2 β σ * stokesU1 x + 2 * σ * stokesU1 x * stokesU2 β σ x = 0 := by
  have hc0' : 1 - β ≠ 0 := by rwa [stokesC0_def] at hc0
  have hcos_prod : 2 * Real.cos x * Real.cos (2 * x) = Real.cos x + Real.cos (3 * x) := by
    have hadd : Real.cos (2 * x + x) =
        Real.cos (2 * x) * Real.cos x - Real.sin (2 * x) * Real.sin x :=
      Real.cos_add (2 * x) x
    have hsub : Real.cos (2 * x - x) =
        Real.cos (2 * x) * Real.cos x + Real.sin (2 * x) * Real.sin x :=
      Real.cos_sub (2 * x) x
    have h3 : 2 * x + x = 3 * x := by ring
    have h1 : 2 * x - x = x := by ring
    rw [h3] at hadd
    rw [h1] at hsub
    linarith
  have hsym3 : 3 * (1 - β - 3 ^ 2 + β * 3 ^ 4) = -kawaharaOmega β 3 :=
    mul_stokesLeadingSymbol_eq_neg_kawaharaOmega β 3
  have hterm3 : 2 * stokesU3Mode3 β σ * (1 - β - 3 ^ 2 + β * 3 ^ 4) =
      -σ ^ 2 / kawaharaOmega β 2 := by
    rw [stokesU3Mode3_def]
    calc 2 * (3 * σ ^ 2 / (2 * (kawaharaOmega β 2 * kawaharaOmega β 3))) *
          (1 - β - 3 ^ 2 + β * 3 ^ 4)
        = (σ ^ 2 / (kawaharaOmega β 2 * kawaharaOmega β 3)) *
          (3 * (1 - β - 3 ^ 2 + β * 3 ^ 4)) := by ring
      _ = (σ ^ 2 / (kawaharaOmega β 2 * kawaharaOmega β 3)) * (-kawaharaOmega β 3) := by
          rw [hsym3]
      _ = -σ ^ 2 / kawaharaOmega β 2 := by field_simp [hΩ2, hΩ3]
  rw [hterm3, stokesC2_def, stokesU1_def, stokesU2_def]
  have hcancel : σ ^ 2 * (1 / (1 - β) - 1 / kawaharaOmega β 2) * Real.cos x +
      2 * σ * Real.cos x *
        (σ / 2 * (-1 / (1 - β) + 2 / kawaharaOmega β 2 * Real.cos (2 * x))) =
      -(σ ^ 2 / kawaharaOmega β 2) * Real.cos x +
        (σ ^ 2 / kawaharaOmega β 2) * (2 * Real.cos x * Real.cos (2 * x)) := by
    field_simp [hc0', hΩ2]
    ring
  calc -σ ^ 2 / kawaharaOmega β 2 * Real.cos (3 * x) +
        σ ^ 2 * (1 / (1 - β) - 1 / kawaharaOmega β 2) * Real.cos x +
        2 * σ * Real.cos x *
          (σ / 2 * (-1 / (1 - β) + 2 / kawaharaOmega β 2 * Real.cos (2 * x)))
      = -σ ^ 2 / kawaharaOmega β 2 * Real.cos (3 * x) +
        (-(σ ^ 2 / kawaharaOmega β 2) * Real.cos x +
          (σ ^ 2 / kawaharaOmega β 2) * (2 * Real.cos x * Real.cos (2 * x))) := by
        rw [← hcancel]; ring
    _ = 0 := by rw [hcos_prod]; ring

/-! ## Section 3.1: Linearized Operator, Bloch-Floquet Operator, and Unperturbed Spectrum -/

/-- The Fourier mode $e^{i k x}$ as a function $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def fourierMode (k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (I * (k : ℂ) * (x : ℂ))

theorem fourierMode_def (k x : ℝ) :
    fourierMode k x = Complex.exp (I * (k : ℂ) * (x : ℂ)) := by rfl

/-- The action of the complexified linearized Kawahara operator (3.3)–(3.4)
$\mathcal{L}(u_S, c, \beta, \sigma) W =
c W_x + W_{xxx} + \beta W_{5x} + 2\sigma u_S W_x + 2\sigma u_S' W$. -/
noncomputable def linearizedKawaharaOp (u_S : ℝ → ℝ) (c β σ : ℝ) (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  (c : ℂ) * deriv W x + iteratedDeriv 3 W x + (β : ℂ) * iteratedDeriv 5 W x +
    (2 * σ * u_S x : ℂ) * deriv W x + (2 * σ * deriv u_S x : ℂ) * W x

theorem linearizedKawaharaOp_def (u_S : ℝ → ℝ) (c β σ : ℝ) (W : ℝ → ℂ) (x : ℝ) :
    linearizedKawaharaOp u_S c β σ W x =
      (c : ℂ) * deriv W x + iteratedDeriv 3 W x + (β : ℂ) * iteratedDeriv 5 W x +
        (2 * σ * u_S x : ℂ) * deriv W x + (2 * σ * deriv u_S x : ℂ) * W x := by rfl

/-- Remark 3.1 (line 212): because the coefficients $c, \beta, \sigma, u_S, u_S'$ of $\mathcal{L}$
are real, complex conjugation of an eigenrelation $\lambda W = \mathcal{L} W$ yields the
conjugate eigenrelation $\overline{\lambda}\,\overline{W} = \mathcal{L}\overline{W}$. -/
theorem conj_linearizedKawaharaOp_term (u_S_x u_S'_x c β σ : ℝ)
    (W_x W1_x W3_x W5_x lam : ℂ)
    (h : lam * W_x = (c : ℂ) * W1_x + W3_x + (β : ℂ) * W5_x +
      ((2 * σ * u_S_x : ℝ) : ℂ) * W1_x + ((2 * σ * u_S'_x : ℝ) : ℂ) * W_x) :
    starRingEnd ℂ lam * starRingEnd ℂ W_x =
      (c : ℂ) * starRingEnd ℂ W1_x + starRingEnd ℂ W3_x +
        (β : ℂ) * starRingEnd ℂ W5_x +
        ((2 * σ * u_S_x : ℝ) : ℂ) * starRingEnd ℂ W1_x +
        ((2 * σ * u_S'_x : ℝ) : ℂ) * starRingEnd ℂ W_x := by
  have hc := congrArg (starRingEnd ℂ) h
  simpa [map_mul, map_add, map_ofNat, Complex.conj_ofReal] using hc

/-- The unperturbed Bloch-Floquet symbol at $\varepsilon = 0$ acting on Fourier mode $e^{inx}$:
replacing $\partial_x \to i\mu + \partial_x$ on $e^{inx}$ sends
$(i\mu + \partial_x) \mapsto i(\mu + n)$, so
$\mathcal{L}^\mu_0 e^{inx} =
\left(c_0 (i(\mu+n)) + (i(\mu+n))^3 + \beta (i(\mu+n))^5\right) e^{inx}$ (3.7). -/
def unperturbedFloquetSymbol (β μ : ℝ) (n : ℤ) : ℂ :=
  (stokesC0 β : ℂ) * (I * ((μ + (n : ℝ) : ℝ) : ℂ)) +
    (I * ((μ + (n : ℝ) : ℝ) : ℂ)) ^ 3 +
    (β : ℂ) * (I * ((μ + (n : ℝ) : ℝ) : ℂ)) ^ 5

/-- The unperturbed eigenvalue $\lambda^\mu_{0,n} = -i \Omega(\mu + n)$ (3.8). -/
def unperturbedEigenvalue (β μ : ℝ) (n : ℤ) : ℂ :=
  -I * (kawaharaOmega β (μ + (n : ℝ)) : ℂ)

theorem unperturbedEigenvalue_def (β μ : ℝ) (n : ℤ) :
    unperturbedEigenvalue β μ n = -I * (kawaharaOmega β (μ + (n : ℝ)) : ℂ) := by rfl

/-- The action of $\mathcal{L}^\mu_0$ (3.7) on mode $n$ equals
$\lambda^\mu_{0,n} = -i \Omega(\mu + n)$ (3.8). -/
theorem unperturbedFloquetSymbol_eq_unperturbedEigenvalue (β μ : ℝ) (n : ℤ) :
    unperturbedFloquetSymbol β μ n = unperturbedEigenvalue β μ n := by
  unfold unperturbedFloquetSymbol unperturbedEigenvalue kawaharaOmega stokesC0
  have hI3 : (I : ℂ) ^ 3 = -I := by
    calc (I : ℂ) ^ 3 = I ^ 2 * I := by ring
      _ = -I := by simp
  have hI5 : (I : ℂ) ^ 5 = I := by
    calc (I : ℂ) ^ 5 = (I ^ 2) ^ 2 * I := by ring
      _ = I := by simp
  push_cast
  calc ((1 : ℂ) - (β : ℂ)) * (I * ((μ : ℂ) + (n : ℂ))) +
        (I * ((μ : ℂ) + (n : ℂ))) ^ 3 + (β : ℂ) * (I * ((μ : ℂ) + (n : ℂ))) ^ 5
      = ((1 : ℂ) - (β : ℂ)) * I * ((μ : ℂ) + (n : ℂ)) +
        I ^ 3 * ((μ : ℂ) + (n : ℂ)) ^ 3 + (β : ℂ) * I ^ 5 * ((μ : ℂ) + (n : ℂ)) ^ 5 := by ring
    _ = -I * (-((1 : ℂ) - (β : ℂ)) * ((μ : ℂ) + (n : ℂ)) +
        ((μ : ℂ) + (n : ℂ)) ^ 3 - (β : ℂ) * ((μ : ℂ) + (n : ℂ)) ^ 5) := by
        rw [hI3, hI5]; ring

/-- Every unperturbed eigenvalue $\lambda^\mu_{0,n} = -i\Omega(\mu + n)$ has zero real part
(purely imaginary), confirming spectral stability of the zero-amplitude solution (line 227). -/
@[simp]
theorem unperturbedEigenvalue_re (β μ : ℝ) (n : ℤ) :
    (unperturbedEigenvalue β μ n).re = 0 := by
  rw [unperturbedEigenvalue_def]
  simp

@[simp]
theorem unperturbedEigenvalue_im (β μ : ℝ) (n : ℤ) :
    (unperturbedEigenvalue β μ n).im = -kawaharaOmega β (μ + (n : ℝ)) := by
  rw [unperturbedEigenvalue_def]
  simp

/-- The nonzero eigenvalue collision condition
$\lambda^{\mu_0}_{0,n} = \lambda^{\mu_0}_{0,m} \neq 0$ (3.9). -/
def IsNonzeroCollision (β μ₀ : ℝ) (m n : ℤ) : Prop :=
  unperturbedEigenvalue β μ₀ n = unperturbedEigenvalue β μ₀ m ∧
    unperturbedEigenvalue β μ₀ n ≠ 0

/-- Equivalently in terms of the real dispersion relation $\Omega$:
$\lambda^{\mu_0}_{0,n} = \lambda^{\mu_0}_{0,m} \neq 0$ holds if and only if
$\Omega(\mu_0 + n) = \Omega(\mu_0 + m)$ and $\Omega(\mu_0 + n) \neq 0$. -/
theorem isNonzeroCollision_iff_omega (β μ₀ : ℝ) (m n : ℤ) :
    IsNonzeroCollision β μ₀ m n ↔
      kawaharaOmega β (μ₀ + (n : ℝ)) = kawaharaOmega β (μ₀ + (m : ℝ)) ∧
        kawaharaOmega β (μ₀ + (n : ℝ)) ≠ 0 := by
  unfold IsNonzeroCollision
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def]
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  constructor
  · rintro ⟨heq, hne⟩
    have heq' : (kawaharaOmega β (μ₀ + (n : ℝ)) : ℂ) =
        (kawaharaOmega β (μ₀ + (m : ℝ)) : ℂ) := mul_left_cancel₀ hI heq
    refine ⟨Complex.ofReal_injective heq', ?_⟩
    intro h0
    apply hne
    rw [h0]
    simp
  · rintro ⟨heq, hne⟩
    refine ⟨by rw [heq], ?_⟩
    exact mul_ne_zero hI (Complex.ofReal_ne_zero.mpr hne)

/-- The opposite-sign Krein signature condition $(\mu_0 + n)(\mu_0 + m) < 0$ (3.12). -/
def HasOppositeKreinSignatures (μ₀ : ℝ) (m n : ℤ) : Prop :=
  (μ₀ + (n : ℝ)) * (μ₀ + (m : ℝ)) < 0

@[simp]
theorem hasOppositeKreinSignatures_iff (μ₀ : ℝ) (m n : ℤ) :
    HasOppositeKreinSignatures μ₀ m n ↔ (μ₀ + (n : ℝ)) * (μ₀ + (m : ℝ)) < 0 := by rfl

/-- The parameter range (3.10a)–(3.10b) on $\beta$ guaranteeing a nonzero eigenvalue collision
for a given positive mode difference $\Delta n \ge 1$:
- For $\Delta n < 3$:
  $\max\left(\frac{3}{5(\Delta n)^2}, \frac{1}{1 + (\Delta n)^2}\right) < \beta <
   \min\left(\frac{6}{5(\Delta n)^2}, \frac{1}{(\Delta n / 2)^2 + 1}\right)$.
- For $\Delta n \ge 3$:
  $\frac{1}{1 + (\Delta n)^2} < \beta < \frac{1}{1 + (\Delta n / 2)^2}$. -/
def IsCollisionBeta (Δn : ℕ) (β : ℝ) : Prop :=
  1 ≤ Δn ∧
    if Δn < 3 then
      max (3 / (5 * (Δn : ℝ) ^ 2)) (1 / (1 + (Δn : ℝ) ^ 2)) < β ∧
        β < min (6 / (5 * (Δn : ℝ) ^ 2)) (1 / (((Δn : ℝ) / 2) ^ 2 + 1))
    else
      1 / (1 + (Δn : ℝ) ^ 2) < β ∧ β < 1 / (1 + ((Δn : ℝ) / 2) ^ 2)

/-- For $\Delta n = 1$, the collision parameter inequality (3.10a) simplifies to
$\frac{3}{5} < \beta < \frac{4}{5}$. -/
theorem isCollisionBeta_one_iff (β : ℝ) :
    IsCollisionBeta 1 β ↔ 3 / 5 < β ∧ β < 4 / 5 := by
  unfold IsCollisionBeta
  norm_num

/-- For $\Delta n = 2$, the collision parameter inequality (3.10a) simplifies to
$\frac{1}{5} < \beta < \frac{3}{10}$. -/
theorem isCollisionBeta_two_iff (β : ℝ) :
    IsCollisionBeta 2 β ↔ 1 / 5 < β ∧ β < 3 / 10 := by
  unfold IsCollisionBeta
  norm_num

/-- For $\Delta n \ge 3$, the collision parameter inequality (3.10b) is
$\frac{1}{1 + (\Delta n)^2} < \beta < \frac{1}{1 + (\Delta n / 2)^2}$. -/
theorem isCollisionBeta_of_three_le {Δn : ℕ} (hΔ : 3 ≤ Δn) (β : ℝ) :
    IsCollisionBeta Δn β ↔
      1 / (1 + (Δn : ℝ) ^ 2) < β ∧ β < 1 / (1 + ((Δn : ℝ) / 2) ^ 2) := by
  unfold IsCollisionBeta
  have h1 : 1 ≤ Δn := by omega
  have h3 : ¬Δn < 3 := by omega
  simp [h1, h3]

/-- The mode-coupling coefficient
$Q_{N,M} = \frac{\sigma(\mu_0 + M)}{\Omega(\mu_0 + M) - \Omega(\mu_0 + N)}$ (4.23)
arising when inverting $(\mathcal{L}^{\mu_0}_0 - \lambda_0)$ on non-secular Fourier modes. -/
noncomputable def modeCouplingQ (β σ μ₀ : ℝ) (N M : ℤ) : ℝ :=
  (σ * (μ₀ + (M : ℝ))) /
    (kawaharaOmega β (μ₀ + (M : ℝ)) - kawaharaOmega β (μ₀ + (N : ℝ)))

theorem modeCouplingQ_def (β σ μ₀ : ℝ) (N M : ℤ) :
    modeCouplingQ β σ μ₀ N M =
      (σ * (μ₀ + (M : ℝ))) /
        (kawaharaOmega β (μ₀ + (M : ℝ)) - kawaharaOmega β (μ₀ + (N : ℝ))) := by rfl

/-- The second-order coupling coefficient
$\mathcal{S}_2 = \sigma (Q_{n, n+1} + 2\widehat{u_2(x)}_2)$ (4.27c) governing the
$\Delta n = 2$ high-frequency instability at $O(\varepsilon^2)$. -/
noncomputable def secondOrderCouplingS2 (β σ μ₀ : ℝ) (n : ℤ) : ℝ :=
  σ * (modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ)

theorem secondOrderCouplingS2_def (β σ μ₀ : ℝ) (n : ℤ) :
    secondOrderCouplingS2 β σ μ₀ n =
      σ * (modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ) := by rfl

end Papers.arxiv_2101_06601
