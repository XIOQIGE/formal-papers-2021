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

public import Papers.arxiv_2101_06601.Defs

/-!
# $\Delta n = 1$ High-Frequency Instabilities at First Order $O(\varepsilon)$

This module formalizes Section 4.1 of Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Leading-Order Collided Spectral Data and Normalization** ((4.1)–(4.5)): the collided
   eigenvalue $\lambda_0 = -i\Omega(\mu_0 + n) = -i\Omega(\mu_0 + m) \neq 0$ and normalized
   eigenfunction $w_0(x) = e^{inx} + \gamma_0 e^{imx}$ with $m - n = 1$.
2. **The $O(\varepsilon)$ Problem and Four-Mode Expansion** ((4.6)–(4.8)): the perturbation
   operator $\mathcal{L}_1$, the group-velocity identity $-i\mu_1 c_g(\mu_0 + N)$, potential
   mode-shifting by $2\sigma u_1$, and the four-mode expansion of $(\lambda_1 - \mathcal{L}_1)w_0$.
3. **Fredholm Solvability and Exact Solution** ((4.9)–(4.11b)): kernel annihilation on
   $\mathrm{Span}(e^{inx}, e^{imx})$, the secular system (4.10a)–(4.10b), its quadratic
   characteristic equation, and verification of $(\lambda_{1,\pm}, \gamma_0(\lambda_{1,\pm}))$.
4. **Floquet Instability Interval, Most Unstable Mode, and Ellipse** ((4.12)–(4.17b)): positivity
   of $M_1$, equivalence between positive radicand and $|\mu_1| < M_1$, unique maximization of
   $\mathrm{Re}(\lambda_1)$ at $\mu_1 = 0$, and the asymptotic ellipse with semi-axes $a_1, b_1$.
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

/-! ## Section 4.1.1: Leading-Order Collided Spectral Data and Normalization -/

/-- The normalized leading-order collided eigenfunction $w_0(x) = e^{inx} + \gamma_0 e^{imx}$
satisfying the Fourier normalization $\widehat{w_0}_n = 1$ (equations (4.4)–(4.5)). -/
noncomputable def leadingOrderEigenfunction (n m : ℤ) (γ₀ : ℂ) (x : ℝ) : ℂ :=
  fourierMode (n : ℝ) x + γ₀ * fourierMode (m : ℝ) x

theorem leadingOrderEigenfunction_def (n m : ℤ) (γ₀ : ℂ) (x : ℝ) :
    leadingOrderEigenfunction n m γ₀ x = fourierMode (n : ℝ) x + γ₀ * fourierMode (m : ℝ) x := by
  rfl

private theorem mode_eq_add_one_of_sub_eq_one {m n : ℤ} (hmn : m - n = 1) : m = n + 1 := by omega

/-- Under a $\Delta n = 1$ collision ($m - n = 1$), the collided modes satisfy $m = n + 1 \neq n$
and their unperturbed eigenvalues coincide:
$\lambda^{\mu_0}_{0,n} = \lambda^{\mu_0}_{0,n+1} \neq 0$ (equation (4.1a)). -/
theorem isNonzeroCollision_delta_n_eq_one {β μ₀ : ℝ} {m n : ℤ}
    (hcoll : IsNonzeroCollision β μ₀ m n) (hmn : m - n = 1) :
    m = n + 1 ∧ m ≠ n ∧
      unperturbedEigenvalue β μ₀ n = unperturbedEigenvalue β μ₀ (n + 1) ∧
      unperturbedEigenvalue β μ₀ n ≠ 0 := by
  have hm : m = n + 1 := mode_eq_add_one_of_sub_eq_one hmn
  rcases (isNonzeroCollision_iff_omega β μ₀ m n).mp hcoll with ⟨hΩ, hne⟩
  refine ⟨hm, by omega, ?_, ?_⟩
  · rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, ← hm, hΩ]
  · rw [unperturbedEigenvalue_def]
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hne)

/-- Addition law for Fourier modes: $e^{i(j+k)x} = e^{ijx} e^{ikx}$. -/
theorem fourierMode_add (j k x : ℝ) :
    fourierMode (j + k) x = fourierMode j x * fourierMode k x := by
  rw [fourierMode_def, fourierMode_def, fourierMode_def, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- At $x = 0$, every Fourier mode evaluates to $1$. -/
@[simp]
theorem fourierMode_zero_right (k : ℝ) : fourierMode k 0 = 1 := by
  rw [fourierMode_def]; simp

/-- Euler decomposition of $u_1(x) = \cos(x) = \frac{1}{2}(e^{ix} + e^{-ix})$ into Fourier modes. -/
theorem stokesU1_eq_fourierModes (x : ℝ) :
    (stokesU1 x : ℂ) = (fourierMode 1 x + fourierMode (-1) x) / 2 := by
  rw [stokesU1_def, fourierMode_def, fourierMode_def, Complex.ofReal_cos, Complex.cos]
  have h1 : (x : ℂ) * I = I * ((1 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  have h2 : -(x : ℂ) * I = I * ((-1 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  rw [h1, h2]

/-- Euler decomposition of $u_1'(x) = -\sin(x) = \frac{i}{2}(e^{ix} - e^{-ix})$ into modes. -/
theorem neg_sin_eq_fourierModes (x : ℝ) :
    ((-Real.sin x : ℝ) : ℂ) = I * (fourierMode 1 x - fourierMode (-1) x) / 2 := by
  rw [fourierMode_def, fourierMode_def, Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
  have h1 : (x : ℂ) * I = I * ((1 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  have h2 : -(x : ℂ) * I = I * ((-1 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  rw [h1, h2]; ring

/-! ## Section 4.1.2: The $O(\varepsilon)$ Operator $\mathcal{L}_1$ and Four-Mode Expansion -/

/-- The Floquet-shift symbol of $\mathcal{L}_1$ (equation (4.7)) acting on Fourier mode $e^{iNx}$,
where $(i\mu_0 + \partial_x)$ acts as $i(\mu_0 + N)$:
$i c_0 \mu_1 + 3 i \mu_1 (i(\mu_0 + N))^2 + 5 i \beta \mu_1 (i(\mu_0 + N))^4$. -/
def firstOrderFloquetShiftSymbol (β μ₀ μ₁ : ℝ) (N : ℤ) : ℂ :=
  I * (stokesC0 β : ℂ) * (μ₁ : ℂ) +
    3 * I * (μ₁ : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 2 +
    5 * I * (β : ℂ) * (μ₁ : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 4

theorem firstOrderFloquetShiftSymbol_def (β μ₀ μ₁ : ℝ) (N : ℤ) :
    firstOrderFloquetShiftSymbol β μ₀ μ₁ N =
      I * (stokesC0 β : ℂ) * (μ₁ : ℂ) +
        3 * I * (μ₁ : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 2 +
        5 * I * (β : ℂ) * (μ₁ : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 4 := by rfl

/-- Fundamental group-velocity identity in Section 4.1 (equations (4.7)–(4.8)): the Floquet-shift
part of $\mathcal{L}_1$ acting on $e^{iNx}$ simplifies to $-i\mu_1 c_g(\mu_0 + N)$. -/
theorem firstOrderFloquetShiftSymbol_eq_groupVelocity (β μ₀ μ₁ : ℝ) (N : ℤ) :
    firstOrderFloquetShiftSymbol β μ₀ μ₁ N =
      -I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) := by
  rw [firstOrderFloquetShiftSymbol_def, kawaharaGroupVelocity_def, stokesC0_def]
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hI4 : (I : ℂ) ^ 4 = 1 := by calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  push_cast
  calc I * (1 - (β : ℂ)) * (μ₁ : ℂ) + 3 * I * (μ₁ : ℂ) * (I * ((μ₀ : ℂ) + (N : ℂ))) ^ 2 +
        5 * I * (β : ℂ) * (μ₁ : ℂ) * (I * ((μ₀ : ℂ) + (N : ℂ))) ^ 4
      = I * (1 - (β : ℂ)) * (μ₁ : ℂ) + 3 * I * (μ₁ : ℂ) * I ^ 2 * ((μ₀ : ℂ) + (N : ℂ)) ^ 2 +
        5 * I * (β : ℂ) * (μ₁ : ℂ) * I ^ 4 * ((μ₀ : ℂ) + (N : ℂ)) ^ 4 := by ring
    _ = -I * (μ₁ : ℂ) * (-(1 - (β : ℂ)) + 3 * ((μ₀ : ℂ) + (N : ℂ)) ^ 2 -
          5 * (β : ℂ) * ((μ₀ : ℂ) + (N : ℂ)) ^ 4) := by rw [hI2, hI4]; ring

/-- Expanded form of the Floquet-shift group-velocity identity for mode $N$. -/
theorem firstOrderFloquetShift_identity (β μ₀ μ₁ : ℝ) (N : ℤ) :
    I * (stokesC0 β : ℂ) * (μ₁ : ℂ) + 3 * I * (μ₁ : ℂ) * (I * (μ₀ + N : ℂ)) ^ 2 +
        5 * I * (β : ℂ) * (μ₁ : ℂ) * (I * (μ₀ + N : ℂ)) ^ 4 =
      -I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + N) : ℂ) := by
  have h := firstOrderFloquetShiftSymbol_eq_groupVelocity β μ₀ μ₁ N
  rw [firstOrderFloquetShiftSymbol_def] at h
  simpa using h

/-- The potential-coupling part $\left[2\sigma u_1(x)(i\mu_0 + \partial_x) + 2\sigma u_1'(x)\right]$
of $\mathcal{L}_1$ (equation (4.7)) evaluated on a Fourier mode $e^{iNx}$, where
$u_1(x) = \cos(x)$ and $u_1'(x) = -\sin(x)$. -/
noncomputable def firstOrderPotentialActionOnMode (σ μ₀ : ℝ) (N : ℤ) (x : ℝ) : ℂ :=
  ((2 * σ * stokesU1 x : ℝ) : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ) * fourierMode (N : ℝ) x) +
    ((2 * σ * (-Real.sin x) : ℝ) : ℂ) * fourierMode (N : ℝ) x

theorem firstOrderPotentialActionOnMode_def (σ μ₀ : ℝ) (N : ℤ) (x : ℝ) :
    firstOrderPotentialActionOnMode σ μ₀ N x =
      ((2 * σ * stokesU1 x : ℝ) : ℂ) * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ) * fourierMode (N : ℝ) x) +
        ((2 * σ * (-Real.sin x) : ℝ) : ℂ) * fourierMode (N : ℝ) x := by rfl

/-- The potential-coupling part of $\mathcal{L}_1$ shifts mode $e^{iNx}$ to its nearest neighbors
$e^{i(N+1)x}$ and $e^{i(N-1)x}$ with coefficients $i\sigma(\mu_0 + N + 1)$ and
$i\sigma(\mu_0 + N - 1)$. -/
theorem firstOrderPotentialActionOnMode_eq (σ μ₀ : ℝ) (N : ℤ) (x : ℝ) :
    firstOrderPotentialActionOnMode σ μ₀ N x =
      I * (σ : ℂ) * ((μ₀ + (N : ℝ) + 1 : ℝ) : ℂ) * fourierMode ((N + 1 : ℤ) : ℝ) x +
        I * (σ : ℂ) * ((μ₀ + (N : ℝ) - 1 : ℝ) : ℂ) * fourierMode ((N - 1 : ℤ) : ℝ) x := by
  rw [firstOrderPotentialActionOnMode_def]
  have h1 : (((2 * σ * stokesU1 x : ℝ) : ℂ)) = (2 : ℂ) * (σ : ℂ) * (stokesU1 x : ℂ) := by
    push_cast; ring
  have h2 : (((2 * σ * (-Real.sin x) : ℝ) : ℂ)) =
      (2 : ℂ) * (σ : ℂ) * ((-Real.sin x : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, stokesU1_eq_fourierModes, neg_sin_eq_fourierModes]
  have hm_plus : fourierMode ((N + 1 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode 1 x := by
    have hcast : ((N + 1 : ℤ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast, fourierMode_add]
  have hm_minus :
      fourierMode ((N - 1 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode (-1) x := by
    have hcast : ((N - 1 : ℤ) : ℝ) = (N : ℝ) + (-1) := by push_cast; ring
    rw [hcast, fourierMode_add]
  rw [hm_plus, hm_minus]; push_cast; ring

/-- The full action of $\mathcal{L}_1$ (equation (4.7)) on a single Fourier mode $e^{iNx}$. -/
noncomputable def firstOrderPerturbationOnMode (β σ μ₀ μ₁ : ℝ) (N : ℤ) (x : ℝ) : ℂ :=
  firstOrderFloquetShiftSymbol β μ₀ μ₁ N * fourierMode (N : ℝ) x +
    firstOrderPotentialActionOnMode σ μ₀ N x

theorem firstOrderPerturbationOnMode_def (β σ μ₀ μ₁ : ℝ) (N : ℤ) (x : ℝ) :
    firstOrderPerturbationOnMode β σ μ₀ μ₁ N x =
      firstOrderFloquetShiftSymbol β μ₀ μ₁ N * fourierMode (N : ℝ) x +
        firstOrderPotentialActionOnMode σ μ₀ N x := by rfl

/-- Secular coefficient of mode $e^{inx}$ on the right-hand side of the $O(\varepsilon)$ problem
(4.8): $\lambda_1 + i\mu_1 c_g(\mu_0 + n) - i\sigma\gamma_0(\mu_0 + n)$. -/
def firstOrderSecularN (β σ μ₀ μ₁ : ℝ) (n : ℤ) (lam₁ γ₀ : ℂ) : ℂ :=
  lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) -
    I * (σ : ℂ) * γ₀ * ((μ₀ + (n : ℝ) : ℝ) : ℂ)

theorem firstOrderSecularN_def (β σ μ₀ μ₁ : ℝ) (n : ℤ) (lam₁ γ₀ : ℂ) :
    firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ =
      lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) -
        I * (σ : ℂ) * γ₀ * ((μ₀ + (n : ℝ) : ℝ) : ℂ) := by rfl

/-- Secular coefficient of mode $e^{imx}$ on the right-hand side of the $O(\varepsilon)$ problem
(4.8): $\gamma_0(\lambda_1 + i\mu_1 c_g(\mu_0 + m)) - i\sigma(\mu_0 + m)$. -/
def firstOrderSecularM (β σ μ₀ μ₁ : ℝ) (m : ℤ) (lam₁ γ₀ : ℂ) : ℂ :=
  γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) -
    I * (σ : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)

theorem firstOrderSecularM_def (β σ μ₀ μ₁ : ℝ) (m : ℤ) (lam₁ γ₀ : ℂ) :
    firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ =
      γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) -
        I * (σ : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) := by rfl

/-- Non-secular coefficient of mode $e^{i(n-1)x}$ in (4.8): $-i\sigma(\mu_0 + n - 1)$. -/
def firstOrderNonSecularLower (σ μ₀ : ℝ) (n : ℤ) : ℂ :=
  -I * (σ : ℂ) * ((μ₀ + (n : ℝ) - 1 : ℝ) : ℂ)

theorem firstOrderNonSecularLower_def (σ μ₀ : ℝ) (n : ℤ) :
    firstOrderNonSecularLower σ μ₀ n = -I * (σ : ℂ) * ((μ₀ + (n : ℝ) - 1 : ℝ) : ℂ) := by rfl

/-- Non-secular coefficient of mode $e^{i(m+1)x}$ in (4.8): $-i\sigma\gamma_0(\mu_0 + m + 1)$. -/
def firstOrderNonSecularUpper (σ μ₀ : ℝ) (m : ℤ) (γ₀ : ℂ) : ℂ :=
  -I * (σ : ℂ) * γ₀ * ((μ₀ + (m : ℝ) + 1 : ℝ) : ℂ)

theorem firstOrderNonSecularUpper_def (σ μ₀ : ℝ) (m : ℤ) (γ₀ : ℂ) :
    firstOrderNonSecularUpper σ μ₀ m γ₀ = -I * (σ : ℂ) * γ₀ * ((μ₀ + (m : ℝ) + 1 : ℝ) : ℂ) := by
  rfl

/-- Exact four-mode expansion of the right-hand side $(\lambda_1 - \mathcal{L}_1) w_0(x)$ of the
$O(\varepsilon)$ equation (4.8) when $m - n = 1$ and $w_0(x) = e^{inx} + \gamma_0 e^{imx}$. -/
theorem firstOrderRHS_four_mode_expansion (β σ μ₀ μ₁ : ℝ) {m n : ℤ} (hmn : m - n = 1)
    (lam₁ γ₀ : ℂ) (x : ℝ) :
    lam₁ * leadingOrderEigenfunction n m γ₀ x -
        (firstOrderPerturbationOnMode β σ μ₀ μ₁ n x +
          γ₀ * firstOrderPerturbationOnMode β σ μ₀ μ₁ m x) =
      firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ * fourierMode (n : ℝ) x +
        firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ * fourierMode (m : ℝ) x +
        firstOrderNonSecularLower σ μ₀ n * fourierMode ((n - 1 : ℤ) : ℝ) x +
        firstOrderNonSecularUpper σ μ₀ m γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x := by
  have hm : m = n + 1 := mode_eq_add_one_of_sub_eq_one hmn
  subst hm
  have hsub : (n + 1 - 1 : ℤ) = n := by omega
  rw [leadingOrderEigenfunction_def, firstOrderPerturbationOnMode_def,
    firstOrderPerturbationOnMode_def, firstOrderFloquetShiftSymbol_eq_groupVelocity,
    firstOrderFloquetShiftSymbol_eq_groupVelocity, firstOrderPotentialActionOnMode_eq,
    firstOrderPotentialActionOnMode_eq, hsub, firstOrderSecularN_def, firstOrderSecularM_def,
    firstOrderNonSecularLower_def, firstOrderNonSecularUpper_def]
  push_cast; ring

/-! ## Section 4.1.3: Fredholm Solvability Conditions and Exact Solution -/

/-- When $\Omega(\mu_0 + n) = \Omega(\mu_0 + m)$, the unperturbed operator symbol
$\mathcal{L}^{\mu_0}_0 - \lambda_0$ with $\lambda_0 = \lambda^{\mu_0}_{0,n}$ vanishes identically
on both collided modes $n$ and $m$, so $\mathrm{Span}(e^{inx}, e^{imx}) \subseteq
\mathrm{Null}(\mathcal{L}^{\mu_0}_0 - \lambda_0)$ (equation (4.9) / line 301). -/
theorem unperturbedFloquetSymbol_sub_lambda0_eq_zero (β μ₀ : ℝ) {m n : ℤ}
    (hcoll : kawaharaOmega β (μ₀ + (n : ℝ)) = kawaharaOmega β (μ₀ + (m : ℝ))) :
    unperturbedFloquetSymbol β μ₀ n - unperturbedEigenvalue β μ₀ n = 0 ∧
      unperturbedFloquetSymbol β μ₀ m - unperturbedEigenvalue β μ₀ n = 0 := by
  rw [unperturbedFloquetSymbol_eq_unperturbedEigenvalue,
    unperturbedFloquetSymbol_eq_unperturbedEigenvalue]
  refine ⟨sub_self _, ?_⟩
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, hcoll, sub_self]

/-- The $O(\varepsilon)$ Fredholm solvability conditions (4.10a)–(4.10b), requiring both secular
coefficients of $e^{inx}$ and $e^{imx}$ in (4.8) to vanish. -/
def IsFirstOrderSolvable (β σ μ₀ μ₁ : ℝ) (m n : ℤ) (lam₁ γ₀ : ℂ) : Prop :=
  firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ = 0 ∧ firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ = 0

@[simp]
theorem isFirstOrderSolvable_iff (β σ μ₀ μ₁ : ℝ) (m n : ℤ) (lam₁ γ₀ : ℂ) :
    IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀ ↔
      firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ = 0 ∧
        firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ = 0 := by rfl

/-- When the Fredholm solvability conditions (4.10a)–(4.10b) hold, the secular modes vanish from
$(\lambda_1 - \mathcal{L}_1) w_0(x)$, leaving only the non-secular modes $e^{i(n-1)x}$ and
$e^{i(m+1)x}$. -/
theorem firstOrderRHS_of_solvable (β σ μ₀ μ₁ : ℝ) {m n : ℤ} (hmn : m - n = 1)
    {lam₁ γ₀ : ℂ} (hsolv : IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀) (x : ℝ) :
    lam₁ * leadingOrderEigenfunction n m γ₀ x -
        (firstOrderPerturbationOnMode β σ μ₀ μ₁ n x +
          γ₀ * firstOrderPerturbationOnMode β σ μ₀ μ₁ m x) =
      firstOrderNonSecularLower σ μ₀ n * fourierMode ((n - 1 : ℤ) : ℝ) x +
        firstOrderNonSecularUpper σ μ₀ m γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x := by
  rw [firstOrderRHS_four_mode_expansion β σ μ₀ μ₁ hmn lam₁ γ₀ x, hsolv.1, hsolv.2]; ring

/-- Eliminating $\gamma_0$ from the solvability system (4.10a)–(4.10b) yields the quadratic
characteristic equation for $\lambda_1$:
$(\lambda_1 + i\mu_1 c_g(\mu_0+n))(\lambda_1 + i\mu_1 c_g(\mu_0+m)) +
\sigma^2(\mu_0+n)(\mu_0+m) = 0$. -/
theorem firstOrderSolvable_imp_char_eq {β σ μ₀ μ₁ : ℝ} {m n : ℤ} {lam₁ γ₀ : ℂ}
    (hsolv : IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀) :
    (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0 := by
  rcases hsolv with ⟨hn, hm⟩
  rw [firstOrderSecularN_def] at hn; rw [firstOrderSecularM_def] at hm
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  linear_combination
    (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) * hn +
      I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * hm +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) * hI2

/-- Completing the square on the quadratic characteristic equation for $\lambda_1$. -/
theorem firstOrderCharEq_completing_square (β σ μ₀ μ₁ : ℝ) (m n : ℤ) (lam₁ : ℂ) :
    (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0 ↔
    (lam₁ + I * (μ₁ : ℂ) * (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ)) ^ 2 =
      ((-μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) : ℝ) : ℂ) := by
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hdiff :
      (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
          (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
        (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) =
      (lam₁ + I * (μ₁ : ℂ) * (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ)) ^ 2 -
        ((-μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
          σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    linear_combination
      -(μ₁ : ℂ) ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 * hI2
  rw [hdiff, sub_eq_zero]

/-- The radicand $-\mu_1^2 \left[\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right]^2 -
\sigma^2(\mu_0+m)(\mu_0+n)$ under the square root in the $O(\varepsilon)$ eigenvalue correction
$\lambda_1$ (equation (4.11a)). -/
noncomputable def firstOrderRadicand (β σ μ₀ μ₁ : ℝ) (m n : ℤ) : ℝ :=
  -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
    σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))

theorem firstOrderRadicand_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderRadicand β σ μ₀ μ₁ m n =
      -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by rfl

/-- The positive real part $\lambda_{1,r}(\mu_1) = \sqrt{\text{radicand}}$ of the unstable branch
of $\lambda_1$ (equation (4.11a)). -/
noncomputable def firstOrderLambda1Re (β σ μ₀ μ₁ : ℝ) (m n : ℤ) : ℝ :=
  Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n)

theorem firstOrderLambda1Re_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderLambda1Re β σ μ₀ μ₁ m n = Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) := by rfl

/-- The imaginary part $\lambda_{1,i}(\mu_1) = -\mu_1 \frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}$ of
$\lambda_1$ (equation (4.11a)). -/
noncomputable def firstOrderLambda1Im (β μ₀ μ₁ : ℝ) (m n : ℤ) : ℝ :=
  -μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2)

theorem firstOrderLambda1Im_def (β μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderLambda1Im β μ₀ μ₁ m n =
      -μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) := by rfl

/-- The unstable ($+$) branch of the first-order eigenvalue correction $\lambda_{1,+}$ (4.11a). -/
noncomputable def firstOrderLambda1Plus (β σ μ₀ μ₁ : ℝ) (m n : ℤ) : ℂ :=
  (firstOrderLambda1Re β σ μ₀ μ₁ m n : ℂ) + I * (firstOrderLambda1Im β μ₀ μ₁ m n : ℂ)

theorem firstOrderLambda1Plus_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderLambda1Plus β σ μ₀ μ₁ m n =
      (firstOrderLambda1Re β σ μ₀ μ₁ m n : ℂ) + I * (firstOrderLambda1Im β μ₀ μ₁ m n : ℂ) := by rfl

/-- The stable ($-$) branch of the first-order eigenvalue correction $\lambda_{1,-}$ (4.11a). -/
noncomputable def firstOrderLambda1Minus (β σ μ₀ μ₁ : ℝ) (m n : ℤ) : ℂ :=
  -(firstOrderLambda1Re β σ μ₀ μ₁ m n : ℂ) + I * (firstOrderLambda1Im β μ₀ μ₁ m n : ℂ)

theorem firstOrderLambda1Minus_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderLambda1Minus β σ μ₀ μ₁ m n =
      -(firstOrderLambda1Re β σ μ₀ μ₁ m n : ℂ) + I * (firstOrderLambda1Im β μ₀ μ₁ m n : ℂ) := by
  rfl

@[simp]
theorem firstOrderLambda1Plus_re (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Plus β σ μ₀ μ₁ m n).re = firstOrderLambda1Re β σ μ₀ μ₁ m n := by
  rw [firstOrderLambda1Plus_def]; simp

@[simp]
theorem firstOrderLambda1Plus_im (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Plus β σ μ₀ μ₁ m n).im = firstOrderLambda1Im β μ₀ μ₁ m n := by
  rw [firstOrderLambda1Plus_def]; simp

@[simp]
theorem firstOrderLambda1Minus_re (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Minus β σ μ₀ μ₁ m n).re = -firstOrderLambda1Re β σ μ₀ μ₁ m n := by
  rw [firstOrderLambda1Minus_def]; simp

@[simp]
theorem firstOrderLambda1Minus_im (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Minus β σ μ₀ μ₁ m n).im = firstOrderLambda1Im β μ₀ μ₁ m n := by
  rw [firstOrderLambda1Minus_def]; simp

/-- The leading-order eigenfunction ratio $\gamma_0 = \frac{i\sigma(\mu_0+m)}{\lambda_1 +
i\mu_1 c_g(\mu_0+m)}$ determined at $O(\varepsilon)$ (equation (4.11b)). -/
noncomputable def firstOrderGamma0 (β σ μ₀ μ₁ : ℝ) (m : ℤ) (lam₁ : ℂ) : ℂ :=
  (I * (σ : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)) /
    (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ))

theorem firstOrderGamma0_def (β σ μ₀ μ₁ : ℝ) (m : ℤ) (lam₁ : ℂ) :
    firstOrderGamma0 β σ μ₀ μ₁ m lam₁ =
      (I * (σ : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)) /
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) := by rfl

/-- Any $\lambda_1$ satisfying the quadratic characteristic equation with nonzero denominator
$\lambda_1 + i\mu_1 c_g(\mu_0+m) \neq 0$, paired with $\gamma_0(\lambda_1)$ from (4.11b), solves
the $O(\varepsilon)$ Fredholm solvability system (4.10a)–(4.10b). -/
theorem isFirstOrderSolvable_of_char_eq {β σ μ₀ μ₁ : ℝ} {m n : ℤ} {lam₁ : ℂ}
    (hchar : (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0)
    (hdenom : lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ) ≠ 0) :
    IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ (firstOrderGamma0 β σ μ₀ μ₁ m lam₁) := by
  rw [isFirstOrderSolvable_iff, firstOrderSecularN_def, firstOrderSecularM_def,
    firstOrderGamma0_def]
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  refine ⟨?_, div_mul_cancel₀ _ hdenom ▸ sub_self _⟩
  field_simp [hdenom]
  linear_combination hchar - (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) *
    ((μ₀ + (m : ℝ) : ℝ) : ℂ) * hI2

/-- Both branches $\lambda_{1,+}$ and $\lambda_{1,-}$ satisfy the quadratic characteristic equation
whenever `0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n`. -/
theorem firstOrderLambda1Plus_char_eq {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    (firstOrderLambda1Plus β σ μ₀ μ₁ m n +
        I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
      (firstOrderLambda1Plus β σ μ₀ μ₁ m n +
        I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0 := by
  rw [firstOrderCharEq_completing_square, firstOrderLambda1Plus_def, firstOrderLambda1Re_def,
    firstOrderLambda1Im_def]
  have hsq := Real.sq_sqrt hrad
  have hsum : ((Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) : ℂ) +
      I * ((-μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) : ℝ) : ℂ) +
      I * (μ₁ : ℂ) * (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ)) =
      (Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) : ℂ) := by push_cast; ring
  rw [hsum]
  exact_mod_cast (by rw [hsq, firstOrderRadicand_def] :
    Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) ^ 2 = _)

theorem firstOrderLambda1Minus_char_eq {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    (firstOrderLambda1Minus β σ μ₀ μ₁ m n +
        I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
      (firstOrderLambda1Minus β σ μ₀ μ₁ m n +
        I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) +
      (σ : ℂ) ^ 2 * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0 := by
  rw [firstOrderCharEq_completing_square, firstOrderLambda1Minus_def, firstOrderLambda1Re_def,
    firstOrderLambda1Im_def]
  have hsq := Real.sq_sqrt hrad
  have hsum : (-(Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) : ℂ) +
      I * ((-μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) : ℝ) : ℂ) +
      I * (μ₁ : ℂ) * (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ)) =
      -(Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) : ℂ) := by push_cast; ring
  rw [hsum, neg_sq]
  exact_mod_cast (by rw [hsq, firstOrderRadicand_def] :
    Real.sqrt (firstOrderRadicand β σ μ₀ μ₁ m n) ^ 2 = _)

/-! ## Section 4.1.4: Floquet Instability Interval, Most Unstable Eigenvalue, and Ellipse -/

/-- The Floquet parameterization half-width
$M_1 = \frac{2|\sigma|\sqrt{-(\mu_0+m)(\mu_0+n)}}{|c_g(\mu_0+m) - c_g(\mu_0+n)|}$
at $O(\varepsilon)$ (equation (4.12)). -/
noncomputable def firstOrderFloquetHalfWidth (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  (2 * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))) /
    |kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))|

theorem firstOrderFloquetHalfWidth_def (β σ μ₀ : ℝ) (m n : ℤ) :
    firstOrderFloquetHalfWidth β σ μ₀ m n =
      (2 * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))) /
        |kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))| := by
  rfl

/-- Remark (lines 329–330): when $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$, $\sigma \neq 0$, and the
collided modes have opposite Krein signatures $(\mu_0 + m)(\mu_0 + n) < 0$, the Floquet half-width
$M_1$ is strictly positive. -/
theorem firstOrderFloquetHalfWidth_pos {β σ μ₀ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 < firstOrderFloquetHalfWidth β σ μ₀ m n := by
  rw [firstOrderFloquetHalfWidth_def]
  have h1 : 0 < |σ| := abs_pos.mpr hσ
  have h2 : 0 < Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) :=
    Real.sqrt_pos.mpr (neg_pos.mpr hkrein)
  have h3 : 0 < |kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))| := abs_pos.mpr (sub_ne_zero.mpr hcg)
  positivity

/-- Algebraic identity relating `firstOrderRadicand` to $M_1^2 - \mu_1^2$. -/
theorem firstOrderRadicand_eq_mul_sq_sub_sq {β σ μ₀ : ℝ} (μ₁ : ℝ) {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) ≤ 0) :
    firstOrderRadicand β σ μ₀ μ₁ m n =
      ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 *
        (firstOrderFloquetHalfWidth β σ μ₀ m n ^ 2 - μ₁ ^ 2) := by
  have hdiff_ne := sub_ne_zero.mpr hcg
  have hsq_sqrt := Real.sq_sqrt (neg_nonneg.mpr hkrein)
  have hM1_sq : firstOrderFloquetHalfWidth β σ μ₀ m n ^ 2 =
      (2 * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))) ^ 2 /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 := by
    rw [firstOrderFloquetHalfWidth_def, div_pow, sq_abs]
  have hnum_sq : (2 * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))) ^ 2 =
      4 * σ ^ 2 * (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by
    rw [mul_pow, mul_pow, sq_abs, hsq_sqrt]; ring
  rw [hM1_sq, hnum_sq, firstOrderRadicand_def]; field_simp [hdiff_ne]; ring

/-- The radicand of $\lambda_1$ is strictly positive if and only if $|\mu_1| < M_1$
(equivalently $\mu_1 \in (-M_1, M_1)$, lines 319–324). -/
theorem firstOrderRadicand_pos_iff {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 < firstOrderRadicand β σ μ₀ μ₁ m n ↔ |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n := by
  rw [firstOrderRadicand_eq_mul_sq_sub_sq μ₁ hcg (le_of_lt hkrein)]
  have hfac_pos : 0 < ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
  rw [mul_pos_iff_of_pos_left hfac_pos, sub_pos, sq_lt_sq,
    abs_of_pos (firstOrderFloquetHalfWidth_pos hcg hσ hkrein)]

/-- The radicand of $\lambda_1$ is nonnegative if and only if $|\mu_1| \le M_1$. -/
theorem firstOrderRadicand_nonneg_iff {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n ↔ |μ₁| ≤ firstOrderFloquetHalfWidth β σ μ₀ m n := by
  rw [firstOrderRadicand_eq_mul_sq_sub_sq μ₁ hcg (le_of_lt hkrein)]
  have hfac_pos : 0 < ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
  rw [mul_nonneg_iff_of_pos_left hfac_pos, sub_nonneg, sq_le_sq,
    abs_of_pos (firstOrderFloquetHalfWidth_pos hcg hσ hkrein)]

/-- For $\mu_1 \in (-M_1, M_1)$, the unstable eigenvalue branch $\lambda_{1,+}$ has strictly
positive real part, establishing spectral instability at $O(\varepsilon)$. -/
theorem firstOrderLambda1Plus_re_pos {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hμ₁ : |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n) :
    0 < (firstOrderLambda1Plus β σ μ₀ μ₁ m n).re := by
  rw [firstOrderLambda1Plus_re, firstOrderLambda1Re_def]
  exact Real.sqrt_pos.mpr ((firstOrderRadicand_pos_iff hcg hσ hkrein).mpr hμ₁)

/-- Remark (lines 329–330): for $\mu_1 \in (-M_1, M_1)$, the denominator
$\lambda_{1,\pm} + i\mu_1 c_g(\mu_0+m)$ of $\gamma_0$ has nonzero real part (equal to
$\pm\mathrm{Re}(\lambda_{1,+})$), and is therefore nonzero. -/
theorem firstOrderGamma0_denom_re_plus (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Plus β σ μ₀ μ₁ m n +
      I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)).re =
    firstOrderLambda1Re β σ μ₀ μ₁ m n := by rw [firstOrderLambda1Plus_def]; simp

theorem firstOrderGamma0_denom_re_minus (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    (firstOrderLambda1Minus β σ μ₀ μ₁ m n +
      I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)).re =
    -firstOrderLambda1Re β σ μ₀ μ₁ m n := by rw [firstOrderLambda1Minus_def]; simp

theorem firstOrderGamma0_denom_ne_zero_plus {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hμ₁ : |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n) :
    firstOrderLambda1Plus β σ μ₀ μ₁ m n +
      I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [firstOrderGamma0_denom_re_plus, Complex.zero_re] at hre
  have hpos := firstOrderLambda1Plus_re_pos hcg hσ hkrein hμ₁
  rw [firstOrderLambda1Plus_re] at hpos; linarith

theorem firstOrderGamma0_denom_ne_zero_minus {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hμ₁ : |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n) :
    firstOrderLambda1Minus β σ μ₀ μ₁ m n +
      I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [firstOrderGamma0_denom_re_minus, Complex.zero_re] at hre
  have hpos := firstOrderLambda1Plus_re_pos hcg hσ hkrein hμ₁
  rw [firstOrderLambda1Plus_re] at hpos; linarith

/-- For every $\mu_1 \in (-M_1, M_1)$, both branches $(\lambda_{1,\pm}, \gamma_0(\lambda_{1,\pm}))$
defined in (4.11a)–(4.11b) solve the Fredholm solvability system (4.10a)–(4.10b). -/
theorem isFirstOrderSolvable_plus_of_abs_lt {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hμ₁ : |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n) :
    IsFirstOrderSolvable β σ μ₀ μ₁ m n (firstOrderLambda1Plus β σ μ₀ μ₁ m n)
      (firstOrderGamma0 β σ μ₀ μ₁ m (firstOrderLambda1Plus β σ μ₀ μ₁ m n)) :=
  isFirstOrderSolvable_of_char_eq
    (firstOrderLambda1Plus_char_eq (le_of_lt ((firstOrderRadicand_pos_iff hcg hσ hkrein).mpr hμ₁)))
    (firstOrderGamma0_denom_ne_zero_plus hcg hσ hkrein hμ₁)

theorem isFirstOrderSolvable_minus_of_abs_lt {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hμ₁ : |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n) :
    IsFirstOrderSolvable β σ μ₀ μ₁ m n (firstOrderLambda1Minus β σ μ₀ μ₁ m n)
      (firstOrderGamma0 β σ μ₀ μ₁ m (firstOrderLambda1Minus β σ μ₀ μ₁ m n)) :=
  isFirstOrderSolvable_of_char_eq
    (firstOrderLambda1Minus_char_eq
      (le_of_lt ((firstOrderRadicand_pos_iff hcg hσ hkrein).mpr hμ₁)))
    (firstOrderGamma0_denom_ne_zero_minus hcg hσ hkrein hμ₁)

/-- The $O(\varepsilon)$ Floquet instability interval
$(\mu_0 - \varepsilon M_1, \mu_0 + \varepsilon M_1)$ parameterizing the $\Delta n = 1$
high-frequency isola (equation (4.13)). -/
noncomputable def firstOrderFloquetInterval (β σ μ₀ ε : ℝ) (m n : ℤ) : Set ℝ :=
  Set.Ioo (μ₀ - ε * firstOrderFloquetHalfWidth β σ μ₀ m n)
    (μ₀ + ε * firstOrderFloquetHalfWidth β σ μ₀ m n)

theorem firstOrderFloquetInterval_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    firstOrderFloquetInterval β σ μ₀ ε m n =
      Set.Ioo (μ₀ - ε * firstOrderFloquetHalfWidth β σ μ₀ m n)
        (μ₀ + ε * firstOrderFloquetHalfWidth β σ μ₀ m n) := by rfl

/-- For $\varepsilon > 0$, $\mu = \mu_0 + \varepsilon \mu_1$ lies in the $O(\varepsilon)$ Floquet
instability interval (4.13) if and only if $|\mu_1| < M_1$. -/
theorem mem_firstOrderFloquetInterval_iff {β σ μ₀ μ₁ ε : ℝ} (hε : 0 < ε) (m n : ℤ) :
    μ₀ + ε * μ₁ ∈ firstOrderFloquetInterval β σ μ₀ ε m n ↔
      |μ₁| < firstOrderFloquetHalfWidth β σ μ₀ m n := by
  rw [firstOrderFloquetInterval_def, Set.mem_Ioo, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ε * (-firstOrderFloquetHalfWidth β σ μ₀ m n) < ε * μ₁ := by linarith
    have h2' : ε * μ₁ < ε * firstOrderFloquetHalfWidth β σ μ₀ m n := by linarith
    exact ⟨lt_of_mul_lt_mul_left h1' (le_of_lt hε), lt_of_mul_lt_mul_left h2' (le_of_lt hε)⟩
  · rintro ⟨h1, h2⟩
    have h1' := mul_lt_mul_of_pos_left h1 hε
    have h2' := mul_lt_mul_of_pos_left h2 hε
    exact ⟨by linarith, by linarith⟩

/-- At $\mu_1 = 0$, the real part of $\lambda_{1,+}$ evaluates to
$|\sigma|\sqrt{-(\mu_0+m)(\mu_0+n)}$ (lines 330–337). -/
theorem firstOrderLambda1Re_zero (β σ μ₀ : ℝ) (m n : ℤ) :
    firstOrderLambda1Re β σ μ₀ 0 m n =
      |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by
  rw [firstOrderLambda1Re_def, firstOrderRadicand_def]
  have h1 : -(0 : ℝ) ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
      σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) =
      σ ^ 2 * (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs]

/-- For all $\mu_1$, $\lambda_{1,r}(\mu_1)$ is bounded above by its value at $\mu_1 = 0$, so
$\mu_1 = 0$ (corresponding to $\mu_* = \mu_0 + O(\varepsilon^2)$, equation (4.14)) maximizes the
growth rate of the $\Delta n = 1$ instability. -/
theorem firstOrderLambda1Re_le_zero (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderLambda1Re β σ μ₀ μ₁ m n ≤ firstOrderLambda1Re β σ μ₀ 0 m n := by
  rw [firstOrderLambda1Re_def, firstOrderLambda1Re_def]
  apply Real.sqrt_le_sqrt
  rw [firstOrderRadicand_def, firstOrderRadicand_def]
  have hnonneg : 0 ≤ μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 := by positivity
  linarith

/-- Moreover, the maximum of $\lambda_{1,r}(\mu_1)$ at $\mu_1 = 0$ is strict: for any
$\mu_1 \neq 0$, $\lambda_{1,r}(\mu_1) < \lambda_{1,r}(0)$. -/
theorem firstOrderLambda1Re_lt_zero {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) (hμ₁ : μ₁ ≠ 0) :
    firstOrderLambda1Re β σ μ₀ μ₁ m n < firstOrderLambda1Re β σ μ₀ 0 m n := by
  rw [firstOrderLambda1Re_def, firstOrderLambda1Re_def]
  have hrad0_pos : 0 < firstOrderRadicand β σ μ₀ 0 m n := by
    rw [firstOrderRadicand_def]
    have h1 := sq_pos_of_ne_zero hσ; have h2 := neg_pos.mpr hkrein; nlinarith
  have hlt : firstOrderRadicand β σ μ₀ μ₁ m n < firstOrderRadicand β σ μ₀ 0 m n := by
    rw [firstOrderRadicand_def, firstOrderRadicand_def]
    have h1 := sq_pos_of_ne_zero hμ₁
    have h2 := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
    have hpos : 0 < μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 := by positivity
    linarith
  by_cases hrad : 0 < firstOrderRadicand β σ μ₀ μ₁ m n
  · exact Real.sqrt_lt_sqrt (le_of_lt hrad) hlt
  · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hrad)]; exact Real.sqrt_pos.mpr hrad0_pos

/-- Leading-order real part $\lambda_{*,r} = \varepsilon |\sigma| \sqrt{-(\mu_0+m)(\mu_0+n)}$ of
the most unstable eigenvalue on the $\Delta n = 1$ high-frequency isola (equation (4.15a)). -/
noncomputable def mostUnstableRe1 (σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  ε * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))

theorem mostUnstableRe1_def (σ μ₀ ε : ℝ) (m n : ℤ) :
    mostUnstableRe1 σ μ₀ ε m n =
      ε * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl

/-- Leading-order imaginary part $\lambda_{*,i} = -\Omega(\mu_0 + n)$ of the most unstable
eigenvalue on the $\Delta n = 1$ high-frequency isola at $O(\varepsilon)$ (equation (4.15b)). -/
def mostUnstableIm1 (β μ₀ : ℝ) (n : ℤ) : ℝ := -kawaharaOmega β (μ₀ + (n : ℝ))

theorem mostUnstableIm1_def (β μ₀ : ℝ) (n : ℤ) :
    mostUnstableIm1 β μ₀ n = -kawaharaOmega β (μ₀ + (n : ℝ)) := by rfl

/-- Semi-axis $a_1 = \varepsilon |\sigma| \sqrt{-(\mu_0+m)(\mu_0+n)}$ of the $O(\varepsilon)$
asymptotic ellipse for the $\Delta n = 1$ high-frequency isola (equation (4.17a)). -/
noncomputable def firstOrderEllipseSemiMajor (σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  ε * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))

theorem firstOrderEllipseSemiMajor_def (σ μ₀ ε : ℝ) (m n : ℤ) :
    firstOrderEllipseSemiMajor σ μ₀ ε m n =
      ε * |σ| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl

/-- Semi-axis $b_1 = a_1 \left|\frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{c_g(\mu_0+m)-c_g(\mu_0+n)}\right|$
of the $O(\varepsilon)$ asymptotic ellipse for the $\Delta n = 1$ high-frequency isola
(equation (4.17b)). -/
noncomputable def firstOrderEllipseSemiMinor (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  firstOrderEllipseSemiMajor σ μ₀ ε m n *
    |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))|

theorem firstOrderEllipseSemiMinor_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    firstOrderEllipseSemiMinor β σ μ₀ ε m n =
      firstOrderEllipseSemiMajor σ μ₀ ε m n *
        |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| := by
  rfl

/-- Elimination of $\mu_1$ between the real and imaginary parts of $\lambda_1$ (the unscaled
version of the asymptotic ellipse identity (4.16)). -/
theorem firstOrderLambda1_ellipse_identity {β σ μ₀ μ₁ : ℝ} {m n : ℤ}
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_sum : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    firstOrderLambda1Re β σ μ₀ μ₁ m n ^ 2 +
      firstOrderLambda1Im β μ₀ μ₁ m n ^ 2 /
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2 =
      -σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  have hdiff_ne := sub_ne_zero.mpr hcg_sub
  rw [firstOrderLambda1Re_def, Real.sq_sqrt hrad, firstOrderRadicand_def, firstOrderLambda1Im_def]
  field_simp [hcg_sum, hdiff_ne]; ring

/-- The $O(\varepsilon)$ asymptotic ellipse equation (4.16): for any $\mu_1$ with nonnegative
radicand (i.e. $|\mu_1| \le M_1$) and $\varepsilon \neq 0$, setting
$\lambda_r = \varepsilon \lambda_{1,r}(\mu_1)$ and
$\lambda_i = -\Omega(\mu_0 + n) + \varepsilon \lambda_{1,i}(\mu_1)$ yields
$$\frac{\lambda_r^2}{\varepsilon^2} +
\frac{(\lambda_i + \Omega(\mu_0 + n))^2}{\varepsilon^2 \left(\frac{c_g(\mu_0+m)+c_g(\mu_0+n)}
{c_g(\mu_0+m)-c_g(\mu_0+n)}\right)^2} = -\sigma^2(\mu_0 + m)(\mu_0 + n).$$ -/
theorem firstOrderAsymptoticEllipse_raw {β σ μ₀ μ₁ ε : ℝ} {m n : ℤ} (hε : ε ≠ 0)
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_sum : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    let lam_r := ε * firstOrderLambda1Re β σ μ₀ μ₁ m n
    let lam_i := -kawaharaOmega β (μ₀ + (n : ℝ)) + ε * firstOrderLambda1Im β μ₀ μ₁ m n
    lam_r ^ 2 / ε ^ 2 +
      (lam_i + kawaharaOmega β (μ₀ + (n : ℝ))) ^ 2 /
        (ε ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
      -σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  dsimp only
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have h1 : (ε * firstOrderLambda1Re β σ μ₀ μ₁ m n) ^ 2 / ε ^ 2 =
      firstOrderLambda1Re β σ μ₀ μ₁ m n ^ 2 := by rw [mul_pow, mul_div_cancel_left₀ _ hε2]
  have h2 : (-kawaharaOmega β (μ₀ + (n : ℝ)) + ε * firstOrderLambda1Im β μ₀ μ₁ m n +
      kawaharaOmega β (μ₀ + (n : ℝ))) = ε * firstOrderLambda1Im β μ₀ μ₁ m n := by ring
  rw [h1, h2, mul_pow, mul_div_mul_left _ _ hε2]
  exact firstOrderLambda1_ellipse_identity hcg_sub hcg_sum hrad

/-- Normalized form of the $O(\varepsilon)$ asymptotic ellipse equation (4.16)–(4.17b):
$$\frac{\lambda_r^2}{a_1^2} + \frac{(\lambda_i + \Omega(\mu_0 + n))^2}{b_1^2} = 1.$$ -/
theorem firstOrderAsymptoticEllipse_canonical {β σ μ₀ μ₁ ε : ℝ} {m n : ℤ} (hε : ε ≠ 0)
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_sum : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hrad : 0 ≤ firstOrderRadicand β σ μ₀ μ₁ m n) :
    let lam_r := ε * firstOrderLambda1Re β σ μ₀ μ₁ m n
    let lam_i := -kawaharaOmega β (μ₀ + (n : ℝ)) + ε * firstOrderLambda1Im β μ₀ μ₁ m n
    lam_r ^ 2 / firstOrderEllipseSemiMajor σ μ₀ ε m n ^ 2 +
      (lam_i + kawaharaOmega β (μ₀ + (n : ℝ))) ^ 2 /
        firstOrderEllipseSemiMinor β σ μ₀ ε m n ^ 2 = 1 := by
  dsimp only
  have ha1_sq : firstOrderEllipseSemiMajor σ μ₀ ε m n ^ 2 =
      ε ^ 2 * (-σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) := by
    rw [firstOrderEllipseSemiMajor_def, mul_pow, mul_pow, sq_abs,
      Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hkrein))]; ring
  have hb1_sq : firstOrderEllipseSemiMinor β σ μ₀ ε m n ^ 2 =
      (ε ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) *
        (-σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) := by
    rw [firstOrderEllipseSemiMinor_def, mul_pow, ha1_sq, sq_abs]; ring
  have hraw := firstOrderAsymptoticEllipse_raw hε hcg_sub hcg_sum hrad
  dsimp only at hraw
  have hrhs_ne : -σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) ≠ 0 := by
    have h1 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have h2 : 0 < -((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) := neg_pos.mpr hkrein
    nlinarith
  rw [ha1_sq, hb1_sq, div_mul_eq_div_div ((ε * firstOrderLambda1Re β σ μ₀ μ₁ m n) ^ 2),
    div_mul_eq_div_div ((-kawaharaOmega β (μ₀ + (n : ℝ)) +
      ε * firstOrderLambda1Im β μ₀ μ₁ m n + kawaharaOmega β (μ₀ + (n : ℝ))) ^ 2),
    ← add_div, hraw, div_self hrhs_ne]

end Papers.arxiv_2101_06601
