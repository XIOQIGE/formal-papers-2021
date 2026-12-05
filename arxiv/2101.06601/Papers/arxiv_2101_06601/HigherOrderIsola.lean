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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# $\Delta n = 1$ High-Frequency Instabilities at Higher Order

This module formalizes Section 5 of Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Section 5.1 (The $O(\varepsilon)$ Problem Revisited)**: The first-order eigenfunction
   correction $w_1(x) = Q_{n,n-1} e^{i(n-1)x} + \gamma_0 Q_{n,m+1} e^{i(m+1)x} + \gamma_1 e^{imx}$
   (5.1), verification that $(\mathcal{L}^{\mu_0}_0 - \lambda_0)$ maps its non-secular harmonics
   to the inhomogeneous terms $-i\sigma(\mu_0 + n - 1)e^{i(n-1)x}$ and
   $-i\sigma\gamma_0(\mu_0 + m + 1)e^{i(m+1)x}$ of (4.8) while annihilating $\gamma_1 e^{imx}$,
   and verification of the normalization $\widehat{w_1}_n = 0$.
2. **Section 5.2 (The $O(\varepsilon^2)$ Problem)**: The auxiliary coefficients
   $\mathcal{D}^N_{\mu_0}$, $\tilde{\mathcal{P}}^{N,k}_{\mu_0}$, and
   $\tilde{\mathcal{C}}^{N,k}_{\mu_2,\mu_1,\mu_0}$ (5.4a)–(5.4c), the $2 \times 2$ linear
   solvability system (5.3), the determinant identity $\det = 2\lambda_{1,r}$ (5.5), Cramer's rule
   formula $\lambda_2 = -\frac{i}{2\lambda_{1,r}}(\mathcal{A}\lambda_1 + i\mu_1\mathcal{B})$
   (5.6)–(5.7b), branch symmetry $\lambda_{2,+} = -\overline{\lambda_{2,-}}$, and the real and
   imaginary parts $\lambda_{2,r}$ and $\lambda_{2,i}$ (5.8a)–(5.8b).
3. **Section 5.3 (Determination of $\mu_2$: The Regular Curve Condition)**: The regular curve
   condition $-\frac{\mathcal{A}}{2}(c_g(\mu_0+m)+c_g(\mu_0+n)) + \mathcal{B} = 0$ at
   $\mu_1^2 = M_1^2$ (5.9)–(5.10), unique determination of the second-order Floquet shift $\mu_2$
   (5.11)–(5.12), and exact cancellation of the $\lambda_{1,r}$ denominator in $\lambda_{2,r}$ on
   $(-M_1, M_1)$.
4. **Section 5.4 (The Most Unstable Eigenvalue)**: The $O(\varepsilon)$ critical-point lemma
   $\mu_{*,1} = 0$ (5.14)–(5.15), the $O(\varepsilon^2)$ quartic critical-point equation (5.18),
   the perturbative expansion $\mu_{*,1} = \varepsilon \mu_{*,1,1}$ (5.19) and its closed-form
   solution (5.21), and the second-order asymptotic expansions $\mu_*$ (5.22) and $\lambda_*$
   (5.23).
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

/-! ## Section 5.1: The $O(\varepsilon)$ Problem Revisited -/

/-- The first-order eigenfunction profile $w_1(x)$ for $\Delta n = 1$ from (5.1):
$w_1(x) = Q_{n,n-1} e^{i(n-1)x} + \gamma_0 Q_{n,m+1} e^{i(m+1)x} + \gamma_1 e^{imx}$. -/
noncomputable def firstOrderEigenfunctionW1 (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) : ℂ :=
  (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
    γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) x +
    γ₁ * fourierMode (m : ℝ) x

theorem firstOrderEigenfunctionW1_def (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) :
    firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁ x =
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
        γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) x +
        γ₁ * fourierMode (m : ℝ) x := by rfl

/-- Action of the shifted unperturbed symbol $(\lambda^{\mu_0}_{0,M} - \lambda^{\mu_0}_{0,N})$ on
the mode-coupling coefficient $Q_{N,M}$ (4.23): whenever $\Omega(\mu_0 + M) \neq \Omega(\mu_0 + N)$,
$(\lambda^{\mu_0}_{0,M} - \lambda^{\mu_0}_{0,N}) Q_{N,M} = -i\sigma(\mu_0 + M)$. -/
private theorem unperturbedEigenvalue_sub_mul_modeCouplingQ (β σ μ₀ : ℝ) (N M : ℤ)
    (hΩ : kawaharaOmega β (μ₀ + (M : ℝ)) ≠ kawaharaOmega β (μ₀ + (N : ℝ))) :
    (unperturbedEigenvalue β μ₀ M - unperturbedEigenvalue β μ₀ N) *
        (modeCouplingQ β σ μ₀ N M : ℂ) =
      -I * (σ : ℂ) * ((μ₀ + (M : ℝ) : ℝ) : ℂ) := by
  have hsub_ne : (kawaharaOmega β (μ₀ + (M : ℝ)) - kawaharaOmega β (μ₀ + (N : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hΩ
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, modeCouplingQ_def]
  push_cast
  calc (-I * (kawaharaOmega β (μ₀ + (M : ℝ)) : ℂ) -
          -I * (kawaharaOmega β (μ₀ + (N : ℝ)) : ℂ)) *
        ((σ : ℂ) * ((μ₀ + (M : ℝ) : ℂ)) /
          ((kawaharaOmega β (μ₀ + (M : ℝ)) : ℂ) - (kawaharaOmega β (μ₀ + (N : ℝ)) : ℂ)))
      = -I * (σ : ℂ) * ((μ₀ + (M : ℝ) : ℂ)) *
        (((kawaharaOmega β (μ₀ + (M : ℝ)) : ℂ) - (kawaharaOmega β (μ₀ + (N : ℝ)) : ℂ)) /
          ((kawaharaOmega β (μ₀ + (M : ℝ)) : ℂ) - (kawaharaOmega β (μ₀ + (N : ℝ)) : ℂ))) := by
        ring
    _ = -I * (σ : ℂ) * ((μ₀ + (M : ℝ) : ℂ)) := by
        rw [div_self hsub_ne, mul_one]

/-- Modal verification that $w_1(x)$ in (5.1) solves the non-secular and homogeneous parts of the
$O(\varepsilon)$ problem (4.8). -/
theorem firstOrderEigenfunctionW1_solves_modal_system (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ)
    (hcol : kawaharaOmega β (μ₀ + (n : ℝ)) = kawaharaOmega β (μ₀ + (m : ℝ)))
    (hΩ_nm1 : kawaharaOmega β (μ₀ + ((n - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (hΩ_mp1 : kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) :
    (unperturbedEigenvalue β μ₀ (n - 1) - unperturbedEigenvalue β μ₀ n) *
        (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) =
      -I * (σ : ℂ) * ((μ₀ + ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ) ∧
    (unperturbedEigenvalue β μ₀ (m + 1) - unperturbedEigenvalue β μ₀ n) *
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) =
      -I * (σ : ℂ) * γ₀ * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ) ∧
    (unperturbedEigenvalue β μ₀ m - unperturbedEigenvalue β μ₀ n) * γ₁ = 0 := by
  refine ⟨unperturbedEigenvalue_sub_mul_modeCouplingQ β σ μ₀ n (n - 1) hΩ_nm1, ?_, ?_⟩
  · calc (unperturbedEigenvalue β μ₀ (m + 1) - unperturbedEigenvalue β μ₀ n) *
          (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ))
        = γ₀ * ((unperturbedEigenvalue β μ₀ (m + 1) - unperturbedEigenvalue β μ₀ n) *
            (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) := by ring
      _ = γ₀ * (-I * (σ : ℂ) * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ)) := by
          rw [unperturbedEigenvalue_sub_mul_modeCouplingQ β σ μ₀ n (m + 1) hΩ_mp1]
      _ = -I * (σ : ℂ) * γ₀ * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ) := by ring
  · rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, hcol, sub_self, zero_mul]

/-! ## Section 5.2: The $O(\varepsilon^2)$ Problem, Determinant, and Cramer's Rule -/

/-- The dispersion curvature coefficient
$\mathcal{D}^N_{\mu_0} = 3(\mu_0 + N) - 10\beta(\mu_0 + N)^3$ from (5.4c). -/
def higherOrderDispersionD (β μ₀ : ℝ) (N : ℤ) : ℝ :=
  3 * (μ₀ + (N : ℝ)) - 10 * β * (μ₀ + (N : ℝ)) ^ 3

theorem higherOrderDispersionD_def (β μ₀ : ℝ) (N : ℤ) :
    higherOrderDispersionD β μ₀ N =
      3 * (μ₀ + (N : ℝ)) - 10 * β * (μ₀ + (N : ℝ)) ^ 3 := by rfl

/-- The group velocity derivative $c_g'(\mu_0 + N) = \Omega''(\mu_0 + N)$ satisfies
$c_g'(\mu_0 + N) = 2 \mathcal{D}^N_{\mu_0}$. -/
theorem hasDerivAt_kawaharaGroupVelocity (β μ₀ : ℝ) (N : ℤ) :
    HasDerivAt (kawaharaGroupVelocity β)
      (2 * higherOrderDispersionD β μ₀ N) (μ₀ + (N : ℝ)) := by
  have heq : kawaharaGroupVelocity β = fun k : ℝ => -(1 - β) + 3 * k ^ 2 - 5 * β * k ^ 4 := by
    ext k; exact kawaharaGroupVelocity_def β k
  rw [heq, higherOrderDispersionD_def]
  set k : ℝ := μ₀ + (N : ℝ)
  have h1 : HasDerivAt (fun x : ℝ => -(1 - β) + 3 * x ^ 2) (0 + 3 * ((2 : ℕ) * k ^ (2 - 1))) k :=
    (hasDerivAt_const k (-(1 - β))).add ((hasDerivAt_pow 2 k).const_mul 3)
  have h2 : HasDerivAt (fun x : ℝ => 5 * β * x ^ 4) ((5 * β) * ((4 : ℕ) * k ^ (4 - 1))) k :=
    (hasDerivAt_pow 4 k).const_mul (5 * β)
  convert h1.sub h2 using 1
  push_cast
  ring

theorem deriv_kawaharaGroupVelocity (β μ₀ : ℝ) (N : ℤ) :
    deriv (kawaharaGroupVelocity β) (μ₀ + (N : ℝ)) = 2 * higherOrderDispersionD β μ₀ N :=
  (hasDerivAt_kawaharaGroupVelocity β μ₀ N).deriv

/-- The Stokes-shift coupling coefficient
$\tilde{\mathcal{P}}^{N,k}_{\mu_0} =
  (\mu_0 + N)\left[\sigma(Q_{n,N+k} + 2\widehat{u_2}_0) + c_2\right]$ from (5.4b). -/
noncomputable def higherOrderShiftP (β σ μ₀ : ℝ) (n N k : ℤ) : ℝ :=
  (μ₀ + (N : ℝ)) *
    (σ * (modeCouplingQ β σ μ₀ n (N + k) + 2 * stokesU2Mode0 β σ) + stokesC2 β σ)

theorem higherOrderShiftP_def (β σ μ₀ : ℝ) (n N k : ℤ) :
    higherOrderShiftP β σ μ₀ n N k =
      (μ₀ + (N : ℝ)) *
        (σ * (modeCouplingQ β σ μ₀ n (N + k) + 2 * stokesU2Mode0 β σ) + stokesC2 β σ) := by rfl

/-- The combined second-order coefficient
$\tilde{\mathcal{C}}^{N,k}_{\mu_2,\mu_1,\mu_0} =
  \mu_2 c_g(\mu_0 + N) - \tilde{\mathcal{P}}^{N,k}_{\mu_0} + \mu_1^2 \mathcal{D}^N_{\mu_0}$
from (5.4a). -/
noncomputable def higherOrderCoeffC (β σ μ₀ μ₁ μ₂ : ℝ) (n N k : ℤ) : ℝ :=
  μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) -
    higherOrderShiftP β σ μ₀ n N k + μ₁ ^ 2 * higherOrderDispersionD β μ₀ N

theorem higherOrderCoeffC_def (β σ μ₀ μ₁ μ₂ : ℝ) (n N k : ℤ) :
    higherOrderCoeffC β σ μ₀ μ₁ μ₂ n N k =
      μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) -
        higherOrderShiftP β σ μ₀ n N k + μ₁ ^ 2 * higherOrderDispersionD β μ₀ N := by rfl

/-- The $2 \times 2$ linear solvability matrix from (5.3):
$\begin{pmatrix} 1 & -i\sigma(\mu_0 + n) \\
\gamma_0 & \lambda_1 + i\mu_1 c_g(\mu_0 + m) \end{pmatrix}$. -/
noncomputable def higherOrderSolvabilityMatrix (β σ μ₀ μ₁ : ℝ) (m n : ℤ)
    (γ₀ lam₁ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ);
     γ₀, lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)]

theorem higherOrderSolvabilityMatrix_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) (γ₀ lam₁ : ℂ) :
    higherOrderSolvabilityMatrix β σ μ₀ μ₁ m n γ₀ lam₁ =
      !![1, -I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ);
         γ₀, lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)] := by rfl

/-- **Determinant identity (5.5)**: Under the $O(\varepsilon)$ solvability condition (4.10a)
($\lambda_1 + i\mu_1 c_g(\mu_0 + n) - i\sigma\gamma_0(\mu_0 + n) = 0$) and the decomposition
$\lambda_1 = \lambda_{1,r} - i\mu_1 \frac{c_g(\mu_0 + m) + c_g(\mu_0 + n)}{2}$ (4.11a), the
determinant of the $O(\varepsilon^2)$ solvability matrix (5.3) equals $2\lambda_{1,r}$. -/
theorem det_higherOrderSolvabilityMatrix (β σ μ₀ μ₁ lam₁_r : ℝ) (m n : ℤ) (γ₀ lam₁ : ℂ)
    (hsolv_n : lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) -
      I * (σ : ℂ) * γ₀ * ((μ₀ + (n : ℝ) : ℝ) : ℂ) = 0)
    (hlam₁ : lam₁ = (lam₁_r : ℂ) - I * (μ₁ : ℂ) *
      (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ)) :
    (higherOrderSolvabilityMatrix β σ μ₀ μ₁ m n γ₀ lam₁).det = 2 * (lam₁_r : ℂ) := by
  rw [higherOrderSolvabilityMatrix_def, Matrix.det_fin_two_of]
  push_cast at hlam₁
  linear_combination -hsolv_n + 2 * hlam₁

/-- The sum coefficient $\mathcal{A} = \tilde{\mathcal{C}}^{m,1}_{\mu_2,\mu_1,\mu_0} +
\tilde{\mathcal{C}}^{n,-1}_{\mu_2,\mu_1,\mu_0}$ from (5.7a). -/
noncomputable def higherOrderCoeffA (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 + higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1)

theorem higherOrderCoeffA_def (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) :
    higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n =
      higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 + higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) := by rfl

/-- The cross group-velocity coefficient
$\mathcal{B} = c_g(\mu_0 + m)\tilde{\mathcal{C}}^{n,-1}_{\mu_2,\mu_1,\mu_0}
  + c_g(\mu_0 + n)\tilde{\mathcal{C}}^{m,1}_{\mu_2,\mu_1,\mu_0} - \sigma^2(2\mu_0 + m + n)$
from (5.7b). -/
noncomputable def higherOrderCoeffB (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  kawaharaGroupVelocity β (μ₀ + (m : ℝ)) * higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) +
    kawaharaGroupVelocity β (μ₀ + (n : ℝ)) * higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 -
    σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ))

theorem higherOrderCoeffB_def (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) :
    higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n =
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) * higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ)) * higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 -
        σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ)) := by rfl

/-- The second-order eigenvalue correction
$\lambda_2 = -\frac{i}{2\lambda_{1,r}}(\mathcal{A}\lambda_1 + i\mu_1\mathcal{B})$ from (5.6). -/
noncomputable def secondOrderEigenvalueLam2 (β σ μ₀ μ₁ μ₂ lam₁_r : ℝ) (m n : ℤ)
    (lam₁ : ℂ) : ℂ :=
  -(I / (2 * (lam₁_r : ℂ))) *
    ((higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n : ℂ) * lam₁ +
      I * (μ₁ : ℂ) * (higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n : ℂ))

theorem secondOrderEigenvalueLam2_def (β σ μ₀ μ₁ μ₂ lam₁_r : ℝ) (m n : ℤ) (lam₁ : ℂ) :
    secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n lam₁ =
      -(I / (2 * (lam₁_r : ℂ))) *
        ((higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n : ℂ) * lam₁ +
          I * (μ₁ : ℂ) * (higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n : ℂ)) := by rfl

/-- **Cramer's rule derivation of $\lambda_2$ (5.6)**: Any solution $(\lambda_2, \gamma_1)$ to the
$O(\varepsilon^2)$ linear solvability system (5.3), subject to the $O(\varepsilon)$ solvability
equations (4.10a)–(4.10b) and
$\lambda_1 = \lambda_{1,r} - i\mu_1\frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}$ with
$\lambda_{1,r} \neq 0$, satisfies
$\lambda_2 = -\frac{i}{2\lambda_{1,r}}(\mathcal{A}\lambda_1 + i\mu_1\mathcal{B})$. -/
theorem cramer_rule_secondOrderEigenvalueLam2 (β σ μ₀ μ₁ μ₂ lam₁_r : ℝ) (m n : ℤ)
    (γ₀ lam₁ lam₂ γ₁ : ℂ)
    (hsolv_n : lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) -
      I * (σ : ℂ) * γ₀ * ((μ₀ + (n : ℝ) : ℝ) : ℂ) = 0)
    (hsolv_m : γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) -
      I * (σ : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) = 0)
    (hlam₁ : lam₁ = (lam₁_r : ℂ) - I * (μ₁ : ℂ) *
      (((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2 : ℝ) : ℂ))
    (hrow1 : lam₂ - I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * γ₁ =
      I * ((σ : ℂ) * γ₀ * (μ₁ : ℂ) - (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) : ℂ)))
    (hrow2 : γ₀ * lam₂ +
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) * γ₁ =
      I * ((σ : ℂ) * (μ₁ : ℂ) - γ₀ * (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 : ℂ)))
    (hlam₁_r : lam₁_r ≠ 0) :
    lam₂ = secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n lam₁ := by
  have hlam_c : (lam₁_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₁_r
  have h2lam : (2 * (lam₁_r : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hlam_c
  have hmul : (2 * (lam₁_r : ℂ)) * lam₂ =
      -I * ((higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n : ℂ) * lam₁ +
        I * (μ₁ : ℂ) * (higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n : ℂ)) := by
    rw [higherOrderCoeffA_def, higherOrderCoeffB_def]
    push_cast
    push_cast at hsolv_n hsolv_m hlam₁ hrow1 hrow2
    linear_combination
      (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) * hrow1 +
      (I * (σ : ℂ) * ((μ₀ : ℂ) + (n : ℂ))) * hrow2 +
      (lam₂ + I * (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 : ℂ)) * hsolv_n +
      (I * (σ : ℂ) * (μ₁ : ℂ)) * hsolv_m -
      (2 * lam₂) * hlam₁
  rw [secondOrderEigenvalueLam2_def]
  apply mul_left_cancel₀ h2lam
  rw [hmul]
  field_simp [hlam_c]

/-- The real part
$\lambda_{2,r} = \frac{1}{2\lambda_{1,r}}(\mathcal{A}\lambda_{1,i} + \mu_1\mathcal{B})$
from (5.8a). -/
noncomputable def secondOrderRealPart (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ) : ℝ :=
  (higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n * lam₁_i + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n) /
    (2 * lam₁_r)

/-- The imaginary part $\lambda_{2,i} = -\frac{\mathcal{A}}{2}$ from (5.8b). -/
noncomputable def secondOrderImagPart (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  -higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2

theorem secondOrderRealPart_def (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ) :
    secondOrderRealPart β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n =
      (higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n * lam₁_i + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n) /
        (2 * lam₁_r) := by rfl

theorem secondOrderImagPart_def (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) :
    secondOrderImagPart β σ μ₀ μ₁ μ₂ m n = -higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2 := by rfl

/-- Decomposition of $\lambda_2$ (5.6) into its real and imaginary parts (5.8a)–(5.8b):
when $\lambda_1 = \lambda_{1,r} + i\lambda_{1,i}$ and $\lambda_{1,r} \neq 0$,
$\lambda_2 = \lambda_{2,r} + i\lambda_{2,i}$. -/
theorem secondOrderEigenvalueLam2_eq_re_add_im (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ)
    (hlam₁_r : lam₁_r ≠ 0) :
    secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n ((lam₁_r : ℂ) + I * (lam₁_i : ℂ)) =
      (secondOrderRealPart β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n : ℂ) +
        I * (secondOrderImagPart β σ μ₀ μ₁ μ₂ m n : ℂ) := by
  have hlam_c : (lam₁_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₁_r
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  rw [secondOrderEigenvalueLam2_def, secondOrderRealPart_def, secondOrderImagPart_def]
  push_cast
  field_simp [hlam_c]
  linear_combination
    (-((higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n : ℂ) * (lam₁_i : ℂ) +
      (μ₁ : ℂ) * (higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n : ℂ))) * hI2

@[simp]
theorem secondOrderEigenvalueLam2_re (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ)
    (hlam₁_r : lam₁_r ≠ 0) :
    (secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n
      ((lam₁_r : ℂ) + I * (lam₁_i : ℂ))).re =
        secondOrderRealPart β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n := by
  rw [secondOrderEigenvalueLam2_eq_re_add_im β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n hlam₁_r]
  simp

@[simp]
theorem secondOrderEigenvalueLam2_im (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ)
    (hlam₁_r : lam₁_r ≠ 0) :
    (secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n
      ((lam₁_r : ℂ) + I * (lam₁_i : ℂ))).im =
        secondOrderImagPart β σ μ₀ μ₁ μ₂ m n := by
  rw [secondOrderEigenvalueLam2_eq_re_add_im β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n hlam₁_r]
  simp

/-- Branch symmetry $\lambda_{2,+} = -\overline{\lambda_{2,-}}$ (Section 5.3, line 537):
replacing $\lambda_{1,r} \mapsto -\lambda_{1,r}$ negates the real part of $\lambda_2$ and preserves
its imaginary part. -/
theorem secondOrderEigenvalueLam2_branch_symm (β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i : ℝ) (m n : ℤ)
    (hlam₁_r : lam₁_r ≠ 0) :
    secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ lam₁_r m n ((lam₁_r : ℂ) + I * (lam₁_i : ℂ)) =
      -starRingEnd ℂ
        (secondOrderEigenvalueLam2 β σ μ₀ μ₁ μ₂ (-lam₁_r) m n
          (((-lam₁_r : ℝ) : ℂ) + I * (lam₁_i : ℂ))) := by
  have hneg : -lam₁_r ≠ 0 := neg_ne_zero.mpr hlam₁_r
  rw [secondOrderEigenvalueLam2_eq_re_add_im β σ μ₀ μ₁ μ₂ lam₁_r lam₁_i m n hlam₁_r,
    secondOrderEigenvalueLam2_eq_re_add_im β σ μ₀ μ₁ μ₂ (-lam₁_r) lam₁_i m n hneg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    secondOrderRealPart_def, secondOrderImagPart_def]
  push_cast
  ring

/-! ## Section 5.3: Determination of $\mu_2$ via the Regular Curve Condition -/

/-- The leading-order imaginary part
$\lambda_{1,i}(\mu_1) = -\mu_1 \frac{c_g(\mu_0 + m) + c_g(\mu_0 + n)}{2}$ from (4.11a). -/
noncomputable def firstOrderImagPart (β μ₀ μ₁ : ℝ) (m n : ℤ) : ℝ :=
  -μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2)

theorem firstOrderImagPart_def (β μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderImagPart β μ₀ μ₁ m n =
      -μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) := by rfl

/-- Reduction of the numerator $\mathcal{A}\lambda_{1,i} + \mu_1\mathcal{B}$ of $\lambda_{2,r}$
(5.8a) using (4.11a) to
$\mu_1 \left(-\frac{\mathcal{A}}{2}(c_g(\mu_0+m)+c_g(\mu_0+n)) + \mathcal{B}\right)$
(lines 546–551). -/
theorem numer_secondOrderRealPart_eq (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) :
    higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n * firstOrderImagPart β μ₀ μ₁ m n +
        μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n =
      μ₁ * (-(higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2) *
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
        higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n) := by
  rw [firstOrderImagPart_def]
  ring

/-- The regular-curve shift coefficient $\textrm{P}^{N,k}_{\mu_0}$ from (5.12):
$\textrm{P}^{N,k}_{\mu_0} = \tilde{\mathcal{P}}^{N,k}_{\mu_0} +
  \frac{4\sigma^2(\mu_0 + m)(\mu_0 + n)}{(c_g(\mu_0 + m) - c_g(\mu_0 + n))^2}
    \mathcal{D}^N_{\mu_0}$. -/
noncomputable def regularCurveShiftP (β σ μ₀ : ℝ) (m n N k : ℤ) : ℝ :=
  higherOrderShiftP β σ μ₀ n N k +
    (4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2) *
      higherOrderDispersionD β μ₀ N

theorem regularCurveShiftP_def (β σ μ₀ : ℝ) (m n N k : ℤ) :
    regularCurveShiftP β σ μ₀ m n N k =
      higherOrderShiftP β σ μ₀ n N k +
        (4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2) *
          higherOrderDispersionD β μ₀ N := by rfl

/-- The second-order Floquet exponent shift $\mu_2$ determined by the regular curve condition
(5.11):
$\mu_2 = \frac{\textrm{P}^{m,1}_{\mu_0} - \textrm{P}^{n,-1}_{\mu_0}}{c_g(\mu_0+m) - c_g(\mu_0+n)}
  - \frac{2\sigma^2(2\mu_0 + m + n)}{(c_g(\mu_0+m) - c_g(\mu_0+n))^2}$. -/
noncomputable def regularCurveMu2 (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  (regularCurveShiftP β σ μ₀ m n m 1 - regularCurveShiftP β σ μ₀ m n n (-1)) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) -
    (2 * σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2

theorem regularCurveMu2_def (β σ μ₀ : ℝ) (m n : ℤ) :
    regularCurveMu2 β σ μ₀ m n =
      (regularCurveShiftP β σ μ₀ m n m 1 - regularCurveShiftP β σ μ₀ m n n (-1)) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) -
        (2 * σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 := by rfl

/-- Fundamental algebraic identity unpacking
$-\frac{\mathcal{A}}{2}(c_{g,m} + c_{g,n}) + \mathcal{B}$. -/
theorem regularCurve_expr_unpack (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ) :
    -(higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2) *
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
      higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n =
    -((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
      (μ₂ * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) -
        (higherOrderShiftP β σ μ₀ n m 1 - higherOrderShiftP β σ μ₀ n n (-1)) +
        μ₁ ^ 2 * (higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n)) -
      σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ)) := by
  rw [higherOrderCoeffA_def, higherOrderCoeffB_def, higherOrderCoeffC_def, higherOrderCoeffC_def]
  ring

/-- **Unique determination of $\mu_2$ from the Regular Curve Condition (5.10)–(5.11)**:
When $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$ and
$\mu_1^2 = M_1^2 = \frac{-4\sigma^2(\mu_0 + m)(\mu_0 + n)}{(c_g(\mu_0 + m) - c_g(\mu_0 + n))^2}$,
the regular curve condition (5.10)
$-\frac{\mathcal{A}}{2}(c_g(\mu_0 + m) + c_g(\mu_0 + n)) + \mathcal{B} = 0$
holds if and only if $\mu_2 = \text{regularCurveMu2 } \beta\ \sigma\ \mu_0\ m\ n$. -/
theorem regularCurveCondition_iff_eq_regularCurveMu2 (β σ μ₀ μ₁ μ₂ : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hM₁ : μ₁ ^ 2 = -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2) :
    -(higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2) *
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
      higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n = 0 ↔
      μ₂ = regularCurveMu2 β σ μ₀ m n := by
  have hdiff_ne :
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr hcg
  have hLinear :
      -(higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n / 2) *
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
        higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n =
      -((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 / 2) *
        (μ₂ - regularCurveMu2 β σ μ₀ m n) := by
    rw [regularCurve_expr_unpack, hM₁, regularCurveMu2_def,
      regularCurveShiftP_def, regularCurveShiftP_def]
    field_simp [hdiff_ne]
    ring
  have hcoeff_ne :
      -((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hdiff_ne) two_ne_zero)
  rw [hLinear, mul_eq_zero_iff_left hcoeff_ne, sub_eq_zero]

/-- When $\mu_2 = \text{regularCurveMu2 } \beta\ \sigma\ \mu_0\ m\ n$ and
$c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$, for every $\mu_1 \in \mathbb{R}$,
$-\frac{\mathcal{A}}{2}(c_g(\mu_0 + m) + c_g(\mu_0 + n)) + \mathcal{B}$ factors through
$\lambda_{1,r}^2 = -\mu_1^2\left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2
  - \sigma^2(\mu_0+m)(\mu_0+n)$:
$-\frac{\mathcal{A}}{2}(c_g(\mu_0+m)+c_g(\mu_0+n)) + \mathcal{B} =
  \frac{2\lambda_{1,r}^2}{c_g(\mu_0+m)-c_g(\mu_0+n)}
    (\mathcal{D}^m_{\mu_0} - \mathcal{D}^n_{\mu_0})$. -/
theorem regularCurve_expr_at_regularCurveMu2 (β σ μ₀ μ₁ : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    -(higherOrderCoeffA β σ μ₀ μ₁ (regularCurveMu2 β σ μ₀ m n) m n / 2) *
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
      higherOrderCoeffB β σ μ₀ μ₁ (regularCurveMu2 β σ μ₀ m n) m n =
    (2 * (-μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
          σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) *
      (higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n) := by
  have hdiff_ne :
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr hcg
  rw [regularCurve_expr_unpack, regularCurveMu2_def,
    regularCurveShiftP_def, regularCurveShiftP_def]
  field_simp [hdiff_ne]
  ring

/-- **Regularity of $\lambda_{2,r}$ under the Regular Curve Condition**:
When $\mu_2 = \text{regularCurveMu2 } \beta\ \sigma\ \mu_0\ m\ n$,
$c_g(\mu_0+m) \neq c_g(\mu_0+n)$, and $\lambda_{1,r} \neq 0$ satisfies
$\lambda_{1,r}^2 = -\mu_1^2\left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2
  - \sigma^2(\mu_0+m)(\mu_0+n)$,
the $\lambda_{1,r}$ denominator in $\lambda_{2,r}$ (5.8a) cancels cleanly, yielding
$\lambda_{2,r} = \frac{\mu_1 \lambda_{1,r}}{c_g(\mu_0+m) - c_g(\mu_0+n)}
  (\mathcal{D}^m_{\mu_0} - \mathcal{D}^n_{\mu_0})$. -/
theorem secondOrderRealPart_at_regularCurveMu2 (β σ μ₀ μ₁ lam₁_r : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hlam₁_r : lam₁_r ≠ 0)
    (hlam₁_sq : lam₁_r ^ 2 =
      -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
          σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) :
    secondOrderRealPart β σ μ₀ μ₁ (regularCurveMu2 β σ μ₀ m n) lam₁_r
      (firstOrderImagPart β μ₀ μ₁ m n) m n =
    (μ₁ * lam₁_r /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) *
      (higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n) := by
  have hdiff_ne :
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr hcg
  rw [secondOrderRealPart_def, numer_secondOrderRealPart_eq,
    regularCurve_expr_at_regularCurveMu2 β σ μ₀ μ₁ m n hcg, ← hlam₁_sq]
  field_simp [hdiff_ne, hlam₁_r]

/-! ## Section 5.4: The Most Unstable Eigenvalue at $O(\varepsilon^2)$ -/

/-- The positive branch of the leading-order real part $\lambda_{1,r}(\mu_1)$ from (5.14):
$\lambda_{1,r}(\mu_1) = \sqrt{-\mu_1^2\left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2
  - \sigma^2(\mu_0+m)(\mu_0+n)}$. -/
noncomputable def firstOrderRealPart (β σ μ₀ μ₁ : ℝ) (m n : ℤ) : ℝ :=
  Real.sqrt (-μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
      σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))

theorem firstOrderRealPart_def (β σ μ₀ μ₁ : ℝ) (m n : ℤ) :
    firstOrderRealPart β σ μ₀ μ₁ m n =
      Real.sqrt (-μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
          σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) := by rfl

/-- Derivative of $\lambda_{1,r}(\mu_1)$ with respect to $\mu_1$ inside the isola
($\lambda_{1,r}(\mu_1) > 0$):
$\frac{\partial \lambda_{1,r}}{\partial \mu_1}(\mu_1) =
  \frac{-\mu_1 \left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2}{\lambda_{1,r}(\mu_1)}$. -/
theorem hasDerivAt_firstOrderRealPart (β σ μ₀ μ₁ : ℝ) (m n : ℤ)
    (hpos : 0 < -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) :
    HasDerivAt (fun x : ℝ => firstOrderRealPart β σ μ₀ x m n)
      (-μ₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 /
          firstOrderRealPart β σ μ₀ μ₁ m n) μ₁ := by
  set Δcg : ℝ := (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2
  set K : ℝ := σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))
  have hinner : HasDerivAt (fun x : ℝ => -x ^ 2 * Δcg ^ 2 - K) (-2 * μ₁ * Δcg ^ 2) μ₁ := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * μ₁ ^ (2 - 1)) μ₁ := hasDerivAt_pow 2 μ₁
    have h2 := (h1.neg.mul_const (Δcg ^ 2)).sub (hasDerivAt_const μ₁ K)
    convert h2 using 1
    push_cast
    ring
  have hsqrt := hinner.sqrt (ne_of_gt hpos)
  unfold firstOrderRealPart
  convert hsqrt using 1
  dsimp [Δcg, K]
  ring

/-- **$O(\varepsilon)$ critical-point theorem (5.15)**: Inside the isola
($\lambda_{1,r}(\mu_1) > 0$), for $\varepsilon \neq 0$ and $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$, a
point $\mu_1$ is a critical point of $\lambda^{(1)}_r(\mu_1) = \varepsilon \lambda_{1,r}(\mu_1)$ if
and only if $\mu_1 = 0$. -/
theorem deriv_firstOrderIsolaRealPart_eq_zero_iff (β σ μ₀ ε μ₁ : ℝ) (m n : ℤ)
    (hε : ε ≠ 0)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hpos : 0 < -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) :
    deriv (fun x : ℝ => ε * firstOrderRealPart β σ μ₀ x m n) μ₁ = 0 ↔ μ₁ = 0 := by
  have hd := (hasDerivAt_firstOrderRealPart β σ μ₀ μ₁ m n hpos).const_mul ε
  rw [hd.deriv]
  have hlam_ne : firstOrderRealPart β σ μ₀ μ₁ m n ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hcg_ne : ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
  simp [hε, hlam_ne, hcg_ne]

/-- The left-hand side of the $O(\varepsilon^2)$ quartic critical-point equation (5.18):
$-\mu_1 \lambda_{1,r}^2 (\Delta c_g)^2 + \frac{\varepsilon}{2}\left[
  \lambda_{1,r}^2 \left(\lambda_{1,i}\mathcal{A}'(\mu_1) + \mathcal{A}(\mu_1)\lambda'_{1,i}(\mu_1)
    + \mu_1\mathcal{B}'(\mu_1) + \mathcal{B}(\mu_1)\right)
  + \mu_1(\mathcal{A}(\mu_1)\lambda_{1,i} + \mu_1\mathcal{B}(\mu_1))(\Delta c_g)^2\right]$. -/
noncomputable def quarticCriticalPointLHS (β σ μ₀ μ₂ ε μ₁ : ℝ) (m n : ℤ) : ℝ :=
  let Δcg := (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2;
  let lam1_r_sq := -μ₁ ^ 2 * Δcg ^ 2 - σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ));
  let lam1_i := firstOrderImagPart β μ₀ μ₁ m n;
  let dlam1_i := -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2;
  let A := higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n;
  let dA := 2 * μ₁ * (higherOrderDispersionD β μ₀ m + higherOrderDispersionD β μ₀ n);
  let B := higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n;
  let dB := 2 * μ₁ *
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) * higherOrderDispersionD β μ₀ n +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) * higherOrderDispersionD β μ₀ m);
  -(μ₁ * lam1_r_sq * Δcg ^ 2) +
    (ε / 2) * (lam1_r_sq * (lam1_i * dA + A * dlam1_i + μ₁ * dB + B) +
      μ₁ * (A * lam1_i + μ₁ * B) * Δcg ^ 2)

/-- **Derivation of the Quartic Critical-Point Equation (5.18)**:
Inside the isola ($\lambda_{1,r}(\mu_1) > 0$), the derivative of the $O(\varepsilon^2)$ growth rate
$\lambda^{(2)}_r(\mu_1) = \varepsilon \lambda_{1,r}(\mu_1) + \varepsilon^2 \lambda_{2,r}(\mu_1)$
with respect to $\mu_1$ satisfies
$\lambda_{1,r}(\mu_1)^3 \frac{\partial \lambda^{(2)}_r}{\partial \mu_1}(\mu_1) =
  \varepsilon \cdot
    \text{quarticCriticalPointLHS } \beta\ \sigma\ \mu_0\ \mu_2\ \varepsilon\ \mu_1\ m\ n$. -/
theorem hasDerivAt_secondOrderIsolaRealPart (β σ μ₀ μ₂ ε μ₁ : ℝ) (m n : ℤ)
    (hpos : 0 < -μ₁ ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
        σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) :
    HasDerivAt
      (fun x : ℝ => ε * firstOrderRealPart β σ μ₀ x m n +
        ε ^ 2 * secondOrderRealPart β σ μ₀ x μ₂
          (firstOrderRealPart β σ μ₀ x m n) (firstOrderImagPart β μ₀ x m n) m n)
      (ε * quarticCriticalPointLHS β σ μ₀ μ₂ ε μ₁ m n /
        (firstOrderRealPart β σ μ₀ μ₁ m n) ^ 3) μ₁ := by
  set Δcg : ℝ := (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2
  set dlam1_i : ℝ := -(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
    kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2
  set dA : ℝ := 2 * μ₁ * (higherOrderDispersionD β μ₀ m + higherOrderDispersionD β μ₀ n)
  set dB : ℝ := 2 * μ₁ *
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) * higherOrderDispersionD β μ₀ n +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) * higherOrderDispersionD β μ₀ m)
  have hlam1_r := hasDerivAt_firstOrderRealPart β σ μ₀ μ₁ m n hpos
  have hlam1_pos : 0 < firstOrderRealPart β σ μ₀ μ₁ m n := Real.sqrt_pos.mpr hpos
  have hlam1_ne : firstOrderRealPart β σ μ₀ μ₁ m n ≠ 0 := ne_of_gt hlam1_pos
  have hlam1_sq : (firstOrderRealPart β σ μ₀ μ₁ m n) ^ 2 =
      -μ₁ ^ 2 * Δcg ^ 2 - σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) :=
    Real.sq_sqrt (le_of_lt hpos)
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * μ₁) μ₁ := by
    convert hasDerivAt_pow 2 μ₁ using 1; push_cast; ring
  have hA : HasDerivAt (fun x : ℝ => higherOrderCoeffA β σ μ₀ x μ₂ m n) dA μ₁ := by
    have heq : (fun x : ℝ => higherOrderCoeffA β σ μ₀ x μ₂ m n) =
        fun x : ℝ => (μ₂ * kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          higherOrderShiftP β σ μ₀ n m 1 +
          μ₂ * kawaharaGroupVelocity β (μ₀ + (n : ℝ)) -
          higherOrderShiftP β σ μ₀ n n (-1)) +
          x ^ 2 * (higherOrderDispersionD β μ₀ m + higherOrderDispersionD β μ₀ n) := by
      ext x
      rw [higherOrderCoeffA_def, higherOrderCoeffC_def, higherOrderCoeffC_def]
      ring
    rw [heq]
    convert (hasDerivAt_const μ₁ _).add (hsq.mul_const _) using 1
    dsimp [dA]; ring
  have hB : HasDerivAt (fun x : ℝ => higherOrderCoeffB β σ μ₀ x μ₂ m n) dB μ₁ := by
    have heq : (fun x : ℝ => higherOrderCoeffB β σ μ₀ x μ₂ m n) =
        fun x : ℝ => (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) *
          (μ₂ * kawaharaGroupVelocity β (μ₀ + (n : ℝ)) - higherOrderShiftP β σ μ₀ n n (-1)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ)) *
          (μ₂ * kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - higherOrderShiftP β σ μ₀ n m 1) -
          σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ))) +
          x ^ 2 * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) * higherOrderDispersionD β μ₀ n +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ)) * higherOrderDispersionD β μ₀ m) := by
      ext x
      rw [higherOrderCoeffB_def, higherOrderCoeffC_def, higherOrderCoeffC_def]
      ring
    rw [heq]
    convert (hasDerivAt_const μ₁ _).add (hsq.mul_const _) using 1
    dsimp [dB]; ring
  have hlam1_i : HasDerivAt (fun x : ℝ => firstOrderImagPart β μ₀ x m n) dlam1_i μ₁ := by
    have heq : (fun x : ℝ => firstOrderImagPart β μ₀ x m n) = fun x : ℝ => x * dlam1_i := by
      ext x; rw [firstOrderImagPart_def]; dsimp [dlam1_i]; ring
    rw [heq]
    convert (hasDerivAt_id' μ₁).mul_const dlam1_i using 1; ring
  have hN := (hA.mul hlam1_i).add ((hasDerivAt_id' μ₁).mul hB)
  have hD := hlam1_r.const_mul 2
  have hquot := hN.div hD (mul_ne_zero two_ne_zero hlam1_ne)
  have htot := (hlam1_r.const_mul ε).add (hquot.const_mul (ε ^ 2))
  convert htot using 1
  · ext x
    simp [secondOrderRealPart_def]
  · unfold quarticCriticalPointLHS
    dsimp [Δcg, dlam1_i, dA, dB]
    rw [← hlam1_sq]
    field_simp [hlam1_ne]
    ring

/-- The leading-order perturbative shift $\mu_{*,1,1}$ of the most unstable Floquet exponent from
(5.21):
$\mu_{*,1,1} = -4\sigma^2(\mu_0 + m)(\mu_0 + n)
  \frac{\mathcal{D}^m_{\mu_0} - \mathcal{D}^n_{\mu_0}}{(c_g(\mu_0 + m) - c_g(\mu_0 + n))^3}$. -/
noncomputable def mostUnstableMu11 (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) *
    ((higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 3)

theorem mostUnstableMu11_def (β σ μ₀ : ℝ) (m n : ℤ) :
    mostUnstableMu11 β σ μ₀ m n =
      -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) *
        ((higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 3) := by rfl

/-- **Perturbative solution of the quartic critical-point equation (5.19)–(5.21)**:
When $\mu_2 = \text{regularCurveMu2 } \beta\ \sigma\ \mu_0\ m\ n$ and
$c_g(\mu_0+m) \neq c_g(\mu_0+n)$, the $O(\varepsilon)$ linear critical-point equation
$-\mu_{*,1,1} \left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2 +
  \frac{1}{2}\left(\mathcal{B}_0 - \frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}\mathcal{A}_0\right) = 0$
holds if and only if
$\mu_{*,1,1} = \text{mostUnstableMu11 } \beta\ \sigma\ \mu_0\ m\ n$ (5.21). -/
theorem leadingOrder_quarticCriticalPoint_iff_eq_mostUnstableMu11
    (β σ μ₀ μ₁₁ : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    (-μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
      (1 / 2) * (higherOrderCoeffB β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n -
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
          higherOrderCoeffA β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n) = 0) ↔
      μ₁₁ = mostUnstableMu11 β σ μ₀ m n := by
  have hdiff_ne :
      kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr hcg
  have h0 := regularCurve_expr_at_regularCurveMu2 β σ μ₀ 0 m n hcg
  have hrewrite :
      higherOrderCoeffB β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n -
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
          higherOrderCoeffA β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n =
      -(higherOrderCoeffA β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n / 2) *
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) +
        higherOrderCoeffB β σ μ₀ 0 (regularCurveMu2 β σ μ₀ m n) m n := by ring
  rw [hrewrite, h0]
  have hlin :
      -μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
        1 / 2 *
          (2 * (-0 ^ 2 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
              kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 -
            σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) /
            (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
              kawaharaGroupVelocity β (μ₀ + (n : ℝ))) *
            (higherOrderDispersionD β μ₀ m - higherOrderDispersionD β μ₀ n)) =
      -(((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2) *
        (μ₁₁ - mostUnstableMu11 β σ μ₀ m n) := by
    rw [mostUnstableMu11_def]
    field_simp [hdiff_ne]
    ring
  have hcoeff_ne :
      -(((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hdiff_ne two_ne_zero))
  rw [hlin, mul_eq_zero_iff_left hcoeff_ne, sub_eq_zero]

/-- Exact derivative of `quarticCriticalPointLHS β σ μ₀ μ₂ ε (ε * μ₁₁) m n` at $\varepsilon = 0$:
evaluating `deriv (fun ε => quarticCriticalPointLHS β σ μ₀ μ₂ ε (ε * μ₁₁) m n) 0` recovers the
$O(\varepsilon)$ linear critical-point equation multiplied by
$\lambda_{1,r}(0)^2 = -\sigma^2(\mu_0 + m)(\mu_0 + n)$. -/
theorem deriv_quarticCriticalPointLHS_ansatz_at_zero (β σ μ₀ μ₂ μ₁₁ : ℝ) (m n : ℤ) :
    deriv (fun ε : ℝ => quarticCriticalPointLHS β σ μ₀ μ₂ ε (ε * μ₁₁) m n) 0 =
      (-σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) *
        (-μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
          (1 / 2) * (higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
            ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
              kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
              higherOrderCoeffA β σ μ₀ 0 μ₂ m n)) := by
  set L : ℝ := (-σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))) *
    (-μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
      (1 / 2) * (higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
          higherOrderCoeffA β σ μ₀ 0 μ₂ m n))
  suffices h : HasDerivAt
      (fun ε : ℝ => quarticCriticalPointLHS β σ μ₀ μ₂ ε (ε * μ₁₁) m n) L 0 from h.deriv
  set cgm := kawaharaGroupVelocity β (μ₀ + (m : ℝ))
  set cgn := kawaharaGroupVelocity β (μ₀ + (n : ℝ))
  set Dm := higherOrderDispersionD β μ₀ m
  set Dn := higherOrderDispersionD β μ₀ n
  set Pm := higherOrderShiftP β σ μ₀ n m 1
  set Pn := higherOrderShiftP β σ μ₀ n n (-1)
  set K := σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))
  set S := σ ^ 2 * (2 * μ₀ + (m : ℝ) + (n : ℝ))
  have hpoly : (fun ε : ℝ => quarticCriticalPointLHS β σ μ₀ μ₂ ε (ε * μ₁₁) m n) =
      fun ε : ℝ => ε * L +
        ε ^ 3 * (μ₁₁ ^ 3 * ((cgm - cgn) / 2) ^ 4 +
          (1 / 2) * (-μ₁₁ ^ 2 * ((cgm - cgn) / 2) ^ 2 *
            ((μ₂ * cgm - Pm + (μ₂ * cgn - Pn)) * (-(cgm + cgn) / 2) +
              (cgm * (μ₂ * cgn - Pn) + cgn * (μ₂ * cgm - Pm) - S)) -
            K * (-3 * μ₁₁ ^ 2 * ((cgm + cgn) / 2) * (Dm + Dn) +
              3 * μ₁₁ ^ 2 * (cgm * Dn + cgn * Dm)) +
            μ₁₁ ^ 2 * ((μ₂ * cgm - Pm + (μ₂ * cgn - Pn)) * (-(cgm + cgn) / 2) +
              (cgm * (μ₂ * cgn - Pn) + cgn * (μ₂ * cgm - Pm) - S)) *
              ((cgm - cgn) / 2) ^ 2)) +
        ε ^ 5 * ((1 / 2) * (-2 * μ₁₁ ^ 4 * ((cgm - cgn) / 2) ^ 2 *
          (-((cgm + cgn) / 2) * (Dm + Dn) + (cgm * Dn + cgn * Dm)))) := by
    ext ε
    dsimp [quarticCriticalPointLHS, L, cgm, cgn, Dm, Dn, Pm, Pn, K, S]
    simp only [higherOrderCoeffA_def, higherOrderCoeffB_def, higherOrderCoeffC_def,
      firstOrderImagPart_def]
    ring
  rw [hpoly]
  have h1 : HasDerivAt (fun ε : ℝ => ε * L) (1 * L) 0 := (hasDerivAt_id' 0).mul_const L
  have h3 : HasDerivAt (fun ε : ℝ => ε ^ 3) ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) 0 :=
    hasDerivAt_pow 3 0
  have h5 : HasDerivAt (fun ε : ℝ => ε ^ 5) ((5 : ℕ) * (0 : ℝ) ^ (5 - 1)) 0 :=
    hasDerivAt_pow 5 0
  convert (h1.add (h3.mul_const _)).add (h5.mul_const _) using 1
  push_cast
  ring

/-- The $O(\varepsilon^2)$ truncated most unstable Floquet exponent
$\mu_* = \mu_0 + \varepsilon^2 (\mu_2 + \mu_{*,1,1})$ from (5.22). -/
noncomputable def mostUnstableFloquetTrunc2 (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  μ₀ + ε ^ 2 * (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n)

theorem mostUnstableFloquetTrunc2_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    mostUnstableFloquetTrunc2 β σ μ₀ ε m n =
      μ₀ + ε ^ 2 * (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n) := by rfl

/-- The $O(\varepsilon^2)$ truncated most unstable eigenvalue
$\lambda_* = \lambda_0 + \varepsilon \lambda_1|_{\mu_1 = 0}
  + \varepsilon^2 \lambda_2|_{\mu_1 = 0, \mu_2 \leftarrow \mu_2 + \mu_{*,1,1}}$ from (5.23). -/
noncomputable def mostUnstableEigenvalueTrunc2 (β σ μ₀ ε : ℝ) (m n : ℤ) : ℂ :=
  unperturbedEigenvalue β μ₀ n +
    (ε : ℂ) * (firstOrderRealPart β σ μ₀ 0 m n : ℂ) +
    ((ε ^ 2 : ℝ) : ℂ) *
      secondOrderEigenvalueLam2 β σ μ₀ 0
        (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n)
        (firstOrderRealPart β σ μ₀ 0 m n) m n
        (firstOrderRealPart β σ μ₀ 0 m n : ℂ)

theorem mostUnstableEigenvalueTrunc2_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    mostUnstableEigenvalueTrunc2 β σ μ₀ ε m n =
      unperturbedEigenvalue β μ₀ n +
        (ε : ℂ) * (firstOrderRealPart β σ μ₀ 0 m n : ℂ) +
        ((ε ^ 2 : ℝ) : ℂ) *
          secondOrderEigenvalueLam2 β σ μ₀ 0
            (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n)
            (firstOrderRealPart β σ μ₀ 0 m n) m n
            (firstOrderRealPart β σ μ₀ 0 m n : ℂ) := by rfl

/-- Real and imaginary parts of the $O(\varepsilon^2)$ most unstable eigenvalue $\lambda_*$ (5.23):
at $\mu_1 = 0$ (when $\lambda_{1,r}(0) = |\sigma|\sqrt{-(\mu_0+m)(\mu_0+n)} \neq 0$),
$\text{Re}(\lambda_*) = \varepsilon \lambda_{1,r}(0)$ and
$\text{Im}(\lambda_*) = -\Omega(\mu_0 + n)
  - \frac{\varepsilon^2}{2} \mathcal{A}|_{\mu_1 = 0, \mu_2 \leftarrow \mu_2 + \mu_{*,1,1}}$. -/
theorem mostUnstableEigenvalueTrunc2_re_im (β σ μ₀ ε : ℝ) (m n : ℤ)
    (hlam0 : firstOrderRealPart β σ μ₀ 0 m n ≠ 0) :
    (mostUnstableEigenvalueTrunc2 β σ μ₀ ε m n).re =
      ε * firstOrderRealPart β σ μ₀ 0 m n ∧
    (mostUnstableEigenvalueTrunc2 β σ μ₀ ε m n).im =
      -kawaharaOmega β (μ₀ + (n : ℝ)) -
        (ε ^ 2 / 2) *
          higherOrderCoeffA β σ μ₀ 0
            (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n) m n := by
  have hlam_c : (firstOrderRealPart β σ μ₀ 0 m n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlam0
  have hlam2 :
      secondOrderEigenvalueLam2 β σ μ₀ 0
        (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n)
        (firstOrderRealPart β σ μ₀ 0 m n) m n
        (firstOrderRealPart β σ μ₀ 0 m n : ℂ) =
      -I * ((higherOrderCoeffA β σ μ₀ 0
        (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n) m n / 2 : ℝ) : ℂ) := by
    rw [secondOrderEigenvalueLam2_def]
    push_cast
    field_simp [hlam_c]
    ring
  have hdecomp : mostUnstableEigenvalueTrunc2 β σ μ₀ ε m n =
      ((ε * firstOrderRealPart β σ μ₀ 0 m n : ℝ) : ℂ) +
        I * ((-kawaharaOmega β (μ₀ + (n : ℝ)) -
          (ε ^ 2 / 2) *
            higherOrderCoeffA β σ μ₀ 0
              (regularCurveMu2 β σ μ₀ m n + mostUnstableMu11 β σ μ₀ m n) m n : ℝ) : ℂ) := by
    rw [mostUnstableEigenvalueTrunc2_def, hlam2, unperturbedEigenvalue_def]
    push_cast
    ring
  rw [hdecomp]
  constructor <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

end Papers.arxiv_2101_06601
