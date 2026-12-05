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
# Higher-Order Difference High-Frequency Isolas ($\Delta n = 2$ and $\Delta n \ge 3$)

This module formalizes Sections 4.2 and 4.3 of Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Section 4.2 ($O(\varepsilon)$ Problem for $\Delta n = 2$)**: The five-mode inhomogeneous
   right-hand side (4.18) when $m - n = 2$ (where $m - 1 = n + 1$), the $O(\varepsilon)$
   solvability conditions (4.19a)–(4.19b), the proof that $\lambda_1 = \mu_1 = 0$ (4.20) when
   $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$ and $\gamma_0 \neq 0$, and the $O(\varepsilon)$
   eigenfunction correction $w_1(x)$ (4.21) with mode coefficients $\tau_{1,n-1}, \tau_{1,n+1},
   \tau_{1,m+1}$ (4.22a)–(4.22c) expressed via $Q_{N,M}$ (4.23).
2. **Section 4.2 ($O(\varepsilon^2)$ Problem and Solvability System for $\Delta n = 2$)**: The
   second-order operator symbol $\mathcal{L}_2|_{\mu_1=0}$ (4.25), the coefficients
   $\mathcal{C}^N_{\mu_2,\mu_0}$, $\mathcal{P}^N_{\mu_0}$, and $\mathcal{S}_2$ (4.27a)–(4.27c),
   the nonlinear $O(\varepsilon^2)$ solvability system (4.26a)–(4.26b), and its closed-form
   branches $\lambda_2$ (4.28a) and $\gamma_0$ (4.28b).
3. **Section 4.2 (Floquet Interval, Most Unstable Mode, and Drifted Ellipse for $\Delta n = 2$)**:
   The interval $(M_{2,-}, M_{2,+})$ (4.29)–(4.30), characterization of positive discriminant
   $\text{Re}(\lambda_2) \neq 0$, the most unstable Floquet exponent $\mu_*$ (4.31) and maximum
   growth rate and drifted frequency $(\lambda_{*,r}, \lambda_{*,i})$ (4.32a)–(4.32b), the
   semi-axes $(a_2, b_2)$ (4.34a)–(4.34b), and the drifted asymptotic ellipse equation (4.33).
4. **Section 4.3 ($\Delta n \ge 3$ Hierarchy and $\Delta n = 3$ Asymptotic Ellipse)**: The
   third-order coupling coefficient $\mathcal{S}_3$ (4.36), the $O(\varepsilon^3)$ semi-axes
   $(a_3, b_3)$, the shared $O(\varepsilon^2)$ imaginary-axis center drift, and the $\Delta n = 3$
   drifted asymptotic ellipse equation (4.35).
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

/-! ## Section 4.2: The $O(\varepsilon)$ Problem for $\Delta n = 2$ -/

/-- When $m - n = 2$, the lower sideband $e^{i(m-1)x}$ of mode $m$ coincides with the upper
sideband $e^{i(n+1)x}$ of mode $n$, combining their $O(\varepsilon)$ forcing terms in (4.18). -/
theorem fourierMode_sub_one_eq_add_one_of_sub_eq_two {m n : ℤ} (hmn : m - n = 2) (x : ℝ) :
    fourierMode ((m - 1 : ℤ) : ℝ) x = fourierMode ((n + 1 : ℤ) : ℝ) x := by
  have h : m - 1 = n + 1 := by omega
  rw [h]

/-- The five-mode $O(\varepsilon)$ inhomogeneous right-hand side of (4.18) for $\Delta n = 2$:
$-i\sigma(\mu_0 + n - 1)e^{i(n-1)x} + [\lambda_1 + i\mu_1 c_g(\mu_0 + n)]e^{inx}
 - i\sigma(\mu_0 + n + 1)(1 + \gamma_0)e^{i(n+1)x}
 + \gamma_0[\lambda_1 + i\mu_1 c_g(\mu_0 + m)]e^{imx}
 - i\sigma\gamma_0(\mu_0 + m + 1)e^{i(m+1)x}$. -/
noncomputable def deltaN2FirstOrderRHS (β σ μ₀ : ℝ) (m n : ℤ) (lam₁ : ℂ) (μ₁ : ℝ)
    (γ₀ : ℂ) (x : ℝ) : ℂ :=
  (-I * (σ : ℂ) * ((μ₀ + ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ)) * fourierMode ((n - 1 : ℤ) : ℝ) x +
    (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) * fourierMode (n : ℝ) x +
    (-I * (σ : ℂ) * ((μ₀ + ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (1 + γ₀)) *
      fourierMode ((n + 1 : ℤ) : ℝ) x +
    (γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ))) *
      fourierMode (m : ℝ) x +
    (-I * (σ : ℂ) * γ₀ * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ)) * fourierMode ((m + 1 : ℤ) : ℝ) x

theorem deltaN2FirstOrderRHS_def (β σ μ₀ : ℝ) (m n : ℤ) (lam₁ : ℂ) (μ₁ : ℝ) (γ₀ : ℂ) (x : ℝ) :
    deltaN2FirstOrderRHS β σ μ₀ m n lam₁ μ₁ γ₀ x =
      (-I * (σ : ℂ) * ((μ₀ + ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ)) * fourierMode ((n - 1 : ℤ) : ℝ) x +
        (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ)) *
          fourierMode (n : ℝ) x +
        (-I * (σ : ℂ) * ((μ₀ + ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (1 + γ₀)) *
          fourierMode ((n + 1 : ℤ) : ℝ) x +
        (γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ))) *
          fourierMode (m : ℝ) x +
        (-I * (σ : ℂ) * γ₀ * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ)) *
          fourierMode ((m + 1 : ℤ) : ℝ) x := by rfl

/-- The $O(\varepsilon)$ solvability conditions (4.19a)–(4.19b) for the resonant modes $e^{inx}$
and $e^{imx}$ in the $\Delta n = 2$ problem (4.18). -/
def DeltaN2FirstOrderSolvable (β μ₀ : ℝ) (m n : ℤ) (lam₁ : ℂ) (μ₁ : ℝ) (γ₀ : ℂ) : Prop :=
  lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) = 0 ∧
    γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) = 0

@[simp] theorem deltaN2FirstOrderSolvable_iff (β μ₀ : ℝ) (m n : ℤ) (lam₁ : ℂ) (μ₁ : ℝ) (γ₀ : ℂ) :
    DeltaN2FirstOrderSolvable β μ₀ m n lam₁ μ₁ γ₀ ↔
      lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) = 0 ∧
        γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) = 0 := by rfl

/-- Equation (4.20): because $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$ and $\gamma_0 \neq 0$, the
$O(\varepsilon)$ solvability system (4.19a)–(4.19b) forces $\lambda_1 = 0$ and $\mu_1 = 0$. -/
theorem deltaN2FirstOrderSolvable_iff_eq_zero {β μ₀ : ℝ} {m n : ℤ} {lam₁ : ℂ} {μ₁ : ℝ} {γ₀ : ℂ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hγ₀ : γ₀ ≠ 0) :
    DeltaN2FirstOrderSolvable β μ₀ m n lam₁ μ₁ γ₀ ↔ lam₁ = 0 ∧ μ₁ = 0 := by
  rw [deltaN2FirstOrderSolvable_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ) = 0 :=
      (mul_eq_zero.mp h2).resolve_left hγ₀
    have hdiff : I * (μ₁ : ℂ) * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h2' - h1
    have hcg_c : ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcg)
    have hIμ : I * (μ₁ : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hcg_c
    have hμc : (μ₁ : ℂ) = 0 := (mul_eq_zero.mp hIμ).resolve_left I_ne_zero
    rw [hμc, mul_zero, zero_mul, add_zero] at h1
    exact ⟨h1, Complex.ofReal_eq_zero.mp hμc⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- The $O(\varepsilon)$ eigenfunction Fourier coefficient $\tau_{1,n-1} = Q_{n,n-1}$ (4.22a). -/
noncomputable def tau1Sub1 (β σ μ₀ : ℝ) (n : ℤ) : ℝ := modeCouplingQ β σ μ₀ n (n - 1)
/-- The $O(\varepsilon)$ eigenfunction Fourier coefficient
$\tau_{1,n+1} = (1 + \gamma_0) Q_{n,n+1}$ (4.22b). -/
noncomputable def tau1Add1 (β σ μ₀ : ℝ) (n : ℤ) (γ₀ : ℂ) : ℂ :=
  (1 + γ₀) * (modeCouplingQ β σ μ₀ n (n + 1) : ℂ)
/-- The $O(\varepsilon)$ eigenfunction Fourier coefficient
$\tau_{1,m+1} = \gamma_0 Q_{n,m+1}$ (4.22c). -/
noncomputable def tau1MAdd1 (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ : ℂ) : ℂ :=
  γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)

theorem tau1Sub1_def (β σ μ₀ : ℝ) (n : ℤ) :
    tau1Sub1 β σ μ₀ n = modeCouplingQ β σ μ₀ n (n - 1) := by rfl
theorem tau1Add1_def (β σ μ₀ : ℝ) (n : ℤ) (γ₀ : ℂ) :
    tau1Add1 β σ μ₀ n γ₀ = (1 + γ₀) * (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) := by rfl
theorem tau1MAdd1_def (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ : ℂ) :
    tau1MAdd1 β σ μ₀ m n γ₀ = γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) := by rfl

/-- The $O(\varepsilon)$ eigenfunction profile $w_1(x)$ for $\Delta n = 2$ (4.21). -/
noncomputable def deltaN2FirstOrderProfile (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) : ℂ :=
  (tau1Sub1 β σ μ₀ n : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
    tau1Add1 β σ μ₀ n γ₀ * fourierMode ((n + 1 : ℤ) : ℝ) x +
    tau1MAdd1 β σ μ₀ m n γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x + γ₁ * fourierMode (m : ℝ) x

theorem deltaN2FirstOrderProfile_def (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) :
    deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁ x =
      (tau1Sub1 β σ μ₀ n : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
        tau1Add1 β σ μ₀ n γ₀ * fourierMode ((n + 1 : ℤ) : ℝ) x +
        tau1MAdd1 β σ μ₀ m n γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x +
        γ₁ * fourierMode (m : ℝ) x := by rfl

/-- Inversion of $(\mathcal{L}^{\mu_0}_0 - \lambda_0)$ on a non-secular mode $e^{iMx}$:
$(\Omega(\mu_0 + M) - \Omega(\mu_0 + N)) Q_{N,M} = \sigma(\mu_0 + M)$ and
$(\lambda^{\mu_0}_{0,M} - \lambda^{\mu_0}_{0,n}) Q_{n,M} = -i\sigma(\mu_0 + M)$. -/
theorem modeCouplingQ_mul_omega_sub {β σ μ₀ : ℝ} {N M : ℤ}
    (hΩ : kawaharaOmega β (μ₀ + (M : ℝ)) ≠ kawaharaOmega β (μ₀ + (N : ℝ))) :
    (kawaharaOmega β (μ₀ + (M : ℝ)) - kawaharaOmega β (μ₀ + (N : ℝ))) *
      modeCouplingQ β σ μ₀ N M = σ * (μ₀ + (M : ℝ)) := by
  rw [modeCouplingQ_def]; exact mul_div_cancel₀ (σ * (μ₀ + (M : ℝ))) (sub_ne_zero.mpr hΩ)

theorem unperturbedEigenvalue_sub_mul_modeCouplingQ {β σ μ₀ : ℝ} {n M : ℤ}
    (hΩ : kawaharaOmega β (μ₀ + (M : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) :
    (unperturbedEigenvalue β μ₀ M - unperturbedEigenvalue β μ₀ n) *
      (modeCouplingQ β σ μ₀ n M : ℂ) = -I * (σ : ℂ) * ((μ₀ + (M : ℝ) : ℝ) : ℂ) := by
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def]
  have hcomplex : ((kawaharaOmega β (μ₀ + (M : ℝ)) -
      kawaharaOmega β (μ₀ + (n : ℝ)) : ℝ) : ℂ) * (modeCouplingQ β σ μ₀ n M : ℂ) =
        (σ : ℂ) * ((μ₀ + (M : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast modeCouplingQ_mul_omega_sub (σ := σ) hΩ
  push_cast at hcomplex ⊢; linear_combination -I * hcomplex

/-- Verification that applying $(\mathcal{L}^{\mu_0}_0 - \lambda_0)$ mode-by-mode to $w_1(x)$
(4.21) with $\tau_{1,n-1}, \tau_{1,n+1}, \tau_{1,m+1}$ defined by (4.22a)–(4.22c) reproduces
the $O(\varepsilon)$ inhomogeneous right-hand side (4.18) at $\lambda_1 = 0, \mu_1 = 0$. -/
theorem deltaN2FirstOrderProfile_solves_firstOrderRHS {β σ μ₀ : ℝ} {m n : ℤ} (γ₀ γ₁ : ℂ)
    (hcoll : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_sub1 : kawaharaOmega β (μ₀ + ((n - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_add1 : kawaharaOmega β (μ₀ + ((n + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_madd1 : kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (x : ℝ) :
    (unperturbedEigenvalue β μ₀ (n - 1) - unperturbedEigenvalue β μ₀ n) *
        (tau1Sub1 β σ μ₀ n : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
      (unperturbedEigenvalue β μ₀ (n + 1) - unperturbedEigenvalue β μ₀ n) *
        tau1Add1 β σ μ₀ n γ₀ * fourierMode ((n + 1 : ℤ) : ℝ) x +
      (unperturbedEigenvalue β μ₀ (m + 1) - unperturbedEigenvalue β μ₀ n) *
        tau1MAdd1 β σ μ₀ m n γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x +
      (unperturbedEigenvalue β μ₀ m - unperturbedEigenvalue β μ₀ n) *
        γ₁ * fourierMode (m : ℝ) x = deltaN2FirstOrderRHS β σ μ₀ m n 0 0 γ₀ x := by
  rw [tau1Sub1_def, tau1Add1_def, tau1MAdd1_def, deltaN2FirstOrderRHS_def]
  have h1 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_sub1
  have h2 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_add1
  have h3 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_madd1
  have hm : unperturbedEigenvalue β μ₀ m - unperturbedEigenvalue β μ₀ n = 0 := by
    rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, hcoll, sub_self]
  rw [hm]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  linear_combination
    fourierMode ((n - 1 : ℤ) : ℝ) x * h1 + (1 + γ₀) * fourierMode ((n + 1 : ℤ) : ℝ) x * h2 +
    γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x * h3

/-! ## Section 4.2: The $O(\varepsilon^2)$ Problem and Solvability System for $\Delta n = 2$ -/

/-- The constant-coefficient differential part of $\mathcal{L}_2|_{\mu_1 = 0}$ (4.25) acting on
Fourier mode $e^{iNx}$ equals $-i\mu_2 c_g(\mu_0 + N)$. -/
theorem secondOrderDispersionSymbol_eq_neg_I_mul_groupVelocity (β μ₀ μ₂ : ℝ) (N : ℤ) :
    I * (stokesC0 β : ℂ) * (μ₂ : ℂ) +
      3 * (μ₂ : ℂ) * I * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 2 +
      5 * (β : ℂ) * (μ₂ : ℂ) * I * (I * ((μ₀ + (N : ℝ) : ℝ) : ℂ)) ^ 4 =
        -I * (μ₂ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) := by
  rw [kawaharaGroupVelocity_def, stokesC0_def]
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hI4 : (I : ℂ) ^ 4 = 1 := by linear_combination ((I : ℂ) ^ 2 - 1) * hI2
  push_cast
  linear_combination
    3 * (μ₂ : ℂ) * I * ((μ₀ : ℂ) + (N : ℂ)) ^ 2 * hI2 +
    5 * (β : ℂ) * (μ₂ : ℂ) * I * ((μ₀ : ℂ) + (N : ℂ)) ^ 4 * hI4

/-- The $O(\varepsilon^2)$ diagonal frequency shift
$\mathcal{P}^N_{\mu_0} = (\mu_0 + N)[\sigma(Q_{n,N-1} + Q_{n,N+1} + 2\widehat{u_2}_0) + c_2]$
(4.27b). -/
noncomputable def secondOrderShiftP (β σ μ₀ : ℝ) (n N : ℤ) : ℝ :=
  (μ₀ + (N : ℝ)) * (σ * (modeCouplingQ β σ μ₀ n (N - 1) + modeCouplingQ β σ μ₀ n (N + 1) +
    2 * stokesU2Mode0 β σ) + stokesC2 β σ)

theorem secondOrderShiftP_def (β σ μ₀ : ℝ) (n N : ℤ) :
    secondOrderShiftP β σ μ₀ n N =
      (μ₀ + (N : ℝ)) * (σ * (modeCouplingQ β σ μ₀ n (N - 1) + modeCouplingQ β σ μ₀ n (N + 1) +
        2 * stokesU2Mode0 β σ) + stokesC2 β σ) := by rfl

/-- The $O(\varepsilon^2)$ diagonal coefficient
$\mathcal{C}^N_{\mu_2,\mu_0} = \mu_2 c_g(\mu_0 + N) - \mathcal{P}^N_{\mu_0}$ (4.27a). -/
noncomputable def secondOrderCoeffC (β σ μ₀ μ₂ : ℝ) (n N : ℤ) : ℝ :=
  μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) - secondOrderShiftP β σ μ₀ n N

theorem secondOrderCoeffC_def (β σ μ₀ μ₂ : ℝ) (n N : ℤ) :
    secondOrderCoeffC β σ μ₀ μ₂ n N =
      μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) - secondOrderShiftP β σ μ₀ n N := by rfl

/-- The $O(\varepsilon^2)$ solvability system (4.26a)–(4.26b) for $(\lambda_2, \gamma_0)$ in the
$\Delta n = 2$ high-frequency instability calculation. -/
def DeltaN2SecondOrderSolvable (β σ μ₀ μ₂ : ℝ) (m n : ℤ) (lam₂ γ₀ : ℂ) : Prop :=
  lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ) =
      I * γ₀ * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) ∧
    γ₀ * (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) =
      I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)

@[simp] theorem deltaN2SecondOrderSolvable_iff (β σ μ₀ μ₂ : ℝ) (m n : ℤ) (lam₂ γ₀ : ℂ) :
    DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n lam₂ γ₀ ↔
      lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ) =
          I * γ₀ * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) ∧
        γ₀ * (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) =
          I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) := by rfl

/-- Eliminating $\gamma_0$ from the $O(\varepsilon^2)$ solvability system (4.26a)–(4.26b) yields
the quadratic equation for $\lambda_2$:
$\left(\lambda_2 + i\frac{\mathcal{C}^m + \mathcal{C}^n}{2}\right)^2 =
-\left(\frac{\mathcal{C}^m - \mathcal{C}^n}{2}\right)^2 - \mathcal{S}_2^2(\mu_0 + m)(\mu_0 + n)$. -/
theorem deltaN2SecondOrder_quadratic_of_solvable {β σ μ₀ μ₂ : ℝ} {m n : ℤ} {lam₂ γ₀ : ℂ}
    (h : DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n lam₂ γ₀) :
    (lam₂ + I * (((secondOrderCoeffC β σ μ₀ μ₂ n m +
        secondOrderCoeffC β σ μ₀ μ₂ n n) / 2 : ℝ) : ℂ)) ^ 2 =
      ((-((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) ^ 2 -
        (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) : ℝ) : ℂ) := by
  rcases h with ⟨h1, h2⟩
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  push_cast at h1 h2 ⊢
  linear_combination
    (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) * h1 +
    I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ : ℂ) + (n : ℂ)) * h2 +
    (((secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ) - (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ)) / 2) ^ 2 *
      hI2 +
    (secondOrderCouplingS2 β σ μ₀ n : ℂ) ^ 2 * ((μ₀ : ℂ) + (m : ℂ)) * ((μ₀ : ℂ) + (n : ℂ)) * hI2

/-- The radicand (discriminant)
$-\left[\frac{\mathcal{C}^m_{\mu_2,\mu_0} - \mathcal{C}^n_{\mu_2,\mu_0}}{2}\right]^2
- \mathcal{S}_2^2(\mu_0 + m)(\mu_0 + n)$ under the square root in $\lambda_2$ (4.28a). -/
noncomputable def secondOrderDiscriminant (β σ μ₀ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  -((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) ^ 2 -
    (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))
theorem secondOrderDiscriminant_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    secondOrderDiscriminant β σ μ₀ μ₂ m n =
      -((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) ^ 2 -
        (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by rfl

/-- The positive real part $\text{Re}(\lambda_{2,+})$ of the $O(\varepsilon^2)$ eigenvalue
correction $\lambda_2$ for $\Delta n = 2$ (4.28a). -/
noncomputable def secondOrderLambda2Re (β σ μ₀ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  Real.sqrt (secondOrderDiscriminant β σ μ₀ μ₂ m n)
/-- The imaginary part $\text{Im}(\lambda_2) = -\frac{\mathcal{C}^m + \mathcal{C}^n}{2}$ of the
$O(\varepsilon^2)$ eigenvalue correction $\lambda_2$ for $\Delta n = 2$ (4.28a). -/
noncomputable def secondOrderLambda2Im (β σ μ₀ μ₂ : ℝ) (m n : ℤ) : ℝ :=
  -((secondOrderCoeffC β σ μ₀ μ₂ n m + secondOrderCoeffC β σ μ₀ μ₂ n n) / 2)
theorem secondOrderLambda2Re_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    secondOrderLambda2Re β σ μ₀ μ₂ m n = Real.sqrt (secondOrderDiscriminant β σ μ₀ μ₂ m n) := by rfl
theorem secondOrderLambda2Im_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    secondOrderLambda2Im β σ μ₀ μ₂ m n =
      -((secondOrderCoeffC β σ μ₀ μ₂ n m + secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) := by rfl

/-- The positive-growth branch $\lambda_{2,+}$ of the $O(\varepsilon^2)$ eigenvalue correction
for $\Delta n = 2$ (4.28a). -/
noncomputable def secondOrderLambda2Plus (β σ μ₀ μ₂ : ℝ) (m n : ℤ) : ℂ :=
  (secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ) + I * (secondOrderLambda2Im β σ μ₀ μ₂ m n : ℂ)
/-- The negative-growth branch $\lambda_{2,-}$ of the $O(\varepsilon^2)$ eigenvalue correction
for $\Delta n = 2$ (4.28a). -/
noncomputable def secondOrderLambda2Minus (β σ μ₀ μ₂ : ℝ) (m n : ℤ) : ℂ :=
  -(secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ) + I * (secondOrderLambda2Im β σ μ₀ μ₂ m n : ℂ)
theorem secondOrderLambda2Plus_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    secondOrderLambda2Plus β σ μ₀ μ₂ m n = (secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ) +
      I * (secondOrderLambda2Im β σ μ₀ μ₂ m n : ℂ) := by rfl
theorem secondOrderLambda2Minus_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    secondOrderLambda2Minus β σ μ₀ μ₂ m n = -(secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ) +
      I * (secondOrderLambda2Im β σ μ₀ μ₂ m n : ℂ) := by rfl

@[simp] theorem secondOrderLambda2Plus_re (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    (secondOrderLambda2Plus β σ μ₀ μ₂ m n).re = secondOrderLambda2Re β σ μ₀ μ₂ m n := by
  rw [secondOrderLambda2Plus_def]; simp
@[simp] theorem secondOrderLambda2Plus_im (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    (secondOrderLambda2Plus β σ μ₀ μ₂ m n).im = secondOrderLambda2Im β σ μ₀ μ₂ m n := by
  rw [secondOrderLambda2Plus_def]; simp
@[simp] theorem secondOrderLambda2Minus_re (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    (secondOrderLambda2Minus β σ μ₀ μ₂ m n).re = -secondOrderLambda2Re β σ μ₀ μ₂ m n := by
  rw [secondOrderLambda2Minus_def]; simp
@[simp] theorem secondOrderLambda2Minus_im (β σ μ₀ μ₂ : ℝ) (m n : ℤ) :
    (secondOrderLambda2Minus β σ μ₀ μ₂ m n).im = secondOrderLambda2Im β σ μ₀ μ₂ m n := by
  rw [secondOrderLambda2Minus_def]; simp

/-- The mode ratio $\gamma_0 = \frac{i \mathcal{S}_2 (\mu_0 + m)}{\lambda_2 + i \mathcal{C}^m}$
from (4.28b), noting $\mathcal{S}_2 = \sigma(Q_{n,n+1} + 2\widehat{u_2}_{-2})$. -/
noncomputable def secondOrderGamma0 (β σ μ₀ μ₂ : ℝ) (m n : ℤ) (lam₂ : ℂ) : ℂ :=
  (I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)) /
    (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ))
theorem secondOrderGamma0_def (β σ μ₀ μ₂ : ℝ) (m n : ℤ) (lam₂ : ℂ) :
    secondOrderGamma0 β σ μ₀ μ₂ m n lam₂ =
      (I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ)) /
        (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) := by rfl

private theorem secondOrderLambda2_branch_solvable {β σ μ₀ μ₂ : ℝ} {m n : ℤ} {lam₂ : ℂ}
    (hre : lam₂.re ≠ 0)
    (hsq : (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ)) *
        (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) =
      (I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ)) *
        (I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ))) :
    DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n lam₂ (secondOrderGamma0 β σ μ₀ μ₂ m n lam₂) := by
  rw [deltaN2SecondOrderSolvable_iff]
  have hdenom : lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ) ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [add_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, zero_re] at hre0
    exact hre hre0
  have h2 : secondOrderGamma0 β σ μ₀ μ₂ m n lam₂ *
      (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) =
        I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) := by
    rw [secondOrderGamma0_def]; exact div_mul_cancel₀ _ hdenom
  refine ⟨?_, h2⟩
  apply mul_right_cancel₀ hdenom
  linear_combination hsq - (I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) *
    ((μ₀ + (n : ℝ) : ℝ) : ℂ)) * h2

/-- When the discriminant (4.28a) is strictly positive, both closed-form branches
$\lambda_{2,+}$ and $\lambda_{2,-}$ together with $\gamma_0(\lambda_{2,\pm})$ (4.28b) satisfy
the nonlinear $O(\varepsilon^2)$ solvability system (4.26a)–(4.26b). -/
theorem deltaN2SecondOrderSolvable_plus {β σ μ₀ μ₂ : ℝ} {m n : ℤ}
    (hD : 0 < secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n (secondOrderLambda2Plus β σ μ₀ μ₂ m n)
      (secondOrderGamma0 β σ μ₀ μ₂ m n (secondOrderLambda2Plus β σ μ₀ μ₂ m n)) := by
  apply secondOrderLambda2_branch_solvable
  · rw [secondOrderLambda2Plus_re]; exact ne_of_gt (Real.sqrt_pos.mpr hD)
  · have hsq : ((secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ)) ^ 2 =
        (secondOrderDiscriminant β σ μ₀ μ₂ m n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hD)
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    rw [secondOrderLambda2Plus_def, secondOrderLambda2Im_def]
    rw [secondOrderDiscriminant_def] at hsq; push_cast at hsq ⊢
    linear_combination hsq - (((secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ) -
        (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ)) / 2) ^ 2 * hI2 -
      (secondOrderCouplingS2 β σ μ₀ n : ℂ) ^ 2 * ((μ₀ : ℂ) + (m : ℂ)) * ((μ₀ : ℂ) + (n : ℂ)) * hI2

theorem deltaN2SecondOrderSolvable_minus {β σ μ₀ μ₂ : ℝ} {m n : ℤ}
    (hD : 0 < secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n (secondOrderLambda2Minus β σ μ₀ μ₂ m n)
      (secondOrderGamma0 β σ μ₀ μ₂ m n (secondOrderLambda2Minus β σ μ₀ μ₂ m n)) := by
  apply secondOrderLambda2_branch_solvable
  · rw [secondOrderLambda2Minus_re]; exact neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hD))
  · have hsq : ((secondOrderLambda2Re β σ μ₀ μ₂ m n : ℂ)) ^ 2 =
        (secondOrderDiscriminant β σ μ₀ μ₂ m n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hD)
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    rw [secondOrderLambda2Minus_def, secondOrderLambda2Im_def]
    rw [secondOrderDiscriminant_def] at hsq; push_cast at hsq ⊢
    linear_combination hsq - (((secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ) -
        (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ)) / 2) ^ 2 * hI2 -
      (secondOrderCouplingS2 β σ μ₀ n : ℂ) ^ 2 * ((μ₀ : ℂ) + (m : ℂ)) * ((μ₀ : ℂ) + (n : ℂ)) * hI2

/-! ## Section 4.2: Floquet Interval $(M_{2,-}, M_{2,+})$, Most Unstable Mode, and Ellipse -/

/-- The center $\frac{\mathcal{P}^m_{\mu_0} - \mathcal{P}^n_{\mu_0}}{c_g(\mu_0+m)-c_g(\mu_0+n)}$
of the $O(\varepsilon^2)$ Floquet parameterization interval (4.29). -/
noncomputable def secondOrderFloquetCenter (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  (secondOrderShiftP β σ μ₀ n m - secondOrderShiftP β σ μ₀ n n) /
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
/-- The half-width of the $O(\varepsilon^2)$ Floquet parameterization interval (4.29). -/
noncomputable def secondOrderFloquetHalfWidth (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  2 * |secondOrderCouplingS2 β σ μ₀ n /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| *
    Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))
/-- The lower endpoint $M_{2,-}$ of the $O(\varepsilon^2)$ Floquet interval (4.29). -/
noncomputable def secondOrderFloquetMinus (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  secondOrderFloquetCenter β σ μ₀ m n - secondOrderFloquetHalfWidth β σ μ₀ m n
/-- The upper endpoint $M_{2,+}$ of the $O(\varepsilon^2)$ Floquet interval (4.29). -/
noncomputable def secondOrderFloquetPlus (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  secondOrderFloquetCenter β σ μ₀ m n + secondOrderFloquetHalfWidth β σ μ₀ m n
theorem secondOrderFloquetCenter_def (β σ μ₀ : ℝ) (m n : ℤ) :
    secondOrderFloquetCenter β σ μ₀ m n =
      (secondOrderShiftP β σ μ₀ n m - secondOrderShiftP β σ μ₀ n n) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) := by
  rfl
theorem secondOrderFloquetHalfWidth_def (β σ μ₀ : ℝ) (m n : ℤ) :
    secondOrderFloquetHalfWidth β σ μ₀ m n =
      2 * |secondOrderCouplingS2 β σ μ₀ n /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| *
        Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl
theorem secondOrderFloquetMinus_def (β σ μ₀ : ℝ) (m n : ℤ) :
    secondOrderFloquetMinus β σ μ₀ m n =
      secondOrderFloquetCenter β σ μ₀ m n - secondOrderFloquetHalfWidth β σ μ₀ m n := by rfl
theorem secondOrderFloquetPlus_def (β σ μ₀ : ℝ) (m n : ℤ) :
    secondOrderFloquetPlus β σ μ₀ m n =
      secondOrderFloquetCenter β σ μ₀ m n + secondOrderFloquetHalfWidth β σ μ₀ m n := by rfl

/-- When $\mathcal{S}_2 \neq 0$, $c_g(\mu_0 + m) \neq c_g(\mu_0 + n)$, and
$(\mu_0 + m)(\mu_0 + n) < 0$, the Floquet interval half-width is strictly positive and
$M_{2,-} < M_{2,+}$. -/
theorem secondOrderFloquetHalfWidth_pos {β σ μ₀ : ℝ} {m n : ℤ}
    (hS2 : secondOrderCouplingS2 β σ μ₀ n ≠ 0)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 < secondOrderFloquetHalfWidth β σ μ₀ m n := by
  rw [secondOrderFloquetHalfWidth_def]
  have habs : 0 < |secondOrderCouplingS2 β σ μ₀ n /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| :=
    abs_pos.mpr (div_ne_zero hS2 (sub_ne_zero.mpr hcg))
  have hsqrt : 0 < Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) :=
    Real.sqrt_pos.mpr (neg_pos.mpr hkrein)
  positivity
theorem secondOrderFloquetMinus_lt_plus {β σ μ₀ : ℝ} {m n : ℤ}
    (hS2 : secondOrderCouplingS2 β σ μ₀ n ≠ 0)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    secondOrderFloquetMinus β σ μ₀ m n < secondOrderFloquetPlus β σ μ₀ m n := by
  rw [secondOrderFloquetMinus_def, secondOrderFloquetPlus_def]
  linarith [secondOrderFloquetHalfWidth_pos hS2 hcg hkrein]

/-- Linear relation between $\mathcal{C}^m_{\mu_2,\mu_0} - \mathcal{C}^n_{\mu_2,\mu_0}$ and
the offset $\mu_2 - \mu_{2,*}$ from the Floquet interval center. -/
theorem secondOrderCoeffC_sub_eq_mul_sub_center {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n =
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) *
        (μ₂ - secondOrderFloquetCenter β σ μ₀ m n) := by
  rw [secondOrderCoeffC_def, secondOrderCoeffC_def, secondOrderFloquetCenter_def]
  rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hcg)]; ring

/-- Expressing the discriminant (4.28a) directly in terms of the Floquet center and half-width
(4.29). -/
theorem secondOrderDiscriminant_eq_center_halfWidth {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) ≤ 0) :
    secondOrderDiscriminant β σ μ₀ μ₂ m n =
      ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 *
        ((secondOrderFloquetHalfWidth β σ μ₀ m n) ^ 2 -
          (μ₂ - secondOrderFloquetCenter β σ μ₀ m n) ^ 2) := by
  rw [secondOrderDiscriminant_def, secondOrderCoeffC_sub_eq_mul_sub_center μ₂ hcg,
    secondOrderFloquetHalfWidth_def]
  rw [mul_pow, mul_pow, sq_abs, div_pow, Real.sq_sqrt (neg_nonneg.mpr hkrein)]
  field_simp [sub_ne_zero.mpr hcg]; ring

/-- The $O(\varepsilon^2)$ discriminant is strictly positive (so $\lambda_2$ has nonzero real
part) if and only if $\mu_2 \in (M_{2,-}, M_{2,+})$ (4.29)–(4.30), and nonnegative if and only if
$\mu_2 \in [M_{2,-}, M_{2,+}]$. -/
theorem secondOrderDiscriminant_pos_iff_mem_floquetInterval {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hS2 : secondOrderCouplingS2 β σ μ₀ n ≠ 0)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 < secondOrderDiscriminant β σ μ₀ μ₂ m n ↔
      secondOrderFloquetMinus β σ μ₀ m n < μ₂ ∧ μ₂ < secondOrderFloquetPlus β σ μ₀ m n := by
  rw [secondOrderDiscriminant_eq_center_halfWidth μ₂ hcg (le_of_lt hkrein),
    secondOrderFloquetMinus_def, secondOrderFloquetPlus_def]
  have hcg_pos : 0 < ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
  have hw_pos : 0 < secondOrderFloquetHalfWidth β σ μ₀ m n :=
    secondOrderFloquetHalfWidth_pos hS2 hcg hkrein
  rw [mul_pos_iff_of_pos_left hcg_pos, sub_pos, sq_lt_sq, abs_of_pos hw_pos, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
theorem secondOrderDiscriminant_nonneg_iff_mem_floquetIcc {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hS2 : secondOrderCouplingS2 β σ μ₀ n ≠ 0)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    0 ≤ secondOrderDiscriminant β σ μ₀ μ₂ m n ↔
      secondOrderFloquetMinus β σ μ₀ m n ≤ μ₂ ∧ μ₂ ≤ secondOrderFloquetPlus β σ μ₀ m n := by
  rw [secondOrderDiscriminant_eq_center_halfWidth μ₂ hcg (le_of_lt hkrein),
    secondOrderFloquetMinus_def, secondOrderFloquetPlus_def]
  have hcg_pos : 0 < ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hcg) two_ne_zero)
  have hw_pos : 0 < secondOrderFloquetHalfWidth β σ μ₀ m n :=
    secondOrderFloquetHalfWidth_pos hS2 hcg hkrein
  rw [mul_nonneg_iff_of_pos_left hcg_pos, sub_nonneg, sq_le_sq, abs_of_pos hw_pos, abs_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- At the Floquet center $\mu_2 = \frac{\mathcal{P}^m - \mathcal{P}^n}{c_g(\mu_0+m)-c_g(\mu_0+n)}$,
the difference $\mathcal{C}^m - \mathcal{C}^n$ vanishes and the discriminant and growth rate
$\text{Re}(\lambda_{2,+})$ achieve their maximum. -/
theorem secondOrderDiscriminant_at_center {β σ μ₀ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderDiscriminant β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) m n =
      -(secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  rw [secondOrderDiscriminant_def,
    secondOrderCoeffC_sub_eq_mul_sub_center (secondOrderFloquetCenter β σ μ₀ m n) hcg]; ring
theorem secondOrderLambda2Re_at_center {β σ μ₀ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderLambda2Re β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) m n =
      |secondOrderCouplingS2 β σ μ₀ n| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by
  rw [secondOrderLambda2Re_def, secondOrderDiscriminant_at_center hcg]
  have hfac : -(secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) =
      (secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
theorem secondOrderLambda2Re_le_at_center {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderLambda2Re β σ μ₀ μ₂ m n ≤
      secondOrderLambda2Re β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) m n := by
  rw [secondOrderLambda2Re_def, secondOrderLambda2Re_def]; apply Real.sqrt_le_sqrt
  rw [secondOrderDiscriminant_at_center hcg, secondOrderDiscriminant_def]
  linarith [sq_nonneg ((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2)]

/-- The $O(\varepsilon^2)$ imaginary-axis center drift coefficient
$\frac{\mathcal{P}^m_{\mu_0} c_g(\mu_0+n) - \mathcal{P}^n_{\mu_0} c_g(\mu_0+m)}
{c_g(\mu_0+m) - c_g(\mu_0+n)}$ appearing in (4.32b), (4.33), and (4.35). -/
noncomputable def secondOrderImagDrift (β σ μ₀ : ℝ) (m n : ℤ) : ℝ :=
  (secondOrderShiftP β σ μ₀ n m * kawaharaGroupVelocity β (μ₀ + (n : ℝ)) -
      secondOrderShiftP β σ μ₀ n n * kawaharaGroupVelocity β (μ₀ + (m : ℝ))) /
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
theorem secondOrderImagDrift_def (β σ μ₀ : ℝ) (m n : ℤ) :
    secondOrderImagDrift β σ μ₀ m n =
      (secondOrderShiftP β σ μ₀ n m * kawaharaGroupVelocity β (μ₀ + (n : ℝ)) -
          secondOrderShiftP β σ μ₀ n n * kawaharaGroupVelocity β (μ₀ + (m : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) := by
  rfl

/-- At the most unstable Floquet correction $\mu_2 = \text{secondOrderFloquetCenter}$, the
second-order imaginary correction $\text{Im}(\lambda_2)$ equals $-\text{secondOrderImagDrift}$. -/
theorem secondOrderLambda2Im_at_center {β σ μ₀ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderLambda2Im β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) m n =
      -secondOrderImagDrift β σ μ₀ m n := by
  rw [secondOrderLambda2Im_def, secondOrderCoeffC_def, secondOrderCoeffC_def,
    secondOrderFloquetCenter_def, secondOrderImagDrift_def]
  field_simp [sub_ne_zero.mpr hcg]; ring

/-- The truncated $O(\varepsilon^2)$ expansion of the most unstable Floquet exponent $\mu_*$
(4.31) for $\Delta n = 2$. -/
noncomputable def deltaN2MostUnstableFloquet (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  μ₀ + secondOrderFloquetCenter β σ μ₀ m n * ε ^ 2
/-- The truncated $O(\varepsilon^2)$ expansion of the maximum growth rate $\lambda_{*,r}$
(4.32a) for $\Delta n = 2$. -/
noncomputable def deltaN2MostUnstableRe (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  ε ^ 2 * |secondOrderCouplingS2 β σ μ₀ n| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))
/-- The truncated $O(\varepsilon^2)$ expansion of the drifted imaginary frequency
$\lambda_{*,i}$ (4.32b) for $\Delta n = 2$. -/
noncomputable def deltaN2MostUnstableIm (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  -kawaharaOmega β (μ₀ + (n : ℝ)) - secondOrderImagDrift β σ μ₀ m n * ε ^ 2
theorem deltaN2MostUnstableFloquet_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    deltaN2MostUnstableFloquet β σ μ₀ ε m n =
      μ₀ + secondOrderFloquetCenter β σ μ₀ m n * ε ^ 2 := by rfl
theorem deltaN2MostUnstableRe_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    deltaN2MostUnstableRe β σ μ₀ ε m n = ε ^ 2 * |secondOrderCouplingS2 β σ μ₀ n| *
      Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl
theorem deltaN2MostUnstableIm_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    deltaN2MostUnstableIm β σ μ₀ ε m n =
      -kawaharaOmega β (μ₀ + (n : ℝ)) - secondOrderImagDrift β σ μ₀ m n * ε ^ 2 := by rfl

/-- Exact relation between $\text{Im}(\lambda_2) + \text{secondOrderImagDrift}$ and
$\frac{\mathcal{C}^m - \mathcal{C}^n}{2}$ for all $\mu_2 \in \mathbb{R}$, eliminating $\mu_2$
between the real and imaginary parts of $\lambda_2$. -/
theorem secondOrderLambda2Im_add_imagDrift {β σ μ₀ : ℝ} (μ₂ : ℝ) {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    secondOrderLambda2Im β σ μ₀ μ₂ m n + secondOrderImagDrift β σ μ₀ m n =
      -((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) *
        ((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) := by
  rw [secondOrderLambda2Im_def, secondOrderImagDrift_def, secondOrderCoeffC_def,
    secondOrderCoeffC_def]
  field_simp [sub_ne_zero.mpr hcg]; ring

/-- The $O(\varepsilon^2)$ real part $\lambda_r = \varepsilon^2 \text{Re}(\lambda_{2,+})$ of the
$\Delta n = 2$ high-frequency isola parameterized by $\mu_2$. -/
noncomputable def deltaN2IsolaRe (β σ μ₀ μ₂ ε : ℝ) (m n : ℤ) : ℝ :=
  ε ^ 2 * secondOrderLambda2Re β σ μ₀ μ₂ m n
/-- The $O(\varepsilon^2)$ imaginary part
$\lambda_i = -\Omega(\mu_0 + n) + \varepsilon^2 \text{Im}(\lambda_2)$ of the $\Delta n = 2$
high-frequency isola parameterized by $\mu_2$. -/
noncomputable def deltaN2IsolaIm (β σ μ₀ μ₂ ε : ℝ) (m n : ℤ) : ℝ :=
  -kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderLambda2Im β σ μ₀ μ₂ m n
theorem deltaN2IsolaRe_def (β σ μ₀ μ₂ ε : ℝ) (m n : ℤ) :
    deltaN2IsolaRe β σ μ₀ μ₂ ε m n = ε ^ 2 * secondOrderLambda2Re β σ μ₀ μ₂ m n := by rfl
theorem deltaN2IsolaIm_def (β σ μ₀ μ₂ ε : ℝ) (m n : ℤ) :
    deltaN2IsolaIm β σ μ₀ μ₂ ε m n =
      -kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderLambda2Im β σ μ₀ μ₂ m n := by rfl

/-- At $\mu_2 = \text{secondOrderFloquetCenter}$, the $\Delta n = 2$ isola parameterization
attains the most unstable spectral element $(\lambda_{*,r}, \lambda_{*,i})$ (4.32a)–(4.32b). -/
theorem deltaN2IsolaRe_at_center {β σ μ₀ ε : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    deltaN2IsolaRe β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) ε m n =
      deltaN2MostUnstableRe β σ μ₀ ε m n := by
  rw [deltaN2IsolaRe_def, secondOrderLambda2Re_at_center hcg, deltaN2MostUnstableRe_def]; ring
theorem deltaN2IsolaIm_at_center {β σ μ₀ ε : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    deltaN2IsolaIm β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) ε m n =
      deltaN2MostUnstableIm β σ μ₀ ε m n := by
  rw [deltaN2IsolaIm_def, secondOrderLambda2Im_at_center hcg, deltaN2MostUnstableIm_def]; ring

/-- The $\Delta n = 2$ drifted asymptotic ellipse equation (4.33) for all
$\mu_2 \in [M_{2,-}, M_{2,+}]$. -/
theorem deltaN2_asymptotic_ellipse_eq {β σ μ₀ μ₂ ε : ℝ} {m n : ℤ} (hε : ε ≠ 0)
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_add : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hD : 0 ≤ secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    (deltaN2IsolaRe β σ μ₀ μ₂ ε m n) ^ 2 / ε ^ 4 +
      (deltaN2IsolaIm β σ μ₀ μ₂ ε m n + kawaharaOmega β (μ₀ + (n : ℝ)) +
          ε ^ 2 * secondOrderImagDrift β σ μ₀ m n) ^ 2 /
        (ε ^ 4 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
      -(secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  rw [deltaN2IsolaRe_def, deltaN2IsolaIm_def]
  have hε4 : ε ^ 4 ≠ 0 := pow_ne_zero 4 hε
  have hratio_ne : (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ≠ 0 :=
    div_ne_zero hcg_add (sub_ne_zero.mpr hcg_sub)
  have hre_sq : (ε ^ 2 * secondOrderLambda2Re β σ μ₀ μ₂ m n) ^ 2 / ε ^ 4 =
      secondOrderDiscriminant β σ μ₀ μ₂ m n := by
    have h1 : (ε ^ 2 * secondOrderLambda2Re β σ μ₀ μ₂ m n) ^ 2 / ε ^ 4 =
        (secondOrderLambda2Re β σ μ₀ μ₂ m n) ^ 2 := by field_simp [hε4]
    rw [h1, secondOrderLambda2Re_def, Real.sq_sqrt hD]
  have him_shift : -kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderLambda2Im β σ μ₀ μ₂ m n +
      kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderImagDrift β σ μ₀ m n =
    ε ^ 2 * (secondOrderLambda2Im β σ μ₀ μ₂ m n + secondOrderImagDrift β σ μ₀ m n) := by ring
  rw [hre_sq, him_shift, secondOrderLambda2Im_add_imagDrift μ₂ hcg_sub]
  have him_sq : (ε ^ 2 * (-((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) *
      ((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2))) ^ 2 /
    (ε ^ 4 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
    ((secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n) / 2) ^ 2 := by
    field_simp [hε4, hratio_ne]
  rw [him_sq, secondOrderDiscriminant_def]; ring

/-- The real semi-axis $a_2 = \varepsilon^2 |\mathcal{S}_2|\sqrt{-(\mu_0+m)(\mu_0+n)}$ (4.34a)
of the $\Delta n = 2$ high-frequency isola ellipse. -/
noncomputable def secondOrderSemiAxisA (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  ε ^ 2 * |secondOrderCouplingS2 β σ μ₀ n| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))
/-- The imaginary semi-axis
$b_2 = a_2 \left|\frac{c_g(\mu_0+m) + c_g(\mu_0+n)}{c_g(\mu_0+m) - c_g(\mu_0+n)}\right|$
(4.34b) of the $\Delta n = 2$ high-frequency isola ellipse. -/
noncomputable def secondOrderSemiAxisB (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  secondOrderSemiAxisA β σ μ₀ ε m n *
    |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))|
theorem secondOrderSemiAxisA_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    secondOrderSemiAxisA β σ μ₀ ε m n = ε ^ 2 * |secondOrderCouplingS2 β σ μ₀ n| *
      Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl
theorem secondOrderSemiAxisB_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    secondOrderSemiAxisB β σ μ₀ ε m n = secondOrderSemiAxisA β σ μ₀ ε m n *
      |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| := by
  rfl

/-- Normalized semi-axis form of the $\Delta n = 2$ drifted ellipse (4.33)–(4.34b):
$\frac{\lambda_r^2}{a_2^2} + \frac{(\lambda_i - \lambda_{*,i})^2}{b_2^2} = 1$. -/
theorem deltaN2_asymptotic_ellipse_semiAxes_eq {β σ μ₀ μ₂ ε : ℝ} {m n : ℤ}
    (hε : ε ≠ 0) (hS2 : secondOrderCouplingS2 β σ μ₀ n ≠ 0)
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_add : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0)
    (hD : 0 ≤ secondOrderDiscriminant β σ μ₀ μ₂ m n) :
    (deltaN2IsolaRe β σ μ₀ μ₂ ε m n) ^ 2 / (secondOrderSemiAxisA β σ μ₀ ε m n) ^ 2 +
      (deltaN2IsolaIm β σ μ₀ μ₂ ε m n - deltaN2MostUnstableIm β σ μ₀ ε m n) ^ 2 /
        (secondOrderSemiAxisB β σ μ₀ ε m n) ^ 2 = 1 := by
  have hell := deltaN2_asymptotic_ellipse_eq hε hcg_sub hcg_add hD
  let D0 : ℝ := -(secondOrderCouplingS2 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))
  let Rcg : ℝ := (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
  have hRHS_pos : 0 < D0 := by
    dsimp [D0]; have hS2_sq : 0 < (secondOrderCouplingS2 β σ μ₀ n) ^ 2 := sq_pos_of_ne_zero hS2
    nlinarith
  have ha2_sq : (secondOrderSemiAxisA β σ μ₀ ε m n) ^ 2 = ε ^ 4 * D0 := by
    dsimp [D0]
    rw [secondOrderSemiAxisA_def, mul_pow, mul_pow, sq_abs,
      Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hkrein))]; ring
  have hb2_sq : (secondOrderSemiAxisB β σ μ₀ ε m n) ^ 2 = (ε ^ 4 * Rcg ^ 2) * D0 := by
    dsimp [Rcg]; rw [secondOrderSemiAxisB_def, mul_pow, ha2_sq, sq_abs]; ring
  have him_diff : deltaN2IsolaIm β σ μ₀ μ₂ ε m n - deltaN2MostUnstableIm β σ μ₀ ε m n =
      deltaN2IsolaIm β σ μ₀ μ₂ ε m n + kawaharaOmega β (μ₀ + (n : ℝ)) +
        ε ^ 2 * secondOrderImagDrift β σ μ₀ m n := by rw [deltaN2MostUnstableIm_def]; ring
  rw [him_diff, ha2_sq, hb2_sq,
    ← div_div ((deltaN2IsolaRe β σ μ₀ μ₂ ε m n) ^ 2) (ε ^ 4) D0,
    ← div_div ((deltaN2IsolaIm β σ μ₀ μ₂ ε m n + kawaharaOmega β (μ₀ + (n : ℝ)) +
        ε ^ 2 * secondOrderImagDrift β σ μ₀ m n) ^ 2) (ε ^ 4 * Rcg ^ 2) D0, ← add_div]
  dsimp [Rcg, D0]; rw [hell, div_self (ne_of_gt hRHS_pos)]

/-! ## Section 4.3: $\Delta n \ge 3$ Hierarchy and $\Delta n = 3$ Asymptotic Ellipse -/

/-- The third-order coupling coefficient $\mathcal{S}_3$ (4.36) governing the $\Delta n = 3$
high-frequency instability at $O(\varepsilon^3)$. -/
noncomputable def thirdOrderCouplingS3 (β σ μ₀ : ℝ) (n : ℤ) : ℝ :=
  σ * (modeCouplingQ β σ μ₀ n (n + 1) * modeCouplingQ β σ μ₀ n (n + 2) +
    2 * stokesU2Mode2 β σ * (modeCouplingQ β σ μ₀ n (n + 1) + modeCouplingQ β σ μ₀ n (n + 2)) +
    2 * stokesU3Mode3 β σ)
theorem thirdOrderCouplingS3_def (β σ μ₀ : ℝ) (n : ℤ) :
    thirdOrderCouplingS3 β σ μ₀ n =
      σ * (modeCouplingQ β σ μ₀ n (n + 1) * modeCouplingQ β σ μ₀ n (n + 2) +
        2 * stokesU2Mode2 β σ *
          (modeCouplingQ β σ μ₀ n (n + 1) + modeCouplingQ β σ μ₀ n (n + 2)) +
        2 * stokesU3Mode3 β σ) := by rfl

/-- The $O(\varepsilon^3)$ real semi-axis
$a_3 = \varepsilon^3 |\mathcal{S}_3|\sqrt{-(\mu_0 + m)(\mu_0 + n)}$
of the $\Delta n = 3$ high-frequency isola ellipse (4.35). -/
noncomputable def thirdOrderSemiAxisA (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  ε ^ 3 * |thirdOrderCouplingS3 β σ μ₀ n| * Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))))
/-- The $O(\varepsilon^3)$ imaginary semi-axis
$b_3 = a_3 \left|\frac{c_g(\mu_0+m) + c_g(\mu_0+n)}{c_g(\mu_0+m) - c_g(\mu_0+n)}\right|$
of the $\Delta n = 3$ high-frequency isola ellipse (4.35). -/
noncomputable def thirdOrderSemiAxisB (β σ μ₀ ε : ℝ) (m n : ℤ) : ℝ :=
  thirdOrderSemiAxisA β σ μ₀ ε m n *
    |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))|
theorem thirdOrderSemiAxisA_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    thirdOrderSemiAxisA β σ μ₀ ε m n = ε ^ 3 * |thirdOrderCouplingS3 β σ μ₀ n| *
      Real.sqrt (-((μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)))) := by rfl
theorem thirdOrderSemiAxisB_def (β σ μ₀ ε : ℝ) (m n : ℤ) :
    thirdOrderSemiAxisB β σ μ₀ ε m n = thirdOrderSemiAxisA β σ μ₀ ε m n *
      |(kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))| := by
  rfl

/-- The $O(\varepsilon^3)$ discriminant for the $\Delta n = 3$ high-frequency isola (4.35). -/
noncomputable def thirdOrderDiscriminant (β σ μ₀ δ : ℝ) (m n : ℤ) : ℝ :=
  -δ ^ 2 - (thirdOrderCouplingS3 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ))
/-- The parameterized $O(\varepsilon^3)$ real part $\lambda_r$ of the $\Delta n = 3$
high-frequency isola (4.35). -/
noncomputable def deltaN3IsolaRe (β σ μ₀ δ ε : ℝ) (m n : ℤ) : ℝ :=
  ε ^ 3 * Real.sqrt (thirdOrderDiscriminant β σ μ₀ δ m n)
/-- The parameterized imaginary part $\lambda_i$ of the $\Delta n = 3$ isola, incorporating
the universal $O(\varepsilon^2)$ center drift from the shared $O(\varepsilon^2)$ problem
(lines 486, 493). -/
noncomputable def deltaN3IsolaIm (β σ μ₀ δ ε : ℝ) (m n : ℤ) : ℝ :=
  -kawaharaOmega β (μ₀ + (n : ℝ)) - ε ^ 2 * secondOrderImagDrift β σ μ₀ m n -
    ε ^ 3 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) * δ
theorem thirdOrderDiscriminant_def (β σ μ₀ δ : ℝ) (m n : ℤ) :
    thirdOrderDiscriminant β σ μ₀ δ m n =
      -δ ^ 2 - (thirdOrderCouplingS3 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by rfl
theorem deltaN3IsolaRe_def (β σ μ₀ δ ε : ℝ) (m n : ℤ) :
    deltaN3IsolaRe β σ μ₀ δ ε m n =
      ε ^ 3 * Real.sqrt (thirdOrderDiscriminant β σ μ₀ δ m n) := by rfl
theorem deltaN3IsolaIm_def (β σ μ₀ δ ε : ℝ) (m n : ℤ) :
    deltaN3IsolaIm β σ μ₀ δ ε m n =
      -kawaharaOmega β (μ₀ + (n : ℝ)) - ε ^ 2 * secondOrderImagDrift β σ μ₀ m n -
        ε ^ 3 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) * δ := by rfl

/-- At the center $\delta = 0$ of the $\Delta n = 3$ isola, the imaginary part coincides with
the $O(\varepsilon^2)$-drifted center $\lambda_{*,i}$ of the $\Delta n = 2$ isola (line 493). -/
theorem deltaN3IsolaIm_at_zero (β σ μ₀ ε : ℝ) (m n : ℤ) :
    deltaN3IsolaIm β σ μ₀ 0 ε m n = deltaN2MostUnstableIm β σ μ₀ ε m n := by
  rw [deltaN3IsolaIm_def, deltaN2MostUnstableIm_def]; ring

/-- The $\Delta n = 3$ drifted asymptotic ellipse equation (4.35). -/
theorem deltaN3_asymptotic_ellipse_eq {β σ μ₀ δ ε : ℝ} {m n : ℤ} (hε : ε ≠ 0)
    (hcg_sub : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hcg_add : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0)
    (hD : 0 ≤ thirdOrderDiscriminant β σ μ₀ δ m n) :
    (deltaN3IsolaRe β σ μ₀ δ ε m n) ^ 2 / ε ^ 6 +
      (deltaN3IsolaIm β σ μ₀ δ ε m n + kawaharaOmega β (μ₀ + (n : ℝ)) +
          ε ^ 2 * secondOrderImagDrift β σ μ₀ m n) ^ 2 /
        (ε ^ 6 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
            kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
          (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
            kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
      -(thirdOrderCouplingS3 β σ μ₀ n) ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) := by
  rw [deltaN3IsolaRe_def, deltaN3IsolaIm_def]
  have hε6 : ε ^ 6 ≠ 0 := pow_ne_zero 6 hε
  have hratio_ne : (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
      kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
    (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ≠ 0 :=
    div_ne_zero hcg_add (sub_ne_zero.mpr hcg_sub)
  have hre_sq : (ε ^ 3 * Real.sqrt (thirdOrderDiscriminant β σ μ₀ δ m n)) ^ 2 / ε ^ 6 =
      thirdOrderDiscriminant β σ μ₀ δ m n := by
    have h1 : (ε ^ 3 * Real.sqrt (thirdOrderDiscriminant β σ μ₀ δ m n)) ^ 2 / ε ^ 6 =
        (Real.sqrt (thirdOrderDiscriminant β σ μ₀ δ m n)) ^ 2 := by field_simp [hε6]
    rw [h1, Real.sq_sqrt hD]
  have him_sq : (-kawaharaOmega β (μ₀ + (n : ℝ)) - ε ^ 2 * secondOrderImagDrift β σ μ₀ m n -
      ε ^ 3 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) * δ +
      kawaharaOmega β (μ₀ + (n : ℝ)) + ε ^ 2 * secondOrderImagDrift β σ μ₀ m n) ^ 2 /
    (ε ^ 6 * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) + kawaharaGroupVelocity β (μ₀ + (n : ℝ))) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ)))) ^ 2) =
      δ ^ 2 := by field_simp [hε6, hratio_ne]; ring
  rw [hre_sq, him_sq, thirdOrderDiscriminant_def]; ring

end Papers.arxiv_2101_06601
