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

public import Papers.arxiv_2101_06601.PerturbationOperators

/-!
# Third-Order ($\Delta n = 3$) Perturbation Hierarchy and Coupling $\mathcal{S}_3$

This module formalizes the genuine PDE perturbation hierarchy for the $\Delta n = 3$
high-frequency instability isola ($m - n = 3$) in Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **First-order solvability** (`deltaN3_firstOrder_l2Inner_iff`): $L^2_{\mathrm{per}}(0, 2\pi)$
   projection of $\lambda_1 w_0 - \mathcal{L}_1 w_0$ onto $e^{inx}$ and $e^{imx}$ forces
   $\lambda_1 = 0$ and $\mu_1 = 0$.
2. **Second-order solvability and center drift** (`deltaN3_secondOrder_l2Inner_iff`):
   $L^2_{\mathrm{per}}(0, 2\pi)$ projection of
   $\lambda_2 w_0 - \mathcal{L}_2|_{\mu_1=0} w_0 - \mathcal{L}_1|_{\mu_1=0} w_1$ onto $e^{inx}$
   and $e^{imx}$ forces $\mu_2 = \mathrm{secondOrderFloquetCenter}$ and
   $\lambda_2 = -i\,\mathrm{secondOrderImagDrift}$.
3. **Second-order non-secular mode $n + 2$** (`deltaN3_w2_mode_n_add_two_solves`): verification
   that $w_{2,n+2} = Q_{n,n+2}(Q_{n,n+1} + 2\widehat{u_2}_2)$ solves the mode-$(n+2)$ equation.
4. **Third-order off-diagonal coupling** (`deltaN3_thirdOrder_coupling_eq_S3`): derivation of
   the $O(\varepsilon^3)$ coupling coefficient $\mathcal{S}_3$ from the $m$-th Fourier
   projection of $-2\sigma(i\mu_0 + \partial_x)(u_3 e^{inx} + u_2 Q_{n,n+1} e^{i(n+1)x}
   + u_1 w_{2,n+2} e^{i(n+2)x})$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

attribute [local fun_prop] continuous_fourierMode differentiable_fourierMode contDiff_fourierMode

/-! ## First-Order Eigenfunction Profile and Mode-Projection Helpers -/

/-- The first-order eigenfunction correction $w_1(x)$ in the $\Delta n = 3$ hierarchy:
$w_1(x) = Q_{n,n-1} e^{i(n-1)x} + Q_{n,n+1} e^{i(n+1)x} + \gamma_0 Q_{n,m-1} e^{i(m-1)x}
  + \gamma_0 Q_{n,m+1} e^{i(m+1)x} + \gamma_1 e^{imx}$. -/
noncomputable def deltaN3FirstOrderProfile (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) : ℂ :=
  (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
    (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) x +
    γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ) * fourierMode ((m - 1 : ℤ) : ℝ) x +
    γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) x +
    γ₁ * fourierMode (m : ℝ) x

/-- Definitional unfolding of `deltaN3FirstOrderProfile`. -/
theorem deltaN3FirstOrderProfile_def (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (x : ℝ) :
    deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁ x =
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
        (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) x +
        γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ) * fourierMode ((m - 1 : ℤ) : ℝ) x +
        γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) x +
        γ₁ * fourierMode (m : ℝ) x := by rfl

private theorem fourierMode_int_mul (a b : ℤ) (y : ℝ) :
    fourierMode (a : ℝ) y * fourierMode (b : ℝ) y = fourierMode ((a + b : ℤ) : ℝ) y := by
  rw [← fourierMode_add]
  congr 1
  push_cast
  ring

private theorem contDiff_leadingOrderEigenfunction (n m : ℤ) (γ₀ : ℂ) (k : ℕ) :
    ContDiff ℝ k (leadingOrderEigenfunction n m γ₀) := by
  rw [show leadingOrderEigenfunction n m γ₀ =
      fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y from
    funext (leadingOrderEigenfunction_def n m γ₀)]
  fun_prop

private theorem contDiff_deltaN3FirstOrderProfile (β σ μ₀ : ℝ) (m n : ℤ) (γ₀ γ₁ : ℂ) (k : ℕ) :
    ContDiff ℝ k (deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁) := by
  rw [show deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁ = fun y =>
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) y +
        γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ) * fourierMode ((m - 1 : ℤ) : ℝ) y +
        γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) y +
        γ₁ * fourierMode (m : ℝ) y from
    funext (deltaN3FirstOrderProfile_def β σ μ₀ m n γ₀ γ₁)]
  fun_prop

private theorem fourierCoeff2Pi_add_const_mul {f g : ℝ → ℂ} (c : ℂ)
    (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fourierCoeff2Pi (fun x => f x + c * g x) k =
      fourierCoeff2Pi f k + c * fourierCoeff2Pi g k := by
  rw [fourierCoeff2Pi_add hf (hg.const_mul c), fourierCoeff2Pi_const_mul]

private theorem firstOrderPerturbationOp_five_modes (β σ μ₀ μ₁ : ℝ)
    (c₁ c₂ c₃ c₄ c₅ : ℂ) (k₁ k₂ k₃ k₄ k₅ : ℤ) (x : ℝ) :
    firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
        (fun y => c₁ * fourierMode (k₁ : ℝ) y + c₂ * fourierMode (k₂ : ℝ) y +
          c₃ * fourierMode (k₃ : ℝ) y + c₄ * fourierMode (k₄ : ℝ) y +
          c₅ * fourierMode (k₅ : ℝ) y) x =
      c₁ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₁ : ℝ) y) x +
        c₂ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₂ : ℝ) y) x +
        c₃ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₃ : ℝ) y) x +
        c₄ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₄ : ℝ) y) x +
        c₅ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₅ : ℝ) y) x := by
  rw [firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
    firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
    firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
    firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
    firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₁ (contDiff_fourierMode _ 4) x,
    firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₂ (contDiff_fourierMode _ 4) x,
    firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₃ (contDiff_fourierMode _ 4) x,
    firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₄ (contDiff_fourierMode _ 4) x,
    firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₅ (contDiff_fourierMode _ 4) x]

private theorem fourierCoeff2Pi_firstOrderPerturbationOp_five_modes (β σ μ₀ μ₁ : ℝ)
    (c₁ c₂ c₃ c₄ c₅ : ℂ) (k₁ k₂ k₃ k₄ k₅ k : ℤ) :
    fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
        (fun y => c₁ * fourierMode (k₁ : ℝ) y + c₂ * fourierMode (k₂ : ℝ) y +
          c₃ * fourierMode (k₃ : ℝ) y + c₄ * fourierMode (k₄ : ℝ) y +
          c₅ * fourierMode (k₅ : ℝ) y)) k =
      c₁ * fourierCoeff2Pi
          (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₁ : ℝ) y)) k +
        c₂ * fourierCoeff2Pi
          (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₂ : ℝ) y)) k +
        c₃ * fourierCoeff2Pi
          (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₃ : ℝ) y)) k +
        c₄ * fourierCoeff2Pi
          (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₄ : ℝ) y)) k +
        c₅ * fourierCoeff2Pi
          (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (k₅ : ℝ) y)) k := by
  have hc : ∀ j : ℤ, Continuous
      (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j : ℝ) y)) :=
    fun j => continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ (contDiff_fourierMode _ 4)
  have h1 := (hc k₁).const_mul c₁
  have h2 := h1.fun_add ((hc k₂).const_mul c₂)
  have h3 := h2.fun_add ((hc k₃).const_mul c₃)
  have h4 := h3.fun_add ((hc k₄).const_mul c₄)
  rw [funext (firstOrderPerturbationOp_five_modes β σ μ₀ μ₁ c₁ c₂ c₃ c₄ c₅ k₁ k₂ k₃ k₄ k₅),
    fourierCoeff2Pi_add_const_mul c₅ h4 (hc k₅),
    fourierCoeff2Pi_add_const_mul c₄ h3 (hc k₄),
    fourierCoeff2Pi_add_const_mul c₃ h2 (hc k₃),
    fourierCoeff2Pi_add_const_mul c₂ h1 (hc k₂),
    fourierCoeff2Pi_const_mul]

private theorem fourierCoeff2Pi_deltaN3_secondOrder_rhs (β σ μ₀ μ₂ : ℝ) (m n : ℤ)
    (lam₂ γ₀ γ₁ : ℂ) (k : ℤ) :
    let w₀ := leadingOrderEigenfunction n m γ₀
    let w₁ := deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁
    fourierCoeff2Pi (fun y => lam₂ * w₀ y -
        secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ y -
        firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w₁ y) k =
      lam₂ * (fourierCoeff2Pi (fun y => fourierMode (n : ℝ) y) k +
          γ₀ * fourierCoeff2Pi (fun y => fourierMode (m : ℝ) y) k) -
        (fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
            μ₀ 0 μ₂ (fun y => fourierMode (n : ℝ) y)) k +
          γ₀ * fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ
            (stokesC2 β σ) μ₀ 0 μ₂ (fun y => fourierMode (m : ℝ) y)) k) -
        ((modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierCoeff2Pi (firstOrderPerturbationOp
            stokesU1 β σ μ₀ 0 (fun y => fourierMode ((n - 1 : ℤ) : ℝ) y)) k +
          (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierCoeff2Pi (firstOrderPerturbationOp
            stokesU1 β σ μ₀ 0 (fun y => fourierMode ((n + 1 : ℤ) : ℝ) y)) k +
          (γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ)) * fourierCoeff2Pi (firstOrderPerturbationOp
            stokesU1 β σ μ₀ 0 (fun y => fourierMode ((m - 1 : ℤ) : ℝ) y)) k +
          (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierCoeff2Pi (firstOrderPerturbationOp
            stokesU1 β σ μ₀ 0 (fun y => fourierMode ((m + 1 : ℤ) : ℝ) y)) k +
          γ₁ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode (m : ℝ) y)) k) := by
  intro w₀ w₁
  have hw0_eq : w₀ = fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y :=
    funext (leadingOrderEigenfunction_def n m γ₀)
  have hw1_eq : w₁ = fun y =>
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ)) * fourierMode ((m - 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierMode ((m + 1 : ℤ) : ℝ) y +
        γ₁ * fourierMode (m : ℝ) y :=
    funext fun y => by dsimp only [w₁]; rw [deltaN3FirstOrderProfile_def]
  have hw0_cd : ContDiff ℝ 4 w₀ := contDiff_leadingOrderEigenfunction n m γ₀ 4
  have hw1_cd : ContDiff ℝ 4 w₁ := contDiff_deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁ 4
  have hL2_eq : secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ w₀ = fun x =>
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ (fun y => fourierMode (n : ℝ) y) x +
      γ₀ * secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ (fun y => fourierMode (m : ℝ) y) x := funext fun x => by
    rw [hw0_eq, secondOrderPerturbationOp_linear stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
      μ₀ 0 μ₂ γ₀ (contDiff_fourierMode _ 4) (contDiff_fourierMode _ 4) x]
  have hL2c := continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ 0 μ₂ hw0_cd
  have hL1c := continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ 0 hw1_cd
  have hsub1 : Continuous fun y => lam₂ * w₀ y -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ y :=
    (hw0_cd.continuous.const_mul lam₂).fun_sub hL2c
  rw [fourierCoeff2Pi_sub hsub1 hL1c,
    fourierCoeff2Pi_sub (hw0_cd.continuous.const_mul lam₂) hL2c,
    fourierCoeff2Pi_const_mul, hw0_eq,
    fourierCoeff2Pi_add_const_mul γ₀ (continuous_fourierMode _) (continuous_fourierMode _),
    ← hw0_eq, hL2_eq,
    fourierCoeff2Pi_add_const_mul γ₀
      (continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ 0 μ₂ (contDiff_fourierMode _ 4))
      (continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ 0 μ₂ (contDiff_fourierMode _ 4)),
    hw1_eq, fourierCoeff2Pi_firstOrderPerturbationOp_five_modes]

private theorem fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift (β σ μ₀ : ℝ) (N k : ℤ) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ 0 (fun y => fourierMode (N : ℝ) y)) k =
      (if N + 1 = k then I * (σ : ℂ) * ((μ₀ + (N : ℝ) + 1 : ℝ) : ℂ) else 0) +
      (if N - 1 = k then I * (σ : ℂ) * ((μ₀ + (N : ℝ) - 1 : ℝ) : ℂ) else 0) := by
  rw [fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
  simp

private theorem fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift (β σ μ₀ μ₂ : ℝ) (N k : ℤ) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      (if N = k then I * (-(μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) +
          ((μ₀ + (N : ℝ) : ℝ) : ℂ) *
            ((stokesC2 β σ : ℂ) + 2 * (σ : ℂ) * (stokesU2Mode0 β σ : ℂ))) else 0) +
      (if N + 2 = k then 2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) *
        ((μ₀ + (N : ℝ) + 2 : ℝ) : ℂ) else 0) +
      (if N - 2 = k then 2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) *
        ((μ₀ + (N : ℝ) - 2 : ℝ) : ℂ) else 0) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp

/-! ## Main $\Delta n = 3$ Hierarchy Theorems -/

/-- At $O(\varepsilon)$ for $\Delta n = 3$ ($m - n = 3$), projecting
$\lambda_1 w_0 - \mathcal{L}_1 w_0$ onto $e^{inx}$ and $e^{imx}$ in $L^2_{\mathrm{per}}(0, 2\pi)$
forces $\lambda_1 = 0$ and $\mu_1 = 0$ whenever $c_g(\mu_0+m) \neq c_g(\mu_0+n)$ and
$\gamma_0 \neq 0$. -/
theorem deltaN3_firstOrder_l2Inner_iff (β σ μ₀ μ₁ : ℝ) {m n : ℤ} (hmn : m - n = 3)
    (lam₁ γ₀ : ℂ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hγ₀ : γ₀ ≠ 0) :
    let w₀ := leadingOrderEigenfunction n m γ₀
    let rhs1 := fun x => lam₁ * w₀ x - firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w₀ x
    l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs1 = 0 ∧
        l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs1 = 0 ↔
      lam₁ = 0 ∧ μ₁ = 0 := by
  intro w₀ rhs1
  have hm : m = n + 3 := by omega
  have hw0_eq : w₀ = fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y :=
    funext (leadingOrderEigenfunction_def n m γ₀)
  have hw0_cd : ContDiff ℝ 4 w₀ := contDiff_leadingOrderEigenfunction n m γ₀ 4
  have hL1_eq : firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w₀ = fun x =>
      firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (n : ℝ) y) x +
      γ₀ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (m : ℝ) y) x :=
    funext fun x => by
      rw [hw0_eq, firstOrderPerturbationOp_linear stokesU1 β σ μ₀ μ₁ γ₀
        (contDiff_fourierMode _ 4) (contDiff_fourierMode _ 4) x]
  have hproj : ∀ k : ℤ, fourierCoeff2Pi rhs1 k =
      lam₁ * (fourierCoeff2Pi (fun y => fourierMode (n : ℝ) y) k +
          γ₀ * fourierCoeff2Pi (fun y => fourierMode (m : ℝ) y) k) -
        (fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
            (fun y => fourierMode (n : ℝ) y)) k +
          γ₀ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
            (fun y => fourierMode (m : ℝ) y)) k) := fun k => by
    dsimp only [rhs1]
    have hL1c := continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ hw0_cd
    rw [fourierCoeff2Pi_sub (hw0_cd.continuous.const_mul lam₁) hL1c, fourierCoeff2Pi_const_mul,
      hw0_eq, fourierCoeff2Pi_add_const_mul γ₀ (continuous_fourierMode _)
        (continuous_fourierMode _),
      ← hw0_eq, hL1_eq,
      fourierCoeff2Pi_add_const_mul γ₀
        (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ (contDiff_fourierMode _ 4))
        (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ (contDiff_fourierMode _ 4))]
  have hn_proj : fourierCoeff2Pi rhs1 n =
      lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (n : ℝ)) : ℂ) := by
    rw [hproj n, fourierCoeff2Pi_fourierMode, fourierCoeff2Pi_fourierMode,
      fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode,
      fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
    simp only [hm, show n + 3 ≠ n by omega, show n + 1 ≠ n by omega,
      show n - 1 ≠ n by omega, show n + 3 + 1 ≠ n by omega,
      show n + 3 - 1 ≠ n by omega, ↓reduceIte]
    ring
  have hm_proj : fourierCoeff2Pi rhs1 m =
      γ₀ * (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) := by
    rw [hproj m, fourierCoeff2Pi_fourierMode, fourierCoeff2Pi_fourierMode,
      fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode,
      fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
    simp only [hm, show n ≠ n + 3 by omega, show n + 1 ≠ n + 3 by omega,
      show n - 1 ≠ n + 3 by omega, show n + 3 + 1 ≠ n + 3 by omega,
      show n + 3 - 1 ≠ n + 3 by omega, ↓reduceIte]
    ring
  rw [l2Inner2Pi_fourierMode_eq_zero_iff, l2Inner2Pi_fourierMode_eq_zero_iff, hn_proj, hm_proj,
    ← deltaN2FirstOrderSolvable_iff, deltaN2FirstOrderSolvable_iff_eq_zero hcg hγ₀]

/-- At $O(\varepsilon^2)$ for $\Delta n = 3$ ($m - n = 3$), projecting
$\lambda_2 w_0 - \mathcal{L}_2|_{\mu_1=0} w_0 - \mathcal{L}_1|_{\mu_1=0} w_1$ onto $e^{inx}$ and
$e^{imx}$ in $L^2_{\mathrm{per}}(0, 2\pi)$ uniquely forces the Floquet shift
$\mu_2 = \mathrm{secondOrderFloquetCenter}$ and the shared $O(\varepsilon^2)$ center drift
$\lambda_2 = -i\,\mathrm{secondOrderImagDrift}$. -/
theorem deltaN3_secondOrder_l2Inner_iff (β σ μ₀ μ₂ : ℝ) {m n : ℤ} (hmn : m - n = 3)
    (lam₂ γ₀ γ₁ : ℂ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hγ₀ : γ₀ ≠ 0) :
    let w₀ := leadingOrderEigenfunction n m γ₀
    let w₁ := deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁
    let rhs2 := fun x => lam₂ * w₀ x -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ x -
      firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w₁ x
    l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs2 = 0 ∧
        l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs2 = 0 ↔
      μ₂ = secondOrderFloquetCenter β σ μ₀ m n ∧
        lam₂ = -I * (secondOrderImagDrift β σ μ₀ m n : ℂ) := by
  intro w₀ w₁ rhs2
  have hm : m = n + 3 := by omega
  have hn_proj : fourierCoeff2Pi rhs2 n =
      lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ) := by
    dsimp only [rhs2, w₀, w₁]
    rw [fourierCoeff2Pi_deltaN3_secondOrder_rhs,
      fourierCoeff2Pi_fourierMode, fourierCoeff2Pi_fourierMode,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift]
    simp only [hm, show n - 1 + 1 = n by omega, show n + 1 - 1 = n by omega,
      show n + 3 ≠ n by omega, show n + 2 ≠ n by omega,
      show n - 2 ≠ n by omega, show n + 3 + 2 ≠ n by omega,
      show n + 3 - 2 ≠ n by omega, show n - 1 - 1 ≠ n by omega,
      show n + 1 + 1 ≠ n by omega, show n + 3 - 1 + 1 ≠ n by omega,
      show n + 3 - 1 - 1 ≠ n by omega, show n + 3 + 1 + 1 ≠ n by omega,
      show n + 3 + 1 - 1 ≠ n by omega, show n + 3 + 1 ≠ n by omega,
      show n + 3 - 1 ≠ n by omega, ↓reduceIte]
    rw [secondOrderCoeffC_def, secondOrderShiftP_def]
    push_cast
    ring
  have hm_proj : fourierCoeff2Pi rhs2 m =
      γ₀ * (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) := by
    dsimp only [rhs2, w₀, w₁]
    rw [fourierCoeff2Pi_deltaN3_secondOrder_rhs,
      fourierCoeff2Pi_fourierMode, fourierCoeff2Pi_fourierMode,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift]
    simp only [hm, show n + 3 - 1 + 1 = n + 3 by omega,
      show n + 3 + 1 - 1 = n + 3 by omega,
      show n ≠ n + 3 by omega, show n + 2 ≠ n + 3 by omega,
      show n - 2 ≠ n + 3 by omega, show n + 3 + 2 ≠ n + 3 by omega,
      show n + 3 - 2 ≠ n + 3 by omega, show n - 1 + 1 ≠ n + 3 by omega,
      show n - 1 - 1 ≠ n + 3 by omega, show n + 1 + 1 ≠ n + 3 by omega,
      show n + 1 - 1 ≠ n + 3 by omega, show n + 3 - 1 - 1 ≠ n + 3 by omega,
      show n + 3 + 1 + 1 ≠ n + 3 by omega, show n + 3 + 1 ≠ n + 3 by omega,
      show n + 3 - 1 ≠ n + 3 by omega, ↓reduceIte]
    rw [secondOrderCoeffC_def, secondOrderShiftP_def]
    push_cast
    ring
  have hc_n : secondOrderCoeffC β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) n n =
      secondOrderImagDrift β σ μ₀ m n := by
    rw [secondOrderCoeffC_def, secondOrderFloquetCenter_def, secondOrderImagDrift_def]
    field_simp [sub_ne_zero.mpr hcg]
    ring
  rw [l2Inner2Pi_fourierMode_eq_zero_iff, l2Inner2Pi_fourierMode_eq_zero_iff, hn_proj, hm_proj]
  constructor
  · rintro ⟨hn0, hm0⟩
    have hm0' : lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ) = 0 :=
      (mul_eq_zero.mp hm0).resolve_left hγ₀
    have hdiff_c : I * ((secondOrderCoeffC β σ μ₀ μ₂ n m -
        secondOrderCoeffC β σ μ₀ μ₂ n n : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination hm0' - hn0
    have hdiff : secondOrderCoeffC β σ μ₀ μ₂ n m - secondOrderCoeffC β σ μ₀ μ₂ n n = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff_c).resolve_left I_ne_zero)
    rw [secondOrderCoeffC_sub_eq_mul_sub_center μ₂ hcg] at hdiff
    have hμ₂ : μ₂ = secondOrderFloquetCenter β σ μ₀ m n :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hcg))
    refine ⟨hμ₂, ?_⟩
    rw [hμ₂, hc_n] at hn0
    linear_combination hn0
  · rintro ⟨rfl, rfl⟩
    have hc_m : secondOrderCoeffC β σ μ₀ (secondOrderFloquetCenter β σ μ₀ m n) n m =
        secondOrderImagDrift β σ μ₀ m n := by
      have hsub := secondOrderCoeffC_sub_eq_mul_sub_center (σ := σ)
        (secondOrderFloquetCenter β σ μ₀ m n) hcg
      rw [sub_self, mul_zero] at hsub
      linarith
    rw [hc_n, hc_m]
    simp

/-- Verification that $w_{2,n+2} := Q_{n,n+2}(Q_{n,n+1} + 2\widehat{u_2}_2)$ solves the
$O(\varepsilon^2)$ non-secular mode $n+2$ driven by the $1 \cdot e^{inx}$ component of $w_0$
when $m - n = 3$. -/
theorem deltaN3_w2_mode_n_add_two_solves (β σ μ₀ μ₂ : ℝ) {m n : ℤ} (hmn : m - n = 3)
    (lam₂ γ₀ : ℂ)
    (hΩ2 : kawaharaOmega β (μ₀ + ((n + 2 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) (x : ℝ) :
    let w₂_n2 := modeCouplingQ β σ μ₀ n (n + 2) *
      (modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ)
    let w₀ := leadingOrderEigenfunction n m γ₀
    let w₁ := deltaN3FirstOrderProfile β σ μ₀ m n γ₀ 0
    let rhs2 := fun y => lam₂ * w₀ y -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ y -
      firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w₁ y
    blochFloquetUnperturbedOp β μ₀ (fun y => (w₂_n2 : ℂ) * fourierMode ((n + 2 : ℤ) : ℝ) y) x -
        unperturbedEigenvalue β μ₀ n * ((w₂_n2 : ℂ) * fourierMode ((n + 2 : ℤ) : ℝ) x) =
      fourierCoeff2Pi rhs2 (n + 2) * fourierMode ((n + 2 : ℤ) : ℝ) x := by
  intro w₂_n2 w₀ w₁ rhs2
  have hm : m = n + 3 := by omega
  have hrhs_n2 : fourierCoeff2Pi rhs2 (n + 2) =
      -I * (σ : ℂ) * ((μ₀ + ((n + 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        ((modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ : ℝ) : ℂ) := by
    dsimp only [rhs2, w₀, w₁]
    rw [fourierCoeff2Pi_deltaN3_secondOrder_rhs,
      fourierCoeff2Pi_fourierMode, fourierCoeff2Pi_fourierMode,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
      fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift]
    simp only [hm, show n + 1 + 1 = n + 2 by omega,
      show n ≠ n + 2 by omega, show n + 3 ≠ n + 2 by omega,
      show n - 2 ≠ n + 2 by omega, show n + 3 + 2 ≠ n + 2 by omega,
      show n + 3 - 2 ≠ n + 2 by omega, show n - 1 + 1 ≠ n + 2 by omega,
      show n - 1 - 1 ≠ n + 2 by omega, show n + 1 - 1 ≠ n + 2 by omega,
      show n + 3 - 1 + 1 ≠ n + 2 by omega,
      show n + 3 - 1 - 1 ≠ n + 2 by omega,
      show n + 3 + 1 + 1 ≠ n + 2 by omega,
      show n + 3 + 1 - 1 ≠ n + 2 by omega, ↓reduceIte]
    push_cast
    ring
  rw [blochFloquetUnperturbedOp_const_mul_fourierMode, hrhs_n2]
  have hq := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) hΩ2
  have hq' : (unperturbedEigenvalue β μ₀ (n + 2) - unperturbedEigenvalue β μ₀ n) *
      (w₂_n2 : ℂ) =
      -I * (σ : ℂ) * ((μ₀ + ((n + 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        ((modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ : ℝ) : ℂ) := by
    dsimp only [w₂_n2]
    push_cast at hq ⊢
    linear_combination ((modeCouplingQ β σ μ₀ n (n + 1) : ℂ) +
      2 * (stokesU2Mode2 β σ : ℂ)) * hq
  linear_combination fourierMode ((n + 2 : ℤ) : ℝ) x * hq'

/-- Derivation of the third-order off-diagonal coupling coefficient $\mathcal{S}_3$:
for $m - n = 3$, the $m$-th Fourier coefficient of the $O(\varepsilon^3)$ $1$-to-$m$ potential
forcing $-2\sigma(i\mu_0 + \partial_x)\bigl(u_3 e^{inx} + u_2 Q_{n,n+1} e^{i(n+1)x}
+ u_1 w_{2,n+2} e^{i(n+2)x}\bigr)$ equals $-i\,\mathcal{S}_3(\mu_0 + m)$. -/
theorem deltaN3_thirdOrder_coupling_eq_S3 (β σ μ₀ : ℝ) {m n : ℤ} (hmn : m - n = 3) :
    let w₂_n2 := modeCouplingQ β σ μ₀ n (n + 2) *
      (modeCouplingQ β σ μ₀ n (n + 1) + 2 * stokesU2Mode2 β σ)
    fourierCoeff2Pi (fun x => -2 * (σ : ℂ) * shiftedDeriv 1 μ₀ (fun y =>
        (stokesU3 β σ y : ℂ) * fourierMode (n : ℝ) y +
        (stokesU2 β σ y : ℂ) * ((modeCouplingQ β σ μ₀ n (n + 1) : ℂ) *
          fourierMode ((n + 1 : ℤ) : ℝ) y) +
        (stokesU1 y : ℂ) * ((w₂_n2 : ℂ) * fourierMode ((n + 2 : ℤ) : ℝ) y)) x) m =
      -I * (thirdOrderCouplingS3 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) := by
  intro w₂_n2
  have hm : m = n + 3 := by omega
  let q1 := (modeCouplingQ β σ μ₀ n (n + 1) : ℂ)
  let u20 := (stokesU2Mode0 β σ : ℂ)
  let u22 := (stokesU2Mode2 β σ : ℂ)
  let u33 := (stokesU3Mode3 β σ : ℂ)
  let w22 := (w₂_n2 : ℂ)
  have hinside : (fun y : ℝ =>
        (stokesU3 β σ y : ℂ) * fourierMode (n : ℝ) y +
        (stokesU2 β σ y : ℂ) * ((modeCouplingQ β σ μ₀ n (n + 1) : ℂ) *
          fourierMode ((n + 1 : ℤ) : ℝ) y) +
        (stokesU1 y : ℂ) * ((w₂_n2 : ℂ) * fourierMode ((n + 2 : ℤ) : ℝ) y)) = fun y =>
      (u33 + u22 * q1 + (1 / 2 : ℂ) * w22) * fourierMode ((n + 3 : ℤ) : ℝ) y +
      ((u33 * fourierMode ((n - 3 : ℤ) : ℝ) y +
        (u22 * q1) * fourierMode ((n - 1 : ℤ) : ℝ) y) +
        (u20 * q1 + (1 / 2 : ℂ) * w22) * fourierMode ((n + 1 : ℤ) : ℝ) y) := by
    ext y
    rw [stokesU3_eq_fourierModes, stokesU2_eq_fourierModes, stokesU1_eq_fourierModes]
    have hnp3 : fourierMode (n : ℝ) y * fourierMode 3 y = fourierMode ((n + 3 : ℤ) : ℝ) y := by
      simpa using fourierMode_int_mul n 3 y
    have hnm3 : fourierMode (n : ℝ) y * fourierMode (-3) y = fourierMode ((n - 3 : ℤ) : ℝ) y := by
      simpa [sub_eq_add_neg] using fourierMode_int_mul n (-3) y
    have hp1p2 : fourierMode ((n + 1 : ℤ) : ℝ) y * fourierMode 2 y =
        fourierMode ((n + 3 : ℤ) : ℝ) y := by
      simpa [add_assoc] using fourierMode_int_mul (n + 1) 2 y
    have hp1m2 : fourierMode ((n + 1 : ℤ) : ℝ) y * fourierMode (-2) y =
        fourierMode ((n - 1 : ℤ) : ℝ) y := by
      have h : (n + 1 : ℤ) + (-2) = n - 1 := by omega
      simpa [h] using fourierMode_int_mul (n + 1) (-2) y
    have hp2p1 : fourierMode ((n + 2 : ℤ) : ℝ) y * fourierMode 1 y =
        fourierMode ((n + 3 : ℤ) : ℝ) y := by
      simpa [add_assoc] using fourierMode_int_mul (n + 2) 1 y
    have hp2m1 : fourierMode ((n + 2 : ℤ) : ℝ) y * fourierMode (-1) y =
        fourierMode ((n + 1 : ℤ) : ℝ) y := by
      have h : (n + 2 : ℤ) + (-1) = n + 1 := by omega
      simpa [h] using fourierMode_int_mul (n + 2) (-1) y
    dsimp only [u33, u22, u20, q1, w22]
    linear_combination
      u33 * hnp3 + u33 * hnm3 + u22 * q1 * hp1p2 + u22 * q1 * hp1m2 +
      ((1 / 2 : ℂ) * w22) * hp2p1 + ((1 / 2 : ℂ) * w22) * hp2m1
  have hsd : (fun x => -2 * (σ : ℂ) * shiftedDeriv 1 μ₀ (fun y =>
        (stokesU3 β σ y : ℂ) * fourierMode (n : ℝ) y +
        (stokesU2 β σ y : ℂ) * ((modeCouplingQ β σ μ₀ n (n + 1) : ℂ) *
          fourierMode ((n + 1 : ℤ) : ℝ) y) +
        (stokesU1 y : ℂ) * ((w₂_n2 : ℂ) * fourierMode ((n + 2 : ℤ) : ℝ) y)) x) = fun x =>
      (-2 * (σ : ℂ) * ((u33 + u22 * q1 + (1 / 2 : ℂ) * w22) *
          (I * ((μ₀ + ((n + 3 : ℤ) : ℝ) : ℝ) : ℂ)))) * fourierMode ((n + 3 : ℤ) : ℝ) x +
      ((-2 * (σ : ℂ) * (u33 * (I * ((μ₀ + ((n - 3 : ℤ) : ℝ) : ℝ) : ℂ)))) *
          fourierMode ((n - 3 : ℤ) : ℝ) x +
        ((-2 * (σ : ℂ) * ((u22 * q1) * (I * ((μ₀ + ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ)))) *
          fourierMode ((n - 1 : ℤ) : ℝ) x +
        (-2 * (σ : ℂ) * ((u20 * q1 + (1 / 2 : ℂ) * w22) *
          (I * ((μ₀ + ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ)))) * fourierMode ((n + 1 : ℤ) : ℝ) x)) := by
    ext x
    rw [hinside,
      shiftedDeriv_add 1 μ₀ (by fun_prop) (by fun_prop) x,
      shiftedDeriv_add 1 μ₀ (by fun_prop) (by fun_prop) x,
      shiftedDeriv_add 1 μ₀ (by fun_prop) (by fun_prop) x,
      shiftedDeriv_const_mul 1 μ₀ (u33 + u22 * q1 + (1 / 2 : ℂ) * w22)
        (contDiff_fourierMode _ 1) x,
      shiftedDeriv_const_mul 1 μ₀ u33 (contDiff_fourierMode _ 1) x,
      shiftedDeriv_const_mul 1 μ₀ (u22 * q1) (contDiff_fourierMode _ 1) x,
      shiftedDeriv_const_mul 1 μ₀ (u20 * q1 + (1 / 2 : ℂ) * w22)
        (contDiff_fourierMode _ 1) x,
      shiftedDeriv_fourierMode 1 μ₀ (n + 3) x,
      shiftedDeriv_fourierMode 1 μ₀ (n - 3) x,
      shiftedDeriv_fourierMode 1 μ₀ (n - 1) x,
      shiftedDeriv_fourierMode 1 μ₀ (n + 1) x]
    simp only [pow_one]
    ring
  rw [hsd, fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode]
  simp only [hm, show n - 3 ≠ n + 3 by omega, show n - 1 ≠ n + 3 by omega,
    show n + 1 ≠ n + 3 by omega, ↓reduceIte]
  rw [thirdOrderCouplingS3_def]
  dsimp only [u33, u22, q1, w22, w₂_n2]
  push_cast
  ring

/-- Differential-operator verification of the $\Delta n = 3$ first-order eigenfunction
`deltaN3FirstOrderProfile`: at $\lambda_1 = \mu_1 = 0$, it solves
$(\mathcal{L}^{\mu_0}_0 - \lambda_0) w_1 = -\mathcal{L}_1|_{\mu_1=0} w_0$ pointwise on
$\mathbb{R}$ with normalization $\widehat{w_1}_n = 0$. -/
theorem deltaN3FirstOrderProfile_solves_differential_eq (β σ μ₀ : ℝ) {m n : ℤ} (hmn : m - n = 3)
    (γ₀ γ₁ : ℂ)
    (hcoll : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_sub1 : kawaharaOmega β (μ₀ + ((n - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_add1 : kawaharaOmega β (μ₀ + ((n + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_msub1 : kawaharaOmega β (μ₀ + ((m - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_madd1 : kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) :
    (∀ x : ℝ, blochFloquetUnperturbedOp β μ₀ (deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁) x -
        unperturbedEigenvalue β μ₀ n * deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁ x =
      -firstOrderPerturbationOp stokesU1 β σ μ₀ 0 (leadingOrderEigenfunction n m γ₀) x) ∧
      fourierCoeff2Pi (deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁) n = 0 := by
  have hm : m = n + 3 := by omega
  have hw1_eq : deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁ = fun y =>
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ)) * fourierMode ((m - 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierMode ((m + 1 : ℤ) : ℝ) y +
        γ₁ * fourierMode (m : ℝ) y :=
    funext (deltaN3FirstOrderProfile_def β σ μ₀ m n γ₀ γ₁)
  refine ⟨fun x => ?_, ?_⟩
  · have hL0 : blochFloquetUnperturbedOp β μ₀ (deltaN3FirstOrderProfile β σ μ₀ m n γ₀ γ₁) x =
        (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * unperturbedEigenvalue β μ₀ (n - 1) *
            fourierMode ((n - 1 : ℤ) : ℝ) x +
          (modeCouplingQ β σ μ₀ n (n + 1) : ℂ) * unperturbedEigenvalue β μ₀ (n + 1) *
            fourierMode ((n + 1 : ℤ) : ℝ) x +
          (γ₀ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ)) * unperturbedEigenvalue β μ₀ (m - 1) *
            fourierMode ((m - 1 : ℤ) : ℝ) x +
          (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * unperturbedEigenvalue β μ₀ (m + 1) *
            fourierMode ((m + 1 : ℤ) : ℝ) x +
          γ₁ * unperturbedEigenvalue β μ₀ m * fourierMode (m : ℝ) x := by
      rw [hw1_eq,
        blochFloquetUnperturbedOp_add β μ₀ (by fun_prop) (by fun_prop) x,
        blochFloquetUnperturbedOp_add β μ₀ (by fun_prop) (by fun_prop) x,
        blochFloquetUnperturbedOp_add β μ₀ (by fun_prop) (by fun_prop) x,
        blochFloquetUnperturbedOp_add β μ₀ (by fun_prop) (by fun_prop) x,
        blochFloquetUnperturbedOp_const_mul_fourierMode,
        blochFloquetUnperturbedOp_const_mul_fourierMode,
        blochFloquetUnperturbedOp_const_mul_fourierMode,
        blochFloquetUnperturbedOp_const_mul_fourierMode,
        blochFloquetUnperturbedOp_const_mul_fourierMode]
    have hL1 : firstOrderPerturbationOp stokesU1 β σ μ₀ 0 (leadingOrderEigenfunction n m γ₀) x =
        I * (σ : ℂ) * ((μ₀ + ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * fourierMode ((n + 1 : ℤ) : ℝ) x +
          I * (σ : ℂ) * ((μ₀ + ((n - 1 : ℤ) : ℝ) : ℝ) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) x +
          γ₀ * (I * (σ : ℂ) * ((μ₀ + ((m + 1 : ℤ) : ℝ) : ℝ) : ℂ) *
            fourierMode ((m + 1 : ℤ) : ℝ) x +
          I * (σ : ℂ) * ((μ₀ + ((m - 1 : ℤ) : ℝ) : ℝ) : ℂ) *
            fourierMode ((m - 1 : ℤ) : ℝ) x) := by
      rw [show leadingOrderEigenfunction n m γ₀ =
            fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y from
          funext (leadingOrderEigenfunction_def n m γ₀),
        firstOrderPerturbationOp_linear stokesU1 β σ μ₀ 0 γ₀
          (contDiff_fourierMode _ 4) (contDiff_fourierMode _ 4) x,
        firstOrderPerturbationOp_stokesU1_fourierMode,
        firstOrderPerturbationOp_stokesU1_fourierMode,
        firstOrderPerturbationOnMode_def, firstOrderPerturbationOnMode_def,
        firstOrderFloquetShiftSymbol_eq_groupVelocity,
        firstOrderFloquetShiftSymbol_eq_groupVelocity,
        firstOrderPotentialActionOnMode_eq, firstOrderPotentialActionOnMode_eq]
      push_cast
      ring
    have hq1 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_sub1
    have hq2 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_add1
    have hq3 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_msub1
    have hq4 := unperturbedEigenvalue_sub_mul_modeCouplingQ (σ := σ) h_madd1
    have hm_eig : unperturbedEigenvalue β μ₀ m - unperturbedEigenvalue β μ₀ n = 0 := by
      rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, hcoll, sub_self]
    rw [hL0, hL1, deltaN3FirstOrderProfile_def]
    linear_combination
      fourierMode ((n - 1 : ℤ) : ℝ) x * hq1 +
      fourierMode ((n + 1 : ℤ) : ℝ) x * hq2 +
      γ₀ * fourierMode ((m - 1 : ℤ) : ℝ) x * hq3 +
      γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x * hq4 +
      γ₁ * fourierMode (m : ℝ) x * hm_eig
  · rw [hw1_eq,
      fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
      fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
      fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
      fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
      fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
      fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
      fourierCoeff2Pi_const_mul_fourierMode]
    simp only [hm, show n - 1 ≠ n by omega, show n + 1 ≠ n by omega,
      show n + 3 - 1 ≠ n by omega, show n + 3 + 1 ≠ n by omega,
      show n + 3 ≠ n by omega, ↓reduceIte, add_zero]

/-- At the $O(\varepsilon^2)$ center $\mu_2 = \mathrm{secondOrderFloquetCenter}$,
$\lambda_2 = -i\,\mathrm{secondOrderImagDrift}$, the homogeneous mode $\gamma_1 e^{imx}$ in $w_1$
together with its induced $O(\varepsilon^2)$ sidebands
$w_{2,\gamma_1} = \gamma_1 Q_{n,m-1} e^{i(m-1)x} + \gamma_1 Q_{n,m+1} e^{i(m+1)x}$ makes zero
contribution to the $m$-th Fourier projection of the $O(\varepsilon^3)$ problem, explaining why
$\gamma_1$ drops out of the $\Delta n = 3$ coupling $\mathcal{S}_3$. -/
theorem deltaN3_thirdOrder_gamma1_vanishes (β σ μ₀ : ℝ) {m n : ℤ} (γ₁ : ℂ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ))) :
    let μ₂ := secondOrderFloquetCenter β σ μ₀ m n
    let lam₂ := -I * (secondOrderImagDrift β σ μ₀ m n : ℂ)
    let w1_hom := fun y : ℝ => γ₁ * fourierMode (m : ℝ) y
    let w2_hom := fun y : ℝ =>
      γ₁ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ) * fourierMode ((m - 1 : ℤ) : ℝ) y +
      γ₁ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) * fourierMode ((m + 1 : ℤ) : ℝ) y
    fourierCoeff2Pi (fun x => lam₂ * w1_hom x -
        secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w1_hom x -
        firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w2_hom x) m = 0 := by
  intro μ₂ lam₂ w1_hom w2_hom
  have hw1_cd : ContDiff ℝ 4 w1_hom := by dsimp only [w1_hom]; fun_prop
  have hw2_cd : ContDiff ℝ 4 w2_hom := by dsimp only [w2_hom]; fun_prop
  have hL2_eq : secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ w1_hom = fun x =>
      γ₁ * secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ (fun y => fourierMode (m : ℝ) y) x := funext fun x => by
    have h0 := secondOrderPerturbationOp_linear stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
      μ₀ 0 μ₂ γ₁ (contDiff_const (c := (0 : ℂ))) (contDiff_fourierMode (m : ℝ) 4) x
    have hzero : secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ 0 μ₂ (fun _ => 0) x = 0 := by
      rw [secondOrderPerturbationOp_def, shiftedDeriv_zero_fun, shiftedDeriv_zero_fun,
        shiftedDeriv_zero_fun, shiftedDeriv_zero_fun]
      simp
    simpa [w1_hom, hzero] using h0
  have hL1_eq : firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w2_hom = fun x =>
      (γ₁ * (modeCouplingQ β σ μ₀ n (m - 1) : ℂ)) *
          firstOrderPerturbationOp stokesU1 β σ μ₀ 0 (fun y => fourierMode ((m - 1 : ℤ) : ℝ) y) x +
        (γ₁ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) *
          firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode ((m + 1 : ℤ) : ℝ) y) x := funext fun x => by
    dsimp only [w2_hom]
    rw [firstOrderPerturbationOp_add stokesU1 β σ μ₀ 0 (by fun_prop) (by fun_prop) x,
      firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ 0 _ (contDiff_fourierMode _ 4) x,
      firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ 0 _ (contDiff_fourierMode _ 4) x]
  have hL2c := continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ 0 μ₂ hw1_cd
  have hL1c := continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ 0 hw2_cd
  have hsub1 : Continuous fun y => lam₂ * w1_hom y -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w1_hom y :=
    (hw1_cd.continuous.const_mul lam₂).fun_sub hL2c
  rw [fourierCoeff2Pi_sub hsub1 hL1c,
    fourierCoeff2Pi_sub (hw1_cd.continuous.const_mul lam₂) hL2c,
    fourierCoeff2Pi_const_mul,
    show fourierCoeff2Pi w1_hom m = γ₁ by
      dsimp only [w1_hom]; rw [fourierCoeff2Pi_const_mul_fourierMode]; simp,
    hL2_eq, fourierCoeff2Pi_const_mul,
    hL1_eq,
    fourierCoeff2Pi_add
      ((continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ 0
        (contDiff_fourierMode _ 4)).const_mul _)
      ((continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ 0
        (contDiff_fourierMode _ 4)).const_mul _),
    fourierCoeff2Pi_const_mul, fourierCoeff2Pi_const_mul,
    fourierCoeff2Pi_secondOrderPerturbationOp_zero_shift,
    fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift,
    fourierCoeff2Pi_firstOrderPerturbationOp_zero_shift]
  simp only [show m - 1 + 1 = m by omega, show m + 1 - 1 = m by omega,
    show m + 2 ≠ m by omega, show m - 2 ≠ m by omega,
    show m - 1 - 1 ≠ m by omega, show m + 1 + 1 ≠ m by omega, ↓reduceIte]
  have hcm : secondOrderCoeffC β σ μ₀ μ₂ n m = secondOrderImagDrift β σ μ₀ m n := by
    dsimp only [μ₂]
    rw [secondOrderCoeffC_def, secondOrderFloquetCenter_def, secondOrderImagDrift_def]
    field_simp [sub_ne_zero.mpr hcg]
    ring
  dsimp only [lam₂]
  rw [← hcm, secondOrderCoeffC_def, secondOrderShiftP_def]
  push_cast
  ring

end Papers.arxiv_2101_06601
