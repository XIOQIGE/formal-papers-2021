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
# Perturbation Fredholm Hierarchy for $\Delta n = 1$ and $\Delta n = 2$

This module connects the perturbative differential operators $\mathcal{L}^{\mu_0}_0$,
$\mathcal{L}_1$, and $\mathcal{L}_2$ from `PerturbationOperators` to the Fredholm solvability
systems, eigenfunction profiles, and regular-curve limit in Sections 4.1, 4.2, and 5 of Creedon,
Deconinck, and Trichtchenko, *High-Frequency Instabilities of the Kawahara Equation: A Perturbative
Approach* (`arXiv:2101.06601v1`):

1. **Section 4.1 ($\Delta n = 1$) Equivalence**: Normalization $\widehat{w_0}_n = 1$,
   $L^2_{\mathrm{per}}(0, 2\pi)$ Fredholm equivalence, and verification that $w_1$ solves
   $(\mathcal{L}^{\mu_0}_0 - \lambda_0) w_1 = \lambda_1 w_0 - \mathcal{L}_1 w_0$ with
   $\widehat{w_1}_n = 0$.
2. **Section 4.2 ($\Delta n = 2$) Equivalence**: Differential-operator verification of the
   five-mode RHS, $w_1$, and $O(\varepsilon^2)$ solvability system.
3. **Section 5 ($\Delta n = 1$, $O(\varepsilon^2)$)**: Derivation of the $2 \times 2$ linear system
   via $L^2_{\mathrm{per}}(0, 2\pi)$ projection, topological `Filter.Tendsto` formalization of the
   regular curve limit at $\mu_1 \to \pm M_1$, and clarification of the omitted group-velocity
   factor in the printed $O(\varepsilon)$ critical-point equation.
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

attribute [local fun_prop] continuous_fourierMode differentiable_fourierMode contDiff_fourierMode

/-! ## Private Mode-Sum Expansion and Projection Helpers -/

private theorem contDiff_leadingOrderEigenfunction (n m : ℤ) (γ₀ : ℂ) (r : ℕ) :
    ContDiff ℝ r (leadingOrderEigenfunction n m γ₀) := by
  rw [show leadingOrderEigenfunction n m γ₀ =
      fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y from
    funext (leadingOrderEigenfunction_def n m γ₀)]
  fun_prop

private theorem fourierCoeff2Pi_leadingOrderEigenfunction (n m k : ℤ) (γ₀ : ℂ) :
    fourierCoeff2Pi (leadingOrderEigenfunction n m γ₀) k =
      (if n = k then 1 else 0) + (if m = k then γ₀ else 0) := by
  rw [show leadingOrderEigenfunction n m γ₀ =
      fun x => (1 : ℂ) * fourierMode (n : ℝ) x + γ₀ * fourierMode (m : ℝ) x from
    funext fun x => by rw [leadingOrderEigenfunction_def, one_mul],
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop) k,
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode]

private theorem firstOrderPerturbationOp_stokesU1_leadingOrder (β σ μ₀ μ₁ : ℝ)
    (n m : ℤ) (γ₀ : ℂ) (x : ℝ) :
    firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (leadingOrderEigenfunction n m γ₀) x =
      firstOrderPerturbationOnMode β σ μ₀ μ₁ n x +
        γ₀ * firstOrderPerturbationOnMode β σ μ₀ μ₁ m x := by
  rw [show leadingOrderEigenfunction n m γ₀ =
      fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y from
    funext (leadingOrderEigenfunction_def n m γ₀),
    firstOrderPerturbationOp_linear stokesU1 β σ μ₀ μ₁ γ₀
      (contDiff_fourierMode (n : ℝ) 4) (contDiff_fourierMode (m : ℝ) 4) x,
    firstOrderPerturbationOp_stokesU1_fourierMode,
    firstOrderPerturbationOp_stokesU1_fourierMode]

private theorem fourierCoeff2Pi_secondOrderPerturbationOp_leadingOrder (β σ μ₀ μ₁ μ₂ : ℝ)
    (n m k : ℤ) (γ₀ : ℂ) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (leadingOrderEigenfunction n m γ₀)) k =
      fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (n : ℝ) y)) k +
      γ₀ * fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (m : ℝ) y)) k := by
  have hfun : secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (leadingOrderEigenfunction n m γ₀) = fun x =>
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (n : ℝ) y) x +
      γ₀ * secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (m : ℝ) y) x := funext fun x => by
    rw [show leadingOrderEigenfunction n m γ₀ =
        fun y => fourierMode (n : ℝ) y + γ₀ * fourierMode (m : ℝ) y from
      funext (leadingOrderEigenfunction_def n m γ₀),
      secondOrderPerturbationOp_linear stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ γ₀ (contDiff_fourierMode _ 4) (contDiff_fourierMode _ 4) x]
  have hcn := continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ μ₁ μ₂
    (contDiff_fourierMode (n : ℝ) 4)
  have hcm := (continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ μ₁ μ₂
    (contDiff_fourierMode (m : ℝ) 4)).const_mul γ₀
  rw [hfun, fourierCoeff2Pi_add hcn hcm k, fourierCoeff2Pi_const_mul]

private theorem fourierCoeff2Pi_modeSum3 (c₁ c₂ c₃ : ℂ) (j₁ j₂ j₃ k : ℤ) :
    fourierCoeff2Pi (fun x =>
        (c₁ * fourierMode (j₁ : ℝ) x + c₂ * fourierMode (j₂ : ℝ) x) +
          c₃ * fourierMode (j₃ : ℝ) x) k =
      (if j₁ = k then c₁ else 0) + (if j₂ = k then c₂ else 0) + (if j₃ = k then c₃ else 0) := by
  rw [fourierCoeff2Pi_add (by fun_prop) (by fun_prop) k,
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop) k,
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
    fourierCoeff2Pi_const_mul_fourierMode]

private theorem fourierCoeff2Pi_modeSum4 (c₁ c₂ c₃ c₄ : ℂ) (j₁ j₂ j₃ j₄ k : ℤ) :
    fourierCoeff2Pi (fun x =>
        ((c₁ * fourierMode (j₁ : ℝ) x + c₂ * fourierMode (j₂ : ℝ) x) +
          c₃ * fourierMode (j₃ : ℝ) x) + c₄ * fourierMode (j₄ : ℝ) x) k =
      (if j₁ = k then c₁ else 0) + (if j₂ = k then c₂ else 0) +
        (if j₃ = k then c₃ else 0) + (if j₄ = k then c₄ else 0) := by
  rw [fourierCoeff2Pi_add (by fun_prop) (by fun_prop) k,
    fourierCoeff2Pi_modeSum3, fourierCoeff2Pi_const_mul_fourierMode]

private theorem blochFloquetUnperturbedOp_modeSum3 (β μ : ℝ)
    (c₁ c₂ c₃ : ℂ) (j₁ j₂ j₃ : ℤ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y =>
        (c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y) x =
      c₁ * unperturbedEigenvalue β μ j₁ * fourierMode (j₁ : ℝ) x +
        c₂ * unperturbedEigenvalue β μ j₂ * fourierMode (j₂ : ℝ) x +
        c₃ * unperturbedEigenvalue β μ j₃ * fourierMode (j₃ : ℝ) x := by
  rw [blochFloquetUnperturbedOp_add β μ (by fun_prop) (by fun_prop) x,
    blochFloquetUnperturbedOp_add β μ (by fun_prop) (by fun_prop) x,
    blochFloquetUnperturbedOp_const_mul_fourierMode,
    blochFloquetUnperturbedOp_const_mul_fourierMode,
    blochFloquetUnperturbedOp_const_mul_fourierMode]

private theorem blochFloquetUnperturbedOp_modeSum4 (β μ : ℝ)
    (c₁ c₂ c₃ c₄ : ℂ) (j₁ j₂ j₃ j₄ : ℤ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y =>
        ((c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y) + c₄ * fourierMode (j₄ : ℝ) y) x =
      c₁ * unperturbedEigenvalue β μ j₁ * fourierMode (j₁ : ℝ) x +
        c₂ * unperturbedEigenvalue β μ j₂ * fourierMode (j₂ : ℝ) x +
        c₃ * unperturbedEigenvalue β μ j₃ * fourierMode (j₃ : ℝ) x +
        c₄ * unperturbedEigenvalue β μ j₄ * fourierMode (j₄ : ℝ) x := by
  rw [blochFloquetUnperturbedOp_add β μ (by fun_prop) (by fun_prop) x,
    blochFloquetUnperturbedOp_modeSum3, blochFloquetUnperturbedOp_const_mul_fourierMode]

private theorem fourierCoeff2Pi_firstOrderPerturbationOp_modeSum3 (β σ μ₀ μ₁ : ℝ)
    (c₁ c₂ c₃ : ℂ) (j₁ j₂ j₃ k : ℤ) :
    fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
        (c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y)) k =
      c₁ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₁ : ℝ) y)) k +
        c₂ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₂ : ℝ) y)) k +
        c₃ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₃ : ℝ) y)) k := by
  have hfun : firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
        (c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y) = fun x =>
      (c₁ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₁ : ℝ) y) x +
        c₂ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₂ : ℝ) y) x) +
        c₃ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₃ : ℝ) y) x :=
    funext fun x => by
      rw [firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
        firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
        firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₁ (contDiff_fourierMode _ 4) x,
        firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₂ (contDiff_fourierMode _ 4) x,
        firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₃ (contDiff_fourierMode _ 4) x]
  have hc1 : Continuous fun x => c₁ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
      (fun y => fourierMode (j₁ : ℝ) y) x :=
    (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁
      (contDiff_fourierMode (j₁ : ℝ) 4)).const_mul c₁
  have hc2 : Continuous fun x => c₂ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
      (fun y => fourierMode (j₂ : ℝ) y) x :=
    (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁
      (contDiff_fourierMode (j₂ : ℝ) 4)).const_mul c₂
  have hc3 : Continuous fun x => c₃ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
      (fun y => fourierMode (j₃ : ℝ) y) x :=
    (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁
      (contDiff_fourierMode (j₃ : ℝ) 4)).const_mul c₃
  have hc12 : Continuous fun x =>
      c₁ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₁ : ℝ) y) x +
      c₂ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₂ : ℝ) y) x :=
    hc1.add hc2
  rw [hfun, fourierCoeff2Pi_add hc12 hc3 k, fourierCoeff2Pi_add hc1 hc2 k,
    fourierCoeff2Pi_const_mul, fourierCoeff2Pi_const_mul, fourierCoeff2Pi_const_mul]

private theorem fourierCoeff2Pi_firstOrderPerturbationOp_modeSum4 (β σ μ₀ μ₁ : ℝ)
    (c₁ c₂ c₃ c₄ : ℂ) (j₁ j₂ j₃ j₄ k : ℤ) :
    fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
        ((c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y) + c₄ * fourierMode (j₄ : ℝ) y)) k =
      c₁ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₁ : ℝ) y)) k +
        c₂ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₂ : ℝ) y)) k +
        c₃ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₃ : ℝ) y)) k +
        c₄ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
          (fun y => fourierMode (j₄ : ℝ) y)) k := by
  have hfun : firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
        ((c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
          c₃ * fourierMode (j₃ : ℝ) y) + c₄ * fourierMode (j₄ : ℝ) y) = fun x =>
      firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
          (c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
            c₃ * fourierMode (j₃ : ℝ) y) x +
        c₄ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (j₄ : ℝ) y) x :=
    funext fun x => by
      rw [firstOrderPerturbationOp_add stokesU1 β σ μ₀ μ₁ (by fun_prop) (by fun_prop) x,
        firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c₄ (contDiff_fourierMode _ 4) x]
  have hc3 : Continuous (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y =>
      (c₁ * fourierMode (j₁ : ℝ) y + c₂ * fourierMode (j₂ : ℝ) y) +
        c₃ * fourierMode (j₃ : ℝ) y)) :=
    continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ (by fun_prop)
  have hc4 : Continuous fun x => c₄ * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
      (fun y => fourierMode (j₄ : ℝ) y) x :=
    (continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁
      (contDiff_fourierMode (j₄ : ℝ) 4)).const_mul c₄
  rw [hfun, fourierCoeff2Pi_add hc3 hc4 k, fourierCoeff2Pi_firstOrderPerturbationOp_modeSum3,
    fourierCoeff2Pi_const_mul]

private theorem fourierCoeff2Pi_L1_diag (β σ μ₀ μ₁ : ℝ) (N : ℤ) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y)) N =
      -I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) := by
  rw [fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
  simp [show N + 1 ≠ N by omega, show N - 1 ≠ N by omega]

private theorem fourierCoeff2Pi_L1_add1 (β σ μ₀ μ₁ : ℝ) {N k : ℤ} (h : N + 1 = k) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y)) k =
      I * (σ : ℂ) * ((μ₀ + (N : ℝ) + 1 : ℝ) : ℂ) := by
  rw [fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N - 1 ≠ k by omega]

private theorem fourierCoeff2Pi_L1_sub1 (β σ μ₀ μ₁ : ℝ) {N k : ℤ} (h : N - 1 = k) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y)) k =
      I * (σ : ℂ) * ((μ₀ + (N : ℝ) - 1 : ℝ) : ℂ) := by
  rw [fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N + 1 ≠ k by omega]

private theorem fourierCoeff2Pi_L1_zero (β σ μ₀ μ₁ : ℝ) {N k : ℤ}
    (h0 : N ≠ k) (h1 : N + 1 ≠ k) (h2 : N - 1 ≠ k) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y)) k = 0 := by
  rw [fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode]
  simp [h0, h1, h2]

private theorem fourierCoeff2Pi_L2_diag (β σ μ₀ μ₁ μ₂ : ℝ) (N : ℤ) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) N =
      I * (-(μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) -
        (μ₁ : ℂ) ^ 2 * (higherOrderDispersionD β μ₀ N : ℂ) +
        ((μ₀ + (N : ℝ) : ℝ) : ℂ) *
          ((stokesC2 β σ : ℂ) + 2 * (σ : ℂ) * (stokesU2Mode0 β σ : ℂ))) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp [show N + 1 ≠ N by omega, show N - 1 ≠ N by omega,
    show N + 2 ≠ N by omega, show N - 2 ≠ N by omega]

private theorem fourierCoeff2Pi_L2_add1 (β σ μ₀ μ₁ μ₂ : ℝ) {N k : ℤ} (h : N + 1 = k) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      I * (σ : ℂ) * (μ₁ : ℂ) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N - 1 ≠ k by omega,
    show N + 2 ≠ k by omega, show N - 2 ≠ k by omega]

private theorem fourierCoeff2Pi_L2_sub1 (β σ μ₀ μ₁ μ₂ : ℝ) {N k : ℤ} (h : N - 1 = k) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      I * (σ : ℂ) * (μ₁ : ℂ) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N + 1 ≠ k by omega,
    show N + 2 ≠ k by omega, show N - 2 ≠ k by omega]

private theorem fourierCoeff2Pi_L2_add2 (β σ μ₀ μ₁ μ₂ : ℝ) {N k : ℤ} (h : N + 2 = k) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) + 2 : ℝ) : ℂ) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N + 1 ≠ k by omega,
    show N - 1 ≠ k by omega, show N - 2 ≠ k by omega]

private theorem fourierCoeff2Pi_L2_sub2 (β σ μ₀ μ₁ μ₂ : ℝ) {N k : ℤ} (h : N - 2 = k) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) - 2 : ℝ) : ℂ) := by
  rw [fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode]
  simp [h, show N ≠ k by omega, show N + 1 ≠ k by omega,
    show N - 1 ≠ k by omega, show N + 2 ≠ k by omega]

/-! ## Section 1: $\Delta n = 1$ Differential-Operator & $L^2_{\mathrm{per}}$ Equivalence -/

/-- Normalization condition $\widehat{w_0}_n = 1$ for the leading-order collided
eigenfunction $w_0(x) = e^{inx} + \gamma_0 e^{imx}$ whenever $m \neq n$. -/
theorem fourierCoeff2Pi_leadingOrderEigenfunction_n {m n : ℤ} (hmn : m ≠ n) (γ₀ : ℂ) :
    fourierCoeff2Pi (leadingOrderEigenfunction n m γ₀) n = 1 := by
  rw [fourierCoeff2Pi_leadingOrderEigenfunction]
  simp [hmn]

/-- Equivalence between the $\Delta n = 1$ Fredholm solvability predicate `IsFirstOrderSolvable`
and $L^2_{\mathrm{per}}(0, 2\pi)$-orthogonality of the genuine differential operator right-hand
side $\lambda_1 w_0 - \mathcal{L}_1 w_0$ against the kernel modes $e^{inx}$ and $e^{imx}$. -/
theorem isFirstOrderSolvable_iff_l2Inner (β σ μ₀ μ₁ : ℝ) {m n : ℤ} (hmn : m - n = 1)
    (lam₁ γ₀ : ℂ) :
    let rhs := fun x => lam₁ * leadingOrderEigenfunction n m γ₀ x -
      firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (leadingOrderEigenfunction n m γ₀) x
    IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀ ↔
      l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs = 0 ∧
        l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs = 0 := by
  intro rhs
  have hrhs : rhs = fun x =>
      ((firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ * fourierMode (n : ℝ) x +
          firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ * fourierMode (m : ℝ) x) +
          firstOrderNonSecularLower σ μ₀ n * fourierMode ((n - 1 : ℤ) : ℝ) x) +
        firstOrderNonSecularUpper σ μ₀ m γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x := by
    ext x
    dsimp only [rhs]
    rw [firstOrderPerturbationOp_stokesU1_leadingOrder, leadingOrderEigenfunction_def]
    have hexp := firstOrderRHS_four_mode_expansion β σ μ₀ μ₁ hmn lam₁ γ₀ x
    rw [leadingOrderEigenfunction_def] at hexp
    linear_combination hexp
  have h1 : fourierCoeff2Pi rhs n = firstOrderSecularN β σ μ₀ μ₁ n lam₁ γ₀ := by
    rw [hrhs, fourierCoeff2Pi_modeSum4]
    have hn1 : m ≠ n := by omega
    have hn2 : n - 1 ≠ n := by omega
    have hn3 : m + 1 ≠ n := by omega
    simp [hn1, hn2, hn3]
  have h2 : fourierCoeff2Pi rhs m = firstOrderSecularM β σ μ₀ μ₁ m lam₁ γ₀ := by
    rw [hrhs, fourierCoeff2Pi_modeSum4]
    have hm1 : n ≠ m := by omega
    have hm2 : n - 1 ≠ m := by omega
    have hm3 : m + 1 ≠ m := by omega
    simp [hm1, hm2, hm3]
  rw [l2Inner2Pi_fourierMode_eq_zero_iff, l2Inner2Pi_fourierMode_eq_zero_iff, h1, h2,
    isFirstOrderSolvable_iff]

/-- Differential-operator verification of the $\Delta n = 1$ first-order eigenfunction $w_1(x)$:
under `IsFirstOrderSolvable` and nondegeneracy at the sidebands $n - 1, m + 1$,
$(\mathcal{L}^{\mu_0}_0 - \lambda_0) w_1 = \lambda_1 w_0 - \mathcal{L}_1 w_0$ pointwise on
$\mathbb{R}$ and $\widehat{w_1}_n = 0$. -/
theorem firstOrderEigenfunctionW1_solves_differential_eq (β σ μ₀ μ₁ : ℝ) {m n : ℤ}
    (hmn : m - n = 1) (lam₁ γ₀ γ₁ : ℂ)
    (hsolv : IsFirstOrderSolvable β σ μ₀ μ₁ m n lam₁ γ₀)
    (hcoll : kawaharaOmega β (μ₀ + (n : ℝ)) = kawaharaOmega β (μ₀ + (m : ℝ)))
    (hΩ_nm1 : kawaharaOmega β (μ₀ + ((n - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (hΩ_mp1 : kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) :
    (∀ x : ℝ, blochFloquetUnperturbedOp β μ₀ (firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁) x -
        unperturbedEigenvalue β μ₀ n * firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁ x =
      lam₁ * leadingOrderEigenfunction n m γ₀ x -
        firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (leadingOrderEigenfunction n m γ₀) x) ∧
      fourierCoeff2Pi (firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁) n = 0 := by
  have hw1_fun : firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁ = fun y =>
      ((modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierMode ((m + 1 : ℤ) : ℝ) y) +
        γ₁ * fourierMode (m : ℝ) y := funext (firstOrderEigenfunctionW1_def β σ μ₀ m n γ₀ γ₁)
  refine ⟨fun x => ?_, ?_⟩
  · have hmod := firstOrderEigenfunctionW1_solves_modal_system β σ μ₀ m n γ₀ γ₁ hcoll hΩ_nm1
      hΩ_mp1
    have hL0 := blochFloquetUnperturbedOp_modeSum3 β μ₀
      (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) γ₁
      (n - 1) (m + 1) m x
    rw [← hw1_fun] at hL0
    have hrhs : lam₁ * leadingOrderEigenfunction n m γ₀ x -
          firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (leadingOrderEigenfunction n m γ₀) x =
        firstOrderNonSecularLower σ μ₀ n * fourierMode ((n - 1 : ℤ) : ℝ) x +
          firstOrderNonSecularUpper σ μ₀ m γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) x := by
      rw [firstOrderPerturbationOp_stokesU1_leadingOrder, leadingOrderEigenfunction_def]
      have hsol := firstOrderRHS_of_solvable β σ μ₀ μ₁ hmn hsolv x
      rw [leadingOrderEigenfunction_def] at hsol
      linear_combination hsol
    rw [hL0, hrhs, firstOrderEigenfunctionW1_def, firstOrderNonSecularLower_def,
      firstOrderNonSecularUpper_def]
    push_cast at hmod ⊢
    linear_combination
      fourierMode ((n : ℝ) - 1) x * hmod.1 +
      fourierMode ((m : ℝ) + 1) x * hmod.2.1 +
      fourierMode (m : ℝ) x * hmod.2.2
  · rw [hw1_fun, fourierCoeff2Pi_modeSum3]
    have h1 : n - 1 ≠ n := by omega
    have h2 : m + 1 ≠ n := by omega
    have h3 : m ≠ n := by omega
    simp [h1, h2, h3]

/-! ## Section 2: $\Delta n = 2$ Differential-Operator & $O(\varepsilon^2)$ Equivalence -/

/-- Exact identification of the $\Delta n = 2$ five-mode $O(\varepsilon)$ right-hand side
with the differential operator expression $\lambda_1 w_0 - \mathcal{L}_1 w_0$. -/
theorem deltaN2FirstOrderRHS_eq_perturbation (β σ μ₀ μ₁ : ℝ) {m n : ℤ} (hmn : m - n = 2)
    (lam₁ γ₀ : ℂ) (x : ℝ) :
    lam₁ * leadingOrderEigenfunction n m γ₀ x -
        firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (leadingOrderEigenfunction n m γ₀) x =
      deltaN2FirstOrderRHS β σ μ₀ m n lam₁ μ₁ γ₀ x := by
  have hm : m = n + 2 := by omega
  subst hm
  have hsub : (n + 2 - 1 : ℤ) = n + 1 := by omega
  rw [firstOrderPerturbationOp_stokesU1_leadingOrder, leadingOrderEigenfunction_def,
    firstOrderPerturbationOnMode_def, firstOrderPerturbationOnMode_def,
    firstOrderFloquetShiftSymbol_eq_groupVelocity, firstOrderFloquetShiftSymbol_eq_groupVelocity,
    firstOrderPotentialActionOnMode_eq, firstOrderPotentialActionOnMode_eq, hsub,
    deltaN2FirstOrderRHS_def]
  push_cast
  ring

/-- Differential-operator verification of the $\Delta n = 2$ first-order eigenfunction
`deltaN2FirstOrderProfile`: it solves $(\mathcal{L}^{\mu_0}_0 - \lambda_0) w_1 = \mathrm{RHS}$ at
$\lambda_1 = \mu_1 = 0$ with normalization $\widehat{w_1}_n = 0$. -/
theorem deltaN2FirstOrderProfile_solves_differential_eq (β σ μ₀ : ℝ) {m n : ℤ}
    (hmn : m - n = 2) (γ₀ γ₁ : ℂ)
    (hcoll : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_sub1 : kawaharaOmega β (μ₀ + ((n - 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_add1 : kawaharaOmega β (μ₀ + ((n + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ)))
    (h_madd1 : kawaharaOmega β (μ₀ + ((m + 1 : ℤ) : ℝ)) ≠ kawaharaOmega β (μ₀ + (n : ℝ))) :
    (∀ x : ℝ, blochFloquetUnperturbedOp β μ₀ (deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁) x -
        unperturbedEigenvalue β μ₀ n * deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁ x =
      deltaN2FirstOrderRHS β σ μ₀ m n 0 0 γ₀ x) ∧
      fourierCoeff2Pi (deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁) n = 0 := by
  have hw1_fun : deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁ = fun y =>
      (((tau1Sub1 β σ μ₀ n : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        tau1Add1 β σ μ₀ n γ₀ * fourierMode ((n + 1 : ℤ) : ℝ) y) +
        tau1MAdd1 β σ μ₀ m n γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) y) +
        γ₁ * fourierMode (m : ℝ) y := funext (deltaN2FirstOrderProfile_def β σ μ₀ m n γ₀ γ₁)
  refine ⟨fun x => ?_, ?_⟩
  · have hL0 := blochFloquetUnperturbedOp_modeSum4 β μ₀
      (tau1Sub1 β σ μ₀ n : ℂ) (tau1Add1 β σ μ₀ n γ₀) (tau1MAdd1 β σ μ₀ m n γ₀) γ₁
      (n - 1) (n + 1) (m + 1) m x
    rw [← hw1_fun] at hL0
    have hsol := deltaN2FirstOrderProfile_solves_firstOrderRHS (σ := σ) γ₀ γ₁ hcoll h_sub1 h_add1
      h_madd1 x
    rw [hL0, deltaN2FirstOrderProfile_def]
    linear_combination hsol
  · rw [hw1_fun, fourierCoeff2Pi_modeSum4]
    have h1 : n - 1 ≠ n := by omega
    have h2 : n + 1 ≠ n := by omega
    have h3 : m + 1 ≠ n := by omega
    have h4 : m ≠ n := by omega
    simp [h1, h2, h3, h4]

/-- Derivation of the $\Delta n = 2$ second-order Fredholm solvability system
(`DeltaN2SecondOrderSolvable`) directly from $L^2_{\mathrm{per}}(0, 2\pi)$ projection of the
$O(\varepsilon^2)$ operator equation RHS $\lambda_2 w_0 - \mathcal{L}_2|_{\mu_1=0} w_0
- \mathcal{L}_1|_{\mu_1=0} w_1$ onto $e^{inx}$ and $e^{imx}$. -/
theorem deltaN2SecondOrderSolvable_iff_l2Inner (β σ μ₀ μ₂ : ℝ) {m n : ℤ} (hmn : m - n = 2)
    (lam₂ γ₀ γ₁ : ℂ) :
    let w₀ := leadingOrderEigenfunction n m γ₀
    let w₁ := deltaN2FirstOrderProfile β σ μ₀ m n γ₀ γ₁
    let rhs2 := fun x => lam₂ * w₀ x -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ x -
      firstOrderPerturbationOp stokesU1 β σ μ₀ 0 w₁ x
    DeltaN2SecondOrderSolvable β σ μ₀ μ₂ m n lam₂ γ₀ ↔
      l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs2 = 0 ∧
        l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs2 = 0 := by
  intro w₀ w₁ rhs2
  have hm : m = n + 2 := by omega
  have hw1_eq : w₁ = fun y =>
      (((tau1Sub1 β σ μ₀ n : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        tau1Add1 β σ μ₀ n γ₀ * fourierMode ((n + 1 : ℤ) : ℝ) y) +
        tau1MAdd1 β σ μ₀ m n γ₀ * fourierMode ((m + 1 : ℤ) : ℝ) y) +
        γ₁ * fourierMode (m : ℝ) y :=
    funext (deltaN2FirstOrderProfile_def β σ μ₀ m n γ₀ γ₁)
  have hw0_cd : ContDiff ℝ 4 w₀ := contDiff_leadingOrderEigenfunction n m γ₀ 4
  have hw1_cd : ContDiff ℝ 4 w₁ := by rw [hw1_eq]; fun_prop
  have hproj : ∀ k : ℤ, fourierCoeff2Pi rhs2 k =
      lam₂ * ((if n = k then 1 else 0) + (if m = k then γ₀ else 0)) -
        (fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
            μ₀ 0 μ₂ (fun y => fourierMode (n : ℝ) y)) k +
          γ₀ * fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ
            (stokesC2 β σ) μ₀ 0 μ₂ (fun y => fourierMode (m : ℝ) y)) k) -
        ((tau1Sub1 β σ μ₀ n : ℂ) * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode ((n - 1 : ℤ) : ℝ) y)) k +
          tau1Add1 β σ μ₀ n γ₀ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode ((n + 1 : ℤ) : ℝ) y)) k +
          tau1MAdd1 β σ μ₀ m n γ₀ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode ((m + 1 : ℤ) : ℝ) y)) k +
          γ₁ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ 0
            (fun y => fourierMode (m : ℝ) y)) k) := fun k => by
    dsimp only [rhs2]
    have h0c : Continuous fun x => lam₂ * w₀ x := hw0_cd.continuous.const_mul lam₂
    have hL2c := continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ 0 μ₂ hw0_cd
    have hL1c := continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ 0 hw1_cd
    have h02c : Continuous fun x => lam₂ * w₀ x -
        secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ 0 μ₂ w₀ x :=
      h0c.sub hL2c
    rw [fourierCoeff2Pi_sub h02c hL1c, fourierCoeff2Pi_sub h0c hL2c,
      fourierCoeff2Pi_const_mul, fourierCoeff2Pi_leadingOrderEigenfunction,
      fourierCoeff2Pi_secondOrderPerturbationOp_leadingOrder, hw1_eq,
      fourierCoeff2Pi_firstOrderPerturbationOp_modeSum4]
  have hn_proj : fourierCoeff2Pi rhs2 n =
      lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n n : ℂ) -
        I * γ₀ * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) := by
    rw [hproj n, fourierCoeff2Pi_L2_diag, fourierCoeff2Pi_L2_sub2 _ _ _ _ _ (by omega),
      fourierCoeff2Pi_L1_add1 _ _ _ _ (by omega), fourierCoeff2Pi_L1_sub1 _ _ _ _ (by omega),
      fourierCoeff2Pi_L1_zero _ _ _ _ (by omega) (by omega) (by omega),
      fourierCoeff2Pi_L1_zero _ _ _ _ (by omega) (by omega) (by omega)]
    simp only [eq_false (show m ≠ n by omega), ite_true, ite_false]
    rw [hm, tau1Sub1_def, tau1Add1_def, secondOrderCoeffC_def, secondOrderShiftP_def,
      secondOrderCouplingS2_def]
    push_cast
    ring
  have hm_proj : fourierCoeff2Pi rhs2 m =
      γ₀ * (lam₂ + I * (secondOrderCoeffC β σ μ₀ μ₂ n m : ℂ)) -
        I * (secondOrderCouplingS2 β σ μ₀ n : ℂ) * ((μ₀ + (m : ℝ) : ℝ) : ℂ) := by
    rw [hproj m, fourierCoeff2Pi_L2_add2 _ _ _ _ _ (by omega), fourierCoeff2Pi_L2_diag,
      fourierCoeff2Pi_L1_zero _ _ _ _ (by omega) (by omega) (by omega),
      fourierCoeff2Pi_L1_add1 _ _ _ _ (by omega), fourierCoeff2Pi_L1_sub1 _ _ _ _ (by omega),
      fourierCoeff2Pi_L1_diag]
    simp only [eq_false (show n ≠ m by omega), ite_true, ite_false]
    rw [hm, tau1Add1_def, tau1MAdd1_def, secondOrderCoeffC_def, secondOrderShiftP_def,
      secondOrderCouplingS2_def]
    have hm1 : (n + 2 - 1 : ℤ) = n + 1 := by omega
    rw [hm1]
    push_cast
    ring
  rw [l2Inner2Pi_fourierMode_eq_zero_iff, l2Inner2Pi_fourierMode_eq_zero_iff, hn_proj, hm_proj,
    deltaN2SecondOrderSolvable_iff, sub_eq_zero, sub_eq_zero]

/-! ## Section 3: $\Delta n = 1$, $O(\varepsilon^2)$ System, Limit, & Discrepancy Note -/

/-- Derivation of the higher-order $2 \times 2$ linear solvability system
(`hrow1 ∧ hrow2` in `cramer_rule_secondOrderEigenvalueLam2`) from $L^2_{\mathrm{per}}(0, 2\pi)$
projection of the $O(\varepsilon^2)$ differential equation RHS
$\lambda_2 w_0 + \lambda_1 w_1 - \mathcal{L}_2 w_0 - \mathcal{L}_1 w_1$ onto $e^{inx}$ and
$e^{imx}$. -/
theorem higherOrderSecondOrder_iff_l2Inner (β σ μ₀ μ₁ μ₂ : ℝ) {m n : ℤ} (hmn : m - n = 1)
    (γ₀ γ₁ lam₁ lam₂ : ℂ) :
    let w₀ := leadingOrderEigenfunction n m γ₀
    let w₁ := firstOrderEigenfunctionW1 β σ μ₀ m n γ₀ γ₁
    let rhs2 := fun x => lam₂ * w₀ x + lam₁ * w₁ x -
      secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w₀ x -
      firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w₁ x
    (l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs2 = 0 ∧
        l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs2 = 0) ↔
      (lam₂ - I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * γ₁ =
          I * ((σ : ℂ) * γ₀ * (μ₁ : ℂ) -
            (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) : ℂ))) ∧
        (γ₀ * lam₂ +
            (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) * γ₁ =
          I * ((σ : ℂ) * (μ₁ : ℂ) -
            γ₀ * (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 : ℂ))) := by
  intro w₀ w₁ rhs2
  have hm : m = n + 1 := by omega
  have hw1_eq : w₁ = fun y =>
      ((modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierMode ((n - 1 : ℤ) : ℝ) y +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierMode ((m + 1 : ℤ) : ℝ) y) +
        γ₁ * fourierMode (m : ℝ) y :=
    funext (firstOrderEigenfunctionW1_def β σ μ₀ m n γ₀ γ₁)
  have hw0_cd : ContDiff ℝ 4 w₀ := contDiff_leadingOrderEigenfunction n m γ₀ 4
  have hw1_cd : ContDiff ℝ 4 w₁ := by rw [hw1_eq]; fun_prop
  have hproj : ∀ k : ℤ, fourierCoeff2Pi rhs2 k =
      lam₂ * ((if n = k then 1 else 0) + (if m = k then γ₀ else 0)) +
      lam₁ * ((if n - 1 = k then (modeCouplingQ β σ μ₀ n (n - 1) : ℂ) else 0) +
          (if m + 1 = k then γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ) else 0) +
          (if m = k then γ₁ else 0)) -
      (fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
          μ₀ μ₁ μ₂ (fun y => fourierMode (n : ℝ) y)) k +
        γ₀ * fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
          μ₀ μ₁ μ₂ (fun y => fourierMode (m : ℝ) y)) k) -
      ((modeCouplingQ β σ μ₀ n (n - 1) : ℂ) * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1
            β σ μ₀ μ₁ (fun y => fourierMode ((n - 1 : ℤ) : ℝ) y)) k +
        (γ₀ * (modeCouplingQ β σ μ₀ n (m + 1) : ℂ)) * fourierCoeff2Pi (firstOrderPerturbationOp
            stokesU1 β σ μ₀ μ₁ (fun y => fourierMode ((m + 1 : ℤ) : ℝ) y)) k +
        γ₁ * fourierCoeff2Pi (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁
            (fun y => fourierMode (m : ℝ) y)) k) := fun k => by
    dsimp only [rhs2]
    have h0c : Continuous fun x => lam₂ * w₀ x := hw0_cd.continuous.const_mul lam₂
    have h1c : Continuous fun x => lam₁ * w₁ x := hw1_cd.continuous.const_mul lam₁
    have h01c : Continuous fun x => lam₂ * w₀ x + lam₁ * w₁ x := h0c.add h1c
    have hL2c := continuous_secondOrderPerturbationOp_stokesU2 β σ μ₀ μ₁ μ₂ hw0_cd
    have hL1c := continuous_firstOrderPerturbationOp_stokesU1 β σ μ₀ μ₁ hw1_cd
    have h012c : Continuous fun x => lam₂ * w₀ x + lam₁ * w₁ x -
        secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w₀ x :=
      h01c.sub hL2c
    rw [fourierCoeff2Pi_sub h012c hL1c, fourierCoeff2Pi_sub h01c hL2c,
      fourierCoeff2Pi_add h0c h1c, fourierCoeff2Pi_const_mul, fourierCoeff2Pi_const_mul,
      fourierCoeff2Pi_leadingOrderEigenfunction,
      fourierCoeff2Pi_secondOrderPerturbationOp_leadingOrder, hw1_eq,
      fourierCoeff2Pi_modeSum3, fourierCoeff2Pi_firstOrderPerturbationOp_modeSum3]
  have hn_proj : fourierCoeff2Pi rhs2 n =
      (lam₂ - I * (σ : ℂ) * ((μ₀ + (n : ℝ) : ℝ) : ℂ) * γ₁) -
        I * ((σ : ℂ) * γ₀ * (μ₁ : ℂ) -
          (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n n (-1) : ℂ)) := by
    rw [hproj n, fourierCoeff2Pi_L2_diag, fourierCoeff2Pi_L2_sub1 _ _ _ _ _ (by omega),
      fourierCoeff2Pi_L1_add1 _ _ _ _ (by omega),
      fourierCoeff2Pi_L1_zero _ _ _ _ (by omega) (by omega) (by omega),
      fourierCoeff2Pi_L1_sub1 _ _ _ _ (by omega)]
    simp only [eq_false (show m ≠ n by omega), eq_false (show n - 1 ≠ n by omega),
      eq_false (show m + 1 ≠ n by omega), ite_true, ite_false]
    rw [hm, higherOrderCoeffC_def, higherOrderShiftP_def]
    have hadd : (n + -1 : ℤ) = n - 1 := by omega
    rw [hadd]
    push_cast
    ring
  have hm_proj : fourierCoeff2Pi rhs2 m =
      (γ₀ * lam₂ +
          (lam₁ + I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) : ℂ)) * γ₁) -
        I * ((σ : ℂ) * (μ₁ : ℂ) -
          γ₀ * (higherOrderCoeffC β σ μ₀ μ₁ μ₂ n m 1 : ℂ)) := by
    rw [hproj m, fourierCoeff2Pi_L2_add1 _ _ _ _ _ (by omega), fourierCoeff2Pi_L2_diag,
      fourierCoeff2Pi_L1_zero _ _ _ _ (by omega) (by omega) (by omega),
      fourierCoeff2Pi_L1_sub1 _ _ _ _ (by omega), fourierCoeff2Pi_L1_diag]
    simp only [eq_false (show n ≠ m by omega), eq_false (show n - 1 ≠ m by omega),
      eq_false (show m + 1 ≠ m by omega), ite_true, ite_false]
    rw [hm, higherOrderCoeffC_def, higherOrderShiftP_def]
    push_cast
    ring
  rw [l2Inner2Pi_fourierMode_eq_zero_iff, l2Inner2Pi_fourierMode_eq_zero_iff, hn_proj, hm_proj,
    sub_eq_zero, sub_eq_zero]

private theorem firstOrderFloquetHalfWidth_sq {β σ μ₀ : ℝ} {m n : ℤ}
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    firstOrderFloquetHalfWidth β σ μ₀ m n ^ 2 =
      -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 := by
  rw [firstOrderFloquetHalfWidth_def, div_pow, sq_abs, mul_pow, mul_pow, sq_abs,
    Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hkrein))]
  have hdiff : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
      kawaharaGroupVelocity β (μ₀ + (n : ℝ)) ≠ 0 := sub_ne_zero.mpr hcg
  field_simp [hdiff]
  ring

private theorem regularCurve_limit_core (β σ μ₀ μ₂ M_pt : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hM_ne : M_pt ≠ 0)
    (hM_sq : M_pt ^ 2 = -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
      (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) - kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2) :
    Filter.Tendsto (fun μ₁ : ℝ => higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n *
        firstOrderImagPart β μ₀ μ₁ m n + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n)
      (nhds M_pt) (nhds 0) ↔
      μ₂ = regularCurveMu2 β σ μ₀ m n := by
  let f : ℝ → ℝ := fun μ₁ => higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n *
    firstOrderImagPart β μ₀ μ₁ m n + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp only [higherOrderCoeffA_def, higherOrderCoeffB_def, higherOrderCoeffC_def,
      firstOrderImagPart_def]
    fun_prop
  have htend_val : Filter.Tendsto f (nhds M_pt) (nhds (f M_pt)) :=
    hf_cont.continuousAt.tendsto
  have hev_iff : Filter.Tendsto f (nhds M_pt) (nhds 0) ↔ f M_pt = 0 :=
    ⟨fun h0 => tendsto_nhds_unique htend_val h0, fun h0 => by rwa [← h0]⟩
  rw [hev_iff]
  dsimp only [f]
  rw [numer_secondOrderRealPart_eq, mul_eq_zero_iff_left hM_ne]
  exact regularCurveCondition_iff_eq_regularCurveMu2 β σ μ₀ M_pt μ₂ m n hcg hM_sq

/-- Topological limit formalization of the regular curve condition at $\mu_1 \to M_1$:
the numerator $\mathcal{A}\lambda_{1,i} + \mu_1\mathcal{B}$ of $\lambda_{2,r}$ converges to $0$
along `nhds M₁` if and only if $\mu_2 = \mathrm{regularCurveMu2}\ \beta\ \sigma\ \mu_0\ m\ n$. -/
theorem regularCurveCondition_tendsto_iff (β σ μ₀ μ₂ : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    let M₁ := firstOrderFloquetHalfWidth β σ μ₀ m n
    Filter.Tendsto (fun μ₁ : ℝ => higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n *
        firstOrderImagPart β μ₀ μ₁ m n + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n)
      (nhds M₁) (nhds 0) ↔
      μ₂ = regularCurveMu2 β σ μ₀ m n :=
  regularCurve_limit_core β σ μ₀ μ₂ (firstOrderFloquetHalfWidth β σ μ₀ m n) m n hcg
    (ne_of_gt (firstOrderFloquetHalfWidth_pos hcg hσ hkrein))
    (firstOrderFloquetHalfWidth_sq hcg hkrein)

/-- Topological limit formalization of the regular curve condition at the left endpoint
$\mu_1 \to -M_1$. -/
theorem regularCurveCondition_tendsto_neg_iff (β σ μ₀ μ₂ : ℝ) (m n : ℤ)
    (hcg : kawaharaGroupVelocity β (μ₀ + (m : ℝ)) ≠ kawaharaGroupVelocity β (μ₀ + (n : ℝ)))
    (hσ : σ ≠ 0) (hkrein : (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) < 0) :
    let M₁ := firstOrderFloquetHalfWidth β σ μ₀ m n
    Filter.Tendsto (fun μ₁ : ℝ => higherOrderCoeffA β σ μ₀ μ₁ μ₂ m n *
        firstOrderImagPart β μ₀ μ₁ m n + μ₁ * higherOrderCoeffB β σ μ₀ μ₁ μ₂ m n)
      (nhds (-M₁)) (nhds 0) ↔
      μ₂ = regularCurveMu2 β σ μ₀ m n := by
  have hM := firstOrderFloquetHalfWidth_pos hcg hσ hkrein
  have hsq : (-firstOrderFloquetHalfWidth β σ μ₀ m n) ^ 2 =
      -4 * σ ^ 2 * (μ₀ + (m : ℝ)) * (μ₀ + (n : ℝ)) /
        (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) ^ 2 := by
    rw [neg_sq]
    exact firstOrderFloquetHalfWidth_sq hcg hkrein
  exact regularCurve_limit_core β σ μ₀ μ₂ (-firstOrderFloquetHalfWidth β σ μ₀ m n) m n hcg
    (neg_ne_zero.mpr (ne_of_gt hM)) hsq

/-- Exact comparison explaining the omitted group-velocity factor on $\mathcal{A}_0$ in the
printed $O(\varepsilon)$ critical-point equation of `arXiv:2101.06601v1`: substituting
$\mu_{*,1} = \varepsilon\mu_{*,1,1}$ into the quartic critical-point equation gives the leading
$O(\varepsilon)$ linear equation
$-\mu_{*,1,1}\left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2 +
  \frac{1}{2}\left(\mathcal{B}_0 - \frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}\mathcal{A}_0\right) = 0$
(proved in `deriv_quarticCriticalPointLHS_ansatz_at_zero` and solved uniquely by
`mostUnstableMu11`), which differs from the printed expression
$-\mu_{*,1,1}\left(\frac{c_g(\mu_0+m)-c_g(\mu_0+n)}{2}\right)^2 +
  \frac{1}{2}(\mathcal{B}_0 - \mathcal{A}_0)$ by
$\frac{1}{2}\left(1 - \frac{c_g(\mu_0+m)+c_g(\mu_0+n)}{2}\right)\mathcal{A}_0$. -/
theorem quarticCriticalPoint_tex602_discrepancy (β σ μ₀ μ₂ μ₁₁ : ℝ) (m n : ℤ) :
    (-μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
      (1 / 2) * (higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
        ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
          kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
          higherOrderCoeffA β σ μ₀ 0 μ₂ m n)) -
    (-μ₁₁ * ((kawaharaGroupVelocity β (μ₀ + (m : ℝ)) -
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) ^ 2 +
      (1 / 2) * (higherOrderCoeffB β σ μ₀ 0 μ₂ m n -
        higherOrderCoeffA β σ μ₀ 0 μ₂ m n)) =
      (1 / 2) * (1 - (kawaharaGroupVelocity β (μ₀ + (m : ℝ)) +
        kawaharaGroupVelocity β (μ₀ + (n : ℝ))) / 2) *
        higherOrderCoeffA β σ μ₀ 0 μ₂ m n := by
  ring

end Papers.arxiv_2101_06601
