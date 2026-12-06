module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2105_14297.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Roe Linearization and Godunov Finite-Volume Verification for Two-Flux Delta Shocks

This module develops, under standard Lean axioms, the $2 \times 2$ augmented conservation-law
system, Roe local interface linearization, spectral wave-speed splitting, Godunov finite-volume
time stepping, and closed-form discrete delta-shock verification for the scalar two-flux
conservation law with Rankine--Hugoniot deficit.

Rewriting the spatially discontinuous scalar conservation law
$$\partial_t u + \partial_x\bigl(H(x) f_r(u) + (1 - H(x)) f_l(u)\bigr) = 0$$
as the $2 \times 2$ nonlinear system $v_t + F(v)_x = 0$ in $v = (u, h)$ with auxiliary discrete
Heaviside state $h_t = 0$, we establish:

1. General $2 \times 2$ Roe linearization theory: exact Rankine--Hugoniot jump preservation,
   diagonalizability from distinct real eigenvalues, automatic Fréchet differentiability and
   Jacobian consistency from continuous divided-difference matrices, positive/negative spectral
   wave projections, and conservative Godunov--Roe time stepping.
2. Complete verification of all three Roe axioms for the rational model flux pair
   $f_l(u) = \frac{1 + 2 u^2}{1 + u^2}$, $f_r(u) = -\frac{1 + 2 u^2}{1 + u^2}$, including the
   sharp domain characterization $\gamma_{j-1/2} \neq 0 \iff h_{j-1} \neq \frac{1}{2} \wedge
   u_{j-1} + u_j \neq 0$ for distinct real eigenvalues.
3. Exact closed-form discrete evolution of the Riemann initial grid $u_j^0 = 1$,
   $h_j^0 = \mathbf{1}_{j \ge 0}$: for all $\Delta t \ge 0$, $\Delta x > 0$, and $n \in \mathbb{N}$,
   the discrete Heaviside component $h_j^n$ is stationary, every off-interface cell $j \neq 0$
   remains exactly equal to $1$, the origin cell spikes linearly as
   $u_0^n = 1 + 3 n \Delta t / \Delta x$ (diverging to $+\infty$ as $\Delta x \to 0^+$ at fixed
   positive physical time $T > 0$), strict interface hyperbolicity $\gamma_{j-1/2} \neq 0$ and
   $u_{j-1}^n + u_j^n \ge 2$ hold everywhere for all $n$, and the Krejić--Krunić--Nedeljkov left
   Riemann sum of the discrete singular excess $(u_j^n - 1)$ equals the exact delta-shock strength
   $\kappa t_n = 3 n \Delta t$ independently of mesh width $\Delta x > 0$.

## Main declarations

* `Papers.arxiv_2105_14297.systemRiemannInitial`, `Papers.arxiv_2105_14297.uniformGridPoint`,
  `Papers.arxiv_2105_14297.IsRoeLinearization`,
  `Papers.arxiv_2105_14297.hasFDerivAt_of_mulVec_sub_tendsto`,
  `Papers.arxiv_2105_14297.exists_diag2_decomp_of_distinct_eigenvalues`: two-component Riemann
  data, uniform grids, Roe linearization predicate, Fréchet derivative consistency, and spectral
  diagonalizability.
* `Papers.arxiv_2105_14297.posPart`, `Papers.arxiv_2105_14297.negPart`,
  `Papers.arxiv_2105_14297.diag2`, `Papers.arxiv_2105_14297.splitMatrixPos`,
  `Papers.arxiv_2105_14297.splitMatrixNeg`, `Papers.arxiv_2105_14297.godunovStep`,
  `Papers.arxiv_2105_14297.godunovIter`, `Papers.arxiv_2105_14297.sum_Icc_godunovStep_eq`:
  eigenvalue splitting, positive/negative wave matrices, Godunov--Roe operator, and discrete
  finite-volume conservation.
* `Papers.arxiv_2105_14297.augmentedTwoFlux`, `Papers.arxiv_2105_14297.roeRationalFlux`,
  `Papers.arxiv_2105_14297.roeGamma`, `Papers.arxiv_2105_14297.roeRho`,
  `Papers.arxiv_2105_14297.roeMatrix`, `Papers.arxiv_2105_14297.roeAdmissibleSet`,
  `Papers.arxiv_2105_14297.roeEigenvectors`, `Papers.arxiv_2105_14297.roeEigenvectorsInv`,
  `Papers.arxiv_2105_14297.isRoeLinearization_roeMatrix`,
  `Papers.arxiv_2105_14297.roeMatrixPos`, `Papers.arxiv_2105_14297.roeMatrixNeg`: augmented
  two-flux system and verified Roe decomposition for the rational model.
* `Papers.arxiv_2105_14297.roeInitialGrid`, `Papers.arxiv_2105_14297.godunovIter_roe_snd`,
  `Papers.arxiv_2105_14297.godunovIter_roeInitialGrid_eq`,
  `Papers.arxiv_2105_14297.roeGamma_godunovIter_roeInitialGrid_ne_zero`,
  `Papers.arxiv_2105_14297.tendsto_godunovIter_roeInitialGrid_zero_dx_nhdsWithin`,
  `Papers.arxiv_2105_14297.discreteSingularSurface`,
  `Papers.arxiv_2105_14297.sum_Icc_godunovIter_roeInitialGrid_singular_excess`: Heaviside
  stationarity, exact discrete spike evolution, interface hyperbolicity, mesh-refinement divergence,
  and exact discrete delta-shock mass identity.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`,
Section 2.4 ``): Equations (20)--(25) (``, ``,
``, ``, ``, ``, ``, ``) and
Figures 5--6 (``, ``).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_14297

open Filter Matrix Set Topology

/-! ### 1. General $2 \times 2$ Roe Linearization and Spectral Wave Splitting -/

/-- Two-state Riemann initial vector profile taking $v_l$ for $x < 0$ and $v_r$ for $0 \le x$. -/
def systemRiemannInitial (vₗ vᵣ : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  if x < 0 then vₗ else vᵣ

/-- Unfolding identity for `systemRiemannInitial`. -/
theorem systemRiemannInitial_def (vₗ vᵣ : Fin 2 → ℝ) (x : ℝ) :
    systemRiemannInitial vₗ vᵣ x = if x < 0 then vₗ else vᵣ := by rfl

@[simp, grind =]
theorem systemRiemannInitial_of_lt {vₗ vᵣ : Fin 2 → ℝ} {x : ℝ} (hx : x < 0) :
    systemRiemannInitial vₗ vᵣ x = vₗ := ite_eq_left hx

@[simp, grind =]
theorem systemRiemannInitial_of_ge {vₗ vᵣ : Fin 2 → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    systemRiemannInitial vₗ vᵣ x = vᵣ := ite_eq_right (not_lt.mpr hx)

/-- Componentwise compatibility of `systemRiemannInitial` with scalar `riemannInitial`. -/
theorem systemRiemannInitial_apply (vₗ vᵣ : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    systemRiemannInitial vₗ vᵣ x i = riemannInitial (vₗ i) (vᵣ i) x := by
  by_cases hx : x < 0
  · rw [systemRiemannInitial_of_lt hx, riemannInitial_of_lt hx]
  · rw [systemRiemannInitial_of_ge (not_lt.mp hx), riemannInitial_of_ge (not_lt.mp hx)]

/-- Uniform spacetime grid node $(x_j, t_n) = (j \Delta x, n \Delta t)$ on
$\Delta x \mathbb{Z} \times \Delta t \mathbb{N}$. -/
def uniformGridPoint (dx dt : ℝ) (j : ℤ) (n : ℕ) : ℝ × ℝ :=
  ((j : ℝ) * dx, (n : ℝ) * dt)

/-- Unfolding identity for `uniformGridPoint`. -/
theorem uniformGridPoint_def (dx dt : ℝ) (j : ℤ) (n : ℕ) :
    uniformGridPoint dx dt j n = ((j : ℝ) * dx, (n : ℝ) * dt) := by rfl

@[simp, grind =]
theorem uniformGridPoint_fst (dx dt : ℝ) (j : ℤ) (n : ℕ) :
    (uniformGridPoint dx dt j n).1 = (j : ℝ) * dx := by rfl

@[simp, grind =]
theorem uniformGridPoint_snd (dx dt : ℝ) (j : ℤ) (n : ℕ) :
    (uniformGridPoint dx dt j n).2 = (n : ℝ) * dt := by rfl

/-- Roe linearization of a $2 \times 2$ flux $F : \mathbb{R}^2 \to \mathbb{R}^2$ with admissible
eigenvalue pair set $S \subseteq \mathbb{R}^2 \times \mathbb{R}^2$:
1. exact Rankine--Hugoniot jump identity $A(v_L, v_R)(v_R - v_L) = F(v_R) - F(v_L)$ for all states;
2. real distinct eigenvalues with nonzero eigenvectors for every $(v_L, v_R) \in S$;
3. Jacobian consistency $A(v_L, v_R) \to \mathrm{DF}(\bar{v})$ as
   $(v_L, v_R) \to (\bar{v}, \bar{v})$ for every $\bar{v} \in \mathbb{R}^2$. -/
def IsRoeLinearization (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) : Prop :=
  (∀ vL vR : Fin 2 → ℝ, A vL vR *ᵥ (vR - vL) = F vR - F vL) ∧
    (∀ p ∈ S, ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧
      (∃ r₁ : Fin 2 → ℝ, r₁ ≠ 0 ∧ A p.1 p.2 *ᵥ r₁ = μ₁ • r₁) ∧
      (∃ r₂ : Fin 2 → ℝ, r₂ ≠ 0 ∧ A p.1 p.2 *ᵥ r₂ = μ₂ • r₂)) ∧
    ∀ vBar : Fin 2 → ℝ,
      Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ A p.1 p.2) (𝓝 (vBar, vBar))
        (𝓝 (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (fderiv ℝ F vBar).toLinearMap))

/-- Unfolding identity for `IsRoeLinearization`. -/
theorem isRoeLinearization_def (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
    IsRoeLinearization F A S =
      ((∀ vL vR : Fin 2 → ℝ, A vL vR *ᵥ (vR - vL) = F vR - F vL) ∧
        (∀ p ∈ S, ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧
          (∃ r₁ : Fin 2 → ℝ, r₁ ≠ 0 ∧ A p.1 p.2 *ᵥ r₁ = μ₁ • r₁) ∧
          (∃ r₂ : Fin 2 → ℝ, r₂ ≠ 0 ∧ A p.1 p.2 *ᵥ r₂ = μ₂ • r₂)) ∧
        ∀ vBar : Fin 2 → ℝ,
          Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ A p.1 p.2) (𝓝 (vBar, vBar))
            (𝓝 (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
              (fderiv ℝ F vBar).toLinearMap))) := by rfl

@[simp, grind =]
theorem isRoeLinearization_iff {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} :
    IsRoeLinearization F A S ↔
      (∀ vL vR : Fin 2 → ℝ, A vL vR *ᵥ (vR - vL) = F vR - F vL) ∧
        (∀ p ∈ S, ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧
          (∃ r₁ : Fin 2 → ℝ, r₁ ≠ 0 ∧ A p.1 p.2 *ᵥ r₁ = μ₁ • r₁) ∧
          (∃ r₂ : Fin 2 → ℝ, r₂ ≠ 0 ∧ A p.1 p.2 *ᵥ r₂ = μ₂ • r₂)) ∧
        ∀ vBar : Fin 2 → ℝ,
          Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ A p.1 p.2) (𝓝 (vBar, vBar))
            (𝓝 (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
              (fderiv ℝ F vBar).toLinearMap)) := Iff.rfl

/-- Exact Rankine--Hugoniot jump preservation from `IsRoeLinearization`. -/
theorem IsRoeLinearization.mulVec_sub {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (h : IsRoeLinearization F A S)
    (vL vR : Fin 2 → ℝ) : A vL vR *ᵥ (vR - vL) = F vR - F vL := h.1 vL vR

/-- Real distinct eigenpair existence on $S$ from `IsRoeLinearization`. -/
theorem IsRoeLinearization.exists_distinct_eigenvalues {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (h : IsRoeLinearization F A S)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ S) :
    ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧
      (∃ r₁ : Fin 2 → ℝ, r₁ ≠ 0 ∧ A p.1 p.2 *ᵥ r₁ = μ₁ • r₁) ∧
      (∃ r₂ : Fin 2 → ℝ, r₂ ≠ 0 ∧ A p.1 p.2 *ᵥ r₂ = μ₂ • r₂) := h.2.1 p hp

/-- Diagonal limit consistency with the Jacobian matrix from `IsRoeLinearization`. -/
theorem IsRoeLinearization.tendsto_jacobian {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (h : IsRoeLinearization F A S) (vBar : Fin 2 → ℝ) :
    Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ A p.1 p.2) (𝓝 (vBar, vBar))
      (𝓝 (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ F vBar).toLinearMap)) := h.2.2 vBar

private def matRowSumNorm (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (|B 0 0| + |B 0 1|) (|B 1 0| + |B 1 1|)

private lemma matRowSumNorm_nonneg (B : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ matRowSumNorm B :=
  le_trans (by positivity) (le_max_left _ _)

private lemma norm_mulVec_le_matRowSumNorm (B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    ‖B *ᵥ w‖ ≤ matRowSumNorm B * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matRowSumNorm_nonneg B) (norm_nonneg w))).mpr
    fun i ↦ ?_
  have hw0 : |w 0| ≤ ‖w‖ := Real.norm_eq_abs (w 0) ▸ norm_le_pi_norm w 0
  have hw1 : |w 1| ≤ ‖w‖ := Real.norm_eq_abs (w 1) ▸ norm_le_pi_norm w 1
  have hval : (B *ᵥ w) i = B i 0 * w 0 + B i 1 * w 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Real.norm_eq_abs, hval]
  have htri : |B i 0 * w 0 + B i 1 * w 1| ≤ (|B i 0| + |B i 1|) * ‖w‖ := by
    calc |B i 0 * w 0 + B i 1 * w 1|
        ≤ |B i 0 * w 0| + |B i 1 * w 1| := abs_add_le _ _
      _ = |B i 0| * |w 0| + |B i 1| * |w 1| := by rw [abs_mul, abs_mul]
      _ ≤ |B i 0| * ‖w‖ + |B i 1| * ‖w‖ := by gcongr
      _ = (|B i 0| + |B i 1|) * ‖w‖ := by ring
  refine htri.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

private def mulVecCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous (Matrix.toLin' M) (matRowSumNorm M) (norm_mulVec_le_matRowSumNorm M)

private lemma mulVecCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    mulVecCLM M w = M *ᵥ w := by rfl

private lemma toMatrix_mulVecCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (mulVecCLM M).toLinearMap = M :=
  LinearMap.toMatrix'_toLin' M

private lemma continuous_matRowSumNorm : Continuous matRowSumNorm := by
  have hentry : ∀ i j : Fin 2, Continuous fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ B i j := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  exact ((hentry 0 0).abs.add (hentry 0 1).abs).max ((hentry 1 0).abs.add (hentry 1 1).abs)

/-- Any divided-difference matrix $A(v_L, v_R)$ satisfying
$A(v_L, v_R)(v_R - v_L) = F(v_R) - F(v_L)$ that converges to $M$ as
$(v_L, v_R) \to (\bar{v}, \bar{v})$ forces $F$ to be Fréchet differentiable at $\bar{v}$ with
Jacobian matrix $M$. -/
theorem hasFDerivAt_of_mulVec_sub_tendsto {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {vBar : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hr1 : ∀ vL vR : Fin 2 → ℝ, A vL vR *ᵥ (vR - vL) = F vR - F vL)
    (hlim : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ A p.1 p.2) (𝓝 (vBar, vBar)) (𝓝 M)) :
    DifferentiableAt ℝ F vBar ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ F vBar).toLinearMap = M := by
  have hfderiv : HasFDerivAt F (mulVecCLM M) vBar := by
    rw [hasFDerivAt_iff_tendsto]
    have hpair : Tendsto (fun v : Fin 2 → ℝ ↦ (vBar, v)) (𝓝 vBar) (𝓝 (vBar, vBar)) :=
      continuous_const.prodMk continuous_id |>.tendsto vBar
    have hdiff : Tendsto (fun v : Fin 2 → ℝ ↦ A vBar v - M) (𝓝 vBar) (𝓝 0) := by
      have hsub := (hlim.comp hpair).sub (tendsto_const_nhds (x := M))
      rwa [sub_self] at hsub
    have hnorm : Tendsto (fun v : Fin 2 → ℝ ↦ matRowSumNorm (A vBar v - M)) (𝓝 vBar) (𝓝 0) := by
      have hz : matRowSumNorm 0 = 0 := by simp [matRowSumNorm]
      have hc : Tendsto (fun v : Fin 2 → ℝ ↦ matRowSumNorm (A vBar v - M))
          (𝓝 vBar) (𝓝 (matRowSumNorm 0)) := (continuous_matRowSumNorm.tendsto 0).comp hdiff
      rwa [hz] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun v ↦ by positivity) fun v ↦ ?_
    have hrem : F v - F vBar - mulVecCLM M (v - vBar) = (A vBar v - M) *ᵥ (v - vBar) := by
      rw [← hr1 vBar v, mulVecCLM_apply, Matrix.sub_mulVec]
    rw [hrem]
    by_cases hv : ‖v - vBar‖ = 0
    · rw [hv, _root_.inv_zero, zero_mul]; exact matRowSumNorm_nonneg _
    · have hpos : 0 < ‖v - vBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      calc ‖v - vBar‖⁻¹ * ‖(A vBar v - M) *ᵥ (v - vBar)‖
          ≤ ‖v - vBar‖⁻¹ * (matRowSumNorm (A vBar v - M) * ‖v - vBar‖) := by
            gcongr; exact norm_mulVec_le_matRowSumNorm _ _
        _ = matRowSumNorm (A vBar v - M) := by field_simp
  refine ⟨hfderiv.differentiableAt, ?_⟩
  rw [hfderiv.fderiv, toMatrix_mulVecCLM]

/-- Every flux admitting a Roe linearization is Fréchet differentiable everywhere on
$\mathbb{R}^2$. -/
theorem IsRoeLinearization.differentiable {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))} (h : IsRoeLinearization F A S) :
    Differentiable ℝ F := fun vBar ↦
  (hasFDerivAt_of_mulVec_sub_tendsto h.1 (h.2.2 vBar)).1

/-- Diagonal $2 \times 2$ real matrix $\mathrm{diag}(a, b)$. -/
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a, b]

/-- Unfolding identity for `diag2`. -/
theorem diag2_def (a b : ℝ) : diag2 a b = Matrix.diagonal ![a, b] := by rfl

@[simp, grind =]
theorem diag2_zero_zero (a b : ℝ) : diag2 a b 0 0 = a := by rfl

@[simp, grind =]
theorem diag2_one_one (a b : ℝ) : diag2 a b 1 1 = b := by rfl

@[simp, grind =]
theorem diag2_zero_one (a b : ℝ) : diag2 a b 0 1 = 0 := by rfl

@[simp, grind =]
theorem diag2_one_zero (a b : ℝ) : diag2 a b 1 0 = 0 := by rfl

@[simp, grind =]
theorem diag2_zero : diag2 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem diag2_one : diag2 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Sum of two diagonal $2 \times 2$ matrices. -/
theorem diag2_add (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ + diag2 a₂ b₂ = diag2 (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Product of two diagonal $2 \times 2$ matrices. -/
theorem diag2_mul (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ * diag2 a₂ b₂ = diag2 (a₁ * a₂) (b₁ * b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Column $2 \times 2$ matrix $[r_1 \mid r_2]$ assembled from two vectors in $\mathbb{R}^2$. -/
def colMatrix2 (r₁ r₂ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match j.1 with
    | 0 => r₁ i
    | _ => r₂ i

/-- Unfolding identity for `colMatrix2`. -/
theorem colMatrix2_def (r₁ r₂ : Fin 2 → ℝ) :
    colMatrix2 r₁ r₂ = Matrix.of fun i j ↦ match j.1 with | 0 => r₁ i | _ => r₂ i := by rfl

@[simp, grind =]
theorem colMatrix2_apply_zero (r₁ r₂ : Fin 2 → ℝ) (i : Fin 2) :
    colMatrix2 r₁ r₂ i 0 = r₁ i := by rfl

@[simp, grind =]
theorem colMatrix2_apply_one (r₁ r₂ : Fin 2 → ℝ) (i : Fin 2) :
    colMatrix2 r₁ r₂ i 1 = r₂ i := by rfl

/-- Any $2 \times 2$ real matrix possessing two distinct real eigenvalues $\mu_1 \neq \mu_2$ with
nonzero eigenvectors $r_1, r_2$ has invertible eigenvector matrix $R = [r_1 \mid r_2]$ and admits
the spectral decomposition $M = R \,\mathrm{diag}(\mu_1, \mu_2)\, R^{-1}$. -/
theorem exists_diag2_decomp_of_distinct_eigenvalues {M : Matrix (Fin 2) (Fin 2) ℝ}
    {μ₁ μ₂ : ℝ} {r₁ r₂ : Fin 2 → ℝ} (hμ : μ₁ ≠ μ₂) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (heig₁ : M *ᵥ r₁ = μ₁ • r₁) (heig₂ : M *ᵥ r₂ = μ₂ • r₂) :
    IsUnit (colMatrix2 r₁ r₂).det ∧
      colMatrix2 r₁ r₂ * (colMatrix2 r₁ r₂)⁻¹ = 1 ∧
      (colMatrix2 r₁ r₂)⁻¹ * colMatrix2 r₁ r₂ = 1 ∧
      colMatrix2 r₁ r₂ * diag2 μ₁ μ₂ * (colMatrix2 r₁ r₂)⁻¹ = M := by
  set R := colMatrix2 r₁ r₂
  have hMR : M * R = R * diag2 μ₁ μ₂ := by
    ext i j
    fin_cases j
    · have hi := congr_fun heig₁ i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, hi, mul_comm]
    · have hi := congr_fun heig₂ i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, hi, mul_comm]
  have hdet : R.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    intro hzero
    have hrel : r₁ 0 * r₂ 1 = r₁ 1 * r₂ 0 := by simp [R] at hzero; linarith
    have hprop : ∃ c : ℝ, r₂ = c • r₁ := by
      by_cases h10 : r₁ 0 ≠ 0
      · refine ⟨r₂ 0 / r₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h10]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, mul_comm (r₂ 0) (r₁ 1), ← hrel, mul_div_cancel_left₀ _ h10]
      · push Not at h10
        have h11 : r₁ 1 ≠ 0 := by
          intro h11; apply hr₁; ext i; fin_cases i <;> assumption
        refine ⟨r₂ 1 / r₁ 1, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h10, mul_zero]
          have h0 : r₁ 1 * r₂ 0 = 0 := by rw [← hrel, h10, zero_mul]
          exact (mul_eq_zero.mp h0).resolve_left h11
        · simp [div_mul_cancel₀ _ h11]
    obtain ⟨c, rfl⟩ := hprop
    have heq : μ₂ • (c • r₁) = μ₁ • (c • r₁) := by
      calc μ₂ • (c • r₁) = M *ᵥ (c • r₁) := heig₂.symm
        _ = c • (M *ᵥ r₁) := Matrix.mulVec_smul M c r₁
        _ = c • (μ₁ • r₁) := by rw [heig₁]
        _ = μ₁ • (c • r₁) := smul_comm c μ₁ r₁
    have hsub : (μ₂ - μ₁) • (c • r₁) = 0 := by rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hμeq | hcr
    · exact hμ (sub_eq_zero.mp hμeq).symm
    · exact hr₂ hcr
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨hunit, Matrix.mul_nonsing_inv R hunit, Matrix.nonsing_inv_mul R hunit, ?_⟩
  rw [← hMR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hunit, Matrix.mul_one]

/-- Positive scalar part $\mu^+ = \max(\mu, 0)$ of an eigenvalue. -/
def posPart (μ : ℝ) : ℝ := max μ 0

/-- Unfolding identity for `posPart`. -/
theorem posPart_def (μ : ℝ) : posPart μ = max μ 0 := by rfl

/-- Negative scalar part $\mu^- = \min(\mu, 0)$ of an eigenvalue. -/
def negPart (μ : ℝ) : ℝ := min μ 0

/-- Unfolding identity for `negPart`. -/
theorem negPart_def (μ : ℝ) : negPart μ = min μ 0 := by rfl

@[simp, grind =]
theorem posPart_zero : posPart 0 = 0 := max_self 0

@[simp, grind =]
theorem negPart_zero : negPart 0 = 0 := min_self 0

/-- Nonnegativity $0 \le \mu^+$ of `posPart`. -/
theorem posPart_nonneg (μ : ℝ) : 0 ≤ posPart μ := le_max_right μ 0

/-- Nonpositivity $\mu^- \le 0$ of `negPart`. -/
theorem negPart_nonpos (μ : ℝ) : negPart μ ≤ 0 := min_le_right μ 0

/-- Evaluation of `posPart` on nonnegative scalars. -/
theorem posPart_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : posPart μ = μ := max_eq_left hμ

/-- Evaluation of `posPart` on nonpositive scalars. -/
theorem posPart_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) : posPart μ = 0 := max_eq_right hμ

/-- Evaluation of `negPart` on nonpositive scalars. -/
theorem negPart_of_nonpos {μ : ℝ} (hμ : μ ≤ 0) : negPart μ = μ := min_eq_left hμ

/-- Evaluation of `negPart` on nonnegative scalars. -/
theorem negPart_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : negPart μ = 0 := min_eq_right hμ

/-- Additive splitting $\mu^+ + \mu^- = \mu$ for any real eigenvalue $\mu$. -/
theorem posPart_add_negPart (μ : ℝ) : posPart μ + negPart μ = μ := by
  rw [posPart_def, negPart_def]
  rcases le_total μ 0 with hμ | hμ
  · rw [max_eq_right hμ, min_eq_left hμ, zero_add]
  · rw [max_eq_left hμ, min_eq_right hμ, add_zero]

/-- Difference identity $\mu^+ - \mu^- = |\mu|$ for any real eigenvalue $\mu$. -/
theorem posPart_sub_negPart (μ : ℝ) : posPart μ - negPart μ = |μ| := by
  rw [posPart_def, negPart_def]
  rcases le_total μ 0 with hμ | hμ
  · rw [max_eq_right hμ, min_eq_left hμ, zero_sub, abs_of_nonpos hμ]
  · rw [max_eq_left hμ, min_eq_right hμ, sub_zero, abs_of_nonneg hμ]

/-- Positive-wave spectral matrix $R \,\mathrm{diag}(\mu_1^+, \mu_2^+)\, R_{\mathrm{inv}}$. -/
def splitMatrixPos (R Rinv : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R * diag2 (posPart μ₁) (posPart μ₂) * Rinv

/-- Unfolding identity for `splitMatrixPos`. -/
theorem splitMatrixPos_def (R Rinv : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ) :
    splitMatrixPos R Rinv μ₁ μ₂ = R * diag2 (posPart μ₁) (posPart μ₂) * Rinv := by rfl

/-- Negative-wave spectral matrix $R \,\mathrm{diag}(\mu_1^-, \mu_2^-)\, R_{\mathrm{inv}}$. -/
def splitMatrixNeg (R Rinv : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R * diag2 (negPart μ₁) (negPart μ₂) * Rinv

/-- Unfolding identity for `splitMatrixNeg`. -/
theorem splitMatrixNeg_def (R Rinv : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ) :
    splitMatrixNeg R Rinv μ₁ μ₂ = R * diag2 (negPart μ₁) (negPart μ₂) * Rinv := by rfl

/-- Spectral wave-splitting sum $A^+ + A^- = R \,\mathrm{diag}(\mu_1, \mu_2)\, R_{\mathrm{inv}}$. -/
theorem splitMatrixPos_add_splitMatrixNeg (R Rinv : Matrix (Fin 2) (Fin 2) ℝ) (μ₁ μ₂ : ℝ) :
    splitMatrixPos R Rinv μ₁ μ₂ + splitMatrixNeg R Rinv μ₁ μ₂ = R * diag2 μ₁ μ₂ * Rinv := by
  rw [splitMatrixPos_def, splitMatrixNeg_def, ← Matrix.add_mul, ← Matrix.mul_add, diag2_add,
    posPart_add_negPart, posPart_add_negPart]

/-- When $M R = R \,\mathrm{diag}(\mu_1, \mu_2)$ and $R R_{\mathrm{inv}} = I$, the positive and
negative spectral matrices sum back to $M$. -/
theorem splitMatrixPos_add_splitMatrixNeg_eq_of_decomp {M R Rinv : Matrix (Fin 2) (Fin 2) ℝ}
    {μ₁ μ₂ : ℝ} (hM : M * R = R * diag2 μ₁ μ₂) (hR : R * Rinv = 1) :
    splitMatrixPos R Rinv μ₁ μ₂ + splitMatrixNeg R Rinv μ₁ μ₂ = M := by
  rw [splitMatrixPos_add_splitMatrixNeg, ← hM, Matrix.mul_assoc, hR, Matrix.mul_one]

/-- Single time step of the Godunov--Roe wave-propagation finite-volume method on a uniform spatial
grid:
$$v_j^{n+1} = v_j^n - \frac{\Delta t}{\Delta x}
  \bigl(A^-_{j+1/2}(v_{j+1}^n - v_j^n) + A^+_{j-1/2}(v_j^n - v_{j-1}^n)\bigr).$$ -/
def godunovStep (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  v j - (dt / dx) •
    (ANeg (v j) (v (j + 1)) *ᵥ (v (j + 1) - v j) + APos (v (j - 1)) (v j) *ᵥ (v j - v (j - 1)))

/-- Unfolding identity for `godunovStep`. -/
theorem godunovStep_def (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v : ℤ → Fin 2 → ℝ) (j : ℤ) :
    godunovStep APos ANeg dt dx v j =
      v j - (dt / dx) •
        (ANeg (v j) (v (j + 1)) *ᵥ (v (j + 1) - v j) +
          APos (v (j - 1)) (v j) *ᵥ (v j - v (j - 1))) := by rfl

/-- Iterated $n$-step Godunov--Roe finite-volume evolution starting from grid profile $v_0$. -/
def godunovIter (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) (n : ℕ) : ℤ → Fin 2 → ℝ :=
  (godunovStep APos ANeg dt dx)^[n] v₀

/-- Unfolding identity for `godunovIter`. -/
theorem godunovIter_def (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    godunovIter APos ANeg dt dx v₀ n = (godunovStep APos ANeg dt dx)^[n] v₀ := by rfl

@[simp, grind =]
theorem godunovIter_zero (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) :
    godunovIter APos ANeg dt dx v₀ 0 = v₀ := by rfl

/-- One-step recurrence for `godunovIter` at step $n + 1$. -/
theorem godunovIter_succ (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    godunovIter APos ANeg dt dx v₀ (n + 1) =
      godunovStep APos ANeg dt dx (godunovIter APos ANeg dt dx v₀ n) :=
  Function.iterate_succ_apply' (godunovStep APos ANeg dt dx) n v₀

/-- Pointwise evaluation of `godunovIter` at step $n + 1$. -/
theorem godunovIter_succ_apply (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) (n : ℕ) (j : ℤ) :
    godunovIter APos ANeg dt dx v₀ (n + 1) j =
      godunovStep APos ANeg dt dx (godunovIter APos ANeg dt dx v₀ n) j := by
  rw [godunovIter_succ]

/-- Any cell $j$ whose three-point stencil $v_{j-1} = v_j = v_{j+1}$ is locally constant is a
fixed point of `godunovStep`. -/
theorem godunovStep_eq_of_const_stencil
    (APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (dt dx : ℝ) {v : ℤ → Fin 2 → ℝ} {j : ℤ}
    (hleft : v (j - 1) = v j) (hright : v (j + 1) = v j) :
    godunovStep APos ANeg dt dx v j = v j := by
  simp [godunovStep_def, hleft, hright]

private lemma sum_Icc_wave_fluctuations {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {v : ℤ → Fin 2 → ℝ}
    (hrh : ∀ j : ℤ,
      (APos (v j) (v (j + 1)) + ANeg (v j) (v (j + 1))) *ᵥ (v (j + 1) - v j) =
        F (v (j + 1)) - F (v j))
    (a : ℤ) :
    ∀ k : ℕ,
      (∑ j ∈ Finset.Icc a (a + k),
        (ANeg (v j) (v (j + 1)) *ᵥ (v (j + 1) - v j) +
          APos (v (j - 1)) (v j) *ᵥ (v j - v (j - 1)))) =
      APos (v (a - 1)) (v a) *ᵥ (v a - v (a - 1)) + (F (v (a + k)) - F (v a)) +
        ANeg (v (a + k)) (v (a + k + 1)) *ᵥ (v (a + k + 1) - v (a + k))
  | 0 => by
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, sub_self]
    abel
  | k + 1 => by
    have hsplit : Finset.Icc a (a + ↑(k + 1)) =
        insert (a + ↑(k + 1)) (Finset.Icc a (a + k)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : a + ↑(k + 1) ∉ Finset.Icc a (a + k) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hsplit, Finset.sum_insert hnotmem, sum_Icc_wave_fluctuations hrh a k]
    have hprev : a + ↑(k + 1) - 1 = a + (k : ℤ) := by push_cast; ring
    have hnext : a + (k : ℤ) + 1 = a + ↑(k + 1) := by push_cast; ring
    rw [hprev, ← hnext]
    have hstep := hrh (a + k)
    rw [Matrix.add_mulVec] at hstep
    calc ANeg (v (a + k + 1)) (v (a + k + 1 + 1)) *ᵥ (v (a + k + 1 + 1) - v (a + k + 1)) +
          APos (v (a + k)) (v (a + k + 1)) *ᵥ (v (a + k + 1) - v (a + k)) +
          (APos (v (a - 1)) (v a) *ᵥ (v a - v (a - 1)) + (F (v (a + k)) - F (v a)) +
            ANeg (v (a + k)) (v (a + k + 1)) *ᵥ (v (a + k + 1) - v (a + k)))
        = APos (v (a - 1)) (v a) *ᵥ (v a - v (a - 1)) + (F (v (a + k)) - F (v a)) +
            (APos (v (a + k)) (v (a + k + 1)) *ᵥ (v (a + k + 1) - v (a + k)) +
              ANeg (v (a + k)) (v (a + k + 1)) *ᵥ (v (a + k + 1) - v (a + k))) +
            ANeg (v (a + k + 1)) (v (a + k + 1 + 1)) *ᵥ (v (a + k + 1 + 1) - v (a + k + 1)) := by
          abel
      _ = APos (v (a - 1)) (v a) *ᵥ (v a - v (a - 1)) + (F (v (a + k + 1)) - F (v a)) +
            ANeg (v (a + k + 1)) (v (a + k + 1 + 1)) *ᵥ (v (a + k + 1 + 1) - v (a + k + 1)) := by
          rw [hstep]; abel

/-- Discrete finite-volume conservation law for `godunovStep`: on any finite cell interval
$[a, b]$ ($a \le b$) with flat outer boundary interfaces $v_{a-1} = v_a$ and $v_{b+1} = v_b$,
whenever $(A^+_{j+1/2} + A^-_{j+1/2})(v_{j+1} - v_j) = F(v_{j+1}) - F(v_j)$ holds along the
profile, total cell sum changes by exact net boundary flux $-\frac{\Delta t}{\Delta x}(F(v_b) -
F(v_a))$. -/
theorem sum_Icc_godunovStep_eq {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {APos ANeg : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (dt dx : ℝ) {v : ℤ → Fin 2 → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hrh : ∀ j : ℤ,
      (APos (v j) (v (j + 1)) + ANeg (v j) (v (j + 1))) *ᵥ (v (j + 1) - v j) =
        F (v (j + 1)) - F (v j))
    (hleft : v (a - 1) = v a) (hright : v (b + 1) = v b) :
    (∑ j ∈ Finset.Icc a b, godunovStep APos ANeg dt dx v j) =
      (∑ j ∈ Finset.Icc a b, v j) - (dt / dx) • (F (v b) - F (v a)) := by
  set k : ℕ := (b - a).toNat
  have hbk : b = a + (k : ℤ) := by omega
  rw [hbk]
  simp only [godunovStep_def, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_Icc_wave_fluctuations hrh a k, ← hbk]
  simp only [hleft, hright, sub_self, Matrix.mulVec_zero, zero_add, add_zero]

/-! ### 2. Augmented Two-Flux System and Explicit Roe Matrix for the Rational Model -/

/-- Augmented $2 \times 2$ conservation-law flux
$F(u, h) = \bigl(h f_r(u) + (1 - h) f_l(u),\, 0\bigr)$ lifting a scalar two-flux law to a
translation-invariant first-order system with stationary auxiliary component $h_t = 0$. -/
def augmentedTwoFlux (fₗ fᵣ : ℝ → ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 1 * fᵣ (v 0) + (1 - v 1) * fₗ (v 0), 0]

/-- Unfolding identity for `augmentedTwoFlux`. -/
theorem augmentedTwoFlux_def (fₗ fᵣ : ℝ → ℝ) (v : Fin 2 → ℝ) :
    augmentedTwoFlux fₗ fᵣ v = ![v 1 * fᵣ (v 0) + (1 - v 1) * fₗ (v 0), 0] := by rfl

@[simp, grind =]
theorem augmentedTwoFlux_zero (fₗ fᵣ : ℝ → ℝ) (v : Fin 2 → ℝ) :
    augmentedTwoFlux fₗ fᵣ v 0 = v 1 * fᵣ (v 0) + (1 - v 1) * fₗ (v 0) := by rfl

@[simp, grind =]
theorem augmentedTwoFlux_one (fₗ fᵣ : ℝ → ℝ) (v : Fin 2 → ℝ) :
    augmentedTwoFlux fₗ fᵣ v 1 = 0 := by rfl

/-- When the second component equals the Heaviside step $H(x)$, the first component of
`augmentedTwoFlux` coincides with `twoFlux fₗ fᵣ x (v 0)`. -/
theorem augmentedTwoFlux_zero_of_heavisideStep {fₗ fᵣ : ℝ → ℝ} {v : Fin 2 → ℝ} {x : ℝ}
    (hv : v 1 = ConservationLaw.heavisideStep 0 1 x) :
    augmentedTwoFlux fₗ fᵣ v 0 = twoFlux fₗ fᵣ x (v 0) := by
  rw [augmentedTwoFlux_zero, hv, twoFlux_def]

/-- On $h = 0$, `augmentedTwoFlux` evaluates to $(f_l(u), 0)$. -/
theorem augmentedTwoFlux_of_snd_zero {fₗ fᵣ : ℝ → ℝ} {v : Fin 2 → ℝ} (hv : v 1 = 0) :
    augmentedTwoFlux fₗ fᵣ v = ![fₗ (v 0), 0] := by
  ext i; fin_cases i <;> simp [hv]

/-- On $h = 1$, `augmentedTwoFlux` evaluates to $(f_r(u), 0)$. -/
theorem augmentedTwoFlux_of_snd_one {fₗ fᵣ : ℝ → ℝ} {v : Fin 2 → ℝ} (hv : v 1 = 1) :
    augmentedTwoFlux fₗ fᵣ v = ![fᵣ (v 0), 0] := by
  ext i; fin_cases i <;> simp [hv]

/-- Augmented rational two-flux vector field
$F(u, h) = \bigl(h f_r(u) + (1 - h) f_l(u),\, 0\bigr)$ for the symmetric rational flux pair
$f_l(u) = \frac{1 + 2 u^2}{1 + u^2}$ and $f_r(u) = -\frac{1 + 2 u^2}{1 + u^2}$. -/
def roeRationalFlux : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  augmentedTwoFlux (fun u ↦ (1 + 2 * u ^ 2) / (1 + u ^ 2))
    (fun u ↦ -(1 + 2 * u ^ 2) / (1 + u ^ 2))

/-- Unfolding identity for `roeRationalFlux`. -/
theorem roeRationalFlux_def :
    roeRationalFlux =
      augmentedTwoFlux (fun u ↦ (1 + 2 * u ^ 2) / (1 + u ^ 2))
        (fun u ↦ -(1 + 2 * u ^ 2) / (1 + u ^ 2)) := by rfl

/-- Factored form $(1 - 2 h)\frac{1 + 2 u^2}{1 + u^2}$ of the first component of
`roeRationalFlux`. -/
theorem roeRationalFlux_zero (v : Fin 2 → ℝ) :
    roeRationalFlux v 0 = (1 - 2 * v 1) * ((1 + 2 * v 0 ^ 2) / (1 + v 0 ^ 2)) := by
  simp only [roeRationalFlux, augmentedTwoFlux_zero]
  ring

@[simp, grind =]
theorem roeRationalFlux_one (v : Fin 2 → ℝ) : roeRationalFlux v 1 = 0 := by rfl

/-- Evaluation of `roeRationalFlux` on the left interface state $(1, 0)$. -/
theorem roeRationalFlux_left_unit : roeRationalFlux ![1, 0] = ![3 / 2, 0] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, roeRationalFlux_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rfl

/-- Evaluation of `roeRationalFlux` on the right interface state $(1, 1)$. -/
theorem roeRationalFlux_right_unit : roeRationalFlux ![1, 1] = ![-3 / 2, 0] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, roeRationalFlux_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rfl

/-- Interface flux jump $F(1, 1) - F(1, 0) = (-3, 0)$ for `roeRationalFlux`. -/
theorem roeRationalFlux_interface_jump :
    roeRationalFlux ![1, 1] - roeRationalFlux ![1, 0] = ![-3, 0] := by
  rw [roeRationalFlux_right_unit, roeRationalFlux_left_unit]
  ext i; fin_cases i <;> norm_num

/-- Rankine--Hugoniot scalar flux deficit $\kappa = f_l(1) - f_r(1) = 3$ for the rational flux
pair at $u_0 = u_1 = 1$. -/
theorem rhDeficit_roeRational_unit :
    rhDeficit (fun u : ℝ ↦ (1 + 2 * u ^ 2) / (1 + u ^ 2))
      (fun u : ℝ ↦ -(1 + 2 * u ^ 2) / (1 + u ^ 2)) 1 1 = 3 := by
  rw [rhDeficit_def]
  norm_num

/-- First-row diagonal Roe entry
$$\gamma(v_L, v_R) = \frac{(1 - 2 h_L)(u_L + u_R)}{(1 + u_L^2)(1 + u_R^2)}$$
for `roeRationalFlux`. -/
def roeGamma (vL vR : Fin 2 → ℝ) : ℝ :=
  (1 - 2 * vL 1) * (vL 0 + vR 0) / ((1 + vL 0 ^ 2) * (1 + vR 0 ^ 2))

/-- Unfolding identity for `roeGamma`. -/
theorem roeGamma_def (vL vR : Fin 2 → ℝ) :
    roeGamma vL vR = (1 - 2 * vL 1) * (vL 0 + vR 0) / ((1 + vL 0 ^ 2) * (1 + vR 0 ^ 2)) := by rfl

/-- Off-diagonal Roe entry
$$\rho(v_R) = \frac{-2(1 + 2 u_R^2)}{1 + u_R^2}$$
for `roeRationalFlux`. -/
def roeRho (vR : Fin 2 → ℝ) : ℝ :=
  -2 * (1 + 2 * vR 0 ^ 2) / (1 + vR 0 ^ 2)

/-- Unfolding identity for `roeRho`. -/
theorem roeRho_def (vR : Fin 2 → ℝ) :
    roeRho vR = -2 * (1 + 2 * vR 0 ^ 2) / (1 + vR 0 ^ 2) := by rfl

/-- Strict negativity $\rho(v_R) \le -2 < 0$ for every right state $v_R \in \mathbb{R}^2$. -/
theorem roeRho_le_neg_two (vR : Fin 2 → ℝ) : roeRho vR ≤ -2 := by
  rw [roeRho_def, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (vR 0)]

/-- Strict negativity $\rho(v_R) < 0$ for every right state $v_R \in \mathbb{R}^2$. -/
theorem roeRho_lt_zero (vR : Fin 2 → ℝ) : roeRho vR < 0 :=
  (roeRho_le_neg_two vR).trans_lt (by norm_num)

/-- Characterization of nonvanishing wave speed $\gamma(v_L, v_R) \neq 0$. -/
theorem roeGamma_ne_zero_iff {vL vR : Fin 2 → ℝ} :
    roeGamma vL vR ≠ 0 ↔ vL 1 ≠ 1 / 2 ∧ vL 0 + vR 0 ≠ 0 := by
  have hden : (1 + vL 0 ^ 2) * (1 + vR 0 ^ 2) ≠ 0 := by positivity
  rw [roeGamma_def, div_ne_zero_iff, and_iff_left hden, mul_ne_zero_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h heq; apply h; linarith
  · intro h heq; apply h; linarith

/-- Strict positivity of `roeGamma vL vR` on the left Heaviside branch $h_L = 0$ whenever
$u_L + u_R > 0$. -/
theorem roeGamma_pos_of_snd_zero {vL vR : Fin 2 → ℝ} (hh : vL 1 = 0)
    (hsum : 0 < vL 0 + vR 0) : 0 < roeGamma vL vR := by
  rw [roeGamma_def, hh]
  exact div_pos (by linarith) (by positivity)

/-- Strict negativity of `roeGamma vL vR` on the right Heaviside branch $h_L = 1$ whenever
$u_L + u_R > 0$. -/
theorem roeGamma_neg_of_snd_one {vL vR : Fin 2 → ℝ} (hh : vL 1 = 1)
    (hsum : 0 < vL 0 + vR 0) : roeGamma vL vR < 0 := by
  rw [roeGamma_def, hh]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Roe linearization matrix
$$\widehat{A}(v_L, v_R) = \begin{pmatrix} \gamma(v_L, v_R) & \rho(v_R) \\ 0 & 0 \end{pmatrix}$$
for the augmented rational two-flux system. -/
def roeMatrix (vL vR : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => roeGamma vL vR
    | 0, 1 => roeRho vR
    | _, _ => 0

/-- Unfolding identity for `roeMatrix`. -/
theorem roeMatrix_def (vL vR : Fin 2 → ℝ) :
    roeMatrix vL vR =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => roeGamma vL vR
        | 0, 1 => roeRho vR
        | _, _ => 0 := by rfl

@[simp, grind =]
theorem roeMatrix_zero_zero (vL vR : Fin 2 → ℝ) : roeMatrix vL vR 0 0 = roeGamma vL vR := by rfl

@[simp, grind =]
theorem roeMatrix_zero_one (vL vR : Fin 2 → ℝ) : roeMatrix vL vR 0 1 = roeRho vR := by rfl

@[simp, grind =]
theorem roeMatrix_one_zero (vL vR : Fin 2 → ℝ) : roeMatrix vL vR 1 0 = 0 := by rfl

@[simp, grind =]
theorem roeMatrix_one_one (vL vR : Fin 2 → ℝ) : roeMatrix vL vR 1 1 = 0 := by rfl

/-- Admissible state-pair set $\{(v_L, v_R) \mid h_L \neq \frac{1}{2} \text{ and }
u_L + u_R \neq 0\}$ on which `roeMatrix` has distinct real eigenvalues. -/
def roeAdmissibleSet : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.1 1 ≠ 1 / 2 ∧ p.1 0 + p.2 0 ≠ 0}

/-- Unfolding identity for `roeAdmissibleSet`. -/
theorem roeAdmissibleSet_def :
    roeAdmissibleSet =
      {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.1 1 ≠ 1 / 2 ∧ p.1 0 + p.2 0 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_roeAdmissibleSet {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    p ∈ roeAdmissibleSet ↔ p.1 1 ≠ 1 / 2 ∧ p.1 0 + p.2 0 ≠ 0 := Iff.rfl

/-- Exact Roe Rankine--Hugoniot jump identity
$\widehat{A}(v_L, v_R)(v_R - v_L) = F(v_R) - F(v_L)$ for all $v_L, v_R \in \mathbb{R}^2$. -/
theorem roeMatrix_mulVec_sub (vL vR : Fin 2 → ℝ) :
    roeMatrix vL vR *ᵥ (vR - vL) = roeRationalFlux vR - roeRationalFlux vL := by
  have hL : 1 + vL 0 ^ 2 ≠ 0 := by positivity
  have hR : 1 + vR 0 ^ 2 ≠ 0 := by positivity
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, roeMatrix_zero_zero,
      roeMatrix_zero_one, Pi.sub_apply, roeRationalFlux_zero, roeGamma_def, roeRho_def]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Right eigenvector matrix
$$R(\gamma, \rho) = \begin{pmatrix} 1 & -\rho / \gamma \\ 0 & 1 \end{pmatrix}$$
for $\widehat{A}(v_L, v_R)$ when $\gamma \neq 0$. -/
def roeEigenvectors (γ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -ρ / γ
    | 1, 1 => 1
    | _, _ => 0

/-- Unfolding identity for `roeEigenvectors`. -/
theorem roeEigenvectors_def (γ ρ : ℝ) :
    roeEigenvectors γ ρ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => -ρ / γ
        | 1, 1 => 1
        | _, _ => 0 := by rfl

/-- Explicit inverse matrix
$$R^{-1}(\gamma, \rho) = \begin{pmatrix} 1 & \rho / \gamma \\ 0 & 1 \end{pmatrix}$$
for `roeEigenvectors`. -/
def roeEigenvectorsInv (γ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => ρ / γ
    | 1, 1 => 1
    | _, _ => 0

/-- Unfolding identity for `roeEigenvectorsInv`. -/
theorem roeEigenvectorsInv_def (γ ρ : ℝ) :
    roeEigenvectorsInv γ ρ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => ρ / γ
        | 1, 1 => 1
        | _, _ => 0 := by rfl

/-- Right-inverse identity $R(\gamma, \rho) R^{-1}(\gamma, \rho) = I$. -/
theorem roeEigenvectors_mul_inv (γ ρ : ℝ) :
    roeEigenvectors γ ρ * roeEigenvectorsInv γ ρ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [roeEigenvectors_def, roeEigenvectorsInv_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Left-inverse identity $R^{-1}(\gamma, \rho) R(\gamma, \rho) = I$. -/
theorem roeEigenvectorsInv_mul (γ ρ : ℝ) :
    roeEigenvectorsInv γ ρ * roeEigenvectors γ ρ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [roeEigenvectors_def, roeEigenvectorsInv_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Unit determinant $\det R(\gamma, \rho) = 1$. -/
@[simp, grind =]
theorem det_roeEigenvectors (γ ρ : ℝ) : (roeEigenvectors γ ρ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [roeEigenvectors_def]

/-- Identification of Mathlib's nonsingular inverse `(roeEigenvectors γ ρ)⁻¹` with
`roeEigenvectorsInv γ ρ`. -/
theorem roeEigenvectors_inv_eq (γ ρ : ℝ) :
    (roeEigenvectors γ ρ)⁻¹ = roeEigenvectorsInv γ ρ :=
  Matrix.inv_eq_right_inv (roeEigenvectors_mul_inv γ ρ)

/-- Explicit matrix formula for $R(\gamma, \rho) \,\mathrm{diag}(a, 0)\, R^{-1}(\gamma, \rho)$. -/
theorem roeEigenvectors_mul_diag2_zero_mul_inv (γ ρ a : ℝ) :
    roeEigenvectors γ ρ * diag2 a 0 * roeEigenvectorsInv γ ρ =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => a
        | 0, 1 => a * (ρ / γ)
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [roeEigenvectors_def, roeEigenvectorsInv_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Spectral diagonalization $R \,\mathrm{diag}(\gamma, 0)\, R^{-1} = \widehat{A}(v_L, v_R)$
whenever $\gamma(v_L, v_R) \neq 0$. -/
theorem roeEigenvectors_diag2_mul_inv_eq_roeMatrix {vL vR : Fin 2 → ℝ}
    (hγ : roeGamma vL vR ≠ 0) :
    roeEigenvectors (roeGamma vL vR) (roeRho vR) * diag2 (roeGamma vL vR) 0 *
        roeEigenvectorsInv (roeGamma vL vR) (roeRho vR) =
      roeMatrix vL vR := by
  rw [roeEigenvectors_mul_diag2_zero_mul_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ hγ]

/-- First eigenpair $\widehat{A}(v_L, v_R) (1, 0)^T = \gamma(v_L, v_R) (1, 0)^T$. -/
theorem roeMatrix_mulVec_fst_eigenvector (vL vR : Fin 2 → ℝ) :
    roeMatrix vL vR *ᵥ ![1, 0] = roeGamma vL vR • ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second eigenpair $\widehat{A}(v_L, v_R) (-\rho / \gamma, 1)^T = 0$ whenever
$\gamma(v_L, v_R) \neq 0$. -/
theorem roeMatrix_mulVec_snd_eigenvector {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR ≠ 0) :
    roeMatrix vL vR *ᵥ ![-roeRho vR / roeGamma vL vR, 1] =
      (0 : ℝ) • ![-roeRho vR / roeGamma vL vR, 1] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, roeMatrix_zero_zero,
      roeMatrix_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Pi.smul_apply,
      zero_smul]
    rw [mul_div_cancel₀ _ hγ, neg_add_cancel]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Sharp hyperbolicity characterization: `roeMatrix vL vR` admits two distinct real eigenvalues if
and only if `(vL, vR) ∈ roeAdmissibleSet`. -/
theorem roeMatrix_exists_distinct_eigenvalues_iff {vL vR : Fin 2 → ℝ} :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧
      (∃ r₁ : Fin 2 → ℝ, r₁ ≠ 0 ∧ roeMatrix vL vR *ᵥ r₁ = μ₁ • r₁) ∧
      (∃ r₂ : Fin 2 → ℝ, r₂ ≠ 0 ∧ roeMatrix vL vR *ᵥ r₂ = μ₂ • r₂)) ↔
    (vL, vR) ∈ roeAdmissibleSet := by
  rw [mem_roeAdmissibleSet, ← roeGamma_ne_zero_iff]
  constructor
  · rintro ⟨μ₁, μ₂, hne, ⟨r₁, hr₁, he₁⟩, ⟨r₂, hr₂, he₂⟩⟩ hγ
    have heig_zero : ∀ μ : ℝ, ∀ r : Fin 2 → ℝ, r ≠ 0 → roeMatrix vL vR *ᵥ r = μ • r → μ = 0 := by
      intro μ r hr he
      have h1 := congr_fun he 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, roeMatrix_one_zero,
        roeMatrix_one_one, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at h1
      rcases mul_eq_zero.mp h1.symm with hμ0 | hr10
      · exact hμ0
      · have h0 := congr_fun he 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, roeMatrix_zero_zero, hγ,
          roeMatrix_zero_one, hr10, zero_mul, mul_zero, add_zero, Pi.smul_apply,
          smul_eq_mul] at h0
        rcases mul_eq_zero.mp h0.symm with hμ0 | hr00
        · exact hμ0
        · exfalso; apply hr; ext i; fin_cases i <;> assumption
    exact hne ((heig_zero μ₁ r₁ hr₁ he₁).trans (heig_zero μ₂ r₂ hr₂ he₂).symm)
  · intro hγ
    refine ⟨roeGamma vL vR, 0, hγ, ⟨![1, 0], ?_, roeMatrix_mulVec_fst_eigenvector vL vR⟩,
      ⟨![-roeRho vR / roeGamma vL vR, 1], ?_, roeMatrix_mulVec_snd_eigenvector hγ⟩⟩
    · intro h0; have := congr_fun h0 0; norm_num at this
    · intro h0; have := congr_fun h0 1; norm_num at this

/-- Joint continuity of `(vL, vR) ↦ roeMatrix vL vR` on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem continuous_roeMatrix :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ roeMatrix p.1 p.2 := by
  refine continuous_matrix fun i j ↦ ?_
  have huL : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0 :=
    (continuous_apply 0).comp continuous_fst
  have hhL : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 :=
    (continuous_apply 1).comp continuous_fst
  have huR : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, roeMatrix_zero_zero, roeGamma_def]
    exact (((continuous_const.sub (continuous_const.mul hhL)).mul (huL.add huR)).div
      ((continuous_const.add (huL.pow 2)).mul (continuous_const.add (huR.pow 2)))
      fun p ↦ by positivity)
  · simp only [Fin.zero_eta, Fin.mk_one, roeMatrix_zero_one, roeRho_def]
    exact ((continuous_const.mul (continuous_const.add (continuous_const.mul (huR.pow 2)))).div
      (continuous_const.add (huR.pow 2)) fun p ↦ by positivity)
  · exact continuous_const
  · exact continuous_const

/-- Exact identification of the Jacobian matrix of `roeRationalFlux` at $\bar{v}$ with the diagonal
evaluation `roeMatrix vBar vBar`, together with Fréchet differentiability at $\bar{v}$. -/
theorem differentiableAt_and_toMatrix_fderiv_roeRationalFlux (vBar : Fin 2 → ℝ) :
    DifferentiableAt ℝ roeRationalFlux vBar ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (fderiv ℝ roeRationalFlux vBar).toLinearMap = roeMatrix vBar vBar :=
  hasFDerivAt_of_mulVec_sub_tendsto roeMatrix_mulVec_sub
    (continuous_roeMatrix.tendsto (vBar, vBar))

/-- Complete verification of all three Roe linearization axioms for `roeMatrix` and
`roeRationalFlux` on `roeAdmissibleSet`. -/
theorem isRoeLinearization_roeMatrix :
    IsRoeLinearization roeRationalFlux roeMatrix roeAdmissibleSet := by
  refine ⟨roeMatrix_mulVec_sub,
    fun p hp ↦ roeMatrix_exists_distinct_eigenvalues_iff.mpr hp,
    fun vBar ↦ ?_⟩
  rw [(differentiableAt_and_toMatrix_fderiv_roeRationalFlux vBar).2]
  exact continuous_roeMatrix.tendsto (vBar, vBar)

/-- Positive-wave Roe projection matrix $\widehat{A}^+(v_L, v_R) = R \,\mathrm{diag}(\gamma^+, 0)\,
R^{-1}$ for the augmented rational two-flux system. -/
def roeMatrixPos (vL vR : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  splitMatrixPos (roeEigenvectors (roeGamma vL vR) (roeRho vR))
    (roeEigenvectorsInv (roeGamma vL vR) (roeRho vR)) (roeGamma vL vR) 0

/-- Unfolding identity for `roeMatrixPos`. -/
theorem roeMatrixPos_def (vL vR : Fin 2 → ℝ) :
    roeMatrixPos vL vR =
      splitMatrixPos (roeEigenvectors (roeGamma vL vR) (roeRho vR))
        (roeEigenvectorsInv (roeGamma vL vR) (roeRho vR)) (roeGamma vL vR) 0 := by rfl

/-- Negative-wave Roe projection matrix $\widehat{A}^-(v_L, v_R) = R \,\mathrm{diag}(\gamma^-, 0)\,
R^{-1}$ for the augmented rational two-flux system. -/
def roeMatrixNeg (vL vR : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  splitMatrixNeg (roeEigenvectors (roeGamma vL vR) (roeRho vR))
    (roeEigenvectorsInv (roeGamma vL vR) (roeRho vR)) (roeGamma vL vR) 0

/-- Unfolding identity for `roeMatrixNeg`. -/
theorem roeMatrixNeg_def (vL vR : Fin 2 → ℝ) :
    roeMatrixNeg vL vR =
      splitMatrixNeg (roeEigenvectors (roeGamma vL vR) (roeRho vR))
        (roeEigenvectorsInv (roeGamma vL vR) (roeRho vR)) (roeGamma vL vR) 0 := by rfl

/-- When $\gamma(v_L, v_R) > 0$, `roeMatrixPos vL vR` equals `roeMatrix vL vR`. -/
theorem roeMatrixPos_of_roeGamma_pos {vL vR : Fin 2 → ℝ} (hγ : 0 < roeGamma vL vR) :
    roeMatrixPos vL vR = roeMatrix vL vR := by
  rw [roeMatrixPos_def, splitMatrixPos_def, posPart_of_nonneg hγ.le, posPart_zero]
  exact roeEigenvectors_diag2_mul_inv_eq_roeMatrix hγ.ne'

/-- When $\gamma(v_L, v_R) \le 0$, `roeMatrixPos vL vR` vanishes identically. -/
theorem roeMatrixPos_of_roeGamma_nonpos {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR ≤ 0) :
    roeMatrixPos vL vR = 0 := by
  rw [roeMatrixPos_def, splitMatrixPos_def, posPart_of_nonpos hγ, posPart_zero, diag2_zero,
    Matrix.mul_zero, Matrix.zero_mul]

/-- When $\gamma(v_L, v_R) = 0$, `roeMatrixPos vL vR` evaluates to `0`. -/
theorem roeMatrixPos_of_roeGamma_zero {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR = 0) :
    roeMatrixPos vL vR = 0 :=
  roeMatrixPos_of_roeGamma_nonpos hγ.le

/-- When $\gamma(v_L, v_R) < 0$, `roeMatrixNeg vL vR` equals `roeMatrix vL vR`. -/
theorem roeMatrixNeg_of_roeGamma_neg {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR < 0) :
    roeMatrixNeg vL vR = roeMatrix vL vR := by
  rw [roeMatrixNeg_def, splitMatrixNeg_def, negPart_of_nonpos hγ.le, negPart_zero]
  exact roeEigenvectors_diag2_mul_inv_eq_roeMatrix hγ.ne

/-- When $0 \le \gamma(v_L, v_R)$, `roeMatrixNeg vL vR` vanishes identically. -/
theorem roeMatrixNeg_of_roeGamma_nonneg {vL vR : Fin 2 → ℝ} (hγ : 0 ≤ roeGamma vL vR) :
    roeMatrixNeg vL vR = 0 := by
  rw [roeMatrixNeg_def, splitMatrixNeg_def, negPart_of_nonneg hγ, negPart_zero, diag2_zero,
    Matrix.mul_zero, Matrix.zero_mul]

/-- When $\gamma(v_L, v_R) = 0$, `roeMatrixNeg vL vR` evaluates to `0`. -/
theorem roeMatrixNeg_of_roeGamma_zero {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR = 0) :
    roeMatrixNeg vL vR = 0 :=
  roeMatrixNeg_of_roeGamma_nonneg hγ.ge

/-- Whenever $\gamma(v_L, v_R) \neq 0$, the positive and negative Roe wave matrices sum to
`roeMatrix vL vR`. -/
theorem roeMatrixPos_add_roeMatrixNeg {vL vR : Fin 2 → ℝ} (hγ : roeGamma vL vR ≠ 0) :
    roeMatrixPos vL vR + roeMatrixNeg vL vR = roeMatrix vL vR := by
  rw [roeMatrixPos_def, roeMatrixNeg_def, splitMatrixPos_add_splitMatrixNeg]
  exact roeEigenvectors_diag2_mul_inv_eq_roeMatrix hγ

@[simp, grind =]
theorem roeMatrixPos_one_apply (vL vR : Fin 2 → ℝ) (j : Fin 2) : roeMatrixPos vL vR 1 j = 0 := by
  rw [roeMatrixPos_def, splitMatrixPos_def, posPart_zero,
    roeEigenvectors_mul_diag2_zero_mul_inv]
  fin_cases j <;> rfl

@[simp, grind =]
theorem roeMatrixNeg_one_apply (vL vR : Fin 2 → ℝ) (j : Fin 2) : roeMatrixNeg vL vR 1 j = 0 := by
  rw [roeMatrixNeg_def, splitMatrixNeg_def, negPart_zero,
    roeEigenvectors_mul_diag2_zero_mul_inv]
  fin_cases j <;> rfl

/-! ### 3. Closed-Form Godunov--Roe Evolution and Discrete Delta-Shock Verification -/

/-- Discrete Riemann initial grid $v_j^0 = (1, \mathbf{1}_{j \ge 0})$ sampling $u(x, 0) = 1$ and
$h(x, 0) = H(x)$ at $x_j = j \Delta x$. -/
def roeInitialGrid (j : ℤ) : Fin 2 → ℝ :=
  ![1, if j < 0 then 0 else 1]

/-- Unfolding identity for `roeInitialGrid`. -/
theorem roeInitialGrid_def (j : ℤ) :
    roeInitialGrid j = ![1, if j < 0 then 0 else 1] := by rfl

@[simp, grind =]
theorem roeInitialGrid_fst (j : ℤ) : roeInitialGrid j 0 = 1 := by rfl

@[simp, grind =]
theorem roeInitialGrid_snd (j : ℤ) : roeInitialGrid j 1 = if j < 0 then 0 else 1 := by rfl

/-- Evaluation of `roeInitialGrid` on negative grid indices $j < 0$. -/
theorem roeInitialGrid_of_lt {j : ℤ} (hj : j < 0) : roeInitialGrid j = ![1, 0] := by
  rw [roeInitialGrid_def, ite_eq_left hj]

/-- Evaluation of `roeInitialGrid` on nonnegative grid indices $0 \le j$. -/
theorem roeInitialGrid_of_ge {j : ℤ} (hj : 0 ≤ j) : roeInitialGrid j = ![1, 1] := by
  rw [roeInitialGrid_def, ite_eq_right (not_lt.mpr hj)]

/-- Sampling `systemRiemannInitial ![1, 0] ![1, 1]` at $x_j = j \Delta x$ ($\Delta x > 0$) yields
`roeInitialGrid j`. -/
theorem systemRiemannInitial_grid_eq_roeInitialGrid {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    systemRiemannInitial ![1, 0] ![1, 1] ((j : ℝ) * dx) = roeInitialGrid j := by
  by_cases hj : j < 0
  · have hx : (j : ℝ) * dx < 0 := mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hj) hdx
    rw [systemRiemannInitial_of_lt hx, roeInitialGrid_of_lt hj]
  · have hge : 0 ≤ j := not_lt.mp hj
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
    have hx : 0 ≤ (j : ℝ) * dx := mul_nonneg hj_nonneg hdx.le
    rw [systemRiemannInitial_of_ge hx, roeInitialGrid_of_ge hge]

/-- Single-step stationarity of the auxiliary second component under `godunovStep` for
`roeMatrixPos` and `roeMatrixNeg` on any grid profile $v$. -/
theorem godunovStep_roe_snd (dt dx : ℝ) (v : ℤ → Fin 2 → ℝ) (j : ℤ) :
    godunovStep roeMatrixPos roeMatrixNeg dt dx v j 1 = v j 1 := by
  simp [godunovStep_def, Matrix.mulVec, dotProduct]

/-- All-time stationarity of the discrete Heaviside component: for any initial profile $v_0$, time
step $\Delta t$, mesh width $\Delta x$, step count $n \in \mathbb{N}$, and cell index
$j \in \mathbb{Z}$, the second component of `godunovIter` equals $v_0(j)_2$. -/
theorem godunovIter_roe_snd (dt dx : ℝ) (v₀ : ℤ → Fin 2 → ℝ) (n : ℕ) (j : ℤ) :
    godunovIter roeMatrixPos roeMatrixNeg dt dx v₀ n j 1 = v₀ j 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [godunovIter_succ_apply, godunovStep_roe_snd, ih]

/-- Stationarity of the discrete Heaviside component starting from `roeInitialGrid`. -/
theorem godunovIter_roeInitialGrid_snd (dt dx : ℝ) (n : ℕ) (j : ℤ) :
    godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j 1 =
      if j < 0 then 0 else 1 :=
  godunovIter_roe_snd dt dx roeInitialGrid n j

private def roeSpikeProfile (dt dx : ℝ) (n : ℕ) (j : ℤ) : Fin 2 → ℝ :=
  if j = 0 then ![1 + 3 * (n : ℝ) * dt / dx, 1] else ![1, if j < 0 then 0 else 1]

private lemma roeSpikeProfile_fst_ge_one {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    (j : ℤ) : 1 ≤ roeSpikeProfile dt dx n j 0 := by
  by_cases hj : j = 0
  · simp only [roeSpikeProfile, hj, ite_true, Matrix.cons_val_zero]
    have hnonneg : 0 ≤ 3 * (n : ℝ) * dt / dx := by positivity
    linarith
  · simp [roeSpikeProfile, hj]

private lemma roeSpikeProfile_snd_eq (dt dx : ℝ) (n : ℕ) (j : ℤ) :
    roeSpikeProfile dt dx n j 1 = if j < 0 then 0 else 1 := by
  by_cases hj : j = 0
  · subst hj; simp [roeSpikeProfile]
  · simp [roeSpikeProfile, hj]

private lemma roeGamma_roeSpikeProfile_pos {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    {k : ℤ} (hk : k < 0) :
    0 < roeGamma (roeSpikeProfile dt dx n k) (roeSpikeProfile dt dx n (k + 1)) := by
  refine roeGamma_pos_of_snd_zero ?_ ?_
  · rw [roeSpikeProfile_snd_eq, ite_eq_left hk]
  · linarith [roeSpikeProfile_fst_ge_one hdt hdx n k,
      roeSpikeProfile_fst_ge_one hdt hdx n (k + 1)]

private lemma roeGamma_roeSpikeProfile_neg {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    {k : ℤ} (hk : 0 ≤ k) :
    roeGamma (roeSpikeProfile dt dx n k) (roeSpikeProfile dt dx n (k + 1)) < 0 := by
  refine roeGamma_neg_of_snd_one ?_ ?_
  · rw [roeSpikeProfile_snd_eq, ite_eq_right (not_lt.mpr hk)]
  · linarith [roeSpikeProfile_fst_ge_one hdt hdx n k,
      roeSpikeProfile_fst_ge_one hdt hdx n (k + 1)]

/-- Exact closed-form Godunov--Roe evolution of `roeInitialGrid` for all $\Delta t \ge 0$,
$\Delta x > 0$, $n \in \mathbb{N}$, and $j \in \mathbb{Z}$: every off-interface cell $j \neq 0$
stays equal to $(1, \mathbf{1}_{j \ge 0})$, while the origin cell $j = 0$ equals
$(1 + 3 n \Delta t / \Delta x,\, 1)$. -/
theorem godunovIter_roeInitialGrid_eq {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    (j : ℤ) :
    godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j =
      if j = 0 then ![1 + 3 * (n : ℝ) * dt / dx, 1] else ![1, if j < 0 then 0 else 1] := by
  suffices h : godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n =
      roeSpikeProfile dt dx n by
    exact congr_fun h j
  induction n with
  | zero =>
    ext k i
    by_cases hk : k = 0
    · subst hk
      fin_cases i <;> simp [roeSpikeProfile, roeInitialGrid]
    · simp [roeSpikeProfile, hk, roeInitialGrid_def]
  | succ n ih =>
    ext k i
    rw [godunovIter_succ_apply, ih]
    set w := roeSpikeProfile dt dx n
    by_cases hk0 : k = 0
    · subst hk0
      have hneg0 : roeMatrixNeg (w 0) (w 1) = roeMatrix (w 0) (w 1) :=
        roeMatrixNeg_of_roeGamma_neg (roeGamma_roeSpikeProfile_neg hdt hdx n le_rfl)
      have hposm1 : roeMatrixPos (w (-1)) (w 0) = roeMatrix (w (-1)) (w 0) :=
        roeMatrixPos_of_roeGamma_pos (roeGamma_roeSpikeProfile_pos hdt hdx n (by omega))
      have hw1 : w 1 = ![1, 1] := by simp [w, roeSpikeProfile]
      have hwm1 : w (-1) = ![1, 0] := by simp [w, roeSpikeProfile]
      have hjump : roeMatrixNeg (w 0) (w 1) *ᵥ (w 1 - w 0) +
          roeMatrixPos (w (-1)) (w 0) *ᵥ (w 0 - w (-1)) = ![-3, 0] := by
        rw [hneg0, hposm1, roeMatrix_mulVec_sub, roeMatrix_mulVec_sub]
        calc (roeRationalFlux (w 1) - roeRationalFlux (w 0)) +
              (roeRationalFlux (w 0) - roeRationalFlux (w (-1)))
            = roeRationalFlux (w 1) - roeRationalFlux (w (-1)) := by abel
          _ = ![-3, 0] := by rw [hw1, hwm1, roeRationalFlux_interface_jump]
      have hstep0 : godunovStep roeMatrixPos roeMatrixNeg dt dx w 0 =
          w 0 - (dt / dx) • ![-3, 0] := by
        simpa [godunovStep_def] using congr_arg (fun z ↦ w 0 - (dt / dx) • z) hjump
      rw [hstep0]
      fin_cases i
      · simp only [w, roeSpikeProfile, ite_true, Fin.zero_eta, Pi.sub_apply, Pi.smul_apply,
          Matrix.cons_val_zero, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      · simp [w, roeSpikeProfile]
    · have hstep_other : godunovStep roeMatrixPos roeMatrixNeg dt dx w k = w k := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · by_cases hkm1 : k = -1
          · subst hkm1
            have haneg : roeMatrixNeg (w (-1)) (w 0) = 0 :=
              roeMatrixNeg_of_roeGamma_nonneg
                (roeGamma_roeSpikeProfile_pos hdt hdx n (by omega)).le
            have hdiff : w (-1) - w (-1 - 1) = 0 := by
              have ha : w (-1) = ![1, 0] := by simp [w, roeSpikeProfile]
              have hb : w (-1 - 1) = ![1, 0] := by simp [w, roeSpikeProfile]
              rw [ha, hb, sub_self]
            rw [godunovStep_def, show (-1 : ℤ) + 1 = 0 by ring, haneg, hdiff,
              Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, smul_zero, sub_zero]
          · have hk_le : k ≤ -2 := by omega
            refine godunovStep_eq_of_const_stencil _ _ _ _ ?_ ?_
            · simp [w, roeSpikeProfile, show k - 1 ≠ 0 by omega, show k - 1 < 0 by omega, hk0, hlt]
            · simp [w, roeSpikeProfile, show k + 1 ≠ 0 by omega, show k + 1 < 0 by omega, hk0, hlt]
        · by_cases hk1 : k = 1
          · subst hk1
            have hapos : roeMatrixPos (w 0) (w 1) = 0 :=
              roeMatrixPos_of_roeGamma_nonpos
                (roeGamma_roeSpikeProfile_neg hdt hdx n le_rfl).le
            have hdiff : w (1 + 1) - w 1 = 0 := by
              have ha : w (1 + 1) = ![1, 1] := by simp [w, roeSpikeProfile]
              have hb : w 1 = ![1, 1] := by simp [w, roeSpikeProfile]
              rw [ha, hb, sub_self]
            rw [godunovStep_def, show (1 : ℤ) - 1 = 0 by ring, hapos, hdiff,
              Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, smul_zero, sub_zero]
          · have hk_ge : 2 ≤ k := by omega
            refine godunovStep_eq_of_const_stencil _ _ _ _ ?_ ?_
            · simp [w, roeSpikeProfile, show k - 1 ≠ 0 by omega, show ¬(k - 1 < 0) by omega, hk0,
                show ¬(k < 0) by omega]
            · simp [w, roeSpikeProfile, show k + 1 ≠ 0 by omega, show ¬(k + 1 < 0) by omega, hk0,
                show ¬(k < 0) by omega]
      rw [hstep_other]
      simp [w, roeSpikeProfile, hk0]

/-- Off-interface invariance: for all $\Delta t \ge 0$, $\Delta x > 0$, $n \in \mathbb{N}$, and
$j \neq 0$, `godunovIter` at cell $j$ remains equal to `![1, if j < 0 then 0 else 1]`. -/
theorem godunovIter_roeInitialGrid_of_ne_zero {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    {j : ℤ} (hj : j ≠ 0) :
    godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j =
      ![1, if j < 0 then 0 else 1] := by
  rw [godunovIter_roeInitialGrid_eq hdt hdx n j, ite_eq_right hj]

/-- Origin spike formula: for all $\Delta t \ge 0$, $\Delta x > 0$, and $n \in \mathbb{N}$,
`godunovIter` at cell $j = 0$ equals `![1 + 3 * (n : ℝ) * dt / dx, 1]`. -/
theorem godunovIter_roeInitialGrid_zero {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ) :
    godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n 0 =
      ![1 + 3 * (n : ℝ) * dt / dx, 1] := by
  simp [godunovIter_roeInitialGrid_eq hdt hdx n 0]

/-- Global lower bound $u_j^n \ge 1$ above the baseline line $u = 1$ for all cells $j \in
\mathbb{Z}$ and time steps $n \in \mathbb{N}$. -/
theorem godunovIter_roeInitialGrid_fst_ge_one {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (n : ℕ)
    (j : ℤ) :
    1 ≤ godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j 0 := by
  rw [godunovIter_roeInitialGrid_eq hdt hdx n j]
  exact roeSpikeProfile_fst_ge_one hdt hdx n j

/-- Uniform interface state-sum lower bound $u_{j-1}^n + u_j^n \ge 2$ at every cell interface
$j \in \mathbb{Z}$ and every step $n \in \mathbb{N}$. -/
theorem godunovIter_roeInitialGrid_sum_fst_ge_two {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (n : ℕ) (j : ℤ) :
    2 ≤ godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n (j - 1) 0 +
      godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j 0 := by
  linarith [godunovIter_roeInitialGrid_fst_ge_one hdt hdx n (j - 1),
    godunovIter_roeInitialGrid_fst_ge_one hdt hdx n j]

/-- Strict positive wave speed $\gamma_{j-1/2} > 0$ at every left-or-origin interface $j \le 0$. -/
theorem roeGamma_godunovIter_roeInitialGrid_pos_of_le_zero {dt dx : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (n : ℕ) {j : ℤ} (hj : j ≤ 0) :
    0 < roeGamma (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n (j - 1))
      (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j) := by
  rw [godunovIter_roeInitialGrid_eq hdt hdx n (j - 1),
    godunovIter_roeInitialGrid_eq hdt hdx n j]
  have hsub : j - 1 + 1 = j := sub_add_cancel j 1
  simpa [roeSpikeProfile, hsub] using
    roeGamma_roeSpikeProfile_pos hdt hdx n (k := j - 1) (by omega)

/-- Strict negative wave speed $\gamma_{j-1/2} < 0$ at every right interface $1 \le j$. -/
theorem roeGamma_godunovIter_roeInitialGrid_neg_of_pos {dt dx : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (n : ℕ) {j : ℤ} (hj : 1 ≤ j) :
    roeGamma (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n (j - 1))
      (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j) < 0 := by
  rw [godunovIter_roeInitialGrid_eq hdt hdx n (j - 1),
    godunovIter_roeInitialGrid_eq hdt hdx n j]
  have hsub : j - 1 + 1 = j := sub_add_cancel j 1
  simpa [roeSpikeProfile, hsub] using
    roeGamma_roeSpikeProfile_neg hdt hdx n (k := j - 1) (by omega)

/-- Global strict hyperbolicity $\gamma_{j-1/2} \neq 0$ at every cell interface $j \in \mathbb{Z}$
and every time step $n \in \mathbb{N}$ along the discrete evolution of `roeInitialGrid`. -/
theorem roeGamma_godunovIter_roeInitialGrid_ne_zero {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (n : ℕ) (j : ℤ) :
    roeGamma (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n (j - 1))
      (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j) ≠ 0 := by
  by_cases hj : j ≤ 0
  · exact (roeGamma_godunovIter_roeInitialGrid_pos_of_le_zero hdt hdx n hj).ne'
  · exact (roeGamma_godunovIter_roeInitialGrid_neg_of_pos hdt hdx n (by omega)).ne

/-- Every adjacent state pair $(v_{j-1}^n, v_j^n)$ along the discrete evolution of `roeInitialGrid`
lies in `roeAdmissibleSet`. -/
theorem mem_roeAdmissibleSet_godunovIter_roeInitialGrid {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (n : ℕ) (j : ℤ) :
    (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n (j - 1),
      godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j) ∈ roeAdmissibleSet :=
  roeGamma_ne_zero_iff.mp (roeGamma_godunovIter_roeInitialGrid_ne_zero hdt hdx n j)

/-- Exact origin cell value $u_0^n = 1 + 3 T / \Delta x$ at physical time $T \ge 0$ for any step
count $n \ge 1$ with $\Delta t = T / n$ and mesh width $\Delta x > 0$. -/
theorem godunovIter_roeInitialGrid_zero_at_time {T dx : ℝ} (hT : 0 ≤ T) (hdx : 0 < dx)
    {n : ℕ} (hn : 1 ≤ n) :
    godunovIter roeMatrixPos roeMatrixNeg (T / n) dx roeInitialGrid n 0 0 =
      1 + 3 * T / dx := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt : 0 ≤ T / n := div_nonneg hT (by positivity)
  rw [godunovIter_roeInitialGrid_zero hdt hdx n]
  simp only [Matrix.cons_val_zero]
  field_simp

/-- Unbounded mesh-refinement growth at the interface: for any fixed positive physical time
$T > 0$ and step count $n \ge 1$ with $\Delta t = T / n$, the origin value $u_0^n$ diverges to
$+\infty$ as $\Delta x \to 0^+$. -/
theorem tendsto_godunovIter_roeInitialGrid_zero_dx_nhdsWithin {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun dx : ℝ ↦
        godunovIter roeMatrixPos roeMatrixNeg (T / n) dx roeInitialGrid n 0 0)
      (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun dx : ℝ ↦ dx⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hdiv : Tendsto (fun dx : ℝ ↦ 1 + 3 * T / dx) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun dx : ℝ ↦ 3 * T * dx⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) hinv
    exact tendsto_atTop_add_const_left _ 1 (hmul.congr fun dx ↦ (div_eq_mul_inv (3 * T) dx).symm)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  exact (godunovIter_roeInitialGrid_zero_at_time hT.le hdx hn).symm

/-- Unbounded long-time growth at the interface: for fixed $\Delta t > 0$ and $\Delta x > 0$, the
origin value $u_0^n$ diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_godunovIter_roeInitialGrid_zero_atTop {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) :
    Tendsto (fun n : ℕ ↦ godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n 0 0)
      atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ 1 + 3 * (dt / dx) * (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1
      (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  refine hlin.congr fun n ↦ ?_
  rw [godunovIter_roeInitialGrid_zero hdt.le hdx n]
  simp only [Matrix.cons_val_zero]
  ring

/-- Left Riemann sum $\sum_{j = a}^b (v_j^1 - u_{\mathrm{base}}) \Delta x$ approximating the
spatial integral of the singular excess over grid indices $[a, b]$. -/
def discreteSingularSurface (v : ℤ → Fin 2 → ℝ) (uBase dx : ℝ) (a b : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc a b, (v j 0 - uBase) * dx

/-- Unfolding identity for `discreteSingularSurface`. -/
theorem discreteSingularSurface_def (v : ℤ → Fin 2 → ℝ) (uBase dx : ℝ) (a b : ℤ) :
    discreteSingularSurface v uBase dx a b = ∑ j ∈ Finset.Icc a b, (v j 0 - uBase) * dx := by rfl

/-- Exact discrete delta-shock surface-area identity on any cell window $[a, b]$ containing $0$
($a \le 0 \le b$): for all $\Delta t \ge 0$, $\Delta x > 0$, and $n \in \mathbb{N}$, the left
Riemann sum of $(u_j^n - 1)$ equals $3 n \Delta t$, independent of mesh size $\Delta x > 0$. -/
theorem discreteSingularSurface_godunovIter_Icc {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (n : ℕ) {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    discreteSingularSurface (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n)
      1 dx a b = 3 * ((n : ℝ) * dt) := by
  rw [discreteSingularSurface_def]
  have hmem : (0 : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨ha, hb⟩
  rw [Finset.sum_eq_single_of_mem 0 hmem]
  · rw [godunovIter_roeInitialGrid_zero hdt hdx n]
    simp only [Matrix.cons_val_zero, add_sub_cancel_left]
    field_simp
  · intro j _ hj0
    rw [godunovIter_roeInitialGrid_of_ne_zero hdt hdx n hj0]
    simp

/-- Krejić--Krunić--Nedeljkov discrete delta-shock verification test on symmetric cell windows
$[-M, M]$: for all $\Delta t \ge 0$, $\Delta x > 0$, $n \in \mathbb{N}$, and $M \in \mathbb{N}$,
$$\sum_{j = -M}^M (u_j^n - 1)\,\Delta x = 3 n \Delta t.$$ -/
theorem sum_Icc_godunovIter_roeInitialGrid_singular_excess {dt dx : ℝ} (hdt : 0 ≤ dt)
    (hdx : 0 < dx) (n M : ℕ) :
    (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n j 0 - 1) * dx) =
      3 * ((n : ℝ) * dt) :=
  discreteSingularSurface_godunovIter_Icc hdt hdx n (by omega) (by omega)

/-- Identification of the discrete singular surface on $[-M, M]$ with the theoretical delta-shock
strength $\kappa t_n$, where $\kappa = f_l(1) - f_r(1) = 3$ and $t_n = n \Delta t$. -/
theorem discreteSingularSurface_eq_rhDeficit_mul_time {dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (n M : ℕ) :
    discreteSingularSurface (godunovIter roeMatrixPos roeMatrixNeg dt dx roeInitialGrid n)
      1 dx (-(M : ℤ)) (M : ℤ) =
      rhDeficit (fun u : ℝ ↦ (1 + 2 * u ^ 2) / (1 + u ^ 2))
        (fun u : ℝ ↦ -(1 + 2 * u ^ 2) / (1 + u ^ 2)) 1 1 *
        (uniformGridPoint dx dt 0 n).2 := by
  rw [discreteSingularSurface_godunovIter_Icc hdt hdx n (by omega) (by omega),
    rhDeficit_roeRational_unit, uniformGridPoint_snd]

/-- Mesh-independent and step-independent singular mass at physical time $T \ge 0$: for any
$\Delta x > 0$, $n \ge 1$, and $M \in \mathbb{N}$ with $\Delta t = T / n$, the discrete singular
surface equals $3 T$. -/
theorem discreteSingularSurface_godunovIter_at_time {T dx : ℝ} (hT : 0 ≤ T) (hdx : 0 < dx)
    {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    discreteSingularSurface (godunovIter roeMatrixPos roeMatrixNeg (T / n) dx roeInitialGrid n)
      1 dx (-(M : ℤ)) (M : ℤ) = 3 * T := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt : 0 ≤ T / n := div_nonneg hT (by positivity)
  rw [discreteSingularSurface_godunovIter_Icc hdt hdx n (by omega) (by omega),
    mul_div_cancel₀ _ hn0]

end Papers.arxiv_2105_14297

end
