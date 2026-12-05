/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongho Chae, In-Jee Jeong, "Preservation of log-Hölder coefficients of the vorticity in the
transport equation", arXiv:2104.11484, https://arxiv.org/abs/2104.11484, DOI:
https://doi.org/10.1016/j.jde.2022.11.017. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Holder.PointwiseModulus
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Preservation of Log-Hölder Coefficients in the Transport Equation and 2D Euler

Formalization of Theorem 1.1, Corollary 1.2, and Remark 1.1 from Dongho Chae and In-Jee Jeong,
*Preservation of log-Hölder coefficients of the vorticity in the transport equation*
(`arXiv:2104.11484`, J. Differential Equations, 2023):

1. **Particle trajectory map and $L^1$-Lipschitz bi-Lipschitz estimates**:
   For an $L^1(0, b; \mathrm{Lip}(E))$ velocity field `u` (modeled directly on
   `ODE.IsCaratheodoryLipschitzOn`), we define the particle trajectory flow
   `Papers.arxiv_2104_11484.particleFlow` and its global bijection
   `Papers.arxiv_2104_11484.particleFlowEquiv`, and establish the two-sided $L^1$-Grönwall
   bi-Lipschitz inequality (equation `\eqref{key}`)
   $$\frac{1}{\mu(t)} \|\alpha - \beta\| \le \|\varphi(\alpha, t) - \varphi(\beta, t)\|
     \le \mu(t) \|\alpha - \beta\|, \qquad \mu(t) = \exp\!\left(\int_0^t L(s)\,ds\right).$$
2. **Transport PDE away from a singular locus and characteristic constancy**:
   `Papers.arxiv_2104_11484.IsTransportSolutionOn` models continuous solutions of
   $\partial_t \theta + u \cdot \nabla \theta = 0$ on $[0, T) \times E$ that are $C^1$ and solve
   the PDE classically away from a singular set $S \subseteq \mathbb{R} \times E$ (capturing both
   everywhere-$C^1$ solutions at $S = \emptyset$ and rough log-Hölder or $\beta$-Hölder solutions
   with nonempty $S$). `Papers.arxiv_2104_11484.eq_initial_along_particleFlow` proves
   $\theta(t, \varphi(x_0, t)) = \theta_0(x_0)$ for every $x_0 \in E$ whenever regular
   trajectories start from a dense set.
3. **Theorem 1.1 (Preservation of log-Hölder coefficients in the transport equation)**:
   `Papers.arxiv_2104_11484.logHolderCoeff_transport_lagrangian_eq` and
   `Papers.arxiv_2104_11484.logHolderCoeff_transport_eq` (together with their global spatial
   supremum versions `iSup_logHolderCoeff_transport_lagrangian_eq` and
   `iSup_logHolderCoeff_transport_eq`) prove
   $$[\theta(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
     = [\theta_0]_{(\log(1/s))^{-\gamma}; x_0}$$
   and conservation of $\sup_{x \in \mathbb{R}^n} [\theta(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}$.
4. **Corollary 1.2 (2D incompressible Euler vorticity)**:
   `Papers.arxiv_2104_11484.IsLagrangianEuler2DVorticityOn` models Yudovich/Lagrangian solutions
   $(u, \omega)$ of the 2D Euler vorticity system `(E)` on `EuclideanSpace ℝ (Fin 2)` using
   `TauCeti.PDE.IsClassicalDivergenceFreeOn` and `TauCeti.PDE.scalarCurl2D`, and
   `Papers.arxiv_2104_11484.IsEuler2DVorticityOn` models continuous 2D Euler vorticity PDE
   solutions away from a singular set $S$. Both yield non-degenerate pointwise and spatial-supremum
   log-Hölder preservation (`logHolderCoeff_euler2D_lagrangian_eq`, `logHolderCoeff_euler2D_eq`,
   `iSup_logHolderCoeff_euler2D_lagrangian_eq`, `iSup_logHolderCoeff_euler2D_eq`).
5. **Remark 1.1 (Pointwise $\beta$-Hölder exponential bounds along trajectories)**:
   `Papers.arxiv_2104_11484.holderCoeff_transport_bounds`,
   `Papers.arxiv_2104_11484.holderCoeff_transport_local_bounds`,
   `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_bounds`,
   `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_local_bounds`,
   `Papers.arxiv_2104_11484.holderCoeff_euler2D_bounds`, and
   `Papers.arxiv_2104_11484.holderCoeff_euler2D_local_bounds` establish the two-sided
   exponential bounds `\eqref{th1}` for every $\beta > 0$.

## Main declarations

* `Papers.arxiv_2104_11484.particleFlow`, `Papers.arxiv_2104_11484.particleFlowEquiv`,
  `Papers.arxiv_2104_11484.particleFlow_biLipschitz_bounds`,
  `Papers.arxiv_2104_11484.continuous_particleFlow_left`,
  `Papers.arxiv_2104_11484.continuousOn_particleFlow_uncurry`
* `Papers.arxiv_2104_11484.IsTransportSolutionOn`,
  `Papers.arxiv_2104_11484.eq_initial_along_particleFlow`
* `Papers.arxiv_2104_11484.logHolderCoeff_transport_lagrangian_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_transport_lagrangian_eq`,
  `Papers.arxiv_2104_11484.logHolderCoeff_transport_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_transport_eq`
* `Papers.arxiv_2104_11484.IsLagrangianEuler2DVorticityOn`,
  `Papers.arxiv_2104_11484.IsEuler2DVorticityOn`,
  `Papers.arxiv_2104_11484.logHolderCoeff_euler2D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler2D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.logHolderCoeff_euler2D_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler2D_eq`
* `Papers.arxiv_2104_11484.holderCoeff_transport_bounds`,
  `Papers.arxiv_2104_11484.holderCoeff_transport_local_bounds`,
  `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_bounds`,
  `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_local_bounds`,
  `Papers.arxiv_2104_11484.holderCoeff_euler2D_bounds`,
  `Papers.arxiv_2104_11484.holderCoeff_euler2D_local_bounds`

## Source correspondence

* `main.tex`:
  * ``, ``: `particleFlow`, `particleFlowEquiv`,
    `particleFlow_biLipschitz_bounds`.
  * ``, Theorem 1.1 (``, ``):
    `IsTransportSolutionOn`, `eq_initial_along_particleFlow`,
    `logHolderCoeff_transport_lagrangian_eq`, `iSup_logHolderCoeff_transport_lagrangian_eq`,
    `logHolderCoeff_transport_eq`, `iSup_logHolderCoeff_transport_eq`.
  * `(E)`, Corollary 1.2 (``): `IsLagrangianEuler2DVorticityOn`,
    `IsEuler2DVorticityOn`, `logHolderCoeff_euler2D_lagrangian_eq`,
    `iSup_logHolderCoeff_euler2D_lagrangian_eq`, `logHolderCoeff_euler2D_eq`,
    `iSup_logHolderCoeff_euler2D_eq`.
  * Remark 1.1 (``): `holderCoeff_transport_bounds`,
    `holderCoeff_transport_local_bounds`, `holderCoeff_euler2D_lagrangian_bounds`,
    `holderCoeff_euler2D_lagrangian_local_bounds`, `holderCoeff_euler2D_bounds`,
    `holderCoeff_euler2D_local_bounds`.

## Formalization Notes

None for Theorem 1.1, Corollary 1.2, and Remark 1.1 (see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_11484

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Particle trajectory flow and two-sided $L^1$-Grönwall bi-Lipschitz estimates -/

section ParticleFlow

/-- Restriction of `ODE.IsCaratheodoryLipschitzOn` to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem isCaratheodoryLipschitzOn_mono {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E → E} {a b a' b' : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u a b L) (hab' : a' ≤ b') (hsub : Icc a' b' ⊆ Icc a b) :
    ODE.IsCaratheodoryLipschitzOn u a' b' L := by
  rw [ODE.isCaratheodoryLipschitzOn_iff] at hu ⊢
  exact ⟨hab', hu.2.1.mono_set hsub, ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.1,
    fun x ↦ (hu.2.2.2.1 x).mono_set hsub, hu.2.2.2.2.1.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.2.2.2⟩

/-- Nonnegativity of the cumulative $L^1$ Lipschitz factor $\int_0^t L(s)\,ds$. -/
theorem integral_lipschitz_nonneg {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b) :
    0 ≤ ∫ s in (0 : ℝ)..t, L s := by
  rw [intervalIntegral.integral_of_le ht.1]
  refine integral_nonneg_of_ae ?_
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    hu.ae_nonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The particle trajectory map $\varphi(x_0, t)$ solving the Carathéodory ODE
$\partial_t \varphi(x_0, t) = u(\varphi(x_0, t), t)$ on $[0, b]$ with $\varphi(x_0, 0) = x_0$. -/
def particleFlow {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (x₀ : E) (t : ℝ) : E :=
  hu.forwardSol x₀ t

theorem particleFlow_def {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (x₀ : E) (t : ℝ) :
    particleFlow hu x₀ t = hu.forwardSol x₀ t := rfl

@[simp]
theorem particleFlow_zero {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (x₀ : E) :
    particleFlow hu x₀ 0 = x₀ :=
  hu.forwardSol_initial x₀

/-- Integral equation $\varphi(x_0, t) = x_0 + \int_0^t u(\varphi(x_0, s), s)\,ds$ on $[0, b]$. -/
theorem particleFlow_eq_add_intervalIntegral {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (x₀ : E) {t : ℝ} (ht : t ∈ Icc 0 b) :
    particleFlow hu x₀ t = x₀ + ∫ s in (0 : ℝ)..t, u s (particleFlow hu x₀ s) :=
  hu.forwardSol_eq_add_intervalIntegral x₀ t ht

/-- Continuity of $t \mapsto \varphi(x_0, t)$ on $[0, b]$. -/
theorem continuousOn_particleFlow {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (x₀ : E) :
    ContinuousOn (particleFlow hu x₀) (Icc 0 b) :=
  hu.continuousOn_forwardSol x₀

/-- The particle trajectory map at time $t \in [0, b]$ as a global bijection $E \simeq E$,
with inverse given by the backward Carathéodory flow from $t$ to $0$. -/
def particleFlowEquiv {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b) : E ≃ E :=
  let hu' := isCaratheodoryLipschitzOn_mono hu ht.1 (Icc_subset_Icc_right ht.2)
  { toFun := fun x ↦ hu'.forwardSol x t
    invFun := fun y ↦ hu'.backwardSol y 0
    left_inv := fun x ↦ by
      have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.1
      have ht' : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1
      have hint : IntegrableOn (fun τ ↦ u τ (hu'.forwardSol x τ)) (Icc 0 t) :=
        hu'.integrableOn_comp (hu'.continuousOn_forwardSol x)
      have hsol : ∀ s ∈ Icc 0 t,
          hu'.forwardSol x s = hu'.forwardSol x t - ∫ τ in s..t, u τ (hu'.forwardSol x τ) := by
        intro s hs
        have h1 := hu'.forwardSol_eq_add_intervalIntegral x s hs
        have h2 := hu'.forwardSol_eq_add_intervalIntegral x t ht'
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hint.mono_set (Icc_subset_Icc_right hs.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
            (hint.mono_set (Icc_subset_Icc_left hs.1)))
        rw [h2, ← hadj, h1]; abel
      have heq := hu'.eqOn_backwardSol_of_eq_sub_intervalIntegral
        (hu'.continuousOn_forwardSol x) hsol h0
      simpa only [hu'.forwardSol_initial] using heq.symm
    right_inv := fun y ↦ by
      have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.1
      have ht' : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1
      have hint : IntegrableOn (fun τ ↦ u τ (hu'.backwardSol y τ)) (Icc 0 t) :=
        hu'.integrableOn_comp (hu'.continuousOn_backwardSol y)
      have hsol : ∀ s ∈ Icc 0 t,
          hu'.backwardSol y s =
            hu'.backwardSol y 0 + ∫ τ in (0 : ℝ)..s, u τ (hu'.backwardSol y τ) := by
        intro s hs
        have h1 := hu'.backwardSol_eq_sub_intervalIntegral y s hs
        have h2 := hu'.backwardSol_eq_sub_intervalIntegral y 0 h0
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hint.mono_set (Icc_subset_Icc_right hs.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
            (hint.mono_set (Icc_subset_Icc_left hs.1)))
        rw [h2, ← hadj, h1]; abel
      have heq := hu'.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hu'.continuousOn_backwardSol y) hsol ht'
      simpa only [hu'.backwardSol_terminal] using heq.symm }

/-- Evaluation of `particleFlowEquiv` coincides with `particleFlow`. -/
@[simp]
theorem particleFlowEquiv_apply {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b) (x : E) :
    particleFlowEquiv hu ht x = particleFlow hu x t := by
  let hu' := isCaratheodoryLipschitzOn_mono hu ht.1 (Icc_subset_Icc_right ht.2)
  change hu'.forwardSol x t = hu.forwardSol x t
  have hsol : ∀ s ∈ Icc 0 t, hu.forwardSol x s = x + ∫ τ in (0 : ℝ)..s, u τ (hu.forwardSol x τ) :=
    fun s hs ↦ hu.forwardSol_eq_add_intervalIntegral x s ⟨hs.1, hs.2.trans ht.2⟩
  exact (hu'.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hu.continuousOn_forwardSol x).mono (Icc_subset_Icc_right ht.2)) hsol ⟨ht.1, le_rfl⟩).symm

/-- **Two-sided $L^1$-Grönwall bi-Lipschitz estimate**:
for $\mu(t) = \exp(\int_0^t L(s)\,ds) \ge 1$ and all $\alpha, \beta \in E$,
$$\mu(t)^{-1} \|\alpha - \beta\| \le \|\varphi(\alpha, t) - \varphi(\beta, t)\|
  \le \mu(t) \|\alpha - \beta\|.$$ -/
theorem particleFlow_biLipschitz_bounds {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b) (x y : E) :
    (Real.exp (∫ s in (0 : ℝ)..t, L s))⁻¹ * ‖x - y‖ ≤
      ‖particleFlow hu x t - particleFlow hu y t‖ ∧
    ‖particleFlow hu x t - particleFlow hu y t‖ ≤
      Real.exp (∫ s in (0 : ℝ)..t, L s) * ‖x - y‖ := by
  set μ : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
  have hμ_pos : 0 < μ := Real.exp_pos _
  constructor
  · let hu' := isCaratheodoryLipschitzOn_mono hu ht.1 (Icc_subset_Icc_right ht.2)
    have hback := ODE.norm_sub_le_of_eq_sub_intervalIntegral hu'
      (hu'.continuousOn_backwardSol (particleFlow hu x t))
      (hu'.continuousOn_backwardSol (particleFlow hu y t))
      (hu'.integrableOn_comp (hu'.continuousOn_backwardSol (particleFlow hu y t)))
      (fun r hr ↦ by
        rw [hu'.backwardSol_terminal]
        exact hu'.backwardSol_eq_sub_intervalIntegral _ r hr)
      (fun r hr ↦ by
        rw [hu'.backwardSol_terminal]
        exact hu'.backwardSol_eq_sub_intervalIntegral _ r hr)
      0 ⟨le_rfl, ht.1⟩
    simp only [hu'.backwardSol_terminal, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero] at hback
    have hleft_x : hu'.backwardSol (particleFlow hu x t) 0 = x := by
      rw [← particleFlowEquiv_apply hu ht x]
      exact (particleFlowEquiv hu ht).left_inv x
    have hleft_y : hu'.backwardSol (particleFlow hu y t) 0 = y := by
      rw [← particleFlowEquiv_apply hu ht y]
      exact (particleFlowEquiv hu ht).left_inv y
    rw [hleft_x, hleft_y] at hback
    rw [inv_mul_le_iff₀ hμ_pos, mul_comm]
    exact hback
  · have hfwd := ODE.norm_sub_le_of_eq_add_intervalIntegral hu
      (hu.continuousOn_forwardSol x) (hu.continuousOn_forwardSol y)
      (hu.integrableOn_comp (hu.continuousOn_forwardSol y))
      (fun r hr ↦ by
        rw [hu.forwardSol_initial]; exact hu.forwardSol_eq_add_intervalIntegral x r hr)
      (fun r hr ↦ by
        rw [hu.forwardSol_initial]; exact hu.forwardSol_eq_add_intervalIntegral y r hr)
      t ht
    simp only [hu.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero] at hfwd
    rw [particleFlow_def, particleFlow_def, mul_comm]
    exact hfwd

/-- Spatial continuity of $x \mapsto \varphi(x, t)$ for any fixed $t \in [0, b]$. -/
theorem continuous_particleFlow_left {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b) :
    Continuous (fun x : E ↦ particleFlow hu x t) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set μ : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
  have hμ_pos : 0 < μ := Real.exp_pos _
  refine ⟨ε / μ, div_pos hε hμ_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖particleFlow hu y t - particleFlow hu x t‖
    _ ≤ μ * ‖y - x‖ := (particleFlow_biLipschitz_bounds hu ht y x).2
    _ < μ * (ε / μ) := mul_lt_mul_of_pos_left hy hμ_pos
    _ = ε := mul_div_cancel₀ ε hμ_pos.ne'

/-- Joint continuity of $(t, x) \mapsto \varphi(x, t)$ on $[0, b] \times E$. -/
theorem continuousOn_particleFlow_uncurry {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) :
    ContinuousOn (fun p : ℝ × E ↦ particleFlow hu p.2 p.1) (Icc 0 b ×ˢ univ) := by
  set μ_b : ℝ := Real.exp (∫ s in (0 : ℝ)..b, L s)
  have hμ_pos : 0 < μ_b := Real.exp_pos _
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht_cont := Metric.continuousWithinAt_iff.mp
    (continuousOn_particleFlow hu p₀.2 p₀.1 hp₀.1) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := ht_cont
  refine ⟨min δ₁ (ε / (2 * μ_b)), lt_min hδ₁ (by positivity), fun p hp hdist ↦ ?_⟩
  have hdist_t : dist p.1 p₀.1 < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdist_x : dist p.2 p₀.2 < ε / (2 * μ_b) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hle_int : (∫ s in (0 : ℝ)..p.1, L s) ≤ ∫ s in (0 : ℝ)..b, L s :=
    intervalIntegral.integral_mono_interval le_rfl hp.1.1 hp.1.2
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu.ae_nonneg)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr hu.integrableOn_bound)
  have hsp : dist (particleFlow hu p.2 p.1) (particleFlow hu p₀.2 p.1) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖particleFlow hu p.2 p.1 - particleFlow hu p₀.2 p.1‖
      _ ≤ Real.exp (∫ s in (0 : ℝ)..p.1, L s) * ‖p.2 - p₀.2‖ :=
          (particleFlow_biLipschitz_bounds hu hp.1 p.2 p₀.2).2
      _ ≤ μ_b * dist p.2 p₀.2 := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_int) (norm_nonneg _)
      _ < μ_b * (ε / (2 * μ_b)) := mul_lt_mul_of_pos_left hdist_x hμ_pos
      _ = ε / 2 := by field_simp [hμ_pos.ne']
  have htm : dist (particleFlow hu p₀.2 p.1) (particleFlow hu p₀.2 p₀.1) < ε / 2 :=
    hball₁ hp.1 hdist_t
  calc dist (particleFlow hu p.2 p.1) (particleFlow hu p₀.2 p₀.1)
    _ ≤ dist (particleFlow hu p.2 p.1) (particleFlow hu p₀.2 p.1) +
          dist (particleFlow hu p₀.2 p.1) (particleFlow hu p₀.2 p₀.1) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsp htm
    _ = ε := add_halves ε

end ParticleFlow

/-! ### 2. Transport PDE away from a singular locus and characteristic constancy -/

section TransportPDE

/-- A scalar field $\theta : \mathbb{R} \times E \to \mathbb{R}$ solves the linear transport
equation $\partial_t \theta + u \cdot \nabla \theta = 0$ on $[0, T) \times E$ away from a
singular set $S \subseteq \mathbb{R} \times E$ with initial data $\theta_0 : E \to \mathbb{R}$ if
$\theta$ is continuous on $[0, T) \times E$, satisfies $\theta(0, x) = \theta_0(x)$, is $C^1$ at
every point of $((0, T) \times E) \setminus S$, and satisfies
$\partial_t \theta(t, x) + (D_x \theta(t, x))(u(t, x)) = 0$ on $((0, T) \times E) \setminus S$.
Taking $S = \emptyset$ recovers everywhere-$C^1$ classical solutions, while nonempty $S$ admits
continuous solutions with log-Hölder or $\beta$-Hölder singularities. -/
def IsTransportSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E → E) (θ₀ : E → ℝ) (T : ℝ) (S : Set (ℝ × E)) (θ : ℝ → E → ℝ) : Prop :=
  0 < T ∧
  (∀ x, θ 0 x = θ₀ x) ∧
  ContinuousOn (Function.uncurry θ) (Ico 0 T ×ˢ univ) ∧
  (∀ p ∈ (Ioo 0 T ×ˢ univ) \ S, ContDiffAt ℝ 1 (Function.uncurry θ) p) ∧
  (∀ t ∈ Ioo 0 T, ∀ x : E, (t, x) ∉ S →
    fderiv ℝ (Function.uncurry θ) (t, x) (1, u t x) = 0)

theorem isTransportSolutionOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E → E) (θ₀ : E → ℝ) (T : ℝ) (S : Set (ℝ × E)) (θ : ℝ → E → ℝ) :
    IsTransportSolutionOn u θ₀ T S θ =
      (0 < T ∧ (∀ x, θ 0 x = θ₀ x) ∧
        ContinuousOn (Function.uncurry θ) (Ico 0 T ×ˢ univ) ∧
        (∀ p ∈ (Ioo 0 T ×ˢ univ) \ S, ContDiffAt ℝ 1 (Function.uncurry θ) p) ∧
        (∀ t ∈ Ioo 0 T, ∀ x : E, (t, x) ∉ S →
          fderiv ℝ (Function.uncurry θ) (t, x) (1, u t x) = 0)) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Characteristic constancy for transport PDE solutions**: for any $L^1$-Carathéodory–Lipschitz
velocity field $u$ on $[0, b]$ with $b < T$ and any continuous solution $\theta$ of
$\partial_t \theta + u \cdot \nabla \theta = 0$ away from a singular set $S$, if the initial points
whose trajectories avoid $S$ on $(0, b]$ form a dense subset of $E$, then
$\theta(t, \varphi(x_0, t)) = \theta_0(x_0)$ holds for every $x_0 \in E$ and $t \in [0, b]$. -/
theorem eq_initial_along_particleFlow {u : ℝ → E → E} {θ₀ : E → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × E)} {θ : ℝ → E → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hθ : IsTransportSolutionOn u θ₀ T S θ)
    (hdense : Dense {x : E | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    (x₀ : E) {t : ℝ} (ht : t ∈ Icc 0 b) :
    θ t (particleFlow hu x₀ t) = θ₀ x₀ := by
  have hreg : ∀ x : E, (∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S) →
      θ t (particleFlow hu x t) = θ₀ x := by
    intro x hx_reg
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hθ.2.1]
    let φ : ℝ → E := particleFlow hu x
    let g : ℝ → ℝ := fun s ↦ θ s (φ s)
    have hg_cont : ContinuousOn g (Icc 0 b) := by
      refine hθ.2.2.1.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x)) ?_
      intro s hs; exact ⟨⟨hs.1, hs.2.trans_lt hbT⟩, mem_univ _⟩
    have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (θ₀ x)) := by
      have h0 : g 0 = θ₀ x := by simp [g, φ, hθ.2.1]
      have hcw : ContinuousWithinAt g (Ioo 0 t) 0 :=
        (hg_cont 0 (left_mem_Icc.mpr hu.le)).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT ht_pos, h0] at hcw
      exact hcw
    have hconst : ∀ a ∈ Ioo 0 t, g a = g t := by
      intro a ha
      have hat : a ≤ t := ha.2.le
      have hsub_0b : uIcc a t ⊆ uIcc 0 b := by
        rw [uIcc_of_le hat, uIcc_of_le hu.le]
        exact Icc_subset_Icc ha.1.le ht.2
      have hφ_ac : AbsolutelyContinuousOnInterval φ a t :=
        (hu.absolutelyContinuousOnInterval_forwardSol x).mono hsub_0b
      have hid_ac : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) a t :=
        (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
      have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, φ s)) a t :=
        hid_ac.prodMk hφ_ac
      have hθ_c1 : ∀ p ∈ (fun s ↦ (s, φ s)) '' uIcc a t,
          ContDiffAt ℝ 1 (Function.uncurry θ) p := by
        rintro _ ⟨s, hs, rfl⟩
        rw [uIcc_of_le hat] at hs
        have hs_Ioc : s ∈ Ioc 0 b := ⟨ha.1.trans_le hs.1, hs.2.trans ht.2⟩
        have hsT : s ∈ Ioo 0 T := ⟨hs_Ioc.1, hs_Ioc.2.trans_lt hbT⟩
        exact hθ.2.2.2.1 (s, φ s) ⟨⟨hsT, mem_univ _⟩, hx_reg s hs_Ioc⟩
      have hg_ac : AbsolutelyContinuousOnInterval g a t := hγ_ac.comp_of_contDiffAt hθ_c1
      have hg_deriv : ∀ᵐ s : ℝ, s ∈ uIcc a t → HasDerivAt g 0 s := by
        have hae := (ae_restrict_iff' measurableSet_Icc).mp (hu.ae_hasDerivAt_forwardSol x)
        filter_upwards [hae] with s hs_ae hs_mem
        rw [uIcc_of_le hat] at hs_mem
        have hs_Ioc : s ∈ Ioc 0 b := ⟨ha.1.trans_le hs_mem.1, hs_mem.2.trans ht.2⟩
        have hs_0b : s ∈ Icc 0 b := Ioc_subset_Icc_self hs_Ioc
        have hsT : s ∈ Ioo 0 T := ⟨hs_Ioc.1, hs_Ioc.2.trans_lt hbT⟩
        have hnotS : (s, φ s) ∉ S := hx_reg s hs_Ioc
        have hdiff : DifferentiableAt ℝ (Function.uncurry θ) (s, φ s) :=
          (hθ.2.2.2.1 (s, φ s) ⟨⟨hsT, mem_univ _⟩, hnotS⟩).differentiableAt one_ne_zero
        have hpde : fderiv ℝ (Function.uncurry θ) (s, φ s) (1, u s (φ s)) = 0 :=
          hθ.2.2.2.2 s hsT (φ s) hnotS
        have hpair : HasDerivAt (fun r ↦ (r, φ r)) (1, u s (φ s)) s :=
          (hasDerivAt_id s).prodMk (hs_ae hs_0b)
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hpair
        rw [hpde] at hcomp
        exact hcomp
      obtain ⟨C, hC⟩ := hg_ac.const_of_ae_hasDerivAt_zero hg_deriv
      exact (hC a left_mem_uIcc).trans (hC t right_mem_uIcc).symm
    have hev : g =ᶠ[𝓝[>] 0] fun _ ↦ g t := by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with a ha
      exact hconst a ha
    exact (tendsto_nhds_unique (hg_tend.congr' hev) tendsto_const_nhds).symm
  have hθt_cont : Continuous (fun y : E ↦ θ t y) :=
    hθ.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y ↦ ⟨⟨ht.1, ht.2.trans_lt hbT⟩, mem_univ y⟩)
  have hlhs_cont : Continuous (fun x : E ↦ θ t (particleFlow hu x t)) :=
    hθt_cont.comp (continuous_particleFlow_left hu ht)
  have hrhs_cont : Continuous θ₀ := by
    have h0 : θ₀ = fun x ↦ θ 0 x := funext fun x ↦ (hθ.2.1 x).symm
    rw [h0]
    exact hθ.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x ↦ ⟨⟨le_rfl, hθ.1⟩, mem_univ x⟩)
  have hclosed : IsClosed {x : E | θ t (particleFlow hu x t) = θ₀ x} :=
    isClosed_eq hlhs_cont hrhs_cont
  have hsub : {x : E | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S} ⊆
      {x : E | θ t (particleFlow hu x t) = θ₀ x} := hreg
  have huniv : univ ⊆ {x : E | θ t (particleFlow hu x t) = θ₀ x} := by
    rw [← hdense.closure_eq, ← hclosed.closure_eq]
    exact closure_mono hsub
  exact huniv (mem_univ x₀)

end TransportPDE

/-! ### 3. Preservation of log-Hölder coefficients in the transport equation -/

section MainTransportTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Lagrangian preservation of pointwise log-Hölder coefficients:**
for an $L^1$-Carathéodory–Lipschitz velocity field $u$ on $[0, b]$ with particle trajectory map
$\varphi$, if $\theta(t, \varphi(x, t)) = \theta_0(x)$ for all $x \in E$ at time $t \in [0, b]$,
then for every $\gamma > 0$ and every $x_0 \in E$,
$$[\theta(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
  = [\theta_0]_{(\log(1/s))^{-\gamma}; x_0}.$$ -/
theorem logHolderCoeff_transport_lagrangian_eq {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    {θ₀ : E → ℝ} {θt : E → ℝ} (hlag : ∀ x : E, θt (particleFlow hu x t) = θ₀ x)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : E) :
    logHolderCoeff γ θt (particleFlow hu x₀ t) = logHolderCoeff γ θ₀ x₀ := by
  set μ : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
  have hμ_ge : 1 ≤ μ := Real.one_le_exp (integral_lipschitz_nonneg hu ht)
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ_ge
  let Φ : E ≃ E := particleFlowEquiv hu ht
  have hcomp : θt ∘ Φ = θ₀ := by
    ext x; simp [Φ, hlag x]
  have hupper : ∀ x y : E, dist (Φ x) (Φ y) ≤ μ * dist x y := fun x y ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    exact (particleFlow_biLipschitz_bounds hu ht x y).2
  have hlower : ∀ x y : E, dist x y ≤ μ * dist (Φ x) (Φ y) := fun x y ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    have h1 := (particleFlow_biLipschitz_bounds hu ht x y).1
    rw [inv_mul_le_iff₀ hμ_pos] at h1
    linarith
  have heq := logHolderCoeff_comp_equiv_eq hγ hμ_ge Φ hupper hlower θt x₀
  simpa only [hcomp, Φ, particleFlowEquiv_apply] using heq.symm

/-- **Global spatial supremum conservation for Lagrangian transport:**
under the hypotheses of `logHolderCoeff_transport_lagrangian_eq`, the spatial supremum of the
pointwise log-Hölder coefficient is conserved in time:
$$\sup_{x \in E} [\theta(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}
  = \sup_{x \in E} [\theta_0]_{(\log(1/s))^{-\gamma}; x}.$$ -/
theorem iSup_logHolderCoeff_transport_lagrangian_eq {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    {θ₀ : E → ℝ} {θt : E → ℝ} (hlag : ∀ x : E, θt (particleFlow hu x t) = θ₀ x)
    {γ : ℝ} (hγ : 0 < γ) :
    (⨆ x : E, logHolderCoeff γ θt x) = ⨆ x : E, logHolderCoeff γ θ₀ x := by
  let Φ : E ≃ E := particleFlowEquiv hu ht
  calc (⨆ y : E, logHolderCoeff γ θt y)
    _ = ⨆ x : E, logHolderCoeff γ θt (Φ x) :=
        (Φ.iSup_comp (g := fun y ↦ logHolderCoeff γ θt y)).symm
    _ = ⨆ x : E, logHolderCoeff γ θ₀ x := by
        refine iSup_congr fun x ↦ ?_
        simpa only [Φ, particleFlowEquiv_apply] using
          logHolderCoeff_transport_lagrangian_eq hu ht hlag hγ x

/-- **Preservation of pointwise log-Hölder coefficients for transport PDE solutions on
$\mathbb{R}^n$:** for a continuous solution $\theta$ of $\partial_t \theta + u \cdot \nabla \theta
= 0$ away from a singular set $S$ driven by an $L^1$-Carathéodory–Lipschitz velocity field $u$ on
$[0, b] \subset [0, T)$ whose trajectories avoid $S$ from a dense set of initial data, the
pointwise log-Hölder coefficient is constant along every particle trajectory. -/
theorem logHolderCoeff_transport_eq {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hθ : IsTransportSolutionOn u θ₀ T S θ)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin n) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    logHolderCoeff γ (θ t) (particleFlow hu x₀ t) = logHolderCoeff γ θ₀ x₀ :=
  logHolderCoeff_transport_lagrangian_eq hu ht
    (fun x ↦ eq_initial_along_particleFlow hu hbT hθ hdense x ht) hγ x₀

/-- **Global spatial supremum conservation for transport PDE solutions on $\mathbb{R}^n$:**
under the hypotheses of `logHolderCoeff_transport_eq`, the spatial supremum of the pointwise
log-Hölder coefficient is conserved in time. -/
theorem iSup_logHolderCoeff_transport_eq {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hθ : IsTransportSolutionOn u θ₀ T S θ)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin n) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (⨆ x : EuclideanSpace ℝ (Fin n), logHolderCoeff γ (θ t) x) =
      ⨆ x : EuclideanSpace ℝ (Fin n), logHolderCoeff γ θ₀ x :=
  iSup_logHolderCoeff_transport_lagrangian_eq hu ht
    (fun x ↦ eq_initial_along_particleFlow hu hbT hθ hdense x ht) hγ

end MainTransportTheorem

/-! ### 4. 2D Incompressible Euler Equations -/

section Euler2D

/-- A Lagrangian (Yudovich-type) solution $(u, \omega)$ of the 2D incompressible Euler vorticity
system on $\mathbb{R}^2 \times [0, b]$ with $L^1$-Carathéodory–Lipschitz velocity $u$: at every
$t \in [0, b]$, $u(t, \cdot)$ is divergence-free with scalar curl $\omega(t, \cdot)$, and
$\omega$ is transported along the particle trajectories $\omega(t, \varphi(x, t)) = \omega_0(x)$
(without requiring $\omega$ to be $C^1$). -/
def IsLagrangianEuler2DVorticityOn (ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ) {L : ℝ → ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ Icc 0 b,
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.scalarCurl2D (u t) x = ωv t x) ∧
  ∀ t ∈ Icc 0 b, ∀ x : EuclideanSpace ℝ (Fin 2),
    ωv t (particleFlow hu x t) = ω₀ x

theorem isLagrangianEuler2DVorticityOn_def (ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ) {L : ℝ → ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv =
      ((∀ t ∈ Icc 0 b,
          TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.scalarCurl2D (u t) x = ωv t x) ∧
        ∀ t ∈ Icc 0 b, ∀ x : EuclideanSpace ℝ (Fin 2),
          ωv t (particleFlow hu x t) = ω₀ x) := rfl

/-- **Pointwise log-Hölder preservation for Lagrangian 2D Euler vorticity solutions:**
for a Lagrangian solution $(u, \omega)$ of the 2D incompressible Euler vorticity system with
$u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$, the pointwise log-Hölder coefficient of the
vorticity is preserved along particle trajectories for every $\gamma > 0$ and $t \in [0, b]$. -/
theorem logHolderCoeff_euler2D_lagrangian_eq {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {b : ℝ}
    {L : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (heuler : IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv)
    {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    logHolderCoeff γ (ωv t) (particleFlow hu x₀ t) = logHolderCoeff γ ω₀ x₀ :=
  logHolderCoeff_transport_lagrangian_eq hu ht (heuler.2 t ht) hγ x₀

/-- **Global spatial supremum conservation for Lagrangian 2D Euler vorticity solutions.** -/
theorem iSup_logHolderCoeff_euler2D_lagrangian_eq {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {b : ℝ}
    {L : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L)
    (heuler : IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv)
    {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (⨆ x : EuclideanSpace ℝ (Fin 2), logHolderCoeff γ (ωv t) x) =
      ⨆ x : EuclideanSpace ℝ (Fin 2), logHolderCoeff γ ω₀ x :=
  iSup_logHolderCoeff_transport_lagrangian_eq hu ht (heuler.2 t ht) hγ

/-- A solution $(u, \omega)$ of the 2D incompressible Euler vorticity PDE
$$\partial_t \omega + u \cdot \nabla \omega = 0, \qquad
  \nabla \cdot u = 0, \qquad \partial_1 u_2 - \partial_2 u_1 = \omega, \qquad
  \omega(\cdot, 0) = \omega_0$$
on $\mathbb{R}^2 \times [0, T)$ away from a singular set $S \subseteq \mathbb{R} \times
\mathbb{R}^2$, using `TauCeti.PDE.IsClassicalDivergenceFreeOn` and `TauCeti.PDE.scalarCurl2D`. -/
def IsEuler2DVorticityOn (ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsTransportSolutionOn u ω₀ T S ωv ∧
  ∀ t ∈ Ico 0 T,
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.scalarCurl2D (u t) x = ωv t x

theorem isEuler2DVorticityOn_def (ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ℝ)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsEuler2DVorticityOn ω₀ T S u ωv =
      (IsTransportSolutionOn u ω₀ T S ωv ∧
        ∀ t ∈ Ico 0 T,
          TauCeti.PDE.IsClassicalDivergenceFreeOn univ (u t) ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.scalarCurl2D (u t) x = ωv t x) := rfl

/-- Any 2D Euler vorticity PDE solution away from a singular set $S$ with a dense set of regular
trajectories satisfies the Lagrangian 2D Euler vorticity formulation on $[0, b]$ ($b < T$). -/
theorem IsEuler2DVorticityOn.toLagrangian {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T b : ℝ}
    {L : ℝ → ℝ} {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (heuler : IsEuler2DVorticityOn ω₀ T S u ωv)
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin 2) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S}) :
    IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv :=
  ⟨fun t ht ↦ heuler.2 t ⟨ht.1, ht.2.trans_lt hbT⟩,
    fun _ ht x ↦ eq_initial_along_particleFlow hu hbT heuler.1 hdense x ht⟩

/-- **Pointwise log-Hölder preservation for 2D Euler vorticity PDE solutions:**
for a solution $(u, \omega)$ of the 2D Euler vorticity PDE away from a singular set $S$ with
$u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$ ($b < T$) and dense regular initial points, the
pointwise log-Hölder coefficient of the vorticity is preserved along particle trajectories:
$$[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)}
  = [\omega_0]_{(\log(1/s))^{-\gamma}; x_0}.$$ -/
theorem logHolderCoeff_euler2D_eq {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (heuler : IsEuler2DVorticityOn ω₀ T S u ωv)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin 2) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ : ℝ} (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    logHolderCoeff γ (ωv t) (particleFlow hu x₀ t) = logHolderCoeff γ ω₀ x₀ :=
  logHolderCoeff_euler2D_lagrangian_eq hu (heuler.toLagrangian hu hbT hdense) hγ x₀ ht

/-- **Global spatial supremum conservation for 2D Euler vorticity PDE solutions.** -/
theorem iSup_logHolderCoeff_euler2D_eq {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T)
    (heuler : IsEuler2DVorticityOn ω₀ T S u ωv)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin 2) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (⨆ x : EuclideanSpace ℝ (Fin 2), logHolderCoeff γ (ωv t) x) =
      ⨆ x : EuclideanSpace ℝ (Fin 2), logHolderCoeff γ ω₀ x :=
  iSup_logHolderCoeff_euler2D_lagrangian_eq hu (heuler.toLagrangian hu hbT hdense) hγ ht

end Euler2D

/-! ### 5. Two-sided exponential bounds for pointwise $\beta$-Hölder coefficients -/

section HolderScalingBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Two-sided global Lipschitz exponential bounds for pointwise $\beta$-Hölder coefficients:**
for an $L^1$-Carathéodory–Lipschitz velocity field $u$ on $[0, b]$ with Lipschitz weight $L$ and
a transported profile $\theta(\varphi(x, t), t) = \theta_0(x)$, every $\beta > 0$ satisfies
$$[\theta_0]_{\beta; x_0} \exp\!\left(-\beta \int_0^t L(s)\,ds\right)
  \le [\theta(\cdot, t)]_{\beta; \varphi(x_0, t)}
  \le [\theta_0]_{\beta; x_0} \exp\!\left(\beta \int_0^t L(s)\,ds\right).$$ -/
theorem holderCoeff_transport_bounds {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    {θ₀ θt : E → ℝ} (hlag : ∀ x : E, θt (particleFlow hu x t) = θ₀ x)
    {β : ℝ} (hβ : 0 < β) (x₀ : E) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β θ₀ x₀ ≤
      holderCoeff β θt (particleFlow hu x₀ t) ∧
    holderCoeff β θt (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β θ₀ x₀ := by
  set I : ℝ := ∫ s in (0 : ℝ)..t, L s
  set μ : ℝ := Real.exp I
  have hμ_pos : 0 < μ := Real.exp_pos I
  let Φ : E ≃ E := particleFlowEquiv hu ht
  have hΦ_eq : Φ x₀ = particleFlow hu x₀ t := particleFlowEquiv_apply hu ht x₀
  have hcomp : θt ∘ Φ = θ₀ := by ext x; simp [Φ, hlag x]
  have hupper : ∀ x ∈ ball x₀ 1, dist (Φ x) (Φ x₀) ≤ μ * dist x x₀ := fun x _ ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    exact (particleFlow_biLipschitz_bounds hu ht x x₀).2
  have hlower : ∀ x ∈ ball x₀ 1, dist x x₀ ≤ μ * dist (Φ x) (Φ x₀) := fun x _ ↦ by
    simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
    have h1 := (particleFlow_biLipschitz_bounds hu ht x x₀).1
    rw [inv_mul_le_iff₀ hμ_pos] at h1
    linarith
  have hcover : ∀ r ∈ Ioo 0 (1 / max μ μ), ball (Φ x₀) r ⊆ Φ '' ball x₀ (max μ μ * r) := by
    intro r _ y hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [mem_ball] at hy ⊢
    rw [max_self]
    calc dist (Φ.symm y) x₀ ≤ μ * dist (Φ (Φ.symm y)) (Φ x₀) := by
          simp only [Φ, particleFlowEquiv_apply, dist_eq_norm]
          have h1 := (particleFlow_biLipschitz_bounds hu ht (Φ.symm y) x₀).1
          rw [inv_mul_le_iff₀ hμ_pos] at h1
          linarith
      _ = μ * dist y (Φ x₀) := by rw [Φ.apply_symm_apply]
      _ < μ * r := mul_lt_mul_of_pos_left hy hμ_pos
  have hbounds := holderCoeff_comp_bounds hβ hμ_pos hμ_pos zero_lt_one hupper hlower hcover θt
  rw [hcomp] at hbounds
  have hpow_pos : μ ^ β = Real.exp (β * I) := by rw [← Real.exp_mul, mul_comm]
  have hpow_neg : μ ^ (-β) = Real.exp (-β * I) := by rw [← Real.exp_mul, mul_comm]
  rw [hpow_neg, hpow_pos] at hbounds
  have hmul_cancel :
      ENNReal.ofReal (Real.exp (-β * I)) * ENNReal.ofReal (Real.exp (β * I)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp [ENNReal.ofReal_one]
  have hmul_cancel' :
      ENNReal.ofReal (Real.exp (β * I)) * ENNReal.ofReal (Real.exp (-β * I)) = 1 := by
    rw [mul_comm, hmul_cancel]
  constructor
  · calc ENNReal.ofReal (Real.exp (-β * I)) * holderCoeff β θ₀ x₀
      _ ≤ ENNReal.ofReal (Real.exp (-β * I)) *
            (ENNReal.ofReal (Real.exp (β * I)) * holderCoeff β θt (Φ x₀)) :=
          mul_le_mul_right hbounds.2 _
      _ = (ENNReal.ofReal (Real.exp (-β * I)) * ENNReal.ofReal (Real.exp (β * I))) *
            holderCoeff β θt (Φ x₀) := (mul_assoc _ _ _).symm
      _ = holderCoeff β θt (particleFlow hu x₀ t) := by rw [hmul_cancel, one_mul, hΦ_eq]
  · calc holderCoeff β θt (particleFlow hu x₀ t)
      _ = (ENNReal.ofReal (Real.exp (β * I)) * ENNReal.ofReal (Real.exp (-β * I))) *
            holderCoeff β θt (Φ x₀) := by rw [hmul_cancel', one_mul, hΦ_eq]
      _ = ENNReal.ofReal (Real.exp (β * I)) *
            (ENNReal.ofReal (Real.exp (-β * I)) * holderCoeff β θt (Φ x₀)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (β * I)) * holderCoeff β θ₀ x₀ :=
          mul_le_mul_right hbounds.1 _

/-- **Localized along-trajectory exponential bounds for pointwise $\beta$-Hölder coefficients:**
when the spatial Fréchet derivative $(s, x) \mapsto D_x u(s, x)$ is jointly continuous on
$[0, b] \times E$ and $u$ is globally $L^1$-Carathéodory–Lipschitz on $[0, b]$, the local
bi-Lipschitz distortion near $x_0$ is governed by $\int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds$:
$$[\theta_0]_{\beta; x_0} \exp\!\left(-\beta \int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds\right)
  \le [\theta(\cdot, t)]_{\beta; \varphi(x_0, t)}
  \le [\theta_0]_{\beta; x_0} \exp\!\left(\beta \int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds\right)$$
for every $\beta > 0$ and $t \in [0, b]$. -/
theorem holderCoeff_transport_local_bounds {u : ℝ → E → E} {b : ℝ} {L : ℝ → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    (hu_diff : ∀ s ∈ Icc 0 b, Differentiable ℝ (u s))
    (hdu_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) (Icc 0 b ×ˢ univ))
    {θ₀ θt : E → ℝ} (hlag : ∀ x : E, θt (particleFlow hu x t) = θ₀ x)
    {β : ℝ} (hβ : 0 < β) (x₀ : E) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β θ₀ x₀ ≤
      holderCoeff β θt (particleFlow hu x₀ t) ∧
    holderCoeff β θt (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β θ₀ x₀ := by
  let g : ℝ → ℝ := fun s ↦ ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖
  set J : ℝ := ∫ s in (0 : ℝ)..t, g s
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    (hdu_cont.comp (continuousOn_id.prodMk (continuousOn_particleFlow hu x₀))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)).norm
  have h_eps_bounds : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (Real.exp (-β * (J + ε * t))) * holderCoeff β θ₀ x₀ ≤
        holderCoeff β θt (particleFlow hu x₀ t) ∧
      holderCoeff β θt (particleFlow hu x₀ t) ≤
        ENNReal.ofReal (Real.exp (β * (J + ε * t))) * holderCoeff β θ₀ x₀ := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ s ∈ Icc 0 t, ∀ z : E,
        dist z (particleFlow hu x₀ s) < δ → ‖fderiv ℝ (u s) z‖ ≤ g s + ε := by
      have hopen : ∀ s ∈ Icc 0 t, ∃ r > 0, ∀ s' ∈ Icc 0 t, |s' - s| < r →
          ∀ z : E, dist z (particleFlow hu x₀ s) < r →
            ‖fderiv ℝ (u s') z - fderiv ℝ (u s) (particleFlow hu x₀ s)‖ < ε / 2 := by
        intro s hs
        have hcs := hdu_cont (s, particleFlow hu x₀ s) ⟨Icc_subset_Icc_right ht.2 hs, mem_univ _⟩
        rw [Metric.continuousWithinAt_iff] at hcs
        obtain ⟨r, hr, hball⟩ := hcs (ε / 2) (half_pos hε)
        refine ⟨r, hr, fun s' hs' hss' z hz ↦ ?_⟩
        have hmem : (s', z) ∈ Icc 0 b ×ˢ univ := ⟨Icc_subset_Icc_right ht.2 hs', mem_univ _⟩
        have hdist : dist (s', z) (s, particleFlow hu x₀ s) < r :=
          max_lt (by simpa [Real.dist_eq] using hss') hz
        simpa [dist_eq_norm] using hball hmem hdist
      have huc_φ : UniformContinuousOn (particleFlow hu x₀) (Icc 0 t) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          ((continuousOn_particleFlow hu x₀).mono (Icc_subset_Icc_right ht.2))
      have huc_du : ∀ s ∈ Icc 0 t, ∃ r > 0, ∀ s' ∈ Icc 0 t, |s' - s| < r →
          ∀ z : E, dist z (particleFlow hu x₀ s') < r →
            ‖fderiv ℝ (u s') z‖ ≤ g s' + ε := by
        intro s hs
        obtain ⟨r₁, hr₁, hball₁⟩ := hopen s hs
        rw [Metric.uniformContinuousOn_iff] at huc_φ
        obtain ⟨r₂, hr₂, hφ_uc⟩ := huc_φ (r₁ / 2) (half_pos hr₁)
        refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂, fun s' hs' hss' z hz ↦ ?_⟩
        have hφ_close : dist (particleFlow hu x₀ s') (particleFlow hu x₀ s) < r₁ / 2 :=
          hφ_uc s' hs' s hs (by simpa [Real.dist_eq] using lt_of_lt_of_le hss' (min_le_right _ _))
        have hz_close : dist z (particleFlow hu x₀ s) < r₁ := by
          calc dist z (particleFlow hu x₀ s)
            _ ≤ dist z (particleFlow hu x₀ s') +
                  dist (particleFlow hu x₀ s') (particleFlow hu x₀ s) :=
                dist_triangle _ _ _
            _ < r₁ / 2 + r₁ / 2 := add_lt_add (lt_of_lt_of_le hz (min_le_left _ _)) hφ_close
            _ = r₁ := add_halves r₁
        have hss'_lt : |s' - s| < r₁ :=
          (lt_of_lt_of_le hss' (min_le_left _ _)).trans (half_lt_self hr₁)
        have h1 := hball₁ s' hs' hss'_lt z hz_close
        have h2 := hball₁ s' hs' hss'_lt (particleFlow hu x₀ s') (hφ_close.trans (half_lt_self hr₁))
        have htri : ‖fderiv ℝ (u s') z - fderiv ℝ (u s') (particleFlow hu x₀ s')‖ < ε := by
          calc ‖fderiv ℝ (u s') z - fderiv ℝ (u s') (particleFlow hu x₀ s')‖
            _ = ‖(fderiv ℝ (u s') z - fderiv ℝ (u s) (particleFlow hu x₀ s)) -
                  (fderiv ℝ (u s') (particleFlow hu x₀ s') -
                    fderiv ℝ (u s) (particleFlow hu x₀ s))‖ := by abel_nf
            _ ≤ ‖fderiv ℝ (u s') z - fderiv ℝ (u s) (particleFlow hu x₀ s)‖ +
                  ‖fderiv ℝ (u s') (particleFlow hu x₀ s') -
                    fderiv ℝ (u s) (particleFlow hu x₀ s)‖ := norm_sub_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add h1 h2
            _ = ε := add_halves ε
        have hle : ‖fderiv ℝ (u s') z‖ ≤
            ‖fderiv ℝ (u s') (particleFlow hu x₀ s')‖ +
              ‖fderiv ℝ (u s') z - fderiv ℝ (u s') (particleFlow hu x₀ s')‖ := by
          simpa using norm_le_insert' (fderiv ℝ (u s') z) (fderiv ℝ (u s') (particleFlow hu x₀ s'))
        linarith
      choose r hr_pos hr_spec using huc_du
      have hcov : Icc 0 t ⊆ ⋃ (s : Icc 0 t), Metric.ball (s : ℝ) (r s s.2) := by
        intro s hs; exact mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hr_pos s hs)⟩
      obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
        (fun s : Icc 0 t ↦ Metric.ball (s : ℝ) (r s s.2))
        (fun _ ↦ isOpen_ball) hcov
      have hF_ne : F.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.1
        have := hF h0; simp [h] at this
      let δ : ℝ := F.inf' hF_ne (fun s : Icc 0 t ↦ r s.1 s.2)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hr_pos s.1 s.2
      refine ⟨δ, hδ_pos, fun s' hs' z hz ↦ ?_⟩
      obtain ⟨s, hsF, hs'_mem⟩ := mem_iUnion₂.mp (hF hs')
      have hδ_le : δ ≤ r s.1 s.2 := Finset.inf'_le (fun a : Icc 0 t ↦ r a.1 a.2) hsF
      exact hr_spec s.1 s.2 s' hs' (by simpa [Real.dist_eq] using hs'_mem) z (hz.trans_le hδ_le)
    set M_tot : ℝ := Real.exp (∫ s in (0 : ℝ)..t, L s)
    have hM_pos : 0 < M_tot := Real.exp_pos _
    set r₀ : ℝ := δ / (2 * M_tot)
    have hr₀_pos : 0 < r₀ := by positivity
    have hstay : ∀ x ∈ ball x₀ r₀, ∀ s ∈ Icc 0 t,
        dist (particleFlow hu x s) (particleFlow hu x₀ s) < δ := by
      intro x hx s hs
      have hsb : s ∈ Icc 0 b := Icc_subset_Icc_right ht.2 hs
      have hle_int : (∫ τ in (0 : ℝ)..s, L τ) ≤ ∫ τ in (0 : ℝ)..t, L τ :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hu.ae_nonneg)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr
            hu.integrableOn_bound |>.mono_set
            (by rw [uIcc_of_le hu.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
      have hbd := (particleFlow_biLipschitz_bounds hu hsb x x₀).2
      rw [mem_ball, dist_eq_norm] at hx
      rw [dist_eq_norm]
      calc ‖particleFlow hu x s - particleFlow hu x₀ s‖
        _ ≤ Real.exp (∫ τ in (0 : ℝ)..s, L τ) * ‖x - x₀‖ := hbd
        _ ≤ M_tot * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_int) (norm_nonneg _)
        _ < M_tot * r₀ := mul_lt_mul_of_pos_left hx hM_pos
        _ = δ / 2 := by dsimp only [r₀]; field_simp [hM_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hloc_lip : ∀ x ∈ ball x₀ r₀, ∀ s ∈ Icc 0 t,
        ‖u s (particleFlow hu x s) - u s (particleFlow hu x₀ s)‖ ≤
          (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖ := by
      intro x hx s hs
      have hsb : s ∈ Icc 0 b := Icc_subset_Icc_right ht.2 hs
      have hconv : Convex ℝ (ball (particleFlow hu x₀ s) δ) := convex_ball _ _
      have hmem1 : particleFlow hu x s ∈ ball (particleFlow hu x₀ s) δ := hstay x hx s hs
      have hmem2 : particleFlow hu x₀ s ∈ ball (particleFlow hu x₀ s) δ := mem_ball_self hδ_pos
      have hbd : ∀ z ∈ ball (particleFlow hu x₀ s) δ, ‖fderiv ℝ (u s) z‖ ≤ g s + ε :=
        fun z hz ↦ hδ s hs z hz
      exact hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hu_diff s hsb) z) hbd hmem2 hmem1
    set L_loc : ℝ := Real.exp (J + ε * t)
    have hL_loc_pos : 0 < L_loc := Real.exp_pos _
    have hint_gε : IntegrableOn (fun s ↦ g s + ε) (Icc 0 t) :=
      (((hg_cont.mono (Icc_subset_Icc_right ht.2)).add continuousOn_const).integrableOn_Icc)
    have hint_val : (∫ s in (0 : ℝ)..t, (g s + ε)) = J + ε * t := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hg_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hupper_loc : ∀ x ∈ ball x₀ r₀,
        dist (particleFlow hu x t) (particleFlow hu x₀ t) ≤ L_loc * dist x x₀ := by
      intro x hx
      rw [dist_eq_norm, dist_eq_norm]
      have hcont_d : ContinuousOn
          (fun s ↦ ‖particleFlow hu x s - particleFlow hu x₀ s‖) (Icc 0 t) :=
        (((continuousOn_particleFlow hu x).sub (continuousOn_particleFlow hu x₀)).norm).mono
          (Icc_subset_Icc_right ht.2)
      have hgr : ∀ r ∈ Icc 0 t,
          ‖particleFlow hu x r - particleFlow hu x₀ r‖ ≤
            ‖x - x₀‖ +
              ∫ s in (0 : ℝ)..r, (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖ := by
        intro r hr
        have hrb : r ∈ Icc 0 b := Icc_subset_Icc_right ht.2 hr
        have h1 := particleFlow_eq_add_intervalIntegral hu x hrb
        have h2 := particleFlow_eq_add_intervalIntegral hu x₀ hrb
        have hi_x : IntervalIntegrable (fun s ↦ u s (particleFlow hu x s)) volume 0 r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hu.integrableOn_comp (hu.continuousOn_forwardSol x)).mono_set
              (Icc_subset_Icc_right hrb.2))
        have hi_x0 : IntervalIntegrable (fun s ↦ u s (particleFlow hu x₀ s)) volume 0 r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hu.integrableOn_comp (hu.continuousOn_forwardSol x₀)).mono_set
              (Icc_subset_Icc_right hrb.2))
        have hdiff : particleFlow hu x r - particleFlow hu x₀ r =
            (x - x₀) +
              ∫ s in (0 : ℝ)..r, (u s (particleFlow hu x s) - u s (particleFlow hu x₀ s)) := by
          rw [h1, h2, intervalIntegral.integral_sub hi_x hi_x0]; abel
        have hcont_rhs : ContinuousOn
            (fun s ↦ (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖) (Icc 0 r) :=
          (((hg_cont.add continuousOn_const).mono (Icc_subset_Icc_right hrb.2)).mul
            (hcont_d.mono (Icc_subset_Icc_right hr.2)))
        calc ‖particleFlow hu x r - particleFlow hu x₀ r‖
          _ ≤ ‖x - x₀‖ +
                ‖∫ s in (0 : ℝ)..r, (u s (particleFlow hu x s) - u s (particleFlow hu x₀ s))‖ := by
              rw [hdiff]; exact norm_add_le _ _
          _ ≤ ‖x - x₀‖ +
                ∫ s in (0 : ℝ)..r, (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖ := by
              gcongr
              refine intervalIntegral.norm_integral_le_of_norm_le hr.1
                (Eventually.of_forall fun s hs ↦ hloc_lip x hx s ⟨hs.1.le, hs.2.trans hr.2⟩)
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
                  hcont_rhs.integrableOn_Icc)
      have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_d hint_gε
        (Eventually.of_forall fun s ↦ by dsimp only [g]; positivity) hgr t ⟨ht.1, le_rfl⟩
      rw [hint_val, mul_comm] at hres
      exact hres
    have hlower_loc : ∀ x ∈ ball x₀ r₀,
        dist x x₀ ≤ L_loc * dist (particleFlow hu x t) (particleFlow hu x₀ t) := by
      intro x hx
      rw [dist_eq_norm, dist_eq_norm]
      have hcont_d : ContinuousOn
          (fun s ↦ ‖particleFlow hu x s - particleFlow hu x₀ s‖) (Icc 0 t) :=
        (((continuousOn_particleFlow hu x).sub (continuousOn_particleFlow hu x₀)).norm).mono
          (Icc_subset_Icc_right ht.2)
      have hgr : ∀ r ∈ Icc 0 t,
          ‖particleFlow hu x r - particleFlow hu x₀ r‖ ≤
            ‖particleFlow hu x t - particleFlow hu x₀ t‖ +
              ∫ s in r..t, (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖ := by
        intro r hr
        have hrb : r ∈ Icc 0 b := Icc_subset_Icc_right ht.2 hr
        have hi_x : IntegrableOn (fun s ↦ u s (particleFlow hu x s)) (Icc 0 t) :=
          (hu.integrableOn_comp (hu.continuousOn_forwardSol x)).mono_set
            (Icc_subset_Icc_right ht.2)
        have hi_x0 : IntegrableOn (fun s ↦ u s (particleFlow hu x₀ s)) (Icc 0 t) :=
          (hu.integrableOn_comp (hu.continuousOn_forwardSol x₀)).mono_set
            (Icc_subset_Icc_right ht.2)
        have hsub_eq : ∀ z : E,
            particleFlow hu z r =
              particleFlow hu z t - ∫ s in r..t, u s (particleFlow hu z s) := fun z ↦ by
          have hz_int : IntegrableOn (fun s ↦ u s (particleFlow hu z s)) (Icc 0 t) :=
            (hu.integrableOn_comp (hu.continuousOn_forwardSol z)).mono_set
              (Icc_subset_Icc_right ht.2)
          have h1 := particleFlow_eq_add_intervalIntegral hu z hrb
          have h2 := particleFlow_eq_add_intervalIntegral hu z ht
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
              (hz_int.mono_set (Icc_subset_Icc_right hr.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
              (hz_int.mono_set (Icc_subset_Icc_left hr.1)))
          rw [h2, ← hadj, h1]; abel
        have hdiff : particleFlow hu x r - particleFlow hu x₀ r =
            (particleFlow hu x t - particleFlow hu x₀ t) -
              ∫ s in r..t, (u s (particleFlow hu x s) - u s (particleFlow hu x₀ s)) := by
          rw [hsub_eq x, hsub_eq x₀,
            intervalIntegral.integral_sub
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
                (hi_x.mono_set (Icc_subset_Icc_left hr.1)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
                (hi_x0.mono_set (Icc_subset_Icc_left hr.1)))]
          abel
        have hcont_rhs : ContinuousOn
            (fun s ↦ (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖) (Icc r t) :=
          (((hg_cont.add continuousOn_const).mono (Icc_subset_Icc hr.1 ht.2)).mul
            (hcont_d.mono (Icc_subset_Icc_left hr.1)))
        calc ‖particleFlow hu x r - particleFlow hu x₀ r‖
          _ ≤ ‖particleFlow hu x t - particleFlow hu x₀ t‖ +
                ‖∫ s in r..t, (u s (particleFlow hu x s) - u s (particleFlow hu x₀ s))‖ := by
              rw [hdiff]; exact norm_sub_le _ _
          _ ≤ ‖particleFlow hu x t - particleFlow hu x₀ t‖ +
                ∫ s in r..t, (g s + ε) * ‖particleFlow hu x s - particleFlow hu x₀ s‖ := by
              gcongr
              refine intervalIntegral.norm_integral_le_of_norm_le hr.2
                (Eventually.of_forall fun s hs ↦ hloc_lip x hx s ⟨hr.1.trans hs.1.le, hs.2⟩)
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
                  hcont_rhs.integrableOn_Icc)
      have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hcont_d hint_gε
        (Eventually.of_forall fun s ↦ by dsimp only [g]; positivity) hgr 0 ⟨le_rfl, ht.1⟩
      rw [particleFlow_zero, particleFlow_zero, hint_val, mul_comm] at hres
      exact hres
    let Φ : E ≃ E := particleFlowEquiv hu ht
    have hΦ_eq : Φ x₀ = particleFlow hu x₀ t := particleFlowEquiv_apply hu ht x₀
    have hcomp : θt ∘ Φ = θ₀ := by ext x; simp [Φ, hlag x]
    set r_eff : ℝ := min r₀ (r₀ * L_loc / M_tot)
    have hr_eff_pos : 0 < r_eff := lt_min hr₀_pos (by positivity)
    have hcover : ∀ r ∈ Ioo 0 (r_eff / max L_loc L_loc),
        ball (Φ x₀) r ⊆ Φ '' ball x₀ (max L_loc L_loc * r) := by
      intro r hr y hy
      rw [max_self] at hr ⊢
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      have hx_in_r0 : Φ.symm y ∈ ball x₀ r₀ := by
        rw [mem_ball] at hy ⊢
        have hglobal : dist (Φ.symm y) x₀ ≤ M_tot * dist y (Φ x₀) := by
          have h1 := (particleFlow_biLipschitz_bounds hu ht (Φ.symm y) x₀).1
          rw [inv_mul_le_iff₀ hM_pos] at h1
          have h2 : ‖Φ.symm y - x₀‖ ≤
              M_tot * ‖particleFlow hu (Φ.symm y) t - particleFlow hu x₀ t‖ := by linarith
          have h3 : particleFlow hu (Φ.symm y) t = y := by
            rw [← particleFlowEquiv_apply hu ht]; exact Φ.apply_symm_apply y
          rw [h3, ← hΦ_eq] at h2
          simpa only [dist_eq_norm] using h2
        have hr_bound : r < r₀ / M_tot := by
          have h1 : r_eff ≤ r₀ * L_loc / M_tot := min_le_right _ _
          calc r < r_eff / L_loc := hr.2
            _ ≤ (r₀ * L_loc / M_tot) / L_loc := div_le_div_of_nonneg_right h1 hL_loc_pos.le
            _ = r₀ / M_tot := by field_simp [hM_pos.ne', hL_loc_pos.ne']
        calc dist (Φ.symm y) x₀ ≤ M_tot * dist y (Φ x₀) := hglobal
          _ < M_tot * r := mul_lt_mul_of_pos_left hy hM_pos
          _ < M_tot * (r₀ / M_tot) := mul_lt_mul_of_pos_left hr_bound hM_pos
          _ = r₀ := mul_div_cancel₀ r₀ hM_pos.ne'
      rw [mem_ball] at hy ⊢
      calc dist (Φ.symm y) x₀ ≤ L_loc * dist (Φ (Φ.symm y)) (Φ x₀) := by
            simpa only [Φ, particleFlowEquiv_apply] using hlower_loc (Φ.symm y) hx_in_r0
        _ = L_loc * dist y (Φ x₀) := by rw [Φ.apply_symm_apply]
        _ < L_loc * r := mul_lt_mul_of_pos_left hy hL_loc_pos
    have hbounds := holderCoeff_comp_bounds hβ hL_loc_pos hL_loc_pos hr_eff_pos
      (fun x hx ↦ by
        simpa only [Φ, particleFlowEquiv_apply] using
          hupper_loc x (ball_subset_ball (min_le_left _ _) hx))
      (fun x hx ↦ by
        simpa only [Φ, particleFlowEquiv_apply] using
          hlower_loc x (ball_subset_ball (min_le_left _ _) hx))
      hcover θt
    rw [hcomp] at hbounds
    have hpow_pos : L_loc ^ β = Real.exp (β * (J + ε * t)) := by rw [← Real.exp_mul, mul_comm]
    have hpow_neg : L_loc ^ (-β) = Real.exp (-β * (J + ε * t)) := by rw [← Real.exp_mul, mul_comm]
    rw [hpow_neg, hpow_pos] at hbounds
    have hmul_cancel :
        ENNReal.ofReal (Real.exp (-β * (J + ε * t))) *
          ENNReal.ofReal (Real.exp (β * (J + ε * t))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp [ENNReal.ofReal_one]
    have hmul_cancel' :
        ENNReal.ofReal (Real.exp (β * (J + ε * t))) *
          ENNReal.ofReal (Real.exp (-β * (J + ε * t))) = 1 := by
      rw [mul_comm, hmul_cancel]
    constructor
    · calc ENNReal.ofReal (Real.exp (-β * (J + ε * t))) * holderCoeff β θ₀ x₀
        _ ≤ ENNReal.ofReal (Real.exp (-β * (J + ε * t))) *
              (ENNReal.ofReal (Real.exp (β * (J + ε * t))) * holderCoeff β θt (Φ x₀)) :=
            mul_le_mul_right hbounds.2 _
        _ = (ENNReal.ofReal (Real.exp (-β * (J + ε * t))) *
              ENNReal.ofReal (Real.exp (β * (J + ε * t)))) * holderCoeff β θt (Φ x₀) :=
            (mul_assoc _ _ _).symm
        _ = holderCoeff β θt (particleFlow hu x₀ t) := by rw [hmul_cancel, one_mul, hΦ_eq]
    · calc holderCoeff β θt (particleFlow hu x₀ t)
        _ = (ENNReal.ofReal (Real.exp (β * (J + ε * t))) *
              ENNReal.ofReal (Real.exp (-β * (J + ε * t)))) * holderCoeff β θt (Φ x₀) := by
            rw [hmul_cancel', one_mul, hΦ_eq]
        _ = ENNReal.ofReal (Real.exp (β * (J + ε * t))) *
              (ENNReal.ofReal (Real.exp (-β * (J + ε * t))) * holderCoeff β θt (Φ x₀)) :=
            mul_assoc _ _ _
        _ ≤ ENNReal.ofReal (Real.exp (β * (J + ε * t))) * holderCoeff β θ₀ x₀ :=
            mul_le_mul_right hbounds.1 _
  constructor
  · have htend : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal (Real.exp (-β * (J + ε * t))) * holderCoeff β θ₀ x₀)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-β * J)) * holderCoeff β θ₀ x₀)) := by
      by_cases htop : holderCoeff β θ₀ x₀ = ⊤
      · rw [htop]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      · have hcont_exp : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (-β * (J + ε * t)))) :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
        have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (-β * (J + ε * t))))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-β * J)))) := by
          simpa using (hcont_exp.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ENNReal.Tendsto.mul_const h1 (Or.inr htop)
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_eps_bounds ε hε).1)
  · have htend : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal (Real.exp (β * (J + ε * t))) * holderCoeff β θ₀ x₀)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (β * J)) * holderCoeff β θ₀ x₀)) := by
      by_cases htop : holderCoeff β θ₀ x₀ = ⊤
      · rw [htop]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      · have hcont_exp : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (β * (J + ε * t)))) :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
        have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (β * (J + ε * t))))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (β * J)))) := by
          simpa using (hcont_exp.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ENNReal.Tendsto.mul_const h1 (Or.inr htop)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_eps_bounds ε hε).2)

/-- **Global Lipschitz exponential bounds for pointwise $\beta$-Hölder coefficients of Lagrangian
2D Euler vorticity:** for a Lagrangian solution $(u, \omega)$ of the 2D Euler vorticity system
with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$, every $\beta > 0$ and $t \in [0, b]$ satisfy
$$[\omega_0]_{\beta; x_0} \exp\!\left(-\beta \int_0^t L(s)\,ds\right)
  \le [\omega(\cdot, t)]_{\beta; \varphi(x_0, t)}
  \le [\omega_0]_{\beta; x_0} \exp\!\left(\beta \int_0^t L(s)\,ds\right).$$ -/
theorem holderCoeff_euler2D_lagrangian_bounds {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {b : ℝ}
    {L : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    (heuler : IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv)
    {β : ℝ} (hβ : 0 < β) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β ω₀ x₀ ≤
      holderCoeff β (ωv t) (particleFlow hu x₀ t) ∧
    holderCoeff β (ωv t) (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β ω₀ x₀ :=
  holderCoeff_transport_bounds hu ht (heuler.2 t ht) hβ x₀

/-- **Localized along-trajectory exponential bounds for pointwise $\beta$-Hölder coefficients of
Lagrangian 2D Euler vorticity:** for a Lagrangian solution $(u, \omega)$ of the 2D Euler vorticity
system with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^2))$ and jointly continuous spatial Jacobian
$(s, x) \mapsto D_x u(s, x)$ on $[0, b] \times \mathbb{R}^2$, every $\beta > 0$ and $t \in [0, b]$
satisfy
$$[\omega_0]_{\beta; x_0} \exp\!\left(-\beta \int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds\right)
  \le [\omega(\cdot, t)]_{\beta; \varphi(x_0, t)}
  \le [\omega_0]_{\beta; x_0} \exp\!\left(\beta \int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds\right).$$
-/
theorem holderCoeff_euler2D_lagrangian_local_bounds {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {b : ℝ}
    {L : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) {t : ℝ} (ht : t ∈ Icc 0 b)
    (hdu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (u p.1) p.2)
      (Icc 0 b ×ˢ univ))
    (heuler : IsLagrangianEuler2DVorticityOn ω₀ b u hu ωv)
    {β : ℝ} (hβ : 0 < β) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β ω₀ x₀ ≤
      holderCoeff β (ωv t) (particleFlow hu x₀ t) ∧
    holderCoeff β (ωv t) (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β ω₀ x₀ :=
  holderCoeff_transport_local_bounds hu ht
    (fun s hs ↦ differentiableOn_univ.mp (heuler.1 s hs).1.differentiableOn)
    hdu_cont (heuler.2 t ht) hβ x₀

/-- **Global Lipschitz exponential bounds for pointwise $\beta$-Hölder coefficients of 2D Euler
vorticity PDE solutions** away from a singular set $S$ with dense regular initial points. -/
theorem holderCoeff_euler2D_bounds {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T) {t : ℝ} (ht : t ∈ Icc 0 b)
    (heuler : IsEuler2DVorticityOn ω₀ T S u ωv)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin 2) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {β : ℝ} (hβ : 0 < β) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β ω₀ x₀ ≤
      holderCoeff β (ωv t) (particleFlow hu x₀ t) ∧
    holderCoeff β (ωv t) (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, L s)) * holderCoeff β ω₀ x₀ :=
  holderCoeff_euler2D_lagrangian_bounds hu ht (heuler.toLagrangian hu hbT hdense) hβ x₀

/-- **Localized along-trajectory exponential bounds for pointwise $\beta$-Hölder coefficients of
2D Euler vorticity PDE solutions** away from a singular set $S$ with dense regular initial points
and jointly continuous spatial Jacobian $(s, x) \mapsto D_x u(s, x)$ on
$[0, b] \times \mathbb{R}^2$. -/
theorem holderCoeff_euler2D_local_bounds {ω₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T b : ℝ} {L : ℝ → ℝ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ωv : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ODE.IsCaratheodoryLipschitzOn u 0 b L) (hbT : b < T) {t : ℝ} (ht : t ∈ Icc 0 b)
    (hdu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (u p.1) p.2)
      (Icc 0 b ×ˢ univ))
    (heuler : IsEuler2DVorticityOn ω₀ T S u ωv)
    (hdense : Dense {x : EuclideanSpace ℝ (Fin 2) | ∀ s ∈ Ioc 0 b, (s, particleFlow hu x s) ∉ S})
    {β : ℝ} (hβ : 0 < β) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (Real.exp (-β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β ω₀ x₀ ≤
      holderCoeff β (ωv t) (particleFlow hu x₀ t) ∧
    holderCoeff β (ωv t) (particleFlow hu x₀ t) ≤
      ENNReal.ofReal (Real.exp (β * ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (u s) (particleFlow hu x₀ s)‖)) *
        holderCoeff β ω₀ x₀ :=
  holderCoeff_euler2D_lagrangian_local_bounds hu ht hdu_cont
    (heuler.toLagrangian hu hbT hdense) hβ x₀

end HolderScalingBounds

end Papers.arxiv_2104_11484
