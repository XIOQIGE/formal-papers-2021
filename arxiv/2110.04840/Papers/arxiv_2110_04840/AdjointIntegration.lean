module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integration Approach to First-Order Adjoint Sensitivity and Matrix-Exponential Analysis

This module formalizes Appendix A.1.2 (integration approach to first-order adjoint sensitivity)
and Appendix A.1.3 (corollary of first-order gradient propagation) of `arXiv:2110.04840v1`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_04840.matrixAdjoint_state_ibp` and
  `Papers.arxiv_2110_04840.matrixAdjoint_state_ibp_ae`: Bochner integration-by-parts
  identities for an operator adjoint trajectory and a state trajectory (both pointwise
  differentiable in Banach spaces and absolutely continuous with almost-everywhere derivatives in
  finite dimensions).
* `Papers.arxiv_2110_04840.integration_approach_adjoint_sensitivity` and
  `Papers.arxiv_2110_04840.integration_approach_adjoint_sensitivity_ae`: Non-circular proofs of
  the first-order adjoint sensitivity integral identity via integration by parts, parametric
  differentiation under the integral sign (dominated convergence), and almost-everywhere
  cancellation.
* `Papers.arxiv_2110_04840.expMatrixAdjoint` and
  `Papers.arxiv_2110_04840.relativeGradientMatrix`: Bochner-integral matrix-exponential adjoint
  $\bm{A}(t) = -\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$ and relative gradient matrix
  $\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$.
* `Papers.arxiv_2110_04840.noncommutingJacobian`,
  `Papers.arxiv_2110_04840.expMatrixAdjoint_noncommuting_counterexample`, and
  `Papers.arxiv_2110_04840.relativeGradientMatrix_noncommuting_counterexample`: Exact
  counterexamples for a smooth affine $2 \times 2$ non-commuting Jacobian showing that the
  matrix-exponential formula fails both the matrix adjoint ODE and the relative gradient state
  transition identity when $\bm{J}_h(\tau)$ does not commute with its integral.
* `Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_of_commute`,
  `Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_of_pairwise_commute`,
  `Papers.arxiv_2110_04840.hasDerivAt_expMatrixAdjoint_const`, and
  `Papers.arxiv_2110_04840.relativeGradientMatrix_eq_stateTransition_of_commute`: Sharp
  repaired matrix-exponential adjoint ODE and state-transition formulas under commutativity.

## Source correspondence

* Appendix A.1.2 (Eqs. (35)–(42)):
  `matrixAdjoint_state_ibp`, `matrixAdjoint_state_ibp_ae`,
  `integration_approach_adjoint_sensitivity`, `integration_approach_adjoint_sensitivity_ae`.
* Appendix A.1.2–A.1.3 (Eqs. (33)–(34), (43)–(44)):
  `expMatrixAdjoint`, `expMatrixAdjoint_terminal`, `relativeGradientMatrix`,
  `relativeGradientMatrix_terminal`, `relativeGradientMatrix_eq_neg_expMatrixAdjoint`,
  `expMatrixAdjoint_noncommuting_counterexample`,
  `relativeGradientMatrix_noncommuting_counterexample`,
  `hasDerivAt_expMatrixAdjoint_of_commute`, `hasDerivAt_expMatrixAdjoint_of_pairwise_commute`,
  `hasDerivAt_expMatrixAdjoint_const`, `relativeGradientMatrix_eq_stateTransition_of_commute`.

## Formalization notes

* In `arXiv:2110.04840v1`, Appendix A.1.2 (`main.tex` lines 2619–2627, Eqs. (33)–(34)) claims that
  $\bm{A}(t) = -\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$ satisfies
  $\frac{d\bm{A}}{dt}(t) = -\bm{A}(t)\bm{J}_h(t)$ almost everywhere without a commutativity
  assumption, and Appendix A.1.3 (`main.tex` lines 2679–2684, Eqs. (43)–(44)) deduces
  $\frac{d\bm{h}_T}{d\bm{h}_t} = \exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$ in general.
  Both claims fail for non-commuting time-varying Jacobians (where the true solution requires the
  time-ordered exponential / Magnus series), as demonstrated by the smooth affine $2 \times 2$
  counterexamples `expMatrixAdjoint_noncommuting_counterexample` and
  `relativeGradientMatrix_noncommuting_counterexample`. The sharp sufficient condition
  $\mathrm{Commute}\!\left(\int_T^t \bm{J}_h(\tau)\,d\tau, \bm{J}_h(t)\right)$ (including
  autonomous and pairwise commuting systems) is proved in
  `hasDerivAt_expMatrixAdjoint_of_commute` and
  `relativeGradientMatrix_eq_stateTransition_of_commute`.
-/

public section

namespace Papers.arxiv_2110_04840

section IntegrationApproach

variable {E Θ Φ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

private lemma clm_integrand_cancel (A Jh : E →L[ℝ] E) (Jθ : Θ →L[ℝ] E)
    (Dφθ : Φ →L[ℝ] Θ) (Sφ : Φ →L[ℝ] E) :
    A.comp (Jθ.comp Dφθ + Jh.comp Sφ) + (-A.comp Jh).comp Sφ = A.comp (Jθ.comp Dφθ) := by
  ext x
  simp

/-- Continuous bilinear pairing of two absolutely continuous curves on an interval is again
absolutely continuous on that interval. -/
private lemma absolutelyContinuousOnInterval_bilin {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ B (f t) (g t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf hg ⊢
  obtain ⟨Cf, hCf⟩ := (absolutelyContinuousOnInterval_iff f a b).mpr hf |>.exists_bound
  obtain ⟨Cg, hCg⟩ := (absolutelyContinuousOnInterval_iff g a b).mpr hg |>.exists_bound
  set M : ℝ := max (‖B‖ * max Cf 0) (‖B‖ * max Cg 0) + 1
  have hMpos : 0 < M := by positivity
  intro ε hε
  obtain ⟨δf, hδf_pos, hδf⟩ := hf (ε / (2 * M)) (by positivity)
  obtain ⟨δg, hδg_pos, hδg⟩ := hg (ε / (2 * M)) (by positivity)
  refine ⟨min δf δg, lt_min hδf_pos hδg_pos, fun E hE hlen ↦ ?_⟩
  have hsf := hδf E hE (lt_of_lt_of_le hlen (min_le_left _ _))
  have hsg := hδg E hE (lt_of_lt_of_le hlen (min_le_right _ _))
  have hstep : ∀ i ∈ Finset.range E.1,
      dist (B (f (E.2 i).1) (g (E.2 i).1)) (B (f (E.2 i).2) (g (E.2 i).2)) ≤
        M * dist (g (E.2 i).1) (g (E.2 i).2) + M * dist (f (E.2 i).1) (f (E.2 i).2) := by
    intro i hi
    have hmem := hE.1 i hi
    have hx1 : (E.2 i).1 ∈ Set.uIcc a b := hmem.1
    have hx2 : (E.2 i).2 ∈ Set.uIcc a b := hmem.2
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hdecomp : B (f (E.2 i).1) (g (E.2 i).1) - B (f (E.2 i).2) (g (E.2 i).2) =
        B (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2) +
          B (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2) := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [hdecomp]
    have h1 : ‖B (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)‖ ≤
        M * ‖g (E.2 i).1 - g (E.2 i).2‖ := by
      calc ‖B (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)‖
          ≤ ‖B‖ * ‖f (E.2 i).1‖ * ‖g (E.2 i).1 - g (E.2 i).2‖ := B.le_opNorm₂ _ _
        _ ≤ (‖B‖ * max Cf 0) * ‖g (E.2 i).1 - g (E.2 i).2‖ := by
            gcongr
            exact (hCf _ hx1).trans (le_max_left _ _)
        _ ≤ M * ‖g (E.2 i).1 - g (E.2 i).2‖ := by
            gcongr
            exact (le_max_left _ _).trans (by linarith)
    have h2 : ‖B (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)‖ ≤
        M * ‖f (E.2 i).1 - f (E.2 i).2‖ := by
      calc ‖B (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)‖
          ≤ ‖B‖ * ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ := B.le_opNorm₂ _ _
        _ = ‖B‖ * ‖g (E.2 i).2‖ * ‖f (E.2 i).1 - f (E.2 i).2‖ := by ring
        _ ≤ (‖B‖ * max Cg 0) * ‖f (E.2 i).1 - f (E.2 i).2‖ := by
            gcongr
            exact (hCg _ hx2).trans (le_max_left _ _)
        _ ≤ M * ‖f (E.2 i).1 - f (E.2 i).2‖ := by
            gcongr
            exact (le_max_right _ _).trans (by linarith)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  calc ∑ i ∈ Finset.range E.1,
        dist (B (f (E.2 i).1) (g (E.2 i).1)) (B (f (E.2 i).2) (g (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1,
          (M * dist (g (E.2 i).1) (g (E.2 i).2) + M * dist (f (E.2 i).1) (f (E.2 i).2)) :=
        Finset.sum_le_sum hstep
    _ = M * (∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)) +
          M * (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < M * (ε / (2 * M)) + M * (ε / (2 * M)) := by gcongr
    _ = ε := by field_simp; ring

/-- Bochner integration by parts for an operator adjoint trajectory `A` and a state trajectory
`h` on `[t₀, T]` in a Banach space:
$\bm{A}(T)\bm{h}(T) - \bm{A}(t_0)\bm{h}(t_0) =
\int_{t_0}^T \bm{A}(t)\bm{h}'(t)\,dt + \int_{t_0}^T \bm{A}'(t)\bm{h}(t)\,dt$. -/
theorem matrixAdjoint_state_ibp [CompleteSpace E]
    {A A' : ℝ → E →L[ℝ] E} {h h' : ℝ → E} {t₀ T : ℝ}
    (hA : ∀ t ∈ Set.uIcc t₀ T, HasDerivAt A (A' t) t)
    (hh : ∀ t ∈ Set.uIcc t₀ T, HasDerivAt h (h' t) t)
    (hint1 : IntervalIntegrable (fun t ↦ A t (h' t)) MeasureTheory.volume t₀ T)
    (hint2 : IntervalIntegrable (fun t ↦ A' t (h t)) MeasureTheory.volume t₀ T) :
    A T (h T) - A t₀ (h t₀) =
      (∫ t in t₀..T, A t (h' t)) + (∫ t in t₀..T, A' t (h t)) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ T,
      HasDerivAt (fun s ↦ A s (h s)) (A t (h' t) + A' t (h t)) t := by
    intro t ht
    simpa [add_comm] using (hA t ht).clm_apply (hh t ht)
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)).symm

/-- Bochner integration by parts in finite dimensions for absolutely continuous curves `A` and `h`
differentiable almost everywhere on `Set.uIoc t₀ T` (covering Lipschitz / ReLU dynamics):
$\bm{A}(T)\bm{h}(T) - \bm{A}(t_0)\bm{h}(t_0) =
\int_{t_0}^T \bm{A}(t)\bm{h}'(t)\,dt + \int_{t_0}^T \bm{A}'(t)\bm{h}(t)\,dt$. -/
theorem matrixAdjoint_state_ibp_ae [FiniteDimensional ℝ E]
    {A A' : ℝ → E →L[ℝ] E} {h h' : ℝ → E} {t₀ T : ℝ}
    (hA_ac : AbsolutelyContinuousOnInterval A t₀ T)
    (hh_ac : AbsolutelyContinuousOnInterval h t₀ T)
    (hA_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T → HasDerivAt A (A' t) t)
    (hh_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T → HasDerivAt h (h' t) t)
    (hint1 : IntervalIntegrable (fun t ↦ A t (h' t)) MeasureTheory.volume t₀ T)
    (hint2 : IntervalIntegrable (fun t ↦ A' t (h t)) MeasureTheory.volume t₀ T) :
    A T (h T) - A t₀ (h t₀) =
      (∫ t in t₀..T, A t (h' t)) + (∫ t in t₀..T, A' t (h t)) := by
  have hAh_ac : AbsolutelyContinuousOnInterval (fun t ↦ A t (h t)) t₀ T :=
    absolutelyContinuousOnInterval_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hA_ac hh_ac
  have hAh_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T →
      HasDerivAt (fun s ↦ A s (h s)) (A t (h' t) + A' t (h t)) t := by
    filter_upwards [hA_ae, hh_ae] with t hAt hht ht
    simpa [add_comm] using (hAt ht).clm_apply (hht ht)
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact (hAh_ac.integral_eq_sub_of_ae_hasDerivAt hAh_ae).symm

/-- Integration approach to the first-order adjoint sensitivity equation:
1. applies Bochner integration by parts (`matrixAdjoint_state_ibp`) to the parametric trajectory
   family `h φ` for every parameter `φ ∈ s` in a neighborhood of `φ₀`;
2. differentiates both sides with respect to `φ` at `φ₀`, justifying the exchange of Fréchet
   differentiation and Bochner integration via the dominated convergence theorem
   (`hasFDerivAt_integral_of_dominated_loc_of_lip_interval`);
3. substitutes the almost-everywhere sensitivity chain rule and matrix adjoint ODE to cancel the
   $\bm{J}_h$ terms and yield
   $\bm{A}(T)S_\phi(T) - \bm{A}(t_0)S_\phi(t_0) =
   \int_{t_0}^T \bm{A}(t)\bm{J}_\theta(t)D_\phi\theta\,dt$. -/
theorem integration_approach_adjoint_sensitivity [CompleteSpace E]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E} {Dφθ : Φ →L[ℝ] Θ}
    {A A' : ℝ → E →L[ℝ] E} {h ht : Φ → ℝ → E}
    {Sφ Sφ' : ℝ → Φ →L[ℝ] E} {bound₁ bound₂ : ℝ → ℝ}
    {s : Set Φ} {φ₀ : Φ} {t₀ T : ℝ}
    (hs : s ∈ nhds φ₀)
    (hA : ∀ t ∈ Set.uIcc t₀ T, HasDerivAt A (A' t) t)
    (hh : ∀ φ ∈ s, ∀ t ∈ Set.uIcc t₀ T, HasDerivAt (h φ) (ht φ t) t)
    (hint1 : ∀ φ ∈ s, IntervalIntegrable (fun t ↦ A t (ht φ t)) MeasureTheory.volume t₀ T)
    (hint2 : ∀ φ ∈ s, IntervalIntegrable (fun t ↦ A' t (h φ t)) MeasureTheory.volume t₀ T)
    (hS_T : HasFDerivAt (fun φ ↦ h φ T) (Sφ T) φ₀)
    (hS_t0 : HasFDerivAt (fun φ ↦ h φ t₀) (Sφ t₀) φ₀)
    (hS'_meas : MeasureTheory.AEStronglyMeasurable (fun t ↦ (A t).comp (Sφ' t))
      (MeasureTheory.volume.restrict (Set.uIoc t₀ T)))
    (hS_meas : MeasureTheory.AEStronglyMeasurable (fun t ↦ (A' t).comp (Sφ t))
      (MeasureTheory.volume.restrict (Set.uIoc t₀ T)))
    (h_lip1 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      LipschitzOnWith (Real.nnabs (bound₁ t)) (fun φ ↦ A t (ht φ t)) s)
    (h_lip2 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      LipschitzOnWith (Real.nnabs (bound₂ t)) (fun φ ↦ A' t (h φ t)) s)
    (hb1 : IntervalIntegrable bound₁ MeasureTheory.volume t₀ T)
    (hb2 : IntervalIntegrable bound₂ MeasureTheory.volume t₀ T)
    (h_diff1 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      HasFDerivAt (fun φ ↦ ht φ t) (Sφ' t) φ₀)
    (h_diff2 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      HasFDerivAt (fun φ ↦ h φ t) (Sφ t) φ₀)
    (hS'_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      Sφ' t = (Jθ t).comp Dφθ + (Jh t).comp (Sφ t))
    (hA'_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      A' t = -(A t).comp (Jh t)) :
    (A T).comp (Sφ T) - (A t₀).comp (Sφ t₀) =
      ∫ t in t₀..T, (A t).comp ((Jθ t).comp Dφθ) := by
  have hφ0 : φ₀ ∈ s := mem_of_mem_nhds hs
  have hF1_meas : ∀ᶠ φ in nhds φ₀, MeasureTheory.AEStronglyMeasurable
      (fun t ↦ A t (ht φ t)) (MeasureTheory.volume.restrict (Set.uIoc t₀ T)) := by
    filter_upwards [hs] with φ hφ
    exact MeasureTheory.AEStronglyMeasurable.aestronglyMeasurable_uIoc_iff.mpr
      ⟨(hint1 φ hφ).1.aestronglyMeasurable, (hint1 φ hφ).2.aestronglyMeasurable⟩
  have hF2_meas : ∀ᶠ φ in nhds φ₀, MeasureTheory.AEStronglyMeasurable
      (fun t ↦ A' t (h φ t)) (MeasureTheory.volume.restrict (Set.uIoc t₀ T)) := by
    filter_upwards [hs] with φ hφ
    exact MeasureTheory.AEStronglyMeasurable.aestronglyMeasurable_uIoc_iff.mpr
      ⟨(hint2 φ hφ).1.aestronglyMeasurable, (hint2 φ hφ).2.aestronglyMeasurable⟩
  have h_diffA1 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      HasFDerivAt (fun φ ↦ A t (ht φ t)) ((A t).comp (Sφ' t)) φ₀ :=
    h_diff1.mono fun t hdt ↦ (A t).hasFDerivAt.comp φ₀ hdt
  have h_diffA2 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      HasFDerivAt (fun φ ↦ A' t (h φ t)) ((A' t).comp (Sφ t)) φ₀ :=
    h_diff2.mono fun t hdt ↦ (A' t).hasFDerivAt.comp φ₀ hdt
  obtain ⟨hInt1', hDeriv1⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    hs hF1_meas (hint1 φ₀ hφ0) hS'_meas h_lip1 hb1 h_diffA1
  obtain ⟨hInt2', hDeriv2⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    hs hF2_meas (hint2 φ₀ hφ0) hS_meas h_lip2 hb2 h_diffA2
  have hLHS : HasFDerivAt (fun φ ↦ A T (h φ T) - A t₀ (h φ t₀))
      ((A T).comp (Sφ T) - (A t₀).comp (Sφ t₀)) φ₀ :=
    ((A T).hasFDerivAt.comp φ₀ hS_T).sub ((A t₀).hasFDerivAt.comp φ₀ hS_t0)
  have hEq : (fun φ ↦ A T (h φ T) - A t₀ (h φ t₀)) =ᶠ[nhds φ₀]
      fun φ ↦ (∫ t in t₀..T, A t (ht φ t)) + (∫ t in t₀..T, A' t (h φ t)) := by
    filter_upwards [hs] with φ hφ
    exact matrixAdjoint_state_ibp hA (hh φ hφ) (hint1 φ hφ) (hint2 φ hφ)
  have hIBP_fderiv : (A T).comp (Sφ T) - (A t₀).comp (Sφ t₀) =
      (∫ t in t₀..T, (A t).comp (Sφ' t)) + (∫ t in t₀..T, (A' t).comp (Sφ t)) :=
    hLHS.unique ((hDeriv1.add hDeriv2).congr_of_eventuallyEq hEq)
  rw [hIBP_fderiv, ← intervalIntegral.integral_add hInt1' hInt2']
  refine intervalIntegral.integral_congr_ae ?_
  have hcancel : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc t₀ T)),
      (A t).comp (Sφ' t) + (A' t).comp (Sφ t) = (A t).comp ((Jθ t).comp Dφθ) := by
    filter_upwards [hS'_ae, hA'_ae] with t hSt hAt
    rw [hSt, hAt, clm_integrand_cancel]
  exact (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hcancel

/-- Finite-dimensional absolutely continuous integration-approach adjoint sensitivity theorem:
when `A` and `Sφ` are `AbsolutelyContinuousOnInterval` on `[t₀, T]` and satisfy the matrix adjoint
and forward state-sensitivity ODEs almost everywhere on `Set.uIoc t₀ T`, their boundary difference
equals $\int_{t_0}^T \bm{A}(t)\bm{J}_\theta(t)D_\phi\theta\,dt$. -/
theorem integration_approach_adjoint_sensitivity_ae
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Φ]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E} {Dφθ : Φ →L[ℝ] Θ}
    {A : ℝ → E →L[ℝ] E} {Sφ : ℝ → Φ →L[ℝ] E} {t₀ T : ℝ}
    (hA_ac : AbsolutelyContinuousOnInterval A t₀ T)
    (hS_ac : AbsolutelyContinuousOnInterval Sφ t₀ T)
    (hA_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T → HasDerivAt A (-(A t).comp (Jh t)) t)
    (hS_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T → HasDerivAt Sφ ((Jθ t).comp Dφθ + (Jh t).comp (Sφ t)) t) :
    (A T).comp (Sφ T) - (A t₀).comp (Sφ t₀) =
      ∫ t in t₀..T, (A t).comp ((Jθ t).comp Dφθ) := by
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t ↦ (A t).comp (Sφ t)) t₀ T :=
    absolutelyContinuousOnInterval_bilin (ContinuousLinearMap.compL ℝ Φ E E) hA_ac hS_ac
  have hcomp_ae : ∀ᵐ t, t ∈ Set.uIoc t₀ T →
      HasDerivAt (fun s ↦ (A s).comp (Sφ s)) ((A t).comp ((Jθ t).comp Dφθ)) t := by
    filter_upwards [hA_ae, hS_ae] with t hAt hSt ht
    have hprod := (hAt ht).clm_comp (hSt ht)
    rwa [add_comm, clm_integrand_cancel] at hprod
  exact (hcomp_ac.integral_eq_sub_of_ae_hasDerivAt hcomp_ae).symm

end IntegrationApproach

section MatrixExponential

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix-exponential adjoint representation defined directly by the Bochner interval integral of
the state Jacobian:
$\bm{A}(t) = -\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$. -/
noncomputable def expMatrixAdjoint (T : ℝ) (Jh : ℝ → Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  -NormedSpace.exp (-(∫ τ in T..t, Jh τ))

@[simp, grind =]
theorem expMatrixAdjoint_apply (T : ℝ) (Jh : ℝ → Matrix n n ℝ) (t : ℝ) :
    expMatrixAdjoint T Jh t = -NormedSpace.exp (-(∫ τ in T..t, Jh τ)) := by
  rfl

/-- At the terminal time $t = T$, the Bochner integral $\int_T^T \bm{J}_h(\tau)\,d\tau$ vanishes,
so `expMatrixAdjoint T Jh T = -1`. -/
@[grind =]
theorem expMatrixAdjoint_terminal (T : ℝ) (Jh : ℝ → Matrix n n ℝ) :
    expMatrixAdjoint T Jh T = -1 := by
  simp [expMatrixAdjoint]

/-- Relative gradient matrix defined directly by the Bochner interval integral of the state
Jacobian: $\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$. -/
noncomputable def relativeGradientMatrix (T : ℝ) (Jh : ℝ → Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  NormedSpace.exp (-(∫ τ in T..t, Jh τ))

@[simp, grind =]
theorem relativeGradientMatrix_apply (T : ℝ) (Jh : ℝ → Matrix n n ℝ) (t : ℝ) :
    relativeGradientMatrix T Jh t = NormedSpace.exp (-(∫ τ in T..t, Jh τ)) := by
  rfl

/-- At the terminal time $t = T$, the relative gradient matrix equals the identity matrix. -/
@[grind =]
theorem relativeGradientMatrix_terminal (T : ℝ) (Jh : ℝ → Matrix n n ℝ) :
    relativeGradientMatrix T Jh T = 1 := by
  simp [relativeGradientMatrix]

/-- The relative gradient matrix equals the negation of `expMatrixAdjoint`. -/
theorem relativeGradientMatrix_eq_neg_expMatrixAdjoint (T : ℝ) (Jh : ℝ → Matrix n n ℝ) (t : ℝ) :
    relativeGradientMatrix T Jh t = -expMatrixAdjoint T Jh t := by
  simp [relativeGradientMatrix, expMatrixAdjoint]

/-! ### Non-Commuting Matrix-Exponential Counterexamples -/

/-- Smooth affine $2 \times 2$ non-commuting state Jacobian
$\bm{J}_h(\tau) = \begin{bmatrix} 1 & 2\tau \\ 0 & 0 \end{bmatrix}$. -/
def noncommutingJacobian (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2 * τ; 0, 0]

omit [DecidableEq n] in
private noncomputable def matrixEntryCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

omit [DecidableEq n] in
private lemma matrixEntryCLM_apply (i j : n) (M : Matrix n n ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private lemma intervalIntegral_matrix_apply {f : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (i j : n) :
    (∫ τ in a..b, f τ) i j = ∫ τ in a..b, f τ i j := by
  simpa [matrixEntryCLM_apply] using
    (ContinuousLinearMap.intervalIntegral_comp_comm (matrixEntryCLM i j) hf).symm

private lemma continuous_noncommutingJacobian : Continuous noncommutingJacobian := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const.mul continuous_id
  · exact continuous_const
  · exact continuous_const

private lemma integral_noncommutingJacobian (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, noncommutingJacobian τ) = !![t, t ^ 2; 0, 0] := by
  have hint : IntervalIntegrable noncommutingJacobian MeasureTheory.volume 0 t :=
    continuous_noncommutingJacobian.intervalIntegrable 0 t
  ext i j
  rw [intervalIntegral_matrix_apply hint]
  fin_cases i <;> fin_cases j
  · simp [noncommutingJacobian]
  · have hsq : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * τ) τ := by
      intro τ _
      simpa using (hasDerivAt_pow 2 τ)
    have hcont : IntervalIntegrable (fun τ : ℝ ↦ 2 * τ) MeasureTheory.volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 t
    simpa [noncommutingJacobian] using intervalIntegral.integral_eq_sub_of_hasDerivAt hsq hcont
  · simp [noncommutingJacobian]
  · simp [noncommutingJacobian]

private lemma neg_integral_noncommutingJacobian_pow (t : ℝ) (k : ℕ) :
    ((-(∫ τ in (0 : ℝ)..t, noncommutingJacobian τ)) ^ (k + 1)) =
      !![(-t) ^ (k + 1), t * (-t) ^ (k + 1); 0, 0] := by
  rw [integral_noncommutingJacobian t]
  have hneg : -(!![t, t ^ 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![-t, -(t ^ 2); 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hneg]
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma exp_neg_integral_noncommutingJacobian_01 (t : ℝ) :
    NormedSpace.exp (-(∫ τ in (0 : ℝ)..t, noncommutingJacobian τ)) 0 1 =
      t * (Real.exp (-t) - 1) := by
  have hsum_mat := Matrix.exp_series_hasSum_exp_apply
    (-(∫ τ in (0 : ℝ)..t, noncommutingJacobian τ)) (0 : Fin 2) (1 : Fin 2)
  have hsum_exp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (-t) ^ k) (Real.exp (-t)) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-t)
  have hsum_shift : HasSum
      (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (-t) ^ (k + 1)) (Real.exp (-t) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum_exp
    simpa [Finset.sum_range_one] using h
  have hsum_mul : HasSum
      (fun k : ℕ ↦ t * (((k + 1).factorial : ℝ)⁻¹ * (-t) ^ (k + 1)))
      (t * (Real.exp (-t) - 1)) := hsum_shift.mul_left t
  have hsum_zero : HasSum
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
        ((-(∫ τ in (0 : ℝ)..t, noncommutingJacobian τ)) ^ k) (0 : Fin 2) (1 : Fin 2))
      (t * (Real.exp (-t) - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_zero, sub_zero]
    refine hsum_mul.congr_fun fun k ↦ ?_
    rw [neg_integral_noncommutingJacobian_pow t k]
    simp [Rat.smul_def]
    ring
  exact hsum_mat.unique hsum_zero

private lemma exp_neg_integral_noncommutingJacobian_00 (t : ℝ) :
    NormedSpace.exp (-(∫ τ in (0 : ℝ)..t, noncommutingJacobian τ)) 0 0 = Real.exp (-t) := by
  rw [integral_noncommutingJacobian t]
  have htri : (-(!![t, t ^ 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  simpa [Real.exp_eq_exp_ℝ] using htri.exp_apply_diag (0 : Fin 2)

/-- Exact counterexample to the unconditioned matrix-exponential adjoint ODE claim:
for the smooth affine non-commuting Jacobian
$\bm{J}_h(\tau) = \begin{bmatrix} 1 & 2\tau \\ 0 & 0 \end{bmatrix}$ with $T = 0$, the
matrix-exponential candidate $\bm{A}(t) = -\exp\left(-\int_0^t \bm{J}_h(\tau)\,d\tau\right)$
has entry $(0, 1)$ derivative equal to $1$ at $t = 1$, whereas
$(-\bm{A}(1)\bm{J}_h(1))_{0,1} = 2 e^{-1} \neq 1$. Consequently,
$\bm{A}$ does not satisfy $\frac{d\bm{A}}{dt} = -\bm{A}\bm{J}_h$ at $t = 1$. -/
theorem expMatrixAdjoint_noncommuting_counterexample :
    HasDerivAt (fun t ↦ expMatrixAdjoint 0 noncommutingJacobian t 0 1) 1 1 ∧
      (-expMatrixAdjoint 0 noncommutingJacobian 1 * noncommutingJacobian 1) 0 1 =
        2 * Real.exp (-1) ∧
      ¬ HasDerivAt (expMatrixAdjoint 0 noncommutingJacobian)
        (-expMatrixAdjoint 0 noncommutingJacobian 1 * noncommutingJacobian 1) 1 := by
  have hA01 : (fun t ↦ expMatrixAdjoint 0 noncommutingJacobian t 0 1) =
      fun t ↦ t - t * Real.exp (-t) := by
    ext t
    simp only [expMatrixAdjoint_apply, Matrix.neg_apply, exp_neg_integral_noncommutingJacobian_01]
    ring
  have hderiv01 : HasDerivAt (fun t ↦ expMatrixAdjoint 0 noncommutingJacobian t 0 1) 1 1 := by
    rw [hA01]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-1)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).neg.exp
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
        (1 * Real.exp (-1) + 1 * (-Real.exp (-1))) 1 :=
      (hasDerivAt_id (1 : ℝ)).mul hexp
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t * Real.exp (-t))
        (1 - (1 * Real.exp (-1) + 1 * (-Real.exp (-1)))) 1 :=
      (hasDerivAt_id (1 : ℝ)).sub hmul
    have hval : 1 - (1 * Real.exp (-1) + 1 * (-Real.exp (-1))) = (1 : ℝ) := by ring
    rwa [hval] at hsub
  have hrhs01 : (-expMatrixAdjoint 0 noncommutingJacobian 1 * noncommutingJacobian 1) 0 1 =
      2 * Real.exp (-1) := by
    simp only [expMatrixAdjoint_apply, neg_neg, Matrix.mul_apply, Fin.sum_univ_two]
    rw [exp_neg_integral_noncommutingJacobian_00]
    simp [noncommutingJacobian]
    ring
  refine ⟨hderiv01, hrhs01, ?_⟩
  intro hderivMat
  have h01' := (matrixEntryCLM (0 : Fin 2) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 1 hderivMat
  have heq : (1 : ℝ) = 2 * Real.exp (-1) := by
    have hu := hderiv01.unique h01'
    rw [matrixEntryCLM_apply, hrhs01] at hu
    exact hu
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul_lt : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact hexp_gt
  linarith

/-- Exact counterexample to the unconditioned relative gradient matrix corollary:
for $\bm{J}_h(\tau) = \begin{bmatrix} 1 & 2\tau \\ 0 & 0 \end{bmatrix}$, the exact state
transition matrix solving $\frac{d\bm{S}}{dt} = \bm{J}_h(t)\bm{S}(t)$ with $\bm{S}(0) = \bm{I}$
satisfies $\bm{S}(1)_{0,1} = 2e - 4$, whereas
$\mathrm{relativeGradientMatrix}(1, \bm{J}_h, 0)_{0,1} = e - 1 \neq 2e - 4$. -/
theorem relativeGradientMatrix_noncommuting_counterexample :
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      !![Real.exp t, 2 * Real.exp t - 2 * t - 2; 0, 1]
    (∀ t, HasDerivAt S (noncommutingJacobian t * S t) t) ∧
      S 0 = 1 ∧
      S 1 ≠ relativeGradientMatrix 1 noncommutingJacobian 0 := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro t
    let E00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let E11 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    have hS_eq : S = fun s ↦ Real.exp s • E00 + (2 * Real.exp s - 2 * s - 2) • E01 + E11 := by
      funext s
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, E00, E01, E11]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s) (2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h01 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp s - 2 * s - 2) (2 * Real.exp t - 2) t :=
      (((h1.sub h2).sub (hasDerivAt_const t (2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (sub_zero _)
    have hsum : HasDerivAt
        (fun s ↦ Real.exp s • E00 + (2 * Real.exp s - 2 * s - 2) • E01 + E11)
        (Real.exp t • E00 + (2 * Real.exp t - 2) • E01 + 0) t :=
      (((Real.hasDerivAt_exp t).smul_const E00).add (h01.smul_const E01)).add
        (hasDerivAt_const t E11)
    have hder : Real.exp t • E00 + (2 * Real.exp t - 2) • E01 + 0 =
        noncommutingJacobian t * S t := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, E00, E01, noncommutingJacobian, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [← hder, hS_eq]
    exact hsum
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  · intro hEq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hEq
    have hInt : -(∫ τ in (1 : ℝ)..0, noncommutingJacobian τ) = !![1, 1; 0, 0] := by
      rw [intervalIntegral.integral_symm, neg_neg, integral_noncommutingJacobian 1]
      norm_num
    have hpow : ∀ k : ℕ, ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k + 1)) =
        !![1, 1; 0, 0] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hR01 : relativeGradientMatrix 1 noncommutingJacobian 0 0 1 = Real.exp 1 - 1 := by
      rw [relativeGradientMatrix_apply, hInt]
      have hsum_mat := Matrix.exp_series_hasSum_exp_apply
        (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 2) (1 : Fin 2)
      have hsum_exp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (1 : ℝ) ^ k) (Real.exp 1) := by
        simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
          NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
      have hsum_shift : HasSum
          (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹) (Real.exp 1 - 1) := by
        have h := (hasSum_nat_add_iff' 1).mpr hsum_exp
        simpa [Finset.sum_range_one] using h
      have hsum_zero : HasSum
          (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
            ((!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) (0 : Fin 2) (1 : Fin 2))
          (Real.exp 1 - 1) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, pow_zero,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, sub_zero]
        refine hsum_shift.congr_fun fun k ↦ ?_
        rw [hpow k]
        simp [Rat.smul_def]
      exact hsum_mat.unique hsum_zero
    rw [hR01] at h01
    simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    linarith [Real.exp_one_lt_d9]

/-! ### Sharp Repair under Commutativity -/

private lemma exp_smul_mul_comm_matrix {x y : Matrix n n ℝ} (hxy : Commute x y) (s : ℝ) :
    NormedSpace.exp ((1 - s) • x) * y * NormedSpace.exp (s • x) = NormedSpace.exp x * y := by
  have h1 : Commute (s • x) y := hxy.smul_left s
  have h2 : Commute (NormedSpace.exp (s • x)) y := by
    have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (s • x) ^ k)
        (NormedSpace.exp (s • x)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • x)
    let mulR : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip y
    let mulL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      ContinuousLinearMap.mul ℝ (Matrix n n ℝ) y
    have hR := hsum.map mulR.toAddMonoidHom mulR.continuous
    have hL := hsum.map mulL.toAddMonoidHom mulL.continuous
    have hR' : HasSum (⇑mulL.toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (s • x) ^ k)
        (mulR (NormedSpace.exp (s • x))) := by
      refine hR.congr_fun fun k ↦ ?_
      change y * ((k.factorial⁻¹ : ℝ) • (s • x) ^ k) =
        ((k.factorial⁻¹ : ℝ) • (s • x) ^ k) * y
      rw [smul_mul_assoc, mul_smul_comm, (h1.pow_left k).eq]
    exact hR'.unique hL
  have h3 : Commute ((1 - s) • x) (s • x) := ((Commute.refl x).smul_left (1 - s)).smul_right s
  calc NormedSpace.exp ((1 - s) • x) * y * NormedSpace.exp (s • x)
      = NormedSpace.exp ((1 - s) • x) * (y * NormedSpace.exp (s • x)) := by rw [mul_assoc]
    _ = NormedSpace.exp ((1 - s) • x) * (NormedSpace.exp (s • x) * y) := by rw [h2.eq]
    _ = (NormedSpace.exp ((1 - s) • x) * NormedSpace.exp (s • x)) * y := by rw [mul_assoc]
    _ = NormedSpace.exp ((1 - s) • x + s • x) * y := by
        rw [← Matrix.exp_add_of_commute _ _ h3]
    _ = NormedSpace.exp x * y := by rw [← add_smul, sub_add_cancel, one_smul]

/-- Sharp repair of the matrix-exponential adjoint ODE under commutativity:
if `Jh` is continuous at `t` and strongly measurable on a neighborhood of `t`, interval integrable
on `T..t`, and $\int_T^t \bm{J}_h(\tau)\,d\tau$ commutes with $\bm{J}_h(t)$, then
$\bm{A}(t) = -\exp\left(-\int_T^t \bm{J}_h(\tau)\,d\tau\right)$ satisfies
$\frac{d\bm{A}}{dt}(t) = -\bm{A}(t)\bm{J}_h(t)$. -/
theorem hasDerivAt_expMatrixAdjoint_of_commute {T t : ℝ} {Jh : ℝ → Matrix n n ℝ}
    (hint : IntervalIntegrable Jh MeasureTheory.volume T t)
    (hmeas : StronglyMeasurableAtFilter Jh (nhds t) MeasureTheory.volume)
    (hcont : ContinuousAt Jh t)
    (hcomm : Commute (∫ τ in T..t, Jh τ) (Jh t)) :
    HasDerivAt (expMatrixAdjoint T Jh) (-expMatrixAdjoint T Jh t * Jh t) t := by
  have hI : HasDerivAt (fun s ↦ ∫ τ in T..s, Jh τ) (Jh t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hnegI : HasDerivAt (fun s ↦ -(∫ τ in T..s, Jh τ)) (-Jh t) t := hI.neg
  set X : Matrix n n ℝ := -(∫ τ in T..t, Jh τ)
  set Y : Matrix n n ℝ := -Jh t
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (-(∫ τ in T..s, Jh τ)))
      (TauCeti.expFDeriv ℝ X Y) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) X).comp_hasDerivAt t hnegI
  have hduhamel : TauCeti.expFDeriv ℝ X Y = NormedSpace.exp X * Y := by
    rw [TauCeti.expFDeriv_apply_eq_integral]
    have hconst : ∀ s : ℝ, NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • X) =
        NormedSpace.exp X * Y := fun s ↦ exp_smul_mul_comm_matrix hcomm.neg_left.neg_right s
    simp only [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hduhamel] at hexp
  have hA := hexp.neg
  have hrhs : -(NormedSpace.exp X * Y) = -expMatrixAdjoint T Jh t * Jh t := by
    simp [X, Y, expMatrixAdjoint]
  rwa [hrhs] at hA

/-- Pairwise commutativity implies commutativity between the Bochner integral and `Jh t`, so
`expMatrixAdjoint T Jh` satisfies the matrix adjoint ODE everywhere on `ℝ` for continuous
pairwise commuting Jacobians. -/
theorem hasDerivAt_expMatrixAdjoint_of_pairwise_commute {T t : ℝ} {Jh : ℝ → Matrix n n ℝ}
    (hcont : Continuous Jh) (hcomm : ∀ τ, Commute (Jh τ) (Jh t)) :
    HasDerivAt (expMatrixAdjoint T Jh) (-expMatrixAdjoint T Jh t * Jh t) t := by
  have hint : IntervalIntegrable Jh MeasureTheory.volume T t := hcont.intervalIntegrable T t
  have hcomm_int : Commute (∫ τ in T..t, Jh τ) (Jh t) := by
    let mulR : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).flip (Jh t)
    let mulL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (Jh t)
    change mulR (∫ τ in T..t, Jh τ) = mulL (∫ τ in T..t, Jh τ)
    rw [← mulR.intervalIntegral_comp_comm hint, ← mulL.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun τ _ ↦ hcomm τ
  exact hasDerivAt_expMatrixAdjoint_of_commute hint
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt hcomm_int

/-- Autonomous (constant Jacobian) specialization: `expMatrixAdjoint T (fun _ ↦ J)` solves the
matrix adjoint ODE everywhere on `ℝ`. -/
theorem hasDerivAt_expMatrixAdjoint_const (T t : ℝ) (J : Matrix n n ℝ) :
    HasDerivAt (expMatrixAdjoint T (fun _ ↦ J)) (-expMatrixAdjoint T (fun _ ↦ J) t * J) t :=
  hasDerivAt_expMatrixAdjoint_of_pairwise_commute continuous_const fun _ ↦ Commute.refl J

/-- Sharp repair of the relative gradient matrix corollary under commutativity:
if `Jh` is continuous and pairwise commuting, and `S` solves the forward state-sensitivity ODE
$\frac{d\bm{S}}{dt}(t) = \bm{J}_h(t)\bm{S}(t)$ on `Set.uIcc t₀ T` with $\bm{S}(t_0) = \bm{I}$,
then $\bm{S}(T) = \mathrm{relativeGradientMatrix}(T, \bm{J}_h, t_0) =
\exp\left(-\int_T^{t_0} \bm{J}_h(\tau)\,d\tau\right)$. -/
theorem relativeGradientMatrix_eq_stateTransition_of_commute {T t₀ : ℝ}
    {Jh S : ℝ → Matrix n n ℝ}
    (hcont : Continuous Jh)
    (hcomm : ∀ τ₁ τ₂, Commute (Jh τ₁) (Jh τ₂))
    (hS : ∀ t ∈ Set.uIcc t₀ T, HasDerivAt S (Jh t * S t) t)
    (hSt0 : S t₀ = 1) :
    S T = relativeGradientMatrix T Jh t₀ := by
  have hprod : ∀ t ∈ Set.uIcc t₀ T,
      HasDerivAt (fun s ↦ expMatrixAdjoint T Jh s * S s) 0 t := by
    intro t ht
    have hA := hasDerivAt_expMatrixAdjoint_of_pairwise_commute (T := T) hcont (fun τ ↦ hcomm τ t)
    have h := hA.mul (hS t ht)
    have h0 : -expMatrixAdjoint T Jh t * Jh t * S t +
        expMatrixAdjoint T Jh t * (Jh t * S t) = 0 := by
      simp only [neg_mul, mul_assoc, neg_add_cancel]
    rwa [h0] at h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hFTC
  have heq : expMatrixAdjoint T Jh T * S T = expMatrixAdjoint T Jh t₀ * S t₀ :=
    sub_eq_zero.mp hFTC.symm
  rw [expMatrixAdjoint_terminal, hSt0, neg_one_mul, mul_one] at heq
  rw [relativeGradientMatrix_eq_neg_expMatrixAdjoint, ← heq, neg_neg]

end MatrixExponential

end Papers.arxiv_2110_04840
