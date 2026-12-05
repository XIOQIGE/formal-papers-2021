module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux Actuation
   in Soma", arXiv:2109.14095 (v1), https://arxiv.org/abs/2109.14095. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Model
public import Papers.arxiv_2109_14095.TargetSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Forward Backstepping Transformation and Target PDE--ODE Mapping

Formalization of the moving-boundary Volterra backstepping transformation (`\eqref{bkst}`), its
$C^{2,1}$ classical regularity on `spacetimeDomain l`, and exact mapping of closed-loop solutions
onto the nonlinear target PDE--ODE system (`\eqref{tar-PDE}`--`\eqref{tar-ODE}`) of Cenk Demir,
Shumon Koga, and Miroslav Krstic, *Neuron Growth Control by PDE Backstepping: Axon Length
Regulation by Tubulin Flux Actuation in Soma* (`arXiv:2109.14095v1`,
`final_CDC_draft.tex`).

## Main declarations

- **Backstepping Transformation and Partials**: `backsteppingTransform`, `backsteppingTransformX`,
  `backsteppingTransformXX`, `backsteppingTransformT`, `backsteppingTransformXT`.
- **Classical $C^{2,1}$ Regularity**: `isClassicalAxonFieldOn_backsteppingTransform`.
- **Target-System Mapping**: `backsteppingTransform_bc_left`, `backsteppingTransform_bc_right`,
  `closedLoop_target_ode`, `backsteppingTransform_pde`, `isTargetSystemSol_of_isClosedLoopSol`.

## Source correspondence

- Section 3.1 (``, ``--``, lines 331--367):
  `backsteppingTransform`, `isTargetSystemSol_of_isClosedLoopSol`.
- Section 3.2--3.3 (lines 370--490): `backsteppingTransform_bc_left`,
  `backsteppingTransform_bc_right`, `closedLoop_target_ode`, `backsteppingTransform_pde`.

## Formalization Notes

Differentiating `\eqref{bkst}` along `\eqref{ulin-PDE}`--`\eqref{ulin-ODE}` produces the forcing
term `+\dot{l}(t) F(x, X(t))` in `backsteppingTransform_pde` (matching `\eqref{V1dot-2}` in
Section 4 rather than the `-` sign printed in `\eqref{tar-PDE}`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open Function (uncurry)
open ContinuousLinearMap (fst snd)
open scoped Matrix Topology

/-! ### 1. Moving-Boundary Backstepping Transformation and Partial Derivatives -/

/-- Moving-boundary Volterra backstepping transformation $w(x, t)$ (`\eqref{bkst}`, lines
332--335):
$w(x, t) = u(x, t) - \int_x^{l(t)} k(x, y) u(y, t)\, dy - \phi(x - l(t))^\top X(t)$. -/
noncomputable def backsteppingTransform (p : AxonParameters) (K : Fin 2 → ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - (∫ y in x..(l t), backsteppingKernel p K x y * u y t) - phiKernel p K (x - l t) ⬝ᵥ X t

/-- Function-level definitional unfolding of `backsteppingTransform`. -/
theorem backsteppingTransform_def (p : AxonParameters) (K : Fin 2 → ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    backsteppingTransform p K u X l = fun x t ↦
      u x t - (∫ y in x..(l t), backsteppingKernel p K x y * u y t) -
        phiKernel p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransform; rfl

/-- Pointwise evaluation of `backsteppingTransform`. -/
theorem backsteppingTransform_apply (p : AxonParameters) (K : Fin 2 → ℝ)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) :
    backsteppingTransform p K u X l x t =
      u x t - (∫ y in x..(l t), backsteppingKernel p K x y * u y t) -
        phiKernel p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransform; rfl

/-- First spatial derivative $w_x(x, t)$ of the backstepping transformation. -/
noncomputable def backsteppingTransformX (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ux x t + backsteppingKernel p K x x * u x t -
    (∫ y in x..(l t), backsteppingKernelX p K x y * u y t) - phiKernelDeriv p K (x - l t) ⬝ᵥ X t

/-- Function-level definitional unfolding of `backsteppingTransformX`. -/
theorem backsteppingTransformX_def (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    backsteppingTransformX p K u ux X l = fun x t ↦ ux x t + backsteppingKernel p K x x * u x t -
      (∫ y in x..(l t), backsteppingKernelX p K x y * u y t) -
      phiKernelDeriv p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransformX; rfl

/-- Pointwise evaluation of `backsteppingTransformX`. -/
theorem backsteppingTransformX_apply (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) :
    backsteppingTransformX p K u ux X l x t = ux x t + backsteppingKernel p K x x * u x t -
      (∫ y in x..(l t), backsteppingKernelX p K x y * u y t) -
      phiKernelDeriv p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransformX; rfl

/-- Second spatial derivative $w_{xx}(x, t)$ of the backstepping transformation. -/
noncomputable def backsteppingTransformXX (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux uxx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) : ℝ :=
  uxx x t + backsteppingKernel p K x x * ux x t + backsteppingKernelX p K x x * u x t -
    (∫ y in x..(l t), backsteppingKernelXX p K x y * u y t) -
    phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t

/-- Function-level definitional unfolding of `backsteppingTransformXX`. -/
theorem backsteppingTransformXX_def (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux uxx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) :
    backsteppingTransformXX p K u ux uxx X l = fun x t ↦
      uxx x t + backsteppingKernel p K x x * ux x t + backsteppingKernelX p K x x * u x t -
        (∫ y in x..(l t), backsteppingKernelXX p K x y * u y t) -
        phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransformXX; rfl

/-- Pointwise evaluation of `backsteppingTransformXX`. -/
theorem backsteppingTransformXX_apply (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux uxx : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (x t : ℝ) :
    backsteppingTransformXX p K u ux uxx X l x t =
      uxx x t + backsteppingKernel p K x x * ux x t + backsteppingKernelX p K x x * u x t -
        (∫ y in x..(l t), backsteppingKernelXX p K x y * u y t) -
        phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t := by unfold backsteppingTransformXX; rfl

/-- Time derivative $w_t(x, t)$ of the backstepping transformation along `(X', l')`. -/
noncomputable def backsteppingTransformT (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ut : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ut x t - (∫ y in x..(l t), backsteppingKernel p K x y * ut y t) -
    l' t * (backsteppingKernel p K x (l t) * u (l t) t) - phiKernel p K (x - l t) ⬝ᵥ X' t +
    l' t * (phiKernelDeriv p K (x - l t) ⬝ᵥ X t)

/-- Function-level definitional unfolding of `backsteppingTransformT`. -/
theorem backsteppingTransformT_def (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ut : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) :
    backsteppingTransformT p K u ut X X' l l' = fun x t ↦
      ut x t - (∫ y in x..(l t), backsteppingKernel p K x y * ut y t) -
        l' t * (backsteppingKernel p K x (l t) * u (l t) t) - phiKernel p K (x - l t) ⬝ᵥ X' t +
        l' t * (phiKernelDeriv p K (x - l t) ⬝ᵥ X t) := by unfold backsteppingTransformT; rfl

/-- Pointwise evaluation of `backsteppingTransformT`. -/
theorem backsteppingTransformT_apply (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ut : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (x t : ℝ) :
    backsteppingTransformT p K u ut X X' l l' x t =
      ut x t - (∫ y in x..(l t), backsteppingKernel p K x y * ut y t) -
        l' t * (backsteppingKernel p K x (l t) * u (l t) t) - phiKernel p K (x - l t) ⬝ᵥ X' t +
        l' t * (phiKernelDeriv p K (x - l t) ⬝ᵥ X t) := by unfold backsteppingTransformT; rfl

/-- Mixed spatial-time partial derivative $w_{xt}(x, t)$ along `(X', l')`. -/
noncomputable def backsteppingTransformXT (p : AxonParameters) (K : Fin 2 → ℝ)
    (u _ux ut uxt : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (x t : ℝ) : ℝ :=
  uxt x t + backsteppingKernel p K x x * ut x t -
    (∫ y in x..(l t), backsteppingKernelX p K x y * ut y t) -
    l' t * (backsteppingKernelX p K x (l t) * u (l t) t) - phiKernelDeriv p K (x - l t) ⬝ᵥ X' t +
    l' t * (phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t)

/-- Function-level definitional unfolding of `backsteppingTransformXT`. -/
theorem backsteppingTransformXT_def (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux ut uxt : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) :
    backsteppingTransformXT p K u ux ut uxt X X' l l' = fun x t ↦
      uxt x t + backsteppingKernel p K x x * ut x t -
        (∫ y in x..(l t), backsteppingKernelX p K x y * ut y t) -
        l' t * (backsteppingKernelX p K x (l t) * u (l t) t) -
        phiKernelDeriv p K (x - l t) ⬝ᵥ X' t +
        l' t * (phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t) := by
  unfold backsteppingTransformXT; rfl

/-- Pointwise evaluation of `backsteppingTransformXT`. -/
theorem backsteppingTransformXT_apply (p : AxonParameters) (K : Fin 2 → ℝ)
    (u ux ut uxt : ℝ → ℝ → ℝ) (X X' : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (x t : ℝ) :
    backsteppingTransformXT p K u ux ut uxt X X' l l' x t =
      uxt x t + backsteppingKernel p K x x * ut x t -
        (∫ y in x..(l t), backsteppingKernelX p K x y * ut y t) -
        l' t * (backsteppingKernelX p K x (l t) * u (l t) t) -
        phiKernelDeriv p K (x - l t) ⬝ᵥ X' t +
        l' t * (phiKernelSecondDeriv p K (x - l t) ⬝ᵥ X t) := by
  unfold backsteppingTransformXT; rfl

/-! ### 2. Parametric Moving-Domain Kernel Integrals and $C^{2,1}$ Regularity -/

section MovingDomainCalculus

private noncomputable def fst3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
private noncomputable def snd3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private noncomputable def thd3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private lemma fst3_apply (q : ℝ × ℝ × ℝ) : fst3 q = q.1 := rfl
private lemma snd3_apply (q : ℝ × ℝ × ℝ) : snd3 q = q.2.1 := rfl
private lemma thd3_apply (q : ℝ × ℝ × ℝ) : thd3 q = q.2.2 := rfl

private lemma dist3_lt {x₁ x₂ t₁ t₂ η₁ η₂ δ : ℝ}
    (hx : |x₁ - x₂| < δ) (ht : |t₁ - t₂| < δ) (hη : |η₁ - η₂| < δ) :
    dist (x₁, t₁, η₁) (x₂, t₂, η₂) < δ := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt hx (max_lt ht hη)

private lemma dist3_elim {x x₀ t t₀ ξ ξ₀ δ : ℝ} (h : dist (x, t, ξ) (x₀, t₀, ξ₀) < δ) :
    |x - x₀| < δ ∧ |t - t₀| < δ ∧ |ξ - ξ₀| < δ := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact ⟨(le_max_left _ _).trans_lt h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h⟩

private lemma uIcc_dist_le {a b r : ℝ} (hr : r ∈ uIcc a b) : |r - a| ≤ |b - a| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact sub_le_sub_right hr.2 a
  · rw [uIcc_of_ge hab] at hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hab)]
    exact neg_le_neg (sub_le_sub_right hr.1 a)

private lemma continuous_eta_mul_l {l : ℝ → ℝ} (hl_cont : ContinuousOn l (Ici 0)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ (q.2.2 * l q.2.1, q.2.1))
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) :=
  ((continuous_snd.comp continuous_snd).continuousOn.mul (hl_cont.comp
    (continuous_fst.comp continuous_snd).continuousOn
    fun (_ : ℝ × ℝ × ℝ) (hq : _ ∈ univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) ↦ hq.2.1)).prodMk
    (continuous_fst.comp continuous_snd).continuousOn

private lemma mapsTo_eta_mul_l {l : ℝ → ℝ} (hl_pos : ∀ t ≥ 0, 0 < l t) :
    MapsTo (fun q : ℝ × ℝ × ℝ ↦ (q.2.2 * l q.2.1, q.2.1))
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) (spacetimeDomain l) := by
  rintro ⟨x, t, η⟩ ⟨_, ht, hη0, hη1⟩
  have hlt := (hl_pos t ht).le
  exact ⟨ht, mul_nonneg hη0 hlt, by simpa using mul_le_mul_of_nonneg_right hη1 hlt⟩

private lemma continuousOn_pullback_field {l : ℝ → ℝ} (hl_pos : ∀ t ≥ 0, 0 < l t)
    (hl_cont : ContinuousOn l (Ici 0)) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (uncurry h) (spacetimeDomain l)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ h (q.2.2 * l q.2.1) q.2.1)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) :=
  hh.comp (continuous_eta_mul_l hl_cont) (mapsTo_eta_mul_l hl_pos)

private lemma intervalIntegral_kernel_scale {G h : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {x t : ℝ}
    (hlt : l t ≠ 0) :
    (∫ y in x..(l t), G x y * h y t) =
      l t * ∫ η in (x / l t)..1, G x (η * l t) * h (η * l t) t := by
  have hc := intervalIntegral.integral_comp_mul_right
    (fun y ↦ G x y * h y t) (a := x / l t) (b := 1) hlt
  rw [div_mul_cancel₀ _ hlt, one_mul, smul_eq_mul] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ hlt, one_mul]

private lemma intervalIntegrable_unit {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)))
    {x t a b : ℝ} (ht : t ∈ Ici (0 : ℝ)) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun η ↦ F x t η) volume a b :=
  ((hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hη ↦ ⟨mem_univ x, ht, hη⟩)).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma continuousOn_kernelInt {G : ℝ → ℝ → ℝ}
    (hG : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2)
    {h : ℝ → ℝ → ℝ} {l : ℝ → ℝ} (hl_pos : ∀ t ≥ 0, 0 < l t)
    (hl_cont : ContinuousOn l (Ici 0))
    (hh_cont : ContinuousOn (uncurry h) (spacetimeDomain l)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in q.1..(l q.2), G q.1 y * h y q.2)
      (spacetimeDomain l) := by
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  let H : ℝ → ℝ → ℝ → ℝ := fun x t η ↦ G x (η * l t) * h (η * l t) t
  let J : ℝ × ℝ × ℝ → ℝ := fun q ↦ ∫ η in q.2.2..1, H q.1 q.2.1 η
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) S :=
    (hG.continuousOn.comp (continuous_fst.continuousOn.prodMk (continuous_eta_mul_l hl_cont).fst)
      (fun _ _ ↦ mem_univ _)).mul (continuousOn_pullback_field hl_pos hl_cont hh_cont)
  have hJ_cont : ContinuousOn J S := by
    rintro ⟨x₀, t₀, ξ₀⟩ ⟨_, ht₀, hξ₀⟩
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let K_S : Set (ℝ × ℝ × ℝ) :=
      Icc (x₀ - 1) (x₀ + 1) ×ˢ (Icc (max 0 (t₀ - 1)) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1)
    have hK_sub : K_S ⊆ S := fun ⟨x, t, η⟩ ⟨_, ht, hη⟩ ↦
      ⟨mem_univ x, (le_max_left 0 (t₀ - 1)).trans ht.1, hη⟩
    have hK_cpt : IsCompact K_S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hH_K := hH_cont.mono hK_sub
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hH_K
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (x₀, t₀, 0)
      ⟨⟨by linarith, by linarith⟩, ⟨max_le ht₀ (by linarith), by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩)
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK_cpt.uniformContinuousOn_of_continuous hH_K) (ε / 2) (half_pos hε)
    refine ⟨min 1 (min δ₁ (ε / (2 * (M + 1)))), lt_min zero_lt_one (lt_min hδ₁ (by positivity)), ?_⟩
    rintro ⟨x, t, ξ⟩ ⟨_, ht, hξ⟩ hdist
    obtain ⟨hx0, ht0, hξ0⟩ := dist3_elim hdist
    have hx_I : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
      have h1 := abs_sub_le_iff.1 (hx0.le.trans (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
    have ht_I : t ∈ Icc (max 0 (t₀ - 1)) (t₀ + 1) := by
      have h1 := abs_sub_le_iff.1 (ht0.le.trans (min_le_left _ _))
      exact ⟨max_le ht (by linarith), by linarith⟩
    have hsplit : J (x, t, ξ) - J (x₀, t₀, ξ₀) =
        (∫ η in ξ..ξ₀, H x t η) + ∫ η in ξ₀..1, (H x t η - H x₀ t₀ η) := by
      dsimp only [J]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_unit hH_cont (x := x) ht hξ hξ₀)
        (intervalIntegrable_unit hH_cont (x := x) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
      have h2 := intervalIntegral.integral_sub
        (intervalIntegrable_unit hH_cont (x := x) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
        (intervalIntegrable_unit hH_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩)
      linarith
    have hbd1 : ‖∫ η in ξ..ξ₀, H x t η‖ < ε / 2 := by
      have hle : ‖∫ η in ξ..ξ₀, H x t η‖ ≤ M * |ξ - ξ₀| := by
        rw [abs_sub_comm ξ ξ₀]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun η ↦ H x t η)
          fun η hη ↦ hM (x, t, η) ⟨hx_I, ht_I, uIcc_subset_Icc hξ hξ₀ (uIoc_subset_uIcc hη)⟩
      have hξ_lt : |ξ - ξ₀| < ε / (2 * (M + 1)) :=
        hξ0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hpos : 0 < ε / (2 * (M + 1)) := by positivity
      exact hle.trans_lt ((mul_le_mul_of_nonneg_left hξ_lt.le hM0).trans_lt
        ((by nlinarith : M * (ε / (2 * (M + 1))) < (M + 1) * (ε / (2 * (M + 1)))).trans_eq
          (by field_simp)))
    have hbd2 : ‖∫ η in ξ₀..1, (H x t η - H x₀ t₀ η)‖ ≤ ε / 2 := by
      have hle : ‖∫ η in ξ₀..1, (H x t η - H x₀ t₀ η)‖ ≤ (ε / 2) * |1 - ξ₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun η ↦ H x t η - H x₀ t₀ η) fun η hη ↦ by
            have hu := huc (x, t, η) ⟨hx_I, ht_I, uIcc_subset_Icc hξ₀ ⟨zero_le_one, le_rfl⟩
              (uIoc_subset_uIcc hη)⟩ (x₀, t₀, η) ⟨⟨by linarith, by linarith⟩,
              ⟨max_le ht₀ (by linarith), by linarith⟩, uIcc_subset_Icc hξ₀ ⟨zero_le_one, le_rfl⟩
              (uIoc_subset_uIcc hη)⟩ (dist3_lt
                (hx0.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
                (ht0.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by simpa using hδ₁))
            rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hu.le
      have hlen : |1 - ξ₀| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hξ₀.2)]; linarith [hξ₀.1]
      exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hlen (by positivity))
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsplit]
    exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hbd1 hbd2)).trans_eq (add_halves ε)
  have hl2 : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (spacetimeDomain l) :=
    hl_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2 * J (q.1, q.2, q.1 / l q.2))
      (spacetimeDomain l) :=
    hl2.mul (hJ_cont.comp (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
      (continuous_fst.continuousOn.div hl2 fun q hq ↦ (hl_pos q.2 hq.1).ne')))
      fun ⟨x, t⟩ ⟨ht, hx0, hxl⟩ ↦
        ⟨mem_univ x, ht, div_nonneg hx0 (hl_pos t ht).le, (div_le_one (hl_pos t ht)).2 hxl⟩)
  exact hcomp.congr fun q hq ↦ intervalIntegral_kernel_scale (hl_pos q.2 hq.1).ne'

private lemma hasFDerivWithinAt_kernelUnitInt {H Hx Ht : ℝ → ℝ → ℝ → ℝ}
    (hH_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)))
    (hHx_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Hx q.1 q.2.1 q.2.2)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)))
    (hHt_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Ht q.1 q.2.1 q.2.2)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)))
    (hd_x : ∀ x t η : ℝ, HasDerivAt (fun r ↦ H r t η) (Hx x t η) x)
    (hd_t : ∀ (x : ℝ) {t : ℝ}, t ∈ Ici (0 : ℝ) → ∀ {η : ℝ}, η ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun τ ↦ H x τ η) (Ht x t η) (Ici 0) t)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) :
    HasFDerivWithinAt (fun q : ℝ × ℝ × ℝ ↦ ∫ η in q.2.2..1, H q.1 q.2.1 η)
      ((∫ η in p₀.2.2..1, Hx p₀.1 p₀.2.1 η) • fst3 +
        (∫ η in p₀.2.2..1, Ht p₀.1 p₀.2.1 η) • snd3 + (-H p₀.1 p₀.2.1 p₀.2.2) • thd3)
      (univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) p₀ := by
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  let J : ℝ × ℝ × ℝ → ℝ := fun q ↦ ∫ η in q.2.2..1, H q.1 q.2.1 η
  rcases p₀ with ⟨x₀, t₀, ξ₀⟩; rcases hp₀ with ⟨_, ht₀, hξ₀⟩
  let jx : ℝ := ∫ η in ξ₀..1, Hx x₀ t₀ η
  let jt : ℝ := ∫ η in ξ₀..1, Ht x₀ t₀ η
  let jξ : ℝ := -H x₀ t₀ ξ₀
  let L_J : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := jx • fst3 + jt • snd3 + jξ • thd3
  change HasFDerivWithinAt J L_J S (x₀, t₀, ξ₀)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let K_S : Set (ℝ × ℝ × ℝ) :=
    Icc (x₀ - 1) (x₀ + 1) ×ˢ (Icc (max 0 (t₀ - 1)) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1)
  have hK_sub : K_S ⊆ S := fun ⟨x, t, η⟩ ⟨_, ht, hη⟩ ↦
    ⟨mem_univ x, (le_max_left 0 (t₀ - 1)).trans ht.1, hη⟩
  have hK_cpt : IsCompact K_S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨Mx, hMx⟩ := hK_cpt.exists_bound_of_continuousOn (hHx_cont.mono hK_sub)
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx (x₀, t₀, 0)
    ⟨⟨by linarith, by linarith⟩, ⟨max_le ht₀ (by linarith), by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩)
  obtain ⟨δx, hδx, huc_x⟩ := Metric.uniformContinuousOn_iff.1
    (hK_cpt.uniformContinuousOn_of_continuous (hHx_cont.mono hK_sub)) (ε / 6) (by positivity)
  obtain ⟨δt, hδt, huc_t⟩ := Metric.uniformContinuousOn_iff.1
    (hK_cpt.uniformContinuousOn_of_continuous (hHt_cont.mono hK_sub)) (ε / 3) (by positivity)
  obtain ⟨δξ, hδξ, huc_ξ⟩ := Metric.uniformContinuousOn_iff.1
    (hK_cpt.uniformContinuousOn_of_continuous (hH_cont.mono hK_sub)) (ε / 3) (by positivity)
  let δ : ℝ := min 1 (min δx (min δt (min δξ (ε / (6 * (Mx + 1))))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδx (lt_min hδt (lt_min hδξ (by positivity))))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x₀, t₀, ξ₀) hδ),
    self_mem_nhdsWithin] with ⟨x, t, ξ⟩ hq_ball ⟨_, ht, hξ⟩
  obtain ⟨hx_dist, ht_dist, hξ_dist⟩ := dist3_elim (Metric.mem_ball.1 hq_ball)
  have hx_I : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
    have h1 := abs_sub_le_iff.1 (hx_dist.le.trans (min_le_left _ _))
    exact ⟨by linarith, by linarith⟩
  have hx₀_I : x₀ ∈ Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have ht_I : t ∈ Icc (max 0 (t₀ - 1)) (t₀ + 1) := by
    have h1 := abs_sub_le_iff.1 (ht_dist.le.trans (min_le_left _ _))
    exact ⟨max_le ht (by linarith), by linarith⟩
  have ht₀_I : t₀ ∈ Icc (max 0 (t₀ - 1)) (t₀ + 1) := ⟨max_le ht₀ (by linarith), by linarith⟩
  have hlen : |1 - ξ₀| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hξ₀.2)]; linarith [hξ₀.1]
  have hE1 : |J (x, t, ξ) - J (x₀, t, ξ) - jx * (x - x₀)| ≤ (ε / 3) * |x - x₀| := by
    have hmvt1 : ∀ η ∈ Icc (0 : ℝ) 1, ‖H x t η - H x₀ t η‖ ≤ Mx * |x - x₀| := fun η hη ↦
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r ↦ H r t η)
        (f' := fun r ↦ Hx r t η) (s := uIcc x₀ x) (fun r _ ↦ (hd_x r t η).hasDerivWithinAt)
        (fun r hr ↦ hMx (r, t, η) ⟨uIcc_subset_Icc hx₀_I hx_I hr, ht_I, hη⟩)
        (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
    have hmvt2 : ∀ η ∈ Icc (0 : ℝ) 1,
        ‖H x t η - H x₀ t η - (x - x₀) * Hx x₀ t₀ η‖ ≤ (ε / 6) * |x - x₀| := fun η hη ↦ by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ H r t η - r * Hx x₀ t₀ η) (f' := fun r ↦ Hx r t η - Hx x₀ t₀ η)
        (s := uIcc x₀ x)
        (fun r _ ↦ ((hd_x r t η).sub ((hasDerivAt_id r).mul_const _)).hasDerivWithinAt.congr_deriv
          (by ring))
        (fun r hr ↦ by
          have hu := huc_x (r, t, η) ⟨uIcc_subset_Icc hx₀_I hx_I hr, ht_I, hη⟩
            (x₀, t₀, η) ⟨hx₀_I, ht₀_I, hη⟩ (dist3_lt
              ((uIcc_dist_le hr).trans_lt
                (hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
              (ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by simpa using hδx))
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hu.le)
        (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
      simpa [show (H x t η - x * Hx x₀ t₀ η) - (H x₀ t η - x₀ * Hx x₀ t₀ η) =
        H x t η - H x₀ t η - (x - x₀) * Hx x₀ t₀ η by ring] using hm
    have hsub1 : J (x, t, ξ) - J (x₀, t, ξ) - jx * (x - x₀) =
        (∫ η in ξ..ξ₀, (H x t η - H x₀ t η)) +
          ∫ η in ξ₀..1, (H x t η - H x₀ t η - (x - x₀) * Hx x₀ t₀ η) := by
      dsimp only [J, jx]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_unit hH_cont (x := x) ht hξ hξ₀)
        (intervalIntegrable_unit hH_cont (x := x) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ hξ₀)
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
      have hs1 := intervalIntegral.integral_sub
        (intervalIntegrable_unit hH_cont (x := x) ht hξ hξ₀)
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ hξ₀)
      have hs2 := intervalIntegral.integral_sub
        (intervalIntegrable_unit hH_cont (x := x) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
      have hs3 := intervalIntegral.integral_sub
        ((intervalIntegrable_unit hH_cont (x := x) ht hξ₀ ⟨zero_le_one, le_rfl⟩).sub
          (intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩))
        ((intervalIntegrable_unit hHx_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩).const_mul
          (x - x₀))
      rw [intervalIntegral.integral_const_mul] at hs3; linarith
    have hb1 : ‖∫ η in ξ..ξ₀, (H x t η - H x₀ t η)‖ ≤ (ε / 6) * |x - x₀| := by
      have hnorm : ‖∫ η in ξ..ξ₀, (H x t η - H x₀ t η)‖ ≤ (Mx * |x - x₀|) * |ξ - ξ₀| := by
        rw [abs_sub_comm ξ ξ₀]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun η ↦ H x t η - H x₀ t η) fun η hη ↦
            hmvt1 η (uIcc_subset_Icc hξ hξ₀ (uIoc_subset_uIcc hη))
      have hξ_le : |ξ - ξ₀| ≤ ε / (6 * (Mx + 1)) := hξ_dist.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      have hMx_le : Mx * |ξ - ξ₀| ≤ ε / 6 := by
        have h1 : Mx * |ξ - ξ₀| ≤ (Mx + 1) * (ε / (6 * (Mx + 1))) :=
          mul_le_mul (by linarith) hξ_le (abs_nonneg _) (by positivity)
        have h2 : (Mx + 1) * (ε / (6 * (Mx + 1))) = ε / 6 := by
          field_simp [(by positivity : Mx + 1 ≠ 0)]
        linarith
      exact (hnorm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hMx_le (abs_nonneg _))
    have hb2 : ‖∫ η in ξ₀..1, (H x t η - H x₀ t η - (x - x₀) * Hx x₀ t₀ η)‖ ≤
        (ε / 6) * |x - x₀| :=
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun η ↦ H x t η - H x₀ t η - (x - x₀) * Hx x₀ t₀ η) fun η hη ↦
          hmvt2 η (uIcc_subset_Icc hξ₀ ⟨zero_le_one, le_rfl⟩ (uIoc_subset_uIcc hη))).trans
        ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (mul_one _))
    rw [← Real.norm_eq_abs, hsub1]; exact (norm_add_le _ _).trans (by linarith)
  have hE2 : |J (x₀, t, ξ) - J (x₀, t, ξ₀) - jξ * (ξ - ξ₀)| ≤ (ε / 3) * |ξ - ξ₀| := by
    have hsub2 : J (x₀, t, ξ) - J (x₀, t, ξ₀) - jξ * (ξ - ξ₀) =
        ∫ η in ξ..ξ₀, (H x₀ t η - H x₀ t₀ ξ₀) := by
      dsimp only [J, jξ]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ hξ₀)
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
      have h2 := intervalIntegral.integral_sub
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ hξ₀)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ H x₀ t₀ ξ₀) volume ξ ξ₀)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith
    rw [← Real.norm_eq_abs, hsub2, abs_sub_comm ξ ξ₀]
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun η ↦ H x₀ t η - H x₀ t₀ ξ₀) fun η hη ↦ ?_
    have hu := huc_ξ (x₀, t, η) ⟨hx₀_I, ht_I, uIcc_subset_Icc hξ hξ₀ (uIoc_subset_uIcc hη)⟩
      (x₀, t₀, ξ₀) ⟨hx₀_I, ht₀_I, hξ₀⟩ (dist3_lt (by simpa using hδξ)
        (ht_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))
        ((uIcc_dist_le (by rw [uIcc_comm]; exact uIoc_subset_uIcc hη)).trans_lt
          (hξ_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))))
    rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hu.le
  have hE3 : |J (x₀, t, ξ₀) - J (x₀, t₀, ξ₀) - jt * (t - t₀)| ≤ (ε / 3) * |t - t₀| := by
    have hmvt3 : ∀ η ∈ Icc (0 : ℝ) 1,
        ‖H x₀ t η - H x₀ t₀ η - (t - t₀) * Ht x₀ t₀ η‖ ≤ (ε / 3) * |t - t₀| := fun η hη ↦ by
      have hsub_t : uIcc t₀ t ⊆ Ici (0 : ℝ) :=
        (uIcc_subset_Icc ht₀_I ht_I).trans (fun _ hτ ↦ (le_max_left 0 (t₀ - 1)).trans hτ.1)
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ H x₀ s η - s * Ht x₀ t₀ η) (f' := fun s ↦ Ht x₀ s η - Ht x₀ t₀ η)
        (s := uIcc t₀ t)
        (fun τ hτ ↦ (((hd_t x₀ (hsub_t hτ) hη).mono hsub_t).sub
          ((hasDerivAt_id τ).mul_const (Ht x₀ t₀ η)).hasDerivWithinAt).congr_deriv (by ring))
        (fun τ hτ ↦ by
          have hu := huc_t (x₀, τ, η) ⟨hx₀_I, uIcc_subset_Icc ht₀_I ht_I hτ, hη⟩
            (x₀, t₀, η) ⟨hx₀_I, ht₀_I, hη⟩ (dist3_lt (by simpa using hδt)
              ((uIcc_dist_le hτ).trans_lt (ht_dist.trans_le
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
              (by simpa using hδt))
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hu.le)
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      simpa [show (H x₀ t η - t * Ht x₀ t₀ η) - (H x₀ t₀ η - t₀ * Ht x₀ t₀ η) =
        H x₀ t η - H x₀ t₀ η - (t - t₀) * Ht x₀ t₀ η by ring] using hm
    have hsub3 : J (x₀, t, ξ₀) - J (x₀, t₀, ξ₀) - jt * (t - t₀) =
        ∫ η in ξ₀..1, (H x₀ t η - H x₀ t₀ η - (t - t₀) * Ht x₀ t₀ η) := by
      dsimp only [J, jt]
      have hs1 := intervalIntegral.integral_sub
        (intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩)
        (intervalIntegrable_unit hH_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩)
      have hs2 := intervalIntegral.integral_sub
        ((intervalIntegrable_unit hH_cont (x := x₀) ht hξ₀ ⟨zero_le_one, le_rfl⟩).sub
          (intervalIntegrable_unit hH_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩))
        ((intervalIntegrable_unit hHt_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩).const_mul
          (t - t₀))
      rw [intervalIntegral.integral_const_mul] at hs2; linarith
    rw [← Real.norm_eq_abs, hsub3]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun η ↦ H x₀ t η - H x₀ t₀ η - (t - t₀) * Ht x₀ t₀ η) fun η hη ↦
        hmvt3 η (uIcc_subset_Icc hξ₀ ⟨zero_le_one, le_rfl⟩ (uIoc_subset_uIcc hη))).trans
      ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (mul_one _))
  have hsplit_all : J (x, t, ξ) - J (x₀, t₀, ξ₀) - L_J ((x, t, ξ) - (x₀, t₀, ξ₀)) =
      (J (x, t, ξ) - J (x₀, t, ξ) - jx * (x - x₀)) +
      (J (x₀, t, ξ) - J (x₀, t, ξ₀) - jξ * (ξ - ξ₀)) +
      (J (x₀, t, ξ₀) - J (x₀, t₀, ξ₀) - jt * (t - t₀)) := by
    simp [L_J, fst3_apply, snd3_apply, thd3_apply]; ring
  have hx_n : |x - x₀| ≤ ‖(x, t, ξ) - (x₀, t₀, ξ₀)‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_fst_le ((x, t, ξ) - (x₀, t₀, ξ₀)))
  have ht_n : |t - t₀| ≤ ‖(x, t, ξ) - (x₀, t₀, ξ₀)‖ :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_fst_le ((t, ξ) - (t₀, ξ₀))).trans (norm_snd_le ((x, t, ξ) - (x₀, t₀, ξ₀))))
  have hξ_n : |ξ - ξ₀| ≤ ‖(x, t, ξ) - (x₀, t₀, ξ₀)‖ :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_snd_le ((t, ξ) - (t₀, ξ₀))).trans (norm_snd_le ((x, t, ξ) - (x₀, t₀, ξ₀))))
  rw [Real.norm_eq_abs, hsplit_all]
  set e1 := J (x, t, ξ) - J (x₀, t, ξ) - jx * (x - x₀)
  set e2 := J (x₀, t, ξ) - J (x₀, t, ξ₀) - jξ * (ξ - ξ₀)
  set e3 := J (x₀, t, ξ₀) - J (x₀, t₀, ξ₀) - jt * (t - t₀)
  linarith [abs_add_le (e1 + e2) e3, abs_add_le e1 e2,
    mul_le_mul_of_nonneg_left hx_n (by positivity : 0 ≤ ε / 3),
    mul_le_mul_of_nonneg_left ht_n (by positivity : 0 ≤ ε / 3),
    mul_le_mul_of_nonneg_left hξ_n (by positivity : 0 ≤ ε / 3)]

private lemma hasFDerivWithinAt_kernelInt {G Gx Gy : ℝ → ℝ → ℝ}
    (hG : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2)
    (hGx : Continuous fun q : ℝ × ℝ ↦ Gx q.1 q.2)
    (hGy : Continuous fun q : ℝ × ℝ ↦ Gy q.1 q.2)
    (hdG_x : ∀ x y : ℝ, HasDerivAt (fun r ↦ G r y) (Gx x y) x)
    (hdG_y : ∀ x y : ℝ, HasDerivAt (fun r ↦ G x r) (Gy x y) y)
    {l l' : ℝ → ℝ} (hl_pos : ∀ t ≥ 0, 0 < l t)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Ici 0) t) (hl'_cont : ContinuousOn l' (Ici 0))
    {f fx ft : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry f) (spacetimeDomain l))
    (hfx_cont : ContinuousOn (uncurry fx) (spacetimeDomain l))
    (hft_cont : ContinuousOn (uncurry ft) (spacetimeDomain l))
    (hf_deriv : ∀ q ∈ spacetimeDomain l,
      HasFDerivWithinAt (uncurry f)
        (fx q.1 q.2 • fst ℝ ℝ ℝ + ft q.1 q.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ spacetimeDomain l) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ ∫ y in q.1..(l q.2), G q.1 y * f y q.2)
      ((-G q₀.1 q₀.1 * f q₀.1 q₀.2 + ∫ y in q₀.1..(l q₀.2), Gx q₀.1 y * f y q₀.2) •
          fst ℝ ℝ ℝ +
        (l' q₀.2 * (G q₀.1 (l q₀.2) * f (l q₀.2) q₀.2) +
          ∫ y in q₀.1..(l q₀.2), G q₀.1 y * ft y q₀.2) • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q₀ := by
  have hl_cont : ContinuousOn l (Ici 0) := fun _ ht ↦ (hl_deriv _ ht).continuousWithinAt
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  let H : ℝ → ℝ → ℝ → ℝ := fun x t η ↦ G x (η * l t) * f (η * l t) t
  let Hx : ℝ → ℝ → ℝ → ℝ := fun x t η ↦ Gx x (η * l t) * f (η * l t) t
  let Ht : ℝ → ℝ → ℝ → ℝ := fun x t η ↦
    η * l' t * (Gy x (η * l t) * f (η * l t) t + G x (η * l t) * fx (η * l t) t) +
      G x (η * l t) * ft (η * l t) t
  let Hη : ℝ → ℝ → ℝ → ℝ := fun x t η ↦
    l t * (Gy x (η * l t) * f (η * l t) t + G x (η * l t) * fx (η * l t) t)
  have hη_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.2 * l q.2.1)) S :=
    continuous_fst.continuousOn.prodMk ((continuous_eta_mul_l hl_cont).fst)
  have hG_S : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 (q.2.2 * l q.2.1)) S :=
    hG.continuousOn.comp hη_cont (fun _ _ ↦ mem_univ _)
  have hGx_S : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gx q.1 (q.2.2 * l q.2.1)) S :=
    hGx.continuousOn.comp hη_cont (fun _ _ ↦ mem_univ _)
  have hGy_S : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gy q.1 (q.2.2 * l q.2.1)) S :=
    hGy.continuousOn.comp hη_cont (fun _ _ ↦ mem_univ _)
  have hf_S := continuousOn_pullback_field hl_pos hl_cont hf_cont
  have hfx_S := continuousOn_pullback_field hl_pos hl_cont hfx_cont
  have hft_S := continuousOn_pullback_field hl_pos hl_cont hft_cont
  have hl_S_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ l q.2.1) S :=
    hl_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.1
  have hl'_S : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ l' q.2.1) S :=
    hl'_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.1
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) S := hG_S.mul hf_S
  have hHx_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Hx q.1 q.2.1 q.2.2) S := hGx_S.mul hf_S
  have hHt_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Ht q.1 q.2.1 q.2.2) S :=
    (((continuous_snd.comp continuous_snd).continuousOn.mul hl'_S).mul
      ((hGy_S.mul hf_S).add (hG_S.mul hfx_S))).add (hG_S.mul hft_S)
  have hHη_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Hη q.1 q.2.1 q.2.2) S :=
    hl_S_cont.mul ((hGy_S.mul hf_S).add (hG_S.mul hfx_S))
  have hd_x : ∀ x t η : ℝ, HasDerivAt (fun r ↦ H r t η) (Hx x t η) x :=
    fun x t η ↦ (hdG_x x (η * l t)).mul_const (f (η * l t) t)
  have hd_t : ∀ (x : ℝ) {t : ℝ}, t ∈ Ici (0 : ℝ) → ∀ {η : ℝ}, η ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun τ ↦ H x τ η) (Ht x t η) (Ici 0) t := by
    intro x t ht η hη
    have h1 : HasDerivWithinAt (fun τ ↦ G x (η * l τ)) (Gy x (η * l t) * (η * l' t))
        (Ici 0) t :=
      (hdG_y x (η * l t)).comp_hasDerivWithinAt t ((hl_deriv t ht).const_mul η)
    have hmap : MapsTo (fun τ ↦ (η * l τ, τ)) (Ici 0) (spacetimeDomain l) := fun τ hτ ↦
      ⟨hτ, mul_nonneg hη.1 (hl_pos τ hτ).le,
        by simpa using mul_le_mul_of_nonneg_right hη.2 (hl_pos τ hτ).le⟩
    have hγ : HasDerivWithinAt (fun τ ↦ (η * l τ, τ)) (η * l' t, (1 : ℝ)) (Ici 0) t :=
      ((hl_deriv t ht).const_mul η).prodMk (hasDerivWithinAt_id t _)
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun τ ↦ (η * l τ, τ)) t
      (hf_deriv (η * l t, t) (hmap ht)) hγ hmap
    have h2 : HasDerivWithinAt (fun τ ↦ f (η * l τ) τ)
        (fx (η * l t) t * (η * l' t) + ft (η * l t) t) (Ici 0) t :=
      hcomp.congr_deriv (by simp [smul_eq_mul])
    exact (h1.mul h2).congr_deriv (by dsimp [Ht]; ring)
  have hd_η : ∀ (x : ℝ) {t : ℝ}, t ∈ Ici (0 : ℝ) → ∀ {η : ℝ}, η ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun r ↦ H x t r) (Hη x t η) (Icc 0 1) η := by
    intro x t ht η hη
    have hlin : HasDerivAt (fun r ↦ r * l t) (1 * l t) η :=
      (hasDerivAt_id' η).mul_const (l t)
    have h1 : HasDerivWithinAt (fun r ↦ G x (r * l t)) (Gy x (η * l t) * l t) (Icc 0 1) η := by
      have hcomp : HasDerivAt (fun r ↦ G x (r * l t)) (Gy x (η * l t) * (1 * l t)) η :=
        (hdG_y x (η * l t)).comp η hlin
      exact hcomp.hasDerivWithinAt.congr_deriv (by ring)
    have hmap : MapsTo (fun r ↦ (r * l t, t)) (Icc 0 1) (spacetimeDomain l) := fun r hr ↦
      ⟨ht, mul_nonneg hr.1 (hl_pos t ht).le,
        by simpa using mul_le_mul_of_nonneg_right hr.2 (hl_pos t ht).le⟩
    have hγ : HasDerivWithinAt (fun r ↦ (r * l t, t)) (1 * l t, (0 : ℝ)) (Icc 0 1) η :=
      ((hasDerivWithinAt_id η (Icc 0 1)).mul_const (l t)).prodMk (hasDerivWithinAt_const η _ t)
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun r ↦ (r * l t, t)) η
      (hf_deriv (η * l t, t) (hmap hη)) hγ hmap
    have h2 : HasDerivWithinAt (fun r ↦ f (r * l t) t) (fx (η * l t) t * l t) (Icc 0 1) η :=
      hcomp.congr_deriv (by simp [smul_eq_mul])
    exact (h1.mul h2).congr_deriv (by dsimp [Hη]; ring)
  rcases q₀ with ⟨x₀, t₀⟩
  rw [spacetimeDomain_iff] at hq₀
  rcases hq₀ with ⟨ht₀, hx₀0, hx₀l⟩
  have hlt₀_pos : 0 < l t₀ := hl_pos t₀ ht₀
  have hlt₀_ne : l t₀ ≠ 0 := hlt₀_pos.ne'
  let ξ₀ : ℝ := x₀ / l t₀
  have hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx₀0 hlt₀_pos.le, (div_le_one hlt₀_pos).2 hx₀l⟩
  have hp₀_S : (x₀, t₀, ξ₀) ∈ S := ⟨mem_univ x₀, mem_Ici.mpr ht₀, hξ₀⟩
  have hJ_S := hasFDerivWithinAt_kernelUnitInt hH_cont hHx_cont hHt_cont hd_x hd_t
    (p₀ := (x₀, t₀, ξ₀)) hp₀_S
  have hl_S : HasFDerivWithinAt (fun q : ℝ × ℝ × ℝ ↦ l q.2.1) (l' t₀ • snd3) S (x₀, t₀, ξ₀) :=
    (hl_deriv t₀ ht₀).comp_hasFDerivWithinAt (x₀, t₀, ξ₀) snd3.hasFDerivWithinAt
      (by rintro q ⟨_, ht, _⟩; exact ht)
  have hF_S := hl_S.mul hJ_S
  have hl_dom : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ l q.2) (l' t₀ • snd ℝ ℝ ℝ)
      (spacetimeDomain l) (x₀, t₀) :=
    (hl_deriv t₀ ht₀).comp_hasFDerivWithinAt (x₀, t₀) (hasFDerivAt_snd (𝕜 := ℝ)).hasFDerivWithinAt
      fun _ hq ↦ hq.1
  have hinv_dom : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ (l q.2)⁻¹)
      ((-(l t₀ ^ 2)⁻¹) • (l' t₀ • snd ℝ ℝ ℝ)) (spacetimeDomain l) (x₀, t₀) :=
    (hasDerivAt_inv hlt₀_ne).comp_hasFDerivWithinAt (x₀, t₀) hl_dom
  have hdiv_dom : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.1 / l q.2)
      ((l t₀)⁻¹ • fst ℝ ℝ ℝ + x₀ • ((-(l t₀ ^ 2)⁻¹) • (l' t₀ • snd ℝ ℝ ℝ)))
      (spacetimeDomain l) (x₀, t₀) := by
    have hmul := (hasFDerivAt_fst (𝕜 := ℝ)).hasFDerivWithinAt.mul hinv_dom
    refine (hmul.congr (fun q _ ↦ (div_eq_mul_inv q.1 (l q.2)).symm)
      (div_eq_mul_inv x₀ (l t₀)).symm).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
    simp [smul_eq_mul]; ring
  let φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2, q.1 / l q.2)
  have hφ_maps : MapsTo φ (spacetimeDomain l) S := fun ⟨x, t⟩ ⟨ht, hx0, hxl⟩ ↦
    ⟨mem_univ x, ht, div_nonneg hx0 (hl_pos t ht).le, (div_le_one (hl_pos t ht)).2 hxl⟩
  have hφ_deriv : HasFDerivWithinAt φ
      ((fst ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).prod
        ((l t₀)⁻¹ • fst ℝ ℝ ℝ + x₀ • ((-(l t₀ ^ 2)⁻¹) • (l' t₀ • snd ℝ ℝ ℝ)))))
      (spacetimeDomain l) (x₀, t₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).hasFDerivWithinAt.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ)).hasFDerivWithinAt.prodMk hdiv_dom)
  have hcomp := hF_S.comp (x₀, t₀) hφ_deriv hφ_maps
  have hηHη_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * Hη q.1 q.2.1 q.2.2) S :=
    (continuous_snd.comp continuous_snd).continuousOn.mul hHη_cont
  have hibp : ∫ η in ξ₀..1, (H x₀ t₀ η + η * Hη x₀ t₀ η) = H x₀ t₀ 1 - ξ₀ * H x₀ t₀ ξ₀ := by
    have hg_cont : ContinuousOn (fun η ↦ η * H x₀ t₀ η) (Icc ξ₀ 1) :=
      continuous_id.continuousOn.mul
        (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun η hη ↦ ⟨mem_univ x₀, ht₀, Icc_subset_Icc_left hξ₀.1 hη⟩)
    have hg_deriv : ∀ η ∈ Ioo ξ₀ 1,
        HasDerivAt (fun r ↦ r * H x₀ t₀ r) (H x₀ t₀ η + η * Hη x₀ t₀ η) η := fun η hη ↦
      ((hasDerivAt_id η).mul ((hd_η x₀ ht₀ ⟨hξ₀.1.trans hη.1.le, hη.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hξ₀.1.trans_lt hη.1) hη.2))).congr_deriv (by simp [id])
    have hint_g : IntervalIntegrable (fun η ↦ H x₀ t₀ η + η * Hη x₀ t₀ η) volume ξ₀ 1 :=
      (intervalIntegrable_unit hH_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩).add
        (intervalIntegrable_unit (F := fun x t η ↦ η * Hη x t η) hηHη_cont (x := x₀) ht₀ hξ₀
          ⟨zero_le_one, le_rfl⟩)
    simpa [one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hξ₀.2 hg_cont hg_deriv hint_g
  have hscale_x : l t₀ * ∫ η in ξ₀..1, Hx x₀ t₀ η = ∫ y in x₀..(l t₀), Gx x₀ y * f y t₀ :=
    (intervalIntegral_kernel_scale (G := Gx) (h := f) hlt₀_ne).symm
  have hscale_t : l t₀ * ∫ η in ξ₀..1, G x₀ (η * l t₀) * ft (η * l t₀) t₀ =
      ∫ y in x₀..(l t₀), G x₀ y * ft y t₀ :=
    (intervalIntegral_kernel_scale (G := G) (h := ft) hlt₀_ne).symm
  have hGft_cont :
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 (q.2.2 * l q.2.1) * ft (q.2.2 * l q.2.1) q.2.1) S :=
    hG_S.mul hft_S
  have hJ_split : l' t₀ * (∫ η in ξ₀..1, H x₀ t₀ η) + l t₀ * (∫ η in ξ₀..1, Ht x₀ t₀ η) -
      (x₀ * l' t₀ / l t₀) * (-H x₀ t₀ ξ₀) =
      l' t₀ * (G x₀ (l t₀) * f (l t₀) t₀) + ∫ y in x₀..(l t₀), G x₀ y * ft y t₀ := by
    have hint_H := intervalIntegrable_unit hH_cont (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩
    have hint_ηHη := intervalIntegrable_unit (F := fun x t η ↦ η * Hη x t η) hηHη_cont
      (x := x₀) ht₀ hξ₀ ⟨zero_le_one, le_rfl⟩
    have hint_Gft := intervalIntegrable_unit
      (F := fun x t η ↦ G x (η * l t) * ft (η * l t) t) hGft_cont (x := x₀) ht₀ hξ₀
      ⟨zero_le_one, le_rfl⟩
    have hadd := intervalIntegral.integral_add hint_H hint_ηHη
    have hHt_eq : ∫ η in ξ₀..1, l t₀ * Ht x₀ t₀ η =
        l' t₀ * (∫ η in ξ₀..1, η * Hη x₀ t₀ η) +
          l t₀ * (∫ η in ξ₀..1, G x₀ (η * l t₀) * ft (η * l t₀) t₀) := by
      have hcongr : ∫ η in ξ₀..1, l t₀ * Ht x₀ t₀ η =
          ∫ η in ξ₀..1, (l' t₀ * (η * Hη x₀ t₀ η) +
            l t₀ * (G x₀ (η * l t₀) * ft (η * l t₀) t₀)) :=
        intervalIntegral.integral_congr fun η _ ↦ by dsimp [Ht, Hη]; ring
      rw [hcongr, intervalIntegral.integral_add (hint_ηHη.const_mul _) (hint_Gft.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const_mul] at hHt_eq
    have hH1 : H x₀ t₀ 1 = G x₀ (l t₀) * f (l t₀) t₀ := by simp [H]
    have hx_over : x₀ * l' t₀ / l t₀ = l' t₀ * ξ₀ := by simp [ξ₀]; ring
    rw [← hscale_t, ← hH1, hx_over]
    linear_combination hHt_eq + l' t₀ * (hibp - hadd)
  have hcongr_fn : ∀ q ∈ spacetimeDomain l,
      (fun r : ℝ × ℝ ↦ ∫ y in r.1..(l r.2), G r.1 y * f y r.2) q =
        (((fun q : ℝ × ℝ × ℝ ↦ l q.2.1) *
          fun q : ℝ × ℝ × ℝ ↦ ∫ η in q.2.2..1, H q.1 q.2.1 η) ∘ φ) q :=
    fun q hq ↦ intervalIntegral_kernel_scale (hl_pos q.2 hq.1).ne'
  refine (hcomp.congr hcongr_fn (hcongr_fn (x₀, t₀) ⟨ht₀, hx₀0, hx₀l⟩)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fst3_apply, snd3_apply, thd3_apply,
    smul_eq_mul]
  have hHξ0 : H x₀ t₀ ξ₀ = G x₀ x₀ * f x₀ t₀ := by simp [H, ξ₀, div_mul_cancel₀ x₀ hlt₀_ne]
  have hcancel_x : l t₀ * ((∫ η in ξ₀..1, Hx x₀ t₀ η) * dx) +
      l t₀ * (-H x₀ t₀ ξ₀ * ((l t₀)⁻¹ * dx)) =
      (-G x₀ x₀ * f x₀ t₀ + ∫ y in x₀..(l t₀), Gx x₀ y * f y t₀) * dx := by
    rw [← mul_assoc, hscale_x, hHξ0]; field_simp [hlt₀_ne]; ring
  have hcancel_t : l t₀ * ((∫ η in ξ₀..1, Ht x₀ t₀ η) * dt) +
      l t₀ * (-H x₀ t₀ ξ₀ * (x₀ * (-(l t₀ ^ 2)⁻¹ * (l' t₀ * dt)))) +
      (∫ η in ξ₀..1, H x₀ t₀ η) * (l' t₀ * dt) =
      (l' t₀ * (G x₀ (l t₀) * f (l t₀) t₀) + ∫ y in x₀..(l t₀), G x₀ y * ft y t₀) * dt := by
    have hcalc : l t₀ * ((∫ η in ξ₀..1, Ht x₀ t₀ η) * dt) +
        l t₀ * (-H x₀ t₀ ξ₀ * (x₀ * (-(l t₀ ^ 2)⁻¹ * (l' t₀ * dt)))) +
        (∫ η in ξ₀..1, H x₀ t₀ η) * (l' t₀ * dt) =
        (l' t₀ * (∫ η in ξ₀..1, H x₀ t₀ η) + l t₀ * (∫ η in ξ₀..1, Ht x₀ t₀ η) -
          (x₀ * l' t₀ / l t₀) * (-H x₀ t₀ ξ₀)) * dt := by
      field_simp [hlt₀_ne]; ring
    rw [hcalc, hJ_split]
  linear_combination hcancel_x + hcancel_t

private lemma continuous_backsteppingKernelY (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ backsteppingKernelY p K q.1 q.2 := by
  rw [show (fun q : ℝ × ℝ ↦ backsteppingKernelY p K q.1 q.2) = _ from
    funext fun q ↦ backsteppingKernelY_def p K q.1 q.2]
  exact continuous_const.mul
    (((continuous_phiKernelDeriv p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

private lemma continuous_backsteppingKernelXX (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ backsteppingKernelXX p K q.1 q.2 := by
  rw [show (fun q : ℝ × ℝ ↦ backsteppingKernelXX p K q.1 q.2) = _ from
    funext fun q ↦ backsteppingKernelXX_def p K q.1 q.2]
  exact continuous_const.mul
    (((continuous_phiKernelSecondDeriv p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

private lemma continuous_backsteppingKernelYY (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ backsteppingKernelYY p K q.1 q.2 := by
  rw [show (fun q : ℝ × ℝ ↦ backsteppingKernelYY p K q.1 q.2) = _ from
    funext fun q ↦ backsteppingKernelYY_def p K q.1 q.2]
  exact continuous_const.mul
    (((continuous_phiKernelSecondDeriv p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

private lemma hasDerivAt_backsteppingKernelX_snd (p : AxonParameters) (K : Fin 2 → ℝ)
    (x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernelX p K x r) (-backsteppingKernelXX p K x y) y := by
  have hdot : HasDerivAt (fun s ↦ phiKernelDeriv p K s ⬝ᵥ p.vecB)
      (phiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB) (x - y) := by
    have hd : (fun s ↦ phiKernelDeriv p K s ⬝ᵥ p.vecB) =
        fun s ↦ phiKernelDeriv p K s 0 * p.vecB 0 + phiKernelDeriv p K s 1 * p.vecB 1 := by
      ext s; simp [dotProduct, Fin.sum_univ_two]
    rw [hd]
    exact (((hasDerivAt_pi.1 (hasDerivAt_phiKernelDeriv p K (x - y)) 0).mul_const _).add
      ((hasDerivAt_pi.1 (hasDerivAt_phiKernelDeriv p K (x - y)) 1).mul_const _)).congr_deriv
      (by simp [dotProduct, Fin.sum_univ_two])
  have hc := hdot.comp y ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  have hfun : (fun r ↦ backsteppingKernelX p K x r) =
      fun r ↦ -(1 / p.D) * (phiKernelDeriv p K (x - r) ⬝ᵥ p.vecB) := by
    ext r; exact backsteppingKernelX_def p K x r
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [backsteppingKernelXX_def]; ring

private lemma hasFDerivWithinAt_phi_dot_X {l l' : ℝ → ℝ}
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Ici 0) t)
    {X X' : ℝ → Fin 2 → ℝ} (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (X' t) (Ici 0) t)
    {φ φ' : ℝ → Fin 2 → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ spacetimeDomain l) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ φ (q.1 - l q.2) ⬝ᵥ X q.2)
      ((φ' (q₀.1 - l q₀.2) ⬝ᵥ X q₀.2) • fst ℝ ℝ ℝ +
        (-l' q₀.2 * (φ' (q₀.1 - l q₀.2) ⬝ᵥ X q₀.2) +
          φ (q₀.1 - l q₀.2) ⬝ᵥ X' q₀.2) • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q₀ := by
  have hl_dom : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ l q.2) (l' q₀.2 • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q₀ :=
    (hl_deriv q₀.2 hq₀.1).comp_hasFDerivWithinAt q₀ (hasFDerivAt_snd (𝕜 := ℝ)).hasFDerivWithinAt
      fun _ hq ↦ hq.1
  have hs_dom : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.1 - l q.2)
      (fst ℝ ℝ ℝ - l' q₀.2 • snd ℝ ℝ ℝ) (spacetimeDomain l) q₀ :=
    (hasFDerivAt_fst (𝕜 := ℝ)).hasFDerivWithinAt.sub hl_dom
  have hX_comp : ∀ i : Fin 2, HasFDerivWithinAt (fun q : ℝ × ℝ ↦ X q.2 i)
      (X' q₀.2 i • snd ℝ ℝ ℝ) (spacetimeDomain l) q₀ := fun i ↦
    (hasDerivWithinAt_pi.1 (hX_deriv q₀.2 hq₀.1) i).comp_hasFDerivWithinAt q₀
      (hasFDerivAt_snd (𝕜 := ℝ)).hasFDerivWithinAt fun _ hq ↦ hq.1
  have hφ_dom : ∀ i : Fin 2, HasFDerivWithinAt (fun q : ℝ × ℝ ↦ φ (q.1 - l q.2) i)
      (φ' (q₀.1 - l q₀.2) i • (fst ℝ ℝ ℝ - l' q₀.2 • snd ℝ ℝ ℝ)) (spacetimeDomain l) q₀ := by
    intro i
    have hd_i : HasDerivWithinAt (fun s ↦ φ s i) (φ' (q₀.1 - l q₀.2) i) univ (q₀.1 - l q₀.2) :=
      (hasDerivAt_pi.1 (hφ (q₀.1 - l q₀.2)) i).hasDerivWithinAt
    exact hd_i.comp_hasFDerivWithinAt q₀ hs_dom (mapsTo_univ _ _)
  have hsum := ((hφ_dom 0).mul (hX_comp 0)).add ((hφ_dom 1).mul (hX_comp 1))
  refine (hsum.congr (fun q _ ↦ by simp [dotProduct, Fin.sum_univ_two])
    (by simp [dotProduct, Fin.sum_univ_two])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
  simp [dotProduct, Fin.sum_univ_two, smul_eq_mul]; ring

private lemma backsteppingKernel_diag_const (p : AxonParameters) (K : Fin 2 → ℝ) (x : ℝ) :
    backsteppingKernel p K x x = -(1 / p.D) * (p.vecC ⬝ᵥ p.vecB) := by
  rw [backsteppingKernel_def, sub_self, phiKernel_zero]

private lemma backsteppingKernelX_diag_const (p : AxonParameters) (K : Fin 2 → ℝ) (x : ℝ) :
    backsteppingKernelX p K x x =
      -(1 / p.D) * ((K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC) ⬝ᵥ p.vecB) := by
  rw [backsteppingKernelX_def, sub_self, phiKernelDeriv_zero]

private lemma continuousOn_comp2 {G : ℝ → ℝ → ℝ}
    (hG : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2) {f g : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun q ↦ G (f q) (g q)) s :=
  hG.comp_continuousOn (hf.prodMk hg)

private lemma continuousOn_comp_sub {φ : ℝ → Fin 2 → ℝ} (hφ : Continuous φ)
    {l : ℝ → ℝ} (hl : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (spacetimeDomain l)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ φ (q.1 - l q.2)) (spacetimeDomain l) :=
  hφ.comp_continuousOn (continuous_fst.continuousOn.sub hl)

private lemma continuousOn_dotProduct {f g : ℝ × ℝ → Fin 2 → ℝ} {s : Set (ℝ × ℝ)}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun q ↦ f q ⬝ᵥ g q) s := by
  have heq : (fun q ↦ f q ⬝ᵥ g q) = fun q ↦ f q 0 * g q 0 + f q 1 * g q 1 := by
    ext q; simp [dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact (((continuous_apply 0).comp_continuousOn hf).mul
    ((continuous_apply 0).comp_continuousOn hg)).add
    (((continuous_apply 1).comp_continuousOn hf).mul
    ((continuous_apply 1).comp_continuousOn hg))

private lemma continuousOn_X'_aux {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    ContinuousOn (fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB) (Ici 0) := by
  have hl_cont : ContinuousOn l (Ici 0) :=
    fun _ ht ↦ (hsol.hasDerivWithinAt_l ht).continuousWithinAt
  have hux_lt : ContinuousOn (fun t ↦ ux (l t) t) (Ici 0) :=
    hsol.classicalField.continuousOn_ux.comp (hl_cont.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, (hsol.l_pos ht).le, le_rfl⟩
  rw [continuousOn_pi]
  intro i
  have heq : (fun t ↦ (p.matA *ᵥ X t + ux (l t) t • p.vecB) i) =
      fun t ↦ p.matA i 0 * X t 0 + p.matA i 1 * X t 1 + ux (l t) t * p.vecB i := by
    ext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact ((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hsol.continuousOn_X)).add
    (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hsol.continuousOn_X))).add
    (hux_lt.mul continuousOn_const)

private lemma hasFDerivWithinAt_backsteppingTransform {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l)
    {q : ℝ × ℝ} (hq : q ∈ spacetimeDomain l) :
    let X' : ℝ → Fin 2 → ℝ := fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB
    let l' : ℝ → ℝ := fun t ↦ p.rG * X t 0
    HasFDerivWithinAt (uncurry (backsteppingTransform p K u X l))
      (backsteppingTransformX p K u ux X l q.1 q.2 • fst ℝ ℝ ℝ +
        backsteppingTransformT p K u ut X X' l l' q.1 q.2 • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q := by
  intro X' l'
  have hl'_cont : ContinuousOn l' (Ici 0) :=
    continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hsol.continuousOn_X)
  have hI := hasFDerivWithinAt_kernelInt (continuous_backsteppingKernel p K)
    (continuous_backsteppingKernelX p K) (continuous_backsteppingKernelY p K)
    (hasDerivAt_backsteppingKernel_fst p K) (hasDerivAt_backsteppingKernel_snd p K)
    (fun _ ht ↦ hsol.l_pos ht) (fun _ ht ↦ hsol.hasDerivWithinAt_l ht) hl'_cont
    hsol.classicalField.continuousOn_u hsol.classicalField.continuousOn_ux
    hsol.classicalField.continuousOn_ut (fun _ hp ↦ hsol.classicalField.hasFDerivWithinAt_u hp) hq
  have hφ := hasFDerivWithinAt_phi_dot_X (fun _ ht ↦ hsol.hasDerivWithinAt_l ht)
    (fun _ ht ↦ hsol.hasDerivWithinAt_X ht) (hasDerivAt_phiKernel p K) hq
  refine (((hsol.classicalField.hasFDerivWithinAt_u hq).sub hI).sub hφ |>.congr
    (fun r _ ↦ backsteppingTransform_apply p K u X l r.1 r.2)
    (backsteppingTransform_apply p K u X l q.1 q.2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [backsteppingTransformX_apply, backsteppingTransformT_apply]; ring

private lemma hasFDerivWithinAt_backsteppingTransformX {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l)
    {q : ℝ × ℝ} (hq : q ∈ spacetimeDomain l) :
    let X' : ℝ → Fin 2 → ℝ := fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB
    let l' : ℝ → ℝ := fun t ↦ p.rG * X t 0
    HasFDerivWithinAt (uncurry (backsteppingTransformX p K u ux X l))
      (backsteppingTransformXX p K u ux uxx X l q.1 q.2 • fst ℝ ℝ ℝ +
        backsteppingTransformXT p K u ux ut uxt X X' l l' q.1 q.2 • snd ℝ ℝ ℝ)
      (spacetimeDomain l) q := by
  intro X' l'
  have hl'_cont : ContinuousOn l' (Ici 0) :=
    continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hsol.continuousOn_X)
  have hI := hasFDerivWithinAt_kernelInt (continuous_backsteppingKernelX p K)
    (continuous_backsteppingKernelXX p K) (continuous_backsteppingKernelXX p K).neg
    (hasDerivAt_backsteppingKernelX_fst p K) (hasDerivAt_backsteppingKernelX_snd p K)
    (fun _ ht ↦ hsol.l_pos ht) (fun _ ht ↦ hsol.hasDerivWithinAt_l ht) hl'_cont
    hsol.classicalField.continuousOn_u hsol.classicalField.continuousOn_ux
    hsol.classicalField.continuousOn_ut (fun _ hp ↦ hsol.classicalField.hasFDerivWithinAt_u hp) hq
  have hφ := hasFDerivWithinAt_phi_dot_X (fun _ ht ↦ hsol.hasDerivWithinAt_l ht)
    (fun _ ht ↦ hsol.hasDerivWithinAt_X ht) (hasDerivAt_phiKernelDeriv p K) hq
  have hku := (hsol.classicalField.hasFDerivWithinAt_u hq).const_smul
    (-(1 / p.D) * (p.vecC ⬝ᵥ p.vecB))
  have hcongr_fn : ∀ r : ℝ × ℝ,
      backsteppingTransformX p K u ux X l r.1 r.2 =
        ux r.1 r.2 + -(1 / p.D) * (p.vecC ⬝ᵥ p.vecB) * u r.1 r.2 -
          (∫ y in r.1..(l r.2), backsteppingKernelX p K r.1 y * u y r.2) -
          phiKernelDeriv p K (r.1 - l r.2) ⬝ᵥ X r.2 := fun r ↦ by
    rw [backsteppingTransformX_apply, backsteppingKernel_diag_const]
  refine ((((hsol.classicalField.hasFDerivWithinAt_ux hq).add hku).sub hI).sub hφ |>.congr
    (fun r _ ↦ hcongr_fn r) (hcongr_fn q)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [backsteppingTransformXX_apply, backsteppingTransformXT_apply, backsteppingKernel_diag_const]
  ring

private lemma continuousOn_backsteppingTransformT {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    ContinuousOn (uncurry (backsteppingTransformT p K u ut X
      (fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB) l (fun t ↦ p.rG * X t 0)))
      (spacetimeDomain l) := by
  have hl_c : ContinuousOn l (Ici 0) := fun _ ht ↦ (hsol.hasDerivWithinAt_l ht).continuousWithinAt
  have hl2 : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (spacetimeDomain l) :=
    hl_c.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hl'2 : ContinuousOn (fun q : ℝ × ℝ ↦ p.rG * X q.2 0) (spacetimeDomain l) :=
    (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hsol.continuousOn_X)).comp
      continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hu_lt2 : ContinuousOn (fun q : ℝ × ℝ ↦ u (l q.2) q.2) (spacetimeDomain l) :=
    (hsol.classicalField.continuousOn_u.comp (hl_c.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, (hsol.l_pos ht).le, le_rfl⟩).comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hX2 : ContinuousOn (fun q : ℝ × ℝ ↦ X q.2) (spacetimeDomain l) :=
    hsol.continuousOn_X.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hX'2 : ContinuousOn (fun q : ℝ × ℝ ↦ p.matA *ᵥ X q.2 + ux (l q.2) q.2 • p.vecB)
      (spacetimeDomain l) :=
    (continuousOn_X'_aux hsol).comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hI := continuousOn_kernelInt (continuous_backsteppingKernel p K)
    (fun _ ht ↦ hsol.l_pos ht) hl_c hsol.classicalField.continuousOn_ut
  have hk_lt := continuousOn_comp2 (continuous_backsteppingKernel p K)
    continuous_fst.continuousOn hl2
  refine ((((hsol.classicalField.continuousOn_ut.sub hI).sub (hl'2.mul (hk_lt.mul hu_lt2))).sub
    (continuousOn_dotProduct (continuousOn_comp_sub (continuous_phiKernel p K) hl2) hX'2)).add
    (hl'2.mul (continuousOn_dotProduct (continuousOn_comp_sub (continuous_phiKernelDeriv p K) hl2)
      hX2))).congr fun q _ ↦ backsteppingTransformT_apply p K u ut X _ l _ q.1 q.2

private lemma continuousOn_backsteppingTransformXX {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    ContinuousOn (uncurry (backsteppingTransformXX p K u ux uxx X l)) (spacetimeDomain l) := by
  have hl_c : ContinuousOn l (Ici 0) := fun _ ht ↦ (hsol.hasDerivWithinAt_l ht).continuousWithinAt
  have hl2 : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (spacetimeDomain l) :=
    hl_c.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hX2 : ContinuousOn (fun q : ℝ × ℝ ↦ X q.2) (spacetimeDomain l) :=
    hsol.continuousOn_X.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hI := continuousOn_kernelInt (continuous_backsteppingKernelXX p K)
    (fun _ ht ↦ hsol.l_pos ht) hl_c hsol.classicalField.continuousOn_u
  have hk_xx : ContinuousOn (fun q : ℝ × ℝ ↦ backsteppingKernel p K q.1 q.1) (spacetimeDomain l) :=
    continuousOn_const.congr fun q _ ↦ backsteppingKernel_diag_const p K q.1
  have hkx_xx : ContinuousOn (fun q : ℝ × ℝ ↦ backsteppingKernelX p K q.1 q.1)
      (spacetimeDomain l) :=
    continuousOn_const.congr fun q _ ↦ backsteppingKernelX_diag_const p K q.1
  refine ((((hsol.classicalField.continuousOn_uxx.add
    (hk_xx.mul hsol.classicalField.continuousOn_ux)).add
    (hkx_xx.mul hsol.classicalField.continuousOn_u)).sub hI).sub
    (continuousOn_dotProduct (continuousOn_comp_sub (continuous_phiKernelSecondDeriv p K) hl2)
      hX2)).congr fun q _ ↦ backsteppingTransformXX_apply p K u ux uxx X l q.1 q.2

private lemma continuousOn_backsteppingTransformXT {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    ContinuousOn (uncurry (backsteppingTransformXT p K u ux ut uxt X
      (fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB) l (fun t ↦ p.rG * X t 0)))
      (spacetimeDomain l) := by
  have hl_c : ContinuousOn l (Ici 0) := fun _ ht ↦ (hsol.hasDerivWithinAt_l ht).continuousWithinAt
  have hl2 : ContinuousOn (fun q : ℝ × ℝ ↦ l q.2) (spacetimeDomain l) :=
    hl_c.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hl'2 : ContinuousOn (fun q : ℝ × ℝ ↦ p.rG * X q.2 0) (spacetimeDomain l) :=
    (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hsol.continuousOn_X)).comp
      continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hu_lt2 : ContinuousOn (fun q : ℝ × ℝ ↦ u (l q.2) q.2) (spacetimeDomain l) :=
    (hsol.classicalField.continuousOn_u.comp (hl_c.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, (hsol.l_pos ht).le, le_rfl⟩).comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hX2 : ContinuousOn (fun q : ℝ × ℝ ↦ X q.2) (spacetimeDomain l) :=
    hsol.continuousOn_X.comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hX'2 : ContinuousOn (fun q : ℝ × ℝ ↦ p.matA *ᵥ X q.2 + ux (l q.2) q.2 • p.vecB)
      (spacetimeDomain l) :=
    (continuousOn_X'_aux hsol).comp continuous_snd.continuousOn fun _ hq ↦ hq.1
  have hI := continuousOn_kernelInt (continuous_backsteppingKernelX p K)
    (fun _ ht ↦ hsol.l_pos ht) hl_c hsol.classicalField.continuousOn_ut
  have hk_xx : ContinuousOn (fun q : ℝ × ℝ ↦ backsteppingKernel p K q.1 q.1) (spacetimeDomain l) :=
    continuousOn_const.congr fun q _ ↦ backsteppingKernel_diag_const p K q.1
  have hkx_lt := continuousOn_comp2 (continuous_backsteppingKernelX p K)
    continuous_fst.continuousOn hl2
  refine (((((hsol.classicalField.continuousOn_uxt.add
    (hk_xx.mul hsol.classicalField.continuousOn_ut)).sub hI).sub
    (hl'2.mul (hkx_lt.mul hu_lt2))).sub
    (continuousOn_dotProduct (continuousOn_comp_sub (continuous_phiKernelDeriv p K) hl2) hX'2)).add
    (hl'2.mul (continuousOn_dotProduct
      (continuousOn_comp_sub (continuous_phiKernelSecondDeriv p K) hl2) hX2))).congr
    fun q _ ↦ backsteppingTransformXT_apply p K u ux ut uxt X _ l _ q.1 q.2

/-- Classical $C^{2,1}$ regularity of the forward backstepping transformation on
`spacetimeDomain l`. -/
theorem isClassicalAxonFieldOn_backsteppingTransform
    {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    let X' : ℝ → Fin 2 → ℝ := fun t ↦ p.matA *ᵥ X t + ux (l t) t • p.vecB
    let l' : ℝ → ℝ := fun t ↦ p.rG * X t 0
    IsClassicalAxonFieldOn l (backsteppingTransform p K u X l)
      (backsteppingTransformX p K u ux X l) (backsteppingTransformT p K u ut X X' l l')
      (backsteppingTransformXX p K u ux uxx X l)
      (backsteppingTransformXT p K u ux ut uxt X X' l l') :=
  ⟨fun _ hq ↦ (hasFDerivWithinAt_backsteppingTransform hsol hq).continuousWithinAt,
    fun _ hq ↦ (hasFDerivWithinAt_backsteppingTransformX hsol hq).continuousWithinAt,
    continuousOn_backsteppingTransformT hsol, continuousOn_backsteppingTransformXX hsol,
    continuousOn_backsteppingTransformXT hsol,
    fun _ hq ↦ hasFDerivWithinAt_backsteppingTransform hsol hq,
    fun _ hq ↦ hasFDerivWithinAt_backsteppingTransformX hsol hq⟩

end MovingDomainCalculus

/-! ### 3. Exact Mapping of Closed-Loop Solutions to the Target System -/

section TargetSystemMapping

private lemma vecC_dot_vecB (p : AxonParameters) : p.vecC ⬝ᵥ p.vecB = -p.beta := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma phiKernel_ode_dot (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0)
    (s : ℝ) (v : Fin 2 → ℝ) :
    p.D * (phiKernelSecondDeriv p K s ⬝ᵥ v) +
      (phiKernelDeriv p K s ⬝ᵥ p.vecB) * (p.vecC ⬝ᵥ v) -
      p.a * (phiKernelDeriv p K s ⬝ᵥ v) -
      p.g * (phiKernel p K s ⬝ᵥ v) -
      phiKernel p K s ⬝ᵥ (p.matA *ᵥ v) -
      (p.a / p.D) * (phiKernel p K s ⬝ᵥ p.vecB) * (p.vecC ⬝ᵥ v) = 0 := by
  have h := congrArg (· ⬝ᵥ v) (phiKernel_ode p K hD s)
  have h1 : (phiKernelDeriv p K s ᵥ*
      (Matrix.vecMulVec p.vecB p.vecC - p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ⬝ᵥ v =
      (phiKernelDeriv p K s ⬝ᵥ p.vecB) * (p.vecC ⬝ᵥ v) -
        p.a * (phiKernelDeriv p K s ⬝ᵥ v) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, vecMul_vecMulVec,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h2 : (phiKernel p K s ᵥ*
      (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
        (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC)) ⬝ᵥ v =
      p.g * (phiKernel p K s ⬝ᵥ v) + phiKernel p K s ⬝ᵥ (p.matA *ᵥ v) +
        (p.a / p.D) * (phiKernel p K s ⬝ᵥ p.vecB) * (p.vecC ⬝ᵥ v) := by
    rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_smul, vecMul_vecMulVec, add_dotProduct, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [zero_dotProduct, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, h1, h2] at h
  linarith

private lemma ibp_kernel_ut_abstract {k ky kyy kx kxx u ux uxx ut : ℝ → ℝ} {D a g x l : ℝ}
    (hD : D ≠ 0) (hxl : x ≤ l)
    (hk_c : ContinuousOn k (Icc x l)) (hky_c : ContinuousOn ky (Icc x l))
    (hkyy_c : ContinuousOn kyy (Icc x l)) (hkx_c : ContinuousOn kx (Icc x l))
    (hkxx_c : ContinuousOn kxx (Icc x l)) (hu_c : ContinuousOn u (Icc x l))
    (hux_c : ContinuousOn ux (Icc x l)) (huxx_c : ContinuousOn uxx (Icc x l))
    (hdu : ∀ y ∈ Ioo x l, HasDerivAt u (ux y) y)
    (hdux : ∀ y ∈ Ioo x l, HasDerivAt ux (uxx y) y)
    (hdk : ∀ y ∈ Ioo x l, HasDerivAt k (ky y) y)
    (hdky : ∀ y ∈ Ioo x l, HasDerivAt ky (kyy y) y)
    (hpde : ∀ y ∈ Icc x l, ut y = D * uxx y - a * ux y - g * u y)
    (hkpde : ∀ y ∈ Icc x l, kxx y - kyy y = (a / D) * (kx y + ky y)) :
    (∫ y in x..l, k y * ut y) =
      D * (k l * ux l - ky l * u l - (k x * ux x - ky x * u x)) -
        a * (k l * u l - k x * u x) +
        D * (∫ y in x..l, kxx y * u y) - a * (∫ y in x..l, kx y * u y) -
        g * (∫ y in x..l, k y * u y) := by
  have hi1 : IntervalIntegrable (fun y ↦ k y * uxx y - kyy y * u y) volume x l :=
    ((hk_c.mul huxx_c).sub (hkyy_c.mul hu_c)).intervalIntegrable_of_Icc hxl
  have hi2 : IntervalIntegrable (fun y ↦ k y * ux y + ky y * u y) volume x l :=
    ((hk_c.mul hux_c).add (hky_c.mul hu_c)).intervalIntegrable_of_Icc hxl
  have hi_kxx : IntervalIntegrable (fun y ↦ kxx y * u y) volume x l :=
    (hkxx_c.mul hu_c).intervalIntegrable_of_Icc hxl
  have hi_kx : IntervalIntegrable (fun y ↦ kx y * u y) volume x l :=
    (hkx_c.mul hu_c).intervalIntegrable_of_Icc hxl
  have hi_k : IntervalIntegrable (fun y ↦ k y * u y) volume x l :=
    (hk_c.mul hu_c).intervalIntegrable_of_Icc hxl
  have hibp1 : ∫ y in x..l, (k y * uxx y - kyy y * u y) =
      (k l * ux l - ky l * u l) - (k x * ux x - ky x * u x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxl
      ((hk_c.mul hux_c).sub (hky_c.mul hu_c))
      (fun y hy ↦ (((hdk y hy).mul (hdux y hy)).sub ((hdky y hy).mul (hdu y hy))).congr_deriv
        (by ring))
      hi1
  have hibp2 : ∫ y in x..l, (k y * ux y + ky y * u y) = k l * u l - k x * u x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxl (hk_c.mul hu_c)
      (fun y hy ↦ ((hdk y hy).mul (hdu y hy)).congr_deriv (by ring)) hi2
  have hcongr : ∫ y in x..l, k y * ut y =
      ∫ y in x..l, (D * (k y * uxx y - kyy y * u y) - a * (k y * ux y + ky y * u y)) +
        (D * (kxx y * u y) - a * (kx y * u y) - g * (k y * u y)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hxl] at hy
    have h1 := hpde y hy
    have h2 := hkpde y hy
    rw [h1]
    field_simp [hD] at h2 ⊢
    linear_combination -u y * h2
  have ha1 : IntervalIntegrable (fun y ↦ D * (k y * uxx y - kyy y * u y)) volume x l :=
    hi1.const_mul D
  have ha2 : IntervalIntegrable (fun y ↦ a * (k y * ux y + ky y * u y)) volume x l :=
    hi2.const_mul a
  have hb1 : IntervalIntegrable (fun y ↦ D * (kxx y * u y)) volume x l := hi_kxx.const_mul D
  have hb2 : IntervalIntegrable (fun y ↦ a * (kx y * u y)) volume x l := hi_kx.const_mul a
  have hb3 : IntervalIntegrable (fun y ↦ g * (k y * u y)) volume x l := hi_k.const_mul g
  rw [hcongr, intervalIntegral.integral_add (ha1.sub ha2) ((hb1.sub hb2).sub hb3),
    intervalIntegral.integral_sub ha1 ha2, intervalIntegral.integral_sub (hb1.sub hb2) hb3,
    intervalIntegral.integral_sub hb1 hb2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp1, hibp2]
  ring

private lemma integral_backsteppingKernel_ut {p : AxonParameters} (hD : p.D ≠ 0)
    {K : Fin 2 → ℝ} {γ : ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeDomain l) :
    (∫ y in x..(l t), backsteppingKernel p K x y * ut y t) =
      p.D * (backsteppingKernel p K x (l t) * ux (l t) t -
          backsteppingKernelY p K x (l t) * u (l t) t -
          (backsteppingKernel p K x x * ux x t - backsteppingKernelY p K x x * u x t)) -
        p.a * (backsteppingKernel p K x (l t) * u (l t) t - backsteppingKernel p K x x * u x t) +
        p.D * (∫ y in x..(l t), backsteppingKernelXX p K x y * u y t) -
        p.a * (∫ y in x..(l t), backsteppingKernelX p K x y * u y t) -
        p.g * (∫ y in x..(l t), backsteppingKernel p K x y * u y t) := by
  rcases hxt with ⟨ht, hx0, hxl⟩
  have hmap : MapsTo (fun y ↦ (y, t)) (Icc x (l t)) (spacetimeDomain l) :=
    fun _ hy ↦ ⟨ht, hx0.trans hy.1, hy.2⟩
  exact ibp_kernel_ut_abstract
    (k := fun y ↦ backsteppingKernel p K x y)
    (ky := fun y ↦ backsteppingKernelY p K x y)
    (kyy := fun y ↦ backsteppingKernelYY p K x y)
    (kx := fun y ↦ backsteppingKernelX p K x y)
    (kxx := fun y ↦ backsteppingKernelXX p K x y)
    (u := fun y ↦ u y t) (ux := fun y ↦ ux y t) (uxx := fun y ↦ uxx y t) (ut := fun y ↦ ut y t)
    hD hxl
    ((continuous_backsteppingKernel p K).comp (continuous_const.prodMk continuous_id)).continuousOn
    ((continuous_backsteppingKernelY p K).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    ((continuous_backsteppingKernelYY p K).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    ((continuous_backsteppingKernelX p K).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    ((continuous_backsteppingKernelXX p K).comp
      (continuous_const.prodMk continuous_id)).continuousOn
    (hsol.classicalField.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap)
    (hsol.classicalField.continuousOn_ux.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap)
    (hsol.classicalField.continuousOn_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
      hmap)
    (fun y hy ↦ (hsol.classicalField.hasDerivWithinAt_space ht
      ⟨hx0.trans hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds (hx0.trans_lt hy.1) hy.2))
    (fun y hy ↦ (hsol.classicalField.hasDerivWithinAt_space_deriv ht
      ⟨hx0.trans hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds (hx0.trans_lt hy.1) hy.2))
    (fun y _ ↦ hasDerivAt_backsteppingKernel_snd p K x y)
    (fun y _ ↦ hasDerivAt_backsteppingKernelY_snd p K x y)
    (fun y hy ↦ hsol.pde ⟨ht, hx0.trans hy.1, hy.2⟩)
    (fun y _ ↦ backsteppingKernel_pde p K x y)

/-- Left Robin boundary condition `w_x(0, t) = γ w(0, t)` (`\eqref{tar-BC1}`). -/
theorem backsteppingTransform_bc_left {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    backsteppingTransformX p K u ux X l 0 t = γ * backsteppingTransform p K u X l 0 t := by
  have hlt := (hsol.l_pos ht).le
  have hu_c : ContinuousOn (fun y ↦ u y t) (Icc 0 (l t)) :=
    hsol.classicalField.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hy ↦ ⟨ht, hy.1, hy.2⟩
  have hi_fb : IntervalIntegrable
      (fun y ↦ (feedbackKernelVec p K γ y ⬝ᵥ p.vecB) * u y t) volume 0 (l t) :=
    (((continuous_feedbackKernelVec p K γ).dotProduct continuous_const).continuousOn.mul
      hu_c).intervalIntegrable_of_Icc hlt
  have hi_kx : IntervalIntegrable (fun y ↦ backsteppingKernelX p K 0 y * u y t) volume 0 (l t) :=
    (((continuous_backsteppingKernelX p K).comp
      (continuous_const.prodMk continuous_id)).continuousOn.mul hu_c).intervalIntegrable_of_Icc hlt
  have hint_eq : -(1 / p.D) *
      (∫ y in (0 : ℝ)..(l t), (feedbackKernelVec p K γ y ⬝ᵥ p.vecB) * u y t) -
      (∫ y in (0 : ℝ)..(l t), backsteppingKernelX p K 0 y * u y t) =
      -(γ * (∫ y in (0 : ℝ)..(l t), backsteppingKernel p K 0 y * u y t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hi_fb.const_mul _) hi_kx, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [feedbackKernelVec_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      backsteppingKernelX_def, backsteppingKernel_def, zero_sub]; ring
  rw [backsteppingTransformX_apply, backsteppingTransform_apply, hsol.bc_left ht,
    realControlLaw_apply, backsteppingKernel_diag_const, vecC_dot_vecB]
  have hX_eq : feedbackKernelVec p K γ (l t) ⬝ᵥ X t - phiKernelDeriv p K (0 - l t) ⬝ᵥ X t =
      -(γ * (phiKernel p K (0 - l t) ⬝ᵥ X t)) := by
    rw [feedbackKernelVec_apply, zero_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  linear_combination hint_eq + hX_eq

/-- Right Dirichlet boundary condition `w (l t) t = 0` (`\eqref{tar-BC2}`). -/
theorem backsteppingTransform_bc_right {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    backsteppingTransform p K u X l (l t) t = 0 := by
  rw [backsteppingTransform_apply, intervalIntegral.integral_same, sub_self, phiKernel_zero,
    hsol.bc_right ht]; ring

/-- Closed-loop ODE transformation to the target ODE (`\eqref{tar-ODE}`). -/
theorem closedLoop_target_ode {p : AxonParameters} {K : Fin 2 → ℝ} {γ : ℝ}
    {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X
      (closedLoopMatA p K *ᵥ X t + backsteppingTransformX p K u ux X l (l t) t • p.vecB)
      (Ici 0) t := by
  have hwx : backsteppingTransformX p K u ux X l (l t) t = ux (l t) t - K ⬝ᵥ X t := by
    rw [backsteppingTransformX_apply, intervalIntegral.integral_same, sub_self,
      phiKernelDeriv_zero, backsteppingKernel_diag_const, hsol.bc_right ht, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]; ring
  refine (hsol.hasDerivWithinAt_X ht).congr_deriv ?_
  rw [hwx, closedLoopMatA_def, Matrix.add_mulVec]
  ext i; simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring

/-- Target PDE satisfied by the forward backstepping transformation on `spacetimeDomain l`
(`\eqref{tar-PDE}`). -/
theorem backsteppingTransform_pde {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} {γ : ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) {x t : ℝ}
    (hxt : (x, t) ∈ spacetimeDomain l) :
    let X' : ℝ → Fin 2 → ℝ := fun τ ↦ p.matA *ᵥ X τ + ux (l τ) τ • p.vecB
    let l' : ℝ → ℝ := fun τ ↦ p.rG * X τ 0
    backsteppingTransformT p K u ut X X' l l' x t =
      p.D * backsteppingTransformXX p K u ux uxx X l x t -
        p.a * backsteppingTransformX p K u ux X l x t -
        p.g * backsteppingTransform p K u X l x t +
        (p.rG * X t 0) * (targetForcingVec p K (x - l t) ⬝ᵥ X t) := by
  intro X' l'
  have hD : p.D ≠ 0 := hp.1.ne'
  have hibp := integral_backsteppingKernel_ut hD hsol hxt
  have hky_r : p.D * backsteppingKernelY p K x (l t) =
      phiKernelDeriv p K (x - l t) ⬝ᵥ p.vecB := by rw [backsteppingKernelY_def]; field_simp [hD]
  have hky_x : p.D * backsteppingKernelY p K x x = -(p.D * backsteppingKernelX p K x x) := by
    linear_combination p.D * backsteppingKernel_diag p K x
  have huxl : -p.D * backsteppingKernel p K x (l t) * ux (l t) t -
      phiKernel p K (x - l t) ⬝ᵥ (ux (l t) t • p.vecB) = 0 := by
    rw [backsteppingKernel_right, dotProduct_smul, smul_eq_mul]; field_simp [hD]; ring
  have hkr_a : p.a * backsteppingKernel p K x (l t) =
      -(p.a / p.D) * (phiKernel p K (x - l t) ⬝ᵥ p.vecB) := by
    rw [backsteppingKernel_right]; ring
  rw [backsteppingTransformT_apply, backsteppingTransformXX_apply, backsteppingTransformX_apply,
    backsteppingTransform_apply, hsol.pde hxt, hibp, hsol.bc_right hxt.1,
    targetForcingVec_dotProduct, dotProduct_add]
  linear_combination huxl + (p.vecC ⬝ᵥ X t) * hkr_a + (p.vecC ⬝ᵥ X t) * hky_r -
    u x t * hky_x + phiKernel_ode_dot p K hD (x - l t) (X t)

/-- **Exact backstepping mapping of closed-loop solutions onto the target PDE--ODE system**
(`\eqref{bkst}` → `\eqref{tar-PDE}`--`\eqref{tar-ODE}`). -/
theorem isTargetSystemSol_of_isClosedLoopSol {p : AxonParameters} (hp : p.IsPhysical)
    {K : Fin 2 → ℝ} {γ : ℝ} {u ux ut uxx uxt : ℝ → ℝ → ℝ} {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ}
    (hsol : IsClosedLoopSol p K γ u ux ut uxx uxt X l) :
    let X' : ℝ → Fin 2 → ℝ := fun τ ↦ p.matA *ᵥ X τ + ux (l τ) τ • p.vecB
    let l' : ℝ → ℝ := fun τ ↦ p.rG * X τ 0
    IsTargetSystemSol p K γ (backsteppingTransform p K u X l)
      (backsteppingTransformX p K u ux X l) (backsteppingTransformT p K u ut X X' l l')
      (backsteppingTransformXX p K u ux uxx X l) (backsteppingTransformXT p K u ux ut uxt X X' l l')
      X l :=
  ⟨isClassicalAxonFieldOn_backsteppingTransform hsol, hsol.continuousOn_X,
    fun _ ht ↦ hsol.l_pos ht, fun _ ht ↦ hsol.l_eq ht,
    fun _ _ hxt ↦ backsteppingTransform_pde hp hsol hxt,
    fun _ ht ↦ backsteppingTransform_bc_left hsol ht,
    fun _ ht ↦ backsteppingTransform_bc_right hsol ht,
    fun _ ht ↦ closedLoop_target_ode hsol ht⟩

end TargetSystemMapping

end Papers.arxiv_2109_14095

end
