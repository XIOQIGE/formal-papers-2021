module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2104_11987.Foundations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# In-Depth Analysis of the Critical-Case (TRIGS) Dynamic

This module formalizes Section 3 of Hedy Attouch and Szilárd Csaba László, *Convex optimization
via inertial algorithms with vanishing Tikhonov regularization: fast convergence to the minimum
norm solution* (`arXiv:2104.11987v1`, CC0 1.0), analyzing the critical-case inertial gradient system
with vanishing Tikhonov regularization `ε(t) = c / t^2` and damping `α / t` on `[t₀, +∞)`:
$$\ddot{x}(t) + \frac{\alpha}{t} \dot{x}(t) + \nabla f(x(t)) + \frac{c}{t^2} x(t) = 0,$$
where `t₀ > 0`, `c > 0`, and `α ≥ 3`, in an arbitrary complete real Hilbert space `H`.

## Main declarations

* Critical-case solution predicate and API:
  `Papers.«arxiv-2104.11987».IsCriticalTrigsSol`,
  `Papers.«arxiv-2104.11987».isCriticalTrigsSol_def`,
  `Papers.«arxiv-2104.11987».isCriticalTrigsSol_iff`,
  `Papers.«arxiv-2104.11987».IsCriticalTrigsSol.continuousOn`,
  `Papers.«arxiv-2104.11987».isCriticalTrigsSol_iff_isTrigsSol`,
  `Papers.«arxiv-2104.11987».isCriticalTrigsSol_inv_smul_zero`.
* Convergence rates for objective values, trajectory boundedness, and velocity decay:
  `Papers.«arxiv-2104.11987».critical_trigs_rate_alpha_eq_three`,
  `Papers.«arxiv-2104.11987».critical_trigs_rate_alpha_gt_three`,
  `Papers.«arxiv-2104.11987».critical_trigs_derivWithin_rate_alpha_gt_three`,
  `Papers.«arxiv-2104.11987».critical_trigs_convergence_rate`.
* Strong convergence to the minimum-norm minimizer for `α > 3`:
  `Papers.«arxiv-2104.11987».critical_trigs_strong_convergence`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`, Section 3
  `\label{sec:critical}`):
  - `\label{DynSys-crit}`: `Papers.«arxiv-2104.11987».IsCriticalTrigsSol`,
    `Papers.«arxiv-2104.11987».isCriticalTrigsSol_iff_isTrigsSol`.
  - `\label{RateConvergenceResult}`:
    `Papers.«arxiv-2104.11987».critical_trigs_rate_alpha_eq_three`,
    `Papers.«arxiv-2104.11987».critical_trigs_rate_alpha_gt_three`,
    `Papers.«arxiv-2104.11987».critical_trigs_derivWithin_rate_alpha_gt_three`,
    `Papers.«arxiv-2104.11987».critical_trigs_convergence_rate`.
  - `\label{StrongConvergence}`: `Papers.«arxiv-2104.11987».critical_trigs_strong_convergence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Bornology Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Critical-case (TRIGS) solution predicate -/

section CriticalTrigsPredicate

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A classical solution `x : ℝ → H` on `[t₀, +∞)` of the critical-case (TRIGS) dynamic
`x''(t) + (α / t) • x'(t) + ∇f(x(t)) + (c / t^2) • x(t) = 0`. -/
def IsCriticalTrigsSol (g : H → H) (α c t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
    ∀ t ∈ Ici t₀,
      HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t

/-- Definitional characterization of `IsCriticalTrigsSol`. -/
theorem isCriticalTrigsSol_def (g : H → H) (α c t₀ : ℝ) (x : ℝ → H) :
    IsCriticalTrigsSol g α c t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀,
          HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t :=
  Iff.rfl

/-- Simp characterization of `IsCriticalTrigsSol`. -/
@[simp, grind =]
theorem isCriticalTrigsSol_iff {g : H → H} {α c t₀ : ℝ} {x : ℝ → H} :
    IsCriticalTrigsSol g α c t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀,
          HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t :=
  Iff.rfl

/-- Every critical-case (TRIGS) solution trajectory is continuous on `[t₀, +∞)`. -/
theorem IsCriticalTrigsSol.continuousOn {g : H → H} {α c t₀ : ℝ} {x : ℝ → H}
    (hsol : IsCriticalTrigsSol g α c t₀ x) : ContinuousOn x (Ici t₀) := by
  obtain ⟨_, -, hderiv⟩ := isCriticalTrigsSol_iff.mp hsol
  exact fun t ht ↦ (hderiv t ht).1.continuousWithinAt

/-- When `c > 0` and `t₀ > 0`, the critical-case dynamic with damping `α / t` and Tikhonov
parameter `c / t ^ 2` coincides with the general (TRIGS) dynamic for `δ = α / √c` and
`ε(t) = c / t ^ 2`. -/
theorem isCriticalTrigsSol_iff_isTrigsSol {g : H → H} {α c t₀ : ℝ} {x : ℝ → H}
    (hc : 0 < c) (ht₀ : 0 < t₀) :
    IsCriticalTrigsSol g α c t₀ x ↔
      IsTrigsSol g (α / Real.sqrt c) (fun t ↦ c / t ^ 2) t₀ x := by
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcoeff : ∀ t ∈ Ici t₀, α / Real.sqrt c * Real.sqrt (c / t ^ 2) = α / t := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [Real.sqrt_div hc.le, Real.sqrt_sq ht_pos.le]
    field_simp [hsqrt_c.ne', ht_pos.ne']
  rw [isCriticalTrigsSol_iff, isTrigsSol_iff]
  constructor
  · rintro ⟨v, hv_cont, hderiv⟩
    refine ⟨v, hv_cont, fun t ht ↦ ?_⟩
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    refine ⟨hx_d, ?_⟩
    rwa [hcoeff t ht]
  · rintro ⟨v, hv_cont, hderiv⟩
    refine ⟨v, hv_cont, fun t ht ↦ ?_⟩
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    refine ⟨hx_d, ?_⟩
    rwa [hcoeff t ht] at hv_d

/-- Explicit non-degenerate solution family for the critical-case dynamic with zero gradient:
for any `α : ℝ`, `t₀ > 0`, and `u : H`, the curve `x(t) = t⁻¹ • u` solves the critical-case ODE
with `c = α - 2` on `[t₀, +∞)`. -/
theorem isCriticalTrigsSol_inv_smul_zero (α : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) (u : H) :
    IsCriticalTrigsSol (fun _ ↦ (0 : H)) α (α - 2) t₀ (fun t ↦ t⁻¹ • u) := by
  rw [isCriticalTrigsSol_iff]
  refine ⟨fun t ↦ -(t ^ 2)⁻¹ • u, ?_, fun t ht ↦ ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Ici t₀) := by
      refine ContinuousOn.neg ?_
      refine ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦ ?_
      exact pow_ne_zero 2 (ht₀.trans_le ht).ne'
    exact hcont.smul continuousOn_const
  · have ht_pos : 0 < t := ht₀.trans_le ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hx_d : HasDerivWithinAt (fun τ : ℝ ↦ τ⁻¹ • u) (-(t ^ 2)⁻¹ • u) (Ici t₀) t := by
      have hd : HasDerivAt (fun τ : ℝ ↦ τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht_ne
      simpa only [neg_smul] using (hd.smul_const u).hasDerivWithinAt
    have hv_d : HasDerivWithinAt (fun τ : ℝ ↦ -(τ ^ 2)⁻¹ • u)
        (-(α / t) • (-(t ^ 2)⁻¹ • u) - 0 - ((α - 2) / t ^ 2) • (t⁻¹ • u)) (Ici t₀) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
          hasDerivAt_pow 2 t
      have hinv : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
        hsq.inv (pow_ne_zero 2 ht_ne)
      have hneg : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2)⁻¹) (2 / t ^ 3) t := by
        have h1 := hinv.neg
        have halg : -(-(2 * t) / (t ^ 2) ^ 2) = 2 / t ^ 3 := by
          field_simp [ht_ne]
        rwa [halg] at h1
      have hsmul : HasDerivWithinAt (fun τ : ℝ ↦ -(τ ^ 2)⁻¹ • u) ((2 / t ^ 3) • u) (Ici t₀) t := by
        have hfn : (fun τ : ℝ ↦ -(τ ^ 2)⁻¹ • u) = fun τ : ℝ ↦ (-(τ ^ 2)⁻¹) • u := by
          ext τ; rw [neg_smul]
        rw [hfn]
        exact (hneg.smul_const u).hasDerivWithinAt
      have hrhs : (2 / t ^ 3) • u =
          -(α / t) • (-(t ^ 2)⁻¹ • u) - 0 - ((α - 2) / t ^ 2) • (t⁻¹ • u) := by
        rw [sub_zero, smul_smul, smul_smul, ← sub_smul]
        congr 1
        field_simp [ht_ne]
        ring
      rwa [hrhs] at hsmul
    exact ⟨hx_d, hv_d⟩

end CriticalTrigsPredicate

/-! ### Section 2: Shared Lyapunov analysis -/

section CriticalLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def critEnergy (f : H → ℝ) (xStar : H) (c K : ℝ) (x v : ℝ → H) (t : ℝ) : ℝ :=
  (f (x t) - f xStar) + (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 +
    (1 / 2) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2

private noncomputable def critEnergyDeriv (g : H → H) (xStar : H) (α c K : ℝ) (x v : ℝ → H)
    (t : ℝ) : ℝ :=
  -(c / t ^ 3) * ‖x t‖ ^ 2 - (K ^ 2 / t ^ 3) * ‖x t - xStar‖ ^ 2 +
    ((K ^ 2 - α * K - K) / t ^ 2) * ⟪v t, x t - xStar⟫_ℝ + ((K - α) / t) * ‖v t‖ ^ 2 -
    (K / t) * ⟪g (x t) + (c / t ^ 2) • x t, x t - xStar⟫_ℝ

omit [CompleteSpace H] in
private lemma critEnergy_nonneg {f : H → ℝ} {xStar : H} {c K : ℝ} {x v : ℝ → H} {t : ℝ}
    (hc : 0 < c) (hxStar : IsMinOn f Set.univ xStar) :
    0 ≤ critEnergy f xStar c K x v t := by
  have h1 : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
  have h2 : 0 ≤ (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
  simp only [critEnergy]
  linarith

private lemma hasDerivAt_const_div_id {a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ a / τ) (-(a / t ^ 2)) t := by
  have hinv : HasDerivAt (fun τ : ℝ ↦ τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have hmul : HasDerivAt (fun τ : ℝ ↦ a * τ⁻¹) (a * -(t ^ 2)⁻¹) t := hinv.const_mul a
  have hfn : (fun τ : ℝ ↦ a * τ⁻¹) = fun τ : ℝ ↦ a / τ := by
    ext τ; rw [div_eq_mul_inv]
  rw [hfn] at hmul
  have hval : a * -(t ^ 2)⁻¹ = -(a / t ^ 2) := by
    field_simp [ht]
  rwa [hval] at hmul

private lemma hasDerivAt_const_div_two_mul_sq {a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ a / (2 * τ ^ 2)) (-(a / t ^ 3)) t := by
  have hsq : HasDerivAt (fun τ : ℝ ↦ 2 * τ ^ 2) (4 * t) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
        hasDerivAt_pow 2 t
    have h2 := h1.const_mul 2
    have halg : (2 : ℝ) * (2 * t) = 4 * t := by ring
    rwa [halg] at h2
  have hne : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht)
  have hinv : HasDerivAt (fun τ : ℝ ↦ a * (2 * τ ^ 2)⁻¹) (a * (-(4 * t) / (2 * t ^ 2) ^ 2)) t :=
    (hsq.inv hne).const_mul a
  have hfn : (fun τ : ℝ ↦ a * (2 * τ ^ 2)⁻¹) = fun τ : ℝ ↦ a / (2 * τ ^ 2) := by
    ext τ; rw [div_eq_mul_inv]
  rw [hfn] at hinv
  have hval : a * (-(4 * t) / (2 * t ^ 2) ^ 2) = -(a / t ^ 3) := by
    field_simp [ht]
    ring
  rwa [hval] at hinv

private lemma hasDerivWithinAt_critEnergy {f : H → ℝ} {g : H → H} {xStar : H}
    {α c K t₀ : ℝ} {x v : ℝ → H}
    (ht₀ : 0 < t₀) (hg : ∀ y, HasGradientAt f (g y) y)
    (hderiv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (critEnergy f xStar c K x v)
      (critEnergyDeriv g xStar α c K x v t) (Ici t₀) t := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have ht_ne : t ≠ 0 := ht_pos.ne'
  obtain ⟨hx_d, hv_d⟩ := hderiv t ht
  have hf_d : HasDerivWithinAt (fun τ ↦ f (x τ) - f xStar) ⟪g (x t), v t⟫_ℝ (Ici t₀) t := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hg (x t))).comp_hasDerivWithinAt t hx_d
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, sub_zero] using
      hfd.sub_const (f xStar)
  have hnorm_x_d : HasDerivWithinAt (fun τ ↦ ‖x τ‖ ^ 2) (2 * ⟪x t, v t⟫_ℝ) (Ici t₀) t := by
    have hinner := hx_d.inner ℝ hx_d
    have hfn : (fun τ ↦ ⟪x τ, x τ⟫_ℝ) = fun τ ↦ ‖x τ‖ ^ 2 := by
      ext τ; rw [real_inner_self_eq_norm_sq]
    rw [hfn] at hinner
    have hval : ⟪x t, v t⟫_ℝ + ⟪v t, x t⟫_ℝ = 2 * ⟪x t, v t⟫_ℝ := by
      rw [real_inner_comm (v t) (x t)]; ring
    rwa [hval] at hinner
  have htikh_d : HasDerivWithinAt (fun τ ↦ (c / (2 * τ ^ 2)) * ‖x τ‖ ^ 2)
      (-(c / t ^ 3) * ‖x t‖ ^ 2 + (c / t ^ 2) * ⟪x t, v t⟫_ℝ) (Ici t₀) t := by
    have hmul := (hasDerivAt_const_div_two_mul_sq (a := c) ht_ne).hasDerivWithinAt.fun_mul hnorm_x_d
    have hval : -(c / t ^ 3) * ‖x t‖ ^ 2 + (c / (2 * t ^ 2)) * (2 * ⟪x t, v t⟫_ℝ) =
        -(c / t ^ 3) * ‖x t‖ ^ 2 + (c / t ^ 2) * ⟪x t, v t⟫_ℝ := by
      field_simp [ht_ne]
    rwa [hval] at hmul
  set w : ℝ → H := fun τ ↦ (K / τ) • (x τ - xStar) + v τ
  set w' : H := -(K / t ^ 2) • (x t - xStar) + ((K - α) / t) • v t -
    (g (x t) + (c / t ^ 2) • x t)
  have hw_d : HasDerivWithinAt w w' (Ici t₀) t := by
    have hsmul : HasDerivWithinAt (fun τ ↦ (K / τ) • (x τ - xStar))
        ((K / t) • v t + -(K / t ^ 2) • (x t - xStar)) (Ici t₀) t :=
      (hasDerivAt_const_div_id (a := K) ht_ne).hasDerivWithinAt.smul (hx_d.sub_const xStar)
    have hsum : HasDerivWithinAt w
        ((K / t) • v t + -(K / t ^ 2) • (x t - xStar) +
          (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t)) (Ici t₀) t :=
      hsmul.fun_add hv_d
    have hvec : (K / t) • v t + -(K / t ^ 2) • (x t - xStar) +
        (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) = w' := by
      have hsub : (K / t) • v t + -(α / t) • v t = ((K - α) / t) • v t := by
        rw [← add_smul, ← sub_eq_add_neg, sub_div]
      calc
        (K / t) • v t + -(K / t ^ 2) • (x t - xStar) +
            (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t)
            = -(K / t ^ 2) • (x t - xStar) + ((K / t) • v t + -(α / t) • v t) -
                (g (x t) + (c / t ^ 2) • x t) := by abel
        _ = w' := by rw [hsub]
    rwa [hvec] at hsum
  have hhalf_w_d : HasDerivWithinAt (fun τ ↦ (1 / 2) * ‖w τ‖ ^ 2) ⟪w', w t⟫_ℝ (Ici t₀) t := by
    have hinner := (hw_d.inner ℝ hw_d).const_mul (1 / 2 : ℝ)
    have hfn : (fun τ ↦ (1 / 2 : ℝ) * ⟪w τ, w τ⟫_ℝ) = fun τ ↦ (1 / 2) * ‖w τ‖ ^ 2 := by
      ext τ; rw [real_inner_self_eq_norm_sq]
    rw [hfn] at hinner
    have hval : (1 / 2 : ℝ) * (⟪w t, w'⟫_ℝ + ⟪w', w t⟫_ℝ) = ⟪w', w t⟫_ℝ := by
      rw [real_inner_comm (w t) w']; ring
    rwa [hval] at hinner
  have htot := (hf_d.fun_add htikh_d).fun_add hhalf_w_d
  have hexp : ⟪g (x t), v t⟫_ℝ + (-(c / t ^ 3) * ‖x t‖ ^ 2 + (c / t ^ 2) * ⟪x t, v t⟫_ℝ) +
      ⟪w', w t⟫_ℝ = critEnergyDeriv g xStar α c K x v t := by
    have h1 : ⟪x t - xStar, x t - xStar⟫_ℝ = ‖x t - xStar‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : ⟪x t - xStar, v t⟫_ℝ = ⟪v t, x t - xStar⟫_ℝ := real_inner_comm _ _
    simp only [w, w', critEnergyDeriv, inner_add_right, inner_sub_left, inner_add_left,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, h1, h2]
    field_simp [ht_ne]
    ring
  rwa [hexp] at htot

private lemma critEnergyDeriv_add_mul_le {f : H → ℝ} {g : H → H} {xStar : H}
    {α c K : ℝ} {x v : ℝ → H} {t : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hK : 0 ≤ K) (ht : 0 < t) :
    critEnergyDeriv g xStar α c K x v t +
        ((α - K + 1) / t) * critEnergy f xStar c K x v t ≤
      ((α - 2 * K + 1) / t) * (f (x t) - f xStar) +
      (((α - 2 * K - 1) * c) / (2 * t ^ 3)) * ‖x t‖ ^ 2 +
      (((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 +
      ((K - α + 1) / (2 * t)) * ‖v t‖ ^ 2 +
      ((c * K) / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
  have ht_ne : t ≠ 0 := ht.ne'
  have hsc := tikhonovObj_sub_ge_grad (ε := c / t ^ 2) hf (hg (x t)) xStar
  simp only [tikhonovObj_apply] at hsc
  have hneg_inner :
      ⟪g (x t) + (c / t ^ 2) • x t, xStar - x t⟫_ℝ =
        -⟪g (x t) + (c / t ^ 2) • x t, x t - xStar⟫_ℝ := by
    rw [← neg_sub (x t) xStar, inner_neg_right]
  rw [hneg_inner, norm_sub_rev xStar (x t)] at hsc
  have hKt_nonneg : 0 ≤ K / t := div_nonneg hK ht.le
  have hgrad_mul :
      -(K / t) * ⟪g (x t) + (c / t ^ 2) • x t, x t - xStar⟫_ℝ ≤
        -(K / t) * (f (x t) - f xStar) - (K * c / (2 * t ^ 3)) * ‖x t‖ ^ 2 -
        (K * c / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 + (K * c / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsc hKt_nonneg
    have h2 : (K / t) * ((c / t ^ 2) / 2) = K * c / (2 * t ^ 3) := by
      field_simp [ht_ne]
    nlinarith
  have hw_sq :
      ‖(K / t) • (x t - xStar) + v t‖ ^ 2 =
        (K ^ 2 / t ^ 2) * ‖x t - xStar‖ ^ 2 + 2 * (K / t) * ⟪v t, x t - xStar⟫_ℝ + ‖v t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hKt_nonneg, mul_pow, div_pow,
      real_inner_smul_left, real_inner_comm (x t - xStar) (v t)]
    ring
  have hμE :
      ((α - K + 1) / t) * critEnergy f xStar c K x v t =
        ((α - K + 1) / t) * (f (x t) - f xStar) +
        ((α - K + 1) * c / (2 * t ^ 3)) * ‖x t‖ ^ 2 +
        ((α - K + 1) * K ^ 2 / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 +
        ((α - K + 1) * K / t ^ 2) * ⟪v t, x t - xStar⟫_ℝ +
        ((α - K + 1) / (2 * t)) * ‖v t‖ ^ 2 := by
    simp only [critEnergy, hw_sq]
    field_simp [ht_ne]
    ring
  have hcomb :
      (-(c / t ^ 3) * ‖x t‖ ^ 2 - (K ^ 2 / t ^ 3) * ‖x t - xStar‖ ^ 2 +
          ((K ^ 2 - α * K - K) / t ^ 2) * ⟪v t, x t - xStar⟫_ℝ + ((K - α) / t) * ‖v t‖ ^ 2 +
          (-(K / t) * (f (x t) - f xStar) - (K * c / (2 * t ^ 3)) * ‖x t‖ ^ 2 -
            (K * c / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 + (K * c / (2 * t ^ 3)) * ‖xStar‖ ^ 2)) +
        (((α - K + 1) / t) * (f (x t) - f xStar) +
          ((α - K + 1) * c / (2 * t ^ 3)) * ‖x t‖ ^ 2 +
          ((α - K + 1) * K ^ 2 / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 +
          ((α - K + 1) * K / t ^ 2) * ⟪v t, x t - xStar⟫_ℝ +
          ((α - K + 1) / (2 * t)) * ‖v t‖ ^ 2) =
      ((α - 2 * K + 1) / t) * (f (x t) - f xStar) +
        (((α - 2 * K - 1) * c) / (2 * t ^ 3)) * ‖x t‖ ^ 2 +
        (((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 +
        ((K - α + 1) / (2 * t)) * ‖v t‖ ^ 2 +
        ((c * K) / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
    field_simp [ht_ne]
    ring
  simp only [critEnergyDeriv]
  linarith

private noncomputable def critEta (α c : ℝ) : ℝ :=
  min ((α - 3) / 4) (c / α)

private noncomputable def critK (α c : ℝ) : ℝ :=
  α - 1 - critEta α c

private lemma critParam_props {α c : ℝ} (hα : 3 < α) (hc : 0 < c) :
    0 < critEta α c ∧
    0 < critK α c ∧
    α - 2 * critK α c + 1 < 0 ∧
    α - 2 * critK α c - 1 < 0 ∧
    (α - critK α c - 1) * critK α c ^ 2 - critK α c * c ≤ 0 ∧
    critK α c - α + 1 < 0 := by
  set η := critEta α c
  set K := critK α c
  have hα_pos : 0 < α := by linarith
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hc hα_pos)
  have hη_le1 : η ≤ (α - 3) / 4 := min_le_left _ _
  have hη_le2 : η ≤ c / α := min_le_right _ _
  have hK_def : K = α - 1 - η := rfl
  have hK_pos : 0 < K := by linarith
  have hK_lt_α : K < α := by linarith
  have h1 : α - 2 * K + 1 < 0 := by linarith
  have h2 : α - 2 * K - 1 < 0 := by linarith
  have h3 : (α - K - 1) * K ^ 2 - K * c ≤ 0 := by
    have hηK : η * K ≤ c := by
      have hm1 : η * K ≤ (c / α) * K := mul_le_mul_of_nonneg_right hη_le2 hK_pos.le
      have hm2 : (c / α) * K ≤ (c / α) * α :=
        mul_le_mul_of_nonneg_left hK_lt_α.le (div_pos hc hα_pos).le
      have hcancel : (c / α) * α = c := div_mul_cancel₀ c hα_pos.ne'
      linarith
    have hfac : (α - K - 1) * K ^ 2 - K * c = K * (η * K - c) := by
      rw [hK_def]; ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hK_pos.le (sub_nonpos.mpr hηK)
  have h4 : K - α + 1 < 0 := by linarith
  exact ⟨hη_pos, hK_pos, h1, h2, h3, h4⟩

private lemma critEnergy_bound_alpha_gt_three {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x v : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar)
    (hderiv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t) :
    ∃ C ≥ 0, ∀ t ∈ Ici t₀, critEnergy f xStar c (critK α c) x v t ≤ C / t ^ 2 := by
  set η := critEta α c
  set K := critK α c
  set p := α - K + 1
  obtain ⟨hη_pos, hK_pos, hα2K1, hα2K_1, hquad, hKα1⟩ := critParam_props hα hc
  have hp_eq : p = η + 2 := by simp only [p, K, critK]; ring
  set ℰ := critEnergy f xStar c K x v
  set ℰ' := critEnergyDeriv g xStar α c K x v
  have hdiff_ineq : ∀ t ∈ Ici t₀, ℰ' t + (p / t) * ℰ t ≤ (c * K / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hbase := critEnergyDeriv_add_mul_le (α := α) (c := c) (x := x) (v := v) (xStar := xStar)
      hf hg hK_pos.le ht_pos
    have hf_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
    have ht1 : ((α - 2 * K + 1) / t) * (f (x t) - f xStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα2K1.le ht_pos.le) hf_nonneg
    have ht2 : (((α - 2 * K - 1) * c) / (2 * t ^ 3)) * ‖x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hα2K_1.le hc.le)
          (by positivity))
        (sq_nonneg _)
    have ht3 : (((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hquad (by positivity))
        (sq_nonneg _)
    have ht4 : ((K - α + 1) / (2 * t)) * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hKα1.le (by positivity))
        (sq_nonneg _)
    simpa only [ℰ, ℰ', p] using hbase.trans (by linarith)
  set A : ℝ := c * K * ‖xStar‖ ^ 2 / (2 * η)
  set G : ℝ → ℝ := fun t ↦ t ^ p * ℰ t - A * t ^ η
  have hG_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt G (t ^ p * (ℰ' t + (p / t) * ℰ t - (c * K / (2 * t ^ 3)) * ‖xStar‖ ^ 2))
        (Ici t₀) t := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have htp_d : HasDerivWithinAt (fun τ : ℝ ↦ τ ^ p) (p * t ^ (p - 1)) (Ici t₀) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
    have htη_d : HasDerivWithinAt (fun τ : ℝ ↦ A * τ ^ η) (A * (η * t ^ (η - 1))) (Ici t₀) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul A).hasDerivWithinAt
    have hℰ_d : HasDerivWithinAt ℰ (ℰ' t) (Ici t₀) t :=
      hasDerivWithinAt_critEnergy ht₀ hg hderiv ht
    have hsub := (htp_d.fun_mul hℰ_d).fun_sub htη_d
    have hrpow1 : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hrpow2 : t ^ p = t ^ (η - 1) * t ^ 3 := by
      conv_lhs => rw [show p = (η - 1) + 3 by linarith]
      rw [Real.rpow_add ht_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have halg : p * t ^ (p - 1) * ℰ t + t ^ p * ℰ' t - A * (η * t ^ (η - 1)) =
        t ^ p * (ℰ' t + (p / t) * ℰ t - (c * K / (2 * t ^ 3)) * ‖xStar‖ ^ 2) := by
      have hterm1 : p * t ^ (p - 1) * ℰ t = t ^ p * ((p / t) * ℰ t) := by
        rw [hrpow1]
        field_simp [ht_pos.ne']
      have hterm2 : A * (η * t ^ (η - 1)) = t ^ p * ((c * K / (2 * t ^ 3)) * ‖xStar‖ ^ 2) := by
        rw [hrpow2]
        have hη_ne : η ≠ 0 := hη_pos.ne'
        simp only [A]
        field_simp [ht_pos.ne', hη_ne]
      linarith
    rwa [halg] at hsub
  have hG_anti : AntitoneOn G (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hG_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hG_deriv t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have ht_mem : t ∈ Ici t₀ := interior_subset ht
    have ht_pos : 0 < t := ht₀.trans_le ht_mem
    have hle := hdiff_ineq t ht_mem
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos p).le (by linarith)
  set C : ℝ := A + t₀ ^ 2 * ℰ t₀
  have hℰ0_nonneg : 0 ≤ ℰ t₀ := critEnergy_nonneg hc hxStar
  have hA_nonneg : 0 ≤ A := by
    simp only [A]
    positivity
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hGt_le : G t ≤ G t₀ := hG_anti self_mem_Ici ht ht
  have hAt₀_nonneg : 0 ≤ A * t₀ ^ η :=
    mul_nonneg hA_nonneg (Real.rpow_pos_of_pos ht₀ η).le
  have htp_split : t ^ p = t ^ η * t ^ 2 := by
    rw [hp_eq, Real.rpow_add ht_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ht₀p_split : t₀ ^ p = t₀ ^ η * t₀ ^ 2 := by
    rw [hp_eq, Real.rpow_add ht₀, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow_mono : t₀ ^ η ≤ t ^ η := Real.rpow_le_rpow ht₀.le ht hη_pos.le
  have hbound_η : t ^ η * (t ^ 2 * ℰ t) ≤ t ^ η * C := by
    have h1 : t ^ p * ℰ t ≤ A * t ^ η + t₀ ^ p * ℰ t₀ := by
      simp only [G] at hGt_le
      linarith
    have h2 : t₀ ^ η * (t₀ ^ 2 * ℰ t₀) ≤ t ^ η * (t₀ ^ 2 * ℰ t₀) :=
      mul_le_mul_of_nonneg_right hrpow_mono (mul_nonneg (sq_nonneg t₀) hℰ0_nonneg)
    rw [htp_split, ht₀p_split] at h1
    simp only [C]
    linarith
  have hbound_sq : t ^ 2 * ℰ t ≤ C :=
    le_of_mul_le_mul_left hbound_η (Real.rpow_pos_of_pos ht_pos η)
  exact (le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr (by linarith)

end CriticalLyapunov

/-! ### Section 3: Convergence rates of values and velocities -/

section ConvergenceRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Critical-case convergence rate for `α = 3`.** Along any classical solution `x` on `[t₀, +∞)`
of the critical-case (TRIGS) dynamic with `α = 3`, `c > 0`, and `t₀ > 0`, the objective excess
satisfies `f(x(t)) - f(xStar) = O(log t / t^2)` as `t → +∞`. -/
theorem critical_trigs_rate_alpha_eq_three {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : α = 3)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ Real.log t / t ^ 2) := by
  subst hα
  obtain ⟨v, -, hderiv⟩ := isCriticalTrigsSol_iff.mp hsol
  set ℰ := critEnergy f xStar c 2 x v
  set ℰ' := critEnergyDeriv g xStar 3 c 2 x v
  have hdiff_ineq : ∀ t ∈ Ici t₀, ℰ' t + (2 / t) * ℰ t ≤ (c / t ^ 3) * ‖xStar‖ ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hbase := critEnergyDeriv_add_mul_le (α := 3) (c := c) (K := 2) (x := x) (v := v)
      (xStar := xStar) hf hg (by norm_num) ht_pos
    have h1 : 0 ≤ (c / t ^ 3) * ‖x t‖ ^ 2 := by positivity
    have h2 : 0 ≤ (c / t ^ 3) * ‖x t - xStar‖ ^ 2 := by positivity
    have hsimp :
        ℰ' t + (2 / t) * ℰ t ≤
          -(c / t ^ 3) * ‖x t‖ ^ 2 - (c / t ^ 3) * ‖x t - xStar‖ ^ 2 +
            (c / t ^ 3) * ‖xStar‖ ^ 2 := by
      have hlhs : ((3 - 2 + 1 : ℝ) / t) * ℰ t = (2 / t) * ℰ t := by ring
      have hrhs :
          ((3 - 2 * 2 + 1 : ℝ) / t) * (f (x t) - f xStar) +
          (((3 - 2 * 2 - 1) * c) / (2 * t ^ 3)) * ‖x t‖ ^ 2 +
          (((3 - 2 - 1) * 2 ^ 2 - 2 * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 +
          ((2 - 3 + 1) / (2 * t)) * ‖v t‖ ^ 2 +
          ((c * 2) / (2 * t ^ 3)) * ‖xStar‖ ^ 2 =
          -(c / t ^ 3) * ‖x t‖ ^ 2 - (c / t ^ 3) * ‖x t - xStar‖ ^ 2 +
            (c / t ^ 3) * ‖xStar‖ ^ 2 := by
        ring
      simp only [ℰ, ℰ'] at hlhs ⊢
      linarith
    linarith
  set G : ℝ → ℝ := fun t ↦ t ^ 2 * ℰ t - c * ‖xStar‖ ^ 2 * Real.log t
  have hG_deriv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt G (t ^ 2 * (ℰ' t + (2 / t) * ℰ t - (c / t ^ 3) * ‖xStar‖ ^ 2))
        (Ici t₀) t := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hsq_d : HasDerivWithinAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) (Ici t₀) t := by
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
        (hasDerivAt_pow 2 t).hasDerivWithinAt
    have hlog_d : HasDerivWithinAt (fun τ : ℝ ↦ c * ‖xStar‖ ^ 2 * Real.log τ)
        (c * ‖xStar‖ ^ 2 * t⁻¹) (Ici t₀) t :=
      ((Real.hasDerivAt_log ht_pos.ne').const_mul (c * ‖xStar‖ ^ 2)).hasDerivWithinAt
    have hℰ_d : HasDerivWithinAt ℰ (ℰ' t) (Ici t₀) t :=
      hasDerivWithinAt_critEnergy ht₀ hg hderiv ht
    have hsub := (hsq_d.fun_mul hℰ_d).fun_sub hlog_d
    have halg : 2 * t * ℰ t + t ^ 2 * ℰ' t - c * ‖xStar‖ ^ 2 * t⁻¹ =
        t ^ 2 * (ℰ' t + (2 / t) * ℰ t - (c / t ^ 3) * ‖xStar‖ ^ 2) := by
      field_simp [ht_pos.ne']
      ring
    rwa [halg] at hsub
  have hG_anti : AntitoneOn G (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hG_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hG_deriv t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have ht_mem : t ∈ Ici t₀ := interior_subset ht
    have hle := hdiff_ineq t ht_mem
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)
  rw [Asymptotics.isBigO_iff]
  set C : ℝ := c * ‖xStar‖ ^ 2 + |G t₀|
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max t₀ (Real.exp 1))] with t ht
  have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht_e : Real.exp 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := ht₀.trans_le ht_t₀
  have hlog_ge : 1 ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) ht_e
    rwa [Real.log_exp] at h
  have hGt_le : G t ≤ G t₀ := hG_anti self_mem_Ici ht_t₀ ht_t₀
  have hval_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
  have hval_le_ℰ : f (x t) - f xStar ≤ ℰ t := by
    have h1 : 0 ≤ (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖(2 / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
    simp only [ℰ, critEnergy]
    linarith
  have hsq_bound : t ^ 2 * ℰ t ≤ C * Real.log t := by
    have hG_abs : G t₀ ≤ |G t₀| := le_abs_self (G t₀)
    have hmul_abs : |G t₀| ≤ |G t₀| * Real.log t := by
      nlinarith [abs_nonneg (G t₀)]
    simp only [G, C] at hGt_le hG_abs ⊢
    linarith
  have hℰ_le : ℰ t ≤ C * (Real.log t / t ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ht_pos), mul_comm]
    exact hsq_bound
  have hlog_div_nonneg : 0 ≤ Real.log t / t ^ 2 := div_nonneg (by linarith) (sq_nonneg t)
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg hlog_div_nonneg]
  exact hval_le_ℰ.trans hℰ_le

/-- **Critical-case convergence rates and boundedness for `α > 3`.** Along any classical solution
`x` on `[t₀, +∞)` of the critical-case (TRIGS) dynamic with `α > 3`, `c > 0`, and `t₀ > 0`:
1. `f(x(t)) - f(xStar) = O(1 / t^2)` as `t → +∞`,
2. the trajectory `x '' [t₀, +∞)` is bounded, and
3. `‖deriv x t‖ = O(1 / t)` as `t → +∞`. -/
theorem critical_trigs_rate_alpha_gt_three {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    ((fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
      Bornology.IsBounded (x '' Ici t₀) ∧
      ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t)) := by
  obtain ⟨v, -, hderiv⟩ := isCriticalTrigsSol_iff.mp hsol
  set K := critK α c
  have hK_pos : 0 < K := (critParam_props hα hc).2.1
  obtain ⟨C, hC_nonneg, hℰ_le⟩ := critEnergy_bound_alpha_gt_three ht₀ hc hα hf hg hxStar hderiv
  have hval_rate : (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hval_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
    have hle : f (x t) - f xStar ≤ critEnergy f xStar c K x v t := by
      have h1 : 0 ≤ (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
      simp only [critEnergy]
      linarith
    rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / t ^ 2)]
    simpa only [mul_one_div] using hle.trans (hℰ_le t ht)
  set M : ℝ := Real.sqrt (2 * C / c)
  have hx_norm_le : ∀ t ∈ Ici t₀, ‖x t‖ ≤ M := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have h1 : (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 ≤ C / t ^ 2 := by
      have hval : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
      have hw : 0 ≤ (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
      have hE := hℰ_le t ht
      simp only [critEnergy] at hE
      linarith
    have hsq : ‖x t‖ ^ 2 ≤ 2 * C / c := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * t ^ 2 / c)
      have hlhs : 2 * t ^ 2 / c * ((c / (2 * t ^ 2)) * ‖x t‖ ^ 2) = ‖x t‖ ^ 2 := by
        field_simp [hc.ne', ht_pos.ne']
      have hrhs : 2 * t ^ 2 / c * (C / t ^ 2) = 2 * C / c := by
        field_simp [hc.ne', ht_pos.ne']
      linarith
    simpa only [M, Real.sqrt_sq (norm_nonneg (x t))] using Real.sqrt_le_sqrt hsq
  have hx_bdd : Bornology.IsBounded (x '' Ici t₀) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨t, ht, hxt⟩ ↦ hxt ▸ hx_norm_le t ht⟩
  have hvel_rate : (fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (2 * C) + K * (M + ‖xStar‖), ?_⟩
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have ht_mem : t ∈ Ici t₀ := le_of_lt ht
    have ht_pos : 0 < t := ht₀.trans ht
    have hderiv_eq : deriv x t = v t := ((hderiv t ht_mem).1.hasDerivAt (Ici_mem_nhds ht)).deriv
    have hw_le : ‖(K / t) • (x t - xStar) + v t‖ ≤ Real.sqrt (2 * C) / t := by
      have h1 : (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 ≤ C / t ^ 2 := by
        have hval : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
        have htikh : 0 ≤ (c / (2 * t ^ 2)) * ‖x t‖ ^ 2 := by positivity
        have hE := hℰ_le t ht_mem
        simp only [critEnergy] at hE
        linarith
      have hsq : ‖(K / t) • (x t - xStar) + v t‖ ^ 2 ≤ (Real.sqrt (2 * C) / t) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
        have h2 : 2 * (C / t ^ 2) = 2 * C / t ^ 2 := by ring
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    have hv_le : ‖v t‖ ≤ (Real.sqrt (2 * C) + K * (M + ‖xStar‖)) * (1 / t) := by
      have htri : ‖v t‖ ≤ ‖(K / t) • (x t - xStar) + v t‖ + ‖(K / t) • (x t - xStar)‖ := by
        have hv_eq : v t = ((K / t) • (x t - xStar) + v t) - (K / t) • (x t - xStar) := by abel
        calc
          ‖v t‖ = ‖((K / t) • (x t - xStar) + v t) - (K / t) • (x t - xStar)‖ := by rw [← hv_eq]
          _ ≤ ‖(K / t) • (x t - xStar) + v t‖ + ‖(K / t) • (x t - xStar)‖ := norm_sub_le _ _
      have hterm2 : ‖(K / t) • (x t - xStar)‖ ≤ K * (M + ‖xStar‖) / t := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hK_pos.le ht_pos.le)]
        have hdiff : ‖x t - xStar‖ ≤ M + ‖xStar‖ := by
          have hsub := norm_sub_le (x t) xStar
          have hxle := hx_norm_le t ht_mem
          linarith
        calc
          K / t * ‖x t - xStar‖ ≤ K / t * (M + ‖xStar‖) :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg hK_pos.le ht_pos.le)
          _ = K * (M + ‖xStar‖) / t := by ring
      have hsum : Real.sqrt (2 * C) / t + K * (M + ‖xStar‖) / t =
          (Real.sqrt (2 * C) + K * (M + ‖xStar‖)) * (1 / t) := by ring
      linarith
    rw [hderiv_eq, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / t)]
    exact hv_le
  exact ⟨hval_rate, hx_bdd, hvel_rate⟩

/-- Velocity decay rate for `α > 3` expressed with the within-set derivative
`derivWithin x (Set.Ici t₀) t`, which agrees with `deriv x t` for every `t > t₀`. -/
theorem critical_trigs_derivWithin_rate_alpha_gt_three {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    (fun t ↦ ‖derivWithin x (Ici t₀) t‖) =O[atTop] (fun t ↦ 1 / t) := by
  have hrate := (critical_trigs_rate_alpha_gt_three ht₀ hc hα hf hg hxStar hsol).2.2
  refine hrate.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop t₀] with t ht
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-- **Convergence rates for the critical-case (TRIGS) dynamic.** For any classical solution `x` on
`[t₀, +∞)` with `t₀ > 0` and `c > 0`:
* if `α = 3`, then `f(x(t)) - f(xStar) = O(log t / t^2)` as `t → +∞`;
* if `α > 3`, then `f(x(t)) - f(xStar) = O(1 / t^2)`, the trajectory `x '' [t₀, +∞)` is bounded,
  and `‖deriv x t‖ = O(1 / t)` as `t → +∞`. -/
theorem critical_trigs_convergence_rate {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    (α = 3 → (fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ Real.log t / t ^ 2)) ∧
      (3 < α →
        ((fun t ↦ f (x t) - f xStar) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
          Bornology.IsBounded (x '' Ici t₀) ∧
          ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t))) :=
  ⟨fun hα ↦ critical_trigs_rate_alpha_eq_three ht₀ hc hα hf hg hxStar hsol,
    fun hα ↦ critical_trigs_rate_alpha_gt_three ht₀ hc hα hf hg hxStar hsol⟩

end ConvergenceRates

/-! ### Section 4: Strong convergence to the minimum-norm minimizer -/

section StrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma critical_trigs_tendsto_val_alpha_gt_three {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) := by
  have hO := (critical_trigs_rate_alpha_gt_three ht₀ hc hα hf hg hxStar hsol).1
  have hinv_sq : Tendsto (fun t : ℝ ↦ 1 / t ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hpow
  have hsub_lim : Tendsto (fun t ↦ f (x t) - f xStar) atTop (𝓝 0) := hO.trans_tendsto hinv_sq
  simpa only [sub_add_cancel, zero_add] using hsub_lim.add_const (f xStar)

private lemma critical_trigs_tendsto_of_eventually_ge_norm {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar)
    (hmin_norm : ∀ y, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    (hsol : IsCriticalTrigsSol g α c t₀ x)
    {T : ℝ} (hT : t₀ ≤ T) (hge : ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖) :
    Tendsto x atTop (𝓝 xStar) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  obtain ⟨v, -, hderiv⟩ := isCriticalTrigsSol_iff.mp hsol
  set η := critEta α c
  set K := critK α c
  set p := α - K + 1
  obtain ⟨hη_pos, hK_pos, hα2K1, hα2K_1, hquad, hKα1⟩ := critParam_props hα hc
  have hp_eq : p = η + 2 := by simp only [p, K, critK]; ring
  have hT_pos : 0 < T := ht₀.trans_le hT
  set E : ℝ → ℝ := fun t ↦ critEnergy f xStar c K x v t - (c / (2 * t ^ 2)) * ‖xStar‖ ^ 2
  set E' : ℝ → ℝ := fun t ↦ critEnergyDeriv g xStar α c K x v t + (c / t ^ 3) * ‖xStar‖ ^ 2
  have hE_deriv : ∀ t ∈ Ici T, HasDerivWithinAt E (E' t) (Ici T) t := by
    intro t ht
    have ht_t₀ : t ∈ Ici t₀ := hT.trans ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hℰ_d : HasDerivWithinAt (critEnergy f xStar c K x v)
        (critEnergyDeriv g xStar α c K x v t) (Ici T) t :=
      (hasDerivWithinAt_critEnergy (xStar := xStar) (K := K) ht₀ hg hderiv ht_t₀).mono
        (Ici_subset_Ici.mpr hT)
    have hφ_d : HasDerivWithinAt (fun τ : ℝ ↦ (c / (2 * τ ^ 2)) * ‖xStar‖ ^ 2)
        (-(c / t ^ 3) * ‖xStar‖ ^ 2) (Ici T) t :=
      ((hasDerivAt_const_div_two_mul_sq (a := c) ht_pos.ne').mul_const
        (‖xStar‖ ^ 2)).hasDerivWithinAt
    have hsub := hℰ_d.fun_sub hφ_d
    have hval : critEnergyDeriv g xStar α c K x v t - -(c / t ^ 3) * ‖xStar‖ ^ 2 = E' t := by
      simp only [E']; ring
    rwa [hval] at hsub
  have hE_ineq : ∀ t ∈ Ici T, E' t + (p / t) * E t ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hbase := critEnergyDeriv_add_mul_le (α := α) (c := c) (K := K) (x := x) (v := v)
      (xStar := xStar) hf hg hK_pos.le ht_pos
    have hshift :
        E' t + (p / t) * E t =
          (critEnergyDeriv g xStar α c K x v t + (p / t) * critEnergy f xStar c K x v t) +
          ((K - α + 1) * c / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
      simp only [E, E', p]
      field_simp [ht_pos.ne']
      ring
    have hcomb :
        ((c * K) / (2 * t ^ 3)) * ‖xStar‖ ^ 2 + ((K - α + 1) * c / (2 * t ^ 3)) * ‖xStar‖ ^ 2 =
          -(((α - 2 * K - 1) * c) / (2 * t ^ 3)) * ‖xStar‖ ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    have hf_nonneg : 0 ≤ f (x t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x t)))
    have hnorm_diff : 0 ≤ ‖x t‖ ^ 2 - ‖xStar‖ ^ 2 := by
      have h := hge t ht
      nlinarith [norm_nonneg xStar, norm_nonneg (x t)]
    have ht1 : ((α - 2 * K + 1) / t) * (f (x t) - f xStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα2K1.le ht_pos.le) hf_nonneg
    have ht2 : (((α - 2 * K - 1) * c) / (2 * t ^ 3)) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hα2K_1.le hc.le)
          (by positivity))
        hnorm_diff
    have ht3 : (((α - K - 1) * K ^ 2 - K * c) / (2 * t ^ 3)) * ‖x t - xStar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hquad (by positivity))
        (sq_nonneg _)
    have ht4 : ((K - α + 1) / (2 * t)) * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hKα1.le (by positivity))
        (sq_nonneg _)
    linarith
  set F : ℝ → ℝ := fun t ↦ t ^ p * E t
  have hF_deriv : ∀ t ∈ Ici T, HasDerivWithinAt F (t ^ p * (E' t + (p / t) * E t)) (Ici T) t := by
    intro t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have htp_d : HasDerivWithinAt (fun τ : ℝ ↦ τ ^ p) (p * t ^ (p - 1)) (Ici T) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
    have hmul := htp_d.fun_mul (hE_deriv t ht)
    have hrpow : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    have halg : p * t ^ (p - 1) * E t + t ^ p * E' t = t ^ p * (E' t + (p / t) * E t) := by
      have hterm : p * t ^ (p - 1) * E t = t ^ p * ((p / t) * E t) := by
        rw [hrpow]
        field_simp [ht_pos.ne']
      linarith
    rwa [halg] at hmul
  have hF_anti : AntitoneOn F (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun t ht ↦ (hF_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have ht_mem : t ∈ Ici T := interior_subset ht
    have ht_pos : 0 < t := hT_pos.trans_le ht_mem
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos p).le (hE_ineq t ht_mem)
  set xt : ℝ → H := fun t ↦ tikhonovMinimizer f (c / t ^ 2)
  have hxt_lim : Tendsto xt atTop (𝓝 xStar) := by
    have hpos : ∀ᶠ t : ℝ in atTop, 0 < c / t ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      positivity
    have hzero : Tendsto (fun t : ℝ ↦ c / t ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hpow).const_mul c
    exact tendsto_tikhonovMinimizer_comp hf hf_cont hxStar hmin_norm hpos hzero
  have hnorm_diff_lim : Tendsto (fun t ↦ ‖xStar‖ ^ 2 - ‖xt t‖ ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t ↦ ‖xt t‖ ^ 2) atTop (𝓝 (‖xStar‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hxt_lim
    have hsub := (tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub hsq
    rwa [sub_self] at hsub
  have hdecay_lim : Tendsto (fun t : ℝ ↦ (2 * F T) / (c * t ^ η)) atTop (𝓝 0) := by
    have hdenom : Tendsto (fun t : ℝ ↦ c * t ^ η) atTop atTop :=
      (tendsto_rpow_atTop hη_pos).const_mul_atTop hc
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hdenom).const_mul (2 * F T)
  have hupper_lim :
      Tendsto (fun t ↦ (2 * F T) / (c * t ^ η) + (‖xStar‖ ^ 2 - ‖xt t‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdecay_lim.add hnorm_diff_lim
  have hsq_diff_lim : Tendsto (fun t ↦ ‖x t - xt t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hFt_le : F t ≤ F T := hF_anti self_mem_Ici ht ht
    have htikh_le_E : tikhonovObj f (c / t ^ 2) (x t) - tikhonovObj f (c / t ^ 2) xStar ≤ E t := by
      have hw : 0 ≤ (1 / 2 : ℝ) * ‖(K / t) • (x t - xStar) + v t‖ ^ 2 := by positivity
      simp only [E, critEnergy, tikhonovObj_apply]
      have halg : (c / t ^ 2) / 2 = c / (2 * t ^ 2) := by ring
      rw [halg]
      linarith
    have hexcess := tikhonovObj_sub_ge_excess hf hf_cont hxStar
      (by positivity : 0 < c / t ^ 2) (x t)
    have hstep1 : ((c / t ^ 2) / 2) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2) ≤ E t :=
      hexcess.trans htikh_le_E
    have htp_split : t ^ p = t ^ η * t ^ 2 := by
      rw [hp_eq, Real.rpow_add ht_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstep2 : (c * t ^ η) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2) ≤ 2 * F T := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (Real.rpow_pos_of_pos ht_pos p).le
      have hle : t ^ p * (((c / t ^ 2) / 2) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2)) ≤
          F T := hmul.trans hFt_le
      have hlhs : t ^ p * (((c / t ^ 2) / 2) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2)) =
          ((c * t ^ η) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2)) / 2 := by
        rw [htp_split]
        field_simp [ht_pos.ne']
      linarith
    have hdiv : ‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2 ≤ (2 * F T) / (c * t ^ η) :=
      (le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos ht_pos η))).mpr (by linarith)
    linarith
  have hnorm_xt_lim : Tendsto (fun t ↦ ‖x t - xt t‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_diff_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hxt_sub_lim : Tendsto (fun t ↦ ‖xt t - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hxt_lim
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hnorm_xt_lim.add hxt_sub_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    have hsplit : x t - xStar = (x t - xt t) + (xt t - xStar) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

private lemma critical_trigs_tendsto_of_eventually_lt_norm {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar)
    (hmin_norm : ∀ y, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    (hsol : IsCriticalTrigsSol g α c t₀ x)
    {T : ℝ} (hlt : ∀ t ≥ T, ‖x t‖ < ‖xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hf_lim := critical_trigs_tendsto_val_alpha_gt_three ht₀ hc hα hf hg hxStar hsol
  have hnorm_le : ∀ᶠ t in atTop, ‖x t‖ ≤ ‖xStar‖ :=
    eventually_atTop.mpr ⟨T, fun t ht ↦ (hlt t ht).le⟩
  exact tendsto_minNormMinimizer_of_tendsto_val_of_norm_le hf hf_cont hxStar hmin_norm
    hf_lim hnorm_le

/-- **Strong convergence to the minimum-norm minimizer in the critical case (`α > 3`).** Let `f` be
convex and differentiable with gradient `g` on a complete real Hilbert space `H`, let `xStar` be
its minimum-norm global minimizer, and let `x` be a classical solution of the critical-case (TRIGS)
dynamic on `[t₀, +∞)` with `t₀ > 0`, `c > 0`, and `α > 3`. Then:
1. `fun t ↦ ‖x t - xStar‖` is cobounded under `(· ≥ ·)` along `atTop`,
   `Filter.liminf (fun t ↦ ‖x t - xStar‖) Filter.atTop = 0`, and there exists a sequence of times
   `t : ℕ → ℝ` diverging to `+∞` such that `x (t n) → xStar` strongly;
2. if there exists `T ≥ t₀` such that either `‖x t‖ < ‖xStar‖` for all `t ≥ T` or
   `‖xStar‖ ≤ ‖x t‖` for all `t ≥ T`, then `x t → xStar` strongly as `t → +∞`. -/
theorem critical_trigs_strong_convergence {f : H → ℝ} {g : H → H} {xStar : H}
    {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hα : 3 < α)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hxStar : IsMinOn f Set.univ xStar)
    (hmin_norm : ∀ y, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    (hsol : IsCriticalTrigsSol g α c t₀ x) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 ∧
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar)) ∧
      (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖)) →
        Tendsto x atTop (𝓝 xStar)) := by
  have hstrong :
      ((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖)) →
      Tendsto x atTop (𝓝 xStar) := by
    rintro (⟨T, -, hlt⟩ | ⟨T, hT, hge⟩)
    · exact critical_trigs_tendsto_of_eventually_lt_norm ht₀ hc hα hf hg hxStar hmin_norm hsol hlt
    · exact critical_trigs_tendsto_of_eventually_ge_norm ht₀ hc hα hf hg hxStar hmin_norm hsol
        hT hge
  have hsub : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar) := by
    by_cases hlt : ∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖
    · exact ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
        (hstrong (Or.inl hlt)).comp tendsto_natCast_atTop_atTop⟩
    · by_cases hge : ∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖
      · exact ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
          (hstrong (Or.inr hge)).comp tendsto_natCast_atTop_atTop⟩
      · have hosc : ∀ T ≥ t₀, (∃ t ≥ T, ‖x t‖ < ‖xStar‖) ∧ (∃ s ≥ T, ‖xStar‖ ≤ ‖x s‖) := by
          intro T hT
          push Not at hlt hge
          exact ⟨hge T hT, hlt T hT⟩
        obtain ⟨t, -, ht_top, hnorm_eq⟩ := exists_seq_norm_eq_of_oscillating hsol.continuousOn hosc
        have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
        have hf_lim : Tendsto (fun τ ↦ f (x τ)) atTop (𝓝 (f xStar)) :=
          critical_trigs_tendsto_val_alpha_gt_three ht₀ hc hα hf hg hxStar hsol
        exact ⟨t, ht_top, tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq hf hf_cont hxStar
          hmin_norm (hf_lim.comp ht_top) (Eventually.of_forall fun n ↦ (hnorm_eq n).le)⟩
  obtain ⟨hcobdd, hliminf⟩ := liminf_norm_sub_eq_zero_of_exists_subseq hsub
  exact ⟨hcobdd, hliminf, hsub, hstrong⟩

end StrongConvergence

end Papers.arxiv_2104_11987
