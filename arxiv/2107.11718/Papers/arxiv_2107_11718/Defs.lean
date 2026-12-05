module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Interaction Potentials, Energy, and Measure Classes

Core definitions and foundational APIs for attractive-repulsive power-law kernels, interaction
energies, convolution potentials, radial profiles, and centered / compactly supported / spherically
symmetric / finite-moment probability measure classes on $\mathbb{R}^n$, corresponding to
Davies–Lim–McCann (`main.tex`).

## Main declarations

* Power-law kernels and radial potentials: `Papers.arxiv_2107_11718.powerKernel`,
  `Papers.arxiv_2107_11718.interactionKernel`, `Papers.arxiv_2107_11718.radialPotential`,
  `Papers.arxiv_2107_11718.zeroRadius`, `Papers.arxiv_2107_11718.zeroRadius_lt_exp_inv`.
* Interaction energy and convolution potentials: `Papers.arxiv_2107_11718.interactionEnergy`,
  `Papers.arxiv_2107_11718.potentialConv`, `Papers.arxiv_2107_11718.radialProfile`.
* Measure families: `Papers.arxiv_2107_11718.IsCentered`,
  `Papers.arxiv_2107_11718.HasCompactSupportMeasure`,
  `Papers.arxiv_2107_11718.IsSphericallySymmetric`,
  `Papers.arxiv_2107_11718.HasFiniteAlphaMomentCentered`.

## Source correspondence

* `main.tex`: Eqs. (1.1)–(1.3), Eq. (2.2), `\mathcal{P}_c`, `\mathcal{P}_c^{ss}`, Eq. (4.3).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Power-law kernels and radial potentials -/

section Kernels

/-- Power-law kernel $W_\alpha(x) = \|x\|^\alpha / \alpha$ on $\mathbb{R}^n$. -/
def powerKernel {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x‖ ^ α / α
theorem powerKernel_def {n : ℕ} (α : ℝ) :
    powerKernel (n := n) α = fun x ↦ ‖x‖ ^ α / α := by
  ext x; rw [powerKernel]
@[simp, grind =] theorem powerKernel_apply {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    powerKernel α x = ‖x‖ ^ α / α := by rw [powerKernel]
theorem powerKernel_zero_arg {n : ℕ} {α : ℝ} (hα : 0 < α) :
    powerKernel α (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [Real.zero_rpow hα.ne']
theorem powerKernel_neg {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    powerKernel α (-x) = powerKernel α x := by simp
theorem powerKernel_apply_linearIsometryEquiv {n : ℕ} (α : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : powerKernel α (U x) = powerKernel α x := by simp
theorem powerKernel_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ powerKernel α x := div_nonneg (Real.rpow_nonneg (norm_nonneg x) α) hα.le
theorem continuous_powerKernel {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Continuous (powerKernel (n := n) α) :=
  (continuous_norm.rpow_const fun _ ↦ Or.inr hα).div_const α
@[fun_prop] theorem measurable_powerKernel {n : ℕ} (α : ℝ) :
    Measurable (powerKernel (n := n) α) :=
  (continuous_norm.measurable.pow_const α).div_const α

/-- Attractive-repulsive power-law kernel $W_{\alpha,\beta}(x) = W_\alpha(x) - W_\beta(x)$. -/
def interactionKernel {n : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  powerKernel α x - powerKernel β x
theorem interactionKernel_def {n : ℕ} (α β : ℝ) :
    interactionKernel (n := n) α β = fun x ↦ powerKernel α x - powerKernel β x := by
  ext x; rw [interactionKernel]
@[simp, grind =] theorem interactionKernel_apply {n : ℕ} (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    interactionKernel α β x = powerKernel α x - powerKernel β x := by rw [interactionKernel]
theorem interactionKernel_zero_arg {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    interactionKernel α β (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [interactionKernel_apply, powerKernel_zero_arg hα, powerKernel_zero_arg hβ, sub_self]
theorem interactionKernel_neg {n : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    interactionKernel α β (-x) = interactionKernel α β x := by simp [interactionKernel_apply]
theorem interactionKernel_apply_linearIsometryEquiv {n : ℕ} (α β : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : interactionKernel α β (U x) = interactionKernel α β x := by
  simp [interactionKernel_apply]
theorem continuous_interactionKernel {n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Continuous (interactionKernel (n := n) α β) :=
  (continuous_powerKernel hα).sub (continuous_powerKernel hβ)
@[fun_prop] theorem measurable_interactionKernel {n : ℕ} (α β : ℝ) :
    Measurable (interactionKernel (n := n) α β) :=
  (measurable_powerKernel α).sub (measurable_powerKernel β)

/-- Radial profile $w_{\alpha,\beta}(r) = r^\alpha / \alpha - r^\beta / \beta$ on $[0, \infty)$. -/
def radialPotential (α β r : ℝ) : ℝ := r ^ α / α - r ^ β / β
theorem radialPotential_def (α β : ℝ) :
    radialPotential α β = fun r ↦ r ^ α / α - r ^ β / β := by
  ext r; rw [radialPotential]
@[simp, grind =] theorem radialPotential_apply (α β r : ℝ) :
    radialPotential α β r = r ^ α / α - r ^ β / β := by rw [radialPotential]
theorem interactionKernel_eq_radialPotential {n : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    interactionKernel α β x = radialPotential α β ‖x‖ := by
  rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply, radialPotential_apply]

/-- Lower bound `1 / α - 1 / β ≤ radialPotential α β r` for `0 < β < α` and `0 ≤ r`. -/
theorem radialPotential_ge {α β r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr : 0 ≤ r) :
    1 / α - 1 / β ≤ radialPotential α β r := by
  have hα : 0 < α := hβ.trans hβα
  have hpq : (α / β).HolderConjugate (α / (α - β)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent ((one_lt_div hβ).mpr hβα)]; field_simp
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hr β) zero_le_one hpq
  rw [mul_one, ← Real.rpow_mul hr, mul_div_cancel₀ _ hβ.ne', Real.one_rpow] at hy
  have h1 := div_le_div_of_nonneg_right hy hβ.le
  have hlhs : (r ^ α / (α / β) + 1 / (α / (α - β))) / β = r ^ α / α + (1 / β - 1 / α) := by
    field_simp
  rw [radialPotential_apply]; linarith

theorem interactionKernel_ge {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (x : EuclideanSpace ℝ (Fin n)) : 1 / α - 1 / β ≤ interactionKernel α β x :=
  radialPotential_ge hβ hβα (norm_nonneg x)

/-- Positive zero $z_{\alpha,\beta} = (\alpha / \beta)^{1 / (\alpha - \beta)}$ of
$w_{\alpha,\beta}(r) = r^\alpha / \alpha - r^\beta / \beta$ for $0 < \beta < \alpha$. -/
def zeroRadius (α β : ℝ) : ℝ := (α / β) ^ (1 / (α - β))
theorem zeroRadius_def (α β : ℝ) : zeroRadius α β = (α / β) ^ (1 / (α - β)) := by rw [zeroRadius]
theorem zeroRadius_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) : 0 < zeroRadius α β :=
  Real.rpow_pos_of_pos (div_pos (hβ.trans hβα) hβ) _
theorem one_lt_zeroRadius {α β : ℝ} (hβ : 0 < β) (hβα : β < α) : 1 < zeroRadius α β :=
  Real.one_lt_rpow ((one_lt_div hβ).mpr hβα) (one_div_pos.mpr (sub_pos.mpr hβα))

theorem radialPotential_zeroRadius {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    radialPotential α β (zeroRadius α β) = 0 := by
  have hα : 0 < α := hβ.trans hβα
  have hpow : (zeroRadius α β) ^ (α - β) = α / β := by
    rw [zeroRadius_def, ← Real.rpow_mul (div_pos hα hβ).le,
      one_div_mul_cancel (sub_ne_zero.mpr hβα.ne'), Real.rpow_one]
  have hpow' : (zeroRadius α β) ^ α = (α / β) * (zeroRadius α β) ^ β := by
    rw [← hpow, ← Real.rpow_add (zeroRadius_pos hβ hβα), sub_add_cancel]
  rw [radialPotential_apply, hpow']; field_simp; ring

/-- For `0 < β < α` and `0 ≤ r`, `radialPotential α β r ≤ 0 ↔ r ≤ zeroRadius α β`. -/
theorem radialPotential_nonpos_iff {α β r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr : 0 ≤ r) :
    radialPotential α β r ≤ 0 ↔ r ≤ zeroRadius α β := by
  have hα : 0 < α := hβ.trans hβα
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne', (zeroRadius_pos hβ hβα).le]
  have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hrpos β
  have hdiv : radialPotential α β r ≤ 0 ↔ r ^ (α - β) ≤ α / β := by
    rw [radialPotential_apply, sub_nonpos, Real.rpow_sub hrpos, div_le_div_iff₀ hrb hβ,
      div_le_div_iff₀ hα hβ]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hdiv, zeroRadius_def]; have hdiff : 0 < α - β := sub_pos.mpr hβα
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := Real.rpow_le_rpow (Real.rpow_nonneg hr (α - β)) h (one_div_nonneg.mpr hdiff.le)
    rwa [← Real.rpow_mul hr, mul_one_div_cancel hdiff.ne', Real.rpow_one] at this
  · have := Real.rpow_le_rpow hr h hdiff.le
    rwa [← Real.rpow_mul (div_pos hα hβ).le, one_div_mul_cancel hdiff.ne', Real.rpow_one] at this

/-- Upper bound `zeroRadius α β < exp (1 / β)` for `0 < β < α`. -/
theorem zeroRadius_lt_exp_inv {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    zeroRadius α β < Real.exp (1 / β) := by
  have hα : 0 < α := hβ.trans hβα
  rw [← Real.log_lt_log_iff (zeroRadius_pos hβ hβα) (Real.exp_pos _), Real.log_exp,
    zeroRadius_def, Real.log_rpow (div_pos hα hβ)]
  have hlog : Real.log (α / β) < (α - β) / β := by
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hα hβ) ((one_lt_div hβ).mpr hβα).ne'
    rwa [show α / β - 1 = (α - β) / β by field_simp] at h1
  calc (1 / (α - β)) * Real.log (α / β) < (1 / (α - β)) * ((α - β) / β) :=
        mul_lt_mul_of_pos_left hlog (one_div_pos.mpr (sub_pos.mpr hβα))
    _ = 1 / β := by field_simp

end Kernels

/-! ### Section 2: Interaction energy, convolution potential, and radial profiles -/

section EnergyAndPotential

/-- Self-interaction energy $\mathcal{E}_W(\mu) = \frac12 \iint W(x - y)\,d\mu(x)\,d\mu(y)$
as an extended real via `TauCeti.interactionEnergy`. -/
def interactionEnergy {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : EReal :=
  TauCeti.interactionEnergy (fun z ↦ W (z.1 - z.2)) μ
theorem interactionEnergy_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    interactionEnergy W μ = TauCeti.interactionEnergy (fun z ↦ W (z.1 - z.2)) μ := by
  rw [interactionEnergy]
theorem interactionEnergy_of_integrable {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ.prod μ)) :
    interactionEnergy W μ = ((∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      W (z.1 - z.2) ∂μ.prod μ) / 2 : ℝ) := TauCeti.interactionEnergy_of_integrable h
theorem interactionEnergy_map_add_right {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Measurable W) (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ]
    (a : EuclideanSpace ℝ (Fin n)) :
    interactionEnergy W (μ.map (· + a)) = interactionEnergy W μ :=
  TauCeti.interactionEnergy_map_add_right hW a
theorem interactionEnergy_map_sub_right {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Measurable W) (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ]
    (a : EuclideanSpace ℝ (Fin n)) :
    interactionEnergy W (μ.map (· - a)) = interactionEnergy W μ := by
  simpa only [sub_eq_add_neg] using interactionEnergy_map_add_right hW μ (-a)
theorem interactionEnergy_map_linearIsometryEquiv {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Measurable W) (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hW_inv : ∀ x, W (U x) = W x) (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    interactionEnergy W (μ.map U) = interactionEnergy W μ := by
  rw [interactionEnergy_def, interactionEnergy_def, TauCeti.interactionEnergy_map
    (W := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ W (z.1 - z.2))
    (hW.comp (measurable_fst.sub measurable_snd)) U.continuous.measurable]
  simp_rw [← map_sub, hW_inv]
theorem interactionEnergy_interactionKernel_map_linearIsometryEquiv {n : ℕ} (α β : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    interactionEnergy (interactionKernel α β) (μ.map U) =
      interactionEnergy (interactionKernel α β) μ :=
  interactionEnergy_map_linearIsometryEquiv (measurable_interactionKernel α β) U
    (interactionKernel_apply_linearIsometryEquiv α β U) μ
@[simp] theorem interactionEnergy_zero_measure {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ) :
    interactionEnergy W (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
  TauCeti.interactionEnergy_zero_measure _
@[simp] theorem interactionEnergy_dirac {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : interactionEnergy W (Measure.dirac x) = (W 0 / 2 : ℝ) := by
  rw [interactionEnergy_def, TauCeti.interactionEnergy_dirac, sub_self]
theorem interactionEnergy_ne_bot_of_hasFiniteMoment {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {A B : ℝ} (hWAB : ∀ x, -(A + B * ‖x‖ ^ 2) ≤ W x) :
    interactionEnergy W μ ≠ ⊥ := TauCeti.interactionEnergy_ne_bot_of_hasFiniteMoment hμ hWAB
theorem interactionEnergy_interactionKernel_ne_bot {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] :
    interactionEnergy (interactionKernel α β) μ ≠ ⊥ := by
  rw [interactionEnergy_def, TauCeti.interactionEnergy_def]
  exact TauCeti.potentialEnergy_ne_bot_of_le (integrable_const _) (.of_forall fun z ↦
    div_le_div_of_nonneg_right (interactionKernel_ge hβ hβα (z.1 - z.2)) zero_le_two)

/-- Convolution potential $(W * \mu)(x) = \int_{\mathbb{R}^n} W(x - y)\,d\mu(y)$. -/
def potentialConv {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, W (x - y) ∂μ
theorem potentialConv_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    potentialConv W μ = fun x ↦ ∫ y, W (x - y) ∂μ := by
  ext x; rw [potentialConv]
@[simp, grind =] theorem potentialConv_apply {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    potentialConv W μ x = ∫ y, W (x - y) ∂μ := by rw [potentialConv]
theorem interactionEnergy_eq_integral_potentialConv {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ]
    (h : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ.prod μ)) :
    interactionEnergy W μ = ((∫ x, potentialConv W μ x ∂μ) / 2 : ℝ) := by
  rw [interactionEnergy_of_integrable h, integral_prod _ h]; rfl
theorem potentialConv_neg_of_even {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Measurable W) (hW_even : ∀ z, W (-z) = W z)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ_neg : μ.map (fun y ↦ -y) = μ)
    (x : EuclideanSpace ℝ (Fin n)) : potentialConv W μ (-x) = potentialConv W μ x := by
  rw [potentialConv_apply, potentialConv_apply]; conv_lhs => rw [← hμ_neg]
  rw [integral_map (f := fun y ↦ W (-x - y)) measurable_neg.aemeasurable
    (hW.comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [show -x - -y = -(x - y) by abel, hW_even]
theorem potentialConv_map_linearIsometryEquiv {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : Measurable W) (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hW_inv : ∀ z, W (U z) = W z) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : potentialConv W (μ.map U) (U x) = potentialConv W μ x := by
  rw [potentialConv_apply, potentialConv_apply,
    integral_map (f := fun y ↦ W (U x - y)) U.continuous.measurable.aemeasurable
      (hW.comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [← map_sub, hW_inv]

/-- Radial profile $f_\mu(r) = (W_{\alpha,\beta} * \mu)(r e)$ along direction $e$. -/
def radialProfile {n : ℕ} (α β : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  potentialConv (interactionKernel α β) μ (r • e)
theorem radialProfile_def {n : ℕ} (α β : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n)) :
    radialProfile α β μ e = fun r ↦ potentialConv (interactionKernel α β) μ (r • e) := by
  ext r; rw [radialProfile]
@[simp, grind =] theorem radialProfile_apply {n : ℕ} (α β : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    radialProfile α β μ e r = potentialConv (interactionKernel α β) μ (r • e) := by
  rw [radialProfile]

end EnergyAndPotential

/-! ### Section 3: Measure families (`\cP_0`, `\cP_c`, `\cP^{ss}`, `\cP_{\alpha,0}`) -/

section MeasureFamilies

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
private lemma integral_eq_zero_of_map_neg {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hneg : μ.map (fun x ↦ -x) = μ) : ∫ x, x ∂μ = 0 := by
  have h : ∫ x, x ∂(μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ -x)) = ∫ x, -x ∂μ :=
    integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
  rw [hneg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x, x ∂μ = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Centered probability measures $\mathcal{P}_0(\mathbb{R}^n)$ with finite 1st moment &
zero mean. -/
def IsCentered {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ ∧ ∫ x, x ∂μ = 0
theorem isCentered_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsCentered μ ↔ IsProbabilityMeasure μ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ ∧ ∫ x, x ∂μ = 0 := by rw [IsCentered]
@[simp, grind =] theorem isCentered_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsCentered μ ↔ IsProbabilityMeasure μ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ ∧ ∫ x, x ∂μ = 0 := by rw [IsCentered]
theorem IsCentered.isProbabilityMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) : IsProbabilityMeasure μ := h.1
theorem IsCentered.integrable_norm {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ := h.2.1
theorem IsCentered.integrable_id {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) μ :=
  (integrable_norm_iff aestronglyMeasurable_id).mp h.2.1
theorem IsCentered.integral_eq_zero {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) : ∫ x, x ∂μ = 0 := h.2.2
theorem isCentered_dirac_zero (n : ℕ) : IsCentered (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) :=
  ⟨inferInstance, integrable_dirac (by simp), by simp⟩
theorem IsCentered.map_linearIsometryEquiv {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsCentered μ) (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsCentered (μ.map U) := by
  have := h.isProbabilityMeasure
  refine ⟨isProbabilityMeasure_map_of_measurable U.continuous.measurable,
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      U.continuous.measurable.aemeasurable).mpr
      (by simpa [Function.comp_def] using h.integrable_norm), ?_⟩
  rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
    U.continuous.measurable.aemeasurable aestronglyMeasurable_id]
  have hlin : ∫ x, U x ∂μ = U (∫ x, x ∂μ) :=
    U.toContinuousLinearMap.integral_comp_comm h.integrable_id
  rw [hlin, h.integral_eq_zero, map_zero]

/-- Compactly supported probability measures `\cP_c(\mathbb{R}^n)`. -/
def HasCompactSupportMeasure {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ Bornology.IsBounded μ.support
theorem hasCompactSupportMeasure_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    HasCompactSupportMeasure μ ↔
      IsProbabilityMeasure μ ∧ Bornology.IsBounded μ.support := by
  rw [HasCompactSupportMeasure]
@[simp, grind =] theorem hasCompactSupportMeasure_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    HasCompactSupportMeasure μ ↔
      IsProbabilityMeasure μ ∧ Bornology.IsBounded μ.support := by
  rw [HasCompactSupportMeasure]
theorem HasCompactSupportMeasure.isProbabilityMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    IsProbabilityMeasure μ := h.1
theorem HasCompactSupportMeasure.isBounded_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    Bornology.IsBounded μ.support := h.2
theorem HasCompactSupportMeasure.isCompact_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    IsCompact μ.support :=
  Metric.isCompact_of_isClosed_isBounded Measure.isClosed_support h.isBounded_support
theorem HasCompactSupportMeasure.measure_compl_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    μ μ.supportᶜ = 0 := have := h.isProbabilityMeasure; Measure.measure_compl_support
theorem HasCompactSupportMeasure.ae_mem_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    ∀ᵐ x ∂μ, x ∈ μ.support := mem_ae_iff.mpr h.measure_compl_support
theorem HasCompactSupportMeasure.exists_support_subset_closedBall {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    ∃ R : ℝ, 0 ≤ R ∧ μ.support ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
  let ⟨r, hr⟩ := h.isBounded_support.subset_closedBall 0
  ⟨max r 0, le_max_right _ _, hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
theorem HasCompactSupportMeasure.hasFiniteMoment {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ := have := h.isProbabilityMeasure
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 h.isBounded_support h.ae_mem_support
theorem HasCompactSupportMeasure.integrable_of_continuousOn_support {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : HasCompactSupportMeasure μ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContinuousOn f μ.support) : Integrable f μ := by
  have := h.isProbabilityMeasure; have hint := hf.integrableOn_compact (μ := μ) h.isCompact_support
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_mem_support] at hint
theorem HasCompactSupportMeasure.integrable_continuous {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : HasCompactSupportMeasure μ) {f : EuclideanSpace ℝ (Fin n) → F} (hf : Continuous f) :
    Integrable f μ := h.integrable_of_continuousOn_support hf.continuousOn
theorem HasCompactSupportMeasure.integrable_norm {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ :=
  h.integrable_continuous continuous_norm
theorem HasCompactSupportMeasure.integrable_norm_rpow {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) {α : ℝ}
    (hα : 0 ≤ α) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) μ :=
  h.integrable_continuous (continuous_norm.rpow_const fun _ ↦ Or.inr hα)
theorem hasCompactSupportMeasure_iff_exists_isCompact {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    HasCompactSupportMeasure μ ↔
      IsProbabilityMeasure μ ∧ ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ μ Kᶜ = 0 :=
  ⟨fun h ↦ ⟨h.1, μ.support, h.isCompact_support, h.measure_compl_support⟩,
    fun ⟨hp, _, hK, hK0⟩ ↦
      ⟨hp, hK.isBounded.subset (Measure.support_subset_of_isClosed hK.isClosed hK0)⟩⟩
theorem hasCompactSupportMeasure_dirac {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupportMeasure (Measure.dirac x) := by
  refine ⟨inferInstance, Bornology.isBounded_singleton.subset
    (Measure.support_subset_of_isClosed (t := {x}) isClosed_singleton ?_)⟩
  rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
    Set.indicator_of_notMem (by simp)]
private lemma hasCompactSupportMeasure_map_of_continuous {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ) :
    HasCompactSupportMeasure (μ.map φ) := by
  have := h.isProbabilityMeasure; rw [hasCompactSupportMeasure_iff_exists_isCompact]
  refine ⟨isProbabilityMeasure_map_of_measurable hφ.measurable,
    φ '' μ.support, h.isCompact_support.image hφ, ?_⟩
  rw [Measure.map_apply hφ.measurable (h.isCompact_support.image hφ).isClosed.measurableSet.compl]
  exact measure_mono_null (s := φ ⁻¹' (φ '' μ.support)ᶜ) (t := μ.supportᶜ)
    (fun x hx hmem ↦ hx ⟨x, hmem, rfl⟩) h.measure_compl_support
theorem HasCompactSupportMeasure.map_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : HasCompactSupportMeasure μ) (a : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupportMeasure (μ.map (· + a)) :=
  hasCompactSupportMeasure_map_of_continuous h (continuous_id.add continuous_const)
theorem HasCompactSupportMeasure.map_linearIsometryEquiv {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    HasCompactSupportMeasure (μ.map U) :=
  hasCompactSupportMeasure_map_of_continuous h U.continuous
theorem HasCompactSupportMeasure.isCentered_map_sub_integral {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasCompactSupportMeasure μ) :
    IsCentered (μ.map (fun x ↦ x - ∫ y, y ∂μ)) := by
  have := h.isProbabilityMeasure; set m := ∫ y, y ∂μ
  have hm : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
    continuous_id.sub continuous_const
  have hid : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).mp h.integrable_norm
  refine ⟨isProbabilityMeasure_map_of_measurable hm.measurable,
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      hm.measurable.aemeasurable).mpr (h.integrable_continuous hm.norm), ?_⟩
  rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
    hm.measurable.aemeasurable aestronglyMeasurable_id,
    integral_sub hid (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]

/-- Spherically symmetric measures on $\mathbb{R}^n$. -/
def IsSphericallySymmetric {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map U = μ
theorem isSphericallySymmetric_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSphericallySymmetric μ ↔
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map U = μ := by
  rw [IsSphericallySymmetric]
@[simp, grind =] theorem isSphericallySymmetric_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSphericallySymmetric μ ↔
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map U = μ := by
  rw [IsSphericallySymmetric]
theorem IsSphericallySymmetric.map_eq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsSphericallySymmetric μ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : μ.map U = μ := h U
theorem IsSphericallySymmetric.map_neg_eq_self {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsSphericallySymmetric μ) :
    μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) = μ := h (LinearIsometryEquiv.neg ℝ)
theorem IsSphericallySymmetric.isCentered_of_integrable {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (h : IsSphericallySymmetric μ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) μ) : IsCentered μ :=
  ⟨inferInstance, hint, integral_eq_zero_of_map_neg h.map_neg_eq_self⟩
theorem IsSphericallySymmetric.isCentered_of_hasCompactSupportMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) : IsCentered μ :=
  have := hc.isProbabilityMeasure; hss.isCentered_of_integrable hc.integrable_norm
theorem isSphericallySymmetric_dirac_zero (n : ℕ) :
    IsSphericallySymmetric (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) := fun U ↦ by
  rw [Measure.map_dirac' U.continuous.measurable, map_zero]

theorem potentialConv_eq_of_norm_eq_of_isSphericallySymmetric {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : Measurable W)
    (hW_inv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ z, W (U z) = W z)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsSphericallySymmetric μ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hnorm : ‖x₁‖ = ‖x₂‖) :
    potentialConv W μ x₁ = potentialConv W μ x₂ := by
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ (x₁ - x₂))ᗮ.reflection
  calc potentialConv W μ x₁ = potentialConv W (μ.map U) (U x₁) :=
        (potentialConv_map_linearIsometryEquiv hW U (hW_inv U) μ x₁).symm
    _ = potentialConv W μ x₂ := by rw [hμ U, Submodule.reflection_sub hnorm]

theorem radialProfile_neg {n : ℕ} (α β : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsSphericallySymmetric μ) (e : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    radialProfile α β μ e (-r) = radialProfile α β μ e r := by
  rw [radialProfile_apply, radialProfile_apply, neg_smul]
  exact potentialConv_neg_of_even (measurable_interactionKernel α β)
    (interactionKernel_neg α β) hμ.map_neg_eq_self (r • e)

theorem radialProfile_eq_of_isSphericallySymmetric {n : ℕ} (α β : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsSphericallySymmetric μ)
    {e₁ e₂ : EuclideanSpace ℝ (Fin n)} (he : ‖e₁‖ = ‖e₂‖) (r : ℝ) :
    radialProfile α β μ e₁ r = radialProfile α β μ e₂ r := by
  rw [radialProfile_apply, radialProfile_apply]
  refine potentialConv_eq_of_norm_eq_of_isSphericallySymmetric
    (measurable_interactionKernel α β) (interactionKernel_apply_linearIsometryEquiv α β) hμ ?_
  rw [norm_smul, norm_smul, he]

/-- Centered probability measures $\mathcal{P}_{\alpha, 0}(\mathbb{R}^n)$ with finite
$\alpha$-th moment. -/
def HasFiniteAlphaMomentCentered {n : ℕ} (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCentered μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal α) μ
theorem hasFiniteAlphaMomentCentered_def {n : ℕ} (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    HasFiniteAlphaMomentCentered α μ ↔
      IsCentered μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal α) μ := by
  rw [HasFiniteAlphaMomentCentered]
@[simp, grind =] theorem hasFiniteAlphaMomentCentered_iff {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    HasFiniteAlphaMomentCentered α μ ↔
      IsCentered μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal α) μ := by
  rw [HasFiniteAlphaMomentCentered]
theorem HasFiniteAlphaMomentCentered.isCentered {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasFiniteAlphaMomentCentered α μ) :
    IsCentered μ := h.1
theorem HasFiniteAlphaMomentCentered.hasFiniteMoment {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasFiniteAlphaMomentCentered α μ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) μ := h.2
theorem HasFiniteAlphaMomentCentered.mono {n : ℕ} {α β : ℝ} (hβα : β ≤ α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : HasFiniteAlphaMomentCentered α μ) :
    HasFiniteAlphaMomentCentered β μ := by
  have := h.isCentered.isProbabilityMeasure
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp h.hasFiniteMoment
  exact ⟨h.isCentered, TauCeti.hasFiniteMoment_def.mpr
    ⟨x₀, hx₀.mono_exponent (ENNReal.ofReal_le_ofReal hβα)⟩⟩
theorem HasCompactSupportMeasure.hasFiniteAlphaMomentCentered {n : ℕ} (α : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : IsCentered μ)
    (hsupp : HasCompactSupportMeasure μ) : HasFiniteAlphaMomentCentered α μ :=
  ⟨hc, hsupp.hasFiniteMoment (ENNReal.ofReal α)⟩

theorem hasFiniteAlphaMomentCentered_iff_integrable_norm_rpow {n : ℕ} {α : ℝ} (hα : 0 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    HasFiniteAlphaMomentCentered α μ ↔
      IsCentered μ ∧ Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) μ := by
  have hrew (x : EuclideanSpace ℝ (Fin n)) :
      edist (0 : EuclideanSpace ℝ (Fin n)) x ^ α = ENNReal.ofReal (‖x‖ ^ α) := by
    rw [edist_dist, dist_zero_left, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hα.le]
  constructor
  · intro h; have := h.isCentered.isProbabilityMeasure
    refine ⟨h.isCentered, (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) α)]
    have hfin := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top 0 μ).mp h.hasFiniteMoment
    rw [ENNReal.toReal_ofReal hα.le] at hfin; simp_rw [hrew] at hfin
    exact lt_top_iff_ne_top.mpr hfin
  · rintro ⟨hc, hint⟩; have := hc.isProbabilityMeasure
    refine ⟨hc, (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top 0 μ).mpr ?_⟩
    rw [ENNReal.toReal_ofReal hα.le]; simp_rw [hrew]
    exact ((hasFiniteIntegral_iff_ofReal
      (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) α)).mp hint.2).ne

theorem HasFiniteAlphaMomentCentered.integrable_interactionKernel {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : HasFiniteAlphaMomentCentered α μ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2)) (μ.prod μ) := by
  have hα : 0 < α := hβ.trans_le hβα; have := h.isCentered.isProbabilityMeasure
  have hpow : ∀ {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ) μ →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1 - z.2‖ ^ γ) (μ.prod μ) := fun {γ} hγ hint_γ ↦ by
    refine (((hint_γ.comp_fst μ).add (hint_γ.comp_snd μ)).const_mul ((2 : ℝ) ^ γ)).mono'
      ((continuous_fst.sub continuous_snd).norm.rpow_const
        (fun _ ↦ Or.inr hγ.le)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hmax : ‖z.1 - z.2‖ ≤ 2 * max ‖z.1‖ ‖z.2‖ :=
      (norm_sub_le z.1 z.2).trans (by linarith [le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖])
    refine (Real.rpow_le_rpow (norm_nonneg _) hmax hγ.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))]
    gcongr; rcases le_total ‖z.1‖ ‖z.2‖ with h12 | h21
    · rw [max_eq_right h12]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h21]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  exact ((hpow hα ((hasFiniteAlphaMomentCentered_iff_integrable_norm_rpow hα).mp h).2).div_const
    α).sub ((hpow hβ ((hasFiniteAlphaMomentCentered_iff_integrable_norm_rpow hβ).mp
      (h.mono hβα)).2).div_const β)

end MeasureFamilies

end Papers.arxiv_2107_11718
