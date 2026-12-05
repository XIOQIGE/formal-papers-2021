module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2110_13248.QuinticCutoff
public import Papers.arxiv_2110_13248.VariationalPotentials
public import Papers.arxiv_2110_13248.WeightedSobolev

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quartic Nonlinear Diffusion Potential and Smooth Ball Regularization

This module formalizes a genuine `C²` variational quartic nonlinear diffusion energy functional
`F(u) = (1 / 2) ∫_Ω κ |∇u|² + (1 / 4) ∫_Ω κ u² |∇u|²`, together with its smooth `C²` quintic
Hermite ball-cutoff regularization (`arXiv:2110.13248v1`). While Section 4.3 uses the
non-variational operator `f(u) = -∇·(κ (1 + u²) ∇u)` (whose weak linearization
`w, v ↦ ∫_Ω κ (1 + u²) ∇w · ∇v + 2 ∫_Ω κ u w ∇u · ∇v` is non-symmetric and cannot arise
as the Fréchet derivative of a `C²` potential), `nonlinearDiffusionEnergy` and
`regularizedNonlinearDiffusionEnergy` provide a closely related variational quartic potential
satisfying `IsDiffusionPotential`.

## Main declarations

- `quarticDiffusionForm`, `nonlinearDiffusionEnergy`, `nonlinearDiffusionEnergy_on_calculus`:
  polarized 4-linear quartic diffusion form, quartic energy functional, exact first/second Fréchet
  variations on `L^∞`-bounded subspaces, and local second-variation coercivity/boundedness.
- `regularizedNonlinearDiffusionEnergy`, `regularizedNonlinearDiffusionEnergy_eq_of_norm_le`,
  `isDiffusionPotential_regularizedNonlinearDiffusionEnergy`: smooth ball-cutoff regularization
  matching `nonlinearDiffusionEnergy` on `{‖u‖ ≤ R}` and satisfying `IsDiffusionPotential`
  globally on `L^∞`-bounded subspaces for `1 - 512 * C₄ * R² > 0`.

## Source correspondence

- Section 4.3 (`paper1.tex`, lines 541, 978–982):
  non-variational operator `f(u) = -∇·(κ (1 + u²) ∇u)` and related Section 2 variational
  quartic diffusion potential (`IsDiffusionPotential`).

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff Topology

section NonlinearDiffusion

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]

/-- Polarized 4-linear quartic diffusion form
`∫_Ω κ u₁ u₂ ⟪∇u₃, ∇u₄⟫` on `WeightedH10 Ω κ`. -/
def quarticDiffusionForm (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ) : ℝ :=
  ∫ x, κ x *
    (weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
    (weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
    ⟪(TauCeti.W1p.gradient u₃.toW1p0.1 :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x,
      (TauCeti.W1p.gradient u₄.toW1p0.1 :
        EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x⟫_ℝ
    ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))

/-- Definitional formula for `quarticDiffusionForm`. -/
theorem quarticDiffusionForm_def (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ) :
    quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄ =
      ∫ x, κ x *
        (weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
        (weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
        ⟪(TauCeti.W1p.gradient u₃.toW1p0.1 :
            EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x,
          (TauCeti.W1p.gradient u₄.toW1p0.1 :
            EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  unfold quarticDiffusionForm
  rfl

/-- **Quartic Nonlinear Diffusion Energy (variational counterpart to Sec. 4.3)**:
`F(u) = (1 / 2) ‖u‖_V² + (1 / 4) ∫_Ω κ u² |∇u|²`, whose exact first Fréchet variation is
`∫_Ω κ ((1 / 2) u v |∇u|² + (1 + (1 / 2) u²) ∇u · ∇v)` (distinct from the non-variational
Section 4.3 operator `f(u) = -∇·(κ (1 + u²) ∇u)` at `paper1.tex`, lines 541, 980). -/
def nonlinearDiffusionEnergy (u : WeightedH10 Ω κ) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * quarticDiffusionForm Ω κ u u u u

/-- Explicit integral formula for `nonlinearDiffusionEnergy Ω κ u`. -/
theorem nonlinearDiffusionEnergy_def (u : WeightedH10 Ω κ) :
    nonlinearDiffusionEnergy Ω κ u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        (1 / 4 : ℝ) *
          ∫ x, κ x * ((weightedValueL Ω κ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x) ^ 2 *
            ‖(TauCeti.W1p.gradient u.toW1p0.1 :
              EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x‖ ^ 2
            ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  unfold nonlinearDiffusionEnergy quarticDiffusionForm
  congr 2
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq]
  ring

private lemma integral_norm_mul_norm_le {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (g₃ g₄ : Lp E 2 μ) :
    ∫ x, ‖g₃ x‖ * ‖g₄ x‖ ∂μ ≤ ‖g₃‖ * ‖g₄‖ := by
  have hg₃ : MemLp (fun x ↦ ‖g₃ x‖) 2 μ := (Lp.memLp g₃).norm
  have hg₄ : MemLp (fun x ↦ ‖g₄ x‖) 2 μ := (Lp.memLp g₄).norm
  let a₃ : Lp ℝ 2 μ := hg₃.toLp (fun x ↦ ‖g₃ x‖)
  let a₄ : Lp ℝ 2 μ := hg₄.toLp (fun x ↦ ‖g₄ x‖)
  have ha₃_norm : ‖a₃‖ = ‖g₃‖ := by
    rw [Lp.norm_toLp _ hg₃, Lp.norm_def]
    exact congrArg (ENNReal.toReal ·) (eLpNorm_norm (g₃ : X → E) (Lp.aestronglyMeasurable g₃))
  have ha₄_norm : ‖a₄‖ = ‖g₄‖ := by
    rw [Lp.norm_toLp _ hg₄, Lp.norm_def]
    exact congrArg (ENNReal.toReal ·) (eLpNorm_norm (g₄ : X → E) (Lp.aestronglyMeasurable g₄))
  calc ∫ x, ‖g₃ x‖ * ‖g₄ x‖ ∂μ = ⟪a₃, a₄⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg₃.coeFn_toLp, hg₄.coeFn_toLp] with x hx₃ hx₄
        rw [RCLike.inner_apply, conj_trivial, hx₃, hx₄, mul_comm]
    _ ≤ ‖a₃‖ * ‖a₄‖ := real_inner_le_norm _ _
    _ = ‖g₃‖ * ‖g₄‖ := by rw [ha₃_norm, ha₄_norm]

private lemma abs_mul4_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c ma mb mc : ℝ} {g₃ g₄ : E}
    (ha : ‖a‖ ≤ ma) (hb : |b| ≤ mb) (hc : |c| ≤ mc)
    (hma : 0 ≤ ma) (hmb : 0 ≤ mb) (hmc : 0 ≤ mc) :
    ‖a * b * c * ⟪g₃, g₄⟫_ℝ‖ ≤ ma * mb * mc * (‖g₃‖ * ‖g₄‖) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ← Real.norm_eq_abs a]
  have hcs : |⟪g₃, g₄⟫_ℝ| ≤ ‖g₃‖ * ‖g₄‖ := abs_real_inner_le_norm g₃ g₄
  have h12 : ‖a‖ * |b| * |c| ≤ ma * mb * mc :=
    mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hma) hc (abs_nonneg _) (mul_nonneg hma hmb)
  calc ‖a‖ * |b| * |c| * |⟪g₃, g₄⟫_ℝ|
      ≤ (ma * mb * mc) * (‖g₃‖ * ‖g₄‖) :=
        mul_le_mul h12 hcs (abs_nonneg _) (mul_nonneg (mul_nonneg hma hmb) hmc)
    _ = ma * mb * mc * (‖g₃‖ * ‖g₄‖) := by ring

private lemma quartic_integrand_ae_norm_le {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ)
    (h₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₁)
    (h₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₂) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖κ x * (weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
        (weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
        ⟪(TauCeti.W1p.gradient u₃.toW1p0.1 :
            EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x,
          (TauCeti.W1p.gradient u₄.toW1p0.1 :
            EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x⟫_ℝ‖ ≤
        κ_max * C₁ * C₂ *
          (‖(TauCeti.W1p.gradient u₃.toW1p0.1 :
              EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x‖ *
            ‖(TauCeti.W1p.gradient u₄.toW1p0.1 :
              EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x‖) := by
  filter_upwards [hκ.ae_norm_le, h₁, h₂] with x hxκ hx₁ hx₂
  exact abs_mul4_inner_le hxκ hx₁ hx₂ hκ.max_nonneg hC₁ hC₂

private lemma integrable_quarticDiffusionIntegrand {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ)
    (h₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₁)
    (h₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₂) :
    Integrable (fun x ↦ κ x *
      (weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
      (weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
      ⟪(TauCeti.W1p.gradient u₃.toW1p0.1 :
          EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x,
        (TauCeti.W1p.gradient u₄.toW1p0.1 :
          EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let g₃ := TauCeti.W1p.gradient u₃.toW1p0.1
  let g₄ := TauCeti.W1p.gradient u₄.toW1p0.1
  have hdom : Integrable (fun x ↦ κ_max * C₁ * C₂ * (‖g₃ x‖ * ‖g₄ x‖))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ((Lp.memLp g₃).norm.integrable_mul (Lp.memLp g₄).norm).const_mul (κ_max * C₁ * C₂)
  have hmeas : AEStronglyMeasurable (fun x ↦ κ x *
      (weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
      (weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x *
      ⟪(g₃ : _ → _) x, (g₄ : _ → _) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ((hκ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
      (Lp.aestronglyMeasurable _)).mul
      ((L2.integrable_inner (𝕜 := ℝ) g₃ g₄).aestronglyMeasurable)
  exact hdom.mono' hmeas (quartic_integrand_ae_norm_le Ω κ hκ hC₁ hC₂ u₁ u₂ u₃ u₄ h₁ h₂)

private lemma abs_quarticDiffusionForm_le {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ)
    (h₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₁)
    (h₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ u₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₂) :
    |quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄| ≤
      (κ_max * C₁ * C₂ / κ_min) * ‖u₃‖ * ‖u₄‖ := by
  let g₃ := TauCeti.W1p.gradient u₃.toW1p0.1
  let g₄ := TauCeti.W1p.gradient u₄.toW1p0.1
  have hdom : Integrable (fun x ↦ κ_max * C₁ * C₂ * (‖g₃ x‖ * ‖g₄ x‖))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ((Lp.memLp g₃).norm.integrable_mul (Lp.memLp g₄).norm).const_mul (κ_max * C₁ * C₂)
  have hnorm_int : |quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄| ≤
      ∫ x, κ_max * C₁ * C₂ * (‖g₃ x‖ * ‖g₄ x‖)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [quarticDiffusionForm, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hdom
      (quartic_integrand_ae_norm_le Ω κ hκ hC₁ hC₂ u₁ u₂ u₃ u₄ h₁ h₂)
  have hg_bound : ∀ u : WeightedH10 Ω κ,
      ‖TauCeti.W1p.gradient u.toW1p0.1‖ ^ 2 ≤ ‖u‖ ^ 2 / κ_min := fun u ↦ by
    rw [le_div_iff₀ hκ.min_pos, mul_comm]
    exact (mul_norm_gradient_sq_le_weightedDirichletForm_self hκ u.toW1p0).trans_eq
      (WeightedH10.norm_sq_eq u).symm
  have hg₃₄ : ‖g₃‖ * ‖g₄‖ ≤ ‖u₃‖ * ‖u₄‖ / κ_min := by
    have hsq : (‖g₃‖ * ‖g₄‖) ^ 2 ≤ (‖u₃‖ * ‖u₄‖ / κ_min) ^ 2 := by
      calc (‖g₃‖ * ‖g₄‖) ^ 2 = ‖g₃‖ ^ 2 * ‖g₄‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (‖u₃‖ ^ 2 / κ_min) * (‖u₄‖ ^ 2 / κ_min) :=
            mul_le_mul (hg_bound u₃) (hg_bound u₄) (sq_nonneg _)
              (div_nonneg (sq_nonneg _) hκ.min_nonneg)
        _ = (‖u₃‖ * ‖u₄‖ / κ_min) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hκ.min_nonneg)).2
  calc |quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄|
      ≤ ∫ x, κ_max * C₁ * C₂ * (‖g₃ x‖ * ‖g₄ x‖)
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hnorm_int
    _ = (κ_max * C₁ * C₂) * ∫ x, ‖g₃ x‖ * ‖g₄ x‖
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) := integral_const_mul _ _
    _ ≤ (κ_max * C₁ * C₂) * (‖g₃‖ * ‖g₄‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le g₃ g₄)
          (mul_nonneg (mul_nonneg hκ.max_nonneg hC₁) hC₂)
    _ ≤ (κ_max * C₁ * C₂) * (‖u₃‖ * ‖u₄‖ / κ_min) :=
        mul_le_mul_of_nonneg_left hg₃₄ (mul_nonneg (mul_nonneg hκ.max_nonneg hC₁) hC₂)
    _ = (κ_max * C₁ * C₂ / κ_min) * ‖u₃‖ * ‖u₄‖ := by ring

private def mkCLM4 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W → W → W → W → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hadd₁ : ∀ a b y z w, B (a + b) y z w = B a y z w + B b y z w)
    (hsmul₁ : ∀ r a y z w, B (r • a) y z w = r * B a y z w)
    (hadd₂ : ∀ x a b z w, B x (a + b) z w = B x a z w + B x b z w)
    (hsmul₂ : ∀ x r a z w, B x (r • a) z w = r * B x a z w)
    (hadd₃ : ∀ x y a b w, B x y (a + b) w = B x y a w + B x y b w)
    (hsmul₃ : ∀ x y r a w, B x y (r • a) w = r * B x y a w)
    (hadd₄ : ∀ x y z a b, B x y z (a + b) = B x y z a + B x y z b)
    (hsmul₄ : ∀ x y z r a, B x y z (r • a) = r * B x y z a)
    (hbdd : ∀ x y z w, |B x y z w| ≤ C * ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) :
    W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
  let L₃ : W → W → W → (W →L[ℝ] ℝ) := fun x y z ↦
    LinearMap.mkContinuous { toFun := B x y z, map_add' := hadd₄ x y z, map_smul' := hsmul₄ x y z }
      (C * ‖x‖ * ‖y‖ * ‖z‖) fun w ↦ by simpa [Real.norm_eq_abs] using hbdd x y z w
  let hL₃ : ∀ x y z : W, ‖L₃ x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖ := fun x y z ↦
    LinearMap.mkContinuous_norm_le _
      (mul_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg x)) (norm_nonneg y)) (norm_nonneg z))
      fun w ↦ by simpa [Real.norm_eq_abs] using hbdd x y z w
  let L₂ : W → W → (W →L[ℝ] W →L[ℝ] ℝ) := fun x y ↦
    LinearMap.mkContinuous
      { toFun := L₃ x y
        map_add' := fun a b ↦ ContinuousLinearMap.ext fun w ↦ hadd₃ x y a b w
        map_smul' := fun r a ↦ ContinuousLinearMap.ext fun w ↦ hsmul₃ x y r a w }
      (C * ‖x‖ * ‖y‖) (hL₃ x y)
  let hL₂ : ∀ x y : W, ‖L₂ x y‖ ≤ C * ‖x‖ * ‖y‖ := fun x y ↦
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (mul_nonneg hC (norm_nonneg x)) (norm_nonneg y))
      (hL₃ x y)
  let L₁ : W → (W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) := fun x ↦
    LinearMap.mkContinuous
      { toFun := L₂ x
        map_add' := fun a b ↦ ContinuousLinearMap.ext fun z ↦
          ContinuousLinearMap.ext fun w ↦ hadd₂ x a b z w
        map_smul' := fun r a ↦ ContinuousLinearMap.ext fun z ↦
          ContinuousLinearMap.ext fun w ↦ hsmul₂ x r a z w }
      (C * ‖x‖) (hL₂ x)
  LinearMap.mkContinuous
    { toFun := L₁
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun y ↦ ContinuousLinearMap.ext fun z ↦
        ContinuousLinearMap.ext fun w ↦ hadd₁ a b y z w
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun y ↦ ContinuousLinearMap.ext fun z ↦
        ContinuousLinearMap.ext fun w ↦ hsmul₁ r a y z w }
    C (fun x ↦ LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x)) (hL₂ x))

private lemma contDiff_clm4_diag {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) :
    ContDiff ℝ 2 (fun w : W ↦ T w w w w) :=
  ((T.contDiff.clm_apply contDiff_id).clm_apply contDiff_id).clm_apply contDiff_id

private lemma differentiableAt_clm4_firstVar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) (u v : W) :
    DifferentiableAt ℝ (fun x : W ↦ 2 * T x v x x + 2 * T x x x v) u := by
  have hd_left := (((T.flip v).hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)).clm_apply
    (hasFDerivAt_id u)
  have hd_right := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u
    (((T.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)).clm_apply (hasFDerivAt_id u))
  exact ((hd_left.const_mul (2 : ℝ)).add (hd_right.const_mul (2 : ℝ))).differentiableAt

private lemma fderiv_clm4_diag_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hsym12 : ∀ a b c e, T a b c e = T b a c e)
    (hsym34 : ∀ a b c e, T a b c e = T a b e c) (u v : W) :
    fderiv ℝ (fun w : W ↦ T w w w w) u v = 2 * T u v u u + 2 * T u u u v := by
  have hd := (((T.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)).clm_apply
    (hasFDerivAt_id u)).clm_apply (hasFDerivAt_id u)
  dsimp only [id_eq] at hd
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply]
  rw [hsym12 v u u u, hsym34 u u v u]
  ring

private lemma fderiv_clm4_firstVar_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hsym12 : ∀ a b c e, T a b c e = T b a c e)
    (hsym34 : ∀ a b c e, T a b c e = T a b e c) (u z v : W) :
    fderiv ℝ (fun x : W ↦ 2 * T x v x x + 2 * T x x x v) u z =
      2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v := by
  have hd_left := (((T.flip v).hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)).clm_apply
    (hasFDerivAt_id u)
  have hd_right := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u
    (((T.hasFDerivAt (x := u)).clm_apply (hasFDerivAt_id u)).clm_apply (hasFDerivAt_id u))
  dsimp only [id_eq, Function.comp_def] at hd_left hd_right
  change fderiv ℝ ((fun x : W ↦ 2 * T.flip v x x x) +
    (fun x : W ↦ 2 * ContinuousLinearMap.apply ℝ ℝ v (T x x x))) u z = _
  rw [((hd_left.const_mul (2 : ℝ)).add (hd_right.const_mul (2 : ℝ))).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym12 z v u u, hsym34 u v z u, hsym12 z u u v, hsym12 u z u v]
  ring

private lemma quarticDiffusionForm_symm12 (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ) :
    quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄ = quarticDiffusionForm Ω κ u₂ u₁ u₃ u₄ := by
  simp only [quarticDiffusionForm]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private lemma quarticDiffusionForm_symm34 (u₁ u₂ u₃ u₄ : WeightedH10 Ω κ) :
    quarticDiffusionForm Ω κ u₁ u₂ u₃ u₄ = quarticDiffusionForm Ω κ u₁ u₂ u₄ u₃ := by
  simp only [quarticDiffusionForm]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm])

private lemma quarticDiffusionForm_add_left {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (a b y z w : WeightedH10 Ω κ)
    (ha : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ a : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₁)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₂)
    (hy : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ y : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ C₃) :
    quarticDiffusionForm Ω κ (a + b) y z w =
      quarticDiffusionForm Ω κ a y z w + quarticDiffusionForm Ω κ b y z w := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hint₁ := integrable_quarticDiffusionIntegrand Ω κ hκ hC₁ hC₃ a y z w ha hy
  have hint₂ := integrable_quarticDiffusionIntegrand Ω κ hκ hC₂ hC₃ b y z w hb hy
  have hadd : (weightedValueL Ω κ (a + b) : _ → ℝ) =ᵐ[μ]
      fun x ↦ (weightedValueL Ω κ a : _ → ℝ) x + (weightedValueL Ω κ b : _ → ℝ) x := by
    rw [map_add (weightedValueL Ω κ) a b]
    filter_upwards [Lp.coeFn_add (weightedValueL Ω κ a) (weightedValueL Ω κ b)] with x hx
    rw [hx, Pi.add_apply]
  calc quarticDiffusionForm Ω κ (a + b) y z w
      = ∫ x, (κ x * (weightedValueL Ω κ a : _ → ℝ) x * (weightedValueL Ω κ y : _ → ℝ) x *
          ⟪(TauCeti.W1p.gradient z.toW1p0.1 : _ → _) x,
            (TauCeti.W1p.gradient w.toW1p0.1 : _ → _) x⟫_ℝ +
          κ x * (weightedValueL Ω κ b : _ → ℝ) x * (weightedValueL Ω κ y : _ → ℝ) x *
          ⟪(TauCeti.W1p.gradient z.toW1p0.1 : _ → _) x,
            (TauCeti.W1p.gradient w.toW1p0.1 : _ → _) x⟫_ℝ) ∂μ := by
        simp only [quarticDiffusionForm]
        refine integral_congr_ae ?_
        filter_upwards [hadd] with x hx
        rw [hx]; ring
    _ = quarticDiffusionForm Ω κ a y z w + quarticDiffusionForm Ω κ b y z w :=
        integral_add hint₁ hint₂

private lemma quarticDiffusionForm_smul_left (r : ℝ) (a y z w : WeightedH10 Ω κ) :
    quarticDiffusionForm Ω κ (r • a) y z w = r * quarticDiffusionForm Ω κ a y z w := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  simp only [quarticDiffusionForm]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hsm : (weightedValueL Ω κ (r • a) : _ → ℝ) =ᵐ[μ]
      fun x ↦ r * (weightedValueL Ω κ a : _ → ℝ) x := by
    rw [map_smul (weightedValueL Ω κ) r a]
    filter_upwards [Lp.coeFn_smul r (weightedValueL Ω κ a)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hsm] with x hx
  rw [hx]; ring

private lemma quarticDiffusionForm_add_third {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (x y a b w : WeightedH10 Ω κ)
    (hx : ∀ᵐ p ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ x : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p| ≤ C₁)
    (hy : ∀ᵐ p ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ y : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p| ≤ C₂) :
    quarticDiffusionForm Ω κ x y (a + b) w =
      quarticDiffusionForm Ω κ x y a w + quarticDiffusionForm Ω κ x y b w := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let kfun : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun p ↦
    κ p * (weightedValueL Ω κ x : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p *
      (weightedValueL Ω κ y : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p
  let gw : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    (TauCeti.W1p.gradient w.toW1p0.1 : _ → _)
  let ga : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    (TauCeti.W1p.gradient a.toW1p0.1 : _ → _)
  let gb : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    (TauCeti.W1p.gradient b.toW1p0.1 : _ → _)
  have hint₁ := integrable_quarticDiffusionIntegrand Ω κ hκ hC₁ hC₂ x y a w hx hy
  have hint₂ := integrable_quarticDiffusionIntegrand Ω κ hκ hC₁ hC₂ x y b w hx hy
  have hmap : TauCeti.W1p.gradient (a + b).toW1p0.1 =
      TauCeti.W1p.gradient a.toW1p0.1 + TauCeti.W1p.gradient b.toW1p0.1 := by
    have h := map_add (w1p0GradientL Ω) a.toW1p0 b.toW1p0
    simpa only [WeightedH10.toW1p0_add, w1p0GradientL_apply] using h
  have hadd : (TauCeti.W1p.gradient (a + b).toW1p0.1 :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[μ]
      fun p ↦ ga p + gb p := by
    rw [hmap]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient a.toW1p0.1)
      (TauCeti.W1p.gradient b.toW1p0.1)] with p hp
    exact hp.trans (Pi.add_apply _ _ p)
  have heq : (fun p ↦ kfun p * ⟪(TauCeti.W1p.gradient (a + b).toW1p0.1 :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) p, gw p⟫_ℝ) =ᵐ[μ]
      fun p ↦ kfun p * ⟪ga p, gw p⟫_ℝ + kfun p * ⟪gb p, gw p⟫_ℝ := by
    filter_upwards [hadd] with p hp
    rw [hp, inner_add_left, mul_add]
  change ∫ p, kfun p * ⟪(TauCeti.W1p.gradient (a + b).toW1p0.1 :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) p, gw p⟫_ℝ ∂μ =
    (∫ p, kfun p * ⟪ga p, gw p⟫_ℝ ∂μ) + ∫ p, kfun p * ⟪gb p, gw p⟫_ℝ ∂μ
  exact (integral_congr_ae heq).trans (integral_add hint₁ hint₂)

private lemma quarticDiffusionForm_smul_third (r : ℝ) (x y a w : WeightedH10 Ω κ) :
    quarticDiffusionForm Ω κ x y (r • a) w = r * quarticDiffusionForm Ω κ x y a w := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  simp only [quarticDiffusionForm]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hsm : (TauCeti.W1p.gradient (r • a).toW1p0.1 :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[μ]
      fun p ↦ r • (TauCeti.W1p.gradient a.toW1p0.1 : _ → _) p := by
    have hmap : TauCeti.W1p.gradient (r • a).toW1p0.1 =
        r • TauCeti.W1p.gradient a.toW1p0.1 := by
      rw [WeightedH10.toW1p0_smul]
      simpa only [w1p0GradientL_apply] using map_smul (w1p0GradientL Ω) r a.toW1p0
    rw [hmap]
    filter_upwards [Lp.coeFn_smul r (TauCeti.W1p.gradient a.toW1p0.1)] with p hp
    rw [hp, Pi.smul_apply]
  filter_upwards [hsm] with p hp
  rw [hp, real_inner_smul_left]; ring

private lemma exists_quarticDiffusionCLM_of_permeability {κ_min κ_max : ℝ}
    (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    ∃ (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ),
      (∀ w₁ w₂ w₃ w₄ : W, T w₁ w₂ w₃ w₄ = quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1) ∧
      (∀ w₁ w₂ w₃ w₄ : W,
        |quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1| ≤
          (κ_max * M_u ^ 2 / κ_min) * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖) := by
  let C₄ : ℝ := κ_max * M_u ^ 2 / κ_min
  have hC₄ : 0 ≤ C₄ := div_nonneg (mul_nonneg hκ.max_nonneg (sq_nonneg M_u)) hκ.min_nonneg
  have hbdd : ∀ w₁ w₂ w₃ w₄ : W,
      |quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1| ≤ C₄ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖ := by
    intro w₁ w₂ w₃ w₄
    have h1 := abs_quarticDiffusionForm_le Ω κ hκ
      (mul_nonneg hM_u0 (norm_nonneg w₁)) (mul_nonneg hM_u0 (norm_nonneg w₂))
      w₁.1 w₂.1 w₃.1 w₄.1 (hW_u w₁) (hW_u w₂)
    refine h1.trans_eq ?_
    dsimp only [C₄]
    simp only [Submodule.norm_coe]
    ring
  refine ⟨mkCLM4 (fun w₁ w₂ w₃ w₄ ↦ quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1) C₄ hC₄
    (fun a b y z w ↦ quarticDiffusionForm_add_left Ω κ hκ
      (mul_nonneg hM_u0 (norm_nonneg a)) (mul_nonneg hM_u0 (norm_nonneg b))
      (mul_nonneg hM_u0 (norm_nonneg y)) a.1 b.1 y.1 z.1 w.1 (hW_u a) (hW_u b) (hW_u y))
    (fun r a y z w ↦ quarticDiffusionForm_smul_left Ω κ r a.1 y.1 z.1 w.1)
    (fun x a b z w ↦ by
      rw [quarticDiffusionForm_symm12 Ω κ x.1 (a + b).1,
        quarticDiffusionForm_symm12 Ω κ x.1 a.1, quarticDiffusionForm_symm12 Ω κ x.1 b.1]
      exact quarticDiffusionForm_add_left Ω κ hκ
        (mul_nonneg hM_u0 (norm_nonneg a)) (mul_nonneg hM_u0 (norm_nonneg b))
        (mul_nonneg hM_u0 (norm_nonneg x)) a.1 b.1 x.1 z.1 w.1 (hW_u a) (hW_u b) (hW_u x))
    (fun x r a z w ↦ by
      rw [quarticDiffusionForm_symm12 Ω κ x.1 (r • a).1, quarticDiffusionForm_symm12 Ω κ x.1 a.1]
      exact quarticDiffusionForm_smul_left Ω κ r a.1 x.1 z.1 w.1)
    (fun x y a b w ↦ quarticDiffusionForm_add_third Ω κ hκ
      (mul_nonneg hM_u0 (norm_nonneg x)) (mul_nonneg hM_u0 (norm_nonneg y))
      x.1 y.1 a.1 b.1 w.1 (hW_u x) (hW_u y))
    (fun x y r a w ↦ quarticDiffusionForm_smul_third Ω κ r x.1 y.1 a.1 w.1)
    (fun x y z a b ↦ by
      rw [quarticDiffusionForm_symm34 Ω κ x.1 y.1 z.1 (a + b).1,
        quarticDiffusionForm_symm34 Ω κ x.1 y.1 z.1 a.1,
        quarticDiffusionForm_symm34 Ω κ x.1 y.1 z.1 b.1]
      exact quarticDiffusionForm_add_third Ω κ hκ
        (mul_nonneg hM_u0 (norm_nonneg x)) (mul_nonneg hM_u0 (norm_nonneg y))
        x.1 y.1 a.1 b.1 z.1 (hW_u x) (hW_u y))
    (fun x y z r a ↦ by
      rw [quarticDiffusionForm_symm34 Ω κ x.1 y.1 z.1 (r • a).1,
        quarticDiffusionForm_symm34 Ω κ x.1 y.1 z.1 a.1]
      exact quarticDiffusionForm_smul_third Ω κ r x.1 y.1 a.1 z.1)
    hbdd, fun _ _ _ _ ↦ rfl, hbdd⟩

private lemma abs_sum_four_quartic_le {a b c e bound : ℝ}
    (ha : |a| ≤ bound) (hb : |b| ≤ bound) (hc : |c| ≤ bound) (he : |e| ≤ bound) :
    |(1 / 2 : ℝ) * (a + 2 * b + 2 * c + e)| ≤ 3 * bound := by
  have h2b : |2 * b| ≤ 2 * bound := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have h2c : |2 * c| ≤ 2 * bound := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have h1 := abs_add_le (a + 2 * b + 2 * c) e
  have h2 := abs_add_le (a + 2 * b) (2 * c)
  have h3 := abs_add_le a (2 * b)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private lemma clm4_quartic_calculus {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hsym12 : ∀ a b c e : W, T a b c e = T b a c e)
    (hsym34 : ∀ a b c e : W, T a b c e = T a b e c)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hT_bdd : ∀ w₁ w₂ w₃ w₄ : W, |T w₁ w₂ w₃ w₄| ≤ C₄ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖) :
    ContDiff ℝ 2 (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) ∧
      (∀ u v : W,
        fderiv ℝ (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u v =
          (1 / 2 : ℝ) * (T u v u u + T u u u v)) ∧
      (∀ u z v : W,
        secondVariation (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u z v =
          (1 / 2 : ℝ) * (T z v u u + 2 * T u v u z + 2 * T u z u v + T u u z v)) ∧
      (∀ u z v : W,
        |secondVariation (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u z v| ≤
          3 * C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖) := by
  let _ := hC₄
  let F_quart : W → ℝ := fun w ↦ (1 / 4 : ℝ) * T w w w w
  have hcd_quart : ContDiff ℝ 2 F_quart := contDiff_const.mul (contDiff_clm4_diag T)
  have hfd_quart : ∀ u v : W,
      fderiv ℝ F_quart u v = (1 / 4 : ℝ) * (2 * T u v u u + 2 * T u u u v) := fun u v ↦ by
    have hd := (contDiff_clm4_diag T).differentiable two_ne_zero u
    rw [show F_quart = fun w : W ↦ (1 / 4 : ℝ) * T w w w w from rfl,
      fderiv_const_mul hd, smul_apply, smul_eq_mul, fderiv_clm4_diag_apply T hsym12 hsym34 u v]
  have hfd_simp : ∀ u v : W,
      fderiv ℝ F_quart u v = (1 / 2 : ℝ) * (T u v u u + T u u u v) := fun u v ↦ by
    rw [hfd_quart u v]; ring
  have hsd_quart : ∀ u z v : W,
      secondVariation F_quart u z v =
        (1 / 2 : ℝ) * (T z v u u + 2 * T u v u z + 2 * T u z u v + T u u z v) := fun u z v ↦ by
    have hdiff_f := ((hcd_quart.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) u
    have heval :
        fderiv ℝ (fun x : W ↦ fderiv ℝ F_quart x v) u z = secondVariation F_quart u z v := by
      rw [secondVariation_def]
      exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u
        hdiff_f.hasFDerivAt).fderiv z
    have hfun_v : (fun x : W ↦ fderiv ℝ F_quart x v) =
        fun x : W ↦ (1 / 4 : ℝ) * (2 * T x v x x + 2 * T x x x v) :=
      funext fun x ↦ hfd_quart x v
    have hdiff_poly : DifferentiableAt ℝ (fun x : W ↦ 2 * T x v x x + 2 * T x x x v) u :=
      differentiableAt_clm4_firstVar T u v
    rw [← heval, hfun_v, fderiv_const_mul hdiff_poly, smul_apply, smul_eq_mul,
      fderiv_clm4_firstVar_apply T hsym12 hsym34 u z v]
    ring
  refine ⟨hcd_quart, hfd_simp, hsd_quart, fun u z v ↦ ?_⟩
  rw [hsd_quart u z v]
  have habs_q := abs_sum_four_quartic_le (bound := C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖)
    ((hT_bdd z v u u).trans_eq (by ring)) ((hT_bdd u v u z).trans_eq (by ring))
    ((hT_bdd u z u v).trans_eq (by ring)) ((hT_bdd u u z v).trans_eq (by ring))
  exact habs_q.trans_eq (by ring)

private lemma nonlinearDiffusionEnergy_eq_quad_add_quart
    (W : Submodule ℝ (WeightedH10 Ω κ))
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hT_eq : ∀ w₁ w₂ w₃ w₄ : W, T w₁ w₂ w₃ w₄ = quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1) :
    (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) =
      (fun w : W ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) + (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) := by
  ext w
  rw [Pi.add_apply, nonlinearDiffusionEnergy, hT_eq, Submodule.norm_coe]

private lemma contDiff_half_norm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ContDiff ℝ 2 (fun w : W ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma hasFDerivAt_half_norm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u : W) :
    HasFDerivAt (fun w : W ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u :=
  (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
    ext v; simp [smul_eq_mul]

private lemma secondVariation_half_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (u z v : W) :
    secondVariation (fun w : W ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) u z v = ⟪z, v⟫_ℝ := by
  have hq_eq : fderiv ℝ (fun w : W ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
      ⇑(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) := by
    ext x y; rw [(hasFDerivAt_half_norm_sq x).fderiv]
  rw [secondVariation_def, hq_eq, ContinuousLinearMap.fderiv]
  exact innerSL_apply_apply ℝ z v

private lemma submodule_weightedH10_inner_eq
    (W : Submodule ℝ (WeightedH10 Ω κ)) (x y : W) :
    ⟪x, y⟫_ℝ = weightedDirichletForm Ω κ x.1.toW1p0 y.1.toW1p0 :=
  (Submodule.coe_inner W x y).trans (WeightedH10.inner_apply x.1 y.1)

private theorem nonlinearDiffusionEnergy_contDiff_of_permeability
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    ContDiff ℝ 2 (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) := by
  obtain ⟨T, hT_eq, _⟩ := exists_quarticDiffusionCLM_of_permeability Ω κ hκ W hM_u0 hW_u
  rw [nonlinearDiffusionEnergy_eq_quad_add_quart Ω κ W T hT_eq]
  exact contDiff_half_norm_sq.add (contDiff_const.mul (contDiff_clm4_diag T))

private lemma exists_quarticCLM_calculus_of_permeability
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    ∃ T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ,
      (∀ w₁ w₂ w₃ w₄ : W, T w₁ w₂ w₃ w₄ = quarticDiffusionForm Ω κ w₁.1 w₂.1 w₃.1 w₄.1) ∧
      ContDiff ℝ 2 (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) ∧
      (∀ u v : W,
        fderiv ℝ (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u v =
          (1 / 2 : ℝ) * (T u v u u + T u u u v)) ∧
      (∀ u z v : W,
        secondVariation (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u z v =
          (1 / 2 : ℝ) * (T z v u u + 2 * T u v u z + 2 * T u z u v + T u u z v)) ∧
      (∀ u z v : W,
        |secondVariation (fun w : W ↦ (1 / 4 : ℝ) * T w w w w) u z v| ≤
          3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2 * ‖v‖ * ‖z‖) := by
  obtain ⟨T, hT_eq, hbdd⟩ := exists_quarticDiffusionCLM_of_permeability Ω κ hκ W hM_u0 hW_u
  have hC₄ : 0 ≤ κ_max * M_u ^ 2 / κ_min :=
    div_nonneg (mul_nonneg hκ.max_nonneg (sq_nonneg M_u)) hκ.min_nonneg
  have hsym12 : ∀ a b c e : W, T a b c e = T b a c e := fun a b c e ↦
    (hT_eq a b c e).trans ((quarticDiffusionForm_symm12 Ω κ a.1 b.1 c.1 e.1).trans
      (hT_eq b a c e).symm)
  have hsym34 : ∀ a b c e : W, T a b c e = T a b e c := fun a b c e ↦
    (hT_eq a b c e).trans ((quarticDiffusionForm_symm34 Ω κ a.1 b.1 c.1 e.1).trans
      (hT_eq a b e c).symm)
  have hT_bdd : ∀ w₁ w₂ w₃ w₄ : W,
      |T w₁ w₂ w₃ w₄| ≤ (κ_max * M_u ^ 2 / κ_min) * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖ :=
    fun w₁ w₂ w₃ w₄ ↦ (congrArg abs (hT_eq w₁ w₂ w₃ w₄)).le.trans (hbdd w₁ w₂ w₃ w₄)
  exact ⟨T, hT_eq, clm4_quartic_calculus T hsym12 hsym34 hC₄ hT_bdd⟩

private theorem nonlinearDiffusionEnergy_inner_fderiv_of_permeability
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖)
    (u v : W) :
    fderiv ℝ (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v =
      ⟪u, v⟫_ℝ +
        (1 / 2 : ℝ) *
          (quarticDiffusionForm Ω κ u.1 v.1 u.1 u.1 +
            quarticDiffusionForm Ω κ u.1 u.1 u.1 v.1) := by
  refine (exists_quarticCLM_calculus_of_permeability Ω κ hκ W hM_u0 hW_u).elim fun T hT ↦ ?_
  have hT_eq := hT.1
  have hcd_quart := hT.2.1
  have hfd_quart := hT.2.2.1
  let F_quad : W → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let F_quart : W → ℝ := fun w ↦ (1 / 4 : ℝ) * T w w w w
  have hF_split : (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) = F_quad + F_quart :=
    nonlinearDiffusionEnergy_eq_quad_add_quart Ω κ W T hT_eq
  have hcd_quad : ContDiff ℝ 2 F_quad := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hd_quad : HasFDerivAt F_quad (innerSL ℝ u) u :=
    (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext w; simp [smul_eq_mul]
  have hfd_add : fderiv ℝ (F_quad + F_quart) u v =
      (fderiv ℝ F_quad u + fderiv ℝ F_quart u) v := by
    rw [fderiv_add (hcd_quad.differentiable two_ne_zero u)
      (hcd_quart.differentiable two_ne_zero u)]
  calc fderiv ℝ (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v
      = fderiv ℝ (F_quad + F_quart) u v := by rw [hF_split]
    _ = fderiv ℝ F_quad u v + fderiv ℝ F_quart u v := hfd_add
    _ = ⟪u, v⟫_ℝ + (1 / 2 : ℝ) * (T u v u u + T u u u v) := by
        rw [hd_quad.fderiv, innerSL_apply_apply, hfd_quart u v]
    _ = ⟪u, v⟫_ℝ + (1 / 2 : ℝ) * (quarticDiffusionForm Ω κ u.1 v.1 u.1 u.1 +
          quarticDiffusionForm Ω κ u.1 u.1 u.1 v.1) := by
        rw [hT_eq u v u u, hT_eq u u u v]

private theorem nonlinearDiffusionEnergy_inner_secondVariation_of_permeability
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    (∀ u z v : W,
      secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v =
        ⟪z, v⟫_ℝ +
          (1 / 2 : ℝ) *
            (quarticDiffusionForm Ω κ z.1 v.1 u.1 u.1 +
              2 * quarticDiffusionForm Ω κ u.1 v.1 u.1 z.1 +
              2 * quarticDiffusionForm Ω κ u.1 z.1 u.1 v.1 +
              quarticDiffusionForm Ω κ u.1 u.1 z.1 v.1)) ∧
      (∀ u v : W,
        (1 - 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2) * ‖v‖ ^ 2 ≤
          secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v v) ∧
      (∀ u z v : W,
        |secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v| ≤
          (1 + 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2) * ‖v‖ * ‖z‖) := by
  refine (exists_quarticCLM_calculus_of_permeability Ω κ hκ W hM_u0 hW_u).elim fun T hT ↦ ?_
  have hT_eq := hT.1
  have hcd_quart := hT.2.1
  have hsd_quart := hT.2.2.2.1
  have hbd_quart := hT.2.2.2.2
  let F_quad : W → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let F_quart : W → ℝ := fun w ↦ (1 / 4 : ℝ) * T w w w w
  have hF_split : (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) = F_quad + F_quart :=
    nonlinearDiffusionEnergy_eq_quad_add_quart Ω κ W T hT_eq
  have hcd_quad : ContDiff ℝ 2 F_quad := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hd_quad : ∀ u : W, HasFDerivAt F_quad (innerSL ℝ u) u := fun u ↦
    (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext v; simp [smul_eq_mul]
  have hsd_eq : ∀ u z v : W,
      secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v =
        ⟪z, v⟫_ℝ + secondVariation F_quart u z v := fun u z v ↦ by
    rw [hF_split, secondVariation_add hcd_quad hcd_quart u, add_apply, add_apply]
    congr 1
    have hq_eq : fderiv ℝ F_quad = ⇑(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) := by
      ext x y; rw [(hd_quad x).fderiv]
    rw [secondVariation_def, hq_eq, ContinuousLinearMap.fderiv]
    exact innerSL_apply_apply ℝ z v
  refine ⟨fun u z v ↦ ?_, fun u v ↦ ?_, fun u z v ↦ ?_⟩
  · rw [hsd_eq u z v, hsd_quart u z v, hT_eq z v u u, hT_eq u v u z, hT_eq u z u v, hT_eq u u z v]
  · rw [hsd_eq u v v, real_inner_self_eq_norm_sq]
    have hlow := (abs_le.mp (hbd_quart u v v)).1
    linarith only [hlow, show (1 - 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2) * ‖v‖ ^ 2 =
        ‖v‖ ^ 2 - 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2 * ‖v‖ * ‖v‖ by ring]
  · rw [hsd_eq u z v]
    have hdir : |⟪z, v⟫_ℝ| ≤ ‖v‖ * ‖z‖ := (abs_real_inner_le_norm z v).trans_eq (mul_comm _ _)
    have htri := abs_add_le ⟪z, v⟫_ℝ (secondVariation F_quart u z v)
    linarith only [htri, hdir, hbd_quart u z v,
      show (1 + 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2) * ‖v‖ * ‖z‖ =
        ‖v‖ * ‖z‖ + 3 * (κ_max * M_u ^ 2 / κ_min) * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ by ring]

/-- On any subspace `W : Submodule ℝ (WeightedH10 Ω κ)` whose elements satisfy an `L^∞` bound
`|(weightedValueL Ω κ w.1) x| ≤ M_u * ‖w‖`, the quartic diffusion energy
`fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1` is of class `C²`, with exact first Fréchet
variation `v ↦ ∫_Ω κ ((1 / 2) u v |∇u|² + (1 + (1 / 2) u²) ∇u · ∇v)`, exact second Fréchet
variation `z, v ↦ ∫_Ω κ ((1 + (1 / 2) u²) ∇z · ∇v + u v ∇u · ∇z + u z ∇u · ∇v +
(1 / 2) z v |∇u|²)`, and explicit quadratic second-variation bounds. -/
private theorem nonlinearDiffusionEnergy_on_calculus_of_permeability
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    ContDiff ℝ 2 (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) ∧
      (∀ u v : W,
        fderiv ℝ (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v =
          weightedDirichletForm Ω κ u.1.toW1p0 v.1.toW1p0 +
            (1 / 2 : ℝ) *
              (quarticDiffusionForm Ω κ u.1 v.1 u.1 u.1 +
                quarticDiffusionForm Ω κ u.1 u.1 u.1 v.1)) ∧
      (∀ u z v : W,
        secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v =
          weightedDirichletForm Ω κ z.1.toW1p0 v.1.toW1p0 +
            (1 / 2 : ℝ) *
              (quarticDiffusionForm Ω κ z.1 v.1 u.1 u.1 +
                2 * quarticDiffusionForm Ω κ u.1 v.1 u.1 z.1 +
                2 * quarticDiffusionForm Ω κ u.1 z.1 u.1 v.1 +
                quarticDiffusionForm Ω κ u.1 u.1 z.1 v.1)) ∧
      ∃ C_nl : ℝ, 0 ≤ C_nl ∧
        (∀ u v : W,
          (1 - C_nl * ‖u‖ ^ 2) * ‖v‖ ^ 2 ≤
            secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v v) ∧
        (∀ u z v : W,
          |secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v| ≤
            (1 + C_nl * ‖u‖ ^ 2) * ‖v‖ * ‖z‖) := by
  have hsd :=
    nonlinearDiffusionEnergy_inner_secondVariation_of_permeability Ω κ hκ W hM_u0 hW_u
  refine ⟨nonlinearDiffusionEnergy_contDiff_of_permeability Ω κ hκ W hM_u0 hW_u,
    fun u v ↦ ?_, fun u z v ↦ ?_, 3 * (κ_max * M_u ^ 2 / κ_min),
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hκ.max_nonneg (sq_nonneg M_u)) hκ.min_nonneg),
    hsd.2.1, hsd.2.2⟩
  · exact (nonlinearDiffusionEnergy_inner_fderiv_of_permeability Ω κ hκ W hM_u0 hW_u u v).trans
      (congrArg (· + _) (submodule_weightedH10_inner_eq Ω κ W u v))
  · exact (hsd.1 u z v).trans (congrArg (· + _) (submodule_weightedH10_inner_eq Ω κ W z v))

/-- On any subspace `W : Submodule ℝ (WeightedH10 Ω κ)` whose elements satisfy an `L^∞` bound
`|(weightedValueL Ω κ w.1) x| ≤ M_u * ‖w‖`, the quartic diffusion energy
`fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1` is of class `C²`, with exact first Fréchet
variation `v ↦ ∫_Ω κ ((1 / 2) u v |∇u|² + (1 + (1 / 2) u²) ∇u · ∇v)`, exact second Fréchet
variation `z, v ↦ ∫_Ω κ ((1 + (1 / 2) u²) ∇z · ∇v + u v ∇u · ∇z + u z ∇u · ∇v +
(1 / 2) z v |∇u|²)`, and explicit quadratic second-variation bounds. -/
theorem nonlinearDiffusionEnergy_on_calculus
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖) :
    ContDiff ℝ 2 (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) ∧
      (∀ u v : W,
        fderiv ℝ (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v =
          weightedDirichletForm Ω κ u.1.toW1p0 v.1.toW1p0 +
            (1 / 2 : ℝ) *
              (quarticDiffusionForm Ω κ u.1 v.1 u.1 u.1 +
                quarticDiffusionForm Ω κ u.1 u.1 u.1 v.1)) ∧
      (∀ u z v : W,
        secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v =
          weightedDirichletForm Ω κ z.1.toW1p0 v.1.toW1p0 +
            (1 / 2 : ℝ) *
              (quarticDiffusionForm Ω κ z.1 v.1 u.1 u.1 +
                2 * quarticDiffusionForm Ω κ u.1 v.1 u.1 z.1 +
                2 * quarticDiffusionForm Ω κ u.1 z.1 u.1 v.1 +
                quarticDiffusionForm Ω κ u.1 u.1 z.1 v.1)) ∧
      ∃ C_nl : ℝ, 0 ≤ C_nl ∧
        (∀ u v : W,
          (1 - C_nl * ‖u‖ ^ 2) * ‖v‖ ^ 2 ≤
            secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u v v) ∧
        (∀ u z v : W,
          |secondVariation (fun w : W ↦ nonlinearDiffusionEnergy Ω κ w.1) u z v| ≤
            (1 + C_nl * ‖u‖ ^ 2) * ‖v‖ * ‖z‖) :=
  ‹IsUniformlyEllipticOn Ω κ›.exists_permeability_bounds.elim fun _ h1 ↦
    h1.elim fun _ hκ ↦
      nonlinearDiffusionEnergy_on_calculus_of_permeability Ω κ hκ W hM_u0 hW_u

end NonlinearDiffusion

/-! ### 3. Smooth Ball-Cutoff Regularization of the Nonlinear Diffusion Energy -/

section RegularizedNonlinearDiffusion

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (d + 1))))
  (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
  [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ]

/-- Smooth ball-cutoff regularization of `nonlinearDiffusionEnergy` with radius `R`:
equals `(1 / 2) ‖u‖² + (1 / 4) * cutoffQuintic (R²) (4 R²) (‖u‖²) * ∫_Ω κ u² |∇u|²`. -/
def regularizedNonlinearDiffusionEnergy (R : ℝ) (u : WeightedH10 Ω κ) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 +
    (1 / 4 : ℝ) * cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖u‖ ^ 2) *
      quarticDiffusionForm Ω κ u u u u

/-- Definitional formula for `regularizedNonlinearDiffusionEnergy`. -/
theorem regularizedNonlinearDiffusionEnergy_def (R : ℝ) (u : WeightedH10 Ω κ) :
    regularizedNonlinearDiffusionEnergy Ω κ R u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        (1 / 4 : ℝ) * cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖u‖ ^ 2) *
          quarticDiffusionForm Ω κ u u u u := by
  unfold regularizedNonlinearDiffusionEnergy
  rfl

/-- Inside the ball `{‖u‖ ≤ R}` (`0 < R`), `regularizedNonlinearDiffusionEnergy Ω κ R u`
coincides with the unregularized `nonlinearDiffusionEnergy Ω κ u`. -/
theorem regularizedNonlinearDiffusionEnergy_eq_of_norm_le
    {R : ℝ} (hR : 0 < R) {u : WeightedH10 Ω κ} (hu : ‖u‖ ≤ R) :
    regularizedNonlinearDiffusionEnergy Ω κ R u = nonlinearDiffusionEnergy Ω κ u := by
  have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
  rw [regularizedNonlinearDiffusionEnergy_def, cutoffQuintic_of_le_left hsq, mul_one,
    nonlinearDiffusionEnergy]

/-- At the origin `0 : W`, the regularized nonlinear diffusion energy has vanishing Fréchet
derivative on any `L^∞`-bounded subspace `W`. -/
theorem hasFDerivAt_regularizedNonlinearDiffusionEnergy_zero
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖)
    (R : ℝ) :
    HasFDerivAt (fun w : W ↦ regularizedNonlinearDiffusionEnergy Ω κ R w.1)
      (0 : W →L[ℝ] ℝ) (0 : W) := by
  obtain ⟨_, _, hbdd⟩ := exists_quarticDiffusionCLM_of_permeability Ω κ hκ W hM_u0 hW_u
  let C₄ : ℝ := κ_max * M_u ^ 2 / κ_min
  have hC₄ : 0 ≤ C₄ := div_nonneg (mul_nonneg hκ.max_nonneg (sq_nonneg M_u)) hκ.min_nonneg
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := 1 / 2 + (1 / 4) * C₄
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : W) (lt_min one_pos (div_pos hε hK))] with h hh
  have hhh : ‖h‖ < min (1 : ℝ) (ε / K) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : ‖h‖ ≤ 1 := (hhh.trans_le (min_le_left _ _)).le
  have hhε : ‖h‖ ≤ ε / K := (hhh.trans_le (min_le_right _ _)).le
  have hF0 : regularizedNonlinearDiffusionEnergy Ω κ R (0 : W).1 = 0 := by
    have hq0 : quarticDiffusionForm Ω κ (0 : W).1 (0 : W).1 (0 : W).1 (0 : W).1 = 0 :=
      abs_nonpos_iff.mp (by simpa only [norm_zero, mul_zero] using hbdd 0 0 0 0)
    rw [regularizedNonlinearDiffusionEnergy_def, hq0, ZeroMemClass.coe_zero, norm_zero]
    norm_num
  have hcut : |cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖h‖ ^ 2)| ≤ 1 := by
    have hm := cutoffQuintic_mem_Icc (R ^ 2) (4 * R ^ 2) (‖h‖ ^ 2)
    rw [abs_of_nonneg hm.1]
    exact hm.2
  have hq := hbdd h h h h
  have hnorm_eq : ‖h.1‖ = ‖h‖ := Submodule.norm_coe h
  rw [zero_add, hF0, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs]
  calc |regularizedNonlinearDiffusionEnergy Ω κ R h.1|
      ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 +
          (1 / 4 : ℝ) * |cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖h‖ ^ 2)| *
            |quarticDiffusionForm Ω κ h.1 h.1 h.1 h.1| := by
        rw [regularizedNonlinearDiffusionEnergy_def, hnorm_eq]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 + (1 / 4 : ℝ) * 1 * (C₄ * ‖h‖ ^ 4) := by
        gcongr
        exact hq.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * (‖h‖ * ‖h‖) + (1 / 4 : ℝ) * C₄ * (‖h‖ * ‖h‖) := by
        have h4 : ‖h‖ ^ 4 ≤ ‖h‖ * ‖h‖ := by
          have hsq : ‖h‖ ^ 2 ≤ 1 :=
            (pow_le_pow_left₀ (norm_nonneg h) hh1 2).trans_eq (one_pow 2)
          calc ‖h‖ ^ 4 = (‖h‖ * ‖h‖) * ‖h‖ ^ 2 := by ring
            _ ≤ (‖h‖ * ‖h‖) * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ‖h‖ * ‖h‖ := mul_one _
        have hstep2 : (1 / 4 : ℝ) * 1 * (C₄ * ‖h‖ ^ 4) ≤ (1 / 4 : ℝ) * C₄ * (‖h‖ * ‖h‖) := by
          rw [mul_one, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC₄) (by norm_num)
        linarith only [hstep2, sq ‖h‖]
    _ = K * ‖h‖ * ‖h‖ := by dsimp only [K]; ring
    _ ≤ ε * ‖h‖ := by
        have hK_le : K * ‖h‖ ≤ ε := (mul_comm K ‖h‖).trans_le ((le_div_iff₀ hK).mp hhε)
        exact mul_le_mul_of_nonneg_right hK_le (norm_nonneg h)

private lemma cutoff_clm4_secondVariation_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W]
    (T : W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hsym12 : ∀ a b c e : W, T a b c e = T b a c e)
    (hsym34 : ∀ a b c e : W, T a b c e = T a b e c)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hT_bdd : ∀ w₁ w₂ w₃ w₄ : W, |T w₁ w₂ w₃ w₄| ≤ C₄ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 (fun w : W ↦ cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖w‖ ^ 2) * T w w w w) ∧
      ∀ u z v : W,
        |(1 / 4 : ℝ) *
          secondVariation
            (fun w : W ↦ cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖w‖ ^ 2) * T w w w w) u z v| ≤
          512 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by
  let ψ : ℝ → ℝ := cutoffQuintic (R ^ 2) (4 * R ^ 2)
  have hab : R ^ 2 < 4 * R ^ 2 := by nlinarith [sq_pos_of_pos hR]
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_cutoffQuintic hab
  let η : W → ℝ := fun w ↦ ψ (‖w‖ ^ 2)
  let Q : W → ℝ := fun w ↦ T w w w w
  let P : W → ℝ := fun w ↦ η w * Q w
  have hcd_η : ContDiff ℝ 2 η := hψ_cd.comp (contDiff_norm_sq ℝ)
  have hcd_Q : ContDiff ℝ 2 Q := contDiff_clm4_diag T
  have hcd_P : ContDiff ℝ 2 P := hcd_η.mul hcd_Q
  have hd_η : ∀ u : W, HasFDerivAt η ((2 * deriv ψ (‖u‖ ^ 2)) • innerSL ℝ u) u := fun u ↦ by
    have hψ' : HasDerivAt ψ (deriv ψ (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
      (hψ_cd.differentiable two_ne_zero (‖u‖ ^ 2)).hasDerivAt
    have hn := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    refine (hψ'.comp_hasFDerivAt u hn).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hfd_Q : ∀ u v : W, fderiv ℝ Q u v = 2 * T u v u u + 2 * T u u u v :=
    fun u v ↦ fderiv_clm4_diag_apply T hsym12 hsym34 u v
  have hsd_η : ∀ u z v : W,
      fderiv ℝ (fun x : W ↦ 2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ) u z =
        4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ := fun u z v ↦ by
    have hψ'' :
        HasDerivAt (fun t ↦ 2 * deriv ψ t) (2 * iteratedDeriv 2 ψ (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
      (hasDerivAt_deriv_cutoffQuintic_iteratedDeriv hab (‖u‖ ^ 2)).const_mul (2 : ℝ)
    have hleft := hψ''.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    have hright : HasFDerivAt (fun x : W ↦ ⟪x, v⟫_ℝ) ((innerSL ℝ).flip v) u :=
      ((innerSL ℝ).flip v).hasFDerivAt
    have hfun_eq : (fun x : W ↦ 2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ) =
        ((fun t ↦ 2 * deriv ψ t) ∘ fun x : W ↦ ‖x‖ ^ 2) * (fun x : W ↦ ⟪x, v⟫_ℝ) := rfl
    rw [hfun_eq, (hleft.mul hright).fderiv]
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v z, real_inner_comm v u]
    ring
  have hsd_P : ∀ u z v : W,
      secondVariation P u z v =
        (4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ) * Q u +
        (2 * deriv ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ) * (2 * T u v u u + 2 * T u u u v) +
        (2 * deriv ψ (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) * (2 * T u z u u + 2 * T u u u z) +
        η u * (2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v) := fun u z v ↦ by
    have hdiff_P := ((hcd_P.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) u
    have heval : fderiv ℝ (fun x : W ↦ fderiv ℝ P x v) u z = secondVariation P u z v := by
      rw [secondVariation_def]
      exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u
        hdiff_P.hasFDerivAt).fderiv z
    have hfun_v : (fun x : W ↦ fderiv ℝ P x v) = fun x : W ↦
        η x * (2 * T x v x x + 2 * T x x x v) +
          Q x * (2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ) := by
      ext x
      have hp := (hcd_η.differentiable two_ne_zero x).hasFDerivAt.mul
        (hcd_Q.differentiable two_ne_zero x).hasFDerivAt
      change fderiv ℝ (η * Q) x v = _
      rw [hp.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hfd_Q x v, (hd_η x).fderiv]
      simp [smul_eq_mul]
    have hdiff_dQ : DifferentiableAt ℝ (fun x : W ↦ 2 * T x v x x + 2 * T x x x v) u :=
      differentiableAt_clm4_firstVar T u v
    have hdiff_dη : DifferentiableAt ℝ (fun x : W ↦ 2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ) u :=
      (((hasDerivAt_deriv_cutoffQuintic_iteratedDeriv hab (‖u‖ ^ 2)).differentiableAt.comp u
        (hasStrictFDerivAt_norm_sq u).differentiableAt).const_mul (2 : ℝ)).mul
        ((innerSL ℝ).flip v).differentiableAt
    have hprod1 := (hd_η u).mul hdiff_dQ.hasFDerivAt
    have hprod2 := (hcd_Q.differentiable two_ne_zero u).hasFDerivAt.mul hdiff_dη.hasFDerivAt
    have hfun_sum : (fun x : W ↦ η x * (2 * T x v x x + 2 * T x x x v) +
          Q x * (2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ)) =
        (η * fun x : W ↦ 2 * T x v x x + 2 * T x x x v) +
          (Q * fun x : W ↦ 2 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ) := rfl
    rw [← heval, hfun_v, hfun_sum, (hprod1.add hprod2).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hfd_Q u z, fderiv_clm4_firstVar_apply T hsym12 hsym34 u z v, hsd_η u z v]
    ring
  refine ⟨hcd_P, fun u z v ↦ ?_⟩
  change |(1 / 4 : ℝ) * secondVariation P u z v| ≤ 512 * C₄ * R ^ 2 * ‖v‖ * ‖z‖
  by_cases hu_big : 4 * R ^ 2 ≤ ‖u‖ ^ 2
  · have hη0 : η u = 0 := cutoffQuintic_of_le_right hab hu_big
    have hd0 : deriv ψ (‖u‖ ^ 2) = 0 := deriv_cutoffQuintic_of_le_right hab hu_big
    have hdd0 : iteratedDeriv 2 ψ (‖u‖ ^ 2) = 0 :=
      iteratedDeriv_two_cutoffQuintic_of_le_right hab hu_big
    rw [hsd_P u z v, hη0, hd0, hdd0]
    simp only [mul_zero, zero_mul, add_zero, abs_zero]
    positivity
  · have hu_sq : ‖u‖ ^ 2 ≤ 4 * R ^ 2 := (not_le.mp hu_big).le
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have hu4 : ‖u‖ ^ 4 ≤ 16 * R ^ 4 := by
      calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
        _ ≤ (4 * R ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hu_sq 2
        _ = 16 * R ^ 4 := by ring
    have hu6 : ‖u‖ ^ 6 ≤ 64 * R ^ 6 := by
      calc ‖u‖ ^ 6 = ‖u‖ ^ 2 * ‖u‖ ^ 4 := by ring
        _ ≤ (4 * R ^ 2) * (16 * R ^ 4) := mul_le_mul hu_sq hu4 (by positivity) (by positivity)
        _ = 64 * R ^ 6 := by ring
    have hdiff_eq : 4 * R ^ 2 - R ^ 2 = 3 * R ^ 2 := by ring
    have hη_le : |η u| ≤ 1 := by
      have hm := cutoffQuintic_mem_Icc (R ^ 2) (4 * R ^ 2) (‖u‖ ^ 2)
      rw [abs_of_nonneg hm.1]; exact hm.2
    have hd_le : |deriv ψ (‖u‖ ^ 2)| ≤ 2 / (3 * R ^ 2) := by
      simpa [hdiff_eq] using abs_deriv_cutoffQuintic_le (t := ‖u‖ ^ 2) hab
    have hdd_le : |iteratedDeriv 2 ψ (‖u‖ ^ 2)| ≤ 20 / (3 * R ^ 4) := by
      have h1 := abs_iteratedDeriv_two_cutoffQuintic_le (t := ‖u‖ ^ 2) hab
      refine h1.trans_eq ?_
      field_simp [hR.ne']
      ring
    have hQ_bd : |Q u| ≤ C₄ * ‖u‖ ^ 4 := (hT_bdd u u u u).trans_eq (by ring)
    have hDQ_bd : ∀ w : W, |2 * T u w u u + 2 * T u u u w| ≤ 4 * C₄ * ‖u‖ ^ 3 * ‖w‖ := fun w ↦ by
      have h1 : |T u w u u| ≤ C₄ * ‖u‖ ^ 3 * ‖w‖ := (hT_bdd u w u u).trans_eq (by ring)
      have h2 : |T u u u w| ≤ C₄ * ‖u‖ ^ 3 * ‖w‖ := (hT_bdd u u u w).trans_eq (by ring)
      have ht := abs_add_le (2 * T u w u u) (2 * T u u u w)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
      linarith only [ht, h1, h2]
    have hHQ_bd : |2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v| ≤
        12 * C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := by
      have ha : |T z v u u| ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := (hT_bdd z v u u).trans_eq (by ring)
      have hb : |T u v u z| ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := (hT_bdd u v u z).trans_eq (by ring)
      have hc : |T u z u v| ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := (hT_bdd u z u v).trans_eq (by ring)
      have he : |T u u z v| ≤ C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := (hT_bdd u u z v).trans_eq (by ring)
      have ht1 := abs_add_le (2 * T z v u u + 4 * T u v u z + 4 * T u z u v) (2 * T u u z v)
      have ht2 := abs_add_le (2 * T z v u u + 4 * T u v u z) (4 * T u z u v)
      have ht3 := abs_add_le (2 * T z v u u) (4 * T u v u z)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht1 ht3
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at ht2 ht3
      linarith only [ht1, ht2, ht3, ha, hb, hc, he]
    have hT1 : |(4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
        2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ) * Q u| ≤ 1728 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by
      have hcs1 : |⟪u, z⟫_ℝ| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
      have hcs2 : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have hcs3 : |⟪z, v⟫_ℝ| ≤ ‖v‖ * ‖z‖ := (abs_real_inner_le_norm z v).trans_eq (mul_comm _ _)
      have hA : |4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ| ≤
          (80 / (3 * R ^ 4)) * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        calc 4 * |iteratedDeriv 2 ψ (‖u‖ ^ 2)| * |⟪u, z⟫_ℝ| * |⟪u, v⟫_ℝ|
            ≤ 4 * (20 / (3 * R ^ 4)) * (‖u‖ * ‖z‖) * (‖u‖ * ‖v‖) := by gcongr
          _ = (80 / (3 * R ^ 4)) * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ := by ring
      have hB : |2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ| ≤ (4 / (3 * R ^ 2)) * ‖v‖ * ‖z‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |deriv ψ (‖u‖ ^ 2)| * |⟪z, v⟫_ℝ|
            ≤ 2 * (2 / (3 * R ^ 2)) * (‖v‖ * ‖z‖) := by gcongr
          _ = (4 / (3 * R ^ 2)) * ‖v‖ * ‖z‖ := by ring
      have hsum : |4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ| ≤
          ((80 / (3 * R ^ 4)) * ‖u‖ ^ 2 + 4 / (3 * R ^ 2)) * ‖v‖ * ‖z‖ := by
        have ht := abs_add_le (4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ)
          (2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ)
        linarith only [ht, hA, hB, show ((80 / (3 * R ^ 4)) * ‖u‖ ^ 2 + 4 / (3 * R ^ 2)) *
            ‖v‖ * ‖z‖ = (80 / (3 * R ^ 4)) * ‖u‖ ^ 2 * ‖v‖ * ‖z‖ +
            (4 / (3 * R ^ 2)) * ‖v‖ * ‖z‖ by ring]
      rw [abs_mul]
      calc |4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
            2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ| * |Q u|
          ≤ (((80 / (3 * R ^ 4)) * ‖u‖ ^ 2 + 4 / (3 * R ^ 2)) * ‖v‖ * ‖z‖) *
              (C₄ * ‖u‖ ^ 4) := mul_le_mul hsum hQ_bd (abs_nonneg _) (by positivity)
        _ = ((80 / (3 * R ^ 4)) * ‖u‖ ^ 6 + (4 / (3 * R ^ 2)) * ‖u‖ ^ 4) *
              (C₄ * ‖v‖ * ‖z‖) := by ring
        _ ≤ ((80 / (3 * R ^ 4)) * (64 * R ^ 6) + (4 / (3 * R ^ 2)) * (16 * R ^ 4)) *
              (C₄ * ‖v‖ * ‖z‖) := by gcongr
        _ = 1728 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by field_simp [hR.ne']; ring
    have hT23 : ∀ a b : W,
        |(2 * deriv ψ (‖u‖ ^ 2) * ⟪u, a⟫_ℝ) * (2 * T u b u u + 2 * T u u u b)| ≤
          (256 / 3) * C₄ * R ^ 2 * ‖a‖ * ‖b‖ := fun a b ↦ by
      have hcs : |⟪u, a⟫_ℝ| ≤ ‖u‖ * ‖a‖ := abs_real_inner_le_norm u a
      have hstep1 : |2 * deriv ψ (‖u‖ ^ 2) * ⟪u, a⟫_ℝ| ≤ (4 / (3 * R ^ 2)) * ‖u‖ * ‖a‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |deriv ψ (‖u‖ ^ 2)| * |⟪u, a⟫_ℝ|
            ≤ 2 * (2 / (3 * R ^ 2)) * (‖u‖ * ‖a‖) := by gcongr
          _ = (4 / (3 * R ^ 2)) * ‖u‖ * ‖a‖ := by ring
      rw [abs_mul]
      calc |2 * deriv ψ (‖u‖ ^ 2) * ⟪u, a⟫_ℝ| * |2 * T u b u u + 2 * T u u u b|
          ≤ ((4 / (3 * R ^ 2)) * ‖u‖ * ‖a‖) * (4 * C₄ * ‖u‖ ^ 3 * ‖b‖) :=
            mul_le_mul hstep1 (hDQ_bd b) (abs_nonneg _) (by positivity)
        _ = (16 / (3 * R ^ 2)) * ‖u‖ ^ 4 * (C₄ * ‖a‖ * ‖b‖) := by ring
        _ ≤ (16 / (3 * R ^ 2)) * (16 * R ^ 4) * (C₄ * ‖a‖ * ‖b‖) := by gcongr
        _ = (256 / 3) * C₄ * R ^ 2 * ‖a‖ * ‖b‖ := by field_simp [hR.ne']; ring
    have hT4 : |η u * (2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v)| ≤
        48 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by
      rw [abs_mul]
      calc |η u| * |2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v|
          ≤ 1 * (12 * C₄ * ‖u‖ ^ 2 * ‖v‖ * ‖z‖) := mul_le_mul hη_le hHQ_bd (abs_nonneg _)
              zero_le_one
        _ = 12 * ‖u‖ ^ 2 * (C₄ * ‖v‖ * ‖z‖) := by ring
        _ ≤ 12 * (4 * R ^ 2) * (C₄ * ‖v‖ * ‖z‖) := by gcongr
        _ = 48 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by ring
    have h2 : |(2 * deriv ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ) * (2 * T u v u u + 2 * T u u u v)| ≤
        (256 / 3) * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := (hT23 z v).trans_eq (by ring)
    have h3 := hT23 v z
    have hsumP : |secondVariation P u z v| ≤
        (5184 / 3 + 512 / 3 + 48) * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by
      rw [hsd_P u z v]
      have ha1 := abs_add_le ((4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ) * Q u +
        (2 * deriv ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ) * (2 * T u v u u + 2 * T u u u v) +
        (2 * deriv ψ (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) * (2 * T u z u u + 2 * T u u u z))
        (η u * (2 * T z v u u + 4 * T u v u z + 4 * T u z u v + 2 * T u u z v))
      have ha2 := abs_add_le ((4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ) * Q u +
        (2 * deriv ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ) * (2 * T u v u u + 2 * T u u u v))
        ((2 * deriv ψ (‖u‖ ^ 2) * ⟪u, v⟫_ℝ) * (2 * T u z u u + 2 * T u u u z))
      have ha3 := abs_add_le ((4 * iteratedDeriv 2 ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ * ⟪u, v⟫_ℝ +
          2 * deriv ψ (‖u‖ ^ 2) * ⟪z, v⟫_ℝ) * Q u)
        ((2 * deriv ψ (‖u‖ ^ 2) * ⟪u, z⟫_ℝ) * (2 * T u v u u + 2 * T u u u v))
      linarith only [ha1, ha2, ha3, hT1, h2, h3, hT4,
        show (5184 / 3 + 512 / 3 + 48) * C₄ * R ^ 2 * ‖v‖ * ‖z‖ =
          1728 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ + (256 / 3) * C₄ * R ^ 2 * ‖v‖ * ‖z‖ +
            (256 / 3) * C₄ * R ^ 2 * ‖v‖ * ‖z‖ + 48 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ by ring]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hnn : 0 ≤ C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by positivity
    have h512 : (1 / 4 : ℝ) * ((5184 / 3 + 512 / 3 + 48) * C₄ * R ^ 2 * ‖v‖ * ‖z‖) ≤
        512 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ := by
      have hc : (1 / 4 : ℝ) * (5184 / 3 + 512 / 3 + 48) ≤ 512 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc hnn
      linarith only [hm, show (1 / 4 : ℝ) * ((5184 / 3 + 512 / 3 + 48) * C₄ * R ^ 2 * ‖v‖ * ‖z‖) =
          (1 / 4 : ℝ) * (5184 / 3 + 512 / 3 + 48) * (C₄ * R ^ 2 * ‖v‖ * ‖z‖) by ring,
        show 512 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ = 512 * (C₄ * R ^ 2 * ‖v‖ * ‖z‖) by ring]
    exact (mul_le_mul_of_nonneg_left hsumP (by norm_num)).trans h512

/-- Global `IsDiffusionPotential` property of `regularizedNonlinearDiffusionEnergy Ω κ R` on any
`L^∞`-bounded subspace `W : Submodule ℝ (WeightedH10 Ω κ)` when `0 < R` satisfies
`1 - 512 * C₄ * R² > 0` (`C₄ = κ_max * M_u² / κ_min`). -/
theorem isDiffusionPotential_regularizedNonlinearDiffusionEnergy
    {κ_min κ_max : ℝ} (hκ : IsPermeabilityField Ω κ κ_min κ_max)
    (W : Submodule ℝ (WeightedH10 Ω κ))
    {M_u : ℝ} (hM_u0 : 0 ≤ M_u)
    (hW_u : ∀ w : W, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |(weightedValueL Ω κ w.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x| ≤ M_u * ‖w‖)
    {R : ℝ} (hR : 0 < R)
    (hR_small : 0 < 1 - 512 * (κ_max * M_u ^ 2 / κ_min) * R ^ 2) :
    IsDiffusionPotential (fun w : W ↦ regularizedNonlinearDiffusionEnergy Ω κ R w.1)
      (fun _ : W ↦ 1 - 512 * (κ_max * M_u ^ 2 / κ_min) * R ^ 2)
      (fun _ : W ↦ 1 + 512 * (κ_max * M_u ^ 2 / κ_min) * R ^ 2) := by
  let C₄ : ℝ := κ_max * M_u ^ 2 / κ_min
  have hC₄ : 0 ≤ C₄ := div_nonneg (mul_nonneg hκ.max_nonneg (sq_nonneg M_u)) hκ.min_nonneg
  obtain ⟨T, hT_eq, hbdd⟩ := exists_quarticDiffusionCLM_of_permeability Ω κ hκ W hM_u0 hW_u
  have hsym12 : ∀ a b c e : W, T a b c e = T b a c e := fun a b c e ↦
    (hT_eq a b c e).trans ((quarticDiffusionForm_symm12 Ω κ a.1 b.1 c.1 e.1).trans
      (hT_eq b a c e).symm)
  have hsym34 : ∀ a b c e : W, T a b c e = T a b e c := fun a b c e ↦
    (hT_eq a b c e).trans ((quarticDiffusionForm_symm34 Ω κ a.1 b.1 c.1 e.1).trans
      (hT_eq a b e c).symm)
  have hT_bdd : ∀ w₁ w₂ w₃ w₄ : W,
      |T w₁ w₂ w₃ w₄| ≤ C₄ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ * ‖w₄‖ := fun w₁ w₂ w₃ w₄ ↦ by
    rw [hT_eq]; exact hbdd w₁ w₂ w₃ w₄
  obtain ⟨hcd_P, hsd_bound⟩ := cutoff_clm4_secondVariation_bound T hsym12 hsym34 hC₄ hT_bdd hR
  let P : W → ℝ := fun w ↦ cutoffQuintic (R ^ 2) (4 * R ^ 2) (‖w‖ ^ 2) * T w w w w
  let F_quad : W → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  have hF_split :
      (fun w : W ↦ regularizedNonlinearDiffusionEnergy Ω κ R w.1) =
        F_quad + fun w : W ↦ (1 / 4 : ℝ) * P w := by
    ext w
    rw [Pi.add_apply]
    dsimp only [F_quad, P]
    rw [regularizedNonlinearDiffusionEnergy_def, Submodule.norm_coe, hT_eq, mul_assoc]
  have hcd_quad : ContDiff ℝ 2 F_quad := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hcd_P_scaled : ContDiff ℝ 2 (fun w : W ↦ (1 / 4 : ℝ) * P w) := contDiff_const.mul hcd_P
  have hd_quad : ∀ u : W, HasFDerivAt F_quad (innerSL ℝ u) u := fun u ↦
    (((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext v; simp [smul_eq_mul]
  have hsd_eq : ∀ u z v : W,
      secondVariation (fun w : W ↦ regularizedNonlinearDiffusionEnergy Ω κ R w.1) u z v =
        ⟪z, v⟫_ℝ + (1 / 4 : ℝ) * secondVariation P u z v := fun u z v ↦ by
    rw [hF_split, secondVariation_add hcd_quad hcd_P_scaled u, add_apply, add_apply,
      secondVariation_const_mul (1 / 4 : ℝ) P u, smul_apply, smul_apply, smul_eq_mul]
    congr 1
    have hq_eq : fderiv ℝ F_quad = ⇑(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) := by
      ext x y; rw [(hd_quad x).fderiv]
    rw [secondVariation_def, hq_eq, ContinuousLinearMap.fderiv]
    exact innerSL_apply_apply ℝ z v
  refine ⟨hF_split.symm ▸ hcd_quad.add hcd_P_scaled,
    fun _ ↦ hR_small.le,
    fun _ ↦ by have hmax := hκ.max_nonneg; have hmin := hκ.min_nonneg; positivity,
    ?_, ?_⟩
  · intro u v
    rw [hsd_eq u v v, real_inner_self_eq_norm_sq]
    have hbd : |(1 / 4 : ℝ) * secondVariation P u v v| ≤ 512 * C₄ * R ^ 2 * ‖v‖ * ‖v‖ :=
      hsd_bound u v v
    have hlow := (abs_le.mp hbd).1
    linarith only [hlow,
      show (1 - 512 * (κ_max * M_u ^ 2 / κ_min) * R ^ 2) * ‖v‖ ^ 2 =
        ‖v‖ ^ 2 - 512 * C₄ * R ^ 2 * ‖v‖ * ‖v‖ by dsimp only [C₄]; ring]
  · intro u z v
    rw [hsd_eq u z v]
    have hbd : |(1 / 4 : ℝ) * secondVariation P u z v| ≤ 512 * C₄ * R ^ 2 * ‖v‖ * ‖z‖ :=
      hsd_bound u z v
    have hdir : |⟪z, v⟫_ℝ| ≤ ‖v‖ * ‖z‖ := (abs_real_inner_le_norm z v).trans_eq (mul_comm _ _)
    exact (abs_add_le _ _).trans ((add_le_add hdir hbd).trans_eq (by dsimp only [C₄]; ring))

end RegularizedNonlinearDiffusion

end Papers.arxiv_2110_13248
