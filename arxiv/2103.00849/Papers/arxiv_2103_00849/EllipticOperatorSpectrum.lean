module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gergelits, Bjørn Fredrik Nielsen,
   Zdeněk Strakoš, "Numerical approximation of the spectrum of self-adjoint continuously
   invertible operators", arXiv:2103.00849, https://arxiv.org/abs/2103.00849. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Spectrum of Preconditioned Self-Adjoint Elliptic Operators

This module formalizes the infinite-dimensional elliptic operator theory from Sections 1, 2,
and 3 of Tomáš Gergelits, Bjørn Fredrik Nielsen, and Zdeněk Strakoš, *Numerical approximation
of the spectrum of self-adjoint continuously invertible operators* (`arXiv:2103.00849v1`),
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_00849

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-- The ambient two-dimensional Euclidean domain space $\mathbb{R}^2$. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The canonical homogeneous Dirichlet Sobolev space $H_0^1(\Omega) = W_0^{1,2}(\Omega)$. -/
abbrev H01 (Ω : Opens Euclid2) : Type := TauCeti.W1p0 volume Ω 2

/-- A scalar coefficient function $k : \mathbb{R}^2 \to \mathbb{R}$ is uniformly positive on a set
$S \subseteq \mathbb{R}^2$ if there exists a constant $c > 0$ such that $c \le k(x)$ for all
$x \in S$. -/
def IsUniformlyPositiveOn (k : Euclid2 → ℝ) (S : Set Euclid2) : Prop :=
  ∃ c > 0, ∀ x ∈ S, c ≤ k x

theorem isUniformlyPositiveOn_def (k : Euclid2 → ℝ) (S : Set Euclid2) :
    IsUniformlyPositiveOn k S = (∃ c > 0, ∀ x ∈ S, c ≤ k x) := by rfl

@[simp]
theorem isUniformlyPositiveOn_iff (k : Euclid2 → ℝ) (S : Set Euclid2) :
    IsUniformlyPositiveOn k S ↔ ∃ c > 0, ∀ x ∈ S, c ≤ k x := by rfl

/-- The weak elliptic bilinear pairing
$\langle \mathcal{A}_k u, v \rangle = \int_\Omega k(x) \nabla u(x) \cdot \nabla v(x)\,dx$
for $u, v \in H_0^1(\Omega)$. -/
def scalarEllipticPairing (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u v : H01 Ω) : ℝ :=
  ∫ x in (Ω : Set Euclid2), k x *
    ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ

theorem scalarEllipticPairing_def (Ω : Opens Euclid2) (k : Euclid2 → ℝ) :
    scalarEllipticPairing Ω k = fun (u v : H01 Ω) ↦
      ∫ x in (Ω : Set Euclid2), k x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := by rfl

@[simp]
theorem scalarEllipticPairing_apply (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u v : H01 Ω) :
    scalarEllipticPairing Ω k u v =
      ∫ x in (Ω : Set Euclid2), k x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := by rfl

theorem scalarEllipticPairing_comm (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u v : H01 Ω) :
    scalarEllipticPairing Ω k u v = scalarEllipticPairing Ω k v u := by
  simp only [scalarEllipticPairing_apply, real_inner_comm]

theorem scalarEllipticPairing_self_eq (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u : H01 Ω) :
    scalarEllipticPairing Ω k u u =
      ∫ x in (Ω : Set Euclid2),
        k x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  simp only [scalarEllipticPairing_apply, real_inner_self_eq_norm_sq]

private theorem integrable_norm_gradient_mul (Ω : Opens Euclid2) (u v : H01 Ω) :
    Integrable (fun x ↦
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖)
      (volume.restrict (Ω : Set Euclid2)) := by
  let μ := volume.restrict (Ω : Set Euclid2)
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)
  let fu : Lp ℝ 2 μ := (Lp.memLp gu).norm.toLp (fun x ↦ ‖gu x‖)
  let fv : Lp ℝ 2 μ := (Lp.memLp gv).norm.toLp (fun x ↦ ‖gv x‖)
  refine (L2.integrable_inner (𝕜 := ℝ) fu fv).congr ?_
  filter_upwards [(Lp.memLp gu).norm.coeFn_toLp, (Lp.memLp gv).norm.coeFn_toLp] with x hxu hxv
  change ⟪fu x, fv x⟫_ℝ = ‖gu x‖ * ‖gv x‖
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    hxu, hxv, mul_comm]

private theorem integral_norm_gradient_mul_le (Ω : Opens Euclid2) (u v : H01 Ω) :
    ∫ x in (Ω : Set Euclid2),
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ *
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
  let μ := volume.restrict (Ω : Set Euclid2)
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)
  let fu : Lp ℝ 2 μ := (Lp.memLp gu).norm.toLp (fun x ↦ ‖gu x‖)
  let fv : Lp ℝ 2 μ := (Lp.memLp gv).norm.toLp (fun x ↦ ‖gv x‖)
  have hint : ∫ x, ‖gu x‖ * ‖gv x‖ ∂μ = ⟪fu, fv⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp gu).norm.coeFn_toLp, (Lp.memLp gv).norm.coeFn_toLp] with x hxu hxv
    change ‖gu x‖ * ‖gv x‖ = ⟪fu x, fv x⟫_ℝ
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      hxu, hxv, mul_comm]
  have hfu : ‖fu‖ = ‖gu‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable gu), ← Lp.norm_def]
  have hfv : ‖fv‖ = ‖gv‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable gv), ← Lp.norm_def]
  calc
    ∫ x, ‖gu x‖ * ‖gv x‖ ∂μ = ⟪fu, fv⟫_ℝ := hint
    _ ≤ ‖fu‖ * ‖fv‖ := real_inner_le_norm fu fv
    _ = ‖gu‖ * ‖gv‖ := by rw [hfu, hfv]

private theorem integrable_mul_inner_gradient {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    {M : ℝ} (hk_bdd : ∀ x ∈ (Ω : Set Euclid2), |k x| ≤ M) (u v : H01 Ω) :
    Integrable (fun x ↦ k x *
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set Euclid2)) := by
  refine (L2.integrable_inner (𝕜 := ℝ)
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))
    (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))).bdd_mul (c := M) hk_meas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa only [Real.norm_eq_abs] using hk_bdd x hx

private theorem scalarEllipticPairing_add_left {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    {M : ℝ} (hk_bdd : ∀ x ∈ (Ω : Set Euclid2), |k x| ≤ M) (u₁ u₂ v : H01 Ω) :
    scalarEllipticPairing Ω k (u₁ + u₂) v =
      scalarEllipticPairing Ω k u₁ v + scalarEllipticPairing Ω k u₂ v := by
  simp only [scalarEllipticPairing_apply]
  rw [← integral_add (integrable_mul_inner_gradient hk_meas hk_bdd u₁ v)
    (integrable_mul_inner_gradient hk_meas hk_bdd u₂ v)]
  refine integral_congr_ae ?_
  have hadd : TauCeti.W1p.gradient ((u₁ + u₂ : H01 Ω) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2) :=
    TauCeti.W1p.gradient_add _ _
  rw [hadd]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2))
    (TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume Ω 2))] with x hx
  simp only [Pi.add_apply] at hx
  rw [hx, inner_add_left, mul_add]

private theorem scalarEllipticPairing_smul_left {Ω : Opens Euclid2} (k : Euclid2 → ℝ)
    (c : ℝ) (u v : H01 Ω) :
    scalarEllipticPairing Ω k (c • u) v = c * scalarEllipticPairing Ω k u v := by
  simp only [scalarEllipticPairing_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hsmul : TauCeti.W1p.gradient ((c • u : H01 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) := by
    rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, Submodule.coe_smul,
      map_smul]
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))] with x hx
  simp only [Pi.smul_apply] at hx
  rw [hx, inner_smul_left, conj_trivial]
  ring

private theorem norm_scalarEllipticPairing_le {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    {M : ℝ} (hM : 0 ≤ M) (hk_bdd : ∀ x ∈ (Ω : Set Euclid2), |k x| ≤ M) (u v : H01 Ω) :
    ‖scalarEllipticPairing Ω k u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)
  have h1 : ‖scalarEllipticPairing Ω k u v‖ ≤
      ∫ x in (Ω : Set Euclid2), ‖k x * ⟪gu x, gv x⟫_ℝ‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ x in (Ω : Set Euclid2), ‖k x * ⟪gu x, gv x⟫_ℝ‖ ≤
      ∫ x in (Ω : Set Euclid2), M * (‖gu x‖ * ‖gv x‖) := by
    refine integral_mono_ae (integrable_mul_inner_gradient hk_meas hk_bdd u v).norm
      ((integrable_norm_gradient_mul Ω u v).const_mul M) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hk_bdd x hx) (norm_inner_le_norm _ _) (norm_nonneg _) hM
  have hgu : ‖gu‖ ≤ ‖u‖ := TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume Ω 2)
  have hgv : ‖gv‖ ≤ ‖v‖ := TauCeti.W1p.norm_gradient_le (v : TauCeti.W1p volume Ω 2)
  calc
    ‖scalarEllipticPairing Ω k u v‖
      ≤ ∫ x in (Ω : Set Euclid2), M * (‖gu x‖ * ‖gv x‖) := h1.trans h2
    _ = M * ∫ x in (Ω : Set Euclid2), ‖gu x‖ * ‖gv x‖ := integral_const_mul M _
    _ ≤ M * (‖gu‖ * ‖gv‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_gradient_mul_le Ω u v) hM
    _ ≤ M * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hgu hgv (norm_nonneg _) (norm_nonneg _)) hM
    _ = M * ‖u‖ * ‖v‖ := by ring

/-- The bounded-measurable truncation of a scalar coefficient $k : \mathbb{R}^2 \to \mathbb{R}$ on
$\Omega$: equals $k$ when $k$ is a.e. strongly measurable and bounded on $\Omega$, and $0$
otherwise. -/
noncomputable def effectiveCoeff (Ω : Opens Euclid2) (k : Euclid2 → ℝ) : Euclid2 → ℝ := by
  classical
  exact if AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)) ∧
      BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2)) then
    k
  else
    0

theorem effectiveCoeff_eq_of_bdd_measurable {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    (hk_bdd : BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2))) :
    effectiveCoeff Ω k = k := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk_meas, hk_bdd⟩ h

private theorem aestronglyMeasurable_effectiveCoeff (Ω : Opens Euclid2) (k : Euclid2 → ℝ) :
    AEStronglyMeasurable (effectiveCoeff Ω k) (volume.restrict (Ω : Set Euclid2)) := by
  dsimp only [effectiveCoeff]
  split_ifs with h
  · exact h.1
  · exact aestronglyMeasurable_zero

private theorem bddAbove_abs_image_effectiveCoeff (Ω : Opens Euclid2) (k : Euclid2 → ℝ) :
    BddAbove ((fun x ↦ |effectiveCoeff Ω k x|) '' (Ω : Set Euclid2)) := by
  dsimp only [effectiveCoeff]
  split_ifs with h
  · exact h.2
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp

/-- The algebraic bilinear map on $H_0^1(\Omega)$ induced by a scalar coefficient
$k : \mathbb{R}^2 \to \mathbb{R}$. -/
def scalarEllipticBilinearMap (Ω : Opens Euclid2) (k : Euclid2 → ℝ) :
    H01 Ω →ₗ[ℝ] H01 Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ scalarEllipticPairing Ω (effectiveCoeff Ω k) u v
      map_add' := fun v₁ v₂ ↦ by
        rw [scalarEllipticPairing_comm,
          scalarEllipticPairing_add_left (aestronglyMeasurable_effectiveCoeff Ω k)
            (M := sSup ((fun x ↦ |effectiveCoeff Ω k x|) '' (Ω : Set Euclid2)))
            (fun x hx ↦ le_csSup (bddAbove_abs_image_effectiveCoeff Ω k) ⟨x, hx, rfl⟩),
          scalarEllipticPairing_comm Ω (effectiveCoeff Ω k) v₁,
          scalarEllipticPairing_comm Ω (effectiveCoeff Ω k) v₂]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [scalarEllipticPairing_comm, scalarEllipticPairing_smul_left,
          scalarEllipticPairing_comm] }
  map_add' u₁ u₂ := by
    ext v
    exact scalarEllipticPairing_add_left (aestronglyMeasurable_effectiveCoeff Ω k)
      (M := sSup ((fun x ↦ |effectiveCoeff Ω k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_effectiveCoeff Ω k) ⟨x, hx, rfl⟩) u₁ u₂ v
  map_smul' c u := by
    ext v
    exact scalarEllipticPairing_smul_left (effectiveCoeff Ω k) c u v

@[simp]
theorem scalarEllipticBilinearMap_apply (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u v : H01 Ω) :
    scalarEllipticBilinearMap Ω k u v =
      scalarEllipticPairing Ω (effectiveCoeff Ω k) u v := by rfl

private theorem norm_scalarEllipticBilinearMap_le (Ω : Opens Euclid2) (k : Euclid2 → ℝ)
    (u v : H01 Ω) :
    ‖scalarEllipticBilinearMap Ω k u v‖ ≤
      max (sSup ((fun x ↦ |effectiveCoeff Ω k x|) '' (Ω : Set Euclid2))) 0 * ‖u‖ * ‖v‖ := by
  rw [scalarEllipticBilinearMap_apply]
  exact norm_scalarEllipticPairing_le (aestronglyMeasurable_effectiveCoeff Ω k)
    (le_max_right _ _)
    (fun x hx ↦ (le_csSup (bddAbove_abs_image_effectiveCoeff Ω k) ⟨x, hx, rfl⟩).trans
      (le_max_left _ _)) u v

/-- The bounded elliptic differential operator representation
$\mathcal{A}_k : H_0^1(\Omega) \to H^{-1}(\Omega) = (H_0^1(\Omega))^*$ associated with a
scalar coefficient $k : \mathbb{R}^2 \to \mathbb{R}$ via
$\langle \mathcal{A}_k u, v \rangle = \int_\Omega k(x) \nabla u(x) \cdot \nabla v(x)\,dx$. -/
def scalarEllipticOperator (Ω : Opens Euclid2) (k : Euclid2 → ℝ) :
    H01 Ω →L[ℝ] StrongDual ℝ (H01 Ω) :=
  (scalarEllipticBilinearMap Ω k).mkContinuous₂
    (max (sSup ((fun x ↦ |effectiveCoeff Ω k x|) '' (Ω : Set Euclid2))) 0)
    (norm_scalarEllipticBilinearMap_le Ω k)

theorem scalarEllipticOperator_apply_eq_effectiveCoeff (Ω : Opens Euclid2) (k : Euclid2 → ℝ)
    (u v : H01 Ω) :
    scalarEllipticOperator Ω k u v =
      scalarEllipticPairing Ω (effectiveCoeff Ω k) u v := by
  change ((scalarEllipticBilinearMap Ω k).mkContinuous₂ _ _ u) v = _
  rw [LinearMap.mkContinuous₂_apply, scalarEllipticBilinearMap_apply]

attribute [irreducible] scalarEllipticOperator

theorem scalarEllipticOperator_apply_of_bdd_measurable {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    (hk_bdd : BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2))) (u v : H01 Ω) :
    scalarEllipticOperator Ω k u v = scalarEllipticPairing Ω k u v := by
  rw [scalarEllipticOperator_apply_eq_effectiveCoeff,
    effectiveCoeff_eq_of_bdd_measurable hk_meas hk_bdd]

theorem bddAbove_abs_image_of_continuousOn {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk : ContinuousOn k (closure (Ω : Set Euclid2))) :
    BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2)) :=
  ((hΩ.isCompact_closure.image_of_continuousOn hk.abs).bddAbove).mono
    (Set.image_mono subset_closure)

theorem aestronglyMeasurable_of_continuousOn {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set Euclid2))) :
    AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)) :=
  (hk.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet

@[simp]
theorem scalarEllipticOperator_apply_of_continuousOn {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk : ContinuousOn k (closure (Ω : Set Euclid2))) (u v : H01 Ω) :
    scalarEllipticOperator Ω k u v = scalarEllipticPairing Ω k u v :=
  scalarEllipticOperator_apply_of_bdd_measurable (aestronglyMeasurable_of_continuousOn hk)
    (bddAbove_abs_image_of_continuousOn hΩ hk) u v

theorem scalarEllipticOperator_symm (Ω : Opens Euclid2) (k : Euclid2 → ℝ) (u v : H01 Ω) :
    scalarEllipticOperator Ω k u v = scalarEllipticOperator Ω k v u := by
  rw [scalarEllipticOperator_apply_eq_effectiveCoeff,
    scalarEllipticOperator_apply_eq_effectiveCoeff, scalarEllipticPairing_comm]

theorem scalarEllipticOperator_sub_apply (Ω : Opens Euclid2) (k : Euclid2 → ℝ)
    (u₁ u₂ v : H01 Ω) :
    scalarEllipticOperator Ω k (u₁ - u₂) v =
      scalarEllipticOperator Ω k u₁ v - scalarEllipticOperator Ω k u₂ v :=
  ContinuousLinearMap.ext_iff.mp ((scalarEllipticOperator Ω k).map_sub u₁ u₂) v

theorem scalarEllipticOperator_smul_apply (Ω : Opens Euclid2) (k : Euclid2 → ℝ)
    (c : ℝ) (u v : H01 Ω) :
    scalarEllipticOperator Ω k (c • u) v =
      c * scalarEllipticOperator Ω k u v :=
  ContinuousLinearMap.ext_iff.mp ((scalarEllipticOperator Ω k).map_smul c u) v

/-- The weak Dirichlet Laplacian operator $\mathcal{L} : H_0^1(\Omega) \to (H_0^1(\Omega))^*$
corresponding to the constant unit coefficient $g(x) = 1$. -/
def laplacianOperator (Ω : Opens Euclid2) : H01 Ω →L[ℝ] StrongDual ℝ (H01 Ω) :=
  scalarEllipticOperator Ω (fun _ ↦ 1)

theorem laplacianOperator_def (Ω : Opens Euclid2) :
    laplacianOperator Ω = scalarEllipticOperator Ω (fun _ ↦ 1) := by rfl

@[simp]
theorem laplacianOperator_apply (Ω : Opens Euclid2) (u v : H01 Ω) :
    laplacianOperator Ω u v = scalarEllipticPairing Ω (fun _ ↦ 1) u v := by
  rw [laplacianOperator_def, scalarEllipticOperator_apply_of_bdd_measurable
    aestronglyMeasurable_const ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩]

/-! ### Coercivity and the Preconditioned Elliptic Operator $\mathcal{B}_g^{-1}\mathcal{A}_k$ -/

theorem mul_norm_gradient_sq_le_scalarEllipticPairing {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    (hk_bdd : BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
    {c : ℝ} (hc : ∀ x ∈ (Ω : Set Euclid2), c ≤ k x) (u : H01 Ω) :
    c * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      scalarEllipticPairing Ω k u u := by
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : TauCeti.W1p volume Ω 2),
    ← integral_const_mul, scalarEllipticPairing_self_eq]
  refine integral_mono_ae
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq.const_mul c)
    ?_ ?_
  · have hint := integrable_mul_inner_gradient hk_meas
      (M := sSup ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup hk_bdd ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg _)

theorem scalarEllipticPairing_le_mul_norm_gradient_sq {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set Euclid2)))
    (hk_bdd : BddAbove ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
    {M : ℝ} (hM : ∀ x ∈ (Ω : Set Euclid2), k x ≤ M) (u : H01 Ω) :
    scalarEllipticPairing Ω k u u ≤
      M * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : TauCeti.W1p volume Ω 2),
    ← integral_const_mul, scalarEllipticPairing_self_eq]
  refine integral_mono_ae ?_
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq.const_mul M)
    ?_
  · have hint := integrable_mul_inner_gradient hk_meas
      (M := sSup ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup hk_bdd ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hM x hx) (sq_nonneg _)

theorem isCoercive_scalarEllipticOperator_of_bdd_measurable {Ω : Opens Euclid2} {g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set Euclid2)))
    (hg_bdd : BddAbove ((fun x ↦ |g x|) '' (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (Ω : Set Euclid2)) :
    IsCoercive (scalarEllipticOperator Ω g) := by
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : Euclid2)
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hΩ_ball : (Ω : Set Euclid2) ⊆ Metric.ball (0 : Euclid2) R₀ :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hdenom_pos : 0 < (2 * R₀) ^ 2 + 1 := by positivity
  refine ⟨c / ((2 * R₀) ^ 2 + 1), div_pos hc_pos hdenom_pos, fun u ↦ ?_⟩
  rw [scalarEllipticOperator_apply_of_bdd_measurable hg_meas hg_bdd]
  have hpoincare :
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        2 * R₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := 1) hΩ_ball u.2
  have hval_sq :
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        (2 * R₀) ^ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have hmul := mul_le_mul hpoincare hpoincare (norm_nonneg _) (by positivity)
    linarith [show (2 * R₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖) *
        (2 * R₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖) =
        (2 * R₀) ^ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 by ring,
      show ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ *
        ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ =
        ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 by ring]
  have hnorm_sq :
      ‖u‖ ^ 2 ≤ ((2 * R₀) ^ 2 + 1) *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have h1 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (u : TauCeti.W1p volume Ω 2)
    change ‖(u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ _
    linarith
  have hgrad_le := mul_norm_gradient_sq_le_scalarEllipticPairing hg_meas hg_bdd hc u
  have h2 : c / ((2 * R₀) ^ 2 + 1) * ‖u‖ * ‖u‖ ≤
      c * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_assoc, ← sq, div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    nlinarith
  exact h2.trans hgrad_le

theorem isCoercive_scalarEllipticOperator {Ω : Opens Euclid2} {g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2))) :
    IsCoercive (scalarEllipticOperator Ω g) := by
  refine isCoercive_scalarEllipticOperator_of_bdd_measurable hΩ
    (aestronglyMeasurable_of_continuousOn hg_cont)
    (bddAbove_abs_image_of_continuousOn hΩ hg_cont) ?_
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  exact ⟨c, hc_pos, fun x hx ↦ hc x (subset_closure hx)⟩

theorem isCoercive_laplacianOperator {Ω : Opens Euclid2}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2)) :
    IsCoercive (laplacianOperator Ω) := by
  rw [laplacianOperator_def]
  exact isCoercive_scalarEllipticOperator hΩ continuousOn_const
    ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩

/-- The preconditioned elliptic operator $\mathcal{B}_g^{-1}\mathcal{A}_k : H_0^1(\Omega) \to
H_0^1(\Omega)$ defined via the Lax--Milgram solution operator of the coercive preconditioner
$\mathcal{B}_g$. -/
def preconditionedEllipticOperator (Ω : Opens Euclid2) (k g : Euclid2 → ℝ)
    (hg : IsCoercive (scalarEllipticOperator Ω g)) : H01 Ω →L[ℝ] H01 Ω :=
  hg.solutionOfFunctional.comp (scalarEllipticOperator Ω k)

theorem preconditionedEllipticOperator_def (Ω : Opens Euclid2) (k g : Euclid2 → ℝ)
    (hg : IsCoercive (scalarEllipticOperator Ω g)) :
    preconditionedEllipticOperator Ω k g hg =
      hg.solutionOfFunctional.comp (scalarEllipticOperator Ω k) := by rfl

theorem preconditionedEllipticOperator_apply (Ω : Opens Euclid2) (k g : Euclid2 → ℝ)
    (hg : IsCoercive (scalarEllipticOperator Ω g)) (u : H01 Ω) :
    preconditionedEllipticOperator Ω k g hg u =
      hg.solutionOfFunctional (scalarEllipticOperator Ω k u) := by rfl

@[simp]
theorem apply_preconditionedEllipticOperator (Ω : Opens Euclid2) (k g : Euclid2 → ℝ)
    (hg : IsCoercive (scalarEllipticOperator Ω g)) (u v : H01 Ω) :
    scalarEllipticOperator Ω g (preconditionedEllipticOperator Ω k g hg u) v =
      scalarEllipticOperator Ω k u v := by
  rw [preconditionedEllipticOperator_apply, hg.apply_solutionOfFunctional_eq]

attribute [irreducible] preconditionedEllipticOperator

/-! ### Step 1 of Theorem 3.1: Rayleigh Quotient Bounds and Spectral Upper Inclusion -/

theorem scalarEllipticPairing_pos_of_ne_zero {Ω : Opens Euclid2} {g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    {u : H01 Ω} (hu : u ≠ 0) :
    0 < scalarEllipticPairing Ω g u u := by
  obtain ⟨C, hC_pos, hC⟩ := isCoercive_scalarEllipticOperator hΩ hg_cont hg_pos
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : 0 < C * ‖u‖ * ‖u‖ := by positivity
  have h2 := hC u
  rw [scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont] at h2
  exact h1.trans_le h2

theorem continuousOn_ratio {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2))) :
    ContinuousOn (fun x ↦ k x / g x) (closure (Ω : Set Euclid2)) := by
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  exact hk_cont.div hg_cont fun x hx ↦ ne_of_gt (lt_of_lt_of_le hc_pos (hc x hx))

theorem sInf_ratio_le_rayleighQuotient {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    {u : H01 Ω} (hu : u ≠ 0) :
    sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) ≤
      scalarEllipticPairing Ω k u u / scalarEllipticPairing Ω g u u := by
  have hgu_pos : 0 < scalarEllipticPairing Ω g u u :=
    scalarEllipticPairing_pos_of_ne_zero hΩ hg_cont hg_pos hu
  rw [le_div_iff₀ hgu_pos]
  let m := sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))
  have hbdd : BddBelow ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) :=
    (hΩ.isCompact_closure.image_of_continuousOn
      (continuousOn_ratio hk_cont hg_cont hg_pos)).bddBelow
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  rw [scalarEllipticPairing_self_eq, scalarEllipticPairing_self_eq, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · have hint := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hg_cont)
      (M := sSup ((fun x ↦ |g x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hg_cont) ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint.const_mul m
  · have hint := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hk_cont)
      (M := sSup ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hk_cont) ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgx_pos : 0 < g x := lt_of_lt_of_le hc_pos (hc x (subset_closure hx))
    have hm_le : m * g x ≤ k x :=
      (le_div_iff₀ hgx_pos).mp (csInf_le hbdd ⟨x, subset_closure hx, rfl⟩)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)

theorem rayleighQuotient_le_sSup_ratio {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    {u : H01 Ω} (hu : u ≠ 0) :
    scalarEllipticPairing Ω k u u / scalarEllipticPairing Ω g u u ≤
      sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) := by
  have hgu_pos : 0 < scalarEllipticPairing Ω g u u :=
    scalarEllipticPairing_pos_of_ne_zero hΩ hg_cont hg_pos hu
  rw [div_le_iff₀ hgu_pos]
  let M := sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))
  have hbdd : BddAbove ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) :=
    (hΩ.isCompact_closure.image_of_continuousOn
      (continuousOn_ratio hk_cont hg_cont hg_pos)).bddAbove
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  rw [scalarEllipticPairing_self_eq, scalarEllipticPairing_self_eq, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · have hint := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hk_cont)
      (M := sSup ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hk_cont) ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint
  · have hint := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hg_cont)
      (M := sSup ((fun x ↦ |g x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hg_cont) ⟨x, hx, rfl⟩) u u
    simpa only [real_inner_self_eq_norm_sq] using hint.const_mul M
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgx_pos : 0 < g x := lt_of_lt_of_le hc_pos (hc x (subset_closure hx))
    have hle_M : k x ≤ M * g x :=
      (div_le_iff₀ hgx_pos).mp (le_csSup hbdd ⟨x, subset_closure hx, rfl⟩)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle_M (sq_nonneg _)

private theorem scalarEllipticPairing_linear_comb {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (a b : ℝ) (u v : H01 Ω) :
    scalarEllipticPairing Ω (fun x ↦ a * g x + b * k x) u v =
      a * scalarEllipticPairing Ω g u v + b * scalarEllipticPairing Ω k u v := by
  simp only [scalarEllipticPairing_apply]
  have hint_g := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hg_cont)
    (M := sSup ((fun x ↦ |g x|) '' (Ω : Set Euclid2)))
    (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hg_cont) ⟨x, hx, rfl⟩) u v
  have hint_k := integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hk_cont)
    (M := sSup ((fun x ↦ |k x|) '' (Ω : Set Euclid2)))
    (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hk_cont) ⟨x, hx, rfl⟩) u v
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_g.const_mul a) (hint_k.const_mul b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private theorem scalarEllipticOperator_comb_eq {Ω : Opens Euclid2}
    {k g : Euclid2 → ℝ} (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    (μ σ : ℝ) (u v : H01 Ω) :
    scalarEllipticOperator Ω (fun x ↦ (σ * μ) * g x + (-σ) * k x) u v =
      σ * scalarEllipticOperator Ω g
        (μ • u - preconditionedEllipticOperator Ω k g hg u) v := by
  have hh_cont : ContinuousOn (fun x ↦ (σ * μ) * g x + (-σ) * k x)
      (closure (Ω : Set Euclid2)) :=
    (continuousOn_const.mul hg_cont).add (continuousOn_const.mul hk_cont)
  have ha := scalarEllipticOperator_apply_of_continuousOn hΩ hh_cont u v
  have hb := scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont u v
  have hc := scalarEllipticOperator_apply_of_continuousOn hΩ hk_cont u v
  have hd := scalarEllipticPairing_linear_comb hΩ hk_cont hg_cont (σ * μ) (-σ) u v
  have he := scalarEllipticOperator_sub_apply Ω g (μ • u)
    (preconditionedEllipticOperator Ω k g hg u) v
  have hf := scalarEllipticOperator_smul_apply Ω g μ u v
  have hg_eq := apply_preconditionedEllipticOperator Ω k g hg u v
  linear_combination ha + hd - (σ * μ) * hb + σ * hc - σ * he - σ * hf + σ * hg_eq

private theorem not_mem_spectrum_of_isUniformlyPositiveOn_comb {Ω : Opens Euclid2}
    {k g : Euclid2 → ℝ} (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    {μ σ : ℝ} (hσ : σ * σ = 1)
    (hpos : IsUniformlyPositiveOn (fun x ↦ (σ * μ) * g x + (-σ) * k x)
      (closure (Ω : Set Euclid2))) :
    μ ∉ spectrum ℝ (preconditionedEllipticOperator Ω k g hg) := by
  rw [spectrum.notMem_iff]
  let h : Euclid2 → ℝ := fun x ↦ (σ * μ) * g x + (-σ) * k x
  have hh_cont : ContinuousOn h (closure (Ω : Set Euclid2)) :=
    (continuousOn_const.mul hg_cont).add (continuousOn_const.mul hk_cont)
  have hh_coer : IsCoercive (scalarEllipticOperator Ω h) :=
    isCoercive_scalarEllipticOperator hΩ hh_cont hpos
  let T : H01 Ω →L[ℝ] H01 Ω :=
    algebraMap ℝ (H01 Ω →L[ℝ] H01 Ω) μ - preconditionedEllipticOperator Ω k g hg
  have hT_apply (u : H01 Ω) : T u = μ • u - preconditionedEllipticOperator Ω k g hg u := by
    simp [T, Algebra.algebraMap_eq_smul_one]
  have hB_T (u v : H01 Ω) :
      scalarEllipticOperator Ω h u v = σ * scalarEllipticOperator Ω g (T u) v :=
    (scalarEllipticOperator_comb_eq hΩ hk_cont hg_cont hg μ σ u v).trans
      (congrArg (fun w ↦ σ * scalarEllipticOperator Ω g w v) (hT_apply u).symm)
  let S : H01 Ω →L[ℝ] H01 Ω :=
    σ • (hh_coer.solutionOfFunctional.comp (scalarEllipticOperator Ω g))
  have hST (u : H01 Ω) : S (T u) = u := by
    have hsol : σ • u = hh_coer.solutionOfFunctional (scalarEllipticOperator Ω g (T u)) := by
      refine hh_coer.eq_solutionOfFunctional fun v ↦ ?_
      have h1 := scalarEllipticOperator_smul_apply Ω h σ u v
      have h2 := hB_T u v
      linear_combination h1 + σ * h2 + scalarEllipticOperator Ω g (T u) v * hσ
    calc
      S (T u) = σ • hh_coer.solutionOfFunctional (scalarEllipticOperator Ω g (T u)) := rfl
      _ = σ • (σ • u) := congrArg (σ • ·) hsol.symm
      _ = (σ * σ) • u := smul_smul σ σ u
      _ = (1 : ℝ) • u := congrArg (· • u) hσ
      _ = u := one_smul ℝ u
  have hTS (w : H01 Ω) : T (S w) = w := by
    have hw : w = hg.solutionOfFunctional (scalarEllipticOperator Ω g w) :=
      hg.eq_solutionOfFunctional fun _ ↦ rfl
    have hTw : T (S w) = hg.solutionOfFunctional (scalarEllipticOperator Ω g w) := by
      refine hg.eq_solutionOfFunctional fun v ↦ ?_
      have h1 := hB_T (S w) v
      have h2 : scalarEllipticOperator Ω h (S w) v = σ * scalarEllipticOperator Ω g w v :=
        (scalarEllipticOperator_smul_apply Ω h σ
          (hh_coer.solutionOfFunctional (scalarEllipticOperator Ω g w)) v).trans
          (congrArg (σ * ·)
            (hh_coer.apply_solutionOfFunctional_eq (scalarEllipticOperator Ω g w) v))
      linear_combination -σ * h1 + σ * h2 -
        (scalarEllipticOperator Ω g (T (S w)) v - scalarEllipticOperator Ω g w v) * hσ
    exact hTw.trans hw.symm
  exact ⟨⟨T, S, ContinuousLinearMap.ext hTS, ContinuousLinearMap.ext hST⟩, rfl⟩

theorem spectrum_preconditionedEllipticOperator_subset_Icc {Ω : Opens Euclid2}
    {k g : Euclid2 → ℝ} (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g)) :
    spectrum ℝ (preconditionedEllipticOperator Ω k g hg) ⊆
      Set.Icc (sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)))
        (sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))) := by
  intro μ hμ
  let m := sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))
  let M := sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))
  have hcomp : IsCompact ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) :=
    hΩ.isCompact_closure.image_of_continuousOn (continuousOn_ratio hk_cont hg_cont hg_pos)
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    refine not_mem_spectrum_of_isUniformlyPositiveOn_comb hΩ hk_cont hg_cont hg
      (σ := -1) (by ring) ?_ hμ
    refine ⟨(m - μ) * c, mul_pos (sub_pos.mpr hlt) hc_pos, fun x hx ↦ ?_⟩
    have hgx_pos : 0 < g x := lt_of_lt_of_le hc_pos (hc x hx)
    have hm_le : m * g x ≤ k x :=
      (le_div_iff₀ hgx_pos).mp (csInf_le hcomp.bddBelow ⟨x, hx, rfl⟩)
    nlinarith [hc x hx]
  · by_contra! hgt
    refine not_mem_spectrum_of_isUniformlyPositiveOn_comb hΩ hk_cont hg_cont hg
      (σ := 1) (by ring) ?_ hμ
    refine ⟨(μ - M) * c, mul_pos (sub_pos.mpr hgt) hc_pos, fun x hx ↦ ?_⟩
    have hgx_pos : 0 < g x := lt_of_lt_of_le hc_pos (hc x hx)
    have hle_M : k x ≤ M * g x :=
      (div_le_iff₀ hgx_pos).mp (le_csSup hcomp.bddAbove ⟨x, hx, rfl⟩)
    nlinarith [hc x hx]

/-! ### Step 2 of Theorem 3.1: Localized Unit-Energy Test Functions and Converse Inclusion -/

theorem exists_localized_unit_energy_testFunction {Ω : Opens Euclid2} {g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    {x₀ : Euclid2} (hx₀ : x₀ ∈ (Ω : Set Euclid2)) {r : ℝ} (hr : 0 < r) :
    ∃ v : H01 Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set Euclid2),
        x ∉ Metric.closedBall x₀ r →
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x = 0) ∧
      scalarEllipticPairing Ω g v v = 1 := by
  have hnhds : (Ω : Set Euclid2) ∩ Metric.ball x₀ r ∈ nhds x₀ :=
    (Ω.isOpen.inter Metric.isOpen_ball).mem_nhds ⟨hx₀, Metric.mem_ball_self hr⟩
  obtain ⟨f, hfs, hfc, hf, _, hfx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hnhds
  let phi : 𝓓(Ω, ℝ) := ⟨f, hf, hfc, fun x hx ↦ (hfs hx).1⟩
  let w : H01 Ω :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hval : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) = 0 := by
      rw [hw0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
    rw [TauCeti.W1p.value_ofTestFunctionₗ] at hval
    have hzeroTest :
        TauCeti.testFunctionLp (mu := volume) (Omega := Ω) 2 (0 : 𝓓(Ω, ℝ)) = 0 := by
      apply Lp.ext
      exact Filter.EventuallyEq.trans
        (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)))
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Euclid2))).symm
    have hphi : phi = 0 := TauCeti.testFunctionLp_injective 2 (hval.trans hzeroTest.symm)
    have hfx0_zero : f x₀ = 0 := congrArg (fun q : 𝓓(Ω, ℝ) ↦ (q : Euclid2 → ℝ) x₀) hphi
    linarith
  have hw_val_zero : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid2),
      x ∉ Metric.closedBall x₀ r →
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0 := by
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) phi] with x hx hnot
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun hts ↦
      hnot (Metric.ball_subset_closedBall (hfs hts).2)
  have hw_grad_zero : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid2),
      x ∉ Metric.closedBall x₀ r →
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x = 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed
      Metric.isClosed_closedBall hw_val_zero
  have hgw_pos : 0 < scalarEllipticPairing Ω g w w :=
    scalarEllipticPairing_pos_of_ne_zero hΩ hg_cont hg_pos hw_ne
  let s : ℝ := (Real.sqrt (scalarEllipticPairing Ω g w w))⁻¹
  refine ⟨s • w, ?_, ?_⟩
  · have hsmul : TauCeti.W1p.gradient ((s • w : H01 Ω) : TauCeti.W1p volume Ω 2) =
        s • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
        Submodule.coe_smul, map_smul]
    rw [hsmul]
    filter_upwards [Lp.coeFn_smul s (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)),
      hw_grad_zero] with x hx hzero hnot
    rw [hx, Pi.smul_apply, hzero hnot, smul_zero]
  · rw [scalarEllipticPairing_smul_left, scalarEllipticPairing_comm,
      scalarEllipticPairing_smul_left, scalarEllipticPairing_comm]
    dsimp only [s]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hgw_pos.le, inv_mul_cancel₀ hgw_pos.ne']

theorem norm_gradient_le_sqrt_scalarEllipticPairing_div {Ω : Opens Euclid2} {g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x ∈ closure (Ω : Set Euclid2), c ≤ g x) (u : H01 Ω) :
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ≤
      Real.sqrt (scalarEllipticPairing Ω g u u) / Real.sqrt c := by
  have h1 : c * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      scalarEllipticPairing Ω g u u :=
    mul_norm_gradient_sq_le_scalarEllipticPairing
      (aestronglyMeasurable_of_continuousOn hg_cont)
      (bddAbove_abs_image_of_continuousOn hΩ hg_cont)
      (fun x hx ↦ hc x (subset_closure hx)) u
  have h2 : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      scalarEllipticPairing Ω g u u / c := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact h1
  have hgu_nn : 0 ≤ ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ := norm_nonneg _
  have hpair_nn : 0 ≤ scalarEllipticPairing Ω g u u :=
    le_trans (by positivity) h1
  calc
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖
      = Real.sqrt (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2) :=
        (Real.sqrt_sq hgu_nn).symm
    _ ≤ Real.sqrt (scalarEllipticPairing Ω g u u / c) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (scalarEllipticPairing Ω g u u) / Real.sqrt c :=
        Real.sqrt_div hpair_nn c

private theorem scalarEllipticPairing_residual_eq_integral {Ω : Opens Euclid2}
    {k g : Euclid2 → ℝ} (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    (lam₀ : ℝ) (v u : H01 Ω)
    (hu_def : u = lam₀ • v - preconditionedEllipticOperator Ω k g hg v) :
    scalarEllipticPairing Ω g u u =
      ∫ x in (Ω : Set Euclid2),
        (g x * lam₀ - k x) *
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
  have h1 := (scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont u u).symm
  have h2a := congrArg (fun w ↦ scalarEllipticOperator Ω g w u) hu_def
  have h2b := scalarEllipticOperator_sub_apply Ω g (lam₀ • v)
    (preconditionedEllipticOperator Ω k g hg v) u
  have h2c := scalarEllipticOperator_smul_apply Ω g lam₀ v u
  have h2d := apply_preconditionedEllipticOperator Ω k g hg v u
  have h3a := scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont v u
  have h3b := scalarEllipticOperator_apply_of_continuousOn hΩ hk_cont v u
  have h4 := (scalarEllipticPairing_linear_comb hΩ hk_cont hg_cont lam₀ (-1) v u).symm
  have h5 : scalarEllipticPairing Ω g u u =
      scalarEllipticPairing Ω (fun x ↦ lam₀ * g x + (-1) * k x) v u := by
    linear_combination h1 + h2a + h2b + h2c - h2d + lam₀ * h3a - h3b + h4
  refine h5.trans ?_
  simp only [scalarEllipticPairing_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

theorem sqrt_scalarEllipticPairing_residual_le {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x ∈ closure (Ω : Set Euclid2), c ≤ g x)
    {x₀ : Euclid2} {r ε : ℝ} (hε_nn : 0 ≤ ε)
    (hε : ∀ x ∈ Metric.closedBall x₀ r ∩ (Ω : Set Euclid2),
      |g x * (k x₀ / g x₀) - k x| ≤ ε)
    {v : H01 Ω}
    (hv_supp : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid2),
      x ∉ Metric.closedBall x₀ r →
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x = 0)
    (hv_norm : scalarEllipticPairing Ω g v v = 1) :
    let u := (algebraMap ℝ (H01 Ω →L[ℝ] H01 Ω) (k x₀ / g x₀) -
      preconditionedEllipticOperator Ω k g hg) v
    Real.sqrt (scalarEllipticPairing Ω g u u) ≤ ε / c := by
  intro u
  let lam₀ : ℝ := k x₀ / g x₀
  have hu_def : u = lam₀ • v - preconditionedEllipticOperator Ω k g hg v := by
    simp [u, lam₀, Algebra.algebraMap_eq_smul_one]
  have hpair_eq :=
    scalarEllipticPairing_residual_eq_integral hΩ hk_cont hg_cont hg lam₀ v u hu_def
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)
  have hint_lhs : Integrable (fun x ↦ (g x * lam₀ - k x) * ⟪gv x, gu x⟫_ℝ)
      (volume.restrict (Ω : Set Euclid2)) := by
    have hcont_diff : ContinuousOn (fun x ↦ g x * lam₀ - k x) (closure (Ω : Set Euclid2)) :=
      (hg_cont.mul continuousOn_const).sub hk_cont
    exact integrable_mul_inner_gradient (aestronglyMeasurable_of_continuousOn hcont_diff)
      (M := sSup ((fun x ↦ |g x * lam₀ - k x|) '' (Ω : Set Euclid2)))
      (fun x hx ↦ le_csSup (bddAbove_abs_image_of_continuousOn hΩ hcont_diff) ⟨x, hx, rfl⟩) v u
  have hpair_le : scalarEllipticPairing Ω g u u ≤ ε * (‖gv‖ * ‖gu‖) := by
    rw [hpair_eq]
    have hmono : ∫ x in (Ω : Set Euclid2), (g x * lam₀ - k x) * ⟪gv x, gu x⟫_ℝ ≤
        ∫ x in (Ω : Set Euclid2), ε * (‖gv x‖ * ‖gu x‖) := by
      refine integral_mono_ae hint_lhs ((integrable_norm_gradient_mul Ω v u).const_mul ε) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hv_supp] with x hx_Ω hx_supp
      by_cases hx_ball : x ∈ Metric.closedBall x₀ r
      · calc
          (g x * lam₀ - k x) * ⟪gv x, gu x⟫_ℝ
            ≤ |(g x * lam₀ - k x) * ⟪gv x, gu x⟫_ℝ| := le_abs_self _
          _ = |g x * lam₀ - k x| * ‖⟪gv x, gu x⟫_ℝ‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ ε * (‖gv x‖ * ‖gu x‖) :=
              mul_le_mul (hε x ⟨hx_ball, hx_Ω⟩) (norm_inner_le_norm _ _) (norm_nonneg _) hε_nn
      · rw [hx_supp hx_ball, inner_zero_left, norm_zero, mul_zero, zero_mul, mul_zero]
    calc
      ∫ x in (Ω : Set Euclid2), (g x * lam₀ - k x) * ⟪gv x, gu x⟫_ℝ
        ≤ ∫ x in (Ω : Set Euclid2), ε * (‖gv x‖ * ‖gu x‖) := hmono
      _ = ε * ∫ x in (Ω : Set Euclid2), ‖gv x‖ * ‖gu x‖ := integral_const_mul ε _
      _ ≤ ε * (‖gv‖ * ‖gu‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_gradient_mul_le Ω v u) hε_nn
  have hgv_le : ‖gv‖ ≤ 1 / Real.sqrt c := by
    have h := norm_gradient_le_sqrt_scalarEllipticPairing_div hΩ hg_cont hc_pos hc v
    rwa [hv_norm, Real.sqrt_one] at h
  have hgu_le : ‖gu‖ ≤ Real.sqrt (scalarEllipticPairing Ω g u u) / Real.sqrt c :=
    norm_gradient_le_sqrt_scalarEllipticPairing_div hΩ hg_cont hc_pos hc u
  have hmul_le : ‖gv‖ * ‖gu‖ ≤ Real.sqrt (scalarEllipticPairing Ω g u u) / c := by
    calc
      ‖gv‖ * ‖gu‖ ≤ (1 / Real.sqrt c) *
          (Real.sqrt (scalarEllipticPairing Ω g u u) / Real.sqrt c) :=
        mul_le_mul hgv_le hgu_le (norm_nonneg _) (by positivity)
      _ = Real.sqrt (scalarEllipticPairing Ω g u u) / (Real.sqrt c * Real.sqrt c) := by ring
      _ = Real.sqrt (scalarEllipticPairing Ω g u u) / c := by
        rw [Real.mul_self_sqrt hc_pos.le]
  have hpair_nn : 0 ≤ scalarEllipticPairing Ω g u u :=
    le_trans (by positivity)
      (mul_norm_gradient_sq_le_scalarEllipticPairing
        (aestronglyMeasurable_of_continuousOn hg_cont)
        (bddAbove_abs_image_of_continuousOn hΩ hg_cont)
        (fun x hx ↦ hc x (subset_closure hx)) u)
  let s := Real.sqrt (scalarEllipticPairing Ω g u u)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s * s ≤ (ε / c) * s := by
    calc
      s * s = scalarEllipticPairing Ω g u u := Real.mul_self_sqrt hpair_nn
      _ ≤ ε * (‖gv‖ * ‖gu‖) := hpair_le
      _ ≤ ε * (s / c) := mul_le_mul_of_nonneg_left hmul_le hε_nn
      _ = (ε / c) * s := by ring
  change s ≤ ε / c
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · rw [← hs0]
    exact div_nonneg hε_nn hc_pos.le
  · exact le_of_mul_le_mul_right hs_sq hs_pos

private theorem real_div_le_of_norm_bounds {C₀ b s nv nTv p : ℝ}
    (hC₀_pos : 0 < C₀) (hb_nn : 0 ≤ b) (hs_nn : 0 ≤ s) (hnv_nn : 0 ≤ nv) (hnTv_nn : 0 ≤ nTv)
    (h1 : 1 ≤ b * nv * nv)
    (h2 : nv ≤ s * nTv)
    (h3 : C₀ * nTv * nTv ≤ p) :
    Real.sqrt (C₀ / ((b + 1) * (s + 1) ^ 2)) ≤ Real.sqrt p := by
  have h1' : 1 ≤ (b + 1) * nv ^ 2 := by nlinarith [sq_nonneg nv]
  have h2' : nv ≤ (s + 1) * nTv := by linarith
  have h2_sq : nv ^ 2 ≤ (s + 1) ^ 2 * nTv ^ 2 := by
    have hmul := mul_le_mul h2' h2' hnv_nn (by positivity)
    nlinarith
  have hdenom_pos : 0 < (b + 1) * (s + 1) ^ 2 := by positivity
  refine Real.sqrt_le_sqrt ((div_le_iff₀ hdenom_pos).mpr ?_)
  have hstep1 : C₀ ≤ C₀ * ((b + 1) * nv ^ 2) := by nlinarith
  have hstep2 : C₀ * ((b + 1) * nv ^ 2) ≤ (b + 1) * (s + 1) ^ 2 * (C₀ * nTv ^ 2) := by
    calc
      C₀ * ((b + 1) * nv ^ 2) = (C₀ * (b + 1)) * nv ^ 2 := by ring
      _ ≤ (C₀ * (b + 1)) * ((s + 1) ^ 2 * nTv ^ 2) :=
        mul_le_mul_of_nonneg_left h2_sq (by positivity)
      _ = (b + 1) * (s + 1) ^ 2 * (C₀ * nTv ^ 2) := by ring
  have hstep3 : (b + 1) * (s + 1) ^ 2 * (C₀ * nTv ^ 2) ≤ p * ((b + 1) * (s + 1) ^ 2) := by
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

private theorem sqrt_le_sqrt_scalarEllipticPairing_of_left_inv {Ω : Opens Euclid2}
    {g : Euclid2 → ℝ} (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ u : H01 Ω, C₀ * ‖u‖ * ‖u‖ ≤ scalarEllipticOperator Ω g u u)
    (T S : H01 Ω →L[ℝ] H01 Ω) (hST : ∀ v : H01 Ω, S (T v) = v)
    (v : H01 Ω) (hv : scalarEllipticPairing Ω g v v = 1) :
    Real.sqrt (C₀ / ((‖scalarEllipticOperator Ω g‖ + 1) * (‖S‖ + 1) ^ 2)) ≤
      Real.sqrt (scalarEllipticPairing Ω g (T v) (T v)) := by
  let B := scalarEllipticOperator Ω g
  have hBv : B v v = 1 :=
    (scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont v v).trans hv
  have h1 : 1 ≤ ‖B‖ * ‖v‖ * ‖v‖ :=
    (hBv.symm.le.trans (le_abs_self (B v v))).trans (B.le_opNorm₂ v v)
  have h2 : ‖v‖ ≤ ‖S‖ * ‖T v‖ :=
    (congrArg norm (hST v).symm).le.trans (S.le_opNorm (T v))
  have h3 : C₀ * ‖T v‖ * ‖T v‖ ≤ scalarEllipticPairing Ω g (T v) (T v) :=
    (hC₀ (T v)).trans_eq (scalarEllipticOperator_apply_of_continuousOn hΩ hg_cont (T v) (T v))
  exact real_div_le_of_norm_bounds hC₀_pos (norm_nonneg B) (norm_nonneg S)
    (norm_nonneg v) (norm_nonneg (T v)) h1 h2 h3

theorem ratio_mem_spectrum_of_mem {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    {x₀ : Euclid2} (hx₀ : x₀ ∈ (Ω : Set Euclid2)) :
    k x₀ / g x₀ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k g hg) := by
  by_contra hnot
  rw [spectrum.notMem_iff] at hnot
  let lam₀ : ℝ := k x₀ / g x₀
  let T : H01 Ω →L[ℝ] H01 Ω :=
    algebraMap ℝ (H01 Ω →L[ℝ] H01 Ω) lam₀ - preconditionedEllipticOperator Ω k g hg
  obtain ⟨u_unit, hu_unit⟩ := hnot
  let S : H01 Ω →L[ℝ] H01 Ω := ↑u_unit⁻¹
  have hST (v : H01 Ω) : S (T v) = v := by
    have hcomp : S * T = 1 := by
      change ↑u_unit⁻¹ * T = 1
      have hu_T : (u_unit : H01 Ω →L[ℝ] H01 Ω) = T := hu_unit
      rw [← hu_T]
      exact Units.inv_mul u_unit
    exact DFunLike.congr_fun hcomp v
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := id hg
  obtain ⟨c, hc_pos, hc⟩ := hg_pos
  let α : ℝ := Real.sqrt (C₀ / ((‖scalarEllipticOperator Ω g‖ + 1) * (‖S‖ + 1) ^ 2))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  let ε : ℝ := c * α / 2
  have hε_pos : 0 < ε := by positivity
  let F : Euclid2 → ℝ := fun x ↦ g x * lam₀ - k x
  have hF_cont : ContinuousAt F x₀ :=
    (((hg_cont.mul continuousOn_const).sub hk_cont).mono subset_closure).continuousAt
      (Ω.isOpen.mem_nhds hx₀)
  have hgx₀_pos : 0 < g x₀ := lt_of_lt_of_le hc_pos (hc x₀ (subset_closure hx₀))
  have hFx₀ : F x₀ = 0 := by
    dsimp only [F, lam₀]
    rw [mul_div_cancel₀ _ hgx₀_pos.ne', sub_self]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont ε hε_pos
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  obtain ⟨v, hv_supp, hv_norm⟩ :=
    exists_localized_unit_energy_testFunction hΩ hg_cont ⟨c, hc_pos, hc⟩ hx₀ hr_pos
  have h_upper : Real.sqrt (scalarEllipticPairing Ω g (T v) (T v)) ≤ ε / c := by
    refine sqrt_scalarEllipticPairing_residual_le hΩ hk_cont hg_cont hg hc_pos hc hε_pos.le
      (fun x hx ↦ ?_) hv_supp hv_norm
    have hdist : dist x x₀ < δ :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1) (half_lt_self hδ_pos)
    have hFx := hδ hdist
    rw [Real.dist_eq, hFx₀, sub_zero] at hFx
    exact hFx.le
  have h_low : α ≤ Real.sqrt (scalarEllipticPairing Ω g (T v) (T v)) :=
    sqrt_le_sqrt_scalarEllipticPairing_of_left_inv hΩ hg_cont hC₀_pos hC₀ T S hST v hv_norm
  have hε_div : ε / c = α / 2 := by
    dsimp only [ε]
    field_simp [hc_pos.ne']
  linarith

theorem ratio_mem_spectrum_of_mem_closure {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g))
    {x₀ : Euclid2} (hx₀ : x₀ ∈ closure (Ω : Set Euclid2)) :
    k x₀ / g x₀ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k g hg) := by
  obtain ⟨x, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp hx₀
  have h_within : Filter.Tendsto x Filter.atTop
      (nhdsWithin x₀ (closure (Ω : Set Euclid2))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Filter.Eventually.of_forall fun n ↦ subset_closure (hx_mem n))
  have h_ratio_lim : Filter.Tendsto (fun n ↦ k (x n) / g (x n)) Filter.atTop
      (nhds (k x₀ / g x₀)) :=
    ((continuousOn_ratio hk_cont hg_cont hg_pos x₀ hx₀).tendsto).comp h_within
  exact (spectrum.isClosed (preconditionedEllipticOperator Ω k g hg)).mem_of_tendsto
    h_ratio_lim (Filter.Eventually.of_forall fun n ↦
      ratio_mem_spectrum_of_mem hΩ hk_cont hg_cont hg_pos hg (hx_mem n))

theorem image_ratio_closure_subset_spectrum {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g)) :
    (fun x ↦ k x / g x) '' closure (Ω : Set Euclid2) ⊆
      spectrum ℝ (preconditionedEllipticOperator Ω k g hg) := by
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact ratio_mem_spectrum_of_mem_closure hΩ hk_cont hg_cont hg_pos hg hx₀

/-! ### Main Spectral Characterizations (Theorems 3.1 and 2.1) -/

/-- **Theorem 3.1** (Spectrum of the infinite-dimensional preconditioned operator
$\mathcal{B}^{-1}\mathcal{A}$): on a bounded, connected open domain $\Omega \subset \mathbb{R}^2$,
for scalar functions $k, g$ that are continuous on $\overline{\Omega}$ with $g$ uniformly
positive on $\overline{\Omega}$, the spectrum of $\mathcal{B}_g^{-1}\mathcal{A}_k$ equals the
closed interval $[\inf_{x \in \overline{\Omega}} k(x)/g(x),\,
\sup_{x \in \overline{\Omega}} k(x)/g(x)]$. -/
theorem preconditioned_elliptic_operator_spectrum {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hΩ_conn : IsConnected (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2)))
    (hg : IsCoercive (scalarEllipticOperator Ω g)) :
    spectrum ℝ (preconditionedEllipticOperator Ω k g hg) =
      Set.Icc (sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)))
        (sSup ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2))) := by
  apply Set.Subset.antisymm
  · exact spectrum_preconditionedEllipticOperator_subset_Icc hΩ hk_cont hg_cont hg_pos hg
  · let I := (fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)
    have hratio_cont := continuousOn_ratio hk_cont hg_cont hg_pos
    have hcomp : IsCompact I := hΩ.isCompact_closure.image_of_continuousOn hratio_cont
    have hconn : IsConnected I := hΩ_conn.closure.image _ hratio_cont
    have hIcc_sub : Set.Icc (sInf I) (sSup I) ⊆ I :=
      hconn.isPreconnected.Icc_subset (hcomp.sInf_mem hconn.nonempty)
        (hcomp.sSup_mem hconn.nonempty)
    exact hIcc_sub.trans (image_ratio_closure_subset_spectrum hΩ hk_cont hg_cont hg_pos hg)

/-- Under the standing uniform positivity assumption on both $k$ and $g$, the lower spectral
endpoint $\inf_{x \in \overline{\Omega}} k(x)/g(x)$ is strictly positive. -/
theorem sInf_ratio_pos_of_isUniformlyPositiveOn {Ω : Opens Euclid2} {k g : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hΩ_ne : (Ω : Set Euclid2).Nonempty)
    (hk_pos : IsUniformlyPositiveOn k (closure (Ω : Set Euclid2)))
    (hg_cont : ContinuousOn g (closure (Ω : Set Euclid2)))
    (hg_pos : IsUniformlyPositiveOn g (closure (Ω : Set Euclid2))) :
    0 < sInf ((fun x ↦ k x / g x) '' closure (Ω : Set Euclid2)) := by
  obtain ⟨ck, hck_pos, hck⟩ := hk_pos
  obtain ⟨cg, hcg_pos, hcg⟩ := hg_pos
  have hcomp_g : IsCompact (g '' closure (Ω : Set Euclid2)) :=
    hΩ.isCompact_closure.image_of_continuousOn hg_cont
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  let Mg : ℝ := sSup (g '' closure (Ω : Set Euclid2))
  have hMg_pos : 0 < Mg :=
    lt_of_lt_of_le hcg_pos
      ((hcg x₀ (subset_closure hx₀)).trans
        (le_csSup hcomp_g.bddAbove ⟨x₀, subset_closure hx₀, rfl⟩))
  refine lt_of_lt_of_le (div_pos hck_pos hMg_pos)
    (le_csInf ⟨k x₀ / g x₀, x₀, subset_closure hx₀, rfl⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hgx_pos : 0 < g x := lt_of_lt_of_le hcg_pos (hcg x hx)
  have hgx_le : g x ≤ Mg := le_csSup hcomp_g.bddAbove ⟨x, hx, rfl⟩
  calc
    ck / Mg ≤ ck / g x := div_le_div_of_nonneg_left hck_pos.le hgx_pos hgx_le
    _ ≤ k x / g x := div_le_div_of_nonneg_right (hck x hx) hgx_pos.le

/-- **Theorem 2.1** (Spectrum of the Laplacian-preconditioned operator
$\mathcal{L}^{-1}\mathcal{A}$): on a bounded, connected open domain $\Omega \subset \mathbb{R}^2$,
for a continuous scalar coefficient $k$ on $\overline{\Omega}$, the spectrum of
$\mathcal{L}^{-1}\mathcal{A}_k$ equals $[\inf_{x \in \overline{\Omega}} k(x),\,
\sup_{x \in \overline{\Omega}} k(x)]$. -/
theorem laplacian_preconditioning_operator_spectrum {Ω : Opens Euclid2} {k : Euclid2 → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid2))
    (hΩ_conn : IsConnected (Ω : Set Euclid2))
    (hk_cont : ContinuousOn k (closure (Ω : Set Euclid2)))
    (hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1))) :
    spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL) =
      Set.Icc (sInf (k '' closure (Ω : Set Euclid2)))
        (sSup (k '' closure (Ω : Set Euclid2))) := by
  have h := preconditioned_elliptic_operator_spectrum hΩ hΩ_conn hk_cont
    (g := fun _ ↦ 1) continuousOn_const ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩ hL
  simpa only [div_one] using h

end Papers.arxiv_2103_00849
