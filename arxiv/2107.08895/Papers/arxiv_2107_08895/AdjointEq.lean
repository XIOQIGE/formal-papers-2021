module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2107_08895.Equilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Adjoint Lagrangian and Adjoint State Equations (Section 3.5, Part 1)

Augmented Lagrangian `responsiveLagrangian`, Frechet/directional displacement derivatives of the
elastic weak form, and Lax--Milgram existence/uniqueness + compliance self-adjointness of the
adjoint state `λ* ∈ U₀` (`responsive.tex`, Section 3.5).

## Main declarations

* `Papers.«arxiv-2107.08895».responsiveLagrangian`,
  `Papers.«arxiv-2107.08895».responsiveLagrangian_eq_of_equilibrium`
  (`eq:lagangianResponsiveSensitivity`).
* `Papers.«arxiv-2107.08895».simpElasticBilin`, `Papers.«arxiv-2107.08895».regWeakForm_u_fderiv`,
  `Papers.«arxiv-2107.08895».regWeakForm_u_deriv`.
* `Papers.«arxiv-2107.08895».existsUnique_adjointState`,
  `Papers.«arxiv-2107.08895».adjointState`,
  `Papers.«arxiv-2107.08895».adjointState_compliance_eq` (`eq:adjointresponsiveSensitivity`).

## Source correspondence

* `responsive.tex`, Section 3.5
  (`eq:lagangianResponsiveSensitivity`, `eq:adjointresponsiveSensitivity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Adjoint Lagrangian (`eq:lagangianResponsiveSensitivity`) -/

section Lagrangian

variable {d : ℕ} (D : ElasticDomain d) (F : FilterKernel d)

/-- Augmented adjoint Lagrangian
`ℒ(φ, u₁, u₂, λ₁, λ₂) = ℱ(φ, u₁, u₂) + Q_f(φ, u₁, λ₁, S₁) + Q_f(φ, u₂, λ₂, S₂)`
(`eq:lagangianResponsiveSensitivity`, `responsive.tex:487`). -/
def responsiveLagrangian (p : ℝ) (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (φ : DensityField D) (u₁ u₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (lam₁ lam₂ : D.TestSpace) : ℝ :=
  obj φ u₁ u₂ +
    regWeakForm D F p C_s C_r₁ epsStar₁ f φ u₁ (lam₁ : TauCeti.PDE.SobolevH1Vec D.dom) +
    regWeakForm D F p C_s C_r₂ epsStar₂ f φ u₂ (lam₂ : TauCeti.PDE.SobolevH1Vec D.dom)

theorem responsiveLagrangian_def (p : ℝ) (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (φ : DensityField D) (u₁ u₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (lam₁ lam₂ : D.TestSpace) :
    responsiveLagrangian D F p C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f obj φ u₁ u₂ lam₁ lam₂ =
      obj φ u₁ u₂ +
        regWeakForm D F p C_s C_r₁ epsStar₁ f φ u₁ (lam₁ : TauCeti.PDE.SobolevH1Vec D.dom) +
        regWeakForm D F p C_s C_r₂ epsStar₂ f φ u₂ (lam₂ : TauCeti.PDE.SobolevH1Vec D.dom) := by
  rfl

/-- At equilibrium states `u₁, u₂` solving the weak forms, `ℒ(φ, u₁, u₂, λ₁, λ₂) = ℱ(φ, u₁, u₂)`
for all test fields `λ₁, λ₂ ∈ U₀`. -/
theorem responsiveLagrangian_eq_of_equilibrium (p : ℝ) (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f : D.TractionSpace)
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (φ : DensityField D) (u₁ u₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    (hu₁ : ∀ v : D.TestSpace,
      regWeakForm D F p C_s C_r₁ epsStar₁ f φ u₁ (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0)
    (hu₂ : ∀ v : D.TestSpace,
      regWeakForm D F p C_s C_r₂ epsStar₂ f φ u₂ (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0)
    (lam₁ lam₂ : D.TestSpace) :
    responsiveLagrangian D F p C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f obj φ u₁ u₂ lam₁ lam₂ =
      obj φ u₁ u₂ := by
  rw [responsiveLagrangian_def, hu₁ lam₁, hu₂ lam₂, add_zero, add_zero]

end Lagrangian

/-! ### 2. Partial Derivative in Displacement `u` and Adjoint Equations -/

section AdjointEquations

variable {d : ℕ} (D : ElasticDomain d)

/-- Continuous bilinear elasticity form `a_φ(u, v)` associated with filtered SIMP weights
`(1 - (F*φ)^p, (F*φ)^p)`. -/
def simpElasticBilin (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    TauCeti.PDE.SobolevH1Vec D.dom →L[ℝ] TauCeti.PDE.SobolevH1Vec D.dom →L[ℝ] ℝ :=
  have hb := simpWeight_bounds D F hp hφ
  weightedElasticBilin D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable
    (Eventually.of_forall hb.2.1)

@[simp]
theorem simpElasticBilin_apply (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    simpElasticBilin D F hp C_s C_r hφ u v =
      weightedHookePairing C_s.tensor (simpStructWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) := by
  dsimp only [simpElasticBilin]
  exact weightedElasticBilin_apply D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one _
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable _ u v

/-- Symmetry of `simpElasticBilin`. -/
theorem simpElasticBilin_symm (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    simpElasticBilin D F hp C_s C_r hφ u v = simpElasticBilin D F hp C_s C_r hφ v u := by
  simp only [simpElasticBilin_apply D F hp C_s C_r hφ]
  rw [weightedHookePairing_comm (Elasticity.isHookeTensor_iff.mp C_s.isHooke).2,
    weightedHookePairing_comm (Elasticity.isHookeTensor_iff.mp C_r.isHooke).2]

private lemma real_regWeakForm_bilin_sub (rw ww bil s r pr tr sub : ℝ)
    (h1 : rw = ww) (h2 : ww = s + sub - tr) (h3 : bil = s + r) (h4 : sub = r - pr) :
    rw = bil - pr - tr := by linarith

/-- `regWeakForm` expressed via `simpElasticBilin`, prestress, and traction functionals. -/
theorem regWeakForm_eq_bilin_sub (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    regWeakForm D F p C_s C_r epsStar f φ u v =
      simpElasticBilin D F hp C_s C_r hφ u v -
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ) epsStar
          (TauCeti.PDE.sobolevSymmStrainL v) -
        D.tractionFunctional f v := by
  have hb := simpWeight_bounds D F hp hφ
  have hsub : weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
        (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ) epsStar
          (TauCeti.PDE.sobolevSymmStrainL v) := by
    let B := weightedHookeBilin (Ω := D.dom) C_r
      (continuous_simpRespWeight D F hp φ).aestronglyMeasurable
      zero_le_one (Eventually.of_forall hb.2.1)
    have h1 := DFunLike.congr_fun
      (map_sub B (TauCeti.PDE.sobolevSymmStrainL u) epsStar) (TauCeti.PDE.sobolevSymmStrainL v)
    simpa only [B, weightedHookeBilin_apply, sub_apply] using h1
  exact real_regWeakForm_bilin_sub _ _ _ _ _ _ _ _
    (regWeakForm_def D F p C_s C_r epsStar f φ u v)
    (weightedWeakForm_def D C_s C_r (simpStructWeight D F p φ)
      (simpRespWeight D F p φ) epsStar f u v)
    (simpElasticBilin_apply D F hp C_s C_r hφ u v)
    hsub

theorem simpElasticBilin_coercive_of_korn (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    {cK : ℝ} (_hcK : 0 < cK)
    (hkorn : ∀ v : D.TestSpace,
      cK * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2)
    (v : D.TestSpace) :
    min C_s.lowerBound C_r.lowerBound * cK *
        ‖(v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 ≤
      simpElasticBilin D F hp C_s C_r hφ
        (v : TauCeti.PDE.SobolevH1Vec D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) := by
  have hb := simpWeight_bounds D F hp hφ
  have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
    (isSymmStrain_sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom))
  rw [one_mul] at hge
  have hk := hkorn v
  rw [← Submodule.norm_coe v] at hk
  have hm0 : 0 ≤ min C_s.lowerBound C_r.lowerBound := le_min C_s.lower_pos.le C_r.lower_pos.le
  rw [simpElasticBilin_apply]
  calc _ = min C_s.lowerBound C_r.lowerBound *
          (cK * ‖(v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2) := by ring
    _ ≤ min C_s.lowerBound C_r.lowerBound *
          ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hk hm0
    _ ≤ _ := hge

private lemma isCoercive_bilin_bilinearComp_subtypeL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    {c : ℝ} (hc_pos : 0 < c)
    (hcoerc : ∀ v : V, c * ‖(v : E)‖ ^ 2 ≤ B (v : E) (v : E)) :
    IsCoercive (B.bilinearComp V.subtypeL V.subtypeL) := by
  refine ⟨c, hc_pos, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
    mul_assoc, ← sq]
  simpa only [Submodule.norm_coe] using hcoerc v

private lemma isCoercive_simpElasticBilin_subspace (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    IsCoercive
      ((simpElasticBilin D F hp C_s C_r hφ).bilinearComp
        D.testSubmodule.subtypeL D.testSubmodule.subtypeL) := by
  obtain ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  have hm0 : 0 < min C_s.lowerBound C_r.lowerBound := lt_min C_s.lower_pos C_r.lower_pos
  exact isCoercive_bilin_bilinearComp_subtypeL D.testSubmodule
    (simpElasticBilin D F hp C_s C_r hφ) (mul_pos hm0 hcK)
    (simpElasticBilin_coercive_of_korn D F hp C_s C_r hφ hcK hkorn)

/-- Frechet derivative of `u ↦ weightedWeakForm ... u v` is `weightedElasticBilin ... v`. -/
theorem weightedWeakForm_u_fderiv (C_s C_r : HookeModulus d) {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (v u : TauCeti.PDE.SobolevH1Vec D.dom) :
    HasFDerivAt (fun w ↦ weightedWeakForm D C_s C_r ws wr epsStar f w v)
      (weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd v) u := by
  let B := weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
  have hfun : ∀ w, weightedWeakForm D C_s C_r ws wr epsStar f w v =
      B v w - (weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar v +
        D.tractionFunctional f v) := fun w ↦ by
    rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
      weightedElasticBilin_symm D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd w v,
      sub_sub]
  exact ((B v).hasFDerivAt.sub_const _).congr_of_eventuallyEq (Eventually.of_forall hfun)

/-- Frechet derivative of `u ↦ regWeakForm ... φ u v` is `simpElasticBilin ... φ v`. -/
theorem regWeakForm_u_fderiv (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (v u : TauCeti.PDE.SobolevH1Vec D.dom) :
    HasFDerivAt (fun w ↦ regWeakForm D F p C_s C_r epsStar f φ w v)
      (simpElasticBilin D F hp C_s C_r hφ v) u := by
  have hfun : ∀ w, regWeakForm D F p C_s C_r epsStar f φ w v =
      simpElasticBilin D F hp C_s C_r hφ v w -
        (weightedHookePairing C_r.tensor (simpRespWeight D F p φ) epsStar
            (TauCeti.PDE.sobolevSymmStrainL v) +
          D.tractionFunctional f v) := fun w ↦ by
    rw [regWeakForm_eq_bilin_sub D F hp C_s C_r epsStar f hφ w v,
      simpElasticBilin_symm D F hp C_s C_r hφ w v, sub_sub]
  exact ((simpElasticBilin D F hp C_s C_r hφ v).hasFDerivAt.sub_const _).congr_of_eventuallyEq
    (Eventually.of_forall hfun)

/-- Directional derivative of `u ↦ regWeakForm ... φ u v` along `du` as an explicit weighted
Hooke pairing. -/
theorem regWeakForm_u_deriv (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (v u du : TauCeti.PDE.SobolevH1Vec D.dom) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ regWeakForm D F p C_s C_r epsStar f φ (u + τ • du) v)
      (weightedHookePairing C_s.tensor (simpStructWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL du) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL du) (TauCeti.PDE.sobolevSymmStrainL v)) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • du) du t := by
    simpa using ((hasDerivAt_id t).smul_const du).const_add u
  have hcomp := (regWeakForm_u_fderiv D F hp C_s C_r epsStar f hφ v (u + t • du)).comp_hasDerivAt
    t hline
  have hderiv : simpElasticBilin D F hp C_s C_r hφ v du =
      weightedHookePairing C_s.tensor (simpStructWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL du) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL du) (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [simpElasticBilin_symm D F hp C_s C_r hφ v du, simpElasticBilin_apply]
  simpa only [Function.comp_def, ← hderiv] using hcomp

/-- Lax--Milgram existence and uniqueness of the adjoint state `λ* ∈ U₀` solving
`F_u(v) + a_φ(λ*, v) = 0` for all `v ∈ U₀` (`eq:adjointresponsiveSensitivity`). -/
theorem existsUnique_adjointState (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (F_u : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom)) :
    ∃! lam : D.TestSpace, ∀ v : D.TestSpace,
      F_u (v : TauCeti.PDE.SobolevH1Vec D.dom) +
        simpElasticBilin D F hp C_s C_r hφ (lam : TauCeti.PDE.SobolevH1Vec D.dom)
          (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
  let Bsub := (simpElasticBilin D F hp C_s C_r hφ).bilinearComp
    D.testSubmodule.subtypeL D.testSubmodule.subtypeL
  have hcoerc : IsCoercive Bsub := isCoercive_simpElasticBilin_subspace D F hp C_s C_r hφ
  let ℓsub : StrongDual ℝ D.TestSpace := (-F_u).comp D.testSubmodule.subtypeL
  obtain ⟨lam, hlam, huniq⟩ := hcoerc.existsUnique_forall_eq ℓsub
  refine ⟨lam, fun v ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · have hv := hlam v
    simp only [Bsub, ℓsub, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, neg_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply] at hv
    linarith only [hv]
  · refine huniq lam' fun v ↦ ?_
    have hv := hlam' v
    simp only [Bsub, ℓsub, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, neg_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply]
    linarith only [hv]

/-- Unique adjoint state `λ* ∈ U₀` solving `F_u(v) + a_φ(λ*, v) = 0` for all `v ∈ U₀`. -/
def adjointState (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (F_u : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom)) : D.TestSpace :=
  (existsUnique_adjointState D F hp C_s C_r hφ F_u).choose

theorem adjointState_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (F_u : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom)) :
    adjointState D F hp C_s C_r hφ F_u =
      (existsUnique_adjointState D F hp C_s C_r hφ F_u).choose := by rfl

theorem adjointState_spec (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (F_u : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom)) (v : D.TestSpace) :
    F_u (v : TauCeti.PDE.SobolevH1Vec D.dom) +
      simpElasticBilin D F hp C_s C_r hφ
        (adjointState D F hp C_s C_r hφ F_u : TauCeti.PDE.SobolevH1Vec D.dom)
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 :=
  (existsUnique_adjointState D F hp C_s C_r hφ F_u).choose_spec.1 v

theorem adjointState_unique (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (F_u : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom)) {lam : D.TestSpace}
    (hlam : ∀ v : D.TestSpace,
      F_u (v : TauCeti.PDE.SobolevH1Vec D.dom) +
        simpElasticBilin D F hp C_s C_r hφ (lam : TauCeti.PDE.SobolevH1Vec D.dom)
          (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    lam = adjointState D F hp C_s C_r hφ F_u :=
  (existsUnique_adjointState D F hp C_s C_r hφ F_u).choose_spec.2 lam hlam

theorem regEquilibrium_zero_mem (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (f : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    regEquilibrium D F hp C_s C_r 0 f 0 hφ ∈ D.testSubmodule := by
  have hadm := (regEquilibrium_spec D F hp C_s C_r 0 f 0 hφ).1
  rw [ElasticDomain.inAdmissibleDisp_iff, sub_zero] at hadm
  exact hadm

private lemma weightedHookePairing_zero_left_adj (C : Elasticity.FourthOrderTensor (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (B : L2TensorField D.dom) :
    weightedHookePairing C w 0 B = 0 := by
  rw [weightedHookePairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ i j : Fin d, ((0 : L2TensorField D.dom) i j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] 0 := fun i j ↦
    Lp.coeFn_zero ℝ 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))
  filter_upwards [ae_all_iff.mpr fun q : Fin d × Fin d ↦ h0 q.1 q.2] with x hx
  have hat : L2TensorField.atPoint (0 : L2TensorField D.dom) x = 0 := by
    ext i j
    simpa only [L2TensorField.atPoint_apply, Matrix.zero_apply, Pi.zero_apply] using hx (i, j)
  rw [hat, Elasticity.applyMatrix_zero_right, inner_zero_left, mul_zero, Pi.zero_apply]

private lemma bilin_neg_smul_add_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : StrongDual ℝ E)
    (r : ℝ) (u_sub v : V)
    (hu : B (u_sub : E) (v : E) - ℓ (v : E) = 0) :
    (r • ℓ) (v : E) + B ((-(r • u_sub) : V) : E) (v : E) = 0 := by
  have hcoe : ((-(r • u_sub) : V) : E) = -(r • (u_sub : E)) := by
    simp only [Submodule.coe_neg, SetLike.val_smul]
  have hB : B (-(r • (u_sub : E))) (v : E) = -(r * B (u_sub : E) (v : E)) := by
    rw [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul]
  have hℓ : (r • ℓ) (v : E) = r * ℓ (v : E) := by
    rw [smul_apply, smul_eq_mul]
  rw [hcoe, hB, hℓ, show ℓ (v : E) = B (u_sub : E) (v : E) from (sub_eq_zero.mp hu).symm]
  ring

private lemma adjointState_compliance_eq_aux (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (f : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (r : ℝ) (u_sub : D.TestSpace)
    (hu_weak : ∀ v : D.TestSpace,
      regWeakForm D F p C_s C_r 0 f φ (u_sub : TauCeti.PDE.SobolevH1Vec D.dom)
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    adjointState D F hp C_s C_r hφ (r • D.tractionFunctional f) = -(r • u_sub) := by
  symm
  refine adjointState_unique D F hp C_s C_r hφ (r • D.tractionFunctional f) fun v ↦ ?_
  have hweak := hu_weak v
  have hwb := regWeakForm_eq_bilin_sub D F hp C_s C_r 0 f hφ
    (u_sub : TauCeti.PDE.SobolevH1Vec D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom)
  have hpr : weightedHookePairing C_r.tensor (simpRespWeight D F p φ) 0
      (TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)) = 0 :=
    weightedHookePairing_zero_left_adj D C_r.tensor (simpRespWeight D F p φ) _
  rw [hweak, hpr, sub_zero] at hwb
  exact bilin_neg_smul_add_eq_zero D.testSubmodule (simpElasticBilin D F hp C_s C_r hφ)
    (D.tractionFunctional f) r u_sub v hwb.symm

/-- Self-adjointness for compliance: when `u₀ = 0`, `ε* = 0`, and `F_u = r • ℓ_f`,
`λ* = -(r • u_sub)` in `U₀`. -/
theorem adjointState_compliance_eq (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (f : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (r : ℝ) :
    let u_sub : D.TestSpace :=
      ⟨regEquilibrium D F hp C_s C_r 0 f 0 hφ, regEquilibrium_zero_mem D F hp C_s C_r f hφ⟩
    adjointState D F hp C_s C_r hφ (r • D.tractionFunctional f) = -(r • u_sub) := by
  intro u_sub
  exact adjointState_compliance_eq_aux D F hp C_s C_r f hφ r u_sub
    (regEquilibrium_spec D F hp C_s C_r 0 f 0 hφ).2

theorem coe_adjointState_compliance_eq (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (f : D.TractionSpace) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (r : ℝ) :
    (adjointState D F hp C_s C_r hφ (r • D.tractionFunctional f) :
        TauCeti.PDE.SobolevH1Vec D.dom) =
      -(r • regEquilibrium D F hp C_s C_r 0 f 0 hφ) := by
  have h := congrArg (fun x : D.TestSpace ↦ (x : TauCeti.PDE.SobolevH1Vec D.dom))
    (adjointState_compliance_eq D F hp C_s C_r f hφ r)
  simpa only [Submodule.coe_neg, SetLike.val_smul] using h

end AdjointEquations

end Papers.arxiv_2107_08895
