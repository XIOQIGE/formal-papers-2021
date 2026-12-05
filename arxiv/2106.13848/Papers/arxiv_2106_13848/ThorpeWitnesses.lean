module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13848.TopologicalThorpe
public import TauCeti.Geometry.Manifold.Orientation.Sphere

import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Intended-Domain Witnesses and Independence of Generalized Thorpe Inequalities

Lean 4 formalization (under standard Lean axioms) of non-vacuity and independence witnesses for
Section 3.2 (Remark `lines 209–212`) of Brian Klatt, *A Generalization of Thorpe's Inequality*
(`main.tex`, `arXiv:2106.13848v1`).

## Main declarations (in `Papers.arxiv_2106_13848`)

* `euclideanSpace_four_thorpe_equality`: flat `ℝ⁴` (`k = 1`) witness where Euler and Pontryagin
  densities both vanish and equality holds at every point.
* `sphere_four_hitchin_thorpe_witness`: round `S⁴` witness where `R⁺₋ = 0` everywhere, `p_1 = 0`,
  `χ(S⁴) = 2`, and `|p_1(S⁴)| < 2 * χ(S⁴)` strictly.
* `s4_bundle_separates_generalized_thorpe`: witness showing `\eqref{GThorpe1}` and
  `\eqref{GThorpe2}` are independent on non-Levi-Civita metric-compatible connections, constructed
  on the trivial rank-`4` oriented Riemannian bundle over `S⁴` via `d + (x₁ dx₂ + x₃ dx₄) ⊗ J₋`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`lines 74–77`) and
Section 3.2 Remark (`lines 209–212`):
* Flat and round-sphere witnesses: `euclideanSpace_four_thorpe_equality`,
  `sphere_four_hitchin_thorpe_witness`.
* Independence of `\eqref{GThorpe1}` and `\eqref{GThorpe2}`:
  `s4_bundle_separates_generalized_thorpe`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

local instance instFactFinrankEuclideanFive :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 4

/-! ### Non-Vacuity Witnesses on `ℝ⁴` and `S⁴` -/

section ManifoldWitnesses

/-- Flat `ℝ⁴` witness (`k = 1`): all curvature densities vanish and equality holds at every point.
-/
theorem euclideanSpace_four_thorpe_equality (x : EuclideanSpace ℝ (Fin 4)) :
    let oM : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
        (Fin 4) :=
      Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        finrank_euclideanSpace_fin.symm
    let hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    |pontryaginDensity (ξ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4))) hdim 1 oM x| = 0 ∧
      eulerDensity (k := 1) (ξ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection _)
        oM oM.toVectorBundleOrientation hdim x = 0 := by
  intro oM hdim
  have he : eulerDensity (k := 1) (ξ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection _)
      oM oM.toVectorBundleOrientation hdim x = 0 :=
    (eulerDensity_tangent_eq_chernGaussBonnetDensity (k := 1) hdim oM x).trans
      (TauCeti.chernGaussBonnetDensity_normedSpace_eq_zero
        (EuclideanSpace ℝ (Fin 4)) (r := 2) (by decide) hdim x)
  have hp : pontryaginDensity (ξ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))) hdim 1 oM x = 0 := by
    rw [pontryaginDensity_tangent_one_eq_firstPontryaginDensity hdim oM x]
    have h1 := TauCeti.hirzebruchLDensity_one 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) hdim oM x
    have h0 := TauCeti.chernWeilGenusDensity_eq_zero_of_curvatureTensor_eq_zero
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) (k := 1) le_rfl hdim oM
      (TauCeti.hirzebruchLSeries ℚ)
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x)
    rw [TauCeti.hirzebruchLDensity_def, h0] at h1
    linarith
  simp [hp, he]

private lemma doubleForm_hodgeStar_eq_self_of_eval_eq_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)]
    (h22 : 2 + 2 = finrank ℝ V) (T : DifferentialGeometry.DoubleForm ℝ V 2 2)
    (heval : ∀ u w : Fin 2 → V, T.eval u w = ⟪ιMulti ℝ 2 u, ιMulti ℝ 2 w⟫) :
    DifferentialGeometry.DoubleForm.hodgeStar h22 h22 T = T := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out (p := finrank ℝ V = 4)))
  have hT : T = ∑ s : Set.powersetCard (Fin 4) 2,
      b.toBasis.exteriorPower 2 s ⊗ₜ[ℝ] b.toBasis.exteriorPower 2 s := by
    refine BiForm.ext_eval fun u w ↦ ?_
    rw [heval u w, BiForm.eval_sum]
    have hu : ∀ s,
        BiForm.eval (b.toBasis.exteriorPower 2 s ⊗ₜ[ℝ] b.toBasis.exteriorPower 2 s) u w =
          ⟪ιMulti ℝ 2 u, b.exteriorPower 2 s⟫ * ⟪b.exteriorPower 2 s, ιMulti ℝ 2 w⟫ := by
      intro s
      rw [BiForm.eval_tmul, real_inner_comm (ιMulti ℝ 2 u) (b.toBasis.exteriorPower 2 s),
        ← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis]
    simp_rw [hu, (b.exteriorPower 2).sum_inner_mul_inner (ιMulti ℝ 2 u) (ιMulti ℝ 2 w)]
  rw [hT, DifferentialGeometry.DoubleForm.hodgeStar_eq_biForm_hodgeStar b.toBasis.orientation
    h22 h22]
  change (BiForm.hodgeStar b.toBasis.orientation b.toBasis.orientation h22 h22).toLinearMap _ = _
  rw [map_sum]
  have hterm (s : Set.powersetCard (Fin 4) 2) :
      (BiForm.hodgeStar b.toBasis.orientation b.toBasis.orientation h22 h22).toLinearMap
          (b.toBasis.exteriorPower 2 s ⊗ₜ[ℝ] b.toBasis.exteriorPower 2 s) =
        b.toBasis.exteriorPower 2
            (Set.powersetCard.compl (by decide : 2 + 2 = Fintype.card (Fin 4)) s) ⊗ₜ[ℝ]
          b.toBasis.exteriorPower 2
            (Set.powersetCard.compl (by decide : 2 + 2 = Fintype.card (Fin 4)) s) := by
    rw [LinearEquiv.coe_toLinearMap, BiForm.hodgeStar_tmul,
      b.toBasis.orientation.hodgeStar_basis b rfl h22 s]
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    rcases Int.units_eq_one_or (Set.powersetCard.sign s) with hs | hs <;> · rw [hs]; norm_num
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  exact (Set.powersetCard.compl (by decide : 2 + 2 = Fintype.card (Fin 4))).sum_comp
    (fun s ↦ b.toBasis.exteriorPower 2 s ⊗ₜ[ℝ] b.toBasis.exteriorPower 2 s)

private lemma curvaturePowerPosNeg_sphere_four_eq_zero {E₅ : Type*} [NormedAddCommGroup E₅]
    [InnerProductSpace ℝ E₅] [Fact (finrank ℝ E₅ = 4 + 1)]
    (oM : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : E₅) 1) (Fin 4))
    (hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) (x : Metric.sphere (0 : E₅) 1) :
    curvaturePowerPosNeg (k := 1) (ξ := TangentSpace (𝓡 4))
      (CovariantDerivative.leviCivitaConnection (𝓡 4) (Metric.sphere (0 : E₅) 1))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4))
      oM oM.toVectorBundleOrientation hdim x = 0 := by
  let _ := oM.fact_finrank_tangentSpace x
  have h22 : 2 + 2 = finrank ℝ (TangentSpace (𝓡 4) x) :=
    finrank_tangentSpace_four_mul (k := 1) oM x
  have hiff := curvaturePower_hodgeStar_eq_self_iff (k := 1) (ξ := TangentSpace (𝓡 4))
    (CovariantDerivative.leviCivitaConnection (𝓡 4) (Metric.sphere (0 : E₅) 1))
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4))
    oM oM.toVectorBundleOrientation hdim x
  dsimp only at hiff
  refine (hiff.mp ?_).1
  have hbridge :
      @BiForm.hodgeStar (TangentSpace (𝓡 4) x) (TangentSpace (𝓡 4) x) _ _ _ _ _ _ 4 4
        (oM.fact_finrank_tangentSpace x)
        ⟨(finrank_fiber_eq (F := EuclideanSpace ℝ (Fin 4)) x).trans hdim⟩
        (oM.orientationAt x) (oM.toVectorBundleOrientation x) 2 2 2 2
        (finrank_tangentSpace_four_mul (k := 1) oM x)
        (finrank_fiber_four_mul (k := 1) hdim x) =
      DifferentialGeometry.DoubleForm.hodgeStar h22 h22 :=
    (congrArg (fun o ↦ BiForm.hodgeStar (oM.orientationAt x) o h22 h22)
      (Manifold.Orientation.toVectorBundleOrientation_apply oM x)).trans
      (DifferentialGeometry.DoubleForm.hodgeStar_eq_biForm_hodgeStar
        (oM.orientationAt x) h22 h22).symm
  refine (LinearEquiv.congr_fun hbridge _).trans ?_
  have heval (u w : Fin 2 → TangentSpace (𝓡 4) x) :
      (curvaturePower (ξ := TangentSpace (𝓡 4))
        (CovariantDerivative.leviCivitaConnection (𝓡 4) (Metric.sphere (0 : E₅) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4)) 1 x).eval u w =
      ⟪ιMulti ℝ 2 u, ιMulti ℝ 2 w⟫ := by
    rw [curvaturePower_def,
      ← BiForm.ofEq_refl (Nat.mul_one 2) (Nat.mul_one 2)
        ((curvatureBiForm (ξ := TangentSpace (𝓡 4))
          (CovariantDerivative.leviCivitaConnection (𝓡 4) (Metric.sphere (0 : E₅) 1))
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4)) x).wedgePow 1),
      BiForm.wedgePow_one,
      curvatureBiForm_sphere_eval (E := E₅) (k := 1) x u w]
  exact doubleForm_hodgeStar_eq_self_of_eval_eq_inner h22 _ heval

/-- On the round `4`-sphere `S⁴`, the Levi-Civita curvature `(2, 2)`-double form satisfies
`(R)⁺₋ = 0` everywhere, realizing strict Hitchin–Thorpe inequality `0 = |p_1(S⁴)| < 2 * χ(S⁴) = 4`.
-/
theorem sphere_four_hitchin_thorpe_witness :
    let oM : Manifold.Orientation (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Fin 4) :=
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation
    let hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      curvaturePowerPosNeg (k := 1) (ξ := TangentSpace (𝓡 4))
        (CovariantDerivative.leviCivitaConnection (𝓡 4)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 4))
        oM oM.toVectorBundleOrientation hdim x = 0) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      firstPontryaginDensity (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) hdim oM x
        ∂riemannianVolume (𝓡 4)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) = 0) ∧
    (deRhamEulerChar (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) = 2) ∧
    |∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      firstPontryaginDensity (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) hdim oM x
        ∂riemannianVolume (𝓡 4)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)| <
      2 * (deRhamEulerChar (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) : ℝ) := by
  dsimp only
  have hvan := curvaturePowerPosNeg_sphere_four_eq_zero
    (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation
    finrank_euclideanSpace_fin
  have hp0 : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ↦
      firstPontryaginDensity (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) finrank_euclideanSpace_fin
        (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation x) =
      0 := by
    let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 * 1 + 1) :=
      instFactFinrankEuclideanFive
    ext x
    have h1 := TauCeti.hirzebruchLDensity_one (𝓡 4)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) finrank_euclideanSpace_fin
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation x
    rw [show (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) =
          finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 * 1) from rfl,
      TauCeti.hirzebruchLDensity_sphere_eq_zero
        (E := EuclideanSpace ℝ (Fin 5)) (k := 1) _ x le_rfl] at h1
    simp only [Pi.zero_apply]
    linarith
  have hchi : deRhamEulerChar (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) = 2 :=
    TauCeti.deRhamEulerChar_sphere_even (by omega) (by decide)
  refine ⟨fun x ↦ by convert hvan x, by simp [hp0], hchi, ?_⟩
  simp [hp0, hchi]

end ManifoldWitnesses

/-! ### Independence of `\eqref{GThorpe1}` and `\eqref{GThorpe2}` on a Rank-4 Bundle over `S⁴` -/

section SeparationWitness

private def skewJ4Fun (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  (-v 1) • e 0 + (v 0) • e 1 + (v 3) • e 2 + (-v 2) • e 3

private def skewJ4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := skewJ4Fun
      map_add' := fun u v ↦ by
        simp only [skewJ4Fun, PiLp.add_apply, neg_add, add_smul]
        abel
      map_smul' := fun c v ↦ by
        simp only [skewJ4Fun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg,
          smul_add, smul_smul] }

private lemma inner_skewJ4 (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪skewJ4 u, v⟫ = -u 1 * v 0 + u 0 * v 1 + u 3 * v 2 - u 2 * v 3 := by
  change ⟪skewJ4Fun u, v⟫ = _
  simp only [skewJ4Fun, inner_add_left, real_inner_smul_left]
  have hbas (i : Fin 4) : ⟪EuclideanSpace.basisFun (Fin 4) ℝ i, v⟫ = v i :=
    EuclideanSpace.basisFun_inner (Fin 4) ℝ v i
  rw [hbas 0, hbas 1, hbas 2, hbas 3]
  ring

private lemma inner_skewJ4_skew (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪skewJ4 u, v⟫ + ⟪u, skewJ4 v⟫ = 0 := by
  rw [real_inner_comm (skewJ4 v) u, inner_skewJ4, inner_skewJ4]
  ring

private lemma contMDiff_coordSphere {E₅ : Type*} [NormedAddCommGroup E₅] [InnerProductSpace ℝ E₅]
    [Fact (finrank ℝ E₅ = 4 + 1)] (a : E₅) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x : Metric.sphere (0 : E₅) 1 ↦ ⟪a, (x : E₅)⟫) :=
  (innerSL ℝ a).contMDiff.comp contMDiff_coe_sphere

private lemma contMDiff_twistOneForm_apply {E₅ : Type*} [NormedAddCommGroup E₅]
    [InnerProductSpace ℝ E₅] [Fact (finrank ℝ E₅ = 4 + 1)]
    (α : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x →L[ℝ] ℝ)
    (hα : ∀ (X : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) →
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x ↦ α x (X x)))
    (X : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x)
    (hX : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X))
    (σ : Metric.sphere (0 : E₅) 1 → EuclideanSpace ℝ (Fin 4))
    (hσ : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ σ) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) x (α x (X x) • skewJ4 (σ x))) := by
  intro x
  rw [contMDiffAt_section_iff]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
    (fun y ↦ ((fun z ↦ α z (X z)) • (⇑skewJ4 ∘ σ)) y) x
  exact ((hα X hX) x).smul ((skewJ4.contMDiff.comp hσ) x)

private def northOrthEquiv {E₅ : Type*} [NormedAddCommGroup E₅] [InnerProductSpace ℝ E₅]
    (e₅ : OrthonormalBasis (Fin 5) ℝ E₅) :
    let p₀ : Metric.sphere (0 : E₅) 1 := ⟨e₅ 0, by simp [e₅.orthonormal.1 0]⟩
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] (ℝ ∙ (p₀ : E₅))ᗮ := by
  intro p₀
  let e₄ := EuclideanSpace.basisFun (Fin 4) ℝ
  have hmem (v : EuclideanSpace ℝ (Fin 4)) :
      ∑ i : Fin 4, v i • e₅ i.succ ∈ (ℝ ∙ (p₀ : E₅))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [p₀, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp e₅.orthonormal]
    simp [eq_comm, Fin.succ_ne_zero]
  have hv_eq (v : EuclideanSpace ℝ (Fin 4)) : ∑ i : Fin 4, v i • e₄ i = v := by
    simpa only [e₄, EuclideanSpace.basisFun_inner] using e₄.sum_repr' v
  have hcoord (c : Fin 4 → ℝ) (j : Fin 4) : (∑ i : Fin 4, c i • e₄ i) j = c j := by
    rw [← EuclideanSpace.basisFun_inner (Fin 4) ℝ _ j]
    change ⟪e₄ j, ∑ i : Fin 4, c i • e₄ i⟫ = c j
    simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp e₄.orthonormal]
  have hnorm (v : EuclideanSpace ℝ (Fin 4)) :
      ‖(⟨∑ i : Fin 4, v i • e₅ i.succ, hmem v⟩ : (ℝ ∙ (p₀ : E₅))ᗮ)‖ = ‖v‖ := by
    rw [← Submodule.norm_coe, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 : ⟪∑ i : Fin 4, v i • e₅ i.succ, ∑ j : Fin 4, v j • e₅ j.succ⟫ =
        ∑ i : Fin 4, v i * v i := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp e₅.orthonormal, Fin.succ_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ⟪v, v⟫ = ∑ i : Fin 4, v i * v i := by
      conv_lhs => rw [← hv_eq v]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp e₄.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2]
  refine
    { toFun := fun v ↦ ⟨∑ i : Fin 4, v i • e₅ i.succ, hmem v⟩
      invFun := fun w ↦ ∑ i : Fin 4, ⟪e₅ i.succ, (w : E₅)⟫ • e₄ i
      map_add' := fun u v ↦ Subtype.ext (by
        rw [Submodule.coe_add]
        dsimp only
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.add_apply, add_smul])
      map_smul' := fun r v ↦ Subtype.ext (by
        rw [Submodule.coe_smul_of_tower]
        dsimp only
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply])
      left_inv := fun v ↦ by
        simp only [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp e₅.orthonormal,
          Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hv_eq v
      right_inv := fun w ↦ Subtype.ext (by
        have hw := e₅.sum_repr' (w : E₅)
        rw [Fin.sum_univ_succ] at hw
        have hw0 : ⟪e₅ 0, (w : E₅)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
        rw [hw0, zero_smul, zero_add] at hw
        dsimp only
        simp_rw [hcoord]
        exact hw)
      norm_map' := hnorm }

private lemma biForm_posNeg_tmul_parts {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Fact (finrank ℝ W = 4)]
    (oV : Orientation ℝ V (Fin 4)) (oW : Orientation ℝ W (Fin 4))
    (hV : 2 + 2 = finrank ℝ V) (hW : 2 + 2 = finrank ℝ W)
    (bV : OrthonormalBasis (Fin 4) ℝ V) (hbV : bV.toBasis.orientation = oV)
    (bW : OrthonormalBasis (Fin 4) ℝ W) (hbW : bW.toBasis.orientation = oW)
    (T : BiForm ℝ V W 2 2)
    (hT : T = (ιMulti ℝ 2 ![bV 0, bV 1] + ιMulti ℝ 2 ![bV 2, bV 3]) ⊗ₜ[ℝ]
      (-(ιMulti ℝ 2 ![bW 0, bW 1] - ιMulti ℝ 2 ![bW 2, bW 3]))) :
    BiForm.posPosPart oV oW hV hW T = 0 ∧
    BiForm.negPosPart oV oW hV hW T = 0 ∧
    BiForm.negNegPart oV oW hV hW T = 0 ∧
    ‖BiForm.posNegPart oV oW hV hW T‖ ^ 2 = 4 := by
  let uPlus : ⋀[ℝ]^2 V := ιMulti ℝ 2 ![bV 0, bV 1] + ιMulti ℝ 2 ![bV 2, bV 3]
  let wMinus : ⋀[ℝ]^2 W := ιMulti ℝ 2 ![bW 0, bW 1] - ιMulti ℝ 2 ![bW 2, bW 3]
  have hT' : T = uPlus ⊗ₜ[ℝ] (-wMinus) := hT
  have huPlus_star : oV.hodgeStar hV uPlus = uPlus := by
    have hstar_eq : oV.hodgeStar hV = bV.toBasis.orientation.hodgeStar hV :=
      congrArg (fun o : Orientation ℝ V (Fin 4) ↦ o.hodgeStar hV) hbV.symm
    have h01 : oV.hodgeStar hV (ιMulti ℝ 2 ![bV 0, bV 1]) = ιMulti ℝ 2 ![bV 2, bV 3] :=
      (LinearEquiv.congr_fun hstar_eq _).trans
        (bV.toBasis.orientation.hodgeStar_ιMulti_zero_one hV rfl)
    have h23 : oV.hodgeStar hV (ιMulti ℝ 2 ![bV 2, bV 3]) = ιMulti ℝ 2 ![bV 0, bV 1] := by
      rw [← h01, oV.hodgeStar_hodgeStar_of_even even_two hV]
    dsimp only [uPlus]
    rw [map_add, h01, h23, add_comm]
  have hwMinus_star : oW.hodgeStar hW (-wMinus) = -(-wMinus) := by
    have hstar_eq : oW.hodgeStar hW = bW.toBasis.orientation.hodgeStar hW :=
      congrArg (fun o : Orientation ℝ W (Fin 4) ↦ o.hodgeStar hW) hbW.symm
    have h01 : oW.hodgeStar hW (ιMulti ℝ 2 ![bW 0, bW 1]) = ιMulti ℝ 2 ![bW 2, bW 3] :=
      (LinearEquiv.congr_fun hstar_eq _).trans
        (bW.toBasis.orientation.hodgeStar_ιMulti_zero_one hW rfl)
    have h23 : oW.hodgeStar hW (ιMulti ℝ 2 ![bW 2, bW 3]) = ιMulti ℝ 2 ![bW 0, bW 1] := by
      rw [← h01, oW.hodgeStar_hodgeStar_of_even even_two hW]
    dsimp only [wMinus]
    rw [map_neg, map_sub, h01, h23]
    abel
  have huPlus_sd : oV.selfDualPart hV uPlus = uPlus := by
    rw [Orientation.selfDualPart_apply, huPlus_star, ← two_smul ℝ uPlus, smul_smul]; norm_num
  have huPlus_asd : oV.antiSelfDualPart hV uPlus = 0 := by
    rw [Orientation.antiSelfDualPart_apply, huPlus_star, sub_self, smul_zero]
  have hwMinus_sd : oW.selfDualPart hW (-wMinus) = 0 := by
    rw [Orientation.selfDualPart_apply, hwMinus_star, add_neg_cancel, smul_zero]
  have hwMinus_asd : oW.antiSelfDualPart hW (-wMinus) = -wMinus := by
    rw [Orientation.antiSelfDualPart_apply, hwMinus_star, sub_neg_eq_add,
      ← two_smul ℝ (-wMinus), smul_smul]; norm_num
  have huPlus_norm : ‖uPlus‖ ^ 2 = 2 := by
    dsimp only [uPlus]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      exteriorPower.inner_ιMulti_two, exteriorPower.inner_ιMulti_two,
      exteriorPower.inner_ιMulti_two, exteriorPower.inner_ιMulti_two]
    simp [orthonormal_iff_ite.mp bV.orthonormal]
    norm_num
  have hwMinus_norm : ‖-wMinus‖ ^ 2 = 2 := by
    rw [norm_neg, ← real_inner_self_eq_norm_sq]
    dsimp only [wMinus]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      exteriorPower.inner_ιMulti_two, exteriorPower.inner_ιMulti_two,
      exteriorPower.inner_ιMulti_two, exteriorPower.inner_ιMulti_two]
    simp [orthonormal_iff_ite.mp bW.orthonormal]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT', BiForm.posPosPart_tmul, huPlus_sd, hwMinus_sd, TensorProduct.tmul_zero]
  · rw [hT', BiForm.negPosPart_tmul, huPlus_asd, hwMinus_sd, TensorProduct.zero_tmul]
  · rw [hT', BiForm.negNegPart_tmul, huPlus_asd, hwMinus_asd, TensorProduct.zero_tmul]
  · rw [hT', BiForm.posNegPart_tmul, huPlus_sd, hwMinus_asd, ← real_inner_self_eq_norm_sq,
      TensorProduct.inner_tmul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      huPlus_norm, hwMinus_norm]
    norm_num

private lemma sphere_four_pointwise_densities_of_curvature {E₅ : Type*} [NormedAddCommGroup E₅]
    [InnerProductSpace ℝ E₅] [Fact (finrank ℝ E₅ = 4 + 1)]
    (oM : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : E₅) 1) (Fin 4))
    (oξ : VectorBundleOrientation (EuclideanSpace ℝ (Fin 4))
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))) (Fin 4))
    (hoξ : oξ = VectorBundleOrientation.trivial (Metric.sphere (0 : E₅) 1)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
    (hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)
    (cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))))
    [cov.ContMDiffCovariantDerivative ∞]
    (hcov : cov.IsMetricCompatible)
    (p₀ : Metric.sphere (0 : E₅) 1)
    (bM : OrthonormalBasis (Fin 4) ℝ (TangentSpace (𝓡 4) p₀))
    (hbM_orient : bM.toBasis.orientation = oM.orientationAt p₀)
    (hcurv_bM : ∀ (u₀ v₀ : TangentSpace (𝓡 4) p₀) (z : EuclideanSpace ℝ (Fin 4)),
      cov.curvatureTensor p₀ u₀ v₀ z =
        (⟪bM 0, u₀⟫ * ⟪bM 1, v₀⟫ - ⟪bM 0, v₀⟫ * ⟪bM 1, u₀⟫ +
          (⟪bM 2, u₀⟫ * ⟪bM 3, v₀⟫ - ⟪bM 2, v₀⟫ * ⟪bM 3, u₀⟫)) • skewJ4 z) :
    curvaturePowerNegPos (k := 1) cov hcov oM oξ hdim p₀ = 0 ∧
    0 ≤ (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ +
      pontryaginDensity cov hdim 1 oM p₀ ∧
    (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ -
      pontryaginDensity cov hdim 1 oM p₀ < 0 := by
  let e₄ := EuclideanSpace.basisFun (Fin 4) ℝ
  let uPlus : ⋀[ℝ]^2 (TangentSpace (𝓡 4) p₀) :=
    ιMulti ℝ 2 ![bM 0, bM 1] + ιMulti ℝ 2 ![bM 2, bM 3]
  let wMinus : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
    ιMulti ℝ 2 ![e₄ 0, e₄ 1] - ιMulti ℝ 2 ![e₄ 2, e₄ 3]
  let _ := oM.fact_finrank_tangentSpace p₀
  let _ := VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 4))
    (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))) p₀
  let _ : Fact (finrank ℝ
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)) p₀) = 4) :=
    ⟨(finrank_fiber_eq (F := EuclideanSpace ℝ (Fin 4)) p₀).trans hdim⟩
  have hR_eq : curvaturePower cov hcov 1 p₀ = uPlus ⊗ₜ[ℝ] (-wMinus) := by
    rw [curvaturePower_def,
      ← BiForm.ofEq_refl (Nat.mul_one 2) (Nat.mul_one 2) ((curvatureBiForm cov hcov p₀).wedgePow 1),
      BiForm.wedgePow_one]
    refine BiForm.ext_eval fun u w ↦ ?_
    let w' : Fin 2 → EuclideanSpace ℝ (Fin 4) := w
    have hlhs : (curvatureBiForm cov hcov p₀).eval u w =
        (⟪bM 0, u 0⟫ * ⟪bM 1, u 1⟫ - ⟪bM 0, u 1⟫ * ⟪bM 1, u 0⟫ +
          (⟪bM 2, u 0⟫ * ⟪bM 3, u 1⟫ - ⟪bM 2, u 1⟫ * ⟪bM 3, u 0⟫)) *
          ⟪skewJ4 (w' 1), w' 0⟫ :=
      (curvatureBiForm_eval cov hcov p₀ u w).trans
        ((congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ ⟪v, w' 0⟫)
          (hcurv_bM (u 0) (u 1) (w' 1))).trans
          (real_inner_smul_left (skewJ4 (w' 1)) (w' 0) _))
    have hrhs : BiForm.eval (uPlus ⊗ₜ[ℝ] (-wMinus)) u w' =
        ⟪uPlus, ιMulti ℝ 2 u⟫ * ⟪-wMinus, ιMulti ℝ 2 w'⟫ :=
      BiForm.eval_tmul uPlus (-wMinus) u w'
    have hu_eq : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    have hw_eq : w' = ![w' 0, w' 1] := by ext i; fin_cases i <;> rfl
    have hu_inner : ⟪uPlus, ιMulti ℝ 2 u⟫ =
        ⟪bM 0, u 0⟫ * ⟪bM 1, u 1⟫ - ⟪bM 0, u 1⟫ * ⟪bM 1, u 0⟫ +
          (⟪bM 2, u 0⟫ * ⟪bM 3, u 1⟫ - ⟪bM 2, u 1⟫ * ⟪bM 3, u 0⟫) := by
      conv_lhs =>
        dsimp only [uPlus]
        rw [hu_eq, inner_add_left, exteriorPower.inner_ιMulti_two (bM 0) (bM 1) (u 0) (u 1),
          exteriorPower.inner_ιMulti_two (bM 2) (bM 3) (u 0) (u 1)]
    have hw_inner : ⟪-wMinus, ιMulti ℝ 2 w'⟫ =
        -((w' 0 0 * w' 1 1 - w' 0 1 * w' 1 0) - (w' 0 2 * w' 1 3 - w' 0 3 * w' 1 2)) := by
      conv_lhs =>
        dsimp only [wMinus]
        rw [hw_eq, inner_neg_left, inner_sub_left,
          exteriorPower.inner_ιMulti_two (e₄ 0) (e₄ 1) (w' 0) (w' 1),
          exteriorPower.inner_ιMulti_two (e₄ 2) (e₄ 3) (w' 0) (w' 1)]
      simp only [e₄, EuclideanSpace.basisFun_inner]
      ring
    have hfac2 : ⟪skewJ4 (w' 1), w' 0⟫ =
        -((w' 0 0 * w' 1 1 - w' 0 1 * w' 1 0) - (w' 0 2 * w' 1 3 - w' 0 3 * w' 1 2)) := by
      rw [inner_skewJ4]
      ring
    exact hlhs.trans
      ((congrArg₂ (· * ·) hu_inner.symm (hfac2.trans hw_inner.symm)).trans hrhs.symm)
  let bW : OrthonormalBasis (Fin 4) ℝ
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)) p₀) := e₄
  have hbW : bW.toBasis.orientation = oξ p₀ :=
    ((congrArg (· p₀) hoξ).trans
      (TauCeti.VectorBundleOrientation.trivial_apply e₄.toBasis.orientation p₀)).symm
  obtain ⟨hpp0, hnp0, hnn0, hpn0⟩ := biForm_posNeg_tmul_parts
    (oM.orientationAt p₀) (oξ p₀)
    (finrank_tangentSpace_four_mul (k := 1) oM p₀)
    (finrank_fiber_four_mul (k := 1) hdim p₀)
    bM hbM_orient bW hbW (curvaturePower cov hcov 1 p₀) hR_eq
  have hpp : curvaturePowerPosPos (k := 1) cov hcov oM oξ hdim p₀ = 0 :=
    (curvaturePowerPosPos_def (k := 1) cov hcov oM oξ hdim p₀).trans hpp0
  have hnp : curvaturePowerNegPos (k := 1) cov hcov oM oξ hdim p₀ = 0 :=
    (curvaturePowerNegPos_def (k := 1) cov hcov oM oξ hdim p₀).trans hnp0
  have hnn : curvaturePowerNegNeg (k := 1) cov hcov oM oξ hdim p₀ = 0 :=
    (curvaturePowerNegNeg_def (k := 1) cov hcov oM oξ hdim p₀).trans hnn0
  have hpp_norm : ‖curvaturePowerPosPos (k := 1) cov hcov oM oξ hdim p₀‖ ^ 2 = 0 := by
    rw [congrArg (fun x ↦ ‖x‖ ^ 2) hpp, norm_zero, zero_pow two_ne_zero]
  have hnp_norm : ‖curvaturePowerNegPos (k := 1) cov hcov oM oξ hdim p₀‖ ^ 2 = 0 := by
    rw [congrArg (fun x ↦ ‖x‖ ^ 2) hnp, norm_zero, zero_pow two_ne_zero]
  have hnn_norm : ‖curvaturePowerNegNeg (k := 1) cov hcov oM oξ hdim p₀‖ ^ 2 = 0 := by
    rw [congrArg (fun x ↦ ‖x‖ ^ 2) hnn, norm_zero, zero_pow two_ne_zero]
  have hpn_norm : ‖curvaturePowerPosNeg (k := 1) cov hcov oM oξ hdim p₀‖ ^ 2 = 4 :=
    (congrArg (fun x ↦ ‖x‖ ^ 2)
      (curvaturePowerPosNeg_def (k := 1) cov hcov oM oξ hdim p₀)).trans hpn0
  refine ⟨hnp, ?_, ?_⟩
  · have hadd := choose_mul_eulerDensity_add_pontryaginDensity (k := 1) cov hcov oM oξ hdim p₀
    dsimp only at hadd
    rw [hpp_norm, hnp_norm, sub_zero, mul_zero] at hadd
    exact hadd.ge
  · have hsub := choose_mul_eulerDensity_sub_pontryaginDensity (k := 1) cov hcov oM oξ hdim p₀
    dsimp only at hsub
    rw [hnn_norm, hpn_norm, zero_sub] at hsub
    rw [show Nat.choose 2 1 = Nat.choose (2 * 1) 1 from rfl, hsub]
    have hpi : 0 < (2 * Real.pi) ^ (2 * 1) * ((1 : ℕ).factorial : ℝ) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg (div_pos two_pos hpi) (by norm_num)

private lemma sphere_four_bundle_separates_of_basis {E₅ : Type*} [NormedAddCommGroup E₅]
    [InnerProductSpace ℝ E₅] [Fact (finrank ℝ E₅ = 4 + 1)]
    (e₅ : OrthonormalBasis (Fin 5) ℝ E₅)
    (oM : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : E₅) 1) (Fin 4))
    (hoM : oM = e₅.toBasis.orientation.sphereOrientation)
    (oξ : VectorBundleOrientation (EuclideanSpace ℝ (Fin 4))
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))) (Fin 4))
    (hoξ : oξ = VectorBundleOrientation.trivial (Metric.sphere (0 : E₅) 1)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)
    (hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :
    ∃ (cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
      (hcov : cov.IsMetricCompatible) (p₀ : Metric.sphere (0 : E₅) 1),
      curvaturePowerNegPos (k := 1) cov hcov oM oξ hdim p₀ = 0 ∧
      0 ≤ (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ +
        pontryaginDensity cov hdim 1 oM p₀ ∧
      (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ -
        pontryaginDensity cov hdim 1 oM p₀ < 0 := by
  let e₄ := EuclideanSpace.basisFun (Fin 4) ℝ
  let cFn (j : Fin 5) (x : Metric.sphere (0 : E₅) 1) : ℝ := ⟪e₅ j, (x : E₅)⟫
  let α (x : Metric.sphere (0 : E₅) 1) : TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
    cFn 1 x • mvfderiv (𝓡 4) (cFn 2) x + cFn 3 x • mvfderiv (𝓡 4) (cFn 4) x
  let A (x : Metric.sphere (0 : E₅) 1) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (α x).smulRight (skewJ4 v)
        map_add' := fun u v ↦ ContinuousLinearMap.ext fun X ↦ by simp [map_add, smul_add]
        map_smul' := fun r v ↦ ContinuousLinearMap.ext fun X ↦ by
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, RingHom.id_apply, map_smul]
          exact smul_comm (α x X) r (skewJ4 v) }
  let cov₀ : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4))) :=
    CovariantDerivative.trivial (EuclideanSpace ℝ (Fin 4))
  let cov := cov₀.addOneForm A
  have htriv_metric : cov₀.IsMetricCompatible := by
    rw [CovariantDerivative.isMetricCompatible_iff]
    intro x X σ τ _ hσ hτ
    have hσ' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) σ x := by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hσ
    have hτ' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) τ x := by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hτ
    dsimp only [cov₀]
    rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply]
    exact mvfderiv_inner_apply hσ' hτ' (X x)
  have hcov : cov.IsMetricCompatible := by
    rw [CovariantDerivative.IsMetricCompatible.addOneForm_iff htriv_metric A]
    intro x X u v
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.smulRight_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_add]
    rw [inner_skewJ4_skew u v, mul_zero]
  have hdf_sm (j : Fin 5) (X : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x)
      (hX : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X)) :
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x ↦ mvfderiv (𝓡 4) (cFn j) x (X x)) := by
    have hsec := (contMDiff_coordSphere (e₅ j)).contMDiff_totalSpaceMk_mvfderiv (n := ∞)
    have happ := hsec.clm_bundle_apply (F₁ := EuclideanSpace ℝ (Fin 4)) (F₂ := ℝ) hX
    intro x
    have h1 := (contMDiffAt_section_iff (x₀ := x)).mp (happ x)
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using h1
  have hα_sm (X : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x)
      (hX : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X)) :
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x ↦ α x (X x)) :=
    ((contMDiff_coordSphere (e₅ 1)).mul (hdf_sm 2 X hX)).add
      ((contMDiff_coordSphere (e₅ 3)).mul (hdf_sm 4 X hX))
  have hcov_sm : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
    refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
    have h1 : ContMDiffOn (𝓡 4)
        ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ∞
        (fun x : Metric.sphere (0 : E₅) 1 ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x
            (cov₀ σ x)) Set.univ :=
      (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
        (cov := cov₀) (k := ∞)).contMDiff hσ
    rw [contMDiffOn_univ] at hσ h1 ⊢
    have hσ1 : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (∞ + 1) σ := fun x ↦ by
      simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hσ x
    have hσ' : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ σ := hσ1.of_le (by simp)
    have h2 : ContMDiff (𝓡 4)
        ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ∞
        (fun x : Metric.sphere (0 : E₅) 1 ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x
            (A x (σ x))) :=
      (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 4) (M := Metric.sphere (0 : E₅) 1)
        (F := EuclideanSpace ℝ (Fin 4)) (V := TangentSpace (𝓡 4))
        (G := EuclideanSpace ℝ (Fin 4))
        (W := Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)))
        (fun x ↦ A x (σ x))).2 fun X hX ↦ contMDiff_twistOneForm_apply α hα_sm X hX σ hσ'
    exact h1.add_section h2
  let p₀ : Metric.sphere (0 : E₅) 1 := ⟨e₅ 0, by simp [e₅.orthonormal.1 0]⟩
  have hp₀_1 : cFn 1 p₀ = 0 := by simp [cFn, p₀, orthonormal_iff_ite.mp e₅.orthonormal]
  have hp₀_3 : cFn 3 p₀ = 0 := by simp [cFn, p₀, orthonormal_iff_ite.mp e₅.orthonormal]
  have hα_p₀ : α p₀ = 0 := by ext X; simp [α, hp₀_1, hp₀_3]
  have hA_p₀ : A p₀ = 0 := by ext v X; simp [A, hα_p₀]
  have hdα (z : EuclideanSpace ℝ (Fin 4))
      (W : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x)
      (hW : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% W))
      (Z : TangentSpace (𝓡 4) p₀) :
      mvfderiv (𝓡 4) (fun y ↦ α y (W y) • skewJ4 z) p₀ Z =
        (mvfderiv (𝓡 4) (cFn 1) p₀ Z * mvfderiv (𝓡 4) (cFn 2) p₀ (W p₀) +
         mvfderiv (𝓡 4) (cFn 3) p₀ Z * mvfderiv (𝓡 4) (cFn 4) p₀ (W p₀)) • skewJ4 z := by
    have hconst_diff : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun _ : Metric.sphere (0 : E₅) 1 ↦ skewJ4 z) p₀ :=
      (contMDiff_const (n := ∞)).mdifferentiable (by simp) p₀
    have hsmul : mvfderiv (𝓡 4) ((fun y ↦ α y (W y)) •
        (fun _ : Metric.sphere (0 : E₅) 1 ↦ skewJ4 z)) p₀ =
        (mvfderiv (𝓡 4) (fun y ↦ α y (W y)) p₀).smulRight (skewJ4 z) := by
      rw [mvfderiv_smul ((hα_sm W hW).mdifferentiable (by simp) p₀) hconst_diff,
        mvfderiv_const (skewJ4 z), smul_zero, zero_add]
    have hα_eq : (fun y ↦ α y (W y)) =
        cFn 1 * (fun y ↦ mvfderiv (𝓡 4) (cFn 2) y (W y)) +
        cFn 3 * (fun y ↦ mvfderiv (𝓡 4) (cFn 4) y (W y)) := rfl
    have hc1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (cFn 1) p₀ :=
      (contMDiff_coordSphere (e₅ 1)).mdifferentiable (by simp) p₀
    have hc3 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (cFn 3) p₀ :=
      (contMDiff_coordSphere (e₅ 3)).mdifferentiable (by simp) p₀
    have hg2 := (hdf_sm 2 W hW).mdifferentiable (by simp) p₀
    have hg4 := (hdf_sm 4 W hW).mdifferentiable (by simp) p₀
    have hm12 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ)
        (cFn 1 * fun y ↦ mvfderiv (𝓡 4) (cFn 2) y (W y)) p₀ :=
      ((contMDiff_coordSphere (e₅ 1)).mul (hdf_sm 2 W hW)).mdifferentiable (by simp) p₀
    have hm34 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ)
        (cFn 3 * fun y ↦ mvfderiv (𝓡 4) (cFn 4) y (W y)) p₀ :=
      ((contMDiff_coordSphere (e₅ 3)).mul (hdf_sm 4 W hW)).mdifferentiable (by simp) p₀
    have hdα_s : mvfderiv (𝓡 4) (fun y ↦ α y (W y)) p₀ =
        mvfderiv (𝓡 4) (cFn 2) p₀ (W p₀) • mvfderiv (𝓡 4) (cFn 1) p₀ +
        mvfderiv (𝓡 4) (cFn 4) p₀ (W p₀) • mvfderiv (𝓡 4) (cFn 3) p₀ := by
      rw [hα_eq, mvfderiv_add hm12 hm34, mvfderiv_mul hc1 hg2, mvfderiv_mul hc3 hg4,
        hp₀_1, hp₀_3, zero_smul, zero_add, zero_smul, zero_add]
    change (mvfderiv (𝓡 4) ((fun y ↦ α y (W y)) •
      fun _ : Metric.sphere (0 : E₅) 1 ↦ skewJ4 z) p₀) Z = _
    rw [DFunLike.congr_fun hsmul Z, ContinuousLinearMap.smulRight_apply, hdα_s]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact congrArg (· • skewJ4 z) (by ring)
  have hcurv_p₀ (u₀ v₀ : TangentSpace (𝓡 4) p₀) (z : EuclideanSpace ℝ (Fin 4)) :
      cov.curvatureTensor p₀ u₀ v₀ z =
        (mvfderiv (𝓡 4) (cFn 1) p₀ u₀ * mvfderiv (𝓡 4) (cFn 2) p₀ v₀ -
         mvfderiv (𝓡 4) (cFn 1) p₀ v₀ * mvfderiv (𝓡 4) (cFn 2) p₀ u₀ +
         mvfderiv (𝓡 4) (cFn 3) p₀ u₀ * mvfderiv (𝓡 4) (cFn 4) p₀ v₀ -
         mvfderiv (𝓡 4) (cFn 3) p₀ v₀ * mvfderiv (𝓡 4) (cFn 4) p₀ u₀) • skewJ4 z := by
    obtain ⟨U, hU, hu₀⟩ := FiberBundle.exists_contMDiff_section_eq
      (I := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4)) (V := TangentSpace (𝓡 4))
      (M := Metric.sphere (0 : E₅) 1) ∞ u₀
    obtain ⟨V, hV, hv₀⟩ := FiberBundle.exists_contMDiff_section_eq
      (I := 𝓡 4) (F := EuclideanSpace ℝ (Fin 4)) (V := TangentSpace (𝓡 4))
      (M := Metric.sphere (0 : E₅) 1) ∞ v₀
    let σ : Π x : Metric.sphere (0 : E₅) 1,
        Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)) x := fun _ ↦ z
    have hσ_sm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) x (σ x)) := by
      intro x; rw [contMDiffAt_section_iff]; exact contMDiffAt_const
    rw [← hu₀, ← hv₀, cov.curvatureTensor_apply p₀ hU hV hσ_sm]
    have hcov0_const (c : EuclideanSpace ℝ (Fin 4)) (y : Metric.sphere (0 : E₅) 1) :
        cov₀ (fun _ ↦ c) y = 0 := by
      dsimp only [cov₀]
      rw [CovariantDerivative.trivial_apply]
      exact mvfderiv_const c
    have hcov0_zero : ∀ y, cov₀ σ y = 0 := hcov0_const z
    have hA_diff (W : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x)
        (hW : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% W)) :
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) y (A y (σ y) (W y))) p₀ :=
      (contMDiff_twistOneForm_apply α hα_sm W hW (fun _ ↦ z)
        (contMDiff_const (n := ∞))).mdifferentiable (by simp) p₀
    have h0_sm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun x : Metric.sphere (0 : E₅) 1 ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) x (0 : EuclideanSpace ℝ (Fin 4))) := by
      intro x; rw [contMDiffAt_section_iff]; exact contMDiffAt_const
    have h0_diff (W : Π x : Metric.sphere (0 : E₅) 1, TangentSpace (𝓡 4) x) :
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) y (cov₀ σ y (W y))) p₀ := by
      simp_rw [hcov0_zero, zero_apply]
      exact h0_sm.mdifferentiable (by simp) p₀
    let A' : Π x : Metric.sphere (0 : E₅) 1,
        Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
          TangentSpace (𝓡 4) x →L[ℝ]
            Bundle.Trivial (Metric.sphere (0 : E₅) 1) (EuclideanSpace ℝ (Fin 4)) x := A
    have hA'_p₀ : A' p₀ = 0 := hA_p₀
    have hR0 : CovariantDerivative.curvatureOperator cov₀ U V σ p₀ = 0 := by
      rw [CovariantDerivative.curvatureOperator_apply]
      simp [hcov0_zero, hcov0_const 0]
    rw [CovariantDerivative.curvatureOperator_addOneForm cov₀ A' (h0_diff U) (h0_diff V)
      (hA_diff U hU) (hA_diff V hV), hR0, hA'_p₀]
    repeat rw [zero_apply]
    simp only [zero_add, sub_zero, add_zero]
    dsimp only [cov₀]
    rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply]
    have h1 : mvfderiv (𝓡 4) (fun y ↦ A' y (σ y) (V y)) p₀ (U p₀) =
        (mvfderiv (𝓡 4) (cFn 1) p₀ u₀ * mvfderiv (𝓡 4) (cFn 2) p₀ v₀ +
         mvfderiv (𝓡 4) (cFn 3) p₀ u₀ * mvfderiv (𝓡 4) (cFn 4) p₀ v₀) • skewJ4 z := by
      rw [← hu₀, ← hv₀]
      exact hdα z V hV (U p₀)
    have h2 : mvfderiv (𝓡 4) (fun y ↦ A' y (σ y) (U y)) p₀ (V p₀) =
        (mvfderiv (𝓡 4) (cFn 1) p₀ v₀ * mvfderiv (𝓡 4) (cFn 2) p₀ u₀ +
         mvfderiv (𝓡 4) (cFn 3) p₀ v₀ * mvfderiv (𝓡 4) (cFn 4) p₀ u₀) • skewJ4 z := by
      rw [← hu₀, ← hv₀]
      exact hdα z U hU (V p₀)
    rw [h1, h2]
    change ((mvfderiv (𝓡 4) (cFn 1) p₀ u₀ * mvfderiv (𝓡 4) (cFn 2) p₀ v₀ +
             mvfderiv (𝓡 4) (cFn 3) p₀ u₀ * mvfderiv (𝓡 4) (cFn 4) p₀ v₀) • skewJ4 z :
               EuclideanSpace ℝ (Fin 4)) -
           ((mvfderiv (𝓡 4) (cFn 1) p₀ v₀ * mvfderiv (𝓡 4) (cFn 2) p₀ u₀ +
             mvfderiv (𝓡 4) (cFn 3) p₀ v₀ * mvfderiv (𝓡 4) (cFn 4) p₀ u₀) • skewJ4 z :
               EuclideanSpace ℝ (Fin 4)) = _
    rw [← sub_smul, hu₀, hv₀]
    exact congrArg (· • skewJ4 z) (by ring)
  let bM : OrthonormalBasis (Fin 4) ℝ (TangentSpace (𝓡 4) p₀) :=
    e₄.map ((northOrthEquiv e₅).trans (TauCeti.sphereTangentEquiv p₀).symm)
  have hbM_push (i : Fin 4) :
      mvfderiv (𝓡 4) ((↑) : Metric.sphere (0 : E₅) 1 → E₅) p₀ (bM i) = e₅ i.succ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
    simp only [bM, OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
    change ∑ k : Fin 4, (e₄ i) k • e₅ k.succ = e₅ i.succ
    have hk (k : Fin 4) : (e₄ i) k = if k = i then 1 else 0 := by
      rw [← EuclideanSpace.basisFun_inner (Fin 4) ℝ (e₄ i) k,
        orthonormal_iff_ite.mp e₄.orthonormal]
    simp [hk]
  have hbM_orient : bM.toBasis.orientation = oM.orientationAt p₀ := by
    rw [hoM]
    refine (e₅.toBasis.orientation.orientation_eq_orientationAt_sphereOrientation_iff
      bM.toBasis).mpr ?_
    have hcons : (Fin.cons (p₀ : E₅) fun i ↦
        mvfderiv (𝓡 4) ((↑) : Metric.sphere (0 : E₅) 1 → E₅) p₀ (bM.toBasis i)) = e₅ := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cons_succ, OrthonormalBasis.coe_toBasis, hbM_push]
    rw [hcons, ← Orientation.volumeFormL_apply, e₅.toBasis.orientation.volumeFormL_apply_orthonormal
      e₅ rfl]
    norm_num
  have hdm (j : Fin 5) (v : TangentSpace (𝓡 4) p₀) :
      mvfderiv (𝓡 4) (cFn j) p₀ v =
        ⟪e₅ j, mvfderiv (𝓡 4) ((↑) : Metric.sphere (0 : E₅) 1 → E₅) p₀ v⟫ := by
    have hcoe : ContMDiff (𝓡 4) 𝓘(ℝ, E₅) ∞ ((↑) : Metric.sphere (0 : E₅) 1 → E₅) :=
      contMDiff_coe_sphere
    have hcomp := (innerSL ℝ (e₅ j)).hasMFDerivAt.comp p₀
      ((hcoe.mdifferentiable (by simp) p₀).hasMFDerivAt)
    exact (mvfderiv_apply_eq_mfderiv_apply (cFn j) p₀ v).trans
      ((DFunLike.congr_fun hcomp.mfderiv v).trans
        (congrArg (⟪e₅ j, ·⟫)
          (mvfderiv_apply_eq_mfderiv_apply ((↑) : Metric.sphere (0 : E₅) 1 → E₅) p₀ v).symm))
  have hinner_bM (i : Fin 4) (v : TangentSpace (𝓡 4) p₀) :
      mvfderiv (𝓡 4) (cFn i.succ) p₀ v = ⟪bM i, v⟫ := by
    rw [hdm, ← (TauCeti.sphereTangentEquiv p₀).inner_map_map (bM i) v,
      Submodule.coe_inner, TauCeti.coe_sphereTangentEquiv_apply,
      TauCeti.coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, hbM_push]
  have hc1_eval (v : TangentSpace (𝓡 4) p₀) : mvfderiv (𝓡 4) (cFn 1) p₀ v = ⟪bM 0, v⟫ :=
    hinner_bM 0 v
  have hc2_eval (v : TangentSpace (𝓡 4) p₀) : mvfderiv (𝓡 4) (cFn 2) p₀ v = ⟪bM 1, v⟫ :=
    hinner_bM 1 v
  have hc3_eval (v : TangentSpace (𝓡 4) p₀) : mvfderiv (𝓡 4) (cFn 3) p₀ v = ⟪bM 2, v⟫ :=
    hinner_bM 2 v
  have hc4_eval (v : TangentSpace (𝓡 4) p₀) : mvfderiv (𝓡 4) (cFn 4) p₀ v = ⟪bM 3, v⟫ :=
    hinner_bM 3 v
  have hcurv_bM (u₀ v₀ : TangentSpace (𝓡 4) p₀) (z : EuclideanSpace ℝ (Fin 4)) :
      cov.curvatureTensor p₀ u₀ v₀ z =
        (⟪bM 0, u₀⟫ * ⟪bM 1, v₀⟫ - ⟪bM 0, v₀⟫ * ⟪bM 1, u₀⟫ +
          (⟪bM 2, u₀⟫ * ⟪bM 3, v₀⟫ - ⟪bM 2, v₀⟫ * ⟪bM 3, u₀⟫)) • skewJ4 z :=
    (hcurv_p₀ u₀ v₀ z).trans
      (congrArg (· • skewJ4 z)
        ((congrArg₂ (· - ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· - ·)
              (congrArg₂ (· * ·) (hc1_eval u₀) (hc2_eval v₀))
              (congrArg₂ (· * ·) (hc1_eval v₀) (hc2_eval u₀)))
            (congrArg₂ (· * ·) (hc3_eval u₀) (hc4_eval v₀)))
          (congrArg₂ (· * ·) (hc3_eval v₀) (hc4_eval u₀))).trans
          (add_sub_assoc _ _ _)))
  exact ⟨cov, hcov_sm, hcov, p₀, sphere_four_pointwise_densities_of_curvature
    oM oξ hoξ hdim cov hcov p₀ bM hbM_orient hcurv_bM⟩

/-- **Independence witness (`main.tex:211–212`)**: on `S⁴`, the smooth trivial rank-`4` oriented
Riemannian bundle with the metric-compatible connection `d + (x₁ dx₂ + x₃ dx₄) ⊗ J₋` satisfies
`\eqref{GThorpe1}` at the basepoint `p₀ = e₀` (`(R)⁻₊(p₀) = 0` and `2 e(p₀) + p_1(p₀) ≥ 0`)
while strictly violating `\eqref{GThorpe2}` (`2 e(p₀) - p_1(p₀) < 0`). -/
theorem s4_bundle_separates_generalized_thorpe :
    let hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    let oM : Manifold.Orientation (𝓡 4)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Fin 4) :=
      (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.orientation.sphereOrientation
    let oξ : VectorBundleOrientation (EuclideanSpace ℝ (Fin 4))
        (Bundle.Trivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
          (EuclideanSpace ℝ (Fin 4))) (Fin 4) :=
      VectorBundleOrientation.trivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
    ∃ (cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (Bundle.Trivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
          (EuclideanSpace ℝ (Fin 4))))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
      (hcov : cov.IsMetricCompatible)
      (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      curvaturePowerNegPos (k := 1) cov hcov oM oξ hdim p₀ = 0 ∧
      0 ≤ (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ +
        pontryaginDensity cov hdim 1 oM p₀ ∧
      (Nat.choose 2 1 : ℝ) * eulerDensity (k := 1) cov hcov oM oξ hdim p₀ -
        pontryaginDensity cov hdim 1 oM p₀ < 0 := by
  dsimp only
  convert sphere_four_bundle_separates_of_basis (EuclideanSpace.basisFun (Fin 5) ℝ)
    _ rfl _ rfl finrank_euclideanSpace_fin

end SeparationWitness

end Papers.arxiv_2106_13848
