module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Santu Dey, Arindam
   Bhattacharyya, "On trans-Sasakian $3$-manifolds as $\eta$-Einstein solitons",
   arXiv:2104.04791, https://arxiv.org/abs/2104.04791. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04791.CurvatureConditions
public import Papers.arxiv_2104_04791.Defs
public import Papers.arxiv_2104_04791.RicciParallel
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Product Geometry `S² × ℝ` Counterexample for `arXiv:2104.04791`

Explicit construction of the standard cosymplectic (`α = 0, β = 0`) almost contact metric structure
on `S² × ℝ` (`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ`), together with proofs that:
- `S² × ℝ` admits the steady $\eta$-Einstein soliton `(g, ξ, 0, 1)` with `μ = 1 ≠ 0 = β`;
- its Ricci tensor is `Ric(u, v) = ⟪u, v⟫ - η(u) η(v)`, which is nonzero (`Ric ≠ 0`) and parallel
  (`∇ Ric = 0`), hence both Codazzi type and cyclic parallel;
- its curvature satisfies `R(ξ, u) v = 0` identically (hence `R(ξ, X) · S = 0`);
- yet `λ = 0` is not expanding (`¬ IsExpandingSoliton 0`) and `S² × ℝ` is not Einstein, providing a
  concrete counterexample to Corollary 4.5 (`main.tex:428-430`) without `α ≠ 0` and Theorem 5.1
  (`main.tex:461-463`) without `α² ≠ β²`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_04791

/-! ### Corollary 4.5 & Theorem 5.1 Counterexample on `S² × ℝ` -/

section SphereProdRealCounterexample

open scoped TauCeti

private abbrev Euc3S := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : Euc3S) 1
private abbrev S2R := S2 × ℝ
private abbrev IS2R := (𝓡 2).prod 𝓘(ℝ)

private instance instFactFinrankEuc3S :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

private def cross3 (p w : Euc3S) : Euc3S :=
  EuclideanSpace.single 0 (p 1 * w 2 - p 2 * w 1) +
    (EuclideanSpace.single 1 (p 2 * w 0 - p 0 * w 2) +
      EuclideanSpace.single 2 (p 0 * w 1 - p 1 * w 0))

private theorem inner_euc3_eq (u v : Euc3S) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial]
  ring

private theorem inner_cross3_left_self (p w : Euc3S) : inner ℝ p (cross3 p w) = 0 := by
  rw [inner_euc3_eq]; simp [cross3]; ring

private theorem inner_cross3_skew (p u v : Euc3S) :
    inner ℝ (cross3 p u) v = -inner ℝ u (cross3 p v) := by
  rw [inner_euc3_eq, inner_euc3_eq]; simp [cross3]; ring

private theorem sphere_norm_sq (p : S2) :
    (p : Euc3S) 0 ^ 2 + (p : Euc3S) 1 ^ 2 + (p : Euc3S) 2 ^ 2 = 1 := by
  have h1 : inner ℝ (p : Euc3S) (p : Euc3S) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  rwa [inner_euc3_eq, ← sq, ← sq, ← sq] at h1

private theorem cross3_cross3_of_sphere (p : S2) {w : Euc3S} (hw : inner ℝ (p : Euc3S) w = 0) :
    cross3 (p : Euc3S) (cross3 (p : Euc3S) w) = -w := by
  have hp := sphere_norm_sq p; rw [inner_euc3_eq] at hw
  ext i; fin_cases i <;> simp [cross3]
  · linear_combination (p : Euc3S) 0 * hw - w 0 * hp
  · linear_combination (p : Euc3S) 1 * hw - w 1 * hp
  · linear_combination (p : Euc3S) 2 * hw - w 2 * hp

private theorem inner_cross3_cross3_of_sphere (p : S2) {u v : Euc3S}
    (hu : inner ℝ (p : Euc3S) u = 0) :
    inner ℝ (cross3 (p : Euc3S) u) (cross3 (p : Euc3S) v) = inner ℝ u v := by
  have hp := sphere_norm_sq p; rw [inner_euc3_eq] at hu; rw [inner_euc3_eq, inner_euc3_eq]
  simp only [cross3, EuclideanSpace.single, PiLp.add_apply, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, add_zero]
  linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hp -
    ((p : Euc3S) 0 * v 0 + (p : Euc3S) 1 * v 1 + (p : Euc3S) 2 * v 2) * hu

private theorem inner_cross3_orth_eq_zero (p : S2) {u v w : Euc3S}
    (hu : inner ℝ (p : Euc3S) u = 0) (hv : inner ℝ (p : Euc3S) v = 0)
    (hw : inner ℝ (p : Euc3S) w = 0) :
    inner ℝ (cross3 u v) w = 0 := by
  have hp := sphere_norm_sq p; rw [inner_euc3_eq] at hu hv hw ⊢
  simp only [cross3, EuclideanSpace.single, PiLp.add_apply, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, zero_add]
  linear_combination -((u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2) * hp +
    ((u 1 * v 2 - u 2 * v 1) * (p : Euc3S) 0 + (u 2 * v 0 - u 0 * v 2) * (p : Euc3S) 1 +
      (u 0 * v 1 - u 1 * v 0) * (p : Euc3S) 2) * hw +
    ((u 2 * w 1 - u 1 * w 2) * (p : Euc3S) 0 + (u 0 * w 2 - u 2 * w 0) * (p : Euc3S) 1 +
      (u 1 * w 0 - u 0 * w 1) * (p : Euc3S) 2) * hv +
    ((v 1 * w 2 - v 2 * w 1) * (p : Euc3S) 0 + (v 2 * w 0 - v 0 * w 2) * (p : Euc3S) 1 +
      (v 0 * w 1 - v 1 * w 0) * (p : Euc3S) 2) * hu

private theorem cross3_add_right (p u v : Euc3S) :
    cross3 p (u + v) = cross3 p u + cross3 p v := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private theorem cross3_smul_right (p : Euc3S) (c : ℝ) (u : Euc3S) :
    cross3 p (c • u) = c • cross3 p u := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private def sphereJ (p : S2) : TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p where
  toFun u :=
    (TauCeti.sphereTangentEquiv p).symm
      ⟨cross3 (p : Euc3S) (TauCeti.sphereTangentEquiv p u : Euc3S),
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_cross3_left_self _ _)⟩
  map_add' u v := by
    apply (TauCeti.sphereTangentEquiv p).injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, map_add,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    apply Subtype.ext
    simpa only [Submodule.coe_add, map_add] using
      cross3_add_right (p : Euc3S) (TauCeti.sphereTangentEquiv p u : Euc3S)
        (TauCeti.sphereTangentEquiv p v : Euc3S)
  map_smul' c u := by
    apply (TauCeti.sphereTangentEquiv p).injective
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
    apply Subtype.ext
    simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
      cross3_smul_right (p : Euc3S) c (TauCeti.sphereTangentEquiv p u : Euc3S)

private theorem mvfderiv_coe_sphereJ (p : S2) (u : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p (sphereJ p u) =
      cross3 (p : Euc3S) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p u) := by
  have h1 := congrArg Subtype.val
    ((TauCeti.sphereTangentEquiv (n := 2) p).apply_symm_apply
      ⟨cross3 (p : Euc3S) (TauCeti.sphereTangentEquiv (n := 2) p u : Euc3S),
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_cross3_left_self _ _)⟩)
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
  change ((TauCeti.sphereTangentEquiv (n := 2) p
    ((TauCeti.sphereTangentEquiv (n := 2) p).symm _)).1) = _
  rw [h1, TauCeti.coe_sphereTangentEquiv_apply, mvfderiv_apply_eq_mfderiv_apply]

private theorem sphereJ_apply_sphereJ (p : S2) (u : TangentSpace (𝓡 2) p) :
    sphereJ p (sphereJ p u) = -u := by
  apply _root_.injective_mvfderiv_subtypeVal_sphere p
  rw [mvfderiv_coe_sphereJ, mvfderiv_coe_sphereJ, map_neg,
    cross3_cross3_of_sphere p (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p u)]

private theorem inner_sphereJ_sphereJ (p : S2) (u v : TangentSpace (𝓡 2) p) :
    inner ℝ (sphereJ p u) (sphereJ p v) = inner ℝ u v := by
  rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere,
    mvfderiv_coe_sphereJ, mvfderiv_coe_sphereJ,
    inner_cross3_cross3_of_sphere p (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p u)]

private def sphereHeightGrad (a : Euc3S) : Π p : S2, TangentSpace (𝓡 2) p :=
  TauCeti.Manifold.mgradient (𝓡 2) (fun q : S2 ↦ inner ℝ a (q : Euc3S))

private theorem contMDiff_sphereHeightGrad (a : Euc3S) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun p ↦ (⟨p, sphereHeightGrad a p⟩ : TangentBundle (𝓡 2) S2)) :=
  TauCeti.Manifold.contMDiff_mgradient
    (((innerSL ℝ a).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (E := Euc3S) (n := 2))).of_le le_top)

private theorem sphere_tangent_decomp (p : S2) (u : TangentSpace (𝓡 2) p) :
    u = inner ℝ (EuclideanSpace.single 0 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p u) •
          sphereHeightGrad (EuclideanSpace.single 0 1) p +
      (inner ℝ (EuclideanSpace.single 1 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p u) •
          sphereHeightGrad (EuclideanSpace.single 1 1) p +
        inner ℝ (EuclideanSpace.single 2 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p u) •
          sphereHeightGrad (EuclideanSpace.single 2 1) p) := by
  apply _root_.injective_mvfderiv_subtypeVal_sphere p
  simp only [map_add, map_smul, sphereHeightGrad,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
  have horth := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p u
  generalize mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p u = v at horth ⊢
  rw [inner_euc3_eq] at horth
  repeat rw [inner_euc3_eq]
  dsimp only [Euc3S] at horth ⊢
  ext i; fin_cases i <;> simp
  · linear_combination (p : EuclideanSpace ℝ (Fin 3)) 0 * horth
  · linear_combination (p : EuclideanSpace ℝ (Fin 3)) 1 * horth
  · linear_combination (p : EuclideanSpace ℝ (Fin 3)) 2 * horth

private theorem contMDiff_s2rProjSphere_coord {X : Π q : S2R, TangentSpace IS2R q}
    (hX : ContMDiff IS2R IS2R.tangent ∞ (T% X)) (k : Fin 3) :
    ContMDiff IS2R 𝓘(ℝ) ∞
      (fun q : S2R ↦ (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) k) := by
  have hX₁ : ContMDiff IS2R (𝓡 2).tangent ∞
      (Prod.fst ∘ ⇑(equivTangentBundleProd (𝓡 2) S2 𝓘(ℝ) ℝ) ∘ (T% X)) :=
    contMDiff_fst.comp
      ((contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := S2) (I' := 𝓘(ℝ)) (M' := ℝ)
        (n := ∞)).comp hX)
  have h1 := ((contMDiff_coe_sphere (E := Euc3S) (n := 2)).contMDiff_mvfderiv_apply
    (m := ∞) le_top).comp hX₁
  have heq : ((fun p : TangentBundle (𝓡 2) S2 ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p.proj p.snd) ∘
      Prod.fst ∘ ⇑(equivTangentBundleProd (𝓡 2) S2 𝓘(ℝ) ℝ) ∘ (T% X)) =
      fun q : S2R ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1 := by
    funext q
    dsimp only [Function.comp_apply]
    have hsnd : ((equivTangentBundleProd (𝓡 2) S2 𝓘(ℝ) ℝ) (T% X q)).1.snd =
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1 :=
      congrArg Prod.fst (TauCeti.Manifold.tangentSpaceProdEquiv_apply q (X q)).symm
    exact congrArg (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1) hsnd
  rw [heq] at h1
  exact ((EuclideanSpace.proj k).contDiff.contMDiff).comp h1

private theorem contMDiff_sphereJ_prod_coeff {X : Π q : S2R, TangentSpace IS2R q}
    (hX : ContMDiff IS2R IS2R.tangent ∞ (T% X)) (i : Fin 3) :
    ContMDiff IS2R 𝓘(ℝ) ∞
      (fun q : S2R ↦ inner ℝ (EuclideanSpace.single i 1)
        (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) := by
  have hp (k : Fin 3) : ContMDiff IS2R 𝓘(ℝ) ∞ (fun q : S2R ↦ (q.1 : Euc3S) k) :=
    (EuclideanSpace.proj k).contDiff.contMDiff.comp
      (((contMDiff_coe_sphere (E := Euc3S) (n := 2)).of_le le_top).comp contMDiff_fst)
  have hd := contMDiff_s2rProjSphere_coord hX
  have heq : (fun q : S2R ↦ inner ℝ (EuclideanSpace.single i 1)
      (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
        (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) =
      fun q : S2R ↦ match i with
        | 0 => (q.1 : Euc3S) 1 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 2 -
          (q.1 : Euc3S) 2 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 1
        | 1 => (q.1 : Euc3S) 2 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 0 -
          (q.1 : Euc3S) 0 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 2
        | 2 => (q.1 : Euc3S) 0 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 1 -
          (q.1 : Euc3S) 1 * (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
            (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1) 0 := by
    funext q; rw [mvfderiv_coe_sphereJ, inner_euc3_eq]; fin_cases i <;> simp [cross3]
  rw [heq]; fin_cases i
  · exact ((hp 1).mul (hd 2)).sub ((hp 2).mul (hd 1))
  · exact ((hp 2).mul (hd 0)).sub ((hp 0).mul (hd 2))
  · exact ((hp 0).mul (hd 1)).sub ((hp 1).mul (hd 0))

private theorem contMDiff_sphereJ_apply {X : Π p : S2, TangentSpace (𝓡 2) p}
    (hX : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun p ↦ (⟨p, X p⟩ : TangentBundle (𝓡 2) S2))) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun p ↦ (⟨p, sphereJ p (X p)⟩ : TangentBundle (𝓡 2) S2)) := by
  let Xprod : Π q : S2R, TangentSpace IS2R q :=
    TauCeti.Manifold.prodVectorField X (0 : Π t : ℝ, TangentSpace 𝓘(ℝ) t)
  have hXprod : ContMDiff IS2R IS2R.tangent ∞ (T% Xprod) :=
    TauCeti.Manifold.contMDiff_prodVectorField hX (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
  have hfun : (fun p : S2 ↦ sphereJ p (X p)) =
      (fun p ↦ inner ℝ (EuclideanSpace.single 0 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 0 1) +
      ((fun p ↦ inner ℝ (EuclideanSpace.single 1 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 1 1) +
      (fun p ↦ inner ℝ (EuclideanSpace.single 2 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 2 1)) := by
    funext p
    have hX0 : (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1 = X p := by
      dsimp only [Xprod]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    simp only [Pi.add_apply, Pi.smul_apply', hX0]
    exact sphere_tangent_decomp p (sphereJ p (X p))
  have hfun' : (fun p : S2 ↦ (⟨p, sphereJ p (X p)⟩ : TangentBundle (𝓡 2) S2)) =
      fun p ↦ ⟨p, (inner ℝ (EuclideanSpace.single 0 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 0 1) p +
      ((inner ℝ (EuclideanSpace.single 1 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 1 1) p +
      (inner ℝ (EuclideanSpace.single 2 1)
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p
            (sphereJ p (TauCeti.Manifold.tangentSpaceProdEquiv (p, (0 : ℝ)) (Xprod (p, 0))).1))) •
        sphereHeightGrad (EuclideanSpace.single 2 1) p)⟩ :=
    funext fun p ↦ congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p) (congrFun hfun p)
  rw [hfun']
  have hc (i : Fin 3) := (contMDiff_sphereJ_prod_coeff hXprod i).comp
    ((contMDiff_id (I := 𝓡 2) (M := S2)).prodMk
      (contMDiff_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (c := (0 : ℝ))))
  exact ((hc 0).smul_section (contMDiff_sphereHeightGrad _)).add_section
    (((hc 1).smul_section (contMDiff_sphereHeightGrad _)).add_section
      ((hc 2).smul_section (contMDiff_sphereHeightGrad _)))

private theorem leviCivita_sphereJ_parallel (p : S2) (u : TangentSpace (𝓡 2) p)
    {Y : Π q : S2, TangentSpace (𝓡 2) q}
    (hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓡 2) S2))) :
    leviCivitaConnection (𝓡 2) S2 (fun q ↦ sphereJ q (Y q)) p u =
      sphereJ p (leviCivitaConnection (𝓡 2) S2 Y p u) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := 𝓡 2)
    (F := EuclideanSpace ℝ (Fin 2)) (n := ∞) u
  have hJY := contMDiff_sphereJ_apply hY
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2) (M := S2)
  have hι : ContMDiff (𝓡 2) 𝓘(ℝ, Euc3S) 2 ((↑) : S2 → Euc3S) :=
    contMDiff_coe_sphere (E := Euc3S) (n := 2)
  apply ext_inner_right ℝ; intro w
  rw [hlc.inner_apply_eq_inner_mvfderiv (hι p) TauCeti.inner_tangentSpace_sphere
      (hX.mdifferentiableAt (by simp)) (hJY.mdifferentiableAt (by simp)) w]
  have hfun : (fun q : S2 ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (sphereJ q (Y q))) =
      fun q : S2 ↦ cross3 (q : Euc3S) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q)) :=
    funext fun q ↦ mvfderiv_coe_sphereJ q (Y q)
  rw [hfun]
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Euc3S) (fun q : S2 ↦ (q : Euc3S)) p :=
    (hι p).mdifferentiableAt two_ne_zero
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Euc3S)
      (fun q : S2 ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q)) p :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hι p)
      (by simp) (hY.mdifferentiableAt (by simp))
  let fk (k : Fin 3) (q : S2) : ℝ := EuclideanSpace.proj k (q : Euc3S)
  let gk (k : Fin 3) (q : S2) : ℝ :=
    EuclideanSpace.proj k (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q))
  have hfk (k : Fin 3) : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fk k) p :=
    ((EuclideanSpace.proj k).contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp p h1
  have hgk (k : Fin 3) : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (gk k) p :=
    ((EuclideanSpace.proj k).contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp)).comp p h2
  have dfk (k : Fin 3) : mvfderiv (𝓡 2) (fk k) p (X p) =
      (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p (X p)) k := by
    have hp := mvfderiv_comp_apply p
      ((EuclideanSpace.proj k).contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
      h1 (X p)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
    exact hp
  have dgk (k : Fin 3) : mvfderiv (𝓡 2) (gk k) p (X p) =
      (mvfderiv (𝓡 2) (fun q : S2 ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q)) p (X p)) k := by
    have hp := mvfderiv_comp_apply p
      ((EuclideanSpace.proj k).contDiff.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
      h2 (X p)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
    exact hp
  have hsmul {c : S2 → ℝ} (hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ) c p) (e : Euc3S) :
      mvfderiv (𝓡 2) (c • (fun _ : S2 ↦ e)) p (X p) = (mvfderiv (𝓡 2) c p (X p)) • e := by
    have h := mvfderiv_smul (x := p) hc (mdifferentiableAt_const (c := e))
    rw [mvfderiv_const, smul_zero, zero_add] at h
    exact congrFun (congrArg DFunLike.coe h) (X p)
  have hcross_eq : (fun q : S2 ↦ cross3 (q : Euc3S) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q))) =
      (((fk 1 * gk 2) - (fk 2 * gk 1)) •
          (fun _ : S2 ↦ (EuclideanSpace.single 0 1 : Euc3S))) +
        ((((fk 2 * gk 0) - (fk 0 * gk 2)) •
            (fun _ : S2 ↦ (EuclideanSpace.single 1 1 : Euc3S))) +
          (((fk 0 * gk 1) - (fk 1 * gk 0)) •
            (fun _ : S2 ↦ (EuclideanSpace.single 2 1 : Euc3S)))) := by
    funext q; ext i; fin_cases i <;> simp [cross3, fk, gk, Euc3S]
  have hd (i j : Fin 3) : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fk i * gk j) p :=
    (hfk i).mul (hgk j)
  have hterm (i j : Fin 3) (e : Euc3S) :
      mvfderiv (𝓡 2) (((fk i * gk j) - (fk j * gk i)) •
        (fun _ : S2 ↦ e)) p (X p) =
      (mvfderiv (𝓡 2) (fk i) p (X p) * gk j p + fk i p * mvfderiv (𝓡 2) (gk j) p (X p) -
        (mvfderiv (𝓡 2) (fk j) p (X p) * gk i p + fk j p * mvfderiv (𝓡 2) (gk i) p (X p))) • e := by
    rw [hsmul ((hd i j).sub (hd j i)) e, mvfderiv_sub (hd i j) (hd j i),
      sub_apply, mvfderiv_mul (hfk i) (hgk j), mvfderiv_mul (hfk j) (hgk i),
      add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  have hmv : mvfderiv (𝓡 2) (fun q : S2 ↦ cross3 (q : Euc3S)
      (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q))) p (X p) =
      cross3 (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p (X p))
          (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) p (Y p)) +
        cross3 (p : Euc3S)
          (mvfderiv (𝓡 2) (fun q : S2 ↦ mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q (Y q)) p (X p)) := by
    rw [hcross_eq,
      mvfderiv_add (((hd 1 2).sub (hd 2 1)).smul
          (mdifferentiableAt_const (c := (EuclideanSpace.single 0 1 : Euc3S))))
        ((((hd 2 0).sub (hd 0 2)).smul
            (mdifferentiableAt_const (c := (EuclideanSpace.single 1 1 : Euc3S)))).add
          (((hd 0 1).sub (hd 1 0)).smul
            (mdifferentiableAt_const (c := (EuclideanSpace.single 2 1 : Euc3S))))),
      mvfderiv_add (((hd 2 0).sub (hd 0 2)).smul
          (mdifferentiableAt_const (c := (EuclideanSpace.single 1 1 : Euc3S))))
        (((hd 0 1).sub (hd 1 0)).smul
          (mdifferentiableAt_const (c := (EuclideanSpace.single 2 1 : Euc3S)))),
      add_apply, add_apply,
      hterm 1 2, hterm 2 0, hterm 0 1,
      dfk 0, dfk 1, dfk 2, dgk 0, dgk 1, dgk 2]
    ext i; fin_cases i <;> simp [cross3, fk, gk, Euc3S] <;> ring
  rw [hmv, inner_add_left,
    inner_cross3_orth_eq_zero p (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p (X p))
      (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p (Y p))
      (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p w),
    zero_add, inner_cross3_skew, ← mvfderiv_coe_sphereJ,
    ← hlc.inner_apply_eq_inner_mvfderiv (hι p) TauCeti.inner_tangentSpace_sphere
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) (sphereJ p w),
    ← inner_sphereJ_sphereJ p (leviCivitaConnection (𝓡 2) S2 Y p (X p)) (sphereJ p w),
    sphereJ_apply_sphereJ, inner_neg_right, neg_neg]

private def s2rPhi (q : S2R) : TangentSpace IS2R q →ₗ[ℝ] TangentSpace IS2R q where
  toFun v := (TauCeti.Manifold.tangentSpaceProdEquiv q).symm
    (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q v).1, 0)
  map_add' u v := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    simp only [map_add, Prod.fst_add, ContinuousLinearEquiv.apply_symm_apply,
      Prod.mk_add_mk, add_zero]
  map_smul' c v := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    simp only [map_smul, Prod.smul_fst, RingHom.id_apply,
      ContinuousLinearEquiv.apply_symm_apply, Prod.smul_mk, smul_zero]

private def s2rXi (q : S2R) : TangentSpace IS2R q :=
  (TauCeti.Manifold.tangentSpaceProdEquiv q).symm (0, (tangentSpaceCastModel 𝓘(ℝ) q.2).symm 1)

private def s2rEta (q : S2R) : Module.Dual ℝ (TangentSpace IS2R q) where
  toFun v := tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q v).2
  map_add' u v := by simp only [map_add, Prod.snd_add]
  map_smul' c v := by simp only [map_smul, Prod.smul_snd, RingHom.id_apply]

private theorem s2rXi_eq_prodVectorField :
    s2rXi = TauCeti.Manifold.prodVectorField (0 : Π p : S2, TangentSpace (𝓡 2) p)
      (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) := by
  funext r; apply (TauCeti.Manifold.tangentSpaceProdEquiv r).injective
  dsimp only [s2rXi]
  rw [ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  rfl

private theorem s2rPhi_apply_s2rPhi (q : S2R) (v : TangentSpace IS2R q) :
    s2rPhi q (s2rPhi q v) = -v + s2rEta q v • s2rXi q := by
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  have h1 : TauCeti.Manifold.tangentSpaceProdEquiv q (s2rPhi q (s2rPhi q v)) =
      (-(TauCeti.Manifold.tangentSpaceProdEquiv q v).1, 0) := by
    change TauCeti.Manifold.tangentSpaceProdEquiv q
      ((TauCeti.Manifold.tangentSpaceProdEquiv q).symm
        (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (s2rPhi q v)).1, 0)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have h1' : (TauCeti.Manifold.tangentSpaceProdEquiv q (s2rPhi q v)).1 =
        sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 := by
      change (TauCeti.Manifold.tangentSpaceProdEquiv q
        ((TauCeti.Manifold.tangentSpaceProdEquiv q).symm
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q v).1, 0))).1 = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [h1', sphereJ_apply_sphereJ]
  rw [h1, map_add, map_neg, map_smul]
  have hxi : TauCeti.Manifold.tangentSpaceProdEquiv q (s2rXi q) =
      (0, (tangentSpaceCastModel 𝓘(ℝ) q.2).symm 1) :=
    (TauCeti.Manifold.tangentSpaceProdEquiv q).apply_symm_apply _
  rw [hxi, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  apply Prod.ext
  · simp only [Prod.fst_neg]
  · simp only [Prod.snd_neg]
    apply (tangentSpaceCastModel 𝓘(ℝ) q.2).injective
    rw [map_zero, map_add, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    change 0 = -(s2rEta q v) + s2rEta q v • (1 : ℝ)
    simp only [smul_eq_mul, mul_one, neg_add_cancel]

private theorem contMDiff_s2rPhi_apply {X : Π q : S2R, TangentSpace IS2R q}
    (hX : ContMDiff IS2R IS2R.tangent ∞ (T% X)) :
    ContMDiff IS2R IS2R.tangent ∞
      (fun q : S2R ↦ (⟨q, s2rPhi q (X q)⟩ : TangentBundle IS2R S2R)) := by
  let V (a : Euc3S) : Π q : S2R, TangentSpace IS2R q :=
    TauCeti.Manifold.prodVectorField (sphereHeightGrad a) 0
  have hV (a : Euc3S) : ContMDiff IS2R IS2R.tangent ∞ (T% (V a)) :=
    TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_sphereHeightGrad a)
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
  have hfun : (fun q : S2R ↦ s2rPhi q (X q)) =
      (fun q ↦ inner ℝ (EuclideanSpace.single 0 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 0 1) +
      ((fun q ↦ inner ℝ (EuclideanSpace.single 1 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 1 1) +
      (fun q ↦ inner ℝ (EuclideanSpace.single 2 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 2 1)) := by
    funext q; apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    simp only [s2rPhi, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply', map_add, map_smul,
      V, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    exact sphere_tangent_decomp q.1 (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1)
  have hfun' : (fun q : S2R ↦ (⟨q, s2rPhi q (X q)⟩ : TangentBundle IS2R S2R)) =
      T% ((fun q ↦ inner ℝ (EuclideanSpace.single 0 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 0 1) +
      ((fun q ↦ inner ℝ (EuclideanSpace.single 1 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 1 1) +
      (fun q ↦ inner ℝ (EuclideanSpace.single 2 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) q.1
          (sphereJ q.1 (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1))) •
        V (EuclideanSpace.single 2 1))) :=
    funext fun q ↦ congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) × ℝ) q) (congrFun hfun q)
  rw [hfun']
  exact ((contMDiff_sphereJ_prod_coeff hX 0).smul_section (hV _)).add_section
    (((contMDiff_sphereJ_prod_coeff hX 1).smul_section (hV _)).add_section
      ((contMDiff_sphereJ_prod_coeff hX 2).smul_section (hV _)))

/-- The standard cosymplectic (`α = 0, β = 0`) almost contact metric structure on the product
Riemannian `3`-manifold `S² × ℝ`. -/
@[nolint defsWithUnderscore]
def sphereProdRealCosymplectic :
    TauCeti.Manifold.AlmostContactMetricStructure ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) where
  toAlmostContact q :=
    { φ := s2rPhi q
      ξ := s2rXi q
      η := s2rEta q
      η_ξ := by simp [s2rEta, s2rXi]
      φ_apply_φ v := s2rPhi_apply_s2rPhi q v }
  contMDiff_ξ := by
    change ContMDiff IS2R IS2R.tangent ∞ (T% s2rXi)
    rw [s2rXi_eq_prodVectorField]
    exact TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace (𝓡 2)))
      ((contMDiff_vectorSpace_iff_contDiff (E := ℝ) (n := ∞)).2 (contDiff_const (c := (1 : ℝ))))
  contMDiff_φ_apply _ hX := contMDiff_s2rPhi_apply hX
  inner_φ_φ q u v := by
    rw [TauCeti.Manifold.inner_tangentSpace_prod, TauCeti.Manifold.inner_tangentSpace_prod]
    simp only [s2rPhi, s2rEta, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply, inner_sphereJ_sphereJ, inner_zero_left, add_zero]
    change inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv q u).1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 =
      inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv q u).1
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 +
        inner ℝ (tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q u).2)
          (tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q v).2) -
        tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q u).2 *
          tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q v).2
    simp only [RCLike.inner_apply, conj_trivial]
    ring

private theorem sphereProdRealCosymplectic_covDerivPhi_heightGrad
    {X : Π r : S2R, TangentSpace IS2R r} (q : S2R) (a : Euc3S) :
    sphereProdRealCosymplectic.covDerivPhi X
      (TauCeti.Manifold.prodVectorField (sphereHeightGrad a) 0) q = 0 := by
  have hφV : (fun r : S2R ↦ sphereProdRealCosymplectic.φ r
      (TauCeti.Manifold.prodVectorField (sphereHeightGrad a) 0 r)) =
      TauCeti.Manifold.prodVectorField (fun p : S2 ↦ sphereJ p (sphereHeightGrad a p)) 0 := by
    funext r; apply (TauCeti.Manifold.tangentSpaceProdEquiv r).injective
    rw [TauCeti.Manifold.AlmostContactMetricStructure.φ_def]
    dsimp only [sphereProdRealCosymplectic, s2rPhi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    rfl
  rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def, hφV,
    TauCeti.Manifold.AlmostContactMetricStructure.φ_def]
  dsimp only [sphereProdRealCosymplectic, IS2R, S2R]
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  rw [map_sub, map_zero]
  have h1 := TauCeti.Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (I := 𝓡 2) (M := S2) (J := 𝓘(ℝ)) (N := ℝ)
    ((contMDiff_sphereJ_apply (contMDiff_sphereHeightGrad a)).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp)) (X q)
  have h2 := TauCeti.Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (I := 𝓡 2) (M := S2) (J := 𝓘(ℝ)) (N := ℝ)
    ((contMDiff_sphereHeightGrad a).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp)) (X q)
  change TauCeti.Manifold.tangentSpaceProdEquiv q (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (S2 × ℝ) (TauCeti.Manifold.prodVectorField (fun p ↦ sphereJ p (sphereHeightGrad a p))
        (fun _ ↦ 0)) q (X q)) -
    TauCeti.Manifold.tangentSpaceProdEquiv q
      (s2rPhi q (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ)) (S2 × ℝ)
        (TauCeti.Manifold.prodVectorField (sphereHeightGrad a) (fun _ ↦ 0)) q (X q))) = 0
  have h2' : TauCeti.Manifold.tangentSpaceProdEquiv q (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (S2 × ℝ) (TauCeti.Manifold.prodVectorField (sphereHeightGrad a) (fun _ ↦ 0)) q (X q)) =
      (leviCivitaConnection (𝓡 2) S2 (sphereHeightGrad a) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1,
      leviCivitaConnection 𝓘(ℝ) ℝ (fun _ ↦ 0) q.2
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).2) := h2
  rw [← (TauCeti.Manifold.tangentSpaceProdEquiv q).apply_symm_apply
    (leviCivitaConnection (𝓡 2) S2 (sphereHeightGrad a) q.1
      (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1,
    leviCivitaConnection 𝓘(ℝ) ℝ (fun _ ↦ 0) q.2
      (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).2)] at h2'
  have h2'' := congrArg (fun v ↦ TauCeti.Manifold.tangentSpaceProdEquiv q (s2rPhi q v))
    ((TauCeti.Manifold.tangentSpaceProdEquiv q).injective h2')
  rw [h1, h2'']
  simp only [s2rPhi, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, Prod.mk_sub_mk, sub_self,
    leviCivita_sphereJ_parallel q.1 _ (contMDiff_sphereHeightGrad a)]
  change (0, (leviCivitaConnection 𝓘(ℝ) ℝ (0 : Π y : ℝ, TangentSpace 𝓘(ℝ) y) q.2)
    ((TauCeti.Manifold.tangentSpaceProdEquiv q) (X q)).2 - 0) = 0
  simp [CovariantDerivative.zero]

private theorem sphereProdRealCosymplectic_covDerivPhi_ξ
    {X : Π r : S2R, TangentSpace IS2R r} (q : S2R) :
    sphereProdRealCosymplectic.covDerivPhi X sphereProdRealCosymplectic.ξ q = 0 := by
  have hφξ : (fun r : S2R ↦ sphereProdRealCosymplectic.φ r (sphereProdRealCosymplectic.ξ r)) =
      0 := funext sphereProdRealCosymplectic.φ_ξ
  rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def, hφξ,
    ((leviCivitaConnection IS2R S2R).isCovariantDerivativeOn (s := Set.univ)).zero
      (Set.mem_univ q), zero_apply, zero_sub, neg_eq_zero,
    TauCeti.Manifold.AlmostContactMetricStructure.φ_def]
  have hξ_prod : sphereProdRealCosymplectic.ξ =
      TauCeti.Manifold.prodVectorField (0 : Π p : S2, TangentSpace (𝓡 2) p)
        (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) := by
    funext r
    rw [TauCeti.Manifold.AlmostContactMetricStructure.ξ_def]
    exact congrFun s2rXi_eq_prodVectorField r
  have h1 := TauCeti.Manifold.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
    (I := 𝓡 2) (M := S2) (J := 𝓘(ℝ)) (N := ℝ)
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace (𝓡 2))).mdifferentiableAt (by simp))
    (((contMDiff_vectorSpace_iff_contDiff (E := ℝ) (n := ∞)).2
      (contDiff_const (c := (1 : ℝ)))).mdifferentiableAt (by simp))
    (X q)
  have h1' : TauCeti.Manifold.tangentSpaceProdEquiv q
      (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ)) (S2 × ℝ)
        (TauCeti.Manifold.prodVectorField (0 : Π p : S2, TangentSpace (𝓡 2) p)
          (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) q (X q)) =
      (leviCivitaConnection (𝓡 2) S2 (0 : Π p : S2, TangentSpace (𝓡 2) p) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1,
      leviCivitaConnection 𝓘(ℝ) ℝ (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) q.2
        (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).2) := h1
  rw [← (TauCeti.Manifold.tangentSpaceProdEquiv q).apply_symm_apply
    (leviCivitaConnection (𝓡 2) S2 (0 : Π p : S2, TangentSpace (𝓡 2) p) q.1
      (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).1,
    leviCivitaConnection 𝓘(ℝ) ℝ (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ) t).symm 1) q.2
      (TauCeti.Manifold.tangentSpaceProdEquiv q (X q)).2)] at h1'
  have h1'' := congrArg (fun v ↦ TauCeti.Manifold.tangentSpaceProdEquiv q (s2rPhi q v))
    ((TauCeti.Manifold.tangentSpaceProdEquiv q).injective h1')
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  rw [map_zero, hξ_prod]
  dsimp only [sphereProdRealCosymplectic, IS2R, S2R]
  rw [h1'']
  dsimp only [s2rPhi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ((leviCivitaConnection (𝓡 2) S2).isCovariantDerivativeOn (s := Set.univ)).zero
      (Set.mem_univ q.1), zero_apply, map_zero]
  rfl

/-- The almost contact metric structure `sphereProdRealCosymplectic` on `S² × ℝ` is cosymplectic
(`α = 0, β = 0`). -/
theorem isCosymplectic_sphereProdRealCosymplectic :
    sphereProdRealCosymplectic.IsCosymplectic := by
  rw [TauCeti.Manifold.AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY q
  have hcoeff (i : Fin 3) : ContMDiff IS2R 𝓘(ℝ) ∞
      (fun r : S2R ↦ inner ℝ (EuclideanSpace.single i 1)
        (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1)) := by
    have heq : (fun r : S2R ↦ inner ℝ (EuclideanSpace.single i 1)
        (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1)) =
        fun r : S2R ↦ (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1).ofLp i := by
      funext r; rw [inner_euc3_eq]; fin_cases i <;> simp
    rw [heq]
    exact contMDiff_s2rProjSphere_coord hY i
  let V (a : Euc3S) : Π r : S2R, TangentSpace IS2R r :=
    TauCeti.Manifold.prodVectorField (sphereHeightGrad a) 0
  have hV (a : Euc3S) : ContMDiff IS2R IS2R.tangent ∞ (T% (V a)) :=
    TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_sphereHeightGrad a)
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
  have hY_eq : Y =
      (fun r ↦ inner ℝ (EuclideanSpace.single 0 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1)) • V (EuclideanSpace.single 0 1) +
      ((fun r ↦ inner ℝ (EuclideanSpace.single 1 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1)) • V (EuclideanSpace.single 1 1) +
      ((fun r ↦ inner ℝ (EuclideanSpace.single 2 1) (mvfderiv (𝓡 2) ((↑) : S2 → Euc3S) r.1
          (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1)) • V (EuclideanSpace.single 2 1) +
      (fun r ↦ sphereProdRealCosymplectic.η r (Y r)) • sphereProdRealCosymplectic.ξ)) := by
    funext r; apply (TauCeti.Manifold.tangentSpaceProdEquiv r).injective
    have hξr : TauCeti.Manifold.tangentSpaceProdEquiv r (sphereProdRealCosymplectic.ξ r) =
        (0, (tangentSpaceCastModel 𝓘(ℝ) r.2).symm 1) := by
      rw [TauCeti.Manifold.AlmostContactMetricStructure.ξ_def]
      dsimp only [sphereProdRealCosymplectic, s2rXi]
      exact (TauCeti.Manifold.tangentSpaceProdEquiv r).apply_symm_apply _
    simp only [Pi.add_apply, Pi.smul_apply', map_add, map_smul, hξr, V,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext
      (sphere_tangent_decomp r.1 (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).1) ?_
    change (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).2 =
      (tangentSpaceCastModel 𝓘(ℝ) r.2 (TauCeti.Manifold.tangentSpaceProdEquiv r (Y r)).2) •
        (tangentSpaceCastModel 𝓘(ℝ) r.2).symm 1
    apply (tangentSpaceCastModel 𝓘(ℝ) r.2).injective; simp
  have hf₃ := sphereProdRealCosymplectic.contMDiff_η_apply hY
  have hξc : ContMDiff IS2R IS2R.tangent ∞ (T% sphereProdRealCosymplectic.ξ) :=
    sphereProdRealCosymplectic.contMDiff_ξ
  have hterm (i : Fin 3) := (hcoeff i).smul_section (hV (EuclideanSpace.single i 1))
  have hterm3 := hf₃.smul_section hξc
  rw [hY_eq,
    sphereProdRealCosymplectic.covDerivPhi_add_right _ (hterm 0)
      ((hterm 1).add_section ((hterm 2).add_section hterm3)) q,
    sphereProdRealCosymplectic.covDerivPhi_add_right _ (hterm 1) ((hterm 2).add_section hterm3) q,
    sphereProdRealCosymplectic.covDerivPhi_add_right _ (hterm 2) hterm3 q,
    sphereProdRealCosymplectic.covDerivPhi_smul_right _ (hcoeff 0) (hV _) q,
    sphereProdRealCosymplectic.covDerivPhi_smul_right _ (hcoeff 1) (hV _) q,
    sphereProdRealCosymplectic.covDerivPhi_smul_right _ (hcoeff 2) (hV _) q,
    sphereProdRealCosymplectic.covDerivPhi_smul_right _ hf₃ hξc q]
  dsimp only [V]
  rw [sphereProdRealCosymplectic_covDerivPhi_heightGrad,
    sphereProdRealCosymplectic_covDerivPhi_heightGrad,
    sphereProdRealCosymplectic_covDerivPhi_heightGrad,
    sphereProdRealCosymplectic_covDerivPhi_ξ]
  simp

/-- The Ricci tensor of `S² × ℝ` is `Ric(u, v) = ⟪u, v⟫ - η(u) η(v)`. -/
theorem ricciTensor_sphereProdRealCosymplectic_eq
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).ricciTensor q u v =
      inner ℝ u v - sphereProdRealCosymplectic.η q u * sphereProdRealCosymplectic.η q v := by
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod q u v,
    TauCeti.ricciTensor_sphere q.1,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space q.2,
    LinearMap.zero_apply, LinearMap.zero_apply, add_zero,
    TauCeti.Manifold.inner_tangentSpace_prod q u v]
  have hη (w : TangentSpace IS2R q) :
      sphereProdRealCosymplectic.η q w =
        tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q w).2 := by
    rw [TauCeti.Manifold.AlmostContactMetricStructure.η_def]
    dsimp only [sphereProdRealCosymplectic, s2rEta, S2, S2R, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hη u, hη v]
  change (2 - 1) * _ = _ +
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q u).2)
        (tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q v).2) -
    tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q u).2 *
      tangentSpaceCastModel 𝓘(ℝ) q.2 (TauCeti.Manifold.tangentSpaceProdEquiv q v).2
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The scalar curvature of `S² × ℝ` is identically `2`. -/
theorem scalarCurvature_sphereProdRealCosymplectic
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).scalarCurvature q = 2 := by
  rw [TauCeti.Manifold.scalarCurvature_leviCivitaConnection_prod q,
    TauCeti.scalarCurvature_sphere q.1,
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space q.2, add_zero]
  norm_num

/-- Cosymplectic `S² × ℝ` (`α = 0, β = 0`) admits the steady $\eta$-Einstein soliton
`(g, ξ, 0, 1)`. -/
theorem isEtaEinsteinSoliton_sphereProdRealCosymplectic :
    IsEtaEinsteinSoliton ((𝓡 2).prod 𝓘(ℝ)) sphereProdRealCosymplectic
      sphereProdRealCosymplectic.ξ 0 1 where
  contMDiff := sphereProdRealCosymplectic.contMDiff_ξ
  soliton_eq q u v := by
    rw [lieDerivMetric_ξ_of_isTransSasakian isCosymplectic_sphereProdRealCosymplectic q u v,
      ricciTensor_sphereProdRealCosymplectic_eq q u v,
      scalarCurvature_sphereProdRealCosymplectic q]
    simp only [Pi.zero_apply]
    ring

/-- The Ricci tensor of `S² × ℝ` is parallel (`∇ Ric = 0`), hence both Codazzi type and cyclic
parallel. -/
theorem derivRicciTensor_sphereProdRealCosymplectic_eq_zero
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
    (u v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).derivRicciTensor q u v w = 0 := by
  obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := IS2R)
    (F := EuclideanSpace ℝ (Fin 2) × ℝ) (n := ∞) u
  obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := IS2R)
    (F := EuclideanSpace ℝ (Fin 2) × ℝ) (n := ∞) v
  let cov := leviCivitaConnection IS2R S2R
  have hmc := isMetricCompatible_leviCivitaConnection (I := IS2R) (M := S2R)
  rw [cov.derivRicciTensor_apply
    (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)) w]
  have hfun : (fun r : S2R ↦ cov.ricciTensor r (B r) (C r)) =
      (fun r ↦ inner ℝ (B r) (C r)) -
        (fun r ↦ sphereProdRealCosymplectic.η r (B r)) *
          (fun r ↦ sphereProdRealCosymplectic.η r (C r)) :=
    funext fun r ↦ ricciTensor_sphereProdRealCosymplectic_eq r (B r) (C r)
  have hBC : MDifferentiableAt IS2R 𝓘(ℝ) (fun r : S2R ↦ inner ℝ (B r) (C r)) q :=
    (ContMDiff.inner_bundle (IB := IS2R) (F := EuclideanSpace ℝ (Fin 2) × ℝ)
      (E := fun r : S2R ↦ TangentSpace IS2R r) (b := id) hB hC).mdifferentiableAt (by simp)
  have hηB :
      MDifferentiableAt IS2R 𝓘(ℝ) (fun r : S2R ↦ sphereProdRealCosymplectic.η r (B r)) q :=
    (sphereProdRealCosymplectic.contMDiff_η_apply hB).mdifferentiableAt (by simp)
  have hηC :
      MDifferentiableAt IS2R 𝓘(ℝ) (fun r : S2R ↦ sphereProdRealCosymplectic.η r (C r)) q :=
    (sphereProdRealCosymplectic.contMDiff_η_apply hC).mdifferentiableAt (by simp)
  have hη_deriv {D : Π r : S2R, TangentSpace IS2R r}
      (hD : ContMDiff IS2R IS2R.tangent ∞ (T% D)) :
      mvfderiv IS2R (fun r ↦ sphereProdRealCosymplectic.η r (D r)) q w =
        sphereProdRealCosymplectic.η q (cov D q w) := by
    have hcovη := isCosymplectic_sphereProdRealCosymplectic.covDerivEta_eq
      (FiberBundle.extend (EuclideanSpace ℝ (Fin 2) × ℝ) w) hD q
    rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivEta_def,
      FiberBundle.extend_apply_self] at hcovη
    simp only [Pi.zero_apply, neg_zero, zero_mul, add_zero] at hcovη
    exact sub_eq_zero.1 hcovη
  have hmetric := hmc.mvfderiv_inner_eq (FiberBundle.extend (EuclideanSpace ℝ (Fin 2) × ℝ) w)
    (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)) (x := q)
  dsimp only at hmetric
  rw [FiberBundle.extend_apply_self] at hmetric
  rw [hfun, mvfderiv_sub hBC (hηB.mul hηC), mvfderiv_mul hηB hηC, sub_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hmetric, hη_deriv hB, hη_deriv hC,
    ricciTensor_sphereProdRealCosymplectic_eq, ricciTensor_sphereProdRealCosymplectic_eq]
  ring

/-- The product Riemannian `3`-manifold `S² × ℝ` has Codazzi type Ricci tensor (`Ric ≠ 0` and
`∇ Ric = 0`), realizing Theorem 4.1 (`theorem_4_1`), Corollary 4.2 (`corollary_4_1`), and
`isCosymplectic_and_isSteadySoliton_of_codazzi` at `(α, β, λ, μ) = (0, 0, 0, 1)`. -/
theorem hasCodazziRicciTensor_sphereProdReal :
    HasCodazziRicciTensor ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  let p₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q₀ : S2R := (p₀, 0)
  let u₁ : TangentSpace (𝓡 2) p₀ := sphereHeightGrad (EuclideanSpace.single 1 1) p₀
  let u₀ : TangentSpace IS2R q₀ := (TauCeti.Manifold.tangentSpaceProdEquiv q₀).symm (u₁, 0)
  have hη : sphereProdRealCosymplectic.η q₀ u₀ = 0 := by
    rw [TauCeti.Manifold.AlmostContactMetricStructure.η_def]
    dsimp only [sphereProdRealCosymplectic, s2rEta, LinearMap.coe_mk, AddHom.coe_mk, u₀]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero]
  have hu : inner ℝ u₀ u₀ = 1 := by
    rw [TauCeti.Manifold.inner_tangentSpace_prod]
    simp only [u₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero,
      TauCeti.inner_tangentSpace_sphere, u₁, sphereHeightGrad,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
    rw [inner_euc3_eq, inner_euc3_eq]; simp [p₀]
  refine ⟨⟨q₀, u₀, u₀, by rw [ricciTensor_sphereProdRealCosymplectic_eq, hη, hu]; norm_num⟩,
    fun q u v w ↦ ?_⟩
  rw [derivRicciTensor_sphereProdRealCosymplectic_eq_zero,
    derivRicciTensor_sphereProdRealCosymplectic_eq_zero]

/-- The product Riemannian `3`-manifold `S² × ℝ` has cyclic parallel Ricci tensor (`Ric ≠ 0` and
`∇ Ric = 0`). -/
theorem hasCyclicParallelRicciTensor_sphereProdReal :
    HasCyclicParallelRicciTensor ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
  ⟨hasCodazziRicciTensor_sphereProdReal.1, fun q u v w ↦ by
    simp [derivRicciTensor_sphereProdRealCosymplectic_eq_zero]⟩

/-- On cosymplectic `S² × ℝ`, `R(ξ, u) v = 0` identically (hence `R(ξ, X) · S = 0`). -/
theorem curvatureTensor_ξ_sphereProdRealCosymplectic_eq_zero
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q) :
    (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).curvatureTensor q
        (sphereProdRealCosymplectic.ξ q) u v = 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  rw [curvatureTensor_ξ_left isCosymplectic_sphereProdRealCosymplectic hdim q u v]
  simp

/-- **Corollary 4.5 & Theorem 5.1 counterexample**: `S² × ℝ` (`α = 0, β = 0`) admits the steady
$\eta$-Einstein soliton `(g, ξ, 0, 1)` with `μ = 1 ≠ 0 = β`, has both Codazzi type and cyclic
parallel Ricci tensor (`Ric ≠ 0`, `∇ Ric = 0`), and satisfies `R(ξ, u) v = 0`, yet
`¬ IsExpandingSoliton 0` and `S² × ℝ` is not Einstein (`¬ ∃ a, Ric = a g`). -/
theorem not_isExpandingSoliton_and_not_isEinstein_sphereProdRealCosymplectic :
    IsEtaEinsteinSoliton ((𝓡 2).prod 𝓘(ℝ)) sphereProdRealCosymplectic
      sphereProdRealCosymplectic.ξ 0 1 ∧
    HasCodazziRicciTensor ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ∧
    HasCyclicParallelRicciTensor ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ∧
    (∀ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
        (u v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q),
      (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).curvatureTensor q
          (sphereProdRealCosymplectic.ξ q) u v = 0) ∧
    ¬ IsExpandingSoliton (0 : ℝ) ∧
    ¬ ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ℝ,
      ∀ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
        (u v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) q),
      (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)).ricciTensor q u v =
        a q * inner ℝ u v := by
  let p₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q₀ : S2R := (p₀, 0)
  let u₁ : TangentSpace (𝓡 2) p₀ := sphereHeightGrad (EuclideanSpace.single 1 1) p₀
  let u₀ : TangentSpace IS2R q₀ := (TauCeti.Manifold.tangentSpaceProdEquiv q₀).symm (u₁, 0)
  have hη : sphereProdRealCosymplectic.η q₀ u₀ = 0 := by
    rw [TauCeti.Manifold.AlmostContactMetricStructure.η_def]
    dsimp only [sphereProdRealCosymplectic, s2rEta, LinearMap.coe_mk, AddHom.coe_mk, u₀]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero]
  have hu : inner ℝ u₀ u₀ = 1 := by
    rw [TauCeti.Manifold.inner_tangentSpace_prod]
    simp only [u₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero,
      TauCeti.inner_tangentSpace_sphere, u₁, sphereHeightGrad,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
    rw [inner_euc3_eq, inner_euc3_eq]; simp [p₀]
  refine ⟨isEtaEinsteinSoliton_sphereProdRealCosymplectic,
    hasCodazziRicciTensor_sphereProdReal,
    hasCyclicParallelRicciTensor_sphereProdReal,
    curvatureTensor_ξ_sphereProdRealCosymplectic_eq_zero,
    by rw [isExpandingSoliton_iff]; norm_num, fun ⟨a, ha⟩ ↦ ?_⟩
  have h1 := ha q₀ u₀ u₀
  have h2 := ha q₀ (sphereProdRealCosymplectic.ξ q₀) (sphereProdRealCosymplectic.ξ q₀)
  simp only [ricciTensor_sphereProdRealCosymplectic_eq, sphereProdRealCosymplectic.inner_ξ_ξ,
    sphereProdRealCosymplectic.η_ξ, hη, hu] at h1 h2
  linarith

/-- Cosymplectic `S² × ℝ` (`α = 0, β = 0`) is Einstein semi-symmetric (`R · E = 0`), also
confirming the necessity of `a² ≠ b²` in Theorem 6.2 (`theorem_6_1`). -/
theorem isEinsteinSemiSymmetric_sphereProdRealCosymplectic :
    IsEinsteinSemiSymmetric ((𝓡 2).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  intro q u v p w
  have hmc := isMetricCompatible_leviCivitaConnection (I := IS2R) (M := S2R)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hRξ (z : TangentSpace IS2R q) :
      sphereProdRealCosymplectic.η q
        ((leviCivitaConnection IS2R S2R).curvatureTensor q u v z) = 0 := by
    rw [← sphereProdRealCosymplectic.inner_ξ_right,
      ← (leviCivitaConnection IS2R S2R).riemannCurvatureTensor_apply q u v z
        (sphereProdRealCosymplectic.ξ q),
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last (leviCivitaConnection IS2R S2R) hmc,
      (leviCivitaConnection IS2R S2R).riemannCurvatureTensor_apply,
      isCosymplectic_sphereProdRealCosymplectic.curvatureTensor_ξ_const hdim q u v]
    simp
  have hskew : inner ℝ ((leviCivitaConnection IS2R S2R).curvatureTensor q u v p) w +
      inner ℝ p ((leviCivitaConnection IS2R S2R).curvatureTensor q u v w) = 0 := by
    have h1 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection IS2R S2R) hmc q u v p w
    simp only [(leviCivitaConnection IS2R S2R).riemannCurvatureTensor_apply] at h1
    rw [h1, real_inner_comm]
    ring
  simp only [einsteinTensor_apply, ricciTensor_sphereProdRealCosymplectic_eq,
    scalarCurvature_sphereProdRealCosymplectic, hRξ]
  linear_combination (1 - 2 / 3 : ℝ) * hskew

end SphereProdRealCounterexample

end Papers.arxiv_2104_04791
