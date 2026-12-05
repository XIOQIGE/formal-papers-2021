module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Concrete 2-Dimensional Paracomplex Riemannian Space-Form Models

Explicit 2-dimensional almost paracomplex Riemannian space-forms
(`AlmostParacomplexMetricStructure`, `AlmostParacomplexMetricStructure.IsSpaceForm2D`) on
`EuclideanSpace ℝ (Fin 2)` and its conformal metric copy `WithMetric`:

1. **`flatParacomplex2D`**: `EuclideanSpace ℝ (Fin 2)` with the standard Euclidean metric $h_0$ and
   paracomplex reflection $P(v_0, v_1) = (v_0, -v_1)$. This is a flat ($k' = 0$) $\mathcal{W}_0$
   paracomplex space-form with vanishing Lee forms $\theta' = \theta'^* = 0$.
2. **`conformalParacomplex2D`**: `WithMetric conformalMetric2D` carrying the conformally rescaled
   metric $g_{\mathrm{conf}}(x) = e^{2x_0} h_0$ and the same paracomplex structure $P$. This is a
   flat ($k' = 0$) 2-dimensional paracomplex space-form in $\mathcal{W}_1 \setminus \mathcal{W}_0$
   with non-vanishing Lee forms $\theta'(\partial_0) = 2$ and $\theta'^*(\partial_0) = -2$.

These models establish joint non-vacuity of the 2D paracomplex space-form and $\mathcal{W}_0$ /
non-$\mathcal{W}_0$ hypotheses in Sections 2 and 3 of `arXiv:2104.11053`, and
`conformalParacomplex2D` supplies the explicit witness for the erratum in `\eqref{S-Rijkl}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2104_11053

/-- Standard 2-dimensional Euclidean space `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem E2_dim : Module.finrank ℝ E2 = 2 := by simp [E2]

/-- Orthonormal basis vector `e₀ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def e2_0 : E2 := EuclideanSpace.single 0 1

/-- Orthonormal basis vector `e₁ = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def e2_1 : E2 := EuclideanSpace.single 1 1

theorem e2_0_def : e2_0 = EuclideanSpace.single 0 1 := rfl
theorem e2_1_def : e2_1 = EuclideanSpace.single 1 1 := rfl

@[simp] theorem e2_0_apply_zero : e2_0 0 = 1 := by simp [e2_0]
@[simp] theorem e2_0_apply_one : e2_0 1 = 0 := by simp [e2_0]
@[simp] theorem e2_1_apply_zero : e2_1 0 = 0 := by simp [e2_1]
@[simp] theorem e2_1_apply_one : e2_1 1 = 1 := by simp [e2_1]

theorem inner_e2_0_e2_0 : inner ℝ e2_0 e2_0 = 1 := by simp [e2_0]

theorem inner_e2_1_e2_1 : inner ℝ e2_1 e2_1 = 1 := by simp [e2_1]

theorem inner_e2_0_e2_1 : inner ℝ e2_0 e2_1 = 0 := by
  simp [e2_0, e2_1, EuclideanSpace.inner_single_left]

theorem inner_e2_0_left (v : E2) : inner ℝ e2_0 v = v 0 := by
  simp [e2_0, EuclideanSpace.inner_single_left]

theorem inner_e2_0_right (v : E2) : inner ℝ v e2_0 = v 0 := by
  simp [e2_0, EuclideanSpace.inner_single_right]

/-- Linear reflection `P(v₀, v₁) = (v₀, -v₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def paracomplexLinear2D : E2 →ₗ[ℝ] E2 where
  toFun v := !₂[v 0, -v 1]
  map_add' u v := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i; fin_cases i <;> simp

@[simp] theorem paracomplexLinear2D_apply_zero (v : E2) : paracomplexLinear2D v 0 = v 0 := rfl

@[simp] theorem paracomplexLinear2D_apply_one (v : E2) : paracomplexLinear2D v 1 = -v 1 := rfl

@[simp] theorem paracomplexLinear2D_e2_0 : paracomplexLinear2D e2_0 = e2_0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem paracomplexLinear2D_e2_1 : paracomplexLinear2D e2_1 = -e2_1 := by
  ext i; fin_cases i <;> simp

theorem paracomplexLinear2D_involutive (v : E2) :
    paracomplexLinear2D (paracomplexLinear2D v) = v := by
  ext i; fin_cases i <;> simp

theorem trace_paracomplexLinear2D : LinearMap.trace ℝ E2 paracomplexLinear2D = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, Fin.sum_univ_two]
  simp [b, paracomplexLinear2D, LinearMap.toMatrix_apply]

theorem euclid_inner_paracomplexLinear2D (u v : E2) :
    inner ℝ (paracomplexLinear2D u) (paracomplexLinear2D v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, paracomplexLinear2D_apply_zero,
    paracomplexLinear2D_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-! ### Model A: Flat $\mathcal{W}_0$ Paracomplex Space-Form on $\mathbb{R}^2$ -/

/-- View a vector of `E2` as a tangent vector of `E2` at `y`. -/
@[expose] def ofE2Flat (y : E2) (v : E2) : TangentSpace 𝓘(ℝ, E2) y := v

/-- Read a tangent vector of `E2` at `y` as a vector of `E2`. -/
@[expose] def toE2Flat {y : E2} (v : TangentSpace 𝓘(ℝ, E2) y) : E2 := v

/-- The standard flat 2-dimensional paracomplex Riemannian manifold `(ℝ², P, h₀)` with
`P(v₀, v₁) = (v₀, -v₁)`. -/
@[expose] def flatParacomplex2D : AlmostParacomplexMetricStructure 𝓘(ℝ, E2) E2 where
  P _ := paracomplexLinear2D
  P_apply_P _ v := paracomplexLinear2D_involutive v
  trace_P _ := trace_paracomplexLinear2D
  contMDiff_P_apply {s} hs y₀ := by
    have hs' := (contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2)) y₀).mp (hs y₀)
    rw [contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2))]
    simp only [trivializationAt_model_space_apply] at hs' ⊢
    exact paracomplexLinear2D.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp y₀ hs'
  inner_P_P _ u v := euclid_inner_paracomplexLinear2D u v

private theorem contMDiff_constSectionE2 (u : E2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (fun y : E2 ↦ ofE2Flat y u)) := by
  intro y₀
  rw [contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2))]
  simpa [ofE2Flat, TangentBundle.trivializationAt_apply] using
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (x := y₀) (c := u))

theorem flatParacomplex2D_isW0 : flatParacomplex2D.IsW0 := by
  intro y u v
  let cU : Π z : E2, TangentSpace 𝓘(ℝ, E2) z := fun z ↦ ofE2Flat z (toE2Flat u)
  let cV : Π z : E2, TangentSpace 𝓘(ℝ, E2) z := fun z ↦ ofE2Flat z (toE2Flat v)
  change flatParacomplex2D.covDerivPOp y (cU y) (cV y) = 0
  rw [flatParacomplex2D.covDerivPOp_eq_covDerivP cU (contMDiff_constSectionE2 (toE2Flat v)) y,
    AlmostParacomplexMetricStructure.covDerivP_def]
  have h1 := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (differentiableAt_const (x := y) (paracomplexLinear2D (toE2Flat v))) (toE2Flat u)
  have h2 := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (differentiableAt_const (x := y) (toE2Flat v)) (toE2Flat u)
  simp only [fderiv_const_apply, zero_apply, EmbeddingLike.map_eq_zero_iff] at h1 h2
  exact show (leviCivitaConnection 𝓘(ℝ, E2) E2
      (fun _ : E2 ↦ paracomplexLinear2D (toE2Flat v)) y)
      ((tangentSpaceCastModel 𝓘(ℝ, E2) y).symm (toE2Flat u)) -
    flatParacomplex2D.P y
      ((leviCivitaConnection 𝓘(ℝ, E2) E2 (fun _ : E2 ↦ toE2Flat v) y)
        ((tangentSpaceCastModel 𝓘(ℝ, E2) y).symm (toE2Flat u))) = 0 by
    rw [h1, h2, (flatParacomplex2D.P y).map_zero, sub_self]

theorem flatParacomplex2D_leeFormTheta (y : E2) (v : TangentSpace 𝓘(ℝ, E2) y) :
    flatParacomplex2D.leeFormTheta y v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E2) y)
  rw [flatParacomplex2D.leeFormTheta_eq_sum_of_orthonormalBasis y b v]
  simp [AlmostParacomplexMetricStructure.tensorF_def, flatParacomplex2D_isW0 y]

theorem flatParacomplex2D_leeFormThetaStar (y : E2) (v : TangentSpace 𝓘(ℝ, E2) y) :
    flatParacomplex2D.leeFormThetaStar y v = 0 := by
  rw [flatParacomplex2D.leeFormThetaStar_eq_neg_leeFormTheta_P,
    flatParacomplex2D_leeFormTheta, neg_zero]

theorem flatParacomplex2D_isSpaceForm2D :
    AlmostParacomplexMetricStructure.IsSpaceForm2D 𝓘(ℝ, E2) E2 (fun _ : E2 ↦ (0 : ℝ)) := by
  refine ⟨by simp [E2], fun y u v w ↦ ?_⟩
  rw [zero_smul]
  have hcurv := (leviCivitaConnection 𝓘(ℝ, E2) E2).curvatureTensor_apply
    (X := fun z : E2 ↦ ofE2Flat z (toE2Flat u))
    (Y := fun z : E2 ↦ ofE2Flat z (toE2Flat v))
    (σ := fun z : E2 ↦ ofE2Flat z (toE2Flat w))
    y (contMDiff_constSectionE2 (toE2Flat u))
    (contMDiff_constSectionE2 (toE2Flat v))
    (contMDiff_constSectionE2 (toE2Flat w))
  have hconst : ∀ (z : E2) (a b : E2),
      leviCivitaConnection 𝓘(ℝ, E2) E2 (fun z' : E2 ↦ ofE2Flat z' b) z (ofE2Flat z a) = 0 :=
    fun z a b ↦ by
      have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
        (differentiableAt_const (x := z) b) a
      simp only [fderiv_const_apply, zero_apply, EmbeddingLike.map_eq_zero_iff] at h
      exact h
  have hconst_fn : ∀ a b : E2,
      (fun z : E2 ↦ leviCivitaConnection 𝓘(ℝ, E2) E2
        (fun z' : E2 ↦ ofE2Flat z' b) z (ofE2Flat z a)) =
      fun z : E2 ↦ ofE2Flat z 0 := fun a b ↦ funext fun z ↦ hconst z a b
  have hbr : VectorField.mlieBracket 𝓘(ℝ, E2)
      (fun z : E2 ↦ ofE2Flat z (toE2Flat u))
      (fun z : E2 ↦ ofE2Flat z (toE2Flat v)) y = 0 :=
    VectorField.mlieBracket_const_model_space (F := E2) (toE2Flat u) (toE2Flat v) y
  change (leviCivitaConnection 𝓘(ℝ, E2) E2).curvatureTensor y
    (ofE2Flat y (toE2Flat u)) (ofE2Flat y (toE2Flat v)) (ofE2Flat y (toE2Flat w)) = 0
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, hbr, hconst_fn, hconst_fn,
    hconst, hconst]
  simp

/-! ### Model B: Conformal Flat $\mathcal{W}_1 \setminus \mathcal{W}_0$ Space-Form -/

/-- Conformal factor `x ↦ exp(2 x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def conformalFactor2D (x : E2) : ℝ := Real.exp (2 * x 0)

theorem conformalFactor2D_def (x : E2) : conformalFactor2D x = Real.exp (2 * x 0) := rfl

theorem contMDiff_conformalFactor2D : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ conformalFactor2D := by
  have heq : conformalFactor2D = fun x : E2 ↦ Real.exp (2 * (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) x) :=
    funext fun x ↦ by simp [conformalFactor2D, e2_0, EuclideanSpace.inner_single_left]
  rw [heq]
  exact ((contDiff_const.mul (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ).contDiff).exp).contMDiff

theorem conformalFactor2D_pos (x : E2) : 0 < conformalFactor2D x :=
  Real.exp_pos _

/-- Conformally rescaled Riemannian metric `g_conf(x) = e^{2 x₀} h₀` on `E2`. -/
@[expose] def conformalMetric2D :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, E2)) (n := ∞) (F := E2) (V := fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x)).rescale
    conformalFactor2D contMDiff_conformalFactor2D conformalFactor2D_pos

/-- `ConformalModel2D` is `EuclideanSpace ℝ (Fin 2)` equipped with `g_conf(x) = e^{2 x₀} h₀`. -/
abbrev ConformalModel2D := TauCeti.WithMetric conformalMetric2D

instance : T2Space ConformalModel2D where
  t2 x y h := by
    obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ :=
      t2_separation (TauCeti.WithMetric.ofWithMetric_injective.ne h)
    exact ⟨TauCeti.WithMetric.ofWithMetric ⁻¹' U, TauCeti.WithMetric.ofWithMetric ⁻¹' V,
      hU.preimage TauCeti.WithMetric.continuous_ofWithMetric,
      hV.preimage TauCeti.WithMetric.continuous_ofWithMetric, hx, hy,
      hUV.preimage TauCeti.WithMetric.ofWithMetric⟩

/-- Read a tangent vector of `ConformalModel2D` in the model space `E2`. -/
@[expose] def toE2 {x : ConformalModel2D} (v : TangentSpace 𝓘(ℝ, E2) x) : E2 := v

/-- View a vector of `E2` as a tangent vector of `ConformalModel2D` at `x`. -/
@[expose] def ofE2 (x : ConformalModel2D) (v : E2) : TangentSpace 𝓘(ℝ, E2) x := v

@[simp] theorem toE2_ofE2 (x : ConformalModel2D) (v : E2) : toE2 (ofE2 x v) = v := rfl
@[simp] theorem ofE2_toE2 {x : ConformalModel2D} (v : TangentSpace 𝓘(ℝ, E2) x) :
    ofE2 x (toE2 v) = v := rfl

theorem conformalModel2D_inner (x : ConformalModel2D)
    (u v : TangentSpace 𝓘(ℝ, E2) x) :
    inner ℝ u v = conformalFactor2D x.ofWithMetric * inner ℝ (toE2 u) (toE2 v) := by
  rw [TauCeti.WithMetric.inner_def]
  change (((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, E2)) (n := ∞) (F := E2) (V := fun z : E2 ↦ TangentSpace 𝓘(ℝ, E2) z)).rescale
    conformalFactor2D contMDiff_conformalFactor2D conformalFactor2D_pos).inner x.ofWithMetric)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric x u)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric x v) =
    conformalFactor2D x.ofWithMetric * inner ℝ (toE2 u) (toE2 v)
  rw [ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

theorem trivializationAt_conformalModel2D_snd (y₀ x : ConformalModel2D)
    (v : TangentSpace 𝓘(ℝ, E2) x) :
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) y₀ ⟨x, v⟩).2 = toE2 v := by
  rw [TauCeti.WithMetric.trivializationAt_apply_snd]
  simp [toE2]
  rfl

theorem contMDiff_ofE2_comp {f : ConformalModel2D → E2}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (fun x : ConformalModel2D ↦ ofE2 x (f x))) := by
  intro y₀
  rw [contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2))]
  simp_rw [trivializationAt_conformalModel2D_snd, toE2_ofE2]
  exact hf y₀

theorem contMDiff_toE2_comp {s : Π x : ConformalModel2D, TangentSpace 𝓘(ℝ, E2) x}
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% s)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x : ConformalModel2D ↦ toE2 (s x)) := by
  intro y₀
  have hsec := (contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, E2)) y₀).mp (hs y₀)
  simpa only [trivializationAt_conformalModel2D_snd] using hsec

/-- Fiberwise paracomplex reflection `P_x(v) = (v₀, -v₁)` on `ConformalModel2D`,
transported from `flatParacomplex2D.P` along the tautological diffeomorphism `ofWithMetric`. -/
@[expose] def conformalP (x : ConformalModel2D) :
    TangentSpace 𝓘(ℝ, E2) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E2) x :=
  ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (TauCeti.WithMetric.toWithMetric conformalMetric2D)
      x.ofWithMetric).toLinearMap).comp
    ((flatParacomplex2D.P x.ofWithMetric).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric x).toLinearMap)

theorem conformalP_apply (x : ConformalModel2D) (v : TangentSpace 𝓘(ℝ, E2) x) :
    conformalP x v = ofE2 x (paracomplexLinear2D (toE2 v)) := by
  simp only [conformalP, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact TauCeti.WithMetric.mfderiv_toWithMetric_apply x.ofWithMetric _

theorem trace_conformalP (x : ConformalModel2D) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E2) x) (conformalP x) = 0 := by
  let f := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    (TauCeti.WithMetric.toWithMetric conformalMetric2D) x.ofWithMetric).toLinearMap
  let g := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    TauCeti.WithMetric.ofWithMetric x).toLinearMap
  have hgf : g.comp f = LinearMap.id := LinearMap.ext fun v ↦ by
    simp only [g, f, LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact TauCeti.WithMetric.mfderiv_toWithMetric_apply x.ofWithMetric v
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E2) x)
    (f.comp ((flatParacomplex2D.P x.ofWithMetric).comp g)) = 0
  have hcomm := LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.trace_comp_comm ℝ (TangentSpace 𝓘(ℝ, E2) x)
      (TangentSpace 𝓘(ℝ, E2) x.ofWithMetric)) f) ((flatParacomplex2D.P x.ofWithMetric).comp g)
  simp only [LinearMap.compr₂_apply, LinearMap.llcomp_apply', LinearMap.flip_apply] at hcomm
  rw [hcomm, LinearMap.comp_assoc, hgf, LinearMap.comp_id, flatParacomplex2D.trace_P]

/-- Almost paracomplex Riemannian structure on `ConformalModel2D` with `P(v₀, v₁) = (v₀, -v₁)`. -/
@[expose] def conformalParacomplex2D :
    AlmostParacomplexMetricStructure 𝓘(ℝ, E2) ConformalModel2D where
  P := conformalP
  P_apply_P x v := by simp [conformalP_apply, paracomplexLinear2D_involutive]
  trace_P := trace_conformalP
  contMDiff_P_apply {s} hs := by
    have heq : (T% (fun x : ConformalModel2D ↦ conformalP x (s x))) =
        T% (fun x : ConformalModel2D ↦ ofE2 x (paracomplexLinear2D (toE2 (s x)))) :=
      funext fun x ↦ congrArg (fun v : TangentSpace 𝓘(ℝ, E2) x ↦
        (⟨x, v⟩ : Bundle.TotalSpace E2 (TangentSpace 𝓘(ℝ, E2)))) (conformalP_apply x (s x))
    rw [heq]
    exact contMDiff_ofE2_comp (paracomplexLinear2D.toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_toE2_comp hs))
  inner_P_P x u v := by
    rw [conformalP_apply, conformalP_apply, conformalModel2D_inner, conformalModel2D_inner,
      toE2_ofE2, toE2_ofE2, euclid_inner_paracomplexLinear2D]

/-- Christoffel bilinear map `Γ(u, v) = u₀ v + v₀ u - ⟪u, v⟫₀ e₀` for `g_conf(x) = e^{2 x₀} h₀`. -/
@[expose] def conformalChristoffel2D (u v : E2) : E2 :=
  u 0 • v + v 0 • u - inner ℝ u v • e2_0

theorem conformalChristoffel2D_def (u v : E2) :
    conformalChristoffel2D u v = u 0 • v + v 0 • u - inner ℝ u v • e2_0 := rfl

private theorem contMDiff_constSectionConf (u : E2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞ (T% (fun y : ConformalModel2D ↦ ofE2 y u)) :=
  contMDiff_ofE2_comp (contMDiff_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)))

private theorem innerSL_e2_0_apply (v : E2) : (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) v = v 0 := by
  simp [e2_0, EuclideanSpace.inner_single_left]

private theorem hasFDerivAt_conformalFactor_mul_const (z : E2) (c : ℝ) :
    HasFDerivAt (fun y : E2 ↦ conformalFactor2D y * c)
      ((2 * conformalFactor2D z * c) • (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ)) z := by
  let p0 : E2 →L[ℝ] ℝ := innerSL ℝ e2_0
  have heq : (fun y : E2 ↦ conformalFactor2D y * c) =
      fun y : E2 ↦ (Real.exp ∘ fun w ↦ 2 * p0 w) y * c :=
    funext fun y ↦ by simp [conformalFactor2D, p0, innerSL_e2_0_apply]
  rw [heq]
  have h1 : HasFDerivAt (fun y : E2 ↦ 2 * p0 y) ((2 : ℝ) • p0) z := by
    simpa [p0] using (p0.hasFDerivAt (x := z)).const_mul (2 : ℝ)
  have h2 := ((Real.hasDerivAt_exp (2 * p0 z)).comp_hasFDerivAt z h1).mul_const c
  refine h2.congr_fderiv ?_
  ext v
  simp [conformalFactor2D, p0, innerSL_e2_0_apply]
  ring

private theorem mvfderiv_conformalFactor_mul_const (x : ConformalModel2D) (u : E2) (c : ℝ) :
    mvfderiv 𝓘(ℝ, E2) (fun y : ConformalModel2D ↦ conformalFactor2D y.ofWithMetric * c)
      x (ofE2 x u) = 2 * (conformalFactor2D x.ofWithMetric * u 0 * c) := by
  have hcomp := ((hasFDerivAt_conformalFactor_mul_const x.ofWithMetric c).hasMFDerivAt).comp
    x (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) ((fun z : E2 ↦ conformalFactor2D z * c) ∘
    TauCeti.WithMetric.ofWithMetric) x (ofE2 x u) = _
  rw [hcomp.mfderiv]
  change 2 * conformalFactor2D x.ofWithMetric * c * (innerSL ℝ e2_0 : E2 →L[ℝ] ℝ) u =
    2 * (conformalFactor2D x.ofWithMetric * u 0 * c)
  rw [innerSL_e2_0_apply]
  ring

private theorem mlieBracket_const_conformalModel2D (x : ConformalModel2D) (u v : E2) :
    mlieBracket 𝓘(ℝ, E2) (fun y : ConformalModel2D ↦ ofE2 y u)
      (fun y : ConformalModel2D ↦ ofE2 y v) x = 0 := by
  refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    ((contMDiff_constSectionConf u).mdifferentiableAt (by simp))
    ((contMDiff_constSectionConf v).mdifferentiableAt (by simp)) ?_).symm
  have hext : (extChartAt 𝓘(ℝ, E2) x : ConformalModel2D → E2) = TauCeti.WithMetric.ofWithMetric :=
    funext fun y ↦ by rw [TauCeti.WithMetric.extChartAt_apply]; simp
  rw [hext]
  have hdiff : ∀ (w : E2) (y : ConformalModel2D),
      mvfderiv 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric y (ofE2 y w) = w := fun w y ↦ by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) TauCeti.WithMetric.ofWithMetric y (ofE2 y w) = w
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  simp_rw [hdiff]
  simp [mvfderiv]

/-- Levi-Civita connection of `ConformalModel2D` on constant fields:
`∇_u c = Γ(u, c)`. -/
theorem conformalModel2D_leviCivita_const (x : ConformalModel2D) (u c : E2) :
    leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
      (fun y : ConformalModel2D ↦ ofE2 y c) x (ofE2 x u) = ofE2 x (conformalChristoffel2D u c) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent
      (T% (fun y : ConformalModel2D ↦ ofE2 y u)) x :=
    (contMDiff_constSectionConf u).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent
      (T% (fun y : ConformalModel2D ↦ ofE2 y c)) x :=
    (contMDiff_constSectionConf c).mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent
      (T% (fun y : ConformalModel2D ↦ ofE2 y (toE2 w))) x :=
    (contMDiff_constSectionConf (toE2 w)).mdifferentiableAt (by simp)
  have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
    (I := 𝓘(ℝ, E2)) (M := ConformalModel2D) hU hC hW
  rw [TauCeti.Manifold.koszul_apply, mlieBracket_const_conformalModel2D,
    mlieBracket_const_conformalModel2D, mlieBracket_const_conformalModel2D] at hk
  have hinner : ∀ a b : E2,
      (fun y : ConformalModel2D ↦ inner ℝ (ofE2 y a) (ofE2 y b)) =
      fun y : ConformalModel2D ↦ conformalFactor2D y.ofWithMetric * inner ℝ a b := fun a b ↦
    funext fun y ↦ by rw [conformalModel2D_inner]; rfl
  rw [hinner c (toE2 w), hinner (toE2 w) u, hinner u c,
    mvfderiv_conformalFactor_mul_const, mvfderiv_conformalFactor_mul_const,
    mvfderiv_conformalFactor_mul_const] at hk
  simp only [inner_zero_left, add_zero] at hk
  rw [conformalModel2D_inner] at hk
  rw [conformalModel2D_inner, conformalModel2D_inner]
  have hw0 : inner ℝ e2_0 (toE2 w) = (toE2 w) 0 := by
    simp [e2_0, EuclideanSpace.inner_single_left]
  simp only [toE2_ofE2] at hk
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  calc 2 * (conformalFactor2D x.ofWithMetric *
        inner ℝ (toE2 (leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
          (fun y : ConformalModel2D ↦ ofE2 y c) x (ofE2 x u))) (toE2 w))
      = 2 * (conformalFactor2D x.ofWithMetric * u 0 * inner ℝ c (toE2 w)) +
        2 * (conformalFactor2D x.ofWithMetric * c 0 * inner ℝ (toE2 w) u) -
        2 * (conformalFactor2D x.ofWithMetric * (toE2 w) 0 * inner ℝ u c) - 0 - 0 := hk
    _ = 2 * (conformalFactor2D x.ofWithMetric *
        inner ℝ (toE2 (ofE2 x (conformalChristoffel2D u c))) (toE2 w)) := by
        simp only [toE2_ofE2, conformalChristoffel2D, inner_sub_left, inner_add_left,
          real_inner_smul_left, hw0]
        rw [real_inner_comm (toE2 w) u]
        ring

theorem conformalChristoffel2D_jacobi (u v w : E2) :
    conformalChristoffel2D u (conformalChristoffel2D v w) -
      conformalChristoffel2D v (conformalChristoffel2D u w) = 0 := by
  ext i
  fin_cases i <;>
    simp [conformalChristoffel2D, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial] <;>
    ring

/-- `ConformalModel2D` is a flat (`k' = 0`) 2-dimensional paracomplex space-form. -/
theorem conformalParacomplex2D_isSpaceForm2D :
    AlmostParacomplexMetricStructure.IsSpaceForm2D 𝓘(ℝ, E2) ConformalModel2D
      (fun _ : ConformalModel2D ↦ (0 : ℝ)) := by
  refine ⟨by simp [E2], fun x u v w ↦ ?_⟩
  rw [zero_smul]
  have hcurv := (leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D).curvatureTensor_apply
    (X := fun y : ConformalModel2D ↦ ofE2 y (toE2 u))
    (Y := fun y : ConformalModel2D ↦ ofE2 y (toE2 v))
    (σ := fun y : ConformalModel2D ↦ ofE2 y (toE2 w))
    x
    (contMDiff_constSectionConf (toE2 u))
    (contMDiff_constSectionConf (toE2 v))
    (contMDiff_constSectionConf (toE2 w))
  have hVW : (fun y : ConformalModel2D ↦
      leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
        (fun z : ConformalModel2D ↦ ofE2 z (toE2 w)) y (ofE2 y (toE2 v))) =
      fun y : ConformalModel2D ↦ ofE2 y (conformalChristoffel2D (toE2 v) (toE2 w)) :=
    funext fun y ↦ conformalModel2D_leviCivita_const y (toE2 v) (toE2 w)
  have hUW : (fun y : ConformalModel2D ↦
      leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D
        (fun z : ConformalModel2D ↦ ofE2 z (toE2 w)) y (ofE2 y (toE2 u))) =
      fun y : ConformalModel2D ↦ ofE2 y (conformalChristoffel2D (toE2 u) (toE2 w)) :=
    funext fun y ↦ conformalModel2D_leviCivita_const y (toE2 u) (toE2 w)
  change (leviCivitaConnection 𝓘(ℝ, E2) ConformalModel2D).curvatureTensor x
    (ofE2 x (toE2 u)) (ofE2 x (toE2 v)) (ofE2 x (toE2 w)) = 0
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, mlieBracket_const_conformalModel2D,
    hVW, hUW, conformalModel2D_leviCivita_const, conformalModel2D_leviCivita_const]
  simp only [map_zero, sub_zero]
  change ofE2 x (conformalChristoffel2D (toE2 u) (conformalChristoffel2D (toE2 v) (toE2 w)) -
    conformalChristoffel2D (toE2 v) (conformalChristoffel2D (toE2 u) (toE2 w))) = ofE2 x 0
  rw [conformalChristoffel2D_jacobi]

theorem conformalParacomplex2D_covDerivPOp (x : ConformalModel2D)
    (u v : TangentSpace 𝓘(ℝ, E2) x) :
    conformalParacomplex2D.covDerivPOp x u v =
      ofE2 x (conformalChristoffel2D (toE2 u) (paracomplexLinear2D (toE2 v)) -
        paracomplexLinear2D (conformalChristoffel2D (toE2 u) (toE2 v))) := by
  let cU : Π z : ConformalModel2D, TangentSpace 𝓘(ℝ, E2) z := fun z ↦ ofE2 z (toE2 u)
  let cV : Π z : ConformalModel2D, TangentSpace 𝓘(ℝ, E2) z := fun z ↦ ofE2 z (toE2 v)
  change conformalParacomplex2D.covDerivPOp x (cU x) (cV x) = _
  rw [conformalParacomplex2D.covDerivPOp_eq_covDerivP cU (contMDiff_constSectionConf (toE2 v)) x,
    AlmostParacomplexMetricStructure.covDerivP_def]
  have h1 : (fun z : ConformalModel2D ↦ conformalParacomplex2D.P z (cV z)) =
      fun z : ConformalModel2D ↦ ofE2 z (paracomplexLinear2D (toE2 v)) :=
    funext fun z ↦ conformalP_apply z (cV z)
  rw [h1, conformalModel2D_leviCivita_const x (toE2 u) (paracomplexLinear2D (toE2 v)),
    conformalModel2D_leviCivita_const x (toE2 u) (toE2 v)]
  change ofE2 x (conformalChristoffel2D (toE2 u) (paracomplexLinear2D (toE2 v))) -
    conformalP x (ofE2 x (conformalChristoffel2D (toE2 u) (toE2 v))) = _
  rw [conformalP_apply, toE2_ofE2]
  rfl

/-- At any `x : ConformalModel2D`, the Lee form `θ'(v) = 2 v₀`. -/
theorem conformalParacomplex2D_leeFormTheta (x : ConformalModel2D)
    (v : TangentSpace 𝓘(ℝ, E2) x) :
    conformalParacomplex2D.leeFormTheta x v = 2 * (toE2 v) 0 := by
  let c := Real.exp (-x.ofWithMetric 0)
  have hc_sq : conformalFactor2D x.ofWithMetric * (c * c) = 1 := by
    simp only [conformalFactor2D, c, ← Real.exp_add]
    have h0 : 2 * x.ofWithMetric 0 + (-x.ofWithMetric 0 + -x.ofWithMetric 0) = 0 := by ring
    rw [h0, Real.exp_zero]
  let bVec : Fin 2 → TangentSpace 𝓘(ℝ, E2) x := ![ofE2 x (c • e2_0), ofE2 x (c • e2_1)]
  have horth : Orthonormal ℝ bVec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, bVec]
    · rw [conformalModel2D_inner]
      change conformalFactor2D x.ofWithMetric * inner ℝ (c • e2_0) (c • e2_0) = 1
      simp only [real_inner_smul_left, real_inner_smul_right, inner_e2_0_e2_0, mul_one]
      exact hc_sq
    · rw [conformalModel2D_inner]
      change conformalFactor2D x.ofWithMetric * inner ℝ (c • e2_0) (c • e2_1) = 0
      simp [real_inner_smul_left, real_inner_smul_right, inner_e2_0_e2_1]
    · rw [conformalModel2D_inner]
      change conformalFactor2D x.ofWithMetric * inner ℝ (c • e2_1) (c • e2_0) = 0
      simp [real_inner_smul_right, inner_e2_0_e2_1, real_inner_comm]
    · rw [conformalModel2D_inner]
      change conformalFactor2D x.ofWithMetric * inner ℝ (c • e2_1) (c • e2_1) = 1
      simp only [real_inner_smul_left, real_inner_smul_right, inner_e2_1_e2_1, mul_one]
      exact hc_sq
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
    rw [← top_le_iff.mp (le_top : (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E2) x)) ≤ ⊤)]
    exact le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin]
      exact (finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).symm)).symm
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E2) x) :=
    OrthonormalBasis.mk horth htop
  rw [conformalParacomplex2D.leeFormTheta_eq_sum_of_orthonormalBasis x b v, Fin.sum_univ_two]
  simp only [b, OrthonormalBasis.coe_mk, bVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    AlmostParacomplexMetricStructure.tensorF_def, conformalParacomplex2D_covDerivPOp, toE2_ofE2]
  have h0 : conformalChristoffel2D (c • e2_0) (paracomplexLinear2D (c • e2_0)) -
      paracomplexLinear2D (conformalChristoffel2D (c • e2_0) (c • e2_0)) = 0 := by
    simp only [conformalChristoffel2D, map_smul, paracomplexLinear2D_e2_0,
      real_inner_smul_left, real_inner_smul_right, inner_e2_0_e2_0]
    ext i; fin_cases i <;> simp
  have h1 : conformalChristoffel2D (c • e2_1) (paracomplexLinear2D (c • e2_1)) -
      paracomplexLinear2D (conformalChristoffel2D (c • e2_1) (c • e2_1)) =
      (2 * (c * c)) • e2_0 := by
    simp only [conformalChristoffel2D, map_smul, paracomplexLinear2D_e2_1,
      real_inner_smul_left, real_inner_smul_right, inner_e2_1_e2_1, inner_neg_right]
    ext i; fin_cases i <;> simp; ring
  rw [h0, h1, conformalModel2D_inner, conformalModel2D_inner, toE2_ofE2, toE2_ofE2,
    inner_zero_left, mul_zero, zero_add, real_inner_smul_left]
  have hv0 : inner ℝ e2_0 (toE2 v) = (toE2 v) 0 := by
    simp [e2_0, EuclideanSpace.inner_single_left]
  rw [hv0]
  calc conformalFactor2D x.ofWithMetric * (2 * (c * c) * (toE2 v) 0)
      = 2 * (conformalFactor2D x.ofWithMetric * (c * c)) * (toE2 v) 0 := by ring
    _ = 2 * (toE2 v) 0 := by rw [hc_sq]; ring

theorem conformalParacomplex2D_leeFormThetaStar (x : ConformalModel2D)
    (v : TangentSpace 𝓘(ℝ, E2) x) :
    conformalParacomplex2D.leeFormThetaStar x v = -2 * (toE2 v) 0 := by
  rw [conformalParacomplex2D.leeFormThetaStar_eq_neg_leeFormTheta_P,
    conformalParacomplex2D_leeFormTheta]
  have h0 : (toE2 (conformalParacomplex2D.P x v)) 0 = (toE2 v) 0 := by
    change (toE2 (conformalP x v)) 0 = (toE2 v) 0
    rw [conformalP_apply, toE2_ofE2]
    rfl
  rw [h0]
  ring

/-- `ConformalModel2D` is NOT a `𝒲₀`-manifold (`∇' P ≠ 0`). -/
theorem conformalParacomplex2D_not_isW0 : ¬ conformalParacomplex2D.IsW0 := by
  intro hW0
  let x₀ := TauCeti.WithMetric.toWithMetric conformalMetric2D 0
  let v₀ : TangentSpace 𝓘(ℝ, E2) x₀ := ofE2 x₀ e2_0
  have hsum : conformalParacomplex2D.leeFormTheta x₀ v₀ = 0 := by
    have hc : conformalFactor2D x₀.ofWithMetric = 1 := by simp [x₀, conformalFactor2D]
    let bVec : Fin 2 → TangentSpace 𝓘(ℝ, E2) x₀ := ![ofE2 x₀ e2_0, ofE2 x₀ e2_1]
    have horth : Orthonormal ℝ bVec := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, bVec]
      · rw [conformalModel2D_inner]
        change conformalFactor2D x₀.ofWithMetric * inner ℝ e2_0 e2_0 = 1
        simp only [hc, inner_e2_0_e2_0, mul_one]
      · rw [conformalModel2D_inner]
        change conformalFactor2D x₀.ofWithMetric * inner ℝ e2_0 e2_1 = 0
        simp only [hc, inner_e2_0_e2_1, mul_zero]
      · rw [conformalModel2D_inner]
        change conformalFactor2D x₀.ofWithMetric * inner ℝ e2_1 e2_0 = 0
        rw [hc, real_inner_comm, inner_e2_0_e2_1, mul_zero]
      · rw [conformalModel2D_inner]
        change conformalFactor2D x₀.ofWithMetric * inner ℝ e2_1 e2_1 = 1
        simp only [hc, inner_e2_1_e2_1, mul_one]
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
      rw [← top_le_iff.mp (le_top : (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E2) x₀)) ≤ ⊤)]
      exact le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by
        rw [Fintype.card_fin]
        exact (finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).symm)).symm
    let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E2) x₀) :=
      OrthonormalBasis.mk horth htop
    rw [conformalParacomplex2D.leeFormTheta_eq_sum_of_orthonormalBasis x₀ b v₀, Fin.sum_univ_two]
    simp only [b, OrthonormalBasis.coe_mk, bVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [conformalParacomplex2D.isW0_iff_tensorF_eq_zero.mp hW0,
      conformalParacomplex2D.isW0_iff_tensorF_eq_zero.mp hW0, add_zero]
  rw [conformalParacomplex2D_leeFormTheta] at hsum
  simp [v₀] at hsum

end Papers.arxiv_2104_11053
