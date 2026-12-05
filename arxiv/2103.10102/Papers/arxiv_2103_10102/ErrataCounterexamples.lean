module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiji Marugame, "The Bonnet theorem for
   statistical manifolds", arXiv:2103.10102 (v1), https://arxiv.org/abs/2103.10102. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2103_10102.DirectSumBundle
public import Papers.arxiv_2103_10102.FlatCoordinates
public import Papers.arxiv_2103_10102.GaussCodazziRicci
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lean-Verified Counterexamples for Source Discrepancies (`arXiv:2103.10102v1`)

Compiling Lean 4 counterexamples witnessing the three typographical discrepancies in
`main.tex` recorded in `README.md#formalization-notes`.

## Source correspondence

- §2.2 (`main.tex:152`): corrected in `exists_local_affine_coordinates_and_hesse_potential`
  (`HessePotential.lean`).
- §3.1 (`main.tex:447`, `(3.3)`): corrected in `IsGaussCodazziRicci`
  (`DirectSumBundle.lean`) and `curvatureTensor_directSumConnection_fst_zero`
  (`GaussCodazziRicci.lean`).
- §3.1 (`main.tex:439`): corrected in `curvatureTensor_directSumConnection_zero_snd`
  (`GaussCodazziRicci.lean`).

## Formalization notes

- `erratum1_exp_hesse_potential_counterexample`: refutes `main.tex:152` (using `ψ` instead of
  the Legendre conjugate `ψ^*` as Hesse potential for `g` with respect to `cov^*`) on
  `(ℝ, e^x dx², ∇^flat)`, and verifies that `ψ^* = x e^x - e^x` satisfies the dual Hessian
  identity.
- `erratum2_firstCodazzi_freeIndex_counterexample`: refutes the printed index `k` in `main.tex:447`
  (`\nabla_{[i} h^a_{j]l} - h^b_{k[i}\tau^a_{bj]} = 0`) on `(ℝ², g_Euc, ∇^flat)` with
  `IsGaussCodazziRicci` satisfied (`1 / 2 ≠ 0`).
- `erratum3_normalCurvature_index_counterexample`: refutes the printed index `a` in `main.tex:439`
  (`+ \tau^a_{ci}\tau^c_{aj} - \tau^a_{cj}\tau^c_{ai}`) on `(ℝ², g_Euc, ∇^flat)` with `r = 2`,
  where the true normal curvature vanishes (`0`) while the printed coefficient equals `1 ≠ 0`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace Papers.arxiv_2103_10102

section OpenModelHelpers

/-- Constant vector field on `(⊤ : Opens F)` obtained from `a : F` via `tangentSpaceOpenEquiv`. -/
@[expose] def topConstSec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (y : (⊤ : Opens F)) : TangentSpace 𝓘(ℝ, F) y :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm
    ((tangentSpaceCastModel 𝓘(ℝ, F) (y : F)).symm a)

private lemma topConstSec_md {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (y : (⊤ : Opens F)) : MDiffAt (T% (topConstSec a)) y := by
  let eU := trivializationAt F (TangentSpace 𝓘(ℝ, F) : (⊤ : Opens F) → Type _) y
  have hev : topConstSec a =ᶠ[𝓝 y] fun q ↦ eU.symm q a := by
    filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, F)) y,
      eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F _ y)] with q hq hqb
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) q).injective
    dsimp only [topConstSec]
    rw [ContinuousLinearEquiv.apply_symm_apply, ← eU.symmL_apply (R := ℝ) hqb]
    dsimp only [eU]
    rw [hq, TangentBundle.symmL_model_space]
    rfl
  have htriv :
      MDiffAt (fun q : (⊤ : Opens F) ↦
        (⟨q, eU.symm q a⟩ : TangentBundle 𝓘(ℝ, F) (⊤ : Opens F))) y :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply y a
  exact htriv.congr_of_eventuallyEq (hev.mono fun q hq ↦ by dsimp only; rw [hq])

private lemma topConstSec_par {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (a : F) (y : (⊤ : Opens F)) :
    flatOpenConnection (⊤ : Opens F) (topConstSec a) y = 0 := by
  let constAmb (z : F) : TangentSpace 𝓘(ℝ, F) z :=
    (tangentSpaceCastModel 𝓘(ℝ, F) z).symm a
  have hAmb_md : ∀ z : F, MDiffAt (T% constAmb) z := fun z ↦ by
    have hc : CMDiff ∞ (T% constAmb) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const
    exact (hc z).mdifferentiableAt (by simp)
  ext d
  have hp := tangentSpaceOpenEquiv_restrictOpenCovariantDerivative
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) (⊤ : Opens F)
    (Y := constAmb) (hAmb_md (y : F)) d
  have hconst : (fun q : (⊤ : Opens F) ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) q).symm (constAmb (q : F))) =
      topConstSec a := rfl
  have hpar : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F constAmb (y : F) = 0 :=
    TauCeti.Manifold.leviCivitaConnection_const_model_space a (y : F)
  rw [hconst, hpar, zero_apply] at hp
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).injective
    (hp.trans (map_zero _).symm)

private lemma topConstSec_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (y : (⊤ : Opens F)) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : (⊤ : Opens F) → F) y (topConstSec a y) = a := by
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  change tangentSpaceCastModel 𝓘(ℝ, F) (y : F)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y (topConstSec a y)) = a
  dsimp only [topConstSec]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

private lemma topConstSec_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : (⊤ : Opens F)) (z : TangentSpace 𝓘(ℝ, F) y) :
    topConstSec (F := F)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : (⊤ : Opens F) → F) y z) y = z := by
  have hmf : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : (⊤ : Opens F) → F) y z : F) =
      tangentSpaceCastModel 𝓘(ℝ, F) (y : F)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y z) := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).injective
  dsimp only [topConstSec]
  rw [ContinuousLinearEquiv.apply_symm_apply, hmf]
  rfl

private lemma mvfderiv_comp_topConstSec {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G} {x : (⊤ : Opens F)}
    (hφ : DifferentiableAt ℝ φ (x : F)) (a : F) :
    mvfderiv 𝓘(ℝ, F) (fun y : (⊤ : Opens F) ↦ φ (y : F)) x (topConstSec a x) =
      fderiv ℝ φ (x : F) a := by
  change mvfderiv 𝓘(ℝ, F) (φ ∘ (Subtype.val : (⊤ : Opens F) → F)) x (topConstSec a x) = _
  rw [mvfderiv_comp_apply x hφ.mdifferentiableAt
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.mvfderiv_eq_fderiv_apply, topConstSec_val]

end OpenModelHelpers

section Erratum1

private lemma exp_fderiv_apply (x u : ℝ) : fderiv ℝ Real.exp x u = Real.exp x * u := by
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv]
  simp [mul_comm]

private lemma exp_snd_fderiv_apply (x u v : ℝ) :
    fderiv ℝ (fderiv ℝ Real.exp) x u v = Real.exp x * u * v := by
  have hf : (fderiv ℝ Real.exp : ℝ → ℝ →L[ℝ] ℝ) =
      fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp z) := by
    funext z
    ext
    rw [(Real.hasDerivAt_exp z).hasFDerivAt.fderiv]
    simp
  have hexp : HasFDerivAt Real.exp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x)) x :=
    (Real.hasDerivAt_exp x).hasFDerivAt.congr_fderiv (by ext; simp)
  have hd : HasFDerivAt
      (fun z : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp z))
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))) x :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.comp x hexp
  rw [hf, hd.fderiv]
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x)) u)) v = _
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  ring

/-- Strict convexity of `Real.exp` on `ℝ`, witnessing positive definiteness of the Hessian
metric `e^x dx²`. -/
lemma exp_hessian_pos (x : ℝ) (_ : x ∈ (⊤ : Opens ℝ)) (u : ℝ) (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ Real.exp) x u u := by
  rw [exp_snd_fderiv_apply]
  have hsq : 0 < u * u := mul_self_pos.mpr hu
  have hexp : 0 < Real.exp x := Real.exp_pos x
  nlinarith

/-- Erratum 1 counterexample (`main.tex:152`, `README.md#formalization-notes` §1): on the
`1`-dimensional flat
Hessian manifold `(ℝ, e^x dx², ∇^flat)` with `ψ(x) = e^x` and dual coordinate vector field
`Y = ∂_η = e^{-x} ∂_x`, `ψ` fails to be a Hesse potential for `g` with respect to `cov^*`
(at `x₀ = 0`, `(∇^*)² ψ(Y, Y) = 0 ≠ 1 = g(Y, Y)`), whereas the Legendre conjugate
`ψ^*(x) = x e^x - e^x` satisfies `(∇^*)² ψ^*(Y, Y) = 1 = g(Y, Y)`. -/
theorem erratum1_exp_hesse_potential_counterexample :
    let U : Opens ℝ := ⊤
    let hψ : ContDiffOn ℝ ∞ Real.exp U := Real.contDiff_exp.contDiffOn
    let g := hessianRiemannianMetric U Real.exp hψ exp_hessian_pos
    let cov := flatOpenConnection U
    let covDual := g.toNondegenerateMetric.conjugateConnection cov
    let Y : Π x : U, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ topConstSec (Real.exp (-(x : ℝ))) x
    let x₀ : U := ⟨0, Set.mem_univ 0⟩
    let ψ : U → ℝ := fun x ↦ Real.exp (x : ℝ)
    let ψDual : U → ℝ := fun x ↦ (x : ℝ) * Real.exp (x : ℝ) - Real.exp (x : ℝ)
    IsFlatStatisticalStructure g cov ∧
      covDual Y x₀ (Y x₀) = 0 ∧
      g.inner x₀ (Y x₀) (Y x₀) = 1 ∧
      mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv 𝓘(ℝ, ℝ) ψ y (Y y)) x₀ (Y x₀) -
        mvfderiv 𝓘(ℝ, ℝ) ψ x₀ (covDual Y x₀ (Y x₀)) ≠ g.inner x₀ (Y x₀) (Y x₀) ∧
      mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv 𝓘(ℝ, ℝ) ψDual y (Y y)) x₀ (Y x₀) -
        mvfderiv 𝓘(ℝ, ℝ) ψDual x₀ (covDual Y x₀ (Y x₀)) = g.inner x₀ (Y x₀) (Y x₀) := by
  intro U hψ g cov covDual Y x₀ ψ ψDual
  have hflat : IsFlatStatisticalStructure g cov :=
    isFlatStatisticalStructure_hessianRiemannianMetric U Real.exp hψ exp_hessian_pos
  have hg_inner (x : U) (a b : ℝ) :
      g.inner x (topConstSec a x) (topConstSec b x) = Real.exp (x : ℝ) * a * b := by
    rw [hessianRiemannianMetric_inner, topConstSec_val, topConstSec_val, exp_snd_fderiv_apply]
  have hY_eq (x : U) : Y x = Real.exp (-(x : ℝ)) • topConstSec (1 : ℝ) x := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).injective
    dsimp only [Y, topConstSec]
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ← map_smul, smul_eq_mul, mul_one]
  have hY_md : MDiffAt (T% Y) x₀ := by
    have hcoeff : MDiffAt (fun x : U ↦ Real.exp (-(x : ℝ))) x₀ :=
      ((Real.contDiff_exp.comp contDiff_neg).contMDiff.comp
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := U)) x₀).mdifferentiableAt
        (by simp)
    have hsmul : MDiffAt (T% (fun x : U ↦ Real.exp (-(x : ℝ)) • topConstSec (1 : ℝ) x)) x₀ :=
      hcoeff.smul_section (topConstSec_md 1 x₀)
    exact hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hY_eq x])
  have hY_x₀ : Y x₀ = topConstSec (1 : ℝ) x₀ := by
    dsimp only [Y]
    rw [show (x₀ : ℝ) = 0 from rfl, neg_zero, Real.exp_zero]
  have hg_YY : g.inner x₀ (Y x₀) (Y x₀) = 1 := by
    rw [hY_x₀, hg_inner, show (x₀ : ℝ) = 0 from rfl]
    simp
  have hcovDual_0 : covDual Y x₀ (Y x₀) = 0 := by
    let Z : Π x : U, TangentSpace 𝓘(ℝ, ℝ) x := topConstSec (1 : ℝ)
    have hconj := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      g.toNondegenerateMetric cov covDual).mp
      (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov)
      (topConstSec_md (1 : ℝ) x₀) hY_md (Y x₀)
    have hg_ZY : (fun x : U ↦ g.toNondegenerateMetric x (Z x) (Y x)) = fun _ ↦ (1 : ℝ) := by
      funext x
      rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hY_eq x,
        map_smul, smul_eq_mul, hg_inner x 1 1]
      rw [mul_one, mul_one, mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hg_ZY, mvfderiv_const (1 : ℝ), zero_apply, topConstSec_par, zero_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_zero, zero_apply,
      zero_add] at hconj
    have hinner_Z : g.inner x₀ (Z x₀) (covDual Y x₀ (Y x₀)) = 0 := by
      simpa [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using hconj.symm
    let w₀ : ℝ :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x₀ (covDual Y x₀ (Y x₀))
    have hw : covDual Y x₀ (Y x₀) = topConstSec w₀ x₀ :=
      (topConstSec_at x₀ _).symm
    rw [hw] at hinner_Z ⊢
    change g.inner x₀ (topConstSec (1 : ℝ) x₀) (topConstSec w₀ x₀) = 0 at hinner_Z
    rw [hg_inner x₀ 1 w₀, show (x₀ : ℝ) = 0 from rfl, Real.exp_zero, one_mul, one_mul] at hinner_Z
    dsimp only [topConstSec]
    rw [hinner_Z, map_zero, map_zero]
  have hY_ψ : (fun y : U ↦ mvfderiv 𝓘(ℝ, ℝ) ψ y (Y y)) = fun _ ↦ (1 : ℝ) := by
    funext y
    change mvfderiv 𝓘(ℝ, ℝ) (fun q : U ↦ Real.exp (q : ℝ)) y
      (topConstSec (Real.exp (-(y : ℝ))) y) = 1
    rw [mvfderiv_comp_topConstSec (Real.hasDerivAt_exp (y : ℝ)).differentiableAt,
      exp_fderiv_apply, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hY_ψDual : (fun y : U ↦ mvfderiv 𝓘(ℝ, ℝ) ψDual y (Y y)) = fun y : U ↦ (y : ℝ) := by
    funext y
    let φ : ℝ → ℝ := id * Real.exp - Real.exp
    have hφ_deriv (z : ℝ) : HasDerivAt φ (z * Real.exp z) z := by
      have hmul := (hasDerivAt_id z).mul (Real.hasDerivAt_exp z)
      have hsub := hmul.sub (Real.hasDerivAt_exp z)
      exact hsub.congr_deriv (by simp)
    have hφ_fderiv (z : ℝ) (a : ℝ) : fderiv ℝ φ z a = z * Real.exp z * a := by
      rw [(hφ_deriv z).hasFDerivAt.fderiv]
      simp [mul_comm]
    change mvfderiv 𝓘(ℝ, ℝ) (fun q : U ↦ φ (q : ℝ)) y (topConstSec (Real.exp (-(y : ℝ))) y) =
      (y : ℝ)
    rw [mvfderiv_comp_topConstSec (hφ_deriv (y : ℝ)).differentiableAt, hφ_fderiv]
    calc
      (y : ℝ) * Real.exp (y : ℝ) * Real.exp (-(y : ℝ)) =
          (y : ℝ) * (Real.exp (y : ℝ) * Real.exp (-(y : ℝ))) := by ring
      _ = (y : ℝ) * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (y : ℝ) := mul_one _
  refine ⟨hflat, hcovDual_0, hg_YY, ?_, ?_⟩
  · rw [hY_ψ, mvfderiv_const (1 : ℝ), zero_apply, hcovDual_0, map_zero, sub_zero, hg_YY]
    norm_num
  · rw [hY_ψDual, hcovDual_0, map_zero, sub_zero, hg_YY, hY_x₀]
    change mvfderiv 𝓘(ℝ, ℝ) (fun y : U ↦ id (y : ℝ)) x₀ (topConstSec 1 x₀) = 1
    rw [mvfderiv_comp_topConstSec (differentiableAt_id : DifferentiableAt ℝ id (x₀ : ℝ))]
    simp

end Erratum1

section Errata2And3

/-- Half-squared-norm quadratic potential `(1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`, whose
Hessian metric is the standard Euclidean metric. -/
@[expose] def quadHalf (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ⟪x, x⟫_ℝ

/-- Smoothness of the quadratic potential `quadHalf` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma quadHalf_contDiff : ContDiff ℝ ∞ quadHalf :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma quadHalf_fderiv (x u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ quadHalf x u = ⟪x, u⟫_ℝ := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, z⟫_ℝ) (2 • (innerSL ℝ x)) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) |>.congr_fderiv (by
      ext v
      simp [two_smul, real_inner_comm])
  have h2 : HasFDerivAt quadHalf ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
    h1.const_smul (1 / 2 : ℝ)
  have hsimp : (1 / 2 : ℝ) • (2 • innerSL ℝ x) = innerSL ℝ x := by
    ext v
    simp [two_smul]
    ring
  rw [h2.fderiv, hsimp, innerSL_apply_apply]

private lemma quadHalf_snd_fderiv (x u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ quadHalf) x u v = ⟪u, v⟫_ℝ := by
  have hf : (fderiv ℝ quadHalf :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = innerSL ℝ := by
    funext z
    ext w
    rw [quadHalf_fderiv, innerSL_apply_apply]
  rw [hf, ContinuousLinearMap.fderiv]
  rfl

/-- Positive definiteness of the second derivative of `quadHalf` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma quadHalf_pos (x : EuclideanSpace ℝ (Fin 2)) (_ : x ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ quadHalf) x u u := by
  rw [quadHalf_snd_fderiv]
  exact real_inner_self_pos.mpr hu

/-- Smoothness of the `i`-th coordinate `1`-form on `(⊤ : Opens (EuclideanSpace ℝ (Fin 2)))`. -/
lemma topE2_coord_contMDiff (i : Fin 2) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) x
          (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) →
                EuclideanSpace ℝ (Fin 2)) x))) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX
  have hsub_t : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
      (U := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))).contMDiff_tangentMap (m := ∞) (by simp)
  have hX' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))
          x (X x) : EuclideanSpace ℝ (Fin 2))) :=
    (contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).comp (hsub_t.comp hX)
  have hev : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↦
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))
            x (X x))) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp hX'
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hev x⟩

/-- Erratum 2 counterexample (`main.tex:447`, `(3.3)`, `README.md#formalization-notes` §2): on
`(ℝ², g_Euc, ∇^flat)` with rank `r = 1`, setting `h^0(X, Y) = e^{-x^0} g(X, Y)`, `h^*_0 = 0`,
and `τ^0_0 = dx^0`, all four true Gauss–Codazzi–Ricci equations (`IsGaussCodazziRicci`) hold
identically, whereas the printed expression `\nabla_{[i} h^0_{j]l} - h^0_{k[i}\tau^0_{0j]}` in
`main.tex:447` (carrying `k` instead of the free index `l`) evaluates at `x₀ = 0` with
`i = l = e₀` and `j = k = e₁` to `1 / 2 ≠ 0`. -/
theorem erratum2_firstCodazzi_freeIndex_counterexample :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⊤
    let hψ : ContDiffOn ℝ ∞ quadHalf U := quadHalf_contDiff.contDiffOn
    let g := hessianRiemannianMetric U quadHalf hψ quadHalf_pos
    let cov := flatOpenConnection U
    let h : Fin 1 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun _ x ↦ Real.exp (-(x : EuclideanSpace ℝ (Fin 2)) 0) • g.inner x
    let hDual : Fin 1 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun _ _ ↦ 0
    let τ : Fin 1 → Fin 1 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun _ _ x ↦ (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x)
    let x₀ : U := ⟨0, Set.mem_univ 0⟩
    let i₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
      topConstSec (EuclideanSpace.single 0 1) x₀
    let j₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
      topConstSec (EuclideanSpace.single 1 1) x₀
    let k₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ := j₀
    let l₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ := i₀
    IsGaussCodazziRicci g cov h hDual τ ∧
      (1 / 2 : ℝ) * ((cov.derivBilinearTensor (h 0) x₀ j₀ l₀ i₀ -
        cov.derivBilinearTensor (h 0) x₀ i₀ l₀ j₀) -
        (h 0 x₀ k₀ i₀ * τ 0 0 x₀ j₀ - h 0 x₀ k₀ j₀ * τ 0 0 x₀ i₀)) = 1 / 2 ∧
      (1 / 2 : ℝ) * ((cov.derivBilinearTensor (h 0) x₀ j₀ l₀ i₀ -
        cov.derivBilinearTensor (h 0) x₀ i₀ l₀ j₀) -
        (h 0 x₀ k₀ i₀ * τ 0 0 x₀ j₀ - h 0 x₀ k₀ j₀ * τ 0 0 x₀ i₀)) ≠ 0 := by
  intro U hψ g cov h hDual τ x₀ i₀ j₀ k₀ l₀
  have hflat := isFlatStatisticalStructure_hessianRiemannianMetric U quadHalf hψ quadHalf_pos
  have hg_const (y : U) (a b : EuclideanSpace ℝ (Fin 2)) :
      g.inner y (topConstSec a y) (topConstSec b y) = ⟪a, b⟫_ℝ := by
    rw [hessianRiemannianMetric_inner, topConstSec_val, topConstSec_val, quadHalf_snd_fderiv]
  have hτ_const (y : U) (a : EuclideanSpace ℝ (Fin 2)) : τ 0 0 y (topConstSec a y) = a 0 := by
    change (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) y (topConstSec a y)) = a 0
    rw [topConstSec_val]
    rfl
  have hh_md (y : U) : ∀ ⦃σ₁ σ₂ : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y⦄,
      MDiffAt (T% σ₁) y → MDiffAt (T% σ₂) y →
        MDiffAt (fun q : U ↦ h 0 q (σ₁ q) (σ₂ q)) y := fun σ₁ σ₂ hσ₁ hσ₂ ↦ by
    have hexp_md : MDiffAt (fun q : U ↦ Real.exp (-(q : EuclideanSpace ℝ (Fin 2)) 0)) y := by
      have hcd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-z 0)) :=
        Real.contDiff_exp.comp
          ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg)
      exact (hcd.contMDiff.comp (contMDiff_subtype_val (n := ∞)) y).mdifferentiableAt
        (by simp)
    have hg_md : MDiffAt (fun q : U ↦ g.inner q (σ₁ q) (σ₂ q)) y := by
      simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        g.toNondegenerateMetric.mdifferentiableAt_apply hσ₁ hσ₂
    exact hexp_md.mul hg_md
  have hderiv_h (y : U) (a b c : EuclideanSpace ℝ (Fin 2)) :
      cov.derivBilinearTensor (h 0) y (topConstSec a y) (topConstSec b y) (topConstSec c y) =
        -(c 0) * (Real.exp (-(y : EuclideanSpace ℝ (Fin 2)) 0) * ⟪a, b⟫_ℝ) := by
    rw [cov.derivBilinearTensor_apply (hh_md y) (topConstSec_md a y) (topConstSec_md b y)
        (topConstSec c y),
      topConstSec_par a y, topConstSec_par b y]
    simp only [zero_apply, map_zero, sub_zero]
    have hfun : (fun q : U ↦ h 0 q (topConstSec a q) (topConstSec b q)) =
        fun q : U ↦ Real.exp (-(q : EuclideanSpace ℝ (Fin 2)) 0) * ⟪a, b⟫_ℝ := by
      funext q
      change Real.exp (-(q : EuclideanSpace ℝ (Fin 2)) 0) *
        g.inner q (topConstSec a q) (topConstSec b q) = _
      rw [hg_const q a b]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-z 0) * ⟪a, b⟫_ℝ
    have hφ_fderiv : HasFDerivAt φ
        (-(Real.exp (-(y : EuclideanSpace ℝ (Fin 2)) 0) * ⟪a, b⟫_ℝ) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (y : EuclideanSpace ℝ (Fin 2)) := by
      have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0)
          (-(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
          (y : EuclideanSpace ℝ (Fin 2)) :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.neg
      have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-z 0))
          (Real.exp (-(y : EuclideanSpace ℝ (Fin 2)) 0) •
            (-(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))
          (y : EuclideanSpace ℝ (Fin 2)) := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (-(y : EuclideanSpace ℝ (Fin 2)) 0)).comp_hasFDerivAt
            (y : EuclideanSpace ℝ (Fin 2)) h0
      have hmul := hexp.mul_const ⟪a, b⟫_ℝ
      convert hmul using 1
      ext v
      simp [smul_eq_mul]
      ring
    rw [hfun]
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q : U ↦ φ (q : EuclideanSpace ℝ (Fin 2)))
      y (topConstSec c y) = _
    rw [mvfderiv_comp_topConstSec hφ_fderiv.differentiableAt, hφ_fderiv.fderiv]
    simp only [smul_apply, smul_eq_mul]
    change -(Real.exp (-(y : EuclideanSpace ℝ (Fin 2)) 0) * ⟪a, b⟫_ℝ) * c 0 = _
    ring
  have hS0 (a : Fin 1) : shapeOperator g hDual a = 0 := by
    funext y
    ext w
    change shapeOperator g hDual a y w = 0
    by_contra hne
    have hpos := g.pos y (shapeOperator g hDual a y w) hne
    rw [inner_shapeOperator] at hpos
    simp [hDual] at hpos
  have hGCR : IsGaussCodazziRicci g cov h hDual τ := by
    rw [isGaussCodazziRicci_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x u v z w
      rw [((isFlatStatisticalStructure_def g cov).mp hflat).2 x]
      simp [hDual]
    · intro a x u v z
      fin_cases a
      let u₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x u
      let v₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x v
      let z₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x z
      rw [← topConstSec_at x u, ← topConstSec_at x v, ← topConstSec_at x z]
      dsimp only [u₀, v₀, z₀]
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hderiv_h x v₀ z₀ u₀, hderiv_h x u₀ z₀ v₀, hτ_const x u₀, hτ_const x v₀]
      change -(u₀ 0) * (Real.exp (-(x : EuclideanSpace ℝ (Fin 2)) 0) * ⟪v₀, z₀⟫_ℝ) -
          (-(v₀ 0) * (Real.exp (-(x : EuclideanSpace ℝ (Fin 2)) 0) * ⟪u₀, z₀⟫_ℝ)) +
          (u₀ 0 * (Real.exp (-(x : EuclideanSpace ℝ (Fin 2)) 0) *
            g.inner x (topConstSec v₀ x) (topConstSec z₀ x)) -
            v₀ 0 * (Real.exp (-(x : EuclideanSpace ℝ (Fin 2)) 0) *
              g.inner x (topConstSec u₀ x) (topConstSec z₀ x))) = 0
      rw [hg_const x v₀ z₀, hg_const x u₀ z₀]
      ring
    · intro a x u v
      have hcov_zero : ∀ u' v' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
          covDerivEnd cov (0 : Π z : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) x u' v' = 0 := by
        intro u' v'
        have h0_cd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
              𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∞
            (zeroSection (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
              (fun z : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z →L[ℝ]
                TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z)) :=
          contMDiff_zeroSection ℝ _
        have h0_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
              𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
            (fun q : U ↦
              TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
                (E := fun z : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z →L[ℝ]
                  TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) q 0) x :=
          (h0_cd x).mdifferentiableAt (by simp)
        let v₀ : EuclideanSpace ℝ (Fin 2) :=
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x v'
        have hv' : v' = topConstSec v₀ x := (topConstSec_at x v').symm
        change covDerivEnd cov (fun _ ↦ 0) x u' v' = 0
        rw [hv', covDerivEnd_apply cov h0_md (topConstSec_md v₀ x) u']
        simp only [zero_apply, sub_zero]
        change cov 0 x u' = 0
        rw [cov.zero]
        rfl
      simp [hS0, hcov_zero]
    · intro a b x u v
      fin_cases a; fin_cases b
      have hτ_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
          (fun q : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            (E := fun z : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z →L[ℝ] ℝ)
            q (τ 0 0 q)) x :=
        (topE2_coord_contMDiff 0 x).mdifferentiableAt (by simp)
      let u₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x u
      let v₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x v
      have hd1 : covDerivOneForm cov (τ 0 0) x (topConstSec u₀ x) (topConstSec v₀ x) = 0 := by
        rw [covDerivOneForm_apply cov hτ_md (topConstSec_md v₀ x), topConstSec_par v₀ x,
          zero_apply, map_zero, sub_zero]
        have hfun : (fun y : U ↦ τ 0 0 y (topConstSec v₀ y)) = fun _ ↦ v₀ 0 :=
          funext fun y ↦ hτ_const y v₀
        rw [hfun, mvfderiv_const (v₀ 0), zero_apply]
      have hd2 : covDerivOneForm cov (τ 0 0) x (topConstSec v₀ x) (topConstSec u₀ x) = 0 := by
        rw [covDerivOneForm_apply cov hτ_md (topConstSec_md u₀ x), topConstSec_par u₀ x,
          zero_apply, map_zero, sub_zero]
        have hfun : (fun y : U ↦ τ 0 0 y (topConstSec u₀ y)) = fun _ ↦ u₀ 0 :=
          funext fun y ↦ hτ_const y u₀
        rw [hfun, mvfderiv_const (u₀ 0), zero_apply]
      rw [← topConstSec_at x u, ← topConstSec_at x v]
      change covDerivOneForm cov (τ 0 0) x (topConstSec u₀ x) (topConstSec v₀ x) -
          covDerivOneForm cov (τ 0 0) x (topConstSec v₀ x) (topConstSec u₀ x) +
          ∑ c : Fin 1, (τ 0 c x (topConstSec u₀ x) * τ c 0 x (topConstSec v₀ x) -
            τ 0 c x (topConstSec v₀ x) * τ c 0 x (topConstSec u₀ x)) -
          (h 0 x (topConstSec u₀ x) (shapeOperator g hDual 0 x (topConstSec v₀ x)) -
            h 0 x (topConstSec v₀ x) (shapeOperator g hDual 0 x (topConstSec u₀ x))) = 0
      rw [hd1, hd2]
      simp [hS0]
      ring
  have he1_inner_e0 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he1_inner_e1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    simp
  have heval :
      (1 / 2 : ℝ) * ((cov.derivBilinearTensor (h 0) x₀ j₀ l₀ i₀ -
        cov.derivBilinearTensor (h 0) x₀ i₀ l₀ j₀) -
        (h 0 x₀ k₀ i₀ * τ 0 0 x₀ j₀ - h 0 x₀ k₀ j₀ * τ 0 0 x₀ i₀)) = 1 / 2 := by
    dsimp only [i₀, j₀, k₀, l₀]
    rw [hderiv_h x₀ _ _ _, hderiv_h x₀ _ _ _, hτ_const x₀ _, hτ_const x₀ _]
    change (1 / 2 : ℝ) * (((-((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) *
        (Real.exp (-(x₀ : EuclideanSpace ℝ (Fin 2)) 0) *
          ⟪EuclideanSpace.single 1 1, EuclideanSpace.single 0 1⟫_ℝ)) -
        (-((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) *
        (Real.exp (-(x₀ : EuclideanSpace ℝ (Fin 2)) 0) *
          ⟪EuclideanSpace.single 0 1, EuclideanSpace.single 0 1⟫_ℝ))) -
        (Real.exp (-(x₀ : EuclideanSpace ℝ (Fin 2)) 0) *
          g.inner x₀ (topConstSec (EuclideanSpace.single 1 1) x₀)
            (topConstSec (EuclideanSpace.single 0 1) x₀) *
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 -
        Real.exp (-(x₀ : EuclideanSpace ℝ (Fin 2)) 0) *
          g.inner x₀ (topConstSec (EuclideanSpace.single 1 1) x₀)
            (topConstSec (EuclideanSpace.single 1 1) x₀) *
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) = 1 / 2
    rw [hg_const x₀ _ _, hg_const x₀ _ _, he1_inner_e0, he1_inner_e1]
    simp [x₀]
  refine ⟨hGCR, heval, ?_⟩
  rw [heval]
  norm_num

/-- Erratum 3 counterexample (`main.tex:439`, `README.md#formalization-notes` §3): on
`(ℝ², g_Euc, ∇^flat)` with
rank `r = 2`, `h = h^* = 0`, `τ^0_1 = dx^0`, `τ^1_0 = dx^1`, and `τ^0_0 = τ^1_1 = 0`, the true
normal component `0` of `R_E(e₀, e₁)(0, (0, 1))` equals `0`, whereas replacing the free index
`b = 1` by `a = 0` in `+ τ^a_{ci} τ^c_{bj} - τ^a_{cj} τ^c_{bi}` inside the `(a = 0, b = 1)`
coefficient (`main.tex:439`) yields `1 ≠ 0`. -/
theorem erratum3_normalCurvature_index_counterexample :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⊤
    let hψ : ContDiffOn ℝ ∞ quadHalf U := quadHalf_contDiff.contDiffOn
    let g := hessianRiemannianMetric U quadHalf hψ quadHalf_pos
    let cov := flatOpenConnection U
    let h : Fin 2 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun _ _ ↦ 0
    let hDual : Fin 2 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun _ _ ↦ 0
    let dx0 : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := fun x ↦
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x)
    let dx1 : Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := fun x ↦
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) x)
    let τ : Fin 2 → Fin 2 → Π x : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ :=
      fun a b x ↦ if a = 0 ∧ b = 1 then dx0 x else if a = 1 ∧ b = 0 then dx1 x else 0
    let hh : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
        (fun x : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) x (h a x)) :=
      fun _ ↦ contMDiff_zeroSection ℝ _
    let hhDual : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
        (fun x : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) x (hDual a x)) :=
      fun _ ↦ contMDiff_zeroSection ℝ _
    let hτ : ∀ a b, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
        (fun x : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)
          x (τ a b x)) := fun a b ↦
      if h01 : a = 0 ∧ b = 1 then by
        simpa [τ, h01, dx0] using topE2_coord_contMDiff 0
      else if h10 : a = 1 ∧ b = 0 then by
        simpa [τ, h01, h10, dx1] using topE2_coord_contMDiff 1
      else
        (contMDiff_zeroSection ℝ
          (fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)).congr
          fun x ↦ by
            change TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
                (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ)
                x (τ a b x) =
              TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
                (E := fun y : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ] ℝ) x 0
            congr 1
            simp [τ, h01, h10]
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    let x₀ : U := ⟨0, Set.mem_univ 0⟩
    let i₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
      topConstSec (EuclideanSpace.single 0 1) x₀
    let j₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀ :=
      topConstSec (EuclideanSpace.single 1 1) x₀
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ((directSumConnection g cov h hDual τ).curvatureTensor x₀ i₀ j₀ (0, μ)).2 0 = 0 ∧
      (covDerivOneForm cov (τ 0 1) x₀ i₀ j₀ - covDerivOneForm cov (τ 0 1) x₀ j₀ i₀ +
        ∑ c : Fin 2, (τ 0 c x₀ i₀ * τ c 0 x₀ j₀ - τ 0 c x₀ j₀ * τ c 0 x₀ i₀) -
        (h 0 x₀ i₀ (shapeOperator g hDual 1 x₀ j₀) -
          h 0 x₀ j₀ (shapeOperator g hDual 1 x₀ i₀))) = 1 ∧
      (covDerivOneForm cov (τ 0 1) x₀ i₀ j₀ - covDerivOneForm cov (τ 0 1) x₀ j₀ i₀ +
        ∑ c : Fin 2, (τ 0 c x₀ i₀ * τ c 0 x₀ j₀ - τ 0 c x₀ j₀ * τ c 0 x₀ i₀) -
        (h 0 x₀ i₀ (shapeOperator g hDual 1 x₀ j₀) -
          h 0 x₀ j₀ (shapeOperator g hDual 1 x₀ i₀))) ≠ 0 := by
  intro U hψ g cov h hDual dx0 dx1 τ hh hhDual hτ _ x₀ i₀ j₀ μ
  have hflat := isFlatStatisticalStructure_hessianRiemannianMetric U quadHalf hψ quadHalf_pos
  have htf := (g.toNondegenerateMetric.isStatisticalConnection_iff cov).mp
    ((isFlatStatisticalStructure_def g cov).mp hflat).1 |>.1
  have hdx_const (idx : Fin 2) (y : U) (a : EuclideanSpace ℝ (Fin 2)) :
      ((EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) y)) (topConstSec a y) = a idx := by
    change (EuclideanSpace.proj idx : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) y (topConstSec a y)) = a idx
    rw [topConstSec_val]
    rfl
  have hτ_const (a b : Fin 2) (y : U) (w : EuclideanSpace ℝ (Fin 2)) :
      τ a b y (topConstSec w y) =
        if a = 0 ∧ b = 1 then w 0 else if a = 1 ∧ b = 0 then w 1 else 0 := by
    dsimp only [τ]
    split_ifs
    · exact hdx_const 0 y w
    · exact hdx_const 1 y w
    · rfl
  have hτ_deriv (a b : Fin 2) (u₀ v₀ : EuclideanSpace ℝ (Fin 2)) :
      covDerivOneForm cov (τ a b) x₀ (topConstSec u₀ x₀) (topConstSec v₀ x₀) = 0 := by
    have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (fun q : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (E := fun z : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z →L[ℝ] ℝ)
          q (τ a b q)) x₀ :=
      (hτ a b x₀).mdifferentiableAt (by simp)
    rw [covDerivOneForm_apply cov hmd (topConstSec_md v₀ x₀), topConstSec_par v₀ x₀,
      zero_apply, map_zero, sub_zero]
    have hfun : (fun y : U ↦ τ a b y (topConstSec v₀ y)) =
        fun _ ↦ if a = 0 ∧ b = 1 then v₀ 0 else if a = 1 ∧ b = 0 then v₀ 1 else 0 :=
      funext fun y ↦ hτ_const a b y v₀
    rw [hfun, mvfderiv_const, zero_apply]
  have hcurv := (curvatureTensor_directSumConnection_zero_snd g cov htf hh hhDual hτ
    x₀ i₀ j₀ μ).2 0
  have htrue : ((directSumConnection g cov h hDual τ).curvatureTensor x₀ i₀ j₀ (0, μ)).2 0 = 0 := by
    rw [hcurv, Fin.sum_univ_two]
    dsimp only [i₀, j₀]
    rw [hτ_deriv 0 0, hτ_deriv 0 0, hτ_deriv 0 1, hτ_deriv 0 1]
    have hμ0 : μ 0 = 0 := by simp [μ]
    simp [hμ0, h, hτ_const]
  have herr :
      (covDerivOneForm cov (τ 0 1) x₀ i₀ j₀ - covDerivOneForm cov (τ 0 1) x₀ j₀ i₀ +
        ∑ c : Fin 2, (τ 0 c x₀ i₀ * τ c 0 x₀ j₀ - τ 0 c x₀ j₀ * τ c 0 x₀ i₀) -
        (h 0 x₀ i₀ (shapeOperator g hDual 1 x₀ j₀) -
          h 0 x₀ j₀ (shapeOperator g hDual 1 x₀ i₀))) = 1 := by
    dsimp only [i₀, j₀]
    rw [hτ_deriv 0 1, hτ_deriv 0 1, Fin.sum_univ_two, hτ_const 0 0, hτ_const 0 0,
      hτ_const 0 1, hτ_const 0 1, hτ_const 1 0, hτ_const 1 0]
    simp [h]
  refine ⟨htrue, herr, ?_⟩
  rw [herr]
  norm_num

end Errata2And3

end Papers.arxiv_2103_10102
