module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import Papers.arxiv_2108_10199.ContractionAndMetrics
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Metric-Affine Geometry on Smooth Manifolds

This module formalizes the global coordinate-free theory of metric-affine geometry on smooth
manifolds from Section 2 of `arXiv:2108.10199` (*'Anti-Commutable' Pre-Leibniz Algebroids and
Admissible Connections*, Eqs. `eb1`–`eb4`, `eb7`–`eb9`, `eb11`, `eb18`, `eb21`):

1. **Bridges to anchored bundles and `E`-connections**: `tangentAnchoredBundle`,
   `covToLinearEConn`, and `metricToEMetric`.
2. **Exterior calculus on differential forms (`eb1`–`eb2`)**: Palais formula
   `manifoldExtDeriv_palais` (with `p = 0, 1, 2` specializations), `d² = 0` (`manifoldExtDeriv_sq`),
   and Cartan's magic formula `manifoldCartanMagic`.
3. **Torsion, curvature, and non-metricity (`eb3`, `eb4`, `eb11`)**: `manifoldTorsionOp`,
   `manifoldCurvatureOp`, `manifoldNonMetricity`, antisymmetry rules, and agreement with
   `eNonMetricity`.
4. **Algebraic Bianchi identities with general torsion and Ricci identity (`eb7`–`eb9`)**:
   `covDerivTorsion`, `manifold_first_bianchi`, `covDerivCurvature`, `manifold_second_bianchi`,
   `manifoldSecondCovDeriv`, and `manifold_ricci_identity`.
5. **Koszul formula and connection decomposition (`eb18`, `eb21`)**: `manifoldKoszulFormula`,
   Schouten's decomposition `connection_decomposition`, and uniqueness
   `cov_eq_of_torsion_nonMetricity_eq`.

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 2, Eqs. `eb1`–`eb4`,
  `eb7`–`eb9`, `eb11`, `eb18`, `eb21`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199

section Bridges

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- Canonical anchored bundle structure on the tangent bundle `TM` with identity anchor (`eq`
of `TauCeti.LieAlgebroid.tangent`). -/
def tangentAnchoredBundle : AnchoredBundle I E (TangentSpace I : M → Type _) :=
  AnchoredBundle.ofLieAlgebroid (TauCeti.LieAlgebroid.tangent I M)

theorem tangentAnchoredBundle_anchorDeriv_apply
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (tangentAnchoredBundle I M).anchorDeriv U f x = mvfderiv I f x (U x) := by
  rw [tangentAnchoredBundle, AnchoredBundle.anchorDeriv_ofLieAlgebroid,
    TauCeti.LieAlgebroid.anchorDeriv_apply, TauCeti.LieAlgebroid.tangent_anchor_apply]

/-- Embed a smooth covariant derivative `cov` on `TM` as a linear `E`-connection on
`tangentAnchoredBundle I M`, accounting for `cov V x (U x) = (∇_U V)(x)`. -/
def covToLinearEConn
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    (tangentAnchoredBundle I M).LinearEConn where
  nabla :=
    { toFun U :=
        { toFun V :=
            { toFun x := cov V x (U x)
              contMDiff_toFun := cov.contMDiff_apply U.contMDiff (by simpa using V.contMDiff) }
          map_add' V₁ V₂ := by
            ext x
            have hV₁ : MDiffAt (T% (V₁ : ∀ y, TangentSpace I y)) x :=
              V₁.contMDiff.mdifferentiableAt (by simp)
            have hV₂ : MDiffAt (T% (V₂ : ∀ y, TangentSpace I y)) x :=
              V₂.contMDiff.mdifferentiableAt (by simp)
            simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.coe_add, Pi.add_apply]
            change cov (⇑V₁ + ⇑V₂) x (U x) = cov V₁ x (U x) + cov V₂ x (U x)
            rw [cov.isCovariantDerivativeOnUniv.add hV₁ hV₂, _root_.add_apply]
          map_smul' c V := by
            ext x
            have hV : MDiffAt (T% (V : ∀ y, TangentSpace I y)) x :=
              V.contMDiff.mdifferentiableAt (by simp)
            simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.coe_smul, Pi.smul_apply,
              RingHom.id_apply]
            change cov (c • ⇑V) x (U x) = c • cov V x (U x)
            rw [cov.isCovariantDerivativeOnUniv.smul_const c hV, _root_.smul_apply] }
      map_add' U₁ U₂ := LinearMap.ext fun V ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk,
          ContMDiffSection.coe_add, Pi.add_apply, LinearMap.add_apply, map_add]
      map_smul' f U := LinearMap.ext fun V ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk,
          ContMDiffSection.smul_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
  nabla_smul U f V := by
    ext x
    have hf : MDiffAt (f : M → ℝ) x := f.contMDiff.mdifferentiableAt (by simp)
    have hV : MDiffAt (T% (V : ∀ y, TangentSpace I y)) x :=
      V.contMDiff.mdifferentiableAt (by simp)
    have hsmul : ⇑(f • V) = ⇑f • ⇑V := funext (ContMDiffSection.smul_apply f V)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk,
      ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      tangentAnchoredBundle_anchorDeriv_apply]
    change cov (⇑(f • V)) x (U x) = mvfderiv I f x (U x) • V x + f x • cov V x (U x)
    rw [hsmul, cov.covariantDerivative_smul_section_apply hf hV (U x)]
    abel

@[simp]
theorem covToLinearEConn_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covToLinearEConn cov U V x = cov V x (U x) := by
  rw [covToLinearEConn, AnchoredBundle.EConn.apply_eq]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Embed TauCeti's nondegenerate tangent metric as an `EMetric` on `TM`. -/
def metricToEMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    EMetric I E (TangentSpace I : M → Type _) where
  toContMDiffSection := g.toContMDiffSection
  symm := g.symm
  nondegenerate := g.nondegenerate

omit [FiniteDimensional ℝ E] in
@[simp]
theorem metricToEMetric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) : metricToEMetric g x u v = g x u v := by
  rw [metricToEMetric]

end Bridges

section ExteriorCalculus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Degree-`0` exterior derivative evaluated on a smooth vector field. -/
theorem manifoldExtDeriv_zero (φ : SmoothForm I M ℝ 0)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (mextDerivₗ I 0 φ).1 x ![U x] = mvfderiv I (fun y ↦ φ.1 y 0) x (U x) :=
  mextDerivₗ_zero_apply φ x (U x)

/-- **Palais formula** (`eb1`) for the exterior derivative of a smooth `(p + 1)`-form evaluated on
smooth vector fields `V : Fin (p + 2) → 𝔛(M)`. -/
theorem manifoldExtDeriv_palais {p : ℕ} (φ : SmoothForm I M ℝ (p + 1))
    (V : Fin (p + 2) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (mextDerivₗ I (p + 1) φ).1 x (fun i ↦ V i x) =
      (∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val *
        mvfderiv I (fun y ↦ φ.1 y (i.removeNth (fun j ↦ V j y))) x (V i x)) +
      ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℝ) ^ (i.val + j.succ.val) *
        φ.1 x (Matrix.vecCons (mlieBracket I (V i.castSucc) (V j.succ) x)
          (j.removeNth <| i.castSucc.removeNth (fun k ↦ V k x))) := by
  have hV : ∀ i : Fin (p + 2), MDifferentiableAt I I.tangent
      (fun y ↦ (V i y : TangentBundle I M)) x :=
    fun i ↦ (V i).contMDiff.mdifferentiableAt (by simp)
  rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_vectorField (V := fun i y ↦ V i y) hV,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.val_succ]
    rw [← add_assoc, pow_add (-1 : ℝ) (i.val + j.val) 1, pow_one]
    ring

/-- Degree-`1` Palais formula (`eb1` for `1`-forms):
`dφ(U, V) = U(φ(V)) - V(φ(U)) - φ([U, V])`. -/
theorem manifoldExtDeriv_one (φ : SmoothForm I M ℝ 1)
    (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (mextDerivₗ I 1 φ).1 x ![U x, V x] =
      mvfderiv I (fun y ↦ φ.1 y ![V y]) x (U x) -
        mvfderiv I (fun y ↦ φ.1 y ![U y]) x (V x) - φ.1 x ![mlieBracket I U V x] := by
  rw [mextDerivₗ_apply]
  exact SmoothForm.mextDeriv_apply_one (U.contMDiff.mdifferentiableAt (by simp))
    (V.contMDiff.mdifferentiableAt (by simp))

/-- Degree-`2` Palais formula (`eb1` for `2`-forms):
`dφ(U, V, W) = U(φ(V, W)) - V(φ(U, W)) + W(φ(U, V)) - φ([U, V], W) + φ([U, W], V) -`
`φ([V, W], U)`. -/
theorem manifoldExtDeriv_two (φ : SmoothForm I M ℝ 2)
    (U V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (mextDerivₗ I 2 φ).1 x ![U x, V x, W x] =
      mvfderiv I (fun y ↦ φ.1 y ![V y, W y]) x (U x) -
        mvfderiv I (fun y ↦ φ.1 y ![U y, W y]) x (V x) +
        mvfderiv I (fun y ↦ φ.1 y ![U y, V y]) x (W x) -
        φ.1 x ![mlieBracket I U V x, W x] + φ.1 x ![mlieBracket I U W x, V x] -
        φ.1 x ![mlieBracket I V W x, U x] := by
  rw [mextDerivₗ_apply]
  exact SmoothForm.mextDeriv_apply_two (U.contMDiff.mdifferentiableAt (by simp))
    (V.contMDiff.mdifferentiableAt (by simp)) (W.contMDiff.mdifferentiableAt (by simp))

/-- Nilpotency of the exterior derivative: `d² = 0`. -/
@[simp]
theorem manifoldExtDeriv_sq {p : ℕ} (φ : SmoothForm I M ℝ p) :
    mextDerivₗ I (p + 1) (mextDerivₗ I p φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I p) φ

/-- **Cartan's magic formula** (`eb2`) on positive-degree smooth forms:
`L_V φ = d(ι_V φ) + ι_V(d φ)`. -/
theorem manifoldCartanMagic {p : ℕ}
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M ℝ (p + 1)) :
    SmoothForm.lieDeriv V φ = mextDerivₗ I p (φ.interior V) + (mextDerivₗ I (p + 1) φ).interior V :=
  (SmoothForm.lieDeriv_eq_interior_mextDeriv_add V φ).trans (add_comm _ _)

/-- Cartan's magic formula (`eb2`) in degree `0`: `L_V φ = ι_V(d φ)`. -/
theorem manifoldCartanMagic_zero
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M ℝ 0) :
    SmoothForm.lieDeriv V φ = (mextDerivₗ I 0 φ).interior V :=
  SmoothForm.lieDeriv_zero_eq_interior_mextDeriv V φ

omit [IsManifold I ∞ M] in
/-- Wedge product distributes over finite sums on the left. -/
theorem roughFormWedge_sum_left {k l : ℕ} {κ : Type*} (s : Finset κ) (φ : κ → RoughForm I M ℝ k)
    (ψ : RoughForm I M ℝ l) : (∑ i ∈ s, φ i).wedge ψ = ∑ i ∈ s, (φ i).wedge ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]

omit [IsManifold I ∞ M] in
/-- Wedge product distributes over finite sums on the right. -/
theorem roughFormWedge_sum_right {k l : ℕ} {κ : Type*} (φ : RoughForm I M ℝ k) (s : Finset κ)
    (ψ : κ → RoughForm I M ℝ l) : φ.wedge (∑ i ∈ s, ψ i) = ∑ i ∈ s, φ.wedge (ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Linearity of `TauCeti.mextDeriv` over finite sums of differentiable forms at `x`. -/
theorem mextDeriv_sum_at {k : ℕ} {κ : Type*} (s : Finset κ) (φ : κ → RoughForm I M ℝ k)
    {x : M} (hφ : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ i y)) x) :
    TauCeti.mextDeriv (∑ i ∈ s, φ i) x = ∑ i ∈ s, TauCeti.mextDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr := fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y ((∑ j ∈ s, φ j) y)) x := by
      simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section (t := fun j y ↦ φ j y) hr
    rw [Finset.sum_insert hi, Finset.sum_insert hi, TauCeti.mextDeriv_add
      ((φ i).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (hφ i (Finset.mem_insert_self i s)))
      ((∑ j ∈ s, φ j).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hs), ih hr]

/-- Local nilpotency `d(d φ) x = 0` for a `C^2` rough form on an open set `u`. -/
theorem mextDeriv_sq_open {k : ℕ} (φ : RoughForm I M ℝ k) {u : Set M} (hu : IsOpen u)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) u) {x : M} (hx : x ∈ u) :
    TauCeti.mextDeriv (TauCeti.mextDeriv φ) x = 0 := by
  rw [TauCeti.mextDeriv_congr_of_eventuallyEq (Filter.eventually_of_mem (hu.mem_nhds hx)
      fun _ hy ↦ (TauCeti.mextDerivWithin_of_isOpen hu hy).symm),
    ← TauCeti.mextDerivWithin_of_isOpen hu hx]
  exact TauCeti.mextDerivWithin_mextDerivWithin φ hφ hu.uniqueMDiffOn
    (subset_closure.trans (by rw [hu.interior_eq])) hx

/-- Smoothness of `TauCeti.mextDeriv φ` on an open set `u`. -/
theorem contMDiffOn_mextDeriv_open {k : ℕ} (φ : RoughForm I M ℝ k) {u : Set M}
    (hu : IsOpen u) {n : WithTop ℕ∞} (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (n + 1) (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) u) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) y (TauCeti.mextDeriv φ y)) u :=
  (TauCeti.contMDiffOn_mextDerivWithin φ hφ hu.uniqueMDiffOn
    (subset_closure.trans (by rw [hu.interior_eq]))).congr fun y hy ↦ by
      simp only [TauCeti.mextDerivWithin_of_isOpen hu hy]

end ExteriorCalculus

section TorsionCurvatureNonMetricity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Curvature operator `R(∇)(U, V)W := ∇_U ∇_V W - ∇_V ∇_U W - ∇_{[U, V]} W` (`eb3`). -/
def manifoldCurvatureOp (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  cov.curvatureOperator U V W x

theorem manifoldCurvatureOp_def
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldCurvatureOp cov U V W x = cov.curvatureOperator U V W x := by
  rw [manifoldCurvatureOp]

/-- Defining formula (`eb3`) for the curvature operator:
`R(∇)(U, V)W = ∇_U ∇_V W - ∇_V ∇_U W - ∇_{[U, V]} W`. -/
theorem manifoldCurvatureOp_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldCurvatureOp cov U V W x =
      cov (fun y ↦ cov W y (V y)) x (U x) - cov (fun y ↦ cov W y (U y)) x (V x) -
        cov W x (mlieBracket I U V x) := by
  rw [manifoldCurvatureOp_def, CovariantDerivative.curvatureOperator_apply]

/-- Antisymmetry of curvature (`eb11`): `R(∇)(U, V)W = -R(∇)(V, U)W`. -/
theorem manifoldCurvatureOp_antisymm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldCurvatureOp cov U V W x = -manifoldCurvatureOp cov V U W x := by
  rw [manifoldCurvatureOp_def, manifoldCurvatureOp_def]
  exact congrFun (cov.curvatureOperator_antisymm U V W) x

variable [FiniteDimensional ℝ E]

/-- Torsion operator `T(∇)(U, V)(x) := cov.torsion x (U x) (V x)` (`eb3`). -/
def manifoldTorsionOp (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  cov.torsion x (U x) (V x)

theorem manifoldTorsionOp_def
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V : Π y : M, TangentSpace I y) (x : M) :
    manifoldTorsionOp cov U V x = cov.torsion x (U x) (V x) := by
  rw [manifoldTorsionOp]

/-- Evaluation formula (`eb3`) for torsion on differentiable vector fields:
`T(∇)(U, V) = ∇_U V - ∇_V U - [U, V]`. -/
theorem manifoldTorsionOp_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {U V : Π y : M, TangentSpace I y} {x : M} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    manifoldTorsionOp cov U V x = cov V x (U x) - cov U x (V x) - mlieBracket I U V x := by
  rw [manifoldTorsionOp_def, cov.torsion_apply hU hV]

/-- Torsion of a smooth connection on smooth vector fields is smooth. -/
theorem manifoldTorsionOp_contMDiff
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (manifoldTorsionOp cov U V)) := by
  have hUV : manifoldTorsionOp cov U V =
      fun y ↦ cov V y (U y) - cov U y (V y) - mlieBracket I U V y :=
    funext fun y ↦ manifoldTorsionOp_apply cov (hU.mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp))
  rw [hUV]
  exact ((cov.contMDiff_apply hU (by simpa using hV)).sub_section
    (cov.contMDiff_apply hV (by simpa using hU))).sub_section (contMDiff_mlieBracket hU hV)

/-- Antisymmetry of torsion (`eb11`): `T(∇)(U, V) = -T(∇)(V, U)`. -/
theorem manifoldTorsionOp_antisymm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V : Π y : M, TangentSpace I y) (x : M) :
    manifoldTorsionOp cov U V x = -manifoldTorsionOp cov V U x := by
  rw [manifoldTorsionOp_def, manifoldTorsionOp_def, cov.torsion_antisymm (U x) (V x)]

/-- Non-metricity tensor `Q(∇, g)(U, V, W) := (∇_U g)(V, W)` (`eb4`). -/
def manifoldNonMetricity
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (U V W : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  (cov.derivBilinearTensor g.toContMDiffSection x (V x) (W x)) (U x)

theorem manifoldNonMetricity_def
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldNonMetricity cov g U V W x =
      (cov.derivBilinearTensor g.toContMDiffSection x (V x) (W x)) (U x) := by
  rw [manifoldNonMetricity]

/-- Explicit expansion (`eb4`) of non-metricity on differentiable vector fields:
`Q(∇, g)(U, V, W) = U(g(V, W)) - g(∇_U V, W) - g(V, ∇_U W)`. -/
theorem manifoldNonMetricity_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (U : Π y : M, TangentSpace I y) {V W : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    manifoldNonMetricity cov g U V W x =
      mvfderiv I (fun y ↦ g y (V y) (W y)) x (U x) -
        g x (cov V x (U x)) (W x) - g x (V x) (cov W x (U x)) := by
  rw [manifoldNonMetricity_def]
  exact cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply hσ hτ) hV hW (U x)

/-- Symmetry of non-metricity in its last two slots: `Q(∇, g)(U, V, W) = Q(∇, g)(U, W, V)`. -/
theorem manifoldNonMetricity_symm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldNonMetricity cov g U V W x = manifoldNonMetricity cov g U W V x := by
  rw [manifoldNonMetricity_def, manifoldNonMetricity_def,
    cov.derivBilinearTensor_apply_comm g.apply_comm]

/-- Compatibility with `AnchoredBundle.eNonMetricity`: the `E`-non-metricity of
`covToLinearEConn cov` and `metricToEMetric g` equals `manifoldNonMetricity cov g`. -/
theorem eNonMetricity_covToLinearEConn
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (U V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    AnchoredBundle.eNonMetricity (covToLinearEConn cov)
        (metricToEMetric g).toEBilinearForm U V W x =
      manifoldNonMetricity cov g U V W x := by
  rw [AnchoredBundle.eNonMetricity_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_sub,
    Pi.sub_apply, Pi.sub_apply]
  change (tangentAnchoredBundle I M).anchorDeriv U
      ((metricToEMetric g).toEBilinearForm V W) x -
      (metricToEMetric g).toEBilinearForm (covToLinearEConn cov U V) W x -
      (metricToEMetric g).toEBilinearForm V (covToLinearEConn cov U W) x =
    manifoldNonMetricity cov g U V W x
  have hfn : ⇑((metricToEMetric g).toEBilinearForm V W) = fun y ↦ g y (V y) (W y) :=
    funext fun y ↦ by rw [EMetric.toEBilinearForm_apply, metricToEMetric_apply]
  rw [tangentAnchoredBundle_anchorDeriv_apply, hfn, EMetric.toEBilinearForm_apply,
    EMetric.toEBilinearForm_apply, metricToEMetric_apply, metricToEMetric_apply,
    covToLinearEConn_apply, covToLinearEConn_apply,
    manifoldNonMetricity_apply cov g U (V.contMDiff.mdifferentiableAt (by simp))
      (W.contMDiff.mdifferentiableAt (by simp))]

end TorsionCurvatureNonMetricity

section BianchiAndRicci

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Covariant derivative of the curvature tensor along `U`:
`(∇_U R)(V, W)W' = ∇_U(R(V, W)W') - R(∇_U V, W)W' - R(V, ∇_U W)W' - R(V, W)(∇_U W')`. -/
def covDerivCurvature (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W W' : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  cov (cov.curvatureOperator V W W') x (U x) -
    cov.curvatureOperator (fun y ↦ cov V y (U y)) W W' x -
    cov.curvatureOperator V (fun y ↦ cov W y (U y)) W' x -
    cov.curvatureOperator V W (fun y ↦ cov W' y (U y)) x

theorem covDerivCurvature_def
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W W' : Π y : M, TangentSpace I y) (x : M) :
    covDerivCurvature cov U V W W' x =
      cov (cov.curvatureOperator V W W') x (U x) -
        cov.curvatureOperator (fun y ↦ cov V y (U y)) W W' x -
        cov.curvatureOperator V (fun y ↦ cov W y (U y)) W' x -
        cov.curvatureOperator V W (fun y ↦ cov W' y (U y)) x := by
  rw [covDerivCurvature]

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Covariant derivative of the torsion tensor along `U`:
`(∇_U T)(V, W) = ∇_U (T(V, W)) - T(∇_U V, W) - T(V, ∇_U W)`. -/
def covDerivTorsion (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  cov (fun y ↦ cov.torsion y (V y) (W y)) x (U x) -
    cov.torsion x (cov V x (U x)) (W x) - cov.torsion x (V x) (cov W x (U x))

theorem covDerivTorsion_def (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    covDerivTorsion cov U V W x =
      cov (fun y ↦ cov.torsion y (V y) (W y)) x (U x) -
        cov.torsion x (cov V x (U x)) (W x) - cov.torsion x (V x) (cov W x (U x)) := by
  rw [covDerivTorsion]

/-- **First algebraic Bianchi identity** (`eb7` first) for an arbitrary smooth connection `∇`
with general torsion `T(∇)`:
`R(U, V)W + cycl. = (∇_U T)(V, W) + T(T(U, V), W) + cycl.`. -/
theorem manifold_first_bianchi
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    manifoldCurvatureOp cov U V W x + manifoldCurvatureOp cov V W U x +
        manifoldCurvatureOp cov W U V x =
      (covDerivTorsion cov U V W x + cov.torsion x (manifoldTorsionOp cov U V x) (W x)) +
        (covDerivTorsion cov V W U x + cov.torsion x (manifoldTorsionOp cov V W x) (U x)) +
        (covDerivTorsion cov W U V x + cov.torsion x (manifoldTorsionOp cov W U x) (V x)) := by
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hU : CMDiff ∞ (T% (U : Π y, TangentSpace I y)) := U.contMDiff
  have hV : CMDiff ∞ (T% (V : Π y, TangentSpace I y)) := V.contMDiff
  have hW : CMDiff ∞ (T% (W : Π y, TangentSpace I y)) := W.contMDiff
  have hcovT {A B C : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      cov (fun y ↦ cov.torsion y (B y) (C y)) x (A x) =
        cov (fun y ↦ cov C y (B y)) x (A x) - cov (fun y ↦ cov B y (C y)) x (A x) -
          cov (mlieBracket I B C) x (A x) := by
    have hBC : (fun y ↦ cov.torsion y (B y) (C y)) =
        (fun y ↦ cov C y (B y)) - (fun y ↦ cov B y (C y)) - mlieBracket I B C := by
      funext y
      exact cov.torsion_apply (hB.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
    have hd1 := (cov.contMDiff_apply hB (by simpa using hC)).mdifferentiableAt (x := x) (by simp)
    have hd2 := (cov.contMDiff_apply hC (by simpa using hB)).mdifferentiableAt (x := x) (by simp)
    have hd3 := (contMDiff_mlieBracket hB hC).mdifferentiableAt (x := x) (by simp)
    rw [hBC, cov.isCovariantDerivativeOnUniv.sub (mdifferentiableAt_sub_section hd1 hd2) hd3,
      cov.isCovariantDerivativeOnUniv.sub hd1 hd2]
    simp only [_root_.sub_apply]
  have hpair {A B C : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      -cov.torsion x (cov B x (A x)) (C x) + cov.torsion x (cov A x (B x)) (C x) +
          cov.torsion x (cov.torsion x (A x) (B x)) (C x) =
        -cov.torsion x (mlieBracket I A B x) (C x) := by
    have htAB : cov.torsion x (A x) (B x) =
        cov B x (A x) - cov A x (B x) - mlieBracket I A B x :=
      cov.torsion_apply (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    rw [htAB, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply]
    abel
  have hanti (a b : TangentSpace I x) : -cov.torsion x a b = cov.torsion x b a := by
    rw [cov.torsion_antisymm a b, neg_neg]
  have hbr {A B C : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      -cov.torsion x (mlieBracket I A B x) (C x) =
        cov (mlieBracket I A B) x (C x) - cov C x (mlieBracket I A B x) -
          mlieBracket I C (mlieBracket I A B) x := by
    have hbrC : cov.torsion x (mlieBracket I A B x) (C x) =
        cov C x (mlieBracket I A B x) - cov (mlieBracket I A B) x (C x) -
          mlieBracket I (mlieBracket I A B) C x :=
      cov.torsion_apply ((contMDiff_mlieBracket hA hB).mdifferentiableAt (by simp))
        (hC.mdifferentiableAt (by simp))
    rw [hbrC, mlieBracket_swap_apply (V := mlieBracket I A B) (W := C)]
    abel
  have hjac : mlieBracket I U (mlieBracket I V W) x + mlieBracket I V (mlieBracket I W U) x +
      mlieBracket I W (mlieBracket I U V) x = 0 :=
    jacobi_identity_mlieBracket_apply (hU.of_le (by simp)).contMDiffAt
      (hV.of_le (by simp)).contMDiffAt (hW.of_le (by simp)).contMDiffAt
  simp only [covDerivTorsion_def, manifoldCurvatureOp_apply]
  rw [manifoldTorsionOp_def, manifoldTorsionOp_def, manifoldTorsionOp_def]
  rw [hcovT hU hV hW, hcovT hV hW hU, hcovT hW hU hV]
  have hA1 := hanti (V x) (cov W x (U x))
  have hA2 := hanti (W x) (cov U x (V x))
  have hA3 := hanti (U x) (cov V x (W x))
  have hP1 := hpair hU hV (C := W)
  have hP2 := hpair hV hW (C := U)
  have hP3 := hpair hW hU (C := V)
  have hB1 := hbr hU hV hW
  have hB2 := hbr hV hW hU
  have hB3 := hbr hW hU hV
  have hsum :
      (cov (fun y ↦ cov W y (V y)) x (U x) - cov (fun y ↦ cov V y (W y)) x (U x) -
          cov (mlieBracket I V W) x (U x) -
          cov.torsion x (cov V x (U x)) (W x) - cov.torsion x (V x) (cov W x (U x)) +
          cov.torsion x (cov.torsion x (U x) (V x)) (W x)) +
        (cov (fun y ↦ cov U y (W y)) x (V x) - cov (fun y ↦ cov W y (U y)) x (V x) -
          cov (mlieBracket I W U) x (V x) -
          cov.torsion x (cov W x (V x)) (U x) - cov.torsion x (W x) (cov U x (V x)) +
          cov.torsion x (cov.torsion x (V x) (W x)) (U x)) +
        (cov (fun y ↦ cov V y (U y)) x (W x) - cov (fun y ↦ cov U y (V y)) x (W x) -
          cov (mlieBracket I U V) x (W x) -
          cov.torsion x (cov U x (W x)) (V x) - cov.torsion x (U x) (cov V x (W x)) +
          cov.torsion x (cov.torsion x (W x) (U x)) (V x)) =
      (cov (fun y ↦ cov W y (V y)) x (U x) - cov (fun y ↦ cov W y (U y)) x (V x) -
          cov W x (mlieBracket I U V x)) +
        (cov (fun y ↦ cov U y (W y)) x (V x) - cov (fun y ↦ cov U y (V y)) x (W x) -
          cov U x (mlieBracket I V W x)) +
        (cov (fun y ↦ cov V y (U y)) x (W x) - cov (fun y ↦ cov V y (W y)) x (U x) -
          cov V x (mlieBracket I W U x)) := by
    linear_combination (norm := module) hP1 + hP2 + hP3 + hA1 + hA2 + hA3 + hB1 + hB2 + hB3 - hjac
  exact hsum.symm

/-- **Second algebraic Bianchi identity** (`eb7` second) for an arbitrary smooth connection `∇`
with general torsion `T(∇)`:
`(∇_U R)(V, W)W' + cycl. = R(U, T(V, W))W' + cycl.`. -/
theorem manifold_second_bianchi
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V W W' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivCurvature cov U V W W' x + covDerivCurvature cov V W U W' x +
        covDerivCurvature cov W U V W' x =
      manifoldCurvatureOp cov U (manifoldTorsionOp cov V W) W' x +
        manifoldCurvatureOp cov V (manifoldTorsionOp cov W U) W' x +
        manifoldCurvatureOp cov W (manifoldTorsionOp cov U V) W' x := by
  have hU : CMDiff ∞ (T% (U : Π y, TangentSpace I y)) := U.contMDiff
  have hV : CMDiff ∞ (T% (V : Π y, TangentSpace I y)) := V.contMDiff
  have hW : CMDiff ∞ (T% (W : Π y, TangentSpace I y)) := W.contMDiff
  have hW' : CMDiff ∞ (T% (W' : Π y, TangentSpace I y)) := W'.contMDiff
  have hpair {A B C : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov.curvatureOperator (fun y ↦ cov B y (A y)) C W' x +
          cov.curvatureOperator C (fun y ↦ cov A y (B y)) W' x =
        -cov.curvatureOperator C (mlieBracket I A B) W' x -
          cov.curvatureOperator C (manifoldTorsionOp cov A B) W' x := by
    have hAB := cov.contMDiff_apply hA (by simpa using hB)
    have hBA := cov.contMDiff_apply hB (by simpa using hA)
    have hbr := contMDiff_mlieBracket hA hB
    have hT := manifoldTorsionOp_contMDiff cov hA hB
    have heq : (fun y ↦ cov B y (A y)) + (-fun y ↦ cov A y (B y)) =
        mlieBracket I A B + manifoldTorsionOp cov A B := by
      funext y
      simp only [Pi.add_apply, Pi.neg_apply,
        manifoldTorsionOp_apply cov (hA.mdifferentiableAt (by simp))
          (hB.mdifferentiableAt (by simp))]
      abel
    have hsum1 := congrFun (CovariantDerivative.curvatureOperator_add_first (cov := cov) hAB
      hBA.neg_section hW' (Y := C)) x
    have hsum2 := congrFun (CovariantDerivative.curvatureOperator_add_second (cov := cov) hbr
      hT hW' (X := C)) x
    rw [heq] at hsum1
    rw [CovariantDerivative.curvatureOperator_neg_first hBA hW'] at hsum1
    have hanti1 := congrFun (cov.curvatureOperator_antisymm C (fun y ↦ cov A y (B y)) W') x
    have hanti2 := congrFun
      (cov.curvatureOperator_antisymm C (mlieBracket I A B + manifoldTorsionOp cov A B) W') x
    simp only [Pi.add_apply, Pi.neg_apply] at hsum1 hsum2 hanti1 hanti2
    calc
      cov.curvatureOperator (fun y ↦ cov B y (A y)) C W' x +
          cov.curvatureOperator C (fun y ↦ cov A y (B y)) W' x
        = cov.curvatureOperator (fun y ↦ cov B y (A y)) C W' x +
            -cov.curvatureOperator (fun y ↦ cov A y (B y)) C W' x := by rw [hanti1]
      _ = cov.curvatureOperator (mlieBracket I A B + manifoldTorsionOp cov A B) C W' x :=
            hsum1.symm
      _ = -cov.curvatureOperator C (mlieBracket I A B + manifoldTorsionOp cov A B) W' x := by
            rw [hanti2, neg_neg]
      _ = -cov.curvatureOperator C (mlieBracket I A B) W' x -
            cov.curvatureOperator C (manifoldTorsionOp cov A B) W' x := by
            rw [hsum2]; abel
  have hcomm :=
    CovariantDerivative.curvatureOperator_commutator_cyclic_eq_zero cov hU hV hW hW' x
  have hUV := hpair (C := W) hU hV
  have hVW := hpair (C := U) hV hW
  have hWU := hpair (C := V) hW hU
  simp only [covDerivCurvature_def, manifoldCurvatureOp_def]
  linear_combination (norm := module) hcomm - hUV - hVW - hWU

end FiniteDim

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Second-order covariant derivative `∇²_{U, V} W = ∇_U ∇_V W - ∇_{∇_U V} W` (`eb9`). -/
def manifoldSecondCovDeriv
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V W : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  cov.secondCovariantDerivative cov W x (U x) (V x)

theorem manifoldSecondCovDeriv_def
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V W : Π y : M, TangentSpace I y) (x : M) :
    manifoldSecondCovDeriv cov U V W x = cov.secondCovariantDerivative cov W x (U x) (V x) := by
  rw [manifoldSecondCovDeriv]

/-- Evaluation formula (`eb9`) for the second covariant derivative:
`∇²_{U, V} W = ∇_U ∇_V W - ∇_{∇_U V} W`. -/
theorem manifoldSecondCovDeriv_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {U V W : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (x : M) :
    manifoldSecondCovDeriv cov U V W x =
      cov (fun y ↦ cov W y (V y)) x (U x) - cov W x (cov V x (U x)) := by
  rw [manifoldSecondCovDeriv_def]
  exact cov.secondCovariantDerivative_apply cov hW x hV (U x)

/-- **Ricci identity** (`eb8`) with general torsion:
`∇²_{U, V} W - ∇²_{V, U} W = R(∇)(U, V)W - ∇_{T(∇)(U, V)} W`. -/
theorem manifold_ricci_identity
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {U V W : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (x : M) :
    manifoldSecondCovDeriv cov U V W x - manifoldSecondCovDeriv cov V U W x =
      manifoldCurvatureOp cov U V W x - cov W x (manifoldTorsionOp cov U V x) := by
  rw [manifoldSecondCovDeriv_def, manifoldSecondCovDeriv_def,
    cov.secondCovariantDerivative_sub_swap cov hW x (U x) (V x),
    cov.curvatureTensor_apply x hU hV hW, manifoldCurvatureOp_def, manifoldTorsionOp_def]

/-- Compatibility with `AnchoredBundle.eSecondCovDeriv` on `covToLinearEConn cov`. -/
theorem eSecondCovDeriv_covToLinearEConn
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (U V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    AnchoredBundle.eSecondCovDeriv (covToLinearEConn cov) U V W x =
      manifoldSecondCovDeriv cov U V W x := by
  rw [AnchoredBundle.eSecondCovDeriv_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    covToLinearEConn_apply, covToLinearEConn_apply, covToLinearEConn_apply,
    manifoldSecondCovDeriv_apply cov V.contMDiff W.contMDiff x]
  rfl

end BianchiAndRicci

section KoszulAndDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Koszul formula** (`eb18`) for the Levi-Civita connection `^g∇` of a nondegenerate metric `g`:
`2 g(^g∇_U V, W) = U(g(V, W)) + V(g(U, W)) - W(g(U, V)) - g([V, W], U) - g([U, W], V) +`
`g([U, V], W)`. -/
theorem manifoldKoszulFormula
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U V W : Π y : M, TangentSpace I y} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    2 * g x (g.leviCivitaConnection V x (U x)) (W x) =
      mvfderiv I (fun y ↦ g y (V y) (W y)) x (U x) +
        mvfderiv I (fun y ↦ g y (U y) (W y)) x (V x) -
        mvfderiv I (fun y ↦ g y (U y) (V y)) x (W x) -
        g x (mlieBracket I V W x) (U x) - g x (mlieBracket I U W x) (V x) +
        g x (mlieBracket I U V x) (W x) := by
  rw [g.two_apply_leviCivitaConnection_eq_koszul hU hV hW, g.koszul_apply]
  have hcomm : (fun y ↦ g y (W y) (U y)) = fun y ↦ g y (U y) (W y) :=
    funext fun y ↦ g.apply_comm y (W y) (U y)
  rw [hcomm]
  ring

/-- **Metric-affine connection decomposition** (`eb21`) via Schouten's trick:
`2 g(∇_U V, W) = 2 g(^g∇_U V, W) - Q(U, V, W) - Q(V, U, W) + Q(W, U, V) -`
`g(T(V, W), U) - g(T(U, W), V) + g(T(U, V), W)`. -/
theorem connection_decomposition
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U V W : Π y : M, TangentSpace I y} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    2 * g x (cov V x (U x)) (W x) =
      2 * g x (g.leviCivitaConnection V x (U x)) (W x) -
        manifoldNonMetricity cov g U V W x -
        manifoldNonMetricity cov g V U W x +
        manifoldNonMetricity cov g W U V x -
        g x (manifoldTorsionOp cov V W x) (U x) -
        g x (manifoldTorsionOp cov U W x) (V x) +
        g x (manifoldTorsionOp cov U V x) (W x) := by
  rw [manifoldKoszulFormula g hU hV hW,
    manifoldNonMetricity_apply cov g U hV hW,
    manifoldNonMetricity_apply cov g V hU hW,
    manifoldNonMetricity_apply cov g W hU hV,
    manifoldTorsionOp_apply cov hV hW,
    manifoldTorsionOp_apply cov hU hW,
    manifoldTorsionOp_apply cov hU hV]
  simp only [map_sub, _root_.sub_apply]
  have hc1 : g x (V x) (cov W x (U x)) = g x (cov W x (U x)) (V x) := g.apply_comm x _ _
  have hc2 : g x (U x) (cov W x (V x)) = g x (cov W x (V x)) (U x) := g.apply_comm x _ _
  have hc3 : g x (U x) (cov V x (W x)) = g x (cov V x (W x)) (U x) := g.apply_comm x _ _
  have hc4 : g x (cov U x (W x)) (V x) = g x (V x) (cov U x (W x)) := g.apply_comm x _ _
  have hc5 : g x (cov V x (U x)) (W x) = g x (W x) (cov V x (U x)) := g.apply_comm x _ _
  linarith

/-- Uniqueness of an affine connection (`eb21`): `g`, `T(∇)`, and `Q(∇, g)` uniquely determine `∇`
on differentiable vector fields. -/
theorem cov_eq_of_torsion_nonMetricity_eq
    (cov cov' : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hT : ∀ (U V : Π y : M, TangentSpace I y) (x : M),
      manifoldTorsionOp cov U V x = manifoldTorsionOp cov' U V x)
    (hQ : ∀ (U V W : Π y : M, TangentSpace I y) (x : M),
      manifoldNonMetricity cov g U V W x = manifoldNonMetricity cov' g U V W x)
    {U V : Π y : M, TangentSpace I y} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    cov V x (U x) = cov' V x (U x) := by
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext W hW
  have h1 := connection_decomposition cov g hU hV hW
  have h2 := connection_decomposition cov' g hU hV hW
  rw [hT V W x, hT U W x, hT U V x, hQ U V W x, hQ V U W x, hQ W U V x] at h1
  linarith

end KoszulAndDecomposition

end Papers.arxiv_2108_10199
