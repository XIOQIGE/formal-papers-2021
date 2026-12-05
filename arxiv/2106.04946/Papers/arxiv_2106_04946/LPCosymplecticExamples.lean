/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Karmakar, "CR-submanifolds of Some
   Lorentzian Manifolds and K-manifolds", arXiv:2106.04946, https://arxiv.org/abs/2106.04946.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04946.LPCosymplectic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! # LP-Cosymplectic Counterexamples and Witnesses (`arXiv:2106.04946`, §1 `(1.5)` & §2.2)
Constructs the flat `5`-dimensional LP-cosymplectic manifold `(E5, lpCosymplectic5)` on
`minkowski5Metric`, refutes §1 `(1.5)` (`not_satisfies_eq_1_5`), and constructs three
CR-submanifolds refuting `(1.44)`, `Thm 2.2.1`, `Prop 2.2.3` (part 2 literal), and `Thm 2.2.3`,
plus joint non-vacuity witnesses. -/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E5" => EuclideanSpace ℝ (Fin 5)

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Ts {n : ℕ} (x : En n) := TangentSpace 𝓘(ℝ, En n) x
private abbrev tc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :=
  tangentSpaceCastModel 𝓘(ℝ, E) x
private abbrev mf {n m : ℕ} (f : En n → En m) := mfderiv 𝓘(ℝ, En n) 𝓘(ℝ, En m) f

/-! ### 1. Flat 5D Minkowski LP-Cosymplectic Structure and Ambient Calculus -/

section Flat5

private def eB {n : ℕ} (i : Fin n) : En n := EuclideanSpace.single i 1
private def pB {n : ℕ} (i : Fin n) : En n →L[ℝ] ℝ := EuclideanSpace.proj i
private def eT {n : ℕ} (x : En n) (i : Fin n) : Ts x := (tc x).symm (eB i)
private lemma eB_apply {n : ℕ} (i j : Fin n) : eB i j = if j = i then 1 else 0 := by
  simp only [eB, EuclideanSpace.single, PiLp.single_apply]
private lemma cast_eT {n : ℕ} (x : En n) (i : Fin n) : tc x (eT x i) = eB i :=
  (tc x).apply_symm_apply _
private lemma mdiff_const_tan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w x : E) :
    MDiffAt (T% fun y : E ↦ (tc y).symm w) x :=
  ((contMDiff_vectorSpace_iff_contDiff (n := 1)).2 contDiff_const).mdifferentiable one_ne_zero x
private lemma cast_mfderiv_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (u : TangentSpace 𝓘(ℝ, E) x) : tc (f x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x u) = f' (tc x u) := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hf.fderiv]; exact (tc (f x)).apply_symm_apply _
private def m5Bilin : E5 →L[ℝ] E5 →L[ℝ] ℝ := -((pB 0).smulRight (pB 0)) + (pB 1).smulRight (pB 1) +
  (pB 2).smulRight (pB 2) + (pB 3).smulRight (pB 3) + (pB 4).smulRight (pB 4)
private lemma minkowski5Metric_eq_m5Bilin (z : E5) (u v : Ts z) :
    minkowski5Metric z u v = m5Bilin (tc z u) (tc z v) := by
  rw [minkowski5Metric_apply]; simp only [m5Bilin, pB, add_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
private def lp5PhiCLM : E5 →L[ℝ] E5 := (pB 1).smulRight (eB 1) -
  (pB 2).smulRight (eB 2) + (pB 3).smulRight (eB 3) - (pB 4).smulRight (eB 4)
private lemma lp5PhiCLM_at (u : E5) (j : Fin 5) : lp5PhiCLM u j = if j = 0 then 0 else
    if j = 1 then u 1 else if j = 2 then -u 2 else if j = 3 then u 3 else -u 4 := by
  fin_cases j <;> simp [lp5PhiCLM, pB, eB_apply]
private def lp5Pointwise (x : E5) :
    ContactGeometry.LorentzianAlmostParacontactStructure (Ts x) where
  φ := (tc x).symm.toLinearMap ∘ₗ lp5PhiCLM.toLinearMap ∘ₗ (tc x).toLinearMap
  ξ := eT x 0; η := (-pB (n := 5) 0).toLinearMap ∘ₗ (tc x).toLinearMap
  η_ξ := by simp [pB, eT, eB_apply]
  φ_apply_φ v := (tc x).injective (by
    have hφ (w) : tc x (((tc x).symm.toLinearMap ∘ₗ lp5PhiCLM.toLinearMap ∘ₗ
        (tc x).toLinearMap) w) = lp5PhiCLM (tc x w) := (tc x).apply_symm_apply _
    rw [hφ, hφ, map_add, map_smul, cast_eT]; change _ = tc x v + (-(tc x v 0)) • eB 0
    ext i; fin_cases i <;> simp [lp5PhiCLM_at, eB_apply])
private lemma lp5Pointwise_φ (x : E5) (v : Ts x) :
    tc x ((lp5Pointwise x).φ v) = lp5PhiCLM (tc x v) := (tc x).apply_symm_apply _
private lemma lp5Pointwise_η (x : E5) (v : Ts x) : (lp5Pointwise x).η v = -(tc x v 0) := rfl

/-- Flat `5`-dimensional LP-cosymplectic structure on `(E5, minkowski5Metric)`. -/
def lpCosymplectic5 : LorentzianAlmostParacontactMetricStructure 𝓘(ℝ, E5) E5 where
  toLorentzianParacontact := lp5Pointwise
  metric := minkowski5Metric
  isLorentzian := by rw [finrank_euclideanSpace_fin]; exact isLorentzianMetric_minkowski5Metric
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (lp5PhiCLM.contDiff.comp
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hs))).congr fun x ↦ congrArg
        (TotalSpace.mk' E5 (E := TangentSpace 𝓘(ℝ, E5)) x) (lp5Pointwise_φ x (s x)).symm
  metric_φ_φ x u v := by
    simp only [minkowski5Metric_apply, lp5Pointwise_φ, lp5PhiCLM_at, lp5Pointwise_η]; norm_num; ring

private lemma lp5_metric : lpCosymplectic5.metric = minkowski5Metric := rfl
private lemma lp5_ξ (x : E5) : tc x (lpCosymplectic5.ξ x) = eB 0 := cast_eT x 0
private lemma lp5_φ (x : E5) (v : Ts x) :
    tc x (lpCosymplectic5.φ x v) = lp5PhiCLM (tc x v) := lp5Pointwise_φ x v
private lemma minkowski5_cov_eq_fderiv {Y : Π y : E5, TangentSpace 𝓘(ℝ, E5) y} {x : E5}
    (hY : MDiffAt (T% Y) x) (u : Ts x) : tc x (minkowski5Metric.leviCivitaConnection Y x u) =
      fderiv ℝ (Y : E5 → E5) x (tc x u) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E5) E5
  have hd {y} {W : Π z : E5, TangentSpace 𝓘(ℝ, E5) z} (hW : MDiffAt (T% W) y) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hW
  have hcov {y} {W : Π z : E5, TangentSpace 𝓘(ℝ, E5) z} (hW : MDiffAt (T% W) y) (v : Ts y) :
      tc y (cov0 W y v) = fderiv ℝ (W : E5 → E5) y (tc y v) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      leviCivitaConnection_eq_fderiv_model_space (x := y) (hd hW) (tc y v)
  have hLC0 : minkowski5Metric.IsLeviCivitaConnection cov0 := ⟨by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro y Z W hZ hW v
    have hdf := (m5Bilin.isBoundedBilinearMap.hasFDerivAt (p := ((Z : E5 → E5) y,
      (W : E5 → E5) y))).comp y ((hd hZ).hasFDerivAt.prodMk (hd hW).hasFDerivAt)
    rw [mvfderiv_eq_fderiv, show (fun z ↦ minkowski5Metric z (Z z) (W z)) = (fun p : E5 × E5 ↦
      m5Bilin p.1 p.2) ∘ fun z ↦ ((Z : E5 → E5) z, (W : E5 → E5) z) from funext fun z ↦
        minkowski5Metric_eq_m5Bilin z (Z z) (W z), hdf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, minkowski5Metric_eq_m5Bilin]
    change m5Bilin (tc y (Z y)) (fderiv ℝ (W : E5 → E5) y (tc y v)) +
      m5Bilin (fderiv ℝ (Z : E5 → E5) y (tc y v)) (tc y (W y)) = _
    rw [hcov hZ v, hcov hW v, add_comm],
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E5)⟩
  exact (congrArg (tc x) (lpCosymplectic5.isLeviCivitaConnection.uniqueness hLC0 hY u)).trans
    (hcov hY u)

/-- `lpCosymplectic5` is **LP-cosymplectic** (`∇ φ = 0` and `∇ ξ = 0`). -/
theorem isLPCosymplectic_lpCosymplectic5 : lpCosymplectic5.IsLPCosymplectic := by
  refine ⟨fun Y x u hY ↦ (tc x).injective ?_, fun x u ↦ (tc x).injective ?_⟩
  · have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    rw [LorentzianAlmostParacontactMetricStructure.covDerivPhi_def, map_sub, map_zero,
      lpCosymplectic5.cov_def, lp5_metric, minkowski5_cov_eq_fderiv
        (lpCosymplectic5.mdifferentiableAt_φ_apply hY) u, lp5_φ, minkowski5_cov_eq_fderiv hY u,
      show (fun y ↦ lpCosymplectic5.φ y (Y y)) = lp5PhiCLM ∘ (Y : E5 → E5) from
        funext fun y ↦ (tc y).injective (by rw [lp5_φ]; rfl),
      (lp5PhiCLM.hasFDerivAt.comp x hfY.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      sub_self]
  · rw [map_zero, lpCosymplectic5.cov_def, lp5_metric, minkowski5_cov_eq_fderiv
      (lpCosymplectic5.mdifferentiableAt_ξ x) u, show (lpCosymplectic5.ξ : E5 → E5) =
        fun _ ↦ eB 0 from funext fun y ↦ (tc y).injective (by rw [lp5_ξ]; rfl),
      fderiv_const_apply, zero_apply]

private lemma e5_sum_repr (v : E5) : v = ∑ i : Fin 5, v i • eB i := by ext j; simp [eB_apply]
private lemma sff_minkowski5_eq_normalProj_fderiv {n : ℕ}
    {g_M : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, En n)) (M := En n)} {ι : En n → E5}
    (hι : IsPseudoRiemannianImmersion g_M lpCosymplectic5.metric ι) {x v₀ : En n}
    (hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ι y v₀) x) (u : Ts x) : sff g_M
      lpCosymplectic5.metric ι hι x u ((tc x).symm v₀) = normalProj g_M lpCosymplectic5.metric
      ι x ((tc (ι x)).symm (fderiv ℝ (fun y ↦ fderiv ℝ ι y v₀) x (tc x u))) := by
  have : IsManifold 𝓘(ℝ, E5) (∞ + 1) E5 := IsManifold.of_le (n := ⊤) le_top
  have : ContMDiffVectorBundle 1 E5 (TangentSpace 𝓘(ℝ, E5) : E5 → Type _) 𝓘(ℝ, E5) :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let PB := (immersionMap hι : En n → E5) *ᵖ (TangentSpace 𝓘(ℝ, E5) : E5 → Type _)
  have : ContMDiffVectorBundle ∞ E5 PB 𝓘(ℝ, En n) := ContMDiffVectorBundle.pullback E5 _ _ _
  let fr : Fin 5 → Π z : E5, TangentSpace 𝓘(ℝ, E5) z := fun i z ↦ eT z i
  have hfrN (i) : MDiffAt (T% (fr i)) (ι x) := mdiff_const_tan (eB i) (ι x)
  have hfrM (i) : PullbackMDiffAt hι (fun y ↦ fr i (ι y)) x :=
    (mdifferentiableAt_section (IB := 𝓘(ℝ, En n)) (F := E5) (E := PB)
      (s := fun y ↦ fr i (ι y))).mpr (((mdifferentiableAt_section (IB := 𝓘(ℝ, E5)) (F := E5)
        (s := fr i)).mp (hfrN i)).comp x (hι.mdifferentiableAt x))
  have hc (i) : MDifferentiableAt 𝓘(ℝ, En n) 𝓘(ℝ, ℝ) (fun y ↦ fderiv ℝ ι y v₀ i) x :=
    ((pB i).differentiableAt.comp x hd).mdifferentiableAt
  have heq : (fun y ↦ mf ι y ((tc y).symm v₀)) = fun y ↦ ∑ i ∈ Finset.univ,
      fderiv ℝ ι y v₀ i • fr i (ι y) := funext fun y ↦ (tc (ι y)).injective (by
    rw [cast_mfderiv_of_hasFDerivAt (mdifferentiableAt_iff_differentiableAt.mp
      (hι.mdifferentiableAt y)).hasFDerivAt, ContinuousLinearEquiv.apply_symm_apply, map_sum]
    simp only [fr, map_smul, cast_eT]; exact e5_sum_repr _)
  rw [sff_eq_normalProj_of_section hι (V := fun y ↦ (tc y).symm v₀) (mdiff_const_tan v₀ x) u,
    heq, ambientCov_sum hι (s := fun i y ↦ fderiv ℝ ι y v₀ i • fr i (ι y))
      (fun i _ ↦ (hc i).smul_section (I := 𝓘(ℝ, En n)) (F := E5) (E := PB) (hfrM i))]
  congr 1; apply (tc (ι x)).injective
  rw [sum_apply, map_sum, ContinuousLinearEquiv.apply_symm_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (e5_sum_repr _).symm
  have hlc : lpCosymplectic5.metric.leviCivitaConnection (fr i) (ι x) (mf ι x u) = 0 :=
    (tc (ι x)).injective <| by
      rw [map_zero, lp5_metric, minkowski5_cov_eq_fderiv (hfrN i)]
      change fderiv ℝ (fun _ : E5 ↦ eB i) (ι x) _ = 0; rw [fderiv_const_apply, zero_apply]
  rw [ambientCov_smul_section hι (hc i) (hfrM i), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ambientCov_comp_apply hι (hfrN i) u, hlc, smul_zero,
    zero_add, map_smul, cast_eT, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  congr 1; exact ((pB i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv ▸ rfl
private lemma sff_eq_zero_of_const_fderiv {n : ℕ}
    {g_M : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, En n)) (M := En n)} {ι : En n → E5}
    (hι : IsPseudoRiemannianImmersion g_M lpCosymplectic5.metric ι) {x v₀ : En n} {c : E5}
    (heq : ∀ y, fderiv ℝ ι y v₀ = c) (u : Ts x) :
    sff g_M lpCosymplectic5.metric ι hι x u ((tc x).symm v₀) = 0 := by
  have hfun : (fun y ↦ fderiv ℝ ι y v₀) = fun _ ↦ c := funext heq
  rw [sff_minkowski5_eq_normalProj_fderiv hι (by rw [hfun]; exact differentiableAt_const _) u,
    hfun, fderiv_const_apply, zero_apply, map_zero, map_zero]
private lemma m5_sff_of_eq {n : ℕ}
    {g_M : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, En n)) (M := En n)} {ι : En n → E5}
    (hι : IsPseudoRiemannianImmersion g_M lpCosymplectic5.metric ι) {x v₀ : En n}
    {g : En n → E5} {g' : En n →L[ℝ] E5} (heq : ∀ y, fderiv ℝ ι y v₀ = g y)
    (hg : HasFDerivAt g g' x) (u : Ts x) {Nvec : Ts (ι x)}
    (hn : Nvec ∈ normalSpace (I_M := 𝓘(ℝ, En n)) lpCosymplectic5.metric ι x) :
    lpCosymplectic5.metric (ι x) (sff g_M lpCosymplectic5.metric ι hι x u ((tc x).symm v₀))
      Nvec = lpCosymplectic5.metric (ι x) ((tc (ι x)).symm (g' (tc x u))) Nvec := by
  have hd := hg.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  rw [sff_minkowski5_eq_normalProj_fderiv hι hd.differentiableAt u, hd.fderiv]
  let w0 : Ts (ι x) := (tc (ι x)).symm (g' (tc x u))
  obtain ⟨w, hw⟩ := tangentProj_mem_range (g_M := g_M) (g_N := lpCosymplectic5.metric) (f := ι)
    x w0
  have hs := congrArg (fun a ↦ lpCosymplectic5.metric (ι x) a Nvec)
    (tangentProj_add_normalProj (g_M := g_M) (g_N := lpCosymplectic5.metric) (f := ι) x w0)
  rw [map_add, add_apply, show lpCosymplectic5.metric (ι x) (tangentProj g_M
    lpCosymplectic5.metric ι x w0) Nvec = 0 from hw ▸ (mem_normalSpace_iff _ _ _ _).mp hn w,
    zero_add] at hs; exact hs

end Flat5

/-! ### 1a. Section 1 `(1.5)` Refutation (`main.tex:57`) -/

section Eq15

/-- **Refutation of `(1.5)` for smooth vector fields** (`main.tex:57`): a Lorentzian almost
paracontact metric manifold need not satisfy `2 g(φ X, Y) = (∇_X η)(Y) + (∇_Y η)(X)` for
smooth vector fields `X, Y`, witnessed on `(E5, lpCosymplectic5)` with `X = Y = e₁`. -/
theorem not_satisfies_eq_1_5_smooth :
    ¬ ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      [ParacompactSpace M] (S : LorentzianAlmostParacontactMetricStructure I M)
      (X Y : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      2 * S.metric x (S.φ x (X x)) (Y x) =
        S.covDerivEta Y x (X x) + S.covDerivEta X x (Y x) := by
  intro H
  let X : Π y : E5, TangentSpace 𝓘(ℝ, E5) y := fun y ↦ eT y 1
  have hX : CMDiff ∞ (T% X) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hEq := H lpCosymplectic5 X X hX hX 0
  have hX_at : MDiffAt (T% X) (0 : E5) := (hX 0).mdifferentiableAt (by simp)
  have hφ1 : lpCosymplectic5.φ (0 : E5) (X 0) = X 0 :=
    (tc (0 : E5)).injective (by
      rw [lp5_φ]; ext i; fin_cases i <;> simp [X, lp5PhiCLM_at, cast_eT, eB_apply])
  rw [isLPCosymplectic_lpCosymplectic5.covDerivEta_eq_zero hX_at, add_zero, hφ1, lp5_metric,
    minkowski5Metric_apply] at hEq
  simp only [X, cast_eT, eB_apply] at hEq
  norm_num at hEq

/-- **Refutation of `(1.5)`** (`main.tex:57`): a Lorentzian almost paracontact metric manifold
need not satisfy `2 g(φ X, Y) = (∇_X η)(Y) + (∇_Y η)(X)` (`MDiffAt` sections `X, Y`),
witnessed on `(E5, lpCosymplectic5)` with `X = Y = e₁`. -/
theorem not_satisfies_eq_1_5 :
    ¬ ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      [ParacompactSpace M] (S : LorentzianAlmostParacontactMetricStructure I M)
      (X Y : Π y : M, TangentSpace I y) (x : M),
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      2 * S.metric x (S.φ x (X x)) (Y x) =
        S.covDerivEta Y x (X x) + S.covDerivEta X x (Y x) :=
  fun H ↦ not_satisfies_eq_1_5_smooth fun S X Y hX hY x ↦
    H S X Y x ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))

end Eq15

/-! ### 2. Constant-Distribution and Nondegenerate-Metric Helpers -/

section Helpers

private lemma diagNondegenerate {n : ℕ} (ι : En n → E5) (a : En n → Fin n → ℝ)
    (ha : ∀ x i, a x i ≠ 0) (hpb : ∀ (x : En n) (u v : Ts x),
      pullbackBilin 𝓘(ℝ, En n) minkowski5Metric ι x u v = ∑ i, a x i * (tc x u i * tc x v i))
    (x : En n) :
    (pullbackBilin 𝓘(ℝ, En n) minkowski5Metric ι x).toBilinForm.Nondegenerate := by
  have h1 (u : Ts x) (hu : ∀ v, pullbackBilin 𝓘(ℝ, En n) minkowski5Metric ι x u v = 0) :
      u = 0 :=
    (tc x).injective (by
      rw [map_zero]; ext i; have hi := hu (eT x i)
      rw [hpb, Finset.sum_eq_single i (fun j _ hj ↦ by simp [cast_eT, eB_apply, hj]) (fun h ↦
        absurd (Finset.mem_univ i) h)] at hi
      simpa [cast_eT, eB_apply, ha x i] using hi)
  exact ⟨h1, fun v hv ↦ h1 v fun u ↦
    ((pullbackBilin_isSymm minkowski5Metric ι x).eq v u).trans (hv u)⟩
private def coordSub0 {n : ℕ} (S : Set (Fin n)) : Submodule ℝ (En n) where
  carrier := {w | ∀ i, i ∉ S → w i = 0}; zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]
private lemma isCompl_coordSub0 {n : ℕ} (S : Set (Fin n)) :
    IsCompl (coordSub0 S) (coordSub0 Sᶜ) := by
  classical
  refine isCompl_iff.mpr ⟨(Submodule.disjoint_def).2 fun w h1 h2 ↦ by
      ext i; by_cases hi : i ∈ S <;> [exact h2 i (by simp [hi]); exact h1 i hi],
    (Submodule.codisjoint_iff_exists_add_eq).2 fun w ↦ ⟨WithLp.toLp 2 (fun i ↦ if i ∈ S then w i
      else 0), WithLp.toLp 2 (fun i ↦ if i ∈ S then 0 else w i), fun i hi ↦ by simp [hi],
      fun i hi ↦ by simp only [Set.mem_compl_iff, not_not] at hi; simp [hi],
      by ext i; by_cases hi : i ∈ S <;> simp [hi]⟩⟩
private def coordSub {n : ℕ} (x : En n) (S : Set (Fin n)) : Submodule ℝ (Ts x) where
  carrier := {w | ∀ i, i ∉ S → tc x w i = 0}; zero_mem' _ _ := by simp
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]
private lemma mem_coordSub {n : ℕ} {x : En n} {S : Set (Fin n)} {w : Ts x} :
    w ∈ coordSub x S ↔ ∀ i, i ∉ S → tc x w i = 0 := Iff.rfl
private lemma eT_mem_coordSub {n : ℕ} (x : En n) {S : Set (Fin n)} {i : Fin n} (hi : i ∈ S) :
    eT x i ∈ coordSub x S := fun j hj ↦ by
  rw [cast_eT, eB_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hj
private lemma eq_coord_smul {n : ℕ} {x : En n} {k : Fin n} {v : Ts x}
    (hv : v ∈ coordSub x {k}) : v = tc x v k • (tc x).symm (eB k) := (tc x).injective (by
  ext i; by_cases hi : i = k <;> simp [hi, eB_apply, mem_coordSub.mp hv i])
private lemma isCompl_coordSub {n : ℕ} (x : En n) (S : Set (Fin n)) :
    IsCompl (coordSub x S) (coordSub x Sᶜ) := by
  have h := isCompl_coordSub0 S; rw [isCompl_iff] at h ⊢
  refine ⟨(Submodule.disjoint_def).2 fun w h1 h2 ↦ (tc x).injective
      ((Submodule.disjoint_def).1 h.1 _ h1 h2 |>.trans (map_zero _).symm),
    (Submodule.codisjoint_iff_exists_add_eq).2 fun w ↦ by
      obtain ⟨u, v, hu, hv, huv⟩ := (Submodule.codisjoint_iff_exists_add_eq).1 h.2 (tc x w)
      exact ⟨(tc x).symm u, (tc x).symm v, fun i hi ↦ by simpa using hu i hi,
        fun i hi ↦ by simpa using hv i hi, (tc x).injective (by simp [huv])⟩⟩
private lemma contMDiff_projH_coordSub (n : ℕ) {S T : Set (Fin n)}
    (h : ∀ x : En n, IsCompl (coordSub x S) (coordSub x T)) (h₀ : IsCompl (coordSub0 S)
      (coordSub0 T)) : ContMDiff 𝓘(ℝ, En n) (𝓘(ℝ, En n).prod 𝓘(ℝ, En n →L[ℝ] En n)) ∞
      (fun x ↦ TotalSpace.mk' (En n →L[ℝ] En n) (E := fun y ↦ Ts y →L[ℝ] Ts y) x
        (clmProjOfIsCompl (h x))) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
  have hcast (x : En n) (u) :
      tc x (clmProjOfIsCompl (h x) u) = clmProjOfIsCompl h₀ (tc x u) := by
    let u₁ := (tc x).symm (clmProjOfIsCompl h₀ (tc x u))
    have huc : tc x u₁ = clmProjOfIsCompl h₀ (tc x u) := (tc x).apply_symm_apply _
    rw [show clmProjOfIsCompl (h x) u = u₁ from by
      rw [show u = u₁ + (u - u₁) from (add_sub_cancel u₁ u).symm, map_add,
        clmProjOfIsCompl_of_left _ (fun i hi ↦ huc ▸ clmProjOfIsCompl_mem h₀ (tc x u) i hi),
        clmProjOfIsCompl_of_right _ (fun i hi ↦ by
          have hp := Submodule.projection_apply_mem h₀.symm (tc x u)
          rw [eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self h₀ (tc x u))] at hp
          rw [map_sub, huc]; exact hp i hi), add_zero], huc]
  refine ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ((clmProjOfIsCompl h₀).contDiff.comp
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hs))).congr fun x ↦ congrArg
      (TotalSpace.mk' (En n) (E := TangentSpace 𝓘(ℝ, En n)) x) ((tc x).injective
        ((hcast x (s x)).trans ((tc x).apply_symm_apply _).symm))
private lemma coordSub_ne_bot {n : ℕ} (x : En n) {S : Set (Fin n)} (i : Fin n) (hi : i ∈ S) :
    coordSub x S ≠ ⊥ := fun hbot ↦ by
  have h0 := congrArg (fun w : Ts x ↦ tc x w i)
    ((Submodule.mem_bot ℝ).mp (hbot ▸ eT_mem_coordSub x hi))
  rw [cast_eT, map_zero, PiLp.zero_apply, eB_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
  exact one_ne_zero h0
private lemma isInvolutive_coordSub (n : ℕ) (S : Set (Fin n)) :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, En n) (fun x ↦ coordSub x S) :=
  TauCeti.isInvolutiveDistribution_const (𝕜 := ℝ) (E := En n)
    (coordSub0 S).isClosed_of_finiteDimensional
private lemma ξ_mem_range_of_eT0 {n : ℕ} [NeZero n] {ι : En n → E5} (x : En n)
    (h0 : tc (ι x) (mf ι x (eT x 0)) = eB 0) :
    lpCosymplectic5.ξ (ι x) ∈ LinearMap.range (mf ι x).toLinearMap :=
  ⟨eT x 0, (tc (ι x)).injective (by dsimp only [ContinuousLinearMap.coe_coe]; rw [lp5_ξ, h0])⟩
private lemma cr_ξ_tan_eq_eT0 {n : ℕ} [NeZero n]
    {g_M : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, En n)) (M := En n)} {ι : En n → E5}
    (C : LorentzianCRSubmanifold lpCosymplectic5 g_M ι) (x : En n)
    (h0 : tc (ι x) (mf ι x (eT x 0)) = eB 0) : C.ξ_tan x = eT x 0 :=
  C.isImmersion.mfderiv_injective x ((tc (ι x)).injective (by rw [C.mfderiv_ξ_tan, lp5_ξ, h0]))

end Helpers

/-! ### 3. Counterexample 1: Refutation of Theorem 2.2.1 (`L469`) -/

section Counterexample1

private def crEx1CLM : E3 →L[ℝ] E5 := (pB 0).smulRight (eB 0) +
  ((1 / Real.sqrt 2) • pB 1).smulRight (eB 1 + eB 2) +
  ((1 / Real.sqrt 2) • pB 2).smulRight (eB 3 + eB 4)

/-- `3`-dimensional isometric immersion `(t, u, v) ↦ (t, u/√2, u/√2, v/√2, v/√2)`. -/
def crEx1Map : E3 → E5 := crEx1CLM

private lemma crEx1Map_contMDiff : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E5) ∞ crEx1Map :=
  (contMDiff_iff_contDiff (n := ∞)).2 crEx1CLM.contDiff
private lemma crEx1CLM_at (u : E3) (j : Fin 5) : crEx1CLM u j =
    if j = 0 then u 0 else if j = 1 ∨ j = 2 then u 1 / Real.sqrt 2 else u 2 / Real.sqrt 2 := by
  fin_cases j <;> simp [crEx1CLM, pB, eB_apply] <;> ring
private lemma mfderiv_crEx1Map (x : E3) (u : Ts x) :
    tc (crEx1Map x) (mf crEx1Map x u) = crEx1CLM (tc x u) :=
  cast_mfderiv_of_hasFDerivAt (crEx1CLM.hasFDerivAt (x := x)) u
private lemma crEx1_e0 (x : E3) : tc (crEx1Map x) (mf crEx1Map x (eT x 0)) = eB 0 := by
  rw [mfderiv_crEx1Map, cast_eT]; ext i; fin_cases i <;> simp [crEx1CLM_at, eB_apply]
private lemma crEx1_pullback_apply (x : E3) (u v : Ts x) :
    pullbackBilin 𝓘(ℝ, E3) minkowski5Metric crEx1Map x u v =
      -(tc x u 0 * tc x v 0) + tc x u 1 * tc x v 1 + tc x u 2 * tc x v 2 := by
  rw [pullbackBilin_apply, minkowski5Metric_apply,
    mfderiv_crEx1Map, mfderiv_crEx1Map]; simp only [crEx1CLM_at]; norm_num
  simp only [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
private lemma crEx1_nondegenerate :
    ∀ x : E3, (pullbackBilin 𝓘(ℝ, E3) minkowski5Metric crEx1Map x).toBilinForm.Nondegenerate :=
  diagNondegenerate crEx1Map (fun _ ↦ ![-1, 1, 1]) (fun _ i ↦ by fin_cases i <;> norm_num)
    fun x u v ↦ by rw [crEx1_pullback_apply]; simp [Fin.sum_univ_three]

/-- Induced 3D Minkowski metric on `crEx1Map`. -/
def crEx1Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E3)) (M := E3) :=
  pullback 𝓘(ℝ, E3) minkowski5Metric crEx1Map crEx1Map_contMDiff crEx1_nondegenerate

/-- CR-submanifold `crEx1` (`(t, u, v) ↦ (t, u/√2, u/√2, v/√2, v/√2)`) with
`D = span{∂_t}` and `D^⊥ = span{∂_u, ∂_v}` inside `(E5, lpCosymplectic5)`. -/
def crEx1 : LorentzianCRSubmanifold lpCosymplectic5 crEx1Metric crEx1Map where
  isImmersion := isPseudoRiemannianImmersion_pullback minkowski5Metric crEx1Map
    crEx1Map_contMDiff crEx1_nondegenerate
  ξ_mem_range x := ξ_mem_range_of_eT0 x (crEx1_e0 x)
  horiz x := coordSub x {0}; vert x := coordSub x {0}ᶜ; isCompl x := isCompl_coordSub x {0}
  orthogonal x u v hu hv := (crEx1_pullback_apply x u v).trans <| by
    rw [mem_coordSub.mp hu 1 (by simp), mem_coordSub.mp hu 2 (by simp),
      mem_coordSub.mp hv 0 (by simp)]; ring
  contMDiff_projH := contMDiff_projH_coordSub 3 (fun x ↦ isCompl_coordSub x {0})
    (isCompl_coordSub0 {0})
  φ_horiz x u hu := ⟨0, Submodule.zero_mem _, (tc (crEx1Map x)).injective (by
    rw [mfderiv_crEx1Map, map_zero, map_zero, lp5_φ, mfderiv_crEx1Map]; ext i; fin_cases i <;>
      simp [lp5PhiCLM_at, crEx1CLM_at, mem_coordSub.mp hu 1 (by simp),
        mem_coordSub.mp hu 2 (by simp)])⟩
  φ_vert x _ _ := (mem_normalSpace_iff _ _ _ _).2 fun v ↦ by
    rw [lp5_metric, minkowski5Metric_apply, mfderiv_crEx1Map, lp5_φ, mfderiv_crEx1Map]
    simp [lp5PhiCLM_at, crEx1CLM_at]

theorem crEx1_isTotallyGeodesic : IsTotallyGeodesic crEx1.isImmersion := fun x u v ↦
  (tc x).symm_apply_apply v ▸ sff_eq_zero_of_const_fderiv crEx1.isImmersion
    (fun y ↦ by change fderiv ℝ crEx1CLM y (tc x v) = crEx1CLM (tc x v); rw [crEx1CLM.fderiv]) u

theorem crEx1_finrank_vert (x : E3) : Module.finrank ℝ (crEx1.vert x) = 2 := by
  have hli : LinearIndependent ℝ ![eT x 1, eT x 2] :=
    Fintype.linearIndependent_iff.2 fun g hg i ↦ by
      have h1 := congrArg (fun w ↦ tc x w 1) hg; have h2 := congrArg (fun w ↦ tc x w 2) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        cast_eT, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_zero, PiLp.zero_apply,
        eB_apply] at h1 h2; norm_num at h1 h2; fin_cases i <;> [exact h1; exact h2]
  have hsp : crEx1.vert x = Submodule.span ℝ (Set.range ![eT x 1, eT x 2]) := le_antisymm
    (fun w hw ↦ by
      rw [show w = tc x w 1 • eT x 1 + tc x w 2 • eT x 2 from (tc x).injective <| by
        ext i; fin_cases i <;> simp [cast_eT, eB_apply, mem_coordSub.mp hw 0 (by simp)]]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩ j hj; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hj
      subst hj; fin_cases i <;> simp [cast_eT, eB_apply])
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Refutation of Theorem 2.2.1** (`L469`): `crEx1` is a totally geodesic (hence totally
umbilical) proper CR-submanifold of `(E5, lpCosymplectic5)` with `dim D^⊥ = 2 ≠ 1`. -/
theorem thm_2_2_1_false :
    ¬ ∀ {E_N H_N N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
      [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
      [ChartedSpace H_N N] [IsManifold I_N ∞ N] [Nonempty N] [T2Space N] [ConnectedSpace N]
      {E_M H_M M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
      [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
      [ChartedSpace H_M M] [IsManifold I_M ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      {S : LorentzianAlmostParacontactMetricStructure I_N N}
      {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
      (C : LorentzianCRSubmanifold S g_M ι), S.IsLPCosymplectic → (∀ x : M, C.horiz x ≠ ⊥) →
      (∀ x : M, C.vert x ≠ ⊥) → IsTotallyUmbilical C.isImmersion →
      ∀ x : M, Module.finrank ℝ (C.vert x) = 1 := fun H ↦ by
  have hdim := H crEx1 isLPCosymplectic_lpCosymplectic5 (fun x ↦ coordSub_ne_bot x 0 (by simp))
    (fun x ↦ coordSub_ne_bot x 1 (by simp)) (crEx1_isTotallyGeodesic.isTotallyUmbilical _) 0
  rw [crEx1_finrank_vert] at hdim; norm_num at hdim

end Counterexample1

/-! ### 4. Counterexample 2: Refutation of Proposition 2.2.3 Part 2 Literal (`L540`) -/

section Counterexample2

/-- `3`-dimensional isometric immersion `(t, r, θ) ↦ (t, r, sin θ, θ, cos θ)`. -/
def crEx2Map : E3 → E5 := fun x ↦
  x 0 • eB 0 + x 1 • eB 1 + Real.sin (x 2) • eB 2 + x 2 • eB 3 + Real.cos (x 2) • eB 4

private lemma crEx2Map_contMDiff : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E5) ∞ crEx2Map :=
  (contMDiff_iff_contDiff (n := ∞)).2 (by
    have hp (i : Fin 3) := (pB (n := 3) i).contDiff (n := ∞)
    exact (((((hp 0).smul contDiff_const).add ((hp 1).smul contDiff_const)).add
      ((Real.contDiff_sin.comp (hp 2)).smul contDiff_const)).add ((hp 2).smul contDiff_const)).add
      ((Real.contDiff_cos.comp (hp 2)).smul contDiff_const))
private def crEx2FDeriv (x : E3) : E3 →L[ℝ] E5 := (pB 0).smulRight (eB 0) +
  (pB 1).smulRight (eB 1) + (Real.cos (x 2) • pB 2).smulRight (eB 2) +
  (pB 2).smulRight (eB 3) + ((-Real.sin (x 2)) • pB 2).smulRight (eB 4)
private lemma hasFDerivAt_crEx2Map (x : E3) : HasFDerivAt crEx2Map (crEx2FDeriv x) x := by
  have hd (i : Fin 3) := (pB (n := 3) i).hasFDerivAt (x := x)
  refine ((((((hd 0).smul_const (eB (n := 5) 0)).add ((hd 1).smul_const (eB (n := 5) 1))).add
    (((Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x (hd 2)).smul_const (eB (n := 5) 2))).add
    ((hd 2).smul_const (eB (n := 5) 3))).add (((Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x
      (hd 2)).smul_const (eB (n := 5) 4))).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [crEx2FDeriv, pB, eB_apply]
private lemma mfderiv_crEx2Map (x : E3) (u : Ts x) :
    tc (crEx2Map x) (mf crEx2Map x u) = crEx2FDeriv x (tc x u) :=
  cast_mfderiv_of_hasFDerivAt (hasFDerivAt_crEx2Map x) u
private lemma crEx2FDeriv_at (x u : E3) (j : Fin 5) : crEx2FDeriv x u j =
    if j = 0 then u 0 else if j = 1 then u 1 else if j = 2 then Real.cos (x 2) * u 2 else
      if j = 3 then u 2 else -Real.sin (x 2) * u 2 := by
  fin_cases j <;> simp [crEx2FDeriv, pB, eB_apply]
private lemma crEx2_e0 (x : E3) : tc (crEx2Map x) (mf crEx2Map x (eT x 0)) = eB 0 := by
  rw [mfderiv_crEx2Map, cast_eT]; ext i; fin_cases i <;> simp [crEx2FDeriv_at, eB_apply]
private lemma crEx2_pullback_apply (x : E3) (u v : Ts x) :
    pullbackBilin 𝓘(ℝ, E3) minkowski5Metric crEx2Map x u v =
      -(tc x u 0 * tc x v 0) + tc x u 1 * tc x v 1 + 2 * (tc x u 2 * tc x v 2) := by
  rw [pullbackBilin_apply, minkowski5Metric_apply,
    mfderiv_crEx2Map, mfderiv_crEx2Map]; simp only [crEx2FDeriv_at]; norm_num
  linear_combination (tc x u 2 * tc x v 2) * Real.cos_sq_add_sin_sq (x 2)
private lemma crEx2_nondegenerate :
    ∀ x : E3, (pullbackBilin 𝓘(ℝ, E3) minkowski5Metric crEx2Map x).toBilinForm.Nondegenerate :=
  diagNondegenerate crEx2Map (fun _ ↦ ![-1, 1, 2]) (fun _ i ↦ by fin_cases i <;> norm_num)
    fun x u v ↦ by rw [crEx2_pullback_apply]; simp [Fin.sum_univ_three]

/-- Induced flat metric `-dt² + dr² + 2 dθ²` on `crEx2Map`. -/
def crEx2Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E3)) (M := E3) :=
  pullback 𝓘(ℝ, E3) minkowski5Metric crEx2Map crEx2Map_contMDiff crEx2_nondegenerate

/-- CR-submanifold `crEx2` (`(t, r, θ) ↦ (t, r, sin θ, θ, cos θ)`) with `D = span{∂_r} ≠ ⊥`,
`D^⊥ = span{∂_t, ∂_θ}` (`ξ`-vertical), inside `(E5, lpCosymplectic5)`. -/
def crEx2 : LorentzianCRSubmanifold lpCosymplectic5 crEx2Metric crEx2Map where
  isImmersion := isPseudoRiemannianImmersion_pullback minkowski5Metric crEx2Map
    crEx2Map_contMDiff crEx2_nondegenerate
  ξ_mem_range x := ξ_mem_range_of_eT0 x (crEx2_e0 x)
  horiz x := coordSub x {1}; vert x := coordSub x {1}ᶜ; isCompl x := isCompl_coordSub x {1}
  orthogonal x u v hu hv := (crEx2_pullback_apply x u v).trans <| by
    rw [mem_coordSub.mp hu 0 (by simp), mem_coordSub.mp hu 2 (by simp),
      mem_coordSub.mp hv 1 (by simp)]; ring
  contMDiff_projH := contMDiff_projH_coordSub 3 (fun x ↦ isCompl_coordSub x {1})
    (isCompl_coordSub0 {1})
  φ_horiz x u hu := ⟨u, hu, (tc (crEx2Map x)).injective (by
    rw [mfderiv_crEx2Map, lp5_φ, mfderiv_crEx2Map]; ext i; fin_cases i <;>
      simp [lp5PhiCLM_at, crEx2FDeriv_at, mem_coordSub.mp hu 0 (by simp),
        mem_coordSub.mp hu 2 (by simp)])⟩
  φ_vert x u hu := (mem_normalSpace_iff _ _ _ _).2 fun v ↦ by
    rw [lp5_metric, minkowski5Metric_apply, mfderiv_crEx2Map, lp5_φ, mfderiv_crEx2Map]
    simp only [lp5PhiCLM_at, crEx2FDeriv_at, mem_coordSub.mp hu 1 (by simp)]; norm_num
    linear_combination -(tc x v 2 * tc x u 2) * Real.cos_sq_add_sin_sq (x 2)

theorem crEx2_isXiVertical : crEx2.IsXiVertical := fun x ↦ by
  rw [cr_ξ_tan_eq_eT0 crEx2 x (crEx2_e0 x)]; exact eT_mem_coordSub x (S := {1}ᶜ) (i := 0) (by simp)

theorem crEx2_horiz_totallyGeodesic :
    IsDistribTotallyGeodesic crEx2.isImmersion crEx2.horiz := fun x u v _ hv ↦ by
  rw [← sffBilin_apply, eq_coord_smul (k := 1) hv, map_smul, sffBilin_apply]
  exact smul_eq_zero_of_right _ (sff_eq_zero_of_const_fderiv crEx2.isImmersion (c := eB 1)
    (fun y ↦ by
      rw [(hasFDerivAt_crEx2Map y).fderiv]; ext i; fin_cases i <;>
        simp [crEx2FDeriv_at, eB_apply]) u)

theorem crEx2_sff_e2_e2_ne_zero :
    sff crEx2Metric lpCosymplectic5.metric crEx2Map crEx2.isImmersion 0
      ((tangentSpaceCastModel 𝓘(ℝ, E3) 0).symm (EuclideanSpace.single 2 1))
      ((tangentSpaceCastModel 𝓘(ℝ, E3) 0).symm (EuclideanSpace.single 2 1)) ≠ 0 := by
  have h2 := (pB (n := 3) 2).hasFDerivAt (x := (0 : E3))
  have hd := (((Real.hasDerivAt_cos ((0 : E3) 2)).comp_hasFDerivAt 0 h2).smul_const
    (eB (n := 5) 2) |>.add (hasFDerivAt_const (eB (n := 5) 3) 0)).add (((Real.hasDerivAt_sin
      ((0 : E3) 2)).neg.comp_hasFDerivAt 0 h2).smul_const (eB (n := 5) 4))
  have hnorm : -(eT (crEx2Map 0) 4) ∈ normalSpace (I_M := 𝓘(ℝ, E3)) lpCosymplectic5.metric
      crEx2Map 0 := (mem_normalSpace_iff _ _ _ _).2 fun v ↦ by rw [lp5_metric,
    minkowski5Metric_apply, mfderiv_crEx2Map, map_neg, cast_eT]; simp [crEx2FDeriv_at, eB_apply]
  intro h0; have hm := congrArg (lpCosymplectic5.metric (crEx2Map 0) · (-(eT (crEx2Map 0) 4))) h0
  rw [m5_sff_of_eq crEx2.isImmersion (fun y ↦ by
        rw [(hasFDerivAt_crEx2Map y).fderiv]; ext i; fin_cases i <;>
          simp [crEx2FDeriv_at, eB_apply, pB]) hd _ hnorm, lp5_metric, minkowski5Metric_apply,
    map_zero, zero_apply, ContinuousLinearEquiv.apply_symm_apply, map_neg, cast_eT] at hm
  simp [pB, eB_apply] at hm

/-- **Refutation of Proposition 2.2.3 (Part 2, literal)** (`L540`): `crEx2` is a proper (`D ≠ ⊥`,
`D^⊥ ≠ ⊥`), `D`-umbilic, `ξ`-vertical CR-submanifold that is not `D^⊥`-totally geodesic. -/
theorem prop_2_2_3_part2_literal_false :
    ¬ ∀ {E_N H_N N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
      [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
      [ChartedSpace H_N N] [IsManifold I_N ∞ N] [Nonempty N] [T2Space N] [ConnectedSpace N]
      {E_M H_M M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
      [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
      [ChartedSpace H_M M] [IsManifold I_M ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      {S : LorentzianAlmostParacontactMetricStructure I_N N}
      {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
      (C : LorentzianCRSubmanifold S g_M ι), S.IsLPCosymplectic → (∀ x : M, C.horiz x ≠ ⊥) →
      (∀ x : M, C.vert x ≠ ⊥) → IsDistribUmbilic C.isImmersion C.horiz → C.IsXiVertical →
      IsDistribTotallyGeodesic C.isImmersion C.vert := fun H ↦
  crEx2_sff_e2_e2_ne_zero (H crEx2 isLPCosymplectic_lpCosymplectic5
    (fun x ↦ coordSub_ne_bot x 1 (by simp)) (fun x ↦ coordSub_ne_bot x 0 (by simp)) (fun x ↦
      ⟨0, (normalSpace (I_M := 𝓘(ℝ, E3)) lpCosymplectic5.metric crEx2Map x).zero_mem, fun _ hv ↦
        by rw [crEx2_horiz_totallyGeodesic x ‹_› hv, smul_zero]⟩) crEx2_isXiVertical 0
    (eT_mem_coordSub 0 (i := 2) (by simp)) (eT_mem_coordSub 0 (i := 2) (by simp)))

end Counterexample2

/-! ### 5. Counterexample 3: Refutation of Theorem 2.2.3 (`L548`) -/

section Counterexample3

/-- `4`-dimensional isometric immersion
`(t, u, θ, ψ) ↦ (t, e^u cos θ, e^u cos ψ, e^u sin θ, e^u sin ψ)`. -/
def crEx3Map : E4 → E5 := fun x ↦
  x 0 • eB 0 + (Real.exp (x 1) * Real.cos (x 2)) • eB 1 +
    (Real.exp (x 1) * Real.cos (x 3)) • eB 2 + (Real.exp (x 1) * Real.sin (x 2)) • eB 3 +
    (Real.exp (x 1) * Real.sin (x 3)) • eB 4

private lemma crEx3Map_contMDiff : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E5) ∞ crEx3Map :=
  (contMDiff_iff_contDiff (n := ∞)).2 <| by
    have h1 := Real.contDiff_exp.comp ((pB (n := 4) 1).contDiff (n := ∞))
    have hc (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 4) (j : Fin 5) :=
      (h1.mul (hf.comp (pB (n := 4) i).contDiff)).smul (contDiff_const (c := eB j))
    exact (((((pB (n := 4) 0).contDiff.smul contDiff_const).add (hc _ Real.contDiff_cos 2 1)).add
      (hc _ Real.contDiff_cos 3 2)).add (hc _ Real.contDiff_sin 2 3)).add (hc _ Real.contDiff_sin
        3 4)
private def crEx3FDeriv (x : E4) : E4 →L[ℝ] E5 :=
  let ex := Real.exp (x 1); let c2 := Real.cos (x 2); let s2 := Real.sin (x 2)
  let c3 := Real.cos (x 3); let s3 := Real.sin (x 3)
  (pB 0).smulRight (eB 0) + ((ex * c2) • pB 1 + (-(ex * s2)) • pB 2).smulRight (eB 1) +
    ((ex * c3) • pB 1 + (-(ex * s3)) • pB 3).smulRight (eB 2) + ((ex * s2) • pB 1 +
      (ex * c2) • pB 2).smulRight (eB 3) + ((ex * s3) • pB 1 + (ex * c3) • pB 3).smulRight (eB 4)
private lemma hasFDerivAt_crEx3Map (x : E4) : HasFDerivAt crEx3Map (crEx3FDeriv x) x := by
  have he := (Real.hasDerivAt_exp (x 1)).comp_hasFDerivAt x ((pB (n := 4) 1).hasFDerivAt (x := x))
  have hc {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (i : Fin 4) (j : Fin 5) := (he.mul
    ((hf (x i)).comp_hasFDerivAt x ((pB (n := 4) i).hasFDerivAt (x := x)))).smul_const (eB j)
  refine ((((((pB (n := 4) 0).hasFDerivAt (x := x)).smul_const (eB (n := 5) 0)).add
    (hc Real.hasDerivAt_cos 2 1)).add (hc Real.hasDerivAt_cos 3 2)).add
    (hc Real.hasDerivAt_sin 2 3)).add (hc Real.hasDerivAt_sin 3 4) |>.congr_fderiv ?_
  ext v i; fin_cases i <;> simp [crEx3FDeriv, pB, eB_apply] <;> ring
private lemma mfderiv_crEx3Map (x : E4) (u : Ts x) :
    tc (crEx3Map x) (mf crEx3Map x u) = crEx3FDeriv x (tc x u) :=
  cast_mfderiv_of_hasFDerivAt (hasFDerivAt_crEx3Map x) u
private lemma crEx3FDeriv_at (x u : E4) (j : Fin 5) : crEx3FDeriv x u j = if j = 0 then u 0 else
    if j = 1 then Real.exp (x 1) * (Real.cos (x 2) * u 1 - Real.sin (x 2) * u 2) else
    if j = 2 then Real.exp (x 1) * (Real.cos (x 3) * u 1 - Real.sin (x 3) * u 3) else
    if j = 3 then Real.exp (x 1) * (Real.sin (x 2) * u 1 + Real.cos (x 2) * u 2) else
      Real.exp (x 1) * (Real.sin (x 3) * u 1 + Real.cos (x 3) * u 3) := by
  fin_cases j <;> simp [crEx3FDeriv, pB, eB_apply] <;> ring
private lemma crEx3_e0 (x : E4) : tc (crEx3Map x) (mf crEx3Map x (eT x 0)) = eB 0 := by
  rw [mfderiv_crEx3Map, cast_eT]; ext i; fin_cases i <;> simp [crEx3FDeriv_at, eB_apply]
private lemma crEx3_pullback_apply (x : E4) (u v : Ts x) :
    pullbackBilin 𝓘(ℝ, E4) minkowski5Metric crEx3Map x u v = -(tc x u 0 * tc x v 0) +
      2 * Real.exp (2 * x 1) * (tc x u 1 * tc x v 1) + Real.exp (2 * x 1) *
      (tc x u 2 * tc x v 2) + Real.exp (2 * x 1) * (tc x u 3 * tc x v 3) := by
  rw [pullbackBilin_apply, minkowski5Metric_apply,
    mfderiv_crEx3Map, mfderiv_crEx3Map]; simp only [crEx3FDeriv_at]; norm_num
  rw [show Real.exp (2 * x 1) = Real.exp (x 1) * Real.exp (x 1) by rw [two_mul, Real.exp_add]]
  linear_combination (Real.exp (x 1) ^ 2 * (tc x u 1 * tc x v 1 + tc x u 2 * tc x v 2)) *
    Real.cos_sq_add_sin_sq (x 2) + (Real.exp (x 1) ^ 2 * (tc x u 1 * tc x v 1 +
      tc x u 3 * tc x v 3)) * Real.cos_sq_add_sin_sq (x 3)
private lemma crEx3_nondegenerate :
    ∀ x : E4, (pullbackBilin 𝓘(ℝ, E4) minkowski5Metric crEx3Map x).toBilinForm.Nondegenerate :=
  diagNondegenerate crEx3Map (fun x ↦ ![-1, 2 * Real.exp (2 * x 1), Real.exp (2 * x 1),
      Real.exp (2 * x 1)]) (fun _ i ↦ by fin_cases i <;> simp [Real.exp_ne_zero])
    fun x u v ↦ by rw [crEx3_pullback_apply]; simp [Fin.sum_univ_four]

/-- Induced Lorentzian metric `-dt² + 2 e^{2u} du² + e^{2u}(dθ² + dψ²)` on `crEx3Map`. -/
def crEx3Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := E4) :=
  pullback 𝓘(ℝ, E4) minkowski5Metric crEx3Map crEx3Map_contMDiff crEx3_nondegenerate

/-- CR-submanifold `crEx3` (`(t, u, θ, ψ) ↦ (t, e^u cos θ, e^u cos ψ, e^u sin θ, e^u sin ψ)`)
with `D = span{∂_t, ∂_θ, ∂_ψ}` (`ξ`-horizontal) and `D^⊥ = span{∂_u}`. -/
def crEx3 : LorentzianCRSubmanifold lpCosymplectic5 crEx3Metric crEx3Map where
  isImmersion := isPseudoRiemannianImmersion_pullback minkowski5Metric crEx3Map
    crEx3Map_contMDiff crEx3_nondegenerate
  ξ_mem_range x := ξ_mem_range_of_eT0 x (crEx3_e0 x)
  horiz x := coordSub x {1}ᶜ; vert x := coordSub x {1}; isCompl x := (isCompl_coordSub x {1}).symm
  orthogonal x u v hu hv := (crEx3_pullback_apply x u v).trans <| by
    rw [mem_coordSub.mp hu 1 (by simp), mem_coordSub.mp hv 0 (by simp),
      mem_coordSub.mp hv 2 (by simp), mem_coordSub.mp hv 3 (by simp)]; ring
  contMDiff_projH := contMDiff_projH_coordSub 4 (fun x ↦ (isCompl_coordSub x {1}).symm)
    (isCompl_coordSub0 {1}).symm
  φ_horiz x u hu := ⟨tc x u 2 • eT x 2 - tc x u 3 • eT x 3, fun i hi ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi
      subst hi; simp [map_sub, map_smul, cast_eT, eB_apply], (tc (crEx3Map x)).injective (by
      rw [mfderiv_crEx3Map, lp5_φ, mfderiv_crEx3Map]; ext i; fin_cases i <;> simp [lp5PhiCLM_at,
        crEx3FDeriv_at, mem_coordSub.mp hu 1 (by simp), cast_eT, eB_apply] <;> ring)⟩
  φ_vert x u hu := (mem_normalSpace_iff _ _ _ _).2 fun v ↦ by
    rw [lp5_metric, minkowski5Metric_apply, mfderiv_crEx3Map, lp5_φ, mfderiv_crEx3Map]
    simp only [lp5PhiCLM_at, crEx3FDeriv_at, mem_coordSub.mp hu 2 (by simp),
      mem_coordSub.mp hu 3 (by simp)]; norm_num
    linear_combination (tc x u 1 * tc x v 1 * Real.exp (x 1) ^ 2) *
      (Real.cos_sq_add_sin_sq (x 2) - Real.cos_sq_add_sin_sq (x 3))

theorem crEx3_isXiHorizontal : crEx3.IsXiHorizontal := fun x ↦ by
  rw [cr_ξ_tan_eq_eT0 crEx3 x (crEx3_e0 x)]; exact eT_mem_coordSub x (S := {1}ᶜ) (i := 0) (by simp)

theorem crEx3_isMixedTotallyGeodesic :
    IsMixedTotallyGeodesic crEx3.isImmersion crEx3.horiz crEx3.vert := by
  have hf_e1 (x : E4) : HasFDerivAt (fun y : E4 ↦ fderiv ℝ crEx3Map y (eB 1))
      (crEx3FDeriv x ∘L (ContinuousLinearMap.id ℝ E4 - (pB 0).smulRight (eB 0))) x := by
    rw [show (fun y : E4 ↦ fderiv ℝ crEx3Map y (eB 1)) = fun y ↦ crEx3Map y - y 0 • eB 0 from
      funext fun y ↦ by
        rw [(hasFDerivAt_crEx3Map y).fderiv]; ext i; fin_cases i <;>
          simp [crEx3Map, crEx3FDeriv_at, eB_apply]]
    refine ((hasFDerivAt_crEx3Map x).sub ((pB 0).hasFDerivAt.smul_const (eB 0))).congr_fderiv ?_
    ext u i; fin_cases i <;> simp [crEx3FDeriv_at, pB, eB_apply]
  intro x u v _ hv; rw [← sffBilin_apply, eq_coord_smul (k := 1) hv, map_smul, sffBilin_apply]
  have hmeq : (tc (crEx3Map x)).symm (crEx3FDeriv x (tc x u - ((pB 0).smulRight (eB 0))
      (tc x u))) = mf crEx3Map x (u - tc x u 0 • eT x 0) := (tc (crEx3Map x)).injective (by
    rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_crEx3Map]; congr 1)
  rw [sff_minkowski5_eq_normalProj_fderiv crEx3.isImmersion (hf_e1 x).differentiableAt u,
    (hf_e1 x).fderiv, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    hmeq, normalProj_apply_mfderiv crEx3.isImmersion, smul_zero]

/-- Explicit smooth global normal vector field `N₀(y) = φ(dι₃(y)(e₁))` on `crEx3`. -/
def crEx3N0 (y : E4) : TangentSpace 𝓘(ℝ, E5) (crEx3Map y) :=
  lpCosymplectic5.φ (crEx3Map y) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E5) crEx3Map y
    ((tangentSpaceCastModel 𝓘(ℝ, E4) y).symm (EuclideanSpace.single 1 1)))

theorem crEx3N0_mem_normalSpace (y : E4) :
    crEx3N0 y ∈ normalSpace (I_M := 𝓘(ℝ, E4)) lpCosymplectic5.metric crEx3Map y :=
  crEx3.φ_vert y (eT_mem_coordSub y (S := {1}) (i := 1) (by simp))

private lemma crEx3N0_pullbackMDiff (y : E4) : PullbackMDiffAt crEx3.isImmersion crEx3N0 y :=
  mdifferentiableAt_φ_pullback crEx3 (mdifferentiableAt_mfderiv_pullback crEx3.isImmersion
    (mdiff_const_tan (EuclideanSpace.single 1 1) y))
private lemma crEx3_shapeOp_e2_pair :
    crEx3Metric 0 (crEx3.tanPhi 0 (shapeOp crEx3.isImmersion 0 (crEx3N0 0) (eT 0 2))) (eT 0 2)
      = -1 ∧ lpCosymplectic5.metric (crEx3Map 0) (lpCosymplectic5.φ (crEx3Map 0) (mf crEx3Map 0
        (shapeOp crEx3.isImmersion 0 (crEx3N0 0) (eT 0 2)))) (mf crEx3Map 0 (eT 0 2)) = -1 ∧
    shapeOp crEx3.isImmersion 0 (crEx3.normPhiN 0 (crEx3N0 0)) (eT 0 2) = 0 ∧
    shapeOp crEx3.isImmersion 0 (lpCosymplectic5.φ (crEx3Map 0) (crEx3N0 0)) (eT 0 2) = 0 := by
  have hφe2 : lpCosymplectic5.φ (crEx3Map 0) (mf crEx3Map 0 (eT 0 2)) = mf crEx3Map 0 (eT 0 2) :=
    (tc (crEx3Map 0)).injective (by rw [lp5_φ, mfderiv_crEx3Map]; ext i; fin_cases i <;>
      simp [lp5PhiCLM_at, crEx3FDeriv_at, cast_eT, eB_apply])
  have hN0_coord : crEx3N0 0 = eT (crEx3Map 0) 1 - eT (crEx3Map 0) 2 :=
    (tc (crEx3Map 0)).injective (by rw [crEx3N0, lp5_φ, mfderiv_crEx3Map]; ext i; fin_cases i <;>
      simp [lp5PhiCLM_at, crEx3FDeriv_at, eB_apply, eT])
  have hφN0_tan : lpCosymplectic5.φ (crEx3Map 0) (crEx3N0 0) = mf crEx3Map 0 (eT 0 1) :=
    (tc (crEx3Map 0)).injective (by rw [hN0_coord, lp5_φ, mfderiv_crEx3Map]; ext i; fin_cases i <;>
      simp [lp5PhiCLM_at, crEx3FDeriv_at, cast_eT, eB_apply])
  have hC0 : crEx3.normPhiN 0 (crEx3N0 0) = 0 := by
    have hp := congrArg (normalProj crEx3Metric lpCosymplectic5.metric crEx3Map 0)
      (crEx3.mfderiv_tanPhiN_add_normPhiN 0 (crEx3N0 0))
    rwa [map_add, normalProj_apply_mfderiv crEx3.isImmersion, zero_add,
      normalProj_apply_of_mem_normalSpace crEx3Metric 0 (crEx3.normPhiN_mem_normalSpace 0 _),
      hφN0_tan, normalProj_apply_mfderiv crEx3.isImmersion] at hp
  have p2 := (pB (n := 4) 2).hasFDerivAt (x := (0 : E4))
  have he := (Real.hasDerivAt_exp 0).comp_hasFDerivAt 0 ((pB (n := 4) 1).hasFDerivAt (x := 0))
  have hd_e2 := ((he.mul ((Real.hasDerivAt_sin 0).comp_hasFDerivAt 0 p2)).neg.smul_const
    (eB (n := 5) 1)).add ((he.mul ((Real.hasDerivAt_cos 0).comp_hasFDerivAt 0 p2)).smul_const
      (eB (n := 5) 3))
  have hsff_e2 : lpCosymplectic5.metric (crEx3Map 0) (sff crEx3Metric lpCosymplectic5.metric
      crEx3Map crEx3.isImmersion 0 (eT 0 2) (eT 0 2)) (crEx3N0 0) = -1 := by
    change lpCosymplectic5.metric _ (sff _ _ _ _ 0 (eT 0 2) ((tc 0).symm (eB 2))) _ = -1
    rw [m5_sff_of_eq crEx3.isImmersion (fun y ↦ by
          rw [(hasFDerivAt_crEx3Map y).fderiv]; ext i; fin_cases i <;>
            simp [crEx3FDeriv_at, eB_apply, pB]) hd_e2 (eT 0 2) (crEx3N0_mem_normalSpace 0),
      hN0_coord, lp5_metric, minkowski5Metric_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp [pB, cast_eT, eB_apply]
  have htan_e2 : crEx3.tanPhi 0 (eT 0 2) = eT 0 2 := crEx3.isImmersion.mfderiv_injective 0 (by
    rw [crEx3.mfderiv_tanPhi_of_mem_horiz (eT_mem_coordSub 0 (i := 2) (by simp)), hφe2])
  refine ⟨by rw [crEx3.metric_tanPhi_left, htan_e2, apply_shapeOp_apply, hsff_e2],
    by rw [lpCosymplectic5.metric_φ_left, hφe2, crEx3.isImmersion.apply_mfderiv,
      apply_shapeOp_apply, hsff_e2], by rw [hC0, shapeOp_zero, LinearMap.zero_apply],
    by rw [hφN0_tan, ← shapeOp_normalProj crEx3.isImmersion,
      normalProj_apply_mfderiv crEx3.isImmersion, shapeOp_zero, LinearMap.zero_apply]⟩

/-- **Refutation of Theorem 2.2.3 (projected `C N` / `P_φ` form)** (`L548`): `crEx3` is a proper
(`D ≠ ⊥`, `D^⊥ ≠ ⊥`), `ξ`-horizontal, mixed totally geodesic CR-submanifold with global smooth
normal field `crEx3N0`, yet `A_{C N₀} ∂_θ = 0 ≠ P_φ (A_{N₀} ∂_θ)`. -/
theorem thm_2_2_3_false :
    ¬ ∀ {E_N H_N N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
      [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
      [ChartedSpace H_N N] [IsManifold I_N ∞ N] [Nonempty N] [T2Space N] [ConnectedSpace N]
      {E_M H_M M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
      [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
      [ChartedSpace H_M M] [IsManifold I_M ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      {S : LorentzianAlmostParacontactMetricStructure I_N N}
      {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
      (C : LorentzianCRSubmanifold S g_M ι), S.IsLPCosymplectic → C.IsXiHorizontal →
      (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
      IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert →
      ∀ (x : M) {u : TangentSpace I_M x}, u ∈ C.horiz x →
      ∀ (Nvec : Π y : M, TangentSpace I_N (ι y)),
        (∀ y : M, PullbackMDiffAt C.isImmersion Nvec y) →
        (∀ y : M, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y) →
        shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u =
          C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) := fun H ↦ by
  have ⟨hp1, _, hA_C0, _⟩ := crEx3_shapeOp_e2_pair
  have heq := H crEx3 isLPCosymplectic_lpCosymplectic5 crEx3_isXiHorizontal
    (fun x ↦ coordSub_ne_bot x 0 (by simp)) (fun x ↦ coordSub_ne_bot x 1 (by simp))
    crEx3_isMixedTotallyGeodesic 0 (eT_mem_coordSub 0 (i := 2) (by simp)) crEx3N0
    crEx3N0_pullbackMDiff crEx3N0_mem_normalSpace
  rw [hA_C0] at heq; have hp0 := congrArg (fun a ↦ crEx3Metric 0 a (eT 0 2)) heq
  rw [map_zero, zero_apply, hp1] at hp0; norm_num at hp0

/-- **Refutation of Theorem 2.2.3 (literal `φ N` form)** (`L548`): `dι(A_{φ N₀} ∂_θ) = 0 ≠
φ(dι(A_{N₀} ∂_θ))` on `crEx3`. -/
theorem thm_2_2_3_literal_false :
    ¬ ∀ {E_N H_N N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
      [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
      [ChartedSpace H_N N] [IsManifold I_N ∞ N] [Nonempty N] [T2Space N] [ConnectedSpace N]
      {E_M H_M M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
      [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
      [ChartedSpace H_M M] [IsManifold I_M ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      {S : LorentzianAlmostParacontactMetricStructure I_N N}
      {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
      (C : LorentzianCRSubmanifold S g_M ι), S.IsLPCosymplectic → C.IsXiHorizontal →
      (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
      IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert →
      ∀ (x : M) {u : TangentSpace I_M x}, u ∈ C.horiz x →
      ∀ (Nvec : Π y : M, TangentSpace I_N (ι y)),
        (∀ y : M, PullbackMDiffAt C.isImmersion Nvec y) →
        (∀ y : M, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y) →
        mfderiv I_M I_N ι x (shapeOp C.isImmersion x (S.φ (ι x) (Nvec x)) u) =
          S.φ (ι x) (mfderiv I_M I_N ι x (shapeOp C.isImmersion x (Nvec x) u)) := fun H ↦ by
  have ⟨_, hp2, _, hA_φ0⟩ := crEx3_shapeOp_e2_pair
  have heq := H crEx3 isLPCosymplectic_lpCosymplectic5 crEx3_isXiHorizontal
    (fun x ↦ coordSub_ne_bot x 0 (by simp)) (fun x ↦ coordSub_ne_bot x 1 (by simp))
    crEx3_isMixedTotallyGeodesic 0 (eT_mem_coordSub 0 (i := 2) (by simp)) crEx3N0
    crEx3N0_pullbackMDiff crEx3N0_mem_normalSpace
  rw [hA_φ0, map_zero] at heq; have hp0 := congrArg (fun a ↦ lpCosymplectic5.metric
    (crEx3Map 0) a (mf crEx3Map 0 (eT 0 2))) heq
  rw [map_zero, zero_apply, hp2] at hp0; norm_num at hp0

/-- **Refutation of literal `(1.44)` (`L220`) for Lorentzian CR-submanifolds**: `crEx3` is a
proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`), foliate (`IsInvolutiveDistribution crEx3.horiz`), `ξ`-horizontal
CR-submanifold of `lpCosymplectic5`, yet at `0` with `u = v = ∂_θ ∈ D`,
`h(P_φ u, P_φ v) = h(u, v) ≠ -h(u, v)`. -/
theorem eq_1_44_lorentzian_false :
    ¬ ∀ {E_N H_N N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
      [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N]
      [ChartedSpace H_N N] [IsManifold I_N ∞ N] [Nonempty N] [T2Space N] [ConnectedSpace N]
      {E_M H_M M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
      [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
      [ChartedSpace H_M M] [IsManifold I_M ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      {S : LorentzianAlmostParacontactMetricStructure I_N N}
      {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
      (C : LorentzianCRSubmanifold S g_M ι), S.IsLPCosymplectic →
      TauCeti.IsInvolutiveDistribution I_M C.horiz → C.IsXiHorizontal →
      (∀ x : M, C.horiz x ≠ ⊥) → (∀ x : M, C.vert x ≠ ⊥) →
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
        sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) (C.tanPhi x v) =
          -sff g_M S.metric ι C.isImmersion x u v := fun H ↦ by
  have hfol : TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E4) crEx3.horiz :=
    (rfl : crEx3.horiz = fun x ↦ coordSub x {1}ᶜ) ▸ isInvolutive_coordSub 4 {1}ᶜ
  have hu : eT (0 : E4) 2 ∈ crEx3.horiz 0 := eT_mem_coordSub 0 (i := 2) (by simp)
  have heq := H crEx3 isLPCosymplectic_lpCosymplectic5 hfol crEx3_isXiHorizontal
    (fun x ↦ coordSub_ne_bot x 0 (by simp)) (fun x ↦ coordSub_ne_bot x 1 (by simp)) 0 hu hu
  rw [sff_tanPhi_tanPhi_of_foliate_of_isLPCosymplectic crEx3 isLPCosymplectic_lpCosymplectic5 hfol
    crEx3_isXiHorizontal 0 hu hu] at heq
  have hp0 := congrArg (fun n ↦ lpCosymplectic5.metric (crEx3Map 0) n (crEx3N0 0)) heq
  simp only [map_neg, neg_apply, ← apply_shapeOp_apply crEx3.isImmersion] at hp0
  have htan2 : crEx3.tanPhi 0 (eT 0 2) = eT 0 2 := crEx3.isImmersion.mfderiv_injective 0 <|
    (tc (crEx3Map 0)).injective (by
      rw [crEx3.mfderiv_tanPhi_of_mem_horiz hu, lp5_φ, mfderiv_crEx3Map]
      ext i; fin_cases i <;> simp [lp5PhiCLM_at, crEx3FDeriv_at, cast_eT, eB_apply])
  have hval : crEx3Metric 0 (shapeOp crEx3.isImmersion 0 (crEx3N0 0) (eT 0 2)) (eT 0 2) = -1 := by
    have ⟨hp1, _, _, _⟩ := crEx3_shapeOp_e2_pair
    rwa [crEx3.metric_tanPhi_left, htan2] at hp1
  rw [hval] at hp0; norm_num at hp0

end Counterexample3

/-! ### 6. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness on `crEx1` inside `(E5, lpCosymplectic5)`. -/
theorem lpCosymplectic_witness_crEx1 :
    lpCosymplectic5.IsLPCosymplectic ∧ crEx1.IsXiHorizontal ∧
      IsDistribTotallyGeodesic crEx1.isImmersion crEx1.horiz ∧
      IsDistribTotallyGeodesic crEx1.isImmersion crEx1.vert ∧
      IsMixedTotallyGeodesic crEx1.isImmersion crEx1.horiz crEx1.vert ∧
      TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E3) crEx1.horiz ∧
      TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E3) crEx1.vert ∧ crEx1.IsContactCRProduct := by
  have hξ : crEx1.IsXiHorizontal := fun x ↦ by
    rw [cr_ξ_tan_eq_eT0 crEx1 x (crEx1_e0 x)]; exact eT_mem_coordSub x (i := 0) (by simp)
  refine ⟨isLPCosymplectic_lpCosymplectic5, hξ, fun x _ _ _ _ ↦ crEx1_isTotallyGeodesic x _ _,
    fun x _ _ _ _ ↦ crEx1_isTotallyGeodesic x _ _, fun x _ _ _ _ ↦ crEx1_isTotallyGeodesic x _ _,
    (rfl : crEx1.horiz = fun x ↦ coordSub x {0}) ▸ isInvolutive_coordSub 3 {0},
    (rfl : crEx1.vert = fun x ↦ coordSub x {0}ᶜ) ▸ isInvolutive_coordSub 3 {0}ᶜ, ?_⟩
  rw [thm_2_2_6 crEx1 isLPCosymplectic_lpCosymplectic5 hξ]; exact fun x u v _ _ ↦
    (crEx1Metric.nondegenerate x).1 _ fun w ↦ (apply_shapeOp_apply _ x _ u w).trans
      (by rw [crEx1_isTotallyGeodesic, map_zero, zero_apply])

/-- Joint non-vacuity witness on `crEx2` and `crEx3` inside `(E5, lpCosymplectic5)`. -/
theorem lpCosymplectic_witness_crEx2_crEx3 :
    crEx2.IsXiVertical ∧ IsDistribTotallyGeodesic crEx2.isImmersion crEx2.horiz ∧
      TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E3) crEx2.vert ∧ crEx3.IsXiHorizontal ∧
      IsMixedTotallyGeodesic crEx3.isImmersion crEx3.horiz crEx3.vert ∧
      TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E4) crEx3.horiz :=
  ⟨crEx2_isXiVertical, crEx2_horiz_totallyGeodesic,
    (rfl : crEx2.vert = fun x ↦ coordSub x {1}ᶜ) ▸ isInvolutive_coordSub 3 {1}ᶜ,
    crEx3_isXiHorizontal, crEx3_isMixedTotallyGeodesic,
    (rfl : crEx3.horiz = fun x ↦ coordSub x {1}ᶜ) ▸ isInvolutive_coordSub 4 {1}ᶜ⟩

end NonVacuity

end Papers.arxiv_2106_04946

end
