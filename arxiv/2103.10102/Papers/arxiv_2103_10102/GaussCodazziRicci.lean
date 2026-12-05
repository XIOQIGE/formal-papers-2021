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

public import Papers.arxiv_2103_10102.Defs
public import Papers.arxiv_2103_10102.DirectSumBundle

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gauss–Codazzi–Ricci Equations for Statistical Embeddings

Formalization of Section 3.1 of `arXiv:2103.10102v1`:

## Source correspondence

- `curvatureTensor_directSumConnection_fst_zero`, `curvatureTensor_directSumConnection_zero_snd`,
  `curvatureTensor_directSumConnection_eq_zero_iff`,
  `curvatureTensor_directSumDualConnection_eq_zero_iff`: explicit curvature computation on
  `DirectSumBundle I M r` and equivalence between flatness of `directSumConnection` /
  `directSumDualConnection` and `IsGaussCodazziRicci` (`(3.3)`, `main.tex:415–451`).
- `directSumMetric_curvatureTensor_add_eq_zero`,
  `secondCodazzi_iff_conjugateConnection_derivBilinearTensor`: conjugate curvature pairing for
  `directSumMetric` and the alternate dual second Codazzi equation (`main.tex:452–455`).

## Formalization notes

- `main.tex:439`: the printed normal curvature coefficient `+\tau^a_{ci}\tau^c_{aj} -
  \tau^a_{cj}\tau^c_{ai}` replaces `b` by `a`; formalized with free index `b` in
  `curvatureTensor_directSumConnection_zero_snd` and refuted by
  `erratum3_normalCurvature_index_counterexample` (`ErrataCounterexamples.lean`).
- `main.tex:447`: the printed first Codazzi equation `\nabla_{[i} h^a_{j]l} - h^b_{k[i}\tau^a_{bj]}
  = 0` replaces `l` by `k`; formalized with free index `l` in
  `curvatureTensor_directSumConnection_fst_zero` and `IsGaussCodazziRicci` (`DirectSumBundle.lean`),
  and refuted by `erratum2_firstCodazzi_freeIndex_counterexample` (`ErrataCounterexamples.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace Papers.arxiv_2103_10102

section CurvatureEquivalence

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma contMDiff_directSum_fst {r : ℕ} {s : Π x : M, DirectSumBundle I M r x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
    CMDiff ∞ (T% (fun y ↦ (s y).1)) := fun y ↦
  (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).1

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma contMDiff_directSum_snd {r : ℕ} {s : Π x : M, DirectSumBundle I M r x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun y ↦ ((s y).2 : EuclideanSpace ℝ (Fin r))) := fun y ↦ by
  have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp
    (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs y)).2).2
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] using h2

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma contMDiff_directSum_mk {r : ℕ} {s₁ : Π x : M, TangentSpace I x}
    {s₂ : M → EuclideanSpace ℝ (Fin r)} (hs₁ : CMDiff ∞ (T% s₁))
    (hs₂ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ s₂) :
    ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, (s₁ y, s₂ y)⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) := fun y ↦ by
  refine Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨hs₁ y, ?_⟩
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] using hs₂ y

omit [T2Space M] in
private lemma contMDiff_directSumMetric_apply {r : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {s₁ s₂ : Π x : M, DirectSumBundle I M r x}
    (hs₁ : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s₁ y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (hs₂ : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s₂ y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) := by
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.inner y (s₁ y).1 (s₂ y).1) := fun y ↦ by
    have hp := (Bundle.contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff y).clm_bundle_apply₂
        ((contMDiff_directSum_fst hs₁) y) ((contMDiff_directSum_fst hs₂) y))).2
    simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using hp
  have hi : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ⟪(s₁ y).2, (s₂ y).2⟫_ℝ) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))).contDiff.contMDiff.comp
      ((contMDiff_directSum_snd hs₁).prodMk_space (contMDiff_directSum_snd hs₂))
  rw [show (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) =
      fun y ↦ g.inner y (s₁ y).1 (s₂ y).1 + ⟪(s₁ y).2, (s₂ y).2⟫_ℝ from
    funext fun y ↦ directSumMetric_apply g r y (s₁ y) (s₂ y)]
  exact hg.add hi

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma mdifferentiableAt_bilinear_apply
    {b : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (b x)))
    {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ b y (σ y) (τ y)) x := by
  have hbt := (((hb x).mdifferentiableAt (by simp)).clm_bundle_apply hσ).clm_bundle_apply hτ
  have h2 := (mdifferentiableAt_section (IB := I) (F := ℝ)
    (E := Bundle.Trivial M ℝ) (fun y ↦ b y (σ y) (τ y))).mp hbt
  simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using h2

omit [FiniteDimensional ℝ EM] [T2Space M] in
private lemma mdifferentiableAt_oneForm_apply
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (α x)))
    {σ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ α y (σ y)) x := by
  have hbt := ((hα x).mdifferentiableAt (by simp)).clm_bundle_apply hσ
  have h2 := (mdifferentiableAt_section (IB := I) (F := ℝ)
    (E := Bundle.Trivial M ℝ) (fun y ↦ α y (σ y))).mp hbt
  simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using h2

omit [FiniteDimensional ℝ EM] [T2Space M] [IsManifold I ∞ M] in
private lemma mvfderiv_sum_mul_const {ι : Type*} [Fintype ι] {φ : ι → M → ℝ}
    {x : M} (hφ : ∀ b, MDiffAt (φ b) x) (c : ι → ℝ) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ b, φ b y * c b) x u = ∑ b, c b * mvfderiv I (φ b) x u := by
  rw [TauCeti.mvfderiv_fun_sum (u := Finset.univ) (f := fun b y ↦ φ b y * c b)
    fun b _ ↦ (hφ b).mul mdifferentiableAt_const]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (fun y ↦ φ b y * c b) = fun y ↦ c b • φ b y := funext fun y ↦ mul_comm _ _
  rw [h1, TauCeti.mvfderiv_const_smul (hφ b) (c b), smul_apply, smul_eq_mul]

/-- Explicit curvature formula for `directSumConnection` on a tangential fiber vector `(z, 0)`. -/
theorem curvatureTensor_directSumConnection_fst_zero
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (ht : cov.IsTorsionFree) [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (x : M) (u v z : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).1 =
        cov.curvatureTensor x u v z -
          ∑ a : Fin r, (h a x v z • shapeOperator g hDual a x u -
            h a x u z • shapeOperator g hDual a x v) ∧
      ∀ a : Fin r,
        ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).2 a =
          -(cov.derivBilinearTensor (h a) x v z u - cov.derivBilinearTensor (h a) x u z v +
            ∑ b : Fin r, (τ a b x u * h b x v z - τ a b x v * h b x u z)) := by
  intro _
  let covE := directSumConnection g cov h hDual τ
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ z
  let s : Π y : M, DirectSumBundle I M r y := fun y ↦ (Z y, 0)
  have hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) :=
    contMDiff_directSum_mk hZ contMDiff_const
  let W_V : Π y : M, DirectSumBundle I M r y := fun y ↦ covE s y (V y)
  let W_U : Π y : M, DirectSumBundle I M r y := fun y ↦ covE s y (U y)
  have hW_V := covE.contMDiff_apply hV hs
  have hW_U := covE.contMDiff_apply hU hs
  have hW1 (X : Π y : M, TangentSpace I y) :
      (fun y ↦ (covE s y (X y)).1) = fun y ↦ cov Z y (X y) := funext fun y ↦ by
    simp [covE, s]
  have hW2 (X : Π y : M, TangentSpace I y) (a : Fin r) :
      (fun y ↦ (covE s y (X y)).2 a) = fun y ↦ -h a y (X y) (Z y) := funext fun y ↦ by
    rw [directSumConnection_apply_snd,
      show (fun y : M ↦ (s y).2) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin r)) from rfl,
      mvfderiv_const (0 : EuclideanSpace ℝ (Fin r))]
    simp [s]
  have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hlie : mlieBracket I U V x = cov V x (U x) - cov U x (V x) :=
    ((CovariantDerivative.isTorsionFree_iff cov).mp ht hUd hVd).symm
  rw [covE.curvatureTensor_apply x hU hV hs, CovariantDerivative.curvatureOperator_apply]
  refine ⟨?_, fun a ↦ ?_⟩
  · change (covE W_V x (U x)).1 - (covE W_U x (V x)).1 - (covE s x (mlieBracket I U V x)).1 = _
    rw [directSumConnection_apply_fst, directSumConnection_apply_fst,
      directSumConnection_apply_fst, hW1 V, hW1 U, show (fun y ↦ (s y).1) = Z from rfl]
    have hV2a (b : Fin r) : (W_V x).2 b = -h b x (V x) (Z x) := congrFun (hW2 V b) x
    have hU2a (b : Fin r) : (W_U x).2 b = -h b x (U x) (Z x) := congrFun (hW2 U b) x
    simp only [s, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, hV2a, hU2a,
      neg_smul, Finset.sum_neg_distrib]
    have hcovR : cov.curvatureTensor x (U x) (V x) (Z x) =
        cov (fun y ↦ cov Z y (V y)) x (U x) - cov (fun y ↦ cov Z y (U y)) x (V x) -
          cov Z x (mlieBracket I U V x) :=
      (cov.curvatureTensor_apply x hU hV hZ).trans (cov.curvatureOperator_apply U V Z x)
    rw [hcovR, Finset.sum_sub_distrib]
    abel
  · change (covE W_V x (U x)).2 a - (covE W_U x (V x)).2 a -
        (covE s x (mlieBracket I U V x)).2 a = _
    rw [directSumConnection_apply_snd, directSumConnection_apply_snd,
      directSumConnection_apply_snd]
    have hm (X Y : Π y : M, TangentSpace I y) (hX : MDiffAt (T% X) x)
        (hW : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
          (fun y ↦ (⟨y, covE s y (X y)⟩ :
            TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
        mvfderiv I (fun y ↦ (covE s y (X y)).2) x (Y x) a =
          -mvfderiv I (fun y ↦ h a y (X y) (Z y)) x (Y x) := by
      have hp := (EuclideanSpace.proj a (𝕜 := ℝ) (ι := Fin r)).mvfderiv_comp_apply
        (((contMDiff_directSum_snd hW) x).mdifferentiableAt (by simp)) (Y x)
      change mvfderiv I (fun y ↦ (covE s y (X y)).2 a) x (Y x) =
        mvfderiv I (fun y ↦ (covE s y (X y)).2) x (Y x) a at hp
      rw [← hp, hW2 X a]
      change mvfderiv I (-fun y ↦ h a y (X y) (Z y)) x (Y x) = _
      rw [mvfderiv_neg]; rfl
    have hderivV := cov.derivBilinearTensor_apply
      (fun _ _ ↦ mdifferentiableAt_bilinear_apply (hh a)) hVd hZd (U x)
    have hderivU := cov.derivBilinearTensor_apply
      (fun _ _ ↦ mdifferentiableAt_bilinear_apply (hh a)) hUd hZd (V x)
    rw [hm V U hVd hW_V, hm U V hUd hW_U,
      show (fun y : M ↦ (s y).2) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin r)) from rfl,
      mvfderiv_const (0 : EuclideanSpace ℝ (Fin r)),
      congrFun (hW1 V) x, congrFun (hW1 U) x]
    have hV2a (b : Fin r) : (W_V x).2 b = -h b x (V x) (Z x) := congrFun (hW2 V b) x
    have hU2a (b : Fin r) : (W_U x).2 b = -h b x (U x) (Z x) := congrFun (hW2 U b) x
    simp only [s, zero_apply, PiLp.zero_apply, sub_self, mul_zero,
      Finset.sum_const_zero, hV2a, hU2a, mul_neg, Finset.sum_neg_distrib,
      hlie, map_sub, sub_apply, hderivV, hderivU, Finset.sum_sub_distrib]
    ring

/-- Explicit curvature formula for `directSumConnection` on a normal fiber vector `(0, μ)`. -/
theorem curvatureTensor_directSumConnection_zero_snd
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (ht : cov.IsTorsionFree) [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (x : M) (u v : TangentSpace I x) (μ : EuclideanSpace ℝ (Fin r)) :
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    ((directSumConnection g cov h hDual τ).curvatureTensor x u v (0, μ)).1 =
        ∑ a : Fin r, μ a • (covDerivEnd cov (shapeOperator g hDual a) x u v -
          covDerivEnd cov (shapeOperator g hDual a) x v u +
          ∑ b : Fin r, (τ b a x v • shapeOperator g hDual b x u -
            τ b a x u • shapeOperator g hDual b x v)) ∧
      ∀ a : Fin r,
        ((directSumConnection g cov h hDual τ).curvatureTensor x u v (0, μ)).2 a =
          ∑ b : Fin r, μ b * (covDerivOneForm cov (τ a b) x u v -
            covDerivOneForm cov (τ a b) x v u +
            ∑ c : Fin r, (τ a c x u * τ c b x v - τ a c x v * τ c b x u) -
            (h a x u (shapeOperator g hDual b x v) -
              h a x v (shapeOperator g hDual b x u))) := by
  intro _
  let covE := directSumConnection g cov h hDual τ
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  let s : Π y : M, DirectSumBundle I M r y := fun _ ↦ (0, μ)
  have hs : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
      (fun y ↦ (⟨y, s y⟩ : TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) :=
    contMDiff_directSum_mk
      (fun y ↦ (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) y)) contMDiff_const
  let W_V : Π y : M, DirectSumBundle I M r y := fun y ↦ covE s y (V y)
  let W_U : Π y : M, DirectSumBundle I M r y := fun y ↦ covE s y (U y)
  have hW_V := covE.contMDiff_apply hV hs
  have hW_U := covE.contMDiff_apply hU hs
  have hW1 (X : Π y : M, TangentSpace I y) :
      (fun y ↦ (covE s y (X y)).1) =
        ∑ b : Fin r, fun y ↦ μ b • shapeOperator g hDual b y (X y) := funext fun y ↦ by
    rw [directSumConnection_apply_fst,
      show (fun y : M ↦ (s y).1) = (0 : Π y : M, TangentSpace I y) from rfl,
      CovariantDerivative.zero]
    simp [s]
  have hW2 (X : Π y : M, TangentSpace I y) (a : Fin r) :
      (fun y ↦ (covE s y (X y)).2 a) = fun y ↦ ∑ b, τ a b y (X y) * μ b := funext fun y ↦ by
    rw [directSumConnection_apply_snd, show (fun y : M ↦ (s y).2) = fun _ ↦ μ from rfl,
      mvfderiv_const]
    simp [s]
  have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hS_mdiff (b : Fin r) : MDiffAt (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (shapeOperator g hDual b y)) x :=
    ((contMDiff_shapeOperator g hhDual b) x).mdifferentiableAt (by simp)
  have hSV_mdiff (b : Fin r) : MDiffAt (T% (fun y ↦ shapeOperator g hDual b y (V y))) x :=
    (hS_mdiff b).clm_bundle_apply hVd
  have hSU_mdiff (b : Fin r) : MDiffAt (T% (fun y ↦ shapeOperator g hDual b y (U y))) x :=
    (hS_mdiff b).clm_bundle_apply hUd
  have hlie : mlieBracket I U V x = cov V x (U x) - cov U x (V x) :=
    ((CovariantDerivative.isTorsionFree_iff cov).mp ht hUd hVd).symm
  rw [covE.curvatureTensor_apply x hU hV hs, CovariantDerivative.curvatureOperator_apply]
  refine ⟨?_, fun a ↦ ?_⟩
  · change (covE W_V x (U x)).1 - (covE W_U x (V x)).1 - (covE s x (mlieBracket I U V x)).1 = _
    rw [directSumConnection_apply_fst, directSumConnection_apply_fst,
      directSumConnection_apply_fst, hW1 V, hW1 U,
      show (fun y : M ↦ (s y).1) = (0 : Π y : M, TangentSpace I y) from rfl,
      CovariantDerivative.zero]
    rw [TauCeti.Manifold.covariantDerivative_sum
        (τ := fun b y ↦ μ b • shapeOperator g hDual b y (V y)) cov.isCovariantDerivativeOnUniv
        (Set.mem_univ x) (fun b _ ↦ mdifferentiableAt_const.smul_section (hSV_mdiff b)),
      TauCeti.Manifold.covariantDerivative_sum
        (τ := fun b y ↦ μ b • shapeOperator g hDual b y (U y)) cov.isCovariantDerivativeOnUniv
        (Set.mem_univ x) (fun b _ ↦ mdifferentiableAt_const.smul_section (hSU_mdiff b))]
    have hsmul {X : Π y : M, TangentSpace I y}
        (hSX : ∀ b, MDiffAt (T% (fun y ↦ shapeOperator g hDual b y (X y))) x) (b : Fin r) :
        cov (fun y ↦ μ b • shapeOperator g hDual b y (X y)) x =
          μ b • cov (fun y ↦ shapeOperator g hDual b y (X y)) x :=
      cov.isCovariantDerivativeOnUniv.smul_const (μ b) (hSX b) (Set.mem_univ x)
    have hswap (X : Π y : M, TangentSpace I y) (Y : TangentSpace I x) :
        ∑ a, (∑ b, τ a b x (X x) * μ b) • shapeOperator g hDual a x Y =
          ∑ a, μ a • ∑ b, τ b a x (X x) • shapeOperator g hDual b x Y := by
      simp_rw [Finset.sum_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_comm, smul_smul]
    have hV2a (a : Fin r) : (W_V x).2 a = ∑ b, τ a b x (V x) * μ b := congrFun (hW2 V a) x
    have hU2a (a : Fin r) : (W_U x).2 a = ∑ b, τ a b x (U x) * μ b := congrFun (hW2 U a) x
    simp only [FunLike.coe_sum, Finset.sum_apply, hsmul hSV_mdiff, hsmul hSU_mdiff, smul_apply,
      Pi.zero_apply, zero_apply, hV2a, hU2a, hswap, hlie, map_sub]
    have hEndV (b : Fin r) := covDerivEnd_apply cov (hS_mdiff b) hVd (U x)
    have hEndU (b : Fin r) := covDerivEnd_apply cov (hS_mdiff b) hUd (V x)
    dsimp only [s]
    simp only [hEndV, hEndU, smul_add, smul_sub, Finset.smul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  · change (covE W_V x (U x)).2 a - (covE W_U x (V x)).2 a -
        (covE s x (mlieBracket I U V x)).2 a = _
    rw [directSumConnection_apply_snd, directSumConnection_apply_snd,
      directSumConnection_apply_snd]
    have hm (X Y : Π y : M, TangentSpace I y) (hX : MDiffAt (T% X) x)
        (hW : ContMDiff I (I.prod 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))) ∞
          (fun y ↦ (⟨y, covE s y (X y)⟩ :
            TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
        mvfderiv I (fun y ↦ (covE s y (X y)).2) x (Y x) a =
          ∑ b, μ b * mvfderiv I (fun y ↦ τ a b y (X y)) x (Y x) := by
      have hp := (EuclideanSpace.proj a (𝕜 := ℝ) (ι := Fin r)).mvfderiv_comp_apply
        (((contMDiff_directSum_snd hW) x).mdifferentiableAt (by simp)) (Y x)
      change mvfderiv I (fun y ↦ (covE s y (X y)).2 a) x (Y x) =
        mvfderiv I (fun y ↦ (covE s y (X y)).2) x (Y x) a at hp
      rw [← hp, hW2 X a]
      exact mvfderiv_sum_mul_const (fun b ↦ mdifferentiableAt_oneForm_apply (hτ a b) hX) μ (Y x)
    have hτ_mdiff (b : Fin r) : MDiffAt (fun y ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (τ a b y)) x :=
      ((hτ a b) x).mdifferentiableAt (by simp)
    have h1V (b : Fin r) := covDerivOneForm_apply cov (hτ_mdiff b) hVd (U x)
    have h1U (b : Fin r) := covDerivOneForm_apply cov (hτ_mdiff b) hUd (V x)
    have hswap (X Y : Π y : M, TangentSpace I y) :
        ∑ c, τ a c x (X x) * ∑ b, τ c b x (Y x) * μ b =
          ∑ b, μ b * ∑ c, τ a c x (X x) * τ c b x (Y x) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hV1 : (W_V x).1 = ∑ b, μ b • shapeOperator g hDual b x (V x) := by
      simpa only [Finset.sum_apply] using congrFun (hW1 V) x
    have hU1 : (W_U x).1 = ∑ b, μ b • shapeOperator g hDual b x (U x) := by
      simpa only [Finset.sum_apply] using congrFun (hW1 U) x
    have hV2a (c : Fin r) : (W_V x).2 c = ∑ b, τ c b x (V x) * μ b := congrFun (hW2 V c) x
    have hU2a (c : Fin r) : (W_U x).2 c = ∑ b, τ c b x (U x) * μ b := congrFun (hW2 U c) x
    rw [hm V U hVd hW_V, hm U V hUd hW_U,
      show (fun y : M ↦ (s y).2) = fun _ ↦ μ from rfl, mvfderiv_const, hV1, hU1]
    simp only [s, zero_apply, PiLp.zero_apply, map_zero, sub_zero, zero_add, hV2a, hU2a]
    rw [hswap U V, hswap V U]
    simp only [map_sum, map_smul, smul_eq_mul, hlie, map_sub, h1V, h1U, sub_mul, mul_add, mul_sub,
      Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcom (Z : TangentSpace I x) :
        ∑ b, τ a b x Z * μ b = ∑ b, μ b * τ a b x Z :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcom (cov V x (U x)), hcom (cov U x (V x))]
    ring

/-- Flatness of `directSumConnection` on `DirectSumBundle I M r` is equivalent to the
Gauss–Codazzi–Ricci equations `(3.3)` (§3.1). -/
theorem curvatureTensor_directSumConnection_eq_zero_iff
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x))) :
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    (∀ x : M, (directSumConnection g cov h hDual τ).curvatureTensor x = 0) ↔
      IsGaussCodazziRicci g cov h hDual τ := by
  intro _
  have ht := hstat.isTorsionFree
  rw [isGaussCodazziRicci_def]
  constructor
  · intro hflat
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x u v z w
      have hfst := (curvatureTensor_directSumConnection_fst_zero g cov ht hh hhDual hτ x u v z).1
      rw [show ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).1 = 0 by
        rw [hflat x]; rfl] at hfst
      have hin := congrArg (fun t ↦ g.inner x t w) (sub_eq_zero.mp hfst.symm)
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sub, sub_apply,
        map_smul, smul_apply, smul_eq_mul, inner_shapeOperator] at hin
      exact hin.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
    · intro a x u v z
      have hsnd := (curvatureTensor_directSumConnection_fst_zero g cov ht hh hhDual hτ x u v z).2 a
      have h0 : ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).2 a = 0 := by
        rw [hflat x]; rfl
      linarith
    · intro a x u v
      have hμ := (curvatureTensor_directSumConnection_zero_snd g cov ht hh hhDual hτ x u v
        (EuclideanSpace.single a (1 : ℝ))).1
      rw [show ((directSumConnection g cov h hDual τ).curvatureTensor x u v
          (0, EuclideanSpace.single a (1 : ℝ))).1 = 0 by rw [hflat x]; rfl] at hμ
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hμ
      exact hμ.symm
    · intro a b x u v
      have hμ := (curvatureTensor_directSumConnection_zero_snd g cov ht hh hhDual hτ x u v
        (EuclideanSpace.single b (1 : ℝ))).2 a
      rw [show ((directSumConnection g cov h hDual τ).curvatureTensor x u v
          (0, EuclideanSpace.single b (1 : ℝ))).2 a = 0 by rw [hflat x]; rfl] at hμ
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hμ
      exact hμ.symm
  · rintro ⟨hG, hC1, hC2, hR⟩ x
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rcases w with ⟨z, μ⟩
    have hsplit : (z, μ) = ((z, 0) : DirectSumBundle I M r x) + (0, μ) := by ext <;> simp
    rw [hsplit, map_add, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    have h1 : (directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0) = 0 := by
      obtain ⟨hfst, hsnd⟩ :=
        curvatureTensor_directSumConnection_fst_zero g cov ht hh hhDual hτ x u v z
      ext
      · apply (g.toNondegenerateMetric.nondegenerate x).1
        intro w
        rw [ContinuousLinearMap.toBilinForm_apply,
          Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
        change g.inner x ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).1
          w = 0
        rw [hfst, map_sub, sub_apply, map_sum, FunLike.coe_sum, Finset.sum_apply, hG x u v z w]
        simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, inner_shapeOperator]
        rw [sub_eq_zero]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · change ((directSumConnection g cov h hDual τ).curvatureTensor x u v (z, 0)).2 _ = 0
        rw [hsnd _, hC1 _ x u v z, neg_zero]
    have h2 : (directSumConnection g cov h hDual τ).curvatureTensor x u v (0, μ) = 0 := by
      obtain ⟨hfst, hsnd⟩ :=
        curvatureTensor_directSumConnection_zero_snd g cov ht hh hhDual hτ x u v μ
      ext
      · change ((directSumConnection g cov h hDual τ).curvatureTensor x u v (0, μ)).1 = 0
        rw [hfst]; simp only [hC2 _ x u v, smul_zero, Finset.sum_const_zero]
      · change ((directSumConnection g cov h hDual τ).curvatureTensor x u v (0, μ)).2 _ = 0
        rw [hsnd _]; simp only [hR _ _ x u v, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, zero_add]

/-- Conjugate curvature skew-pairing (`\boldsymbol{R}_{ijKL} = -\boldsymbol{R}^*_{ijLK}`)
for `directSumConnection` and `directSumDualConnection` with respect to `directSumMetric`
(§3.1). -/
theorem directSumMetric_curvatureTensor_add_eq_zero
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u)
    (x : M) (u v : TangentSpace I x) (s₁ s₂ : DirectSumBundle I M r x) :
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    let _ := contMDiffCovariantDerivative_directSumDualConnection g cov hh hhDual hτ
    directSumMetric g r x
        ((directSumConnection g cov h hDual τ).curvatureTensor x u v s₁) s₂ +
      directSumMetric g r x s₁
        ((directSumDualConnection g cov h hDual τ).curvatureTensor x u v s₂) = 0 := by
  intro _ _
  let covE := directSumConnection g cov h hDual τ
  let covEDual := directSumDualConnection g cov h hDual τ
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨S₁, hS₁, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    I (EM × EuclideanSpace ℝ (Fin r)) ∞ s₁
  obtain ⟨S₂, hS₂, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    I (EM × EuclideanSpace ℝ (Fin r)) ∞ s₂
  have hf := contMDiff_directSumMetric_apply g hS₁ hS₂
  have hS₁d : ∀ y, MDiffAt (fun z ↦ (⟨z, S₁ z⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
    fun y ↦ (hS₁ y).mdifferentiableAt (by simp)
  have hS₂d : ∀ y, MDiffAt (fun z ↦ (⟨z, S₂ z⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
    fun y ↦ (hS₂ y).mdifferentiableAt (by simp)
  have h2 {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ directSumMetric g r z (S₁ z) (S₂ z)) y (B y))
          x (A x) =
        directSumMetric g r x (covE (fun y ↦ covE S₁ y (B y)) x (A x)) (S₂ x) +
          directSumMetric g r x (covE S₁ x (B x)) (covEDual S₂ x (A x)) +
          (directSumMetric g r x (covE S₁ x (A x)) (covEDual S₂ x (B x)) +
            directSumMetric g r x (S₁ x) (covEDual (fun y ↦ covEDual S₂ y (B y)) x (A x))) := by
    have hBS₁ : MDiffAt (fun z ↦ (⟨z, covE S₁ z (B z)⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
      ((covE.contMDiff_apply hB hS₁) x).mdifferentiableAt (by simp)
    have hBS₂ : MDiffAt (fun z ↦ (⟨z, covEDual S₂ z (B z)⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
      ((covEDual.contMDiff_apply hB hS₂) x).mdifferentiableAt (by simp)
    have hBf : (fun y ↦ mvfderiv I (fun z ↦ directSumMetric g r z (S₁ z) (S₂ z)) y (B y)) =
        fun y ↦ directSumMetric g r y (covE S₁ y (B y)) (S₂ y) +
          directSumMetric g r y (S₁ y) (covEDual S₂ y (B y)) := funext fun y ↦
      directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym (hS₁d y) (hS₂d y) (B y)
    have ht1 : MDiffAt (fun y ↦ directSumMetric g r y (covE S₁ y (B y)) (S₂ y)) x :=
      ((contMDiff_directSumMetric_apply g (covE.contMDiff_apply hB hS₁) hS₂) x).mdifferentiableAt
        (by simp)
    have ht2 : MDiffAt (fun y ↦ directSumMetric g r y (S₁ y) (covEDual S₂ y (B y))) x :=
      ((contMDiff_directSumMetric_apply g hS₁ (covEDual.contMDiff_apply hB hS₂))
        x).mdifferentiableAt (by simp)
    rw [hBf, mvfderiv_fun_add ht1 ht2, add_apply,
      directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym hBS₁ (hS₂d x) (A x),
      directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym (hS₁d x) hBS₂ (A x)]
  have hcomm := mvfderiv_mlieBracket (hf x) (by simp)
    ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp))
  rw [directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym (hS₁d x) (hS₂d x)
      (mlieBracket I U V x),
    h2 hU hV, h2 hV hU] at hcomm
  rw [covE.curvatureTensor_apply x hU hV hS₁, covEDual.curvatureTensor_apply x hU hV hS₂,
    CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply]
  simp only [map_sub, sub_apply]
  linarith

/-- Equivalence between flatness of `directSumConnection` and flatness of
`directSumDualConnection` (§3.1). -/
theorem curvatureTensor_directSumConnection_eq_zero_iff_dual
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) :
    let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
    let _ := contMDiffCovariantDerivative_directSumDualConnection g cov hh hhDual hτ
    (∀ x : M, (directSumConnection g cov h hDual τ).curvatureTensor x = 0) ↔
      (∀ x : M, (directSumDualConnection g cov h hDual τ).curvatureTensor x = 0) := by
  intro _ _
  constructor
  · intro hflat x
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun s₂ ↦ ?_
    refine directSumMetric_eq_zero_of_forall g r x fun s₁ ↦ ?_
    have hpair := directSumMetric_curvatureTensor_add_eq_zero g cov hh hhDual hτ
      hh_sym hhDual_sym x u v s₁ s₂
    dsimp only at hpair
    rw [hflat x] at hpair
    simp only [LinearMap.zero_apply, map_zero, zero_apply, zero_add] at hpair
    rw [directSumMetric_symm, hpair]
  · intro hflat x
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun s₁ ↦ ?_
    refine directSumMetric_eq_zero_of_forall g r x fun s₂ ↦ ?_
    have hpair := directSumMetric_curvatureTensor_add_eq_zero g cov hh hhDual hτ
      hh_sym hhDual_sym x u v s₁ s₂
    dsimp only at hpair
    rw [hflat x] at hpair
    simp only [LinearMap.zero_apply, map_zero, add_zero] at hpair
    exact hpair

/-- Flatness of `directSumDualConnection` on `DirectSumBundle I M r` is equivalent to the
Gauss–Codazzi–Ricci equations `(3.3)` (§3.1). -/
theorem curvatureTensor_directSumDualConnection_eq_zero_iff
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) :
    let _ := contMDiffCovariantDerivative_directSumDualConnection g cov hh hhDual hτ
    (∀ x : M, (directSumDualConnection g cov h hDual τ).curvatureTensor x = 0) ↔
      IsGaussCodazziRicci g cov h hDual τ :=
  (curvatureTensor_directSumConnection_eq_zero_iff_dual g cov hh hhDual hτ
      hh_sym hhDual_sym).symm.trans
    (curvatureTensor_directSumConnection_eq_zero_iff g cov hstat hh hhDual hτ)

/-- Pointwise identity pairing the antisymmetrized covariant derivative of the shape operator
`S_a = shapeOperator g hDual a` with the dual covariant derivative of `hDual a`. -/
theorem inner_covDerivEnd_sub_shapeOperator
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov) {r : ℕ}
    {hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (a : Fin r) (x : M) (u v w : TangentSpace I x) :
    g.inner x (covDerivEnd cov (shapeOperator g hDual a) x u v -
        covDerivEnd cov (shapeOperator g hDual a) x v u) w =
      (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
          (hDual a) x v w u -
        (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
          (hDual a) x u w v := by
  let covDual := g.toNondegenerateMetric.conjugateConnection cov
  let S := shapeOperator g hDual a
  have hS : MDiffAt (fun y ↦ TotalSpace.mk' (EM →L[ℝ] EM)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    ((contMDiff_shapeOperator g hhDual a) x).mdifferentiableAt (by simp)
  let U := extend EM u
  let V := extend EM v
  let W := extend EM w
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I EM u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I EM v
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I EM w
  have hconj := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
    g.toNondegenerateMetric cov covDual).mp
    (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov)
  have hconjV := hconj (hS.clm_bundle_apply hV) hW u
  have hconjU := hconj (hS.clm_bundle_apply hU) hW v
  simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    show (fun y ↦ g.inner y (S y (V y)) (W y)) = fun y ↦ hDual a y (V y) (W y) from
      funext fun y ↦ inner_shapeOperator g hDual a y (V y) (W y),
    show (fun y ↦ g.inner y (S y (U y)) (W y)) = fun y ↦ hDual a y (U y) (W y) from
      funext fun y ↦ inner_shapeOperator g hDual a y (U y) (W y)] at hconjV hconjU
  have hEV : covDerivEnd cov S x u v = cov (fun y ↦ S y (V y)) x u - S x (cov V x u) := by
    simpa [V, extend_apply_self] using covDerivEnd_apply cov hS hV u
  have hEU : covDerivEnd cov S x v u = cov (fun y ↦ S y (U y)) x v - S x (cov U x v) := by
    simpa [U, extend_apply_self] using covDerivEnd_apply cov hS hU v
  have hDualStat :=
    (g.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff cov).mpr hstat
  have htor1 := (CovariantDerivative.isTorsionFree_iff cov).mp hstat.isTorsionFree hU hV
  have htor2 := (CovariantDerivative.isTorsionFree_iff covDual).mp hDualStat.isTorsionFree hU hV
  simp only [U, V, extend_apply_self] at htor1 htor2
  have hD1 : covDual.derivBilinearTensor (hDual a) x v w u =
      mvfderiv I (fun y ↦ hDual a y (V y) (W y)) x u -
        hDual a x (covDual V x u) w - hDual a x v (covDual W x u) := by
    simpa [V, W, extend_apply_self] using
      covDual.derivBilinearTensor_apply (fun _ _ ↦ mdifferentiableAt_bilinear_apply (hhDual a))
        hV hW u
  have hD2 : covDual.derivBilinearTensor (hDual a) x u w v =
      mvfderiv I (fun y ↦ hDual a y (U y) (W y)) x v -
        hDual a x (covDual U x v) w - hDual a x u (covDual W x v) := by
    simpa [U, W, extend_apply_self] using
      covDual.derivBilinearTensor_apply (fun _ _ ↦ mdifferentiableAt_bilinear_apply (hhDual a))
        hU hW v
  have hs1 := inner_shapeOperator g hDual a x v (covDual W x u)
  have hs2 := inner_shapeOperator g hDual a x u (covDual W x v)
  have hsub := congrArg (fun ξ ↦ hDual a x ξ w) (htor1.trans htor2.symm)
  simp only [V, W, U, extend_apply_self] at hconjV hconjU
  simp only [map_sub, sub_apply] at hsub
  rw [map_sub, sub_apply, hEV, hEU, map_sub, sub_apply, map_sub, sub_apply,
    inner_shapeOperator, inner_shapeOperator]
  linarith

/-- Equivalence between the shape-operator form of the second Codazzi equation in
`IsGaussCodazziRicci` and the dual covariant derivative form
`\nabla^*_{[i} h^*_{aj]k} + h^*_{bk[i} \tau^b_{aj]} = 0` (§3.1). -/
theorem secondCodazzi_iff_conjugateConnection_derivBilinearTensor
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov) {r : ℕ}
    (hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    (∀ (a : Fin r) (x : M) (u v : TangentSpace I x),
      covDerivEnd cov (shapeOperator g hDual a) x u v -
        covDerivEnd cov (shapeOperator g hDual a) x v u +
        ∑ b : Fin r, (τ b a x v • shapeOperator g hDual b x u -
          τ b a x u • shapeOperator g hDual b x v) = 0) ↔
      (∀ (a : Fin r) (x : M) (u v w : TangentSpace I x),
        (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
            (hDual a) x v w u -
          (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
            (hDual a) x u w v +
          ∑ b : Fin r, (τ b a x v * hDual b x u w - τ b a x u * hDual b x v w) = 0) := by
  have hid (a : Fin r) (x : M) (u v w : TangentSpace I x) :
      g.inner x (covDerivEnd cov (shapeOperator g hDual a) x u v -
          covDerivEnd cov (shapeOperator g hDual a) x v u +
          ∑ b : Fin r, (τ b a x v • shapeOperator g hDual b x u -
            τ b a x u • shapeOperator g hDual b x v)) w =
        (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
            (hDual a) x v w u -
          (g.toNondegenerateMetric.conjugateConnection cov).derivBilinearTensor
            (hDual a) x u w v +
          ∑ b : Fin r, (τ b a x v * hDual b x u w - τ b a x u * hDual b x v w) := by
    rw [map_add, add_apply, inner_covDerivEnd_sub_shapeOperator g cov hstat hhDual a x u v w,
      map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, inner_shapeOperator]
  constructor
  · intro h a x u v w
    rw [← hid a x u v w, h a x u v, map_zero, zero_apply]
  · intro h a x u v
    apply (g.toNondegenerateMetric.nondegenerate x).1
    intro w
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hid, h a x u v w]

end CurvatureEquivalence

end Papers.arxiv_2103_10102
