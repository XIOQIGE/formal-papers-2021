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

public import Papers.arxiv_2106_04946.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-! # CR-Submanifolds of LP-Cosymplectic Manifolds (`arXiv:2106.04946`, §2.2 Theory)
General §2.2 theory of CR-submanifolds of an LP-cosymplectic manifold `(N, S)`:
- Structural lemmas (`sff_ξ_tan_eq_zero_of_isLPCosymplectic`, `(2.20)`–`(2.22)`,
  `normalCov_normPhiN`, `shapeOp_normPhiN_sub_tanPhi_shapeOp`).
- Algebraic characterizations `prop_2_2_1`, `prop_2_2_2`, `prop_2_2_3_part1`,
  `prop_2_2_3_part2_repaired`, `lem_2_2_1`, `prop_2_2_4`.
- Integrability, leaves, and CR-products: `thm_2_2_2_part1`, `thm_2_2_2_part2`, `thm_2_2_2`,
  `sff_tanPhi_tanPhi_of_foliate_of_isLPCosymplectic`, `thm_2_2_4`, `thm_2_2_5`,
  `LorentzianCRSubmanifold.IsContactCRProduct`, and `thm_2_2_6`. -/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

section LPCosymplecticTheory

variable
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  {S : LorentzianAlmostParacontactMetricStructure I_N N}
  {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}

/-! ### 1. Structural Lemmas for LP-Cosymplectic CR-Submanifolds -/

section Structural

private lemma lpAmbientInsts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] :
    IsManifold I (∞ + 1) X ∧ ContMDiffVectorBundle ∞ E (TangentSpace I : X → Type _) I ∧
      ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I := by
  have : IsManifold I (∞ + 1) X := by simpa using ‹IsManifold I ∞ X›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ⟨‹_›, ‹_›, ContMDiffVectorBundle.of_le (n := ∞) (by simp)⟩

private lemma pullbackBundleInst (C : LorentzianCRSubmanifold S g_M ι) :
    IsManifold I_N (∞ + 1) N ∧ ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N ∧
      ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N ∧
      ContMDiffVectorBundle ∞ E_N
        ((immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
  let ⟨h1, h2, h3⟩ := lpAmbientInsts I_N N
  ⟨h1, h2, h3, ContMDiffVectorBundle.pullback E_N _ I_M (immersionMap C.isImmersion)⟩

private lemma covDerivTanPhi_apply_eq (C : LorentzianCRSubmanifold S g_M ι)
    (Y : Π y : M, TangentSpace I_M y) (x : M) (u : TangentSpace I_M x) :
    C.covDerivTanPhi Y x u = g_M.leviCivitaConnection (fun y ↦ C.tanPhi y (Y y)) x u -
      C.tanPhi x (g_M.leviCivitaConnection Y x u) := rfl

private lemma covDerivNormPhi_apply_eq (C : LorentzianCRSubmanifold S g_M ι)
    (Y : Π y : M, TangentSpace I_M y) (x : M) (u : TangentSpace I_M x) :
    C.covDerivNormPhi Y x u = normalCov C.isImmersion (fun y ↦ C.normPhi y (Y y)) x u -
      C.normPhi x (g_M.leviCivitaConnection Y x u) := rfl

private lemma leviCivitaConnection_eq_zero_of_eventuallyEq_zero
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x)
    (h0 : ∀ᶠ y in 𝓝 x, Y y = 0) (u : TangentSpace I_M x) :
    g_M.leviCivitaConnection Y x u = 0 := by
  obtain ⟨_, _, _⟩ := lpAmbientInsts I_M M
  have h0z : MDiffAt (T% (0 : Π y : M, TangentSpace I_M y)) x :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I_M) (IB := I_M) (n := 1)).mdifferentiable
      one_ne_zero x
  rw [congrArg (fun L ↦ L u)
    (g_M.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hY h0z Filter.univ_mem h0), g_M.leviCivitaConnection.zero, Pi.zero_apply, zero_apply]

private lemma ambientCov_eq_zero_of_eventuallyEq_zero
    (C : LorentzianCRSubmanifold S g_M ι) {s : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs : PullbackMDiffAt C.isImmersion s x) (h0 : ∀ᶠ y in 𝓝 x, s y = 0)
    (u : TangentSpace I_M x) : ambientCov C.isImmersion s x u = 0 := by
  obtain ⟨_, _, _, _⟩ := pullbackBundleInst C
  have hs0 : PullbackMDiffAt C.isImmersion (fun _ ↦ 0) x :=
    (Bundle.contMDiff_zeroSection ℝ ((immersionMap C.isImmersion : M → N) *ᵖ
      (TangentSpace I_N : N → Type _)) (F := E_N) (IB := I_M) (n := 1)).mdifferentiable
      one_ne_zero x
  have hsmul := ambientCov_smul_section C.isImmersion
    (mdifferentiableAt_const : MDiffAt (fun _ : M ↦ (0 : ℝ)) x) hs0
  have h0eq : (fun y : M ↦ (0 : ℝ) • (0 : TangentSpace I_N (ι y))) = fun _ ↦ 0 :=
    funext fun _ ↦ zero_smul ℝ 0
  rw [congrArg (fun L ↦ L u) (ambientCov_congr_of_eventuallyEq C.isImmersion hs hs0 h0),
    ← h0eq, congrArg (fun L ↦ L u) hsmul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_zero, zero_smul, add_zero]

private lemma pullback_comp_mdiff (C : LorentzianCRSubmanifold S g_M ι)
    {σ : Π z : N, TangentSpace I_N z} {x : M} (hσ : MDiffAt (T% σ) (ι x)) :
    PullbackMDiffAt C.isImmersion (fun y ↦ σ (ι y)) x := by
  let s : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ σ (ι y)
  change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N y (s y)) x
  rw [mdifferentiableAt_section]
  exact ((mdifferentiableAt_section (IB := I_N) (F := E_N) (s := σ)).mp hσ).comp x
    (C.isImmersion.mdifferentiableAt x)

private lemma pullback_φ_mdiff_and_cov (C : LorentzianCRSubmanifold S g_M ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M} (hs : PullbackMDiffAt C.isImmersion s x) :
    PullbackMDiffAt C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x ∧
      (S.IsLPCosymplectic → ∀ u : TangentSpace I_M x,
        ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x u =
          S.φ (ι x) (ambientCov C.isImmersion s x u)) := by
  obtain ⟨_, _, _, _⟩ := pullbackBundleInst C
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  let b_N := Module.finBasis ℝ E_N
  have hx : ι x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
  have hpre := C.isImmersion.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (e_N.open_baseSet.mem_nhds hx)
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b_N.coord i (e_N.continuousLinearMapAt ℝ (ι y) (s y))
  have hc (i) : MDiffAt (c i) x :=
    (LinearMap.toContinuousLinearMap (b_N.coord i)).mdifferentiableAt.comp x
      (((mdifferentiableAt_section (IB := I_M) (F := E_N) (E := (immersionMap C.isImmersion :
        M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := s)).mp hs).congr_of_eventuallyEq
        (Filter.Eventually.mono hpre fun y hy ↦ e_N.continuousLinearMapAt_apply_of_mem ℝ hy (s y)))
  have hfrN (i) : MDiffAt (T% (e_N.localFrame b_N i)) (ι x) :=
    ((e_N.contMDiffOn_localFrame_baseSet 1 b_N i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e_N.open_baseSet.mem_nhds hx)
  have hfrN_φ (i) : MDiffAt (T% fun z ↦ S.φ z (e_N.localFrame b_N i z)) (ι x) :=
    S.mdifferentiableAt_φ_apply (hfrN i)
  let fr : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ e_N.localFrame b_N i (ι y)
  let frφ : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ S.φ (ι y) (e_N.localFrame b_N i (ι y))
  have hev : ∀ᶠ y in 𝓝 x, s y = ∑ i, c i y • fr i y := Filter.Eventually.mono hpre fun y hy ↦
    b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hy (s y)
  have hevφ : ∀ᶠ y in 𝓝 x, S.φ (ι y) (s y) = ∑ i, c i y • frφ i y := hev.mono fun y hy ↦ by
    rw [hy, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  have hsφ : PullbackMDiffAt C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x :=
    (MDifferentiableAt.sum_section fun i _ ↦ (hc i).smul_section (I := I_M) (F := E_N)
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
      (pullback_comp_mdiff C (hfrN_φ i))).congr_of_eventuallyEq
      (hevφ.mono fun y hy ↦ congrArg (TotalSpace.mk' E_N y) hy)
  refine ⟨hsφ, fun hcos u ↦ ?_⟩
  have hcov_expand : ∀ (t : Π y : M, TangentSpace I_N (ι y))
      (ht : PullbackMDiffAt C.isImmersion t x)
      (f : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y))
      (hf : ∀ i, PullbackMDiffAt C.isImmersion (f i) x)
      (heqv : ∀ᶠ y in 𝓝 x, t y = ∑ i, c i y • f i y), ambientCov C.isImmersion t x u =
        ∑ i, (c i x • ambientCov C.isImmersion (f i) x u + mvfderiv I_M (c i) x u • f i x) :=
      fun t ht f hf heqv ↦ by
    have hterm (i) : PullbackMDiffAt C.isImmersion (fun y ↦ c i y • f i y) x :=
      (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (hf i)
    have hsum : PullbackMDiffAt C.isImmersion (fun y ↦ ∑ i, c i y • f i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm i
    rw [ambientCov_congr_of_eventuallyEq C.isImmersion ht hsum heqv,
      ambientCov_sum C.isImmersion (fun i _ ↦ hterm i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section C.isImmersion (hc i) (hf i), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
  rw [← sub_eq_zero, hcov_expand _ hsφ frφ (fun i ↦ pullback_comp_mdiff C (hfrN_φ i)) hevφ,
    hcov_expand s hs fr (fun i ↦ pullback_comp_mdiff C (hfrN i)) hev,
    map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, show S.φ (ι x) (fr i x) = frφ i x from rfl,
    add_sub_add_right_eq_sub, ← smul_sub, ambientCov_comp_apply C.isImmersion (hfrN_φ i) u,
    ambientCov_comp_apply C.isImmersion (hfrN i) u, ← S.cov_def, ← S.covDerivPhi_def,
    hcos.covDerivPhi_eq_zero (hfrN i) (mfderiv I_M I_N ι x u), smul_zero]

/-- Differentiability of `y ↦ φ(s y)` for a differentiable pullback section `s`. -/
theorem mdifferentiableAt_φ_pullback (C : LorentzianCRSubmanifold S g_M ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M} (hs : PullbackMDiffAt C.isImmersion s x) :
    PullbackMDiffAt C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x := (pullback_φ_mdiff_and_cov C hs).1

/-- Differentiability of `y ↦ C.tanPhiN y (s y)` for a differentiable pullback section `s`. -/
theorem mdifferentiableAt_tanPhiN_apply (C : LorentzianCRSubmanifold S g_M ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M} (hs : PullbackMDiffAt C.isImmersion s x) :
    MDiffAt (T% fun y ↦ C.tanPhiN y (s y)) x :=
  mdifferentiableAt_tangentRetract_apply C.isImmersion (mdifferentiableAt_φ_pullback C hs)

/-- Differentiability of `y ↦ C.normPhiN y (s y)` for a differentiable pullback section `s`. -/
theorem mdifferentiableAt_normPhiN_apply (C : LorentzianCRSubmanifold S g_M ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M} (hs : PullbackMDiffAt C.isImmersion s x) :
    PullbackMDiffAt C.isImmersion (fun y ↦ C.normPhiN y (s y)) x := by
  obtain ⟨_, _, _⟩ := lpAmbientInsts I_M M
  obtain ⟨_, _, _, _⟩ := pullbackBundleInst C
  refine (mdifferentiableAt_sub_section (mdifferentiableAt_φ_pullback C hs)
    (mdifferentiableAt_mfderiv_pullback C.isImmersion
      (mdifferentiableAt_tanPhiN_apply C hs))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' E_N y)
      (sub_eq_of_eq_add' (C.mfderiv_tanPhiN_add_normPhiN y (s y)).symm).symm)

/-- In an LP-cosymplectic manifold, `∇̄_u (φ s) = φ (∇̄_u s)` for a pullback section `s`. -/
theorem ambientCov_φ_pullback_eq (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M} (hs : PullbackMDiffAt C.isImmersion s x)
    (u : TangentSpace I_M x) :
    ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x u =
      S.φ (ι x) (ambientCov C.isImmersion s x u) := (pullback_φ_mdiff_and_cov C hs).2 hcos u

/-- In an LP-cosymplectic CR-submanifold, `∇̄_u (dι ξ_tan) = 0`. -/
theorem ambientCov_mfderiv_ξ_tan_eq_zero (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (x : M) (u : TangentSpace I_M x) :
    ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y)) x u = 0 := by
  rw [show (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y)) = fun y ↦ S.ξ (ι y) from
      funext fun y ↦ C.mfderiv_ξ_tan y,
    ambientCov_comp_apply C.isImmersion (S.mdifferentiableAt_ξ (ι x)) u, ← S.cov_def,
    hcos.cov_ξ_eq_zero]

/-- In an LP-cosymplectic CR-submanifold, `ξ_tan` is parallel: `∇_u ξ_tan = 0`. -/
theorem leviCivitaConnection_ξ_tan_eq_zero (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (x : M) (u : TangentSpace I_M x) :
    g_M.leviCivitaConnection C.ξ_tan x u = 0 := by
  have htr := congrArg (tangentRetract g_M S.metric ι x)
    (ambientCov_mfderiv_eq_add_sff C.isImmersion (C.mdifferentiableAt_ξ_tan x) u)
  rwa [ambientCov_mfderiv_ξ_tan_eq_zero C hcos x u, map_zero, map_add,
    tangentRetract_mfderiv C.isImmersion, tangentRetract_apply_of_mem_normalSpace g_M x
      (sff_mem_normalSpace C.isImmersion x _ _), add_zero, eq_comm] at htr

/-- In an LP-cosymplectic CR-submanifold, `h(u, ξ_tan x) = 0` for all `u ∈ T_x M`. -/
theorem sff_ξ_tan_eq_zero_of_isLPCosymplectic (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (x : M) (u : TangentSpace I_M x) :
    sff g_M S.metric ι C.isImmersion x u (C.ξ_tan x) = 0 := by
  have hgauss := ambientCov_mfderiv_eq_add_sff C.isImmersion (C.mdifferentiableAt_ξ_tan x) u
  rwa [ambientCov_mfderiv_ξ_tan_eq_zero C hcos x u, leviCivitaConnection_ξ_tan_eq_zero C hcos x u,
    map_zero, zero_add, eq_comm] at hgauss

/-- Symmetric form `h(ξ_tan x, u) = 0` in an LP-cosymplectic CR-submanifold. -/
theorem sff_ξ_tan_left_eq_zero_of_isLPCosymplectic (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (x : M) (u : TangentSpace I_M x) :
    sff g_M S.metric ι C.isImmersion x (C.ξ_tan x) u = 0 := by
  rw [sff_symm]; exact sff_ξ_tan_eq_zero_of_isLPCosymplectic C hcos x u

/-- Tangential decomposition `(2.20)`–`(2.21)`: `(∇̄_u P) Y = A_{Q Y} u + B h(u, Y)`. -/
theorem covDerivTanPhi_eq_of_isLPCosymplectic (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    C.covDerivTanPhi Y x u = shapeOp C.isImmersion x (C.normPhi x (Y x)) u +
      C.tanPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) := by
  have h0 := C.ambientCov_φ_sub_eq_of_covDerivPhi_tensor hY u (0 : _ →ₗ[ℝ] _)
    fun _ hZ ↦ hcos.covDerivPhi_eq_zero hZ _
  have htr := C.tangentRetract_covDerivPhi_eq hY u
  rw [h0, LinearMap.zero_apply, map_zero] at htr
  exact eq_add_of_sub_eq' (eq_of_sub_eq_zero htr.symm)

/-- Normal decomposition `(2.22)`: `(∇̄_u Q) Y + h(u, P Y) = C h(u, Y)`. -/
theorem covDerivNormPhi_eq_of_isLPCosymplectic (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    C.covDerivNormPhi Y x u + sff g_M S.metric ι C.isImmersion x u (C.tanPhi x (Y x)) =
      C.normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) := by
  have h0 := C.ambientCov_φ_sub_eq_of_covDerivPhi_tensor hY u (0 : _ →ₗ[ℝ] _)
    fun _ hZ ↦ hcos.covDerivPhi_eq_zero hZ _
  have hnp := C.normalProj_covDerivPhi_eq hY u
  rw [h0, LinearMap.zero_apply, map_zero] at hnp; exact eq_of_sub_eq_zero hnp.symm

private lemma vert_section_tanPhi_cov_eq (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) {U : Set M} (hU : IsOpen U)
    {Z : Π y : M, TangentSpace I_M y} (hZ : MDiff[U] (T% Z))
    (hZD : ∀ y ∈ U, Z y ∈ C.vert y) {x : M} (hx : x ∈ U) (u : TangentSpace I_M x) :
    -C.tanPhi x (g_M.leviCivitaConnection Z x u) =
      shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) u +
        C.tanPhiN x (sff g_M S.metric ι C.isImmersion x u (Z x)) := by
  have hZ_at := (hZ x hx).mdifferentiableAt (hU.mem_nhds hx)
  have heqZ : ∀ᶠ y in 𝓝 x, C.tanPhi y (Z y) = 0 :=
    Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ C.tanPhi_of_mem_vert (hZD y hy)
  have h25 := covDerivTanPhi_eq_of_isLPCosymplectic C hcos hZ_at u
  have hnZ := leviCivitaConnection_eq_zero_of_eventuallyEq_zero g_M
    (C.mdifferentiableAt_tanPhi_apply hZ_at) heqZ u
  rwa [covDerivTanPhi_apply_eq, hnZ, zero_sub, C.normPhi_of_mem_vert (hZD x hx)] at h25

private lemma vert_section_cov_tanPhi_eq (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) {U : Set M} (hU : IsOpen U)
    {Z : Π y : M, TangentSpace I_M y} (hZ : MDiff[U] (T% Z))
    (hZD : ∀ y ∈ U, Z y ∈ C.vert y) {x : M} (hx : x ∈ U) (u : TangentSpace I_M x)
    {v : TangentSpace I_M x} (hv : v ∈ C.horiz x) :
    -g_M x (g_M.leviCivitaConnection Z x u) (C.tanPhi x v) =
      S.metric (ι x) (sff g_M S.metric ι C.isImmersion x u v)
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
  have hpair := congrArg (fun a ↦ g_M x a v) (vert_section_tanPhi_cov_eq C hcos hU hZ hZD hx u)
  simp only [map_neg, neg_apply, map_add, add_apply, apply_shapeOp_apply] at hpair
  have hB0 : g_M x (C.tanPhiN x (sff g_M S.metric ι C.isImmersion x u (Z x))) v = 0 := by
    rw [g_M.apply_comm]
    exact C.orthogonal x hv (C.tanPhiN_mem_vert (sff_mem_normalSpace C.isImmersion x _ _))
  rwa [hB0, add_zero, C.metric_tanPhi_left] at hpair

private lemma ambientCov_norm_decomp_of_mixedTotallyGeodesic
    (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hmtg : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    {Nvec : Π y : M, TangentSpace I_N (ι y)} {x : M} (hN : PullbackMDiffAt C.isImmersion Nvec x)
    (hN_orth : ∀ᶠ y in 𝓝 x, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    mfderiv I_M I_N ι x (g_M.leviCivitaConnection (fun y ↦ C.tanPhiN y (Nvec y)) x u -
        shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u) +
      normalCov C.isImmersion (fun y ↦ C.normPhiN y (Nvec y)) x u =
      mfderiv I_M I_N ι x (-C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) +
        C.tanPhiN x (normalCov C.isImmersion Nvec x u)) +
      C.normPhiN x (normalCov C.isImmersion Nvec x u) := by
  have heq := ambientCov_φ_pullback_eq C hcos hN u
  have hB := mdifferentiableAt_tanPhiN_apply C hN
  have hC := mdifferentiableAt_normPhiN_apply C hN
  have hBC : PullbackMDiffAt C.isImmersion
      (fun y ↦ mfderiv I_M I_N ι y (C.tanPhiN y (Nvec y)) + C.normPhiN y (Nvec y)) x :=
    mdifferentiableAt_add_section (mdifferentiableAt_mfderiv_pullback C.isImmersion hB) hC
  have hlhs_congr := ambientCov_congr_of_eventuallyEq C.isImmersion
    (mdifferentiableAt_φ_pullback C hN) hBC
    (Filter.Eventually.of_forall fun y ↦ (C.mfderiv_tanPhiN_add_normPhiN y (Nvec y)).symm)
  have hlhs_add := ambientCov_add C.isImmersion
    (mdifferentiableAt_mfderiv_pullback C.isImmersion hB) hC
  have hA_horiz : shapeOp C.isImmersion x (Nvec x) u ∈ C.horiz x :=
    (C.mem_horiz_iff_forall_vert _).2 fun v hv ↦ by
      rw [apply_shapeOp_apply, hmtg x hu hv, map_zero, zero_apply]
  rw [congrArg (fun L ↦ L u) hlhs_congr, congrArg (fun L ↦ L u) hlhs_add, add_apply,
    ambientCov_mfderiv_eq_add_sff C.isImmersion hB u,
    hmtg x hu (C.tanPhiN_mem_vert hN_orth.self_of_nhds), add_zero,
    ambientCov_normal_eq C.isImmersion hC
      (Filter.Eventually.of_forall fun y ↦ C.normPhiN_mem_normalSpace y (Nvec y)) u,
    ambientCov_normal_eq C.isImmersion hN hN_orth u, map_add, map_neg,
    ← C.mfderiv_tanPhi_add_normPhi x (shapeOp C.isImmersion x (Nvec x) u),
    C.normPhi_of_mem_horiz hA_horiz, add_zero,
    ← C.mfderiv_tanPhiN_add_normPhiN x (normalCov C.isImmersion Nvec x u)] at heq
  rw [map_sub, map_add, map_neg, sub_eq_add_neg, add_assoc, heq]; abel

/-- True normal half of Theorem 2.2.3: in a mixed totally geodesic CR-submanifold of an
LP-cosymplectic manifold, `∇^⊥_X (C N) = C (∇^⊥_X N)` for `X ∈ D`. -/
theorem normalCov_normPhiN (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hmtg : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    {Nvec : Π y : M, TangentSpace I_N (ι y)} {x : M} (hN : PullbackMDiffAt C.isImmersion Nvec x)
    (hN_orth : ∀ᶠ y in 𝓝 x, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    normalCov C.isImmersion (fun y ↦ C.normPhiN y (Nvec y)) x u =
      C.normPhiN x (normalCov C.isImmersion Nvec x u) := by
  have hp := congrArg (normalProj g_M S.metric ι x)
    (ambientCov_norm_decomp_of_mixedTotallyGeodesic C hcos hmtg hN hN_orth hu)
  rwa [map_add, map_add, normalProj_apply_mfderiv C.isImmersion,
    normalProj_apply_mfderiv C.isImmersion, zero_add, zero_add,
    normalProj_apply_of_mem_normalSpace g_M x (normalCov_mem_normalSpace C.isImmersion _ x u),
    normalProj_apply_of_mem_normalSpace g_M x (C.normPhiN_mem_normalSpace x _)] at hp

/-- Unprojected tangential shape-operator correction in Theorem 2.2.3:
`A_{C N} X - P_φ (A_N X) = ∇_X (B N) - B (∇^⊥_X N)` for `X ∈ D`. -/
theorem shapeOp_normPhiN_sub_tanPhi_shapeOp_full
    (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hmtg : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    {Nvec : Π y : M, TangentSpace I_N (ι y)} {x : M} (hN : PullbackMDiffAt C.isImmersion Nvec x)
    (hN_orth : ∀ᶠ y in 𝓝 x, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u -
        C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) =
      g_M.leviCivitaConnection (fun y ↦ C.tanPhiN y (Nvec y)) x u -
        C.tanPhiN x (normalCov C.isImmersion Nvec x u) := by
  have hp := congrArg (tangentRetract g_M S.metric ι x)
    (ambientCov_norm_decomp_of_mixedTotallyGeodesic C hcos hmtg hN hN_orth hu)
  rw [map_add, map_add, tangentRetract_mfderiv C.isImmersion, tangentRetract_mfderiv C.isImmersion,
    tangentRetract_apply_of_mem_normalSpace g_M x (normalCov_mem_normalSpace C.isImmersion _ x u),
    tangentRetract_apply_of_mem_normalSpace g_M x (C.normPhiN_mem_normalSpace x _),
    add_zero, add_zero] at hp
  rw [← sub_eq_zero, show shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u -
      C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) -
      (g_M.leviCivitaConnection (fun y ↦ C.tanPhiN y (Nvec y)) x u -
        C.tanPhiN x (normalCov C.isImmersion Nvec x u)) =
      -(g_M.leviCivitaConnection (fun y ↦ C.tanPhiN y (Nvec y)) x u -
        shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u) +
      (-C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) +
        C.tanPhiN x (normalCov C.isImmersion Nvec x u)) from by abel, hp, neg_add_cancel]

/-- Sharp `D`-projected tangential relation replacing `A_{φ N} X = φ A_N X` of Theorem 2.2.3:
`A_{C N} X - P_φ (A_N X) = P (∇_X (B N))` for `X ∈ D`. -/
theorem shapeOp_normPhiN_sub_tanPhi_shapeOp
    (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hmtg : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    {Nvec : Π y : M, TangentSpace I_N (ι y)} {x : M} (hN : PullbackMDiffAt C.isImmersion Nvec x)
    (hN_orth : ∀ᶠ y in 𝓝 x, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u -
        C.tanPhi x (shapeOp C.isImmersion x (Nvec x) u) =
      C.projH x (g_M.leviCivitaConnection (fun y ↦ C.tanPhiN y (Nvec y)) x u) := by
  have hfull := congrArg (C.projH x)
    (shapeOp_normPhiN_sub_tanPhi_shapeOp_full C hcos hmtg hN hN_orth hu)
  have hA1 : shapeOp C.isImmersion x (C.normPhiN x (Nvec x)) u ∈ C.horiz x :=
    (C.mem_horiz_iff_forall_vert _).2 fun v hv ↦ by
      rw [apply_shapeOp_apply, hmtg x hu hv, map_zero, zero_apply]
  rwa [map_sub, map_sub, C.projH_of_mem hA1, C.projH_of_mem (C.tanPhi_mem_horiz x _),
    C.projH_of_mem_vert (C.tanPhiN_mem_vert (normalCov_mem_normalSpace C.isImmersion Nvec x u)),
    sub_zero] at hfull

end Structural

/-! ### 2. Totally Geodesic, Umbilic, and Mixed Totally Geodesic Characterizations -/

section AlgebraicChar

/-- **Proposition 2.2.1** (`L485`): `M` is `D`-totally geodesic iff `A_N X ∈ D^⊥` for `X ∈ D`. -/
theorem prop_2_2_1 (C : LorentzianCRSubmanifold S g_M ι) :
    IsDistribTotallyGeodesic C.isImmersion C.horiz ↔ ∀ (x : M) (Nvec : TangentSpace I_N (ι x)),
      Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
      ∀ u ∈ C.horiz x, shapeOp C.isImmersion x Nvec u ∈ C.vert x :=
  ⟨fun hD x _ _ _ hu ↦ (C.mem_vert_iff_forall_horiz _).2 fun _ hv ↦ by
      rw [apply_shapeOp_right, hD x hv hu, map_zero, zero_apply],
    fun hA x u v hu hv ↦ eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ by
      rw [← apply_shapeOp_apply, g_M.apply_comm]; exact C.orthogonal x hv (hA x Nvec hN u hu)⟩

/-- **Proposition 2.2.2** (`L490`): `M` is `D^⊥`-totally geodesic iff `A_N X ∈ D` for `X ∈ D^⊥`. -/
theorem prop_2_2_2 (C : LorentzianCRSubmanifold S g_M ι) :
    IsDistribTotallyGeodesic C.isImmersion C.vert ↔ ∀ (x : M) (Nvec : TangentSpace I_N (ι x)),
      Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
      ∀ u ∈ C.vert x, shapeOp C.isImmersion x Nvec u ∈ C.horiz x :=
  ⟨fun hDp x _ _ _ hu ↦ (C.mem_horiz_iff_forall_vert _).2 fun _ hv ↦ by
      rw [apply_shapeOp_apply, hDp x hu hv, map_zero, zero_apply],
    fun hA x u v hu hv ↦ eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ by
      rw [← apply_shapeOp_apply]; exact C.orthogonal x (hA x Nvec hN u hu) hv⟩

private lemma distribTotallyGeodesic_of_distribUmbilic_of_xi_mem
    (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)}
    (humb : IsDistribUmbilic C.isImmersion D) (hξ : ∀ x : M, C.ξ_tan x ∈ D x) :
    IsDistribTotallyGeodesic C.isImmersion D := fun x _ _ hu hv ↦ by
  obtain ⟨L, _, hL⟩ := humb x; have hξξ := hL (hξ x) (hξ x)
  rw [sff_ξ_tan_eq_zero_of_isLPCosymplectic C hcos x, C.metric_ξ_tan_ξ_tan x, neg_one_smul,
    eq_comm, neg_eq_zero] at hξξ
  rw [hL hu hv, hξξ, smul_zero]

/-- **Proposition 2.2.3 (Part 1)** (`L540`): `D`-umbilic + `ξ`-horizontal ⇒ `D`-totally
geodesic. -/
theorem prop_2_2_3_part1 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (humb : IsDistribUmbilic C.isImmersion C.horiz) (hξ : C.IsXiHorizontal) :
    IsDistribTotallyGeodesic C.isImmersion C.horiz :=
  distribTotallyGeodesic_of_distribUmbilic_of_xi_mem C hcos humb hξ

/-- **Proposition 2.2.3 (Part 2, sharp repair)** (`L540`): `D^⊥`-umbilic + `ξ`-vertical ⇒
`D^⊥`-totally geodesic. -/
theorem prop_2_2_3_part2_repaired (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (humb : IsDistribUmbilic C.isImmersion C.vert)
    (hξ : C.IsXiVertical) : IsDistribTotallyGeodesic C.isImmersion C.vert :=
  distribTotallyGeodesic_of_distribUmbilic_of_xi_mem C hcos humb hξ

/-- **Lemma 2.2.1** (`L545`): `M` is mixed totally geodesic iff `A_N(D) ⊆ D` and
`A_N(D^⊥) ⊆ D^⊥` for all normal `N`. -/
theorem lem_2_2_1 (C : LorentzianCRSubmanifold S g_M ι) :
    IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert ↔
      ∀ (x : M) (Nvec : TangentSpace I_N (ι x)), Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
        (∀ u ∈ C.horiz x, shapeOp C.isImmersion x Nvec u ∈ C.horiz x) ∧
          (∀ v ∈ C.vert x, shapeOp C.isImmersion x Nvec v ∈ C.vert x) :=
  ⟨fun hmtg x _ _ ↦ ⟨fun _ hu ↦ (C.mem_horiz_iff_forall_vert _).2 fun _ hv ↦ by
        rw [apply_shapeOp_apply, hmtg x hu hv, map_zero, zero_apply],
      fun _ hv ↦ (C.mem_vert_iff_forall_horiz _).2 fun _ hu ↦ by
        rw [apply_shapeOp_right, hmtg x hu hv, map_zero, zero_apply]⟩,
    fun hA x u v hu hv ↦ eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ by
      rw [← apply_shapeOp_apply]; exact C.orthogonal x ((hA x Nvec hN).1 u hu) hv⟩

end AlgebraicChar

/-! ### 3. Integrability, Leaves, and Contact CR-Products -/

section LeavesAndProducts

/-- **Theorem 2.2.2 (Part 1)** (`L495`): In a `ξ`-horizontal CR-submanifold, `D` is integrable
iff `h(X, φ Y) = h(Y, φ X)` for all `X, Y ∈ D`. -/
theorem thm_2_2_2_part1 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hξ : C.IsXiHorizontal) : TauCeti.IsInvolutiveDistribution I_M C.horiz ↔
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
        sff g_M S.metric ι C.isImmersion x u (C.tanPhi x v) =
          sff g_M S.metric ι C.isImmersion x v (C.tanPhi x u) := by
  have hnorm_zero_iff (x : M) (w : TangentSpace I_M x) : C.normPhi x w = 0 ↔ w ∈ C.horiz x := by
    refine ⟨fun hw0 ↦ ?_, fun hw ↦ C.normPhi_of_mem_horiz hw⟩
    have hv0 := congrArg (C.normPhi x) (C.projH_add_projV x w)
    rw [map_add, C.normPhi_of_mem_horiz (C.projH_mem x w), zero_add, hw0,
      C.normPhi_of_mem_vert (C.projV_mem x w)] at hv0
    have hφ2 := congrArg (S.φ (ι x)) hv0
    have hη : S.η (ι x) (mfderiv I_M I_N ι x (C.projV x w)) = 0 :=
      (C.η_tan_eq_η x _).symm ▸ hξ.η_tan_of_mem_vert (C.projV_mem x w)
    rw [S.φ_apply_φ, hη, zero_smul, add_zero, map_zero] at hφ2
    rw [← C.projH_add_projV x w, C.isImmersion.mfderiv_injective x (hφ2.trans (map_zero _).symm),
      add_zero]
    exact C.projH_mem x w
  have hbracket_eq : ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π y : M, TangentSpace I_M y⦄,
      MDiff[U] (T% X) → MDiff[U] (T% Y) →
      (∀ y ∈ U, X y ∈ C.horiz y) → (∀ y ∈ U, Y y ∈ C.horiz y) → ∀ x ∈ U,
        sff g_M S.metric ι C.isImmersion x (X x) (C.tanPhi x (Y x)) -
          sff g_M S.metric ι C.isImmersion x (Y x) (C.tanPhi x (X x)) =
          C.normPhi x (mlieBracket I_M X Y x) := fun U hU X Y hX hY hXD hYD x hx ↦ by
    have hX_at := (hX x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hY_at := (hY x hx).mdifferentiableAt (hU.mem_nhds hx)
    have h22 (A : Π y : M, TangentSpace I_M y) (hA : MDiffAt (T% A) x)
        (hAD : ∀ y ∈ U, A y ∈ C.horiz y) (v : TangentSpace I_M x) :
        sff g_M S.metric ι C.isImmersion x v (C.tanPhi x (A x)) =
          C.normPhiN x (sff g_M S.metric ι C.isImmersion x v (A x)) +
            C.normPhi x (g_M.leviCivitaConnection A x v) := by
      have heqA : ∀ᶠ y in 𝓝 x, C.normPhi y (A y) = 0 :=
        Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ C.normPhi_of_mem_horiz (hAD y hy)
      have hcov := covDerivNormPhi_eq_of_isLPCosymplectic C hcos hA v
      have hn : normalCov C.isImmersion (fun y ↦ C.normPhi y (A y)) x v = 0 := by
        rw [normalCov_def, ambientCov_eq_zero_of_eventuallyEq_zero C
          (C.mdifferentiableAt_normPhi_apply hA) heqA v, map_zero]
      rw [covDerivNormPhi_apply_eq, hn, zero_sub] at hcov
      exact eq_add_of_sub_eq' (by rw [← hcov]; abel)
    have htor := g_M.isLeviCivitaConnection_leviCivitaConnection.torsion
    rw [CovariantDerivative.torsion_eq_zero_iff] at htor
    rw [← htor hX_at hY_at, map_sub, h22 Y hY_at hYD (X x), h22 X hX_at hXD (Y x),
      sff_symm C.isImmersion x (Y x) (X x)]; abel
  refine ⟨fun hinv x u v hu hv ↦ ?_, fun hsff ↦ ?_⟩
  · obtain ⟨U₁, hU₁, hx₁, X, hX, hXD, hXx⟩ := C.exists_contMDiffOn_horiz hu
    obtain ⟨U₂, hU₂, hx₂, Y, hY, hYD, hYx⟩ := C.exists_contMDiffOn_horiz hv
    have hXm : MDiff[U₁ ∩ U₂] (T% X) := (hX.mono inter_subset_left).mdifferentiableOn (by simp)
    have hYm : MDiff[U₁ ∩ U₂] (T% Y) := (hY.mono inter_subset_right).mdifferentiableOn (by simp)
    have hbr := hbracket_eq (hU₁.inter hU₂) hXm hYm (fun y hy ↦ hXD y hy.1)
      (fun y hy ↦ hYD y hy.2) x ⟨hx₁, hx₂⟩
    have hmem := (TauCeti.isInvolutiveDistribution_iff.mp hinv) (hU₁.inter hU₂) hXm hYm
      (fun y hy ↦ hXD y hy.1) (fun y hy ↦ hYD y hy.2) x ⟨hx₁, hx₂⟩
    rw [C.normPhi_of_mem_horiz hmem, sub_eq_zero] at hbr; rwa [hXx, hYx] at hbr
  · rw [TauCeti.isInvolutiveDistribution_iff]
    intro U hU X Y hX hY hXD hYD x hx
    rw [← hnorm_zero_iff x _, ← hbracket_eq hU hX hY hXD hYD x hx, sub_eq_zero]
    exact hsff x (hXD x hx) (hYD x hx)

/-- **Theorem 2.2.2 (Part 2)** (`L496`): In a `ξ`-vertical CR-submanifold, `D^⊥` is integrable
iff `A_{φ Y} X = A_{φ X} Y` for all `X, Y ∈ D^⊥`. -/
theorem thm_2_2_2_part2 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hξ : C.IsXiVertical) : TauCeti.IsInvolutiveDistribution I_M C.vert ↔
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.vert x →
        shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u =
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x u)) v := by
  have htan_zero_iff (x : M) (w : TangentSpace I_M x) : C.tanPhi x w = 0 ↔ w ∈ C.vert x := by
    refine ⟨fun hw0 ↦ ?_, fun hw ↦ C.tanPhi_of_mem_vert hw⟩
    have hh0 := congrArg (C.tanPhi x) (C.projH_add_projV x w)
    rw [map_add, C.tanPhi_of_mem_vert (C.projV_mem x w), add_zero, hw0] at hh0
    have hhh : C.projH x w = 0 := by
      rw [← hξ.tanPhi_tanPhi_of_mem_horiz (C.projH_mem x w), hh0, map_zero]
    rw [← C.projH_add_projV x w, hhh, zero_add]; exact C.projV_mem x w
  have hbracket_eq : ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π y : M, TangentSpace I_M y⦄,
      MDiff[U] (T% X) → MDiff[U] (T% Y) →
      (∀ y ∈ U, X y ∈ C.vert y) → (∀ y ∈ U, Y y ∈ C.vert y) → ∀ x ∈ U,
        shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x (X x))) (Y x) -
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x (Y x))) (X x) =
          C.tanPhi x (mlieBracket I_M X Y x) := fun U hU X Y hX hY hXD hYD x hx ↦ by
    have h25_XY := vert_section_tanPhi_cov_eq C hcos hU hY hYD hx (X x)
    have h25_YX := vert_section_tanPhi_cov_eq C hcos hU hX hXD hx (Y x)
    have htor := g_M.isLeviCivitaConnection_leviCivitaConnection.torsion
    rw [CovariantDerivative.torsion_eq_zero_iff] at htor
    rw [← htor ((hX x hx).mdifferentiableAt (hU.mem_nhds hx))
      ((hY x hx).mdifferentiableAt (hU.mem_nhds hx)), map_sub,
      eq_sub_of_add_eq h25_YX.symm, eq_sub_of_add_eq h25_XY.symm,
      sff_symm C.isImmersion x (Y x) (X x)]; abel
  refine ⟨fun hinv x u v hu hv ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨U₁, hU₁, hx₁, X, hX, hXD, hXx⟩ := C.exists_contMDiffOn_vert hu
    obtain ⟨U₂, hU₂, hx₂, Y, hY, hYD, hYx⟩ := C.exists_contMDiffOn_vert hv
    have hXm : MDiff[U₁ ∩ U₂] (T% X) := (hX.mono inter_subset_left).mdifferentiableOn (by simp)
    have hYm : MDiff[U₁ ∩ U₂] (T% Y) := (hY.mono inter_subset_right).mdifferentiableOn (by simp)
    have hbr := hbracket_eq (hU₁.inter hU₂) hXm hYm (fun y hy ↦ hXD y hy.1)
      (fun y hy ↦ hYD y hy.2) x ⟨hx₁, hx₂⟩
    have hmem := (TauCeti.isInvolutiveDistribution_iff.mp hinv) (hU₁.inter hU₂) hXm hYm
      (fun y hy ↦ hXD y hy.1) (fun y hy ↦ hYD y hy.2) x ⟨hx₁, hx₂⟩
    rw [C.tanPhi_of_mem_vert hmem, sub_eq_zero] at hbr; rw [hXx, hYx] at hbr; exact hbr.symm
  · rw [TauCeti.isInvolutiveDistribution_iff]
    intro U hU X Y hX hY hXD hYD x hx
    rw [← htan_zero_iff x _, ← hbracket_eq hU hX hY hXD hYD x hx, sub_eq_zero]
    exact hA x (hYD x hx) (hXD x hx)

/-- **Theorem 2.2.2 (Combined)** (`L495`): both parts of Theorem 2.2.2 packaged together. -/
theorem thm_2_2_2 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic) :
    (C.IsXiHorizontal →
      (TauCeti.IsInvolutiveDistribution I_M C.horiz ↔
        ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
          sff g_M S.metric ι C.isImmersion x u (C.tanPhi x v) =
            sff g_M S.metric ι C.isImmersion x v (C.tanPhi x u))) ∧
    (C.IsXiVertical →
      (TauCeti.IsInvolutiveDistribution I_M C.vert ↔
        ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.vert x →
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u =
            shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x u)) v)) :=
  ⟨fun hξ ↦ thm_2_2_2_part1 C hcos hξ, fun hξ ↦ thm_2_2_2_part2 C hcos hξ⟩

/-- **Equation `(1.44)` repaired for LP-cosymplectic manifolds**: in a foliate `ξ`-horizontal
CR-submanifold of an LP-cosymplectic manifold, `φ² X = X + η(X) ξ` and `h(ξ, ·) = 0` yield
`h(P_φ X, P_φ Y) = h(X, Y)` (positive sign, rather than `-h(X, Y)`). -/
theorem sff_tanPhi_tanPhi_of_foliate_of_isLPCosymplectic (C : LorentzianCRSubmanifold S g_M ι)
    (hcos : S.IsLPCosymplectic) (hfol : TauCeti.IsInvolutiveDistribution I_M C.horiz)
    (hξ : C.IsXiHorizontal) (x : M) {u v : TangentSpace I_M x}
    (hu : u ∈ C.horiz x) (hv : v ∈ C.horiz x) :
    sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) (C.tanPhi x v) =
      sff g_M S.metric ι C.isImmersion x u v := by
  have hsymm := (thm_2_2_2_part1 C hcos hξ).mp hfol
  rw [hsymm x (C.tanPhi_mem_horiz x u) hv, sff_symm C.isImmersion,
    C.tanPhi_tanPhi_of_mem_horiz hu, ← sffBilin_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, sffBilin_apply, sffBilin_apply,
    sff_ξ_tan_left_eq_zero_of_isLPCosymplectic C hcos x v, smul_zero, add_zero]

/-- **Proposition 2.2.4** (`L553`): In a foliate `ξ`-horizontal mixed totally geodesic
CR-submanifold, `φ A_N X = A_N φ X` for `X ∈ D`. -/
theorem prop_2_2_4 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hfol : TauCeti.IsInvolutiveDistribution I_M C.horiz) (hξ : C.IsXiHorizontal)
    (hmtg : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    (x : M) (Nvec : TangentSpace I_N (ι x)) (hN : Nvec ∈ normalSpace (I_M := I_M) S.metric ι x)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.tanPhi x (shapeOp C.isImmersion x Nvec u) =
      shapeOp C.isImmersion x Nvec (C.tanPhi x u) := by
  have hL := C.tanPhi_mem_horiz x (shapeOp C.isImmersion x Nvec u)
  have hR := (lem_2_2_1 C |>.mp hmtg x Nvec hN).1 _ (C.tanPhi_mem_horiz x u)
  refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun v ↦ ?_)
  change g_M x (C.tanPhi x (shapeOp C.isImmersion x Nvec u) -
    shapeOp C.isImmersion x Nvec (C.tanPhi x u)) v = 0
  rw [← C.projH_add_projV x v, map_add,
    C.orthogonal x ((C.horiz x).sub_mem hL hR) (C.projV_mem x v), add_zero, map_sub, sub_apply,
    sub_eq_zero, C.metric_tanPhi_left, apply_shapeOp_apply, apply_shapeOp_apply,
    sff_symm C.isImmersion x (C.tanPhi x u) (C.projH x v),
    (thm_2_2_2_part1 C hcos hξ).mp hfol x hu (C.projH_mem x v)]

/-- **Theorem 2.2.4** (`L558`): In a `ξ`-horizontal CR-submanifold, the leaf of `D` is totally
geodesic in `M` iff `g(h(D, D), φ D^⊥) = 0`. -/
theorem thm_2_2_4 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hξ : C.IsXiHorizontal) : IsDistribLeafTotallyGeodesic g_M C.horiz ↔
      ∀ (x : M) {u v w : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x → w ∈ C.vert x →
        S.metric (ι x) (sff g_M S.metric ι C.isImmersion x u v)
          (S.φ (ι x) (mfderiv I_M I_N ι x w)) = 0 := by
  refine ⟨fun hleaf x u v w hu hv hw ↦ ?_, fun h0 U hU X Y hX hY hXD hYD x hx ↦ ?_⟩
  · obtain ⟨U₁, hU₁, hx₁, X, hX, hXD, hXx⟩ := C.exists_contMDiffOn_horiz hu
    obtain ⟨U₂, hU₂, hx₂, W, hW, hWD, hWx⟩ := C.exists_contMDiffOn_horiz (C.tanPhi_mem_horiz x v)
    obtain ⟨U₃, hU₃, hx₃, Z, hZ, hZD, hZx⟩ := C.exists_contMDiffOn_vert hw
    let U := U₁ ∩ (U₂ ∩ U₃)
    have hU : IsOpen U := hU₁.inter (hU₂.inter hU₃)
    have hX_md : MDiff[U] (T% X) := (hX.mono inter_subset_left).mdifferentiableOn (by simp)
    have hW_md : MDiff[U] (T% W) :=
      (hW.mono (inter_subset_right.trans inter_subset_left)).mdifferentiableOn (by simp)
    have hZ_md : MDiff[U] (T% Z) :=
      (hZ.mono (inter_subset_right.trans inter_subset_right)).mdifferentiableOn (by simp)
    have hid := vert_section_cov_tanPhi_eq C hcos hU hZ_md (fun y hy ↦ hZD y hy.2.2)
      ⟨hx₁, hx₂, hx₃⟩ (X x) hv
    have hZW0 : (fun y ↦ g_M y (Z y) (W y)) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hU.mem_nhds ⟨hx₁, hx₂, hx₃⟩) fun y hy ↦ by
        change g_M y (Z y) (W y) = 0; rw [g_M.apply_comm]
        exact C.orthogonal y (hWD y hy.2.1) (hZD y hy.2.2)
    have hmet := g_M.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      ((hZ_md x ⟨hx₁, hx₂, hx₃⟩).mdifferentiableAt (hU.mem_nhds ⟨hx₁, hx₂, hx₃⟩))
      ((hW_md x ⟨hx₁, hx₂, hx₃⟩).mdifferentiableAt (hU.mem_nhds ⟨hx₁, hx₂, hx₃⟩)) u
    rw [hZW0.mvfderiv_eq, mvfderiv_zero, zero_apply] at hmet
    have hleaf_W : g_M.leviCivitaConnection W x u ∈ C.horiz x := hXx ▸ hleaf hU hX_md hW_md
      (fun y hy ↦ hXD y hy.1) (fun y hy ↦ hWD y hy.2.1) x ⟨hx₁, hx₂, hx₃⟩
    have hZW_orth : g_M x (Z x) (g_M.leviCivitaConnection W x u) = 0 := by
      rw [g_M.apply_comm]; exact C.orthogonal x hleaf_W (hZx ▸ hw)
    rw [hWx, hZW_orth, add_zero] at hmet; rw [hXx, hZx] at hid; rw [← hid, ← hmet, neg_zero]
  · rw [C.mem_horiz_iff_forall_vert]
    intro w hw
    have hY_at := (hY x hx).mdifferentiableAt (hU.mem_nhds hx)
    have h_φ_eq : S.metric (ι x)
        (S.φ (ι x) (ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (Y y)) x (X x)))
        (S.φ (ι x) (mfderiv I_M I_N ι x w)) = g_M x (g_M.leviCivitaConnection Y x (X x)) w := by
      rw [S.metric_φ_φ', ← C.η_tan_eq_η, hξ.η_tan_of_mem_vert hw, mul_zero, add_zero,
        ambientCov_mfderiv_eq_add_sff C.isImmersion hY_at (X x), map_add, add_apply,
        apply_sff_mfderiv_eq_zero, add_zero, C.isImmersion.apply_mfderiv]
    have h_cov_φ := (ambientCov_φ_pullback_eq C hcos
      (mdifferentiableAt_mfderiv_pullback C.isImmersion hY_at) (X x)).symm
    have h_congr := ambientCov_congr_of_eventuallyEq C.isImmersion
      (C.mdifferentiableAt_φ_mfderiv_pullback hY_at)
      (mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_tanPhi_apply hY_at))
      (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
        (C.mfderiv_tanPhi_of_mem_horiz (hYD y hy)).symm)
    rw [← h_φ_eq, h_cov_φ, congrArg (fun L ↦ L (X x)) h_congr,
      ambientCov_mfderiv_eq_add_sff C.isImmersion (C.mdifferentiableAt_tanPhi_apply hY_at) (X x),
      map_add, add_apply, (mem_normalSpace_iff S.metric ι x _).mp (C.φ_vert x hw) _, zero_add]
    exact h0 x (hXD x hx) (C.tanPhi_mem_horiz x (Y x)) hw

private lemma isXiHorizontal_eventually_of_mem_horiz
    (C : LorentzianCRSubmanifold S g_M ι) {x : M} (hx : C.ξ_tan x ∈ C.horiz x) :
    ∀ᶠ y in 𝓝 x, C.ξ_tan y ∈ C.horiz y := by
  have hsec := (g_M.contMDiff.clm_bundle_apply
    (C.contMDiff_projH.clm_bundle_apply C.contMDiff_ξ_tan)).clm_bundle_apply C.contMDiff_ξ_tan
  have hcont : Continuous (fun y : M ↦ g_M y (C.projH y (C.ξ_tan y)) (C.ξ_tan y)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (contMDiffAt_totalSpace_iff.mp (hsec z)).2.continuousAt
  have hx0 : g_M x (C.projH x (C.ξ_tan x)) (C.ξ_tan x) < 0 := by
    rw [C.projH_of_mem hx, C.metric_ξ_tan_ξ_tan x]; norm_num
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx0)] with y hy
  rcases C.ξ_tan_mem_horiz_or_vert y with hyH | hyV
  · exact hyH
  · exfalso
    have hy' : g_M y (C.projH y (C.ξ_tan y)) (C.ξ_tan y) < 0 := hy
    rw [C.projH_of_mem_vert hyV, map_zero, zero_apply] at hy'; linarith

/-- **Theorem 2.2.5** (`L576`): In an LP-cosymplectic CR-submanifold, the leaf of `D^⊥` is
totally geodesic in `M` iff `g(h(D^⊥, D), φ D^⊥) = 0`. -/
theorem thm_2_2_5 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic) :
    IsDistribLeafTotallyGeodesic g_M C.vert ↔
      ∀ (x : M) {u v w : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.horiz x → w ∈ C.vert x →
        S.metric (ι x) (sff g_M S.metric ι C.isImmersion x u v)
          (S.φ (ι x) (mfderiv I_M I_N ι x w)) = 0 := by
  refine ⟨fun hleaf x u v w hu hv hw ↦ ?_, fun h0 U hU W Z hW hZ hWD hZD x hx ↦ ?_⟩
  · obtain ⟨U₁, hU₁, hx₁, W, hW, hWD, hWx⟩ := C.exists_contMDiffOn_vert hu
    obtain ⟨U₂, hU₂, hx₂, Z, hZ, hZD, hZx⟩ := C.exists_contMDiffOn_vert hw
    have hWm : MDiff[U₁ ∩ U₂] (T% W) := (hW.mono inter_subset_left).mdifferentiableOn (by simp)
    have hZm : MDiff[U₁ ∩ U₂] (T% Z) := (hZ.mono inter_subset_right).mdifferentiableOn (by simp)
    have hid := vert_section_cov_tanPhi_eq C hcos (hU₁.inter hU₂) hZm (fun y hy ↦ hZD y hy.2)
      ⟨hx₁, hx₂⟩ (W x) hv
    have hleaf_x := hleaf (hU₁.inter hU₂) hWm hZm (fun y hy ↦ hWD y hy.1)
      (fun y hy ↦ hZD y hy.2) x ⟨hx₁, hx₂⟩
    have h0' : g_M x (g_M.leviCivitaConnection Z x (W x)) (C.tanPhi x v) = 0 := by
      rw [g_M.apply_comm]; exact C.orthogonal x (C.tanPhi_mem_horiz x v) hleaf_x
    rw [h0', neg_zero, hWx, hZx] at hid; exact hid.symm
  · rw [C.mem_vert_iff_forall_horiz]
    intro v hv
    have hv_eq := eq_sub_of_add_eq (C.tanPhi_tanPhi_of_mem_horiz hv).symm
    have h1 := vert_section_cov_tanPhi_eq C hcos hU hZ hZD hx (W x) (C.tanPhi_mem_horiz x v)
    rw [h0 x (hWD x hx) (C.tanPhi_mem_horiz x v) (hZD x hx), neg_eq_zero] at h1
    have h2 : C.η_tan x v * g_M x (g_M.leviCivitaConnection Z x (W x)) (C.ξ_tan x) = 0 := by
      rcases C.ξ_tan_mem_horiz_or_vert x with hxH | hxV
      · have hev : (fun y ↦ g_M y (Z y) (C.ξ_tan y)) =ᶠ[𝓝 x] 0 := Filter.Eventually.mono
          (Filter.inter_mem (hU.mem_nhds hx) (isXiHorizontal_eventually_of_mem_horiz C hxH))
          fun y hy ↦ by
            change g_M y (Z y) (C.ξ_tan y) = 0; rw [g_M.apply_comm]
            exact C.orthogonal y hy.2 (hZD y hy.1)
        have hmet := g_M.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
          ((hZ x hx).mdifferentiableAt (hU.mem_nhds hx)) (C.mdifferentiableAt_ξ_tan x) (W x)
        rw [hev.mvfderiv_eq, mvfderiv_zero, zero_apply,
          leviCivitaConnection_ξ_tan_eq_zero C hcos x (W x), map_zero, add_zero] at hmet
        rw [← hmet, mul_zero]
      · have hη0 : C.η_tan x v = 0 := by
          change g_M x (C.ξ_tan x) v = 0; rw [g_M.apply_comm]; exact C.orthogonal x hv hxV
        rw [hη0, zero_mul]
    rw [g_M.apply_comm, hv_eq, map_sub, map_smul, smul_eq_mul, h1, h2, sub_zero]

/-- **Contact CR-product** (`L222`): both `D` and `D^⊥` have totally geodesic leaves in `M`. -/
@[expose] def LorentzianCRSubmanifold.IsContactCRProduct (C : LorentzianCRSubmanifold S g_M ι) :
    Prop := IsDistribLeafTotallyGeodesic g_M C.horiz ∧ IsDistribLeafTotallyGeodesic g_M C.vert

theorem LorentzianCRSubmanifold.isContactCRProduct_def (C : LorentzianCRSubmanifold S g_M ι) :
    C.IsContactCRProduct =
      (IsDistribLeafTotallyGeodesic g_M C.horiz ∧ IsDistribLeafTotallyGeodesic g_M C.vert) := rfl

@[simp] theorem LorentzianCRSubmanifold.isContactCRProduct_iff
    (C : LorentzianCRSubmanifold S g_M ι) : C.IsContactCRProduct ↔
      IsDistribLeafTotallyGeodesic g_M C.horiz ∧ IsDistribLeafTotallyGeodesic g_M C.vert := Iff.rfl

/-- **Theorem 2.2.6** (`L584`): A `ξ`-horizontal CR-submanifold is a contact CR-product iff
`A_{φ W} X = 0` for all `X ∈ D` and `W ∈ D^⊥`. -/
theorem thm_2_2_6 (C : LorentzianCRSubmanifold S g_M ι) (hcos : S.IsLPCosymplectic)
    (hξ : C.IsXiHorizontal) : C.IsContactCRProduct ↔ ∀ (x : M) {u v : TangentSpace I_M x},
      u ∈ C.horiz x → v ∈ C.vert x →
        shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u = 0 := by
  rw [C.isContactCRProduct_iff, thm_2_2_4 C hcos hξ, thm_2_2_5 C hcos]
  refine ⟨fun ⟨hT, hP⟩ x u v hu hv ↦ (g_M.nondegenerate x).1 _ fun w ↦ ?_,
    fun hA ↦ ⟨fun x _ _ _ hu _ hv ↦ ?_, fun x _ _ _ _ hy hv ↦ ?_⟩⟩
  · change g_M x (shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u) w = 0
    rw [← C.projH_add_projV x w, map_add, apply_shapeOp_apply, apply_shapeOp_apply,
      hT x hu (C.projH_mem x w) hv, sff_symm C.isImmersion x u (C.projV x w),
      hP x (C.projV_mem x w) hu hv, add_zero]
  · rw [← apply_shapeOp_apply, hA x hu hv, map_zero, zero_apply]
  · rw [sff_symm C.isImmersion, ← apply_shapeOp_apply, hA x hy hv, map_zero, zero_apply]

end LeavesAndProducts
end LPCosymplecticTheory
end Papers.arxiv_2106_04946
end
