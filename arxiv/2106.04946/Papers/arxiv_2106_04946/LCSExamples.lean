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

public import Papers.arxiv_2106_04946.LCS

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# `(LCS)_n` Counterexamples, §2.1 Example Audit, and Joint Witnesses (`arXiv:2106.04946`, §1, §2.1)

Constructs the `3`-dimensional warped-product CR-submanifold witnesses `warped3IdCR` and
`warped3SplitCR` inside `(Warped3Space, warped3LCS)`, disproves the §1 `(1.17)` curvature sign
(`not_satisfies_eq_1_17`), gives the sharp repair and boundary witness for Theorem 2.1.1
(`thm_2_1_1_repaired`, `finrank_vert_eq_one_of_ne_bot`, `warped3IdCR_boundary_vert_eq_bot`),
refutes Corollary 2.1.1 (`cor_2_1_1_false`), audits the §2.1 `ℝ⁷` example (`ex21LPCosymplectic`,
`lcs_example_discrepancies`), and establishes the joint non-vacuity witnesses
`lcs_witness_warped3IdCR` and `lcs_witness_warped3SplitCR`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "E7" => EuclideanSpace ℝ (Fin 7)

/-! ### 1. `Warped3Space` CR-Submanifold Witnesses (`warped3IdCR` and `warped3SplitCR`) -/

section Warped3CR

private lemma sff_id_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u v : TangentSpace I x) :
    sff g g id (IsPseudoRiemannianImmersion.id g) x u v = 0 := by
  have hn := (mem_normalSpace_iff g id x _).mp
    (sff_mem_normalSpace (IsPseudoRiemannianImmersion.id g) x u v)
  exact (g.nondegenerate x).2 _ fun w ↦ by simpa [mfderiv_id] using hn w

private lemma tangentSpace_warped3_finrank (p : Warped3Space) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) p) = 3 := by
  change Module.finrank ℝ (E2 × ℝ) = 3
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

private lemma warped3LCS_exists_curvature_ne_zero :
    ∃ (p : Warped3Space) (u v w : TangentSpace 𝓘(ℝ, E2 × ℝ) p),
      warped3LCS.cov.curvatureTensor p u v w ≠ 0 :=
  ⟨1, mulInvariantVectorField (TauCeti.SemidirectProdR.horizLie warped3Op
    (EuclideanSpace.single (0 : Fin 2) 1)) 1, warped3LCS.ξ 1, warped3LCS.ξ 1,
    (warped3LCS_curvature_ne_zero 1).2⟩

/-- Full-tangent `ξ`-horizontal CR-submanifold `(Warped3Space, id)` with `D = TM` (`dim = 3`)
and `D^⊥ = ⊥` (`dim = 0`) inside `(Warped3Space, warped3LCS)`. -/
def warped3IdCR :
    LorentzianCRSubmanifold warped3LCS warped3LCS.metric (id : Warped3Space → Warped3Space) where
  isImmersion := IsPseudoRiemannianImmersion.id warped3LCS.metric
  ξ_mem_range x := ⟨warped3LCS.ξ x, by simp [mfderiv_id]⟩
  horiz _ := ⊤
  vert _ := ⊥
  isCompl _ := isCompl_top_bot
  orthogonal _ _ _ _ hv := by rw [(Submodule.mem_bot ℝ).mp hv, map_zero]
  contMDiff_projH := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ by
    simpa only [clmProjOfIsCompl_of_left isCompl_top_bot Submodule.mem_top] using hs
  φ_horiz x u _ := ⟨warped3LCS.φ x u, Submodule.mem_top, by simp [mfderiv_id]⟩
  φ_vert x u hu := by
    rw [(Submodule.mem_bot ℝ).mp hu, mfderiv_id, ContinuousLinearMap.id_apply, map_zero]
    exact Submodule.zero_mem _

theorem warped3IdCR_isXiHorizontal : warped3IdCR.IsXiHorizontal := fun _ ↦ Submodule.mem_top
theorem warped3IdCR_isTotallyGeodesic : IsTotallyGeodesic warped3IdCR.isImmersion :=
  fun x u v ↦ sff_id_eq_zero warped3LCS.metric x u v
theorem warped3IdCR_isTotallyUmbilical : IsTotallyUmbilical warped3IdCR.isImmersion :=
  warped3IdCR_isTotallyGeodesic.isTotallyUmbilical warped3IdCR.isImmersion
theorem warped3IdCR_finrank_horiz (p : Warped3Space) :
    Module.finrank ℝ (warped3IdCR.horiz p) = 3 := by
  change Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) p)) = 3
  rw [finrank_top, tangentSpace_warped3_finrank p]
theorem warped3IdCR_horiz_ne_bot (p : Warped3Space) : warped3IdCR.horiz p ≠ ⊥ := by
  intro h; have h0 := warped3IdCR_finrank_horiz p; rw [h, finrank_bot] at h0; norm_num at h0
theorem warped3IdCR_finrank_vert (p : Warped3Space) :
    Module.finrank ℝ (warped3IdCR.vert p) = 0 := by
  change Module.finrank ℝ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) p)) = 0
  exact finrank_bot ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) p)

private lemma isCompl_warped3Split (x : Warped3Space) :
    IsCompl (LinearMap.ker (warped3LCS.η x)) (ℝ ∙ warped3LCS.ξ x) := by
  simpa only [warped3LCS.η_def, warped3LCS.ξ_def] using
    (warped3LCS.toLorentzianParacontact x).isCompl_ker_η_span_ξ

/-- Proper `ξ`-vertical CR-submanifold `(Warped3Space, id)` with `D = ker η` (`dim = 2`) and
`D^⊥ = ℝ ∙ ξ` (`dim = 1`) inside `(Warped3Space, warped3LCS)`. -/
def warped3SplitCR :
    LorentzianCRSubmanifold warped3LCS warped3LCS.metric (id : Warped3Space → Warped3Space) where
  isImmersion := IsPseudoRiemannianImmersion.id warped3LCS.metric
  ξ_mem_range x := ⟨warped3LCS.ξ x, by simp [mfderiv_id]⟩
  horiz x := LinearMap.ker (warped3LCS.η x)
  vert x := ℝ ∙ warped3LCS.ξ x
  isCompl := isCompl_warped3Split
  orthogonal x u v hu hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, smul_eq_mul, warped3LCS.metric_ξ_right, LinearMap.mem_ker.mp hu, mul_zero]
  contMDiff_projH := by
    have heq : (fun x : Warped3Space ↦ TotalSpace.mk' ((E2 × ℝ) →L[ℝ] (E2 × ℝ))
          (E := fun y ↦ TangentSpace 𝓘(ℝ, E2 × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, E2 × ℝ) y) x
          (clmProjOfIsCompl (isCompl_warped3Split x))) =
        fun x ↦ TotalSpace.mk' ((E2 × ℝ) →L[ℝ] (E2 × ℝ))
          (E := fun y ↦ TangentSpace 𝓘(ℝ, E2 × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, E2 × ℝ) y) x
          (warped3LCS.φCLM x) := by
      funext x; refine congrArg (TotalSpace.mk' ((E2 × ℝ) →L[ℝ] (E2 × ℝ)) x) ?_; ext u
      have h1 : u + warped3LCS.η x u • warped3LCS.ξ x ∈ LinearMap.ker (warped3LCS.η x) := by
        rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, warped3LCS.η_ξ]; ring
      have h2 : (-warped3LCS.η x u) • warped3LCS.ξ x ∈ ℝ ∙ warped3LCS.ξ x :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      nth_rw 1 [show u = (u + warped3LCS.η x u • warped3LCS.ξ x) +
          (-warped3LCS.η x u) • warped3LCS.ξ x by
        rw [neg_smul, add_assoc, add_neg_cancel, add_zero]]
      rw [map_add, clmProjOfIsCompl_of_left _ h1, clmProjOfIsCompl_of_right _ h2, add_zero,
        warped3LCS.φCLM_apply, isLCSManifold_warped3LCS.φ_eq_add_η_smul_ξ]
    rw [heq]; exact warped3LCS.contMDiff_φ
  φ_horiz x u hu := ⟨u, hu, by
    simp only [mfderiv_id, ContinuousLinearMap.id_apply]
    exact (isLCSManifold_warped3LCS.φ_eq_add_η_smul_ξ x u).trans
      (by rw [LinearMap.mem_ker.mp hu, zero_smul, add_zero]) |>.symm⟩
  φ_vert x u hu := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; dsimp only [id_eq]
    rw [mfderiv_id, ContinuousLinearMap.id_apply, map_smul, warped3LCS.φ_ξ, smul_zero]
    exact Submodule.zero_mem _

theorem warped3SplitCR_finrank_horiz (p : Warped3Space) :
    Module.finrank ℝ (warped3SplitCR.horiz p) = 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) p) :=
    inferInstanceAs (FiniteDimensional ℝ (E2 × ℝ))
  change Module.finrank ℝ (LinearMap.ker (warped3LCS.toLorentzianParacontact p).η) = 2
  rw [(warped3LCS.toLorentzianParacontact p).finrank_ker_η, tangentSpace_warped3_finrank p]
theorem warped3SplitCR_horiz_ne_bot (p : Warped3Space) : warped3SplitCR.horiz p ≠ ⊥ := by
  intro h; have h0 := warped3SplitCR_finrank_horiz p; rw [h, finrank_bot] at h0; norm_num at h0
theorem warped3SplitCR_finrank_vert (p : Warped3Space) :
    Module.finrank ℝ (warped3SplitCR.vert p) = 1 := by
  change Module.finrank ℝ (ℝ ∙ (warped3LCS.toLorentzianParacontact p).ξ) = 1
  exact finrank_span_singleton (warped3LCS.toLorentzianParacontact p).ξ_ne_zero
theorem warped3SplitCR_vert_ne_bot (p : Warped3Space) : warped3SplitCR.vert p ≠ ⊥ := by
  intro h; have h0 := warped3SplitCR_finrank_vert p; rw [h, finrank_bot] at h0; norm_num at h0
private lemma warped3SplitCR_ξ_tan (p : Warped3Space) :
    warped3SplitCR.ξ_tan p = warped3LCS.ξ p := by
  simpa [mfderiv_id] using warped3SplitCR.mfderiv_ξ_tan p
theorem warped3SplitCR_isXiVertical : warped3SplitCR.IsXiVertical := fun p ↦ by
  rw [warped3SplitCR_ξ_tan p]; exact Submodule.mem_span_singleton_self _
theorem warped3SplitCR_isTotallyGeodesic : IsTotallyGeodesic warped3SplitCR.isImmersion :=
  fun x u v ↦ sff_id_eq_zero warped3LCS.metric x u v
theorem warped3SplitCR_isMixedTotallyGeodesic :
    IsMixedTotallyGeodesic warped3SplitCR.isImmersion warped3SplitCR.horiz warped3SplitCR.vert :=
  fun x _ _ _ _ ↦ warped3SplitCR_isTotallyGeodesic x _ _
theorem warped3SplitCR_vert_leafTotallyGeodesic :
    IsDistribLeafTotallyGeodesic warped3LCS.metric warped3SplitCR.vert := by
  rw [cor_2_1_2 warped3SplitCR isLCSManifold_warped3LCS warped3SplitCR_isXiVertical]
  intro x W _ Y _ Z _; rw [warped3SplitCR_isTotallyGeodesic x W Y, map_zero, zero_apply]
theorem warped3SplitCR_vert_isInvolutive :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E2 × ℝ) warped3SplitCR.vert :=
  warped3SplitCR_vert_leafTotallyGeodesic.isInvolutiveDistribution

end Warped3CR

/-! ### 2. Refutation of Section 1 `(1.17)` (`main.tex:103`) -/

section Eq117

/-- **Refutation of `(1.17)`** (`main.tex:103`): even on a connected Hausdorff `(LCS)_n`-manifold
with `dα = ρ η` and nonvanishing curvature, the vector-corrected `(1.17)` sign
`R̄(u, v) w = φ(R̄(u, v) w) + (α² - ρ)(g(v, w) η(u) - g(u, w) η(v)) ξ` fails (the true identity
carries `-` on the `(α² - ρ)` scalar term since `φ² = id + η ⊗ ξ` and `η(ξ) = -1`; literal
`(1.17)` in `main.tex:103` also omits `ξ` on the scalar term and writes `R` for `R̄`). Witnessed
on `warped3LCS` (`α = 1`, `ρ = 0`) at `u = ξ`, `v = w = X₀`. -/
theorem not_satisfies_eq_1_17 :
    ¬ ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [T2Space M] [ConnectedSpace M]
      (S : LorentzianAlmostParacontactMetricStructure I M) {α ρ : M → ℝ},
      S.IsLCSManifold α →
      (∀ (x : M) (u : TangentSpace I x), mvfderiv I α x u = ρ x * S.η x u) →
      (∃ (p : M) (u v w : TangentSpace I p), S.cov.curvatureTensor p u v w ≠ 0) →
      ∀ (x : M) (u v w : TangentSpace I x),
        S.cov.curvatureTensor x u v w =
          S.φ x (S.cov.curvatureTensor x u v w) +
            ((α x ^ 2 - ρ x) * (S.metric x v w * S.η x u - S.metric x u w * S.η x v)) •
              S.ξ x := by
  intro H
  have : Nonempty Warped3Space := ⟨(1 : Warped3Space)⟩
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space)) :=
    inferInstanceAs (FiniteDimensional ℝ (E2 × ℝ))
  let X₀ : TangentSpace 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) :=
    mulInvariantVectorField
      (TauCeti.SemidirectProdR.horizLie warped3Op (EuclideanSpace.single (0 : Fin 2) 1)) 1
  have hcurv := warped3LCS_curvature_ne_zero 1
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ hcurv.2 (by simp [X₀, h0])
  have hα : ∀ (x : Warped3Space) (u : TangentSpace 𝓘(ℝ, E2 × ℝ) x),
      mvfderiv 𝓘(ℝ, E2 × ℝ) (fun _ : Warped3Space ↦ (1 : ℝ)) x u =
        (0 : ℝ) * warped3LCS.η x u := fun x u ↦ by
    rw [mvfderiv_const, zero_apply, zero_mul]
  have hR_ξ : warped3LCS.cov.curvatureTensor 1 (warped3LCS.ξ 1) X₀ (warped3LCS.ξ 1) = X₀ := by
    rw [warped3LCS.cov.curvatureTensor_antisymm 1 (warped3LCS.ξ 1) X₀]
    change -(warped3LCS.cov.curvatureTensor 1 X₀ (warped3LCS.ξ 1) (warped3LCS.ξ 1)) = X₀
    rw [show warped3LCS.cov.curvatureTensor 1 X₀ (warped3LCS.ξ 1) (warped3LCS.ξ 1) = -X₀ from
      hcurv.1, neg_neg]
  have h115 := eq_1_15 warped3LCS isLCSManifold_warped3LCS hα 1 X₀
  have hηX₀ : warped3LCS.η 1 X₀ = 0 := by
    have hsm : warped3LCS.η 1 X₀ • warped3LCS.ξ 1 = 0 := by
      have h' : warped3LCS.η 1 X₀ • warped3LCS.ξ 1 + X₀ = X₀ := by
        simpa [hR_ξ] using h115.symm
      exact add_eq_right.mp h'
    have hη' := congrArg (warped3LCS.η 1) hsm
    rw [map_smul, smul_eq_mul, warped3LCS.η_ξ, map_zero] at hη'
    linarith
  have hpd := (warped3LCS.isCompatibleMetric 1).posDef_ker_of_sigNeg_eq_one (by
    simpa [ContMDiffNondegenerateMetric.signature_snd] using
      congrArg Prod.snd (warped3LCS.signature_metric 1))
  have hX₀_ker : X₀ ∈ LinearMap.ker (warped3LCS.toLorentzianParacontact 1).η :=
    LinearMap.mem_ker.mpr hηX₀
  have hX₀_pos : 0 < warped3LCS.metric 1 X₀ X₀ :=
    hpd.1 ⟨X₀, hX₀_ker⟩ (fun hsub ↦ hX₀_ne (congrArg Subtype.val hsub))
  have heq := H warped3LCS isLCSManifold_warped3LCS hα warped3LCS_exists_curvature_ne_zero
    1 (warped3LCS.ξ 1) X₀ X₀
  have hpair := congrArg (warped3LCS.η 1) heq
  have hlhs : warped3LCS.η 1 (warped3LCS.cov.curvatureTensor 1 (warped3LCS.ξ 1) X₀ X₀) =
      -(warped3LCS.metric 1 X₀ X₀) := by
    rw [← warped3LCS.metric_ξ_right,
      warped3LCS.isLeviCivitaConnection.apply_curvatureTensor_eq_neg 1 (warped3LCS.ξ 1) X₀ X₀
        (warped3LCS.ξ 1),
      hR_ξ]
  have hrhs : warped3LCS.η 1 (warped3LCS.φ 1
        (warped3LCS.cov.curvatureTensor 1 (warped3LCS.ξ 1) X₀ X₀) +
      (((1 : ℝ) ^ 2 - 0) * (warped3LCS.metric 1 X₀ X₀ * warped3LCS.η 1 (warped3LCS.ξ 1) -
        warped3LCS.metric 1 (warped3LCS.ξ 1) X₀ * warped3LCS.η 1 X₀)) • warped3LCS.ξ 1) =
      warped3LCS.metric 1 X₀ X₀ := by
    rw [map_add, warped3LCS.η_φ, zero_add, map_smul, smul_eq_mul, warped3LCS.η_ξ, hηX₀]
    ring
  rw [hlhs, hrhs] at hpair
  linarith

end Eq117

/-! ### 3. Sharp Repair and Boundary Witness for Theorem 2.1.1 (`main.tex:229–243`) -/

section Theorem211

/-- **Sharp repair of Theorem 2.1.1**: on any CR-submanifold of an `(LCS)_n`-manifold,
`D^⊥_x ≠ ⊥` unconditionally forces `dim (D^⊥_x) = 1` (without assuming total umbilicity). -/
theorem finrank_vert_eq_one_of_ne_bot
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    {S : LorentzianAlmostParacontactMetricStructure I_N N}
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
    (C : LorentzianCRSubmanifold S g_M ι) {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} (hv : C.vert x ≠ ⊥) :
    Module.finrank ℝ (C.vert x) = 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) := ‹FiniteDimensional ℝ E_M›
  have hle := finrank_vert_le_one C hLCS x
  have hne : Module.finrank ℝ (C.vert x) ≠ 0 := fun h0 ↦ hv (Submodule.finrank_eq_zero.mp h0)
  omega

/-- **Theorem 2.1.1 (repaired under `D^⊥ ≠ ⊥`)** (`main.tex:229–243`): on any
CR-submanifold of an `(LCS)_n`-manifold with nontrivial vertical distribution
(`∀ x, D^⊥_x ≠ ⊥`), `dim (D^⊥_x) = 1` everywhere (without needing total umbilicity). -/
theorem thm_2_1_1_repaired
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    {S : LorentzianAlmostParacontactMetricStructure I_N N}
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
    (C : LorentzianCRSubmanifold S g_M ι) {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (hvert : ∀ x : M, C.vert x ≠ ⊥) :
    ∀ x : M, Module.finrank ℝ (C.vert x) = 1 :=
  fun x ↦ finrank_vert_eq_one_of_ne_bot C hLCS (hvert x)

/-- **Boundary necessity of `D^⊥ ≠ ⊥` for Theorem 2.1.1** (`main.tex:229–243`): without the
nontriviality condition `C.vert x ≠ ⊥`, the CR-submanifold `warped3IdCR` inside the curved
`(LCS)_3`-manifold `warped3LCS` has `D ≠ ⊥` and is totally geodesic (hence totally umbilical),
yet `warped3IdCR.vert x = ⊥` and `dim (warped3IdCR.vert x) = 0` everywhere. -/
theorem warped3IdCR_boundary_vert_eq_bot :
    warped3LCS.IsLCSManifold (fun _ ↦ 1) ∧
    (∃ (p : Warped3Space) (u v w : TangentSpace 𝓘(ℝ, E2 × ℝ) p),
      warped3LCS.cov.curvatureTensor p u v w ≠ 0) ∧
    (∀ x : Warped3Space, warped3IdCR.horiz x ≠ ⊥) ∧
    IsTotallyGeodesic warped3IdCR.isImmersion ∧
    IsTotallyUmbilical warped3IdCR.isImmersion ∧
    (∀ x : Warped3Space,
      warped3IdCR.vert x = ⊥ ∧ Module.finrank ℝ (warped3IdCR.vert x) = 0) :=
  ⟨isLCSManifold_warped3LCS, warped3LCS_exists_curvature_ne_zero, warped3IdCR_horiz_ne_bot,
    warped3IdCR_isTotallyGeodesic, warped3IdCR_isTotallyUmbilical,
    fun x ↦ ⟨rfl, warped3IdCR_finrank_vert x⟩⟩

end Theorem211

/-! ### 4. Corollary 2.1.1 Identity and Refutation (`main.tex:246–254`) -/

section Corollary211

/-- On any `(LCS)_n`-manifold, `(∇_ξ φ) W = 0` everywhere for every differentiable vector field
`W` (and hence `g((∇_ξ φ) W, ξ) = 0`). -/
theorem covDerivPhi_ξ_eq_zero_of_isLCSManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (S : LorentzianAlmostParacontactMetricStructure I N) {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {W : Π y : N, TangentSpace I y} {x : N} (hW : MDiffAt (T% W) x) :
    S.covDerivPhi W x (S.ξ x) = 0 := by
  rw [hLCS.covDerivPhi_eq hW (S.ξ x), S.metric_ξ_left, S.η_ξ]; module

/-- **Refutation of Corollary 2.1.1** (`main.tex:246–254`): on the curved `(LCS)_3`-manifold
`warped3LCS` and its proper CR-submanifold `warped3SplitCR` (`D ≠ ⊥`, `D^⊥ ≠ ⊥`), `(∇̄_ξ φ) W = 0`
and `g((∇̄_ξ φ) W, ξ) = 0` everywhere, yet neither `warped3LCS` nor `warped3SplitCR` is
LP-cosymplectic (`∇̄ φ ≠ 0`, `∇̄ ξ ≠ 0`, `∇ P ≠ 0`, `∇ ξ_tan ≠ 0`). -/
theorem cor_2_1_1_false :
    warped3LCS.IsLCSManifold (fun _ ↦ 1) ∧
    (∀ p : Warped3Space, warped3SplitCR.horiz p ≠ ⊥ ∧ warped3SplitCR.vert p ≠ ⊥) ∧
    (∀ (W : Π y : Warped3Space, TangentSpace 𝓘(ℝ, E2 × ℝ) y) (x : Warped3Space),
      MDifferentiableAt 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ, E2 × ℝ).tangent (T% W) x →
      warped3LCS.covDerivPhi W x (warped3LCS.ξ x) = 0 ∧
        warped3LCS.metric x (warped3LCS.covDerivPhi W x (warped3LCS.ξ x)) (warped3LCS.ξ x) = 0) ∧
    ¬ warped3LCS.IsLPCosymplectic ∧
    ¬ (∀ (Y : Π y : Warped3Space, TangentSpace 𝓘(ℝ, E2 × ℝ) y) (x : Warped3Space)
        (u : TangentSpace 𝓘(ℝ, E2 × ℝ) x),
        MDifferentiableAt 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ, E2 × ℝ).tangent (T% Y) x →
        warped3LCS.covDerivPhi Y x u = 0) ∧
    ¬ (∀ (x : Warped3Space) (u : TangentSpace 𝓘(ℝ, E2 × ℝ) x),
        warped3LCS.cov warped3LCS.ξ x u = 0) ∧
    ¬ (∀ (Y : Π y : Warped3Space, TangentSpace 𝓘(ℝ, E2 × ℝ) y) (x : Warped3Space)
        (u : TangentSpace 𝓘(ℝ, E2 × ℝ) x),
        MDifferentiableAt 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ, E2 × ℝ).tangent (T% Y) x →
        warped3SplitCR.covDerivTanPhi Y x u = 0) ∧
    ¬ (∀ (x : Warped3Space) (u : TangentSpace 𝓘(ℝ, E2 × ℝ) x),
        warped3LCS.metric.leviCivitaConnection warped3SplitCR.ξ_tan x u = 0) := by
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space)) :=
    inferInstanceAs (FiniteDimensional ℝ (E2 × ℝ))
  have : Nontrivial (LinearMap.ker (warped3LCS.η (1 : Warped3Space))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [show LinearMap.ker (warped3LCS.η (1 : Warped3Space)) = warped3SplitCR.horiz 1 from rfl,
        warped3SplitCR_finrank_horiz 1]; norm_num)
  obtain ⟨⟨X₀, hX₀_mem⟩, hX₀_ne⟩ := exists_ne (0 : LinearMap.ker (warped3LCS.η (1 : Warped3Space)))
  have hne : X₀ ≠ 0 := fun h ↦ hX₀_ne (Subtype.ext h)
  have hφ : warped3LCS.φ 1 X₀ = X₀ := by
    rw [isLCSManifold_warped3LCS.φ_eq_add_η_smul_ξ 1 X₀, LinearMap.mem_ker.mp hX₀_mem,
      zero_smul, add_zero]
  have hcov_X₀ : warped3LCS.cov warped3LCS.ξ 1 X₀ = X₀ := by
    rw [isLCSManifold_warped3LCS.cov_ξ_eq 1 X₀, one_smul, hφ]
  have hξ_tan_eq : warped3SplitCR.ξ_tan = warped3LCS.ξ := funext warped3SplitCR_ξ_tan
  refine ⟨isLCSManifold_warped3LCS,
    fun p ↦ ⟨warped3SplitCR_horiz_ne_bot p, warped3SplitCR_vert_ne_bot p⟩,
    fun W x hW ↦ ?_, not_isLPCosymplectic_warped3LCS, ?_, ?_, ?_, ?_⟩
  · have h0 := covDerivPhi_ξ_eq_zero_of_isLCSManifold warped3LCS isLCSManifold_warped3LCS hW
    exact ⟨h0, by rw [h0, map_zero, zero_apply]⟩
  · exact fun h0 ↦ not_isLPCosymplectic_warped3LCS
      (warped3LCS.isLPCosymplectic_iff_covDerivPhi_eq_zero.mpr h0)
  · exact fun h0 ↦ hne (by simpa [hcov_X₀] using h0 1 X₀)
  · intro h0
    have ht := h0 warped3SplitCR.ξ_tan 1 X₀ (warped3SplitCR.mdifferentiableAt_ξ_tan 1)
    have hfun : (fun y ↦ warped3SplitCR.tanPhi y (warped3SplitCR.ξ_tan y)) = 0 :=
      funext warped3SplitCR.tanPhi_ξ_tan
    have htan_X₀ : warped3SplitCR.tanPhi 1 X₀ = X₀ := by
      have hm := warped3SplitCR.mfderiv_tanPhi_of_mem_horiz (x := (1 : Warped3Space))
        (u := X₀) hX₀_mem
      rw [mfderiv_id] at hm
      change warped3SplitCR.tanPhi 1 X₀ = warped3LCS.φ 1 X₀ at hm; rwa [hφ] at hm
    change warped3LCS.metric.leviCivitaConnection
        (fun y ↦ warped3SplitCR.tanPhi y (warped3SplitCR.ξ_tan y)) 1 X₀ -
      warped3SplitCR.tanPhi 1
        (warped3LCS.metric.leviCivitaConnection warped3SplitCR.ξ_tan 1 X₀) = 0 at ht
    rw [hfun, warped3LCS.metric.leviCivitaConnection.zero, Pi.zero_apply, zero_apply, zero_sub,
      hξ_tan_eq, ← warped3LCS.cov_def, hcov_X₀, htan_X₀, neg_eq_zero] at ht
    exact hne ht
  · exact fun h0 ↦ hne (by simpa [hξ_tan_eq, ← warped3LCS.cov_def, hcov_X₀] using h0 1 X₀)

end Corollary211

/-! ### 5. Audit of the §2.1 `ℝ⁷` Example (`main.tex:457–463`) -/

section Section21Example

private def eB {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
private def pB {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
private lemma eB_apply {n : ℕ} (i j : Fin n) : eB i j = if j = i then 1 else 0 := by simp [eB]

/-- Standard basis vector `e_i` in `TangentSpace 𝓘(ℝ, E7) x`. -/
def ex21Basis (x : E7) (i : Fin 7) : TangentSpace 𝓘(ℝ, E7) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).symm (eB i)
private lemma ex21Basis_cast (x : E7) (i : Fin 7) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21Basis x i) = eB i :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).apply_symm_apply _

private def ex21Sign (i : Fin 7) : ℝ := if i = 0 then -1 else 1
private def ex21Bilin : E7 →L[ℝ] E7 →L[ℝ] ℝ := TauCeti.SemidirectProdR.diagSignBilin ex21Sign
private lemma ex21Bilin_apply (u v : E7) :
    ex21Bilin u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
      u 4 * v 4 + u 5 * v 5 + u 6 * v 6 := by
  simp only [ex21Bilin, TauCeti.SemidirectProdR.diagSignBilin_apply, Fin.sum_univ_seven, ex21Sign]
  norm_num

/-- Smooth `7`-dimensional Minkowski metric `-dt² + ∑_{i=1}^6 dx_i²` on `EuclideanSpace ℝ (Fin 7)`
(`main.tex:459`). -/
def ex21Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E7)) (M := E7) where
  toContMDiffSection :=
    ⟨fun _ ↦ ex21Bilin, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (F₁ := E7)
        (V := TangentSpace 𝓘(ℝ, E7)) (F₂ := E7 →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, E7) x →L[ℝ] ℝ) (c := fun _ ↦ ex21Bilin)
        fun a x _ hx₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      change ((trivializationAt (E7 →L[ℝ] ℝ) (fun y ↦ TangentSpace 𝓘(ℝ, E7) y →L[ℝ] ℝ)
        a).continuousLinearMapAt ℝ x (ex21Bilin u : TangentSpace 𝓘(ℝ, E7) x →L[ℝ] ℝ)) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm _ := TauCeti.SemidirectProdR.isSymm_diagSignBilin ex21Sign
  nondegenerate _ := TauCeti.SemidirectProdR.nondegenerate_diagSignBilin fun i ↦ by
    fin_cases i <;> norm_num [ex21Sign]

@[simp] theorem ex21Metric_apply (x : E7) (u v : TangentSpace 𝓘(ℝ, E7) x) :
    let u' := tangentSpaceCastModel 𝓘(ℝ, E7) x u
    let v' := tangentSpaceCastModel 𝓘(ℝ, E7) x v
    ex21Metric x u v = -(u' 0 * v' 0) + u' 1 * v' 1 + u' 2 * v' 2 + u' 3 * v' 3 +
      u' 4 * v' 4 + u' 5 * v' 5 + u' 6 * v' 6 :=
  ex21Bilin_apply u v

private def ex21PhiCLM : E7 →L[ℝ] E7 :=
  -((pB 4).smulRight (eB 1)) - (pB 5).smulRight (eB 2) - (pB 6).smulRight (eB 3) -
    (pB 1).smulRight (eB 4) - (pB 2).smulRight (eB 5) - (pB 3).smulRight (eB 6)

private lemma ex21PhiCLM_apply (u : E7) (i : Fin 7) :
    ex21PhiCLM u i =
      if i = 0 then 0 else if i = 1 then -u 4 else if i = 2 then -u 5
      else if i = 3 then -u 6 else if i = 4 then -u 1 else if i = 5 then -u 2 else -u 3 := by
  fin_cases i <;>
    (simp only [ex21PhiCLM, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, pB, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, eB_apply,
      smul_eq_mul]; norm_num)

/-- The paper's endomorphism field `φ` on `E7` (`main.tex:459–460`). -/
def ex21Phi (x : E7) : TangentSpace 𝓘(ℝ, E7) x →L[ℝ] TangentSpace 𝓘(ℝ, E7) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).symm.toContinuousLinearMap.comp
    (ex21PhiCLM.comp (tangentSpaceCastModel 𝓘(ℝ, E7) x).toContinuousLinearMap)
/-- The paper's characteristic vector field `ξ = ∂_t` on `E7` (`main.tex:459`). -/
def ex21Xi (x : E7) : TangentSpace 𝓘(ℝ, E7) x := ex21Basis x 0
/-- The paper's literal `1`-form `η = dt` on `E7` (`main.tex:459`). -/
def ex21EtaLit (x : E7) : TangentSpace 𝓘(ℝ, E7) x →L[ℝ] ℝ :=
  (pB (n := 7) 0).comp (tangentSpaceCastModel 𝓘(ℝ, E7) x).toContinuousLinearMap
/-- Sign-corrected `1`-form `η = -dt` matching Matsumoto metric compatibility `g(u, ξ) = η(u)`. -/
def ex21EtaCorr (x : E7) : TangentSpace 𝓘(ℝ, E7) x →L[ℝ] ℝ := -ex21EtaLit x

private lemma ex21Phi_cast (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21Phi x u) =
      ex21PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E7) x u) :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).apply_symm_apply _
private lemma ex21Xi_cast (x : E7) : tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21Xi x) = eB 0 :=
  ex21Basis_cast x 0
private lemma ex21EtaLit_apply (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x) :
    ex21EtaLit x u = tangentSpaceCastModel 𝓘(ℝ, E7) x u 0 := rfl
private lemma ex21EtaCorr_apply (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x) :
    ex21EtaCorr x u = -(tangentSpaceCastModel 𝓘(ℝ, E7) x u 0) := rfl

private def ex21Pointwise (x : E7) :
    ContactGeometry.LorentzianAlmostParacontactStructure (TangentSpace 𝓘(ℝ, E7) x) where
  φ := (ex21Phi x).toLinearMap
  ξ := ex21Xi x
  η := (ex21EtaCorr x).toLinearMap
  η_ξ := by
    change ex21EtaCorr x (ex21Xi x) = -1
    rw [ex21EtaCorr_apply, ex21Xi_cast]; simp [eB_apply]
  φ_apply_φ v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E7) x).injective
    have hφ (w : TangentSpace 𝓘(ℝ, E7) x) :
        tangentSpaceCastModel 𝓘(ℝ, E7) x ((ex21Phi x).toLinearMap w) =
          ex21PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E7) x w) := ex21Phi_cast x w
    rw [hφ, hφ, map_add, map_smul, ex21Xi_cast]
    change _ = tangentSpaceCastModel 𝓘(ℝ, E7) x v + (ex21EtaCorr x v) • eB 0
    rw [ex21EtaCorr_apply]; ext i; fin_cases i <;> simp [ex21PhiCLM_apply, eB_apply]

private lemma ex21Metric_φ_φ (x : E7) (u v : TangentSpace 𝓘(ℝ, E7) x) :
    ex21Metric x ((ex21Pointwise x).φ u) ((ex21Pointwise x).φ v) =
      ex21Metric x u v + (ex21Pointwise x).η u * (ex21Pointwise x).η v := by
  change ex21Metric x (ex21Phi x u) (ex21Phi x v) =
    ex21Metric x u v + ex21EtaCorr x u * ex21EtaCorr x v
  simp only [ex21Metric_apply, ex21Phi_cast, ex21EtaCorr_apply, ex21PhiCLM_apply]; norm_num; ring

theorem isLorentzianMetric_ex21Metric : IsLorentzianMetric 6 ex21Metric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : E7)) ?_
  let g₀ := (ex21Metric (0 : E7)).toBilinForm
  have hsig := (ex21Pointwise (0 : E7)).isCompatibleMetric_and_signature_of_posDef_ker (g := g₀)
    (ex21Metric.symm 0) (ex21Metric_φ_φ 0) (by
      rintro ⟨u, hu⟩ hu0
      let u' : E7 := tangentSpaceCastModel 𝓘(ℝ, E7) (0 : E7) u
      have hu0' : u' 0 = 0 := by
        have hm := LinearMap.mem_ker.mp hu
        change ex21EtaCorr (0 : E7) u = 0 at hm; rw [ex21EtaCorr_apply] at hm; linarith
      have hnorm : 0 < ‖u'‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun hz ↦ by
        apply hu0; apply Subtype.ext; change u = 0
        exact (tangentSpaceCastModel 𝓘(ℝ, E7) (0 : E7)).injective (by rw [map_zero]; exact hz))
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_seven] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      simp only [sq, hu0', mul_zero, zero_add] at hnorm
      change 0 < ex21Metric (0 : E7) u u; rw [ex21Metric_apply]
      change -(u' 0 * u' 0) + u' 1 * u' 1 + u' 2 * u' 2 + u' 3 * u' 3 +
        u' 4 * u' 4 + u' 5 * u' 5 + u' 6 * u' 6 > 0
      rw [hu0', mul_zero, neg_zero, zero_add]; linarith)
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos g₀.toQuadraticMap = 6
    rw [hsig.2.1, show Module.finrank ℝ (TangentSpace 𝓘(ℝ, E7) (0 : E7)) = 7 from
      finrank_euclideanSpace_fin]
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg g₀.toQuadraticMap = 1
    exact hsig.2.2

/-- With sign-corrected `η = -dt`, the §2.1 `E7` structure is a smooth `7`-dimensional
Lorentzian almost paracontact metric manifold. -/
def ex21LPCosymplectic : LorentzianAlmostParacontactMetricStructure 𝓘(ℝ, E7) E7 where
  toLorentzianParacontact := ex21Pointwise
  metric := ex21Metric
  isLorentzian := by
    rw [show Module.finrank ℝ E7 - 1 = 6 by rw [finrank_euclideanSpace_fin]]
    exact isLorentzianMetric_ex21Metric
  contMDiff_ξ := by
    have hfun : (fun x : E7 ↦ TotalSpace.mk' E7 x (ex21Pointwise x).ξ) =
        fun x : E7 ↦ TotalSpace.mk' E7 x (eB 0) :=
      funext fun x ↦ congrArg (TotalSpace.mk' E7 x)
        ((tangentSpaceCastModel 𝓘(ℝ, E7) x).injective (ex21Xi_cast x))
    change ContMDiff 𝓘(ℝ, E7) (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
      (fun x : E7 ↦ TotalSpace.mk' E7 x (ex21Pointwise x).ξ)
    rw [hfun]; exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ by
    have heq : (fun x : E7 ↦ TotalSpace.mk' E7 x
          ((ex21Pointwise x).φ.toContinuousLinearMap (s x))) =
        fun x : E7 ↦ TotalSpace.mk' E7 x
          (ex21PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E7) x (s x))) :=
      funext fun x ↦ congrArg (TotalSpace.mk' E7 x)
        ((tangentSpaceCastModel 𝓘(ℝ, E7) x).injective (ex21Phi_cast x (s x)))
    rw [heq]; exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (ex21PhiCLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hs))
  metric_φ_φ := ex21Metric_φ_φ

private lemma ex21_cov_eq_fderiv {Y : Π y : E7, TangentSpace 𝓘(ℝ, E7) y} {x : E7}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace 𝓘(ℝ, E7) x) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21Metric.leviCivitaConnection Y x u) =
      fderiv ℝ (Y : E7 → E7) x (tangentSpaceCastModel 𝓘(ℝ, E7) x u) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) E7
  have hD (W : Π y : E7, TangentSpace 𝓘(ℝ, E7) y) (y : E7) (v : TangentSpace 𝓘(ℝ, E7) y)
      (hW : MDiffAt (T% W) y) :
      tangentSpaceCastModel 𝓘(ℝ, E7) y (cov0 W y v) =
        fderiv ℝ (W : E7 → E7) y (tangentSpaceCastModel 𝓘(ℝ, E7) y v) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      leviCivitaConnection_eq_fderiv_model_space (x := y)
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hW)
        (tangentSpaceCastModel 𝓘(ℝ, E7) y v)
  have hLC0 : ex21Metric.IsLeviCivitaConnection cov0 := ⟨by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Z W hZ hW v
    have hd := (ex21Bilin.isBoundedBilinearMap.hasFDerivAt (p := (Z y, W y))).comp y
      ((TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ).hasFDerivAt.prodMk
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hW).hasFDerivAt)
    rw [mvfderiv_eq_fderiv, show (fun z ↦ ex21Metric z (Z z) (W z)) =
        (fun p : E7 × E7 ↦ ex21Bilin p.1 p.2) ∘ fun z ↦ (Z z, W z) from rfl, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    change ex21Bilin (tangentSpaceCastModel 𝓘(ℝ, E7) y (Z y))
          (fderiv ℝ (W : E7 → E7) y (tangentSpaceCastModel 𝓘(ℝ, E7) y v)) +
        ex21Bilin (fderiv ℝ (Z : E7 → E7) y (tangentSpaceCastModel 𝓘(ℝ, E7) y v))
          (tangentSpaceCastModel 𝓘(ℝ, E7) y (W y)) =
      ex21Bilin (tangentSpaceCastModel 𝓘(ℝ, E7) y (cov0 Z y v))
        (tangentSpaceCastModel 𝓘(ℝ, E7) y (W y)) +
      ex21Bilin (tangentSpaceCastModel 𝓘(ℝ, E7) y (Z y))
        (tangentSpaceCastModel 𝓘(ℝ, E7) y (cov0 W y v))
    rw [hD Z y v hZ, hD W y v hW, add_comm],
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E7)⟩
  exact (congrArg (tangentSpaceCastModel 𝓘(ℝ, E7) x)
    (ex21Metric.isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC0 hY u)).trans
    (hD Y x u hY)

private lemma ex21LPCosymplectic_metric : ex21LPCosymplectic.metric = ex21Metric := rfl
private lemma ex21LPCosymplectic_φ (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x) :
    ex21LPCosymplectic.φ x u = ex21Phi x u := rfl
private lemma ex21LPCosymplectic_ξ (x : E7) : ex21LPCosymplectic.ξ x = ex21Xi x := rfl

theorem isLPCosymplectic_ex21 : ex21LPCosymplectic.IsLPCosymplectic := by
  refine ⟨fun Y x u hY ↦ ?_, fun x u ↦ ?_⟩
  · have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hφY := ex21LPCosymplectic.mdifferentiableAt_φ_apply hY
    apply (tangentSpaceCastModel 𝓘(ℝ, E7) x).injective
    rw [LorentzianAlmostParacontactMetricStructure.covDerivPhi_def, map_sub, map_zero,
      ex21LPCosymplectic.cov_def, ex21LPCosymplectic_metric, ex21_cov_eq_fderiv hφY u,
      ex21LPCosymplectic_φ, ex21Phi_cast x _, ex21_cov_eq_fderiv hY u]
    have hcomp : (fun y ↦ ex21LPCosymplectic.φ y (Y y)) = ex21PhiCLM ∘ (Y : E7 → E7) :=
      funext fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) y).injective (by
        rw [ex21LPCosymplectic_φ, ex21Phi_cast]; rfl)
    rw [hcomp, (ex21PhiCLM.hasFDerivAt.comp x hfY.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, sub_self]
  · apply (tangentSpaceCastModel 𝓘(ℝ, E7) x).injective
    rw [map_zero, ex21LPCosymplectic.cov_def, ex21LPCosymplectic_metric,
      ex21_cov_eq_fderiv (ex21LPCosymplectic.mdifferentiableAt_ξ x) u]
    have hconst : (ex21LPCosymplectic.ξ : E7 → E7) = fun _ ↦ eB 0 :=
      funext fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) y).injective (by
        rw [ex21LPCosymplectic_ξ, ex21Xi_cast]; rfl)
    rw [hconst, fderiv_const_apply, zero_apply]

theorem not_isLCSManifold_ex21 (α : E7 → ℝ) : ¬ ex21LPCosymplectic.IsLCSManifold α :=
  isLPCosymplectic_ex21.not_isLCSManifold (by rw [finrank_euclideanSpace_fin]; norm_num) α

private def ex21SubmanifoldCLM : E5 →L[ℝ] E7 :=
  (pB (n := 5) 0).smulRight (eB (n := 7) 0) + (pB (n := 5) 1).smulRight (eB (n := 7) 2) +
    (pB (n := 5) 2).smulRight (eB (n := 7) 4) + (pB (n := 5) 3).smulRight (eB (n := 7) 5) +
    (pB (n := 5) 4).smulRight (eB (n := 7) 6)
/-- Smooth `5`-dimensional submanifold slice `(t, x₂, x₄, x₅, x₆) ↦ (t, 0, x₂, 0, x₄, x₅, x₆)`
representing `x₁ = x₃ = 0` inside `(t, x₁, …, x₆)` coordinates (`main.tex:461`). -/
def ex21SubmanifoldMap : E5 → E7 := ex21SubmanifoldCLM

private def ex21LiteralTupleCLM : E5 →L[ℝ] E7 :=
  (pB (n := 5) 0).smulRight (eB (n := 7) 1) + (pB (n := 5) 1).smulRight (eB (n := 7) 3) +
    (pB (n := 5) 2).smulRight (eB (n := 7) 4) + (pB (n := 5) 3).smulRight (eB (n := 7) 5) +
    (pB (n := 5) 4).smulRight (eB (n := 7) 6)
/-- Literal coordinate-order tuple `(x₂, x₄, x₅, x₆, t) ↦ (0, x₂, 0, x₄, x₅, x₆, t)`
printed in `main.tex:461`. -/
def ex21LiteralTupleMap : E5 → E7 := ex21LiteralTupleCLM

private lemma ex21SubmanifoldCLM_apply (y : E5) (i : Fin 7) :
    ex21SubmanifoldCLM y i =
      if i = 0 then y 0 else if i = 2 then y 1 else if i = 4 then y 2
      else if i = 5 then y 3 else if i = 6 then y 4 else 0 := by
  fin_cases i <;>
    (simp only [ex21SubmanifoldCLM, add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, pB, PiLp.add_apply, PiLp.smul_apply, eB_apply, smul_eq_mul];
     norm_num)

private lemma mfderiv_clm_eq (L : E5 →L[ℝ] E7) (y : E5) (v : TangentSpace 𝓘(ℝ, E5) y) :
    tangentSpaceCastModel 𝓘(ℝ, E7) (L y) (mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) L y v) =
      L (tangentSpaceCastModel 𝓘(ℝ, E5) y v) := by
  rw [mfderiv_eq_fderiv]; change fderiv ℝ L y v = L v; rw [L.fderiv]

/-- The paper's vector field `h₁ = ∂_{x₄}` (`main.tex:462`). -/
def ex21H1 (x : E7) : TangentSpace 𝓘(ℝ, E7) x := ex21Basis x 4
/-- The paper's vector field `h₂ = ξ = ∂_t` (`main.tex:462`). -/
def ex21H2 (x : E7) : TangentSpace 𝓘(ℝ, E7) x := ex21Xi x
/-- The paper's vector field `h₃ = ∂_{x₁} + x₄ ∂_t` (`main.tex:462`). -/
def ex21H3 (x : E7) : TangentSpace 𝓘(ℝ, E7) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).symm (eB 1 + x 4 • eB 0)
/-- The paper's vector field `h₄ = ∂_{x₆}` (`main.tex:462`). -/
def ex21H4 (x : E7) : TangentSpace 𝓘(ℝ, E7) x := ex21Basis x 6
/-- The paper's vector field `h₅ = ∂_{x₂} + x₆ ∂_t` (`main.tex:462`). -/
def ex21H5 (x : E7) : TangentSpace 𝓘(ℝ, E7) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).symm (eB 2 + x 6 • eB 0)
/-- Sample point `(0, 0, 1, 0, 0) ∈ E5` mapping to `(0, 0, 0, 0, 1, 0, 0)` (`x₄ = 1`) on `M`. -/
def ex21SamplePt : E5 := EuclideanSpace.single (2 : Fin 5) 1

private lemma ex21H1_cast (x : E7) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21H1 x) = eB 4 := ex21Basis_cast x 4
private lemma ex21H3_cast (x : E7) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21H3 x) = eB 1 + x 4 • eB 0 :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).apply_symm_apply _
private lemma ex21H5_cast (x : E7) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21H5 x) = eB 2 + x 6 • eB 0 :=
  (tangentSpaceCastModel 𝓘(ℝ, E7) x).apply_symm_apply _
private lemma ex21Phi_H1_cast (x : E7) :
    tangentSpaceCastModel 𝓘(ℝ, E7) x (ex21Phi x (ex21H1 x)) = -(eB 1) := by
  rw [ex21Phi_cast, ex21H1_cast]; ext i; fin_cases i <;> simp [ex21PhiCLM_apply, eB_apply]

/-- **Discrepancy audit of the §2.1 example** (`main.tex:457–463`):
1. `g(e₀, ξ) = -1 ≠ 1 = η(e₀)` (sign error in `η = dt`, whereas `η = -dt` is LP-cosymplectic);
2. `φ(e₁) = -e₄ ≠ e₁ + η(e₁) ξ` and `∇_u ξ = 0 ≠ α • φ(u)` for any `α ≠ 0` (so it is NOT `(LCS)_7`);
3. on the `x₁ = x₃ = 0` submanifold `M`, `h₃ = ∂_{x₁} + x₄ ∂_t` is not tangent to `M`,
   `φ(h₅) = -∂_{x₅}` is tangent (not normal) to `M`, `φ(h₁) = -∂_{x₁}` is normal to `M` (not
   tangent and not in `span{h₁, h₃}`), and on the literal tuple `(0, x₂, 0, x₄, x₅, x₆, t)` even
   `ξ = ∂_t` is not tangent to `M`. -/
theorem lcs_example_discrepancies :
    ex21Metric (0 : E7) (ex21Basis 0 0) (ex21Xi 0) = -1 ∧
    ex21EtaLit (0 : E7) (ex21Basis 0 0) = 1 ∧
    ex21Metric (0 : E7) (ex21Basis 0 0) (ex21Xi 0) ≠ ex21EtaLit (0 : E7) (ex21Basis 0 0) ∧
    ex21LPCosymplectic.IsLPCosymplectic ∧
    (∀ α : E7 → ℝ, ¬ ex21LPCosymplectic.IsLCSManifold α) ∧
    ex21Phi (0 : E7) (ex21Basis 0 1) = -ex21Basis (0 : E7) 4 ∧
    ex21Phi (0 : E7) (ex21Basis 0 1) ≠
      ex21Basis (0 : E7) 1 + ex21EtaLit (0 : E7) (ex21Basis 0 1) • ex21Xi (0 : E7) ∧
    (∀ (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x),
      ex21Metric.leviCivitaConnection ex21Xi x u = 0) ∧
    (∀ (x : E7) (α : ℝ), α ≠ 0 →
      ex21Metric.leviCivitaConnection ex21Xi x (ex21Basis x 1) ≠ α • ex21Phi x (ex21Basis x 1)) ∧
    (∀ y : E5, ex21H3 (ex21SubmanifoldMap y) ∉
      LinearMap.range (mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) ex21SubmanifoldMap y).toLinearMap) ∧
    (∀ y : E5,
      ex21Phi (ex21SubmanifoldMap y) (ex21H5 (ex21SubmanifoldMap y)) ∈
        LinearMap.range (mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) ex21SubmanifoldMap y).toLinearMap ∧
      ex21Phi (ex21SubmanifoldMap y) (ex21H5 (ex21SubmanifoldMap y)) ∉
        normalSpace (I_M := 𝓘(ℝ, E5)) ex21Metric ex21SubmanifoldMap y) ∧
    (∀ y : E5,
      ex21Phi (ex21SubmanifoldMap y) (ex21H1 (ex21SubmanifoldMap y)) ∈
        normalSpace (I_M := 𝓘(ℝ, E5)) ex21Metric ex21SubmanifoldMap y ∧
      ex21Phi (ex21SubmanifoldMap y) (ex21H1 (ex21SubmanifoldMap y)) ∉
        LinearMap.range (mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) ex21SubmanifoldMap y).toLinearMap) ∧
    ex21Phi (ex21SubmanifoldMap ex21SamplePt) (ex21H1 (ex21SubmanifoldMap ex21SamplePt)) ∉
      Submodule.span ℝ ({ex21H1 (ex21SubmanifoldMap ex21SamplePt),
        ex21H3 (ex21SubmanifoldMap ex21SamplePt)} :
          Set (TangentSpace 𝓘(ℝ, E7) (ex21SubmanifoldMap ex21SamplePt))) ∧
    (∀ y : E5, ex21Xi (ex21LiteralTupleMap y) ∉
      LinearMap.range (mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) ex21LiteralTupleMap y).toLinearMap) := by
  have hg_e0_ξ : ex21Metric (0 : E7) (ex21Basis 0 0) (ex21Xi 0) = -1 := by
    rw [ex21Metric_apply, ex21Basis_cast, ex21Xi_cast]; simp [eB_apply]
  have hη_e0 : ex21EtaLit (0 : E7) (ex21Basis 0 0) = 1 := by
    rw [ex21EtaLit_apply, ex21Basis_cast]; simp [eB_apply]
  have hφ_e1 : ∀ x : E7, ex21Phi x (ex21Basis x 1) = -ex21Basis x 4 := fun x ↦ by
    apply (tangentSpaceCastModel 𝓘(ℝ, E7) x).injective
    rw [ex21Phi_cast, map_neg, ex21Basis_cast, ex21Basis_cast]
    ext i; fin_cases i <;> simp [ex21PhiCLM_apply, eB_apply]
  have hcov_ξ : ∀ (x : E7) (u : TangentSpace 𝓘(ℝ, E7) x),
      ex21Metric.leviCivitaConnection ex21Xi x u = 0 := fun x u ↦
    isLPCosymplectic_ex21.cov_ξ_eq_zero x u
  refine ⟨hg_e0_ξ, hη_e0, by rw [hg_e0_ξ, hη_e0]; norm_num, isLPCosymplectic_ex21,
    not_isLCSManifold_ex21, hφ_e1 0, ?_, hcov_ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [hφ_e1 0] at heq
    have hc := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) (0 : E7) w) 1) heq
    rw [map_neg, map_add, map_smul, ex21Basis_cast, ex21Basis_cast, ex21Xi_cast] at hc
    simp [eB_apply] at hc
  · intro x α hα h; rw [hcov_ξ x (ex21Basis x 1), hφ_e1 x, eq_comm] at h
    have hc := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) x w) 4) h
    rw [map_smul, map_neg, map_zero, ex21Basis_cast] at hc
    simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, eB_apply] at hc
    norm_num at hc; exact hα hc
  · intro y ⟨v, hv⟩
    have hc := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) (ex21SubmanifoldMap y) w) 1) hv
    rw [ContinuousLinearMap.coe_coe, show ex21SubmanifoldMap = ex21SubmanifoldCLM from rfl,
      mfderiv_clm_eq, ex21SubmanifoldCLM_apply, ex21H3_cast] at hc
    simp [eB_apply] at hc
  · intro y
    have hφ5 : tangentSpaceCastModel 𝓘(ℝ, E7) (ex21SubmanifoldMap y)
        (ex21Phi (ex21SubmanifoldMap y) (ex21H5 (ex21SubmanifoldMap y))) = -(eB 5) := by
      rw [ex21Phi_cast, ex21H5_cast]; ext i; fin_cases i <;> simp [ex21PhiCLM_apply, eB_apply]
    let v : TangentSpace 𝓘(ℝ, E5) y := (tangentSpaceCastModel 𝓘(ℝ, E5) y).symm (-(eB 3))
    have hmv : mfderiv 𝓘(ℝ, E5) 𝓘(ℝ, E7) ex21SubmanifoldMap y v =
        ex21Phi (ex21SubmanifoldMap y) (ex21H5 (ex21SubmanifoldMap y)) := by
      apply (tangentSpaceCastModel 𝓘(ℝ, E7) (ex21SubmanifoldMap y)).injective
      rw [hφ5, show ex21SubmanifoldMap = ex21SubmanifoldCLM from rfl, mfderiv_clm_eq,
        show tangentSpaceCastModel 𝓘(ℝ, E5) y v = -(eB 3) from
          (tangentSpaceCastModel 𝓘(ℝ, E5) y).apply_symm_apply _, map_neg]
      congr 1; ext i; fin_cases i <;> simp [ex21SubmanifoldCLM_apply, eB_apply]
    refine ⟨⟨v, hmv⟩, fun hn ↦ ?_⟩
    have hm := (mem_normalSpace_iff ex21Metric ex21SubmanifoldMap y _).mp hn v
    rw [hmv, ex21Metric_apply, hφ5] at hm; simp [eB_apply] at hm
  · intro y; refine ⟨?_, ?_⟩
    · rw [mem_normalSpace_iff]; intro v
      rw [ex21Metric_apply, show ex21SubmanifoldMap = ex21SubmanifoldCLM from rfl,
        mfderiv_clm_eq, ex21Phi_H1_cast]
      simp [ex21SubmanifoldCLM_apply, eB_apply]
    · rintro ⟨v, hv⟩
      have hc := congrArg
        (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) (ex21SubmanifoldMap y) w) 1) hv
      rw [ContinuousLinearMap.coe_coe, show ex21SubmanifoldMap = ex21SubmanifoldCLM from rfl,
        mfderiv_clm_eq, ex21SubmanifoldCLM_apply, ex21Phi_H1_cast] at hc
      simp [eB_apply] at hc
  · intro hmem; rw [Submodule.mem_span_pair] at hmem; obtain ⟨a, b, hab⟩ := hmem
    have hx4 : ex21SubmanifoldMap ex21SamplePt 4 = 1 := by
      change ex21SubmanifoldCLM (EuclideanSpace.single (2 : Fin 5) 1) 4 = 1
      simp [ex21SubmanifoldCLM_apply, EuclideanSpace.single]
    have hc0 := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) _ w) 0) hab
    have hc1 := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) _ w) 1) hab
    rw [map_add, map_smul, map_smul, ex21H1_cast, ex21H3_cast, hx4, one_smul,
      ex21Phi_H1_cast] at hc0 hc1
    simp [eB_apply] at hc0 hc1; linarith
  · intro y ⟨v, hv⟩
    have hc := congrArg (fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E7) (ex21LiteralTupleMap y) w) 0) hv
    rw [ContinuousLinearMap.coe_coe, show ex21LiteralTupleMap = ex21LiteralTupleCLM from rfl,
      mfderiv_clm_eq, ex21Xi_cast] at hc
    simp [ex21LiteralTupleCLM, pB, eB_apply] at hc

end Section21Example

/-! ### 6. Joint Non-Vacuity Witnesses (`§2.1`) -/

section NonVacuity

/-- Joint non-vacuity witness on `warped3IdCR` inside the curved `(LCS)_3`-manifold `warped3LCS`. -/
theorem lcs_witness_warped3IdCR :
    warped3LCS.IsLCSManifold (fun _ ↦ 1) ∧
    (∃ (p : Warped3Space) (u v w : TangentSpace 𝓘(ℝ, E2 × ℝ) p),
      warped3LCS.cov.curvatureTensor p u v w ≠ 0) ∧
    warped3IdCR.IsXiHorizontal ∧
    (∀ p : Warped3Space, warped3IdCR.horiz p ≠ ⊥) ∧
    IsTotallyGeodesic warped3IdCR.isImmersion ∧
    IsTotallyUmbilical warped3IdCR.isImmersion ∧
    IsDistribTotallyGeodesic warped3IdCR.isImmersion warped3IdCR.horiz ∧
    IsDistribTotallyGeodesic warped3IdCR.isImmersion warped3IdCR.vert ∧
    IsMixedTotallyGeodesic warped3IdCR.isImmersion warped3IdCR.horiz warped3IdCR.vert ∧
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E2 × ℝ) warped3IdCR.horiz ∧
    IsDistribLeafTotallyGeodesic warped3LCS.metric warped3IdCR.horiz ∧
    IsDistribLeafTotallyGeodesic warped3LCS.metric warped3IdCR.vert := by
  have hleafH : IsDistribLeafTotallyGeodesic warped3LCS.metric warped3IdCR.horiz :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ Submodule.mem_top
  have hleafV : IsDistribLeafTotallyGeodesic warped3LCS.metric warped3IdCR.vert :=
    (thm_2_1_6 warped3IdCR isLCSManifold_warped3LCS warped3IdCR_isXiHorizontal).mpr
      (fun x X _ W hW ↦ by
        rw [(vert_eq_bot_of_ξ_tan_mem_horiz warped3IdCR isLCSManifold_warped3LCS
          (warped3IdCR_isXiHorizontal x)).1, Submodule.mem_bot] at hW
        rw [hW, map_zero, map_zero, shapeOp_zero, LinearMap.zero_apply, smul_zero, add_zero]) |>.2
  exact ⟨isLCSManifold_warped3LCS, warped3LCS_exists_curvature_ne_zero,
    warped3IdCR_isXiHorizontal, warped3IdCR_horiz_ne_bot, warped3IdCR_isTotallyGeodesic,
    warped3IdCR_isTotallyUmbilical, fun x _ _ _ _ ↦ warped3IdCR_isTotallyGeodesic x _ _,
    fun x _ _ _ _ ↦ warped3IdCR_isTotallyGeodesic x _ _,
    fun x _ _ _ _ ↦ warped3IdCR_isTotallyGeodesic x _ _,
    hleafH.isInvolutiveDistribution, hleafH, hleafV⟩

/-- Joint non-vacuity witness on `warped3SplitCR` inside the curved `(LCS)_3`-manifold
`warped3LCS`. -/
theorem lcs_witness_warped3SplitCR :
    warped3LCS.IsLCSManifold (fun _ ↦ 1) ∧
    (∃ (p : Warped3Space) (u v w : TangentSpace 𝓘(ℝ, E2 × ℝ) p),
      warped3LCS.cov.curvatureTensor p u v w ≠ 0) ∧
    warped3SplitCR.IsXiVertical ∧
    (∀ p : Warped3Space, warped3SplitCR.horiz p ≠ ⊥ ∧ warped3SplitCR.vert p ≠ ⊥) ∧
    (∀ p : Warped3Space, Module.finrank ℝ (warped3SplitCR.horiz p) = 2 ∧
      Module.finrank ℝ (warped3SplitCR.vert p) = 1) ∧
    IsTotallyGeodesic warped3SplitCR.isImmersion ∧
    IsTotallyUmbilical warped3SplitCR.isImmersion ∧
    IsDistribTotallyGeodesic warped3SplitCR.isImmersion warped3SplitCR.horiz ∧
    IsDistribTotallyGeodesic warped3SplitCR.isImmersion warped3SplitCR.vert ∧
    IsMixedTotallyGeodesic warped3SplitCR.isImmersion warped3SplitCR.horiz warped3SplitCR.vert ∧
    IsDistribLeafTotallyGeodesic warped3LCS.metric warped3SplitCR.vert ∧
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E2 × ℝ) warped3SplitCR.vert :=
  ⟨isLCSManifold_warped3LCS, warped3LCS_exists_curvature_ne_zero, warped3SplitCR_isXiVertical,
    fun p ↦ ⟨warped3SplitCR_horiz_ne_bot p, warped3SplitCR_vert_ne_bot p⟩,
    fun p ↦ ⟨warped3SplitCR_finrank_horiz p, warped3SplitCR_finrank_vert p⟩,
    warped3SplitCR_isTotallyGeodesic,
    warped3SplitCR_isTotallyGeodesic.isTotallyUmbilical warped3SplitCR.isImmersion,
    fun x _ _ _ _ ↦ warped3SplitCR_isTotallyGeodesic x _ _,
    fun x _ _ _ _ ↦ warped3SplitCR_isTotallyGeodesic x _ _,
    warped3SplitCR_isMixedTotallyGeodesic, warped3SplitCR_vert_leafTotallyGeodesic,
    warped3SplitCR_vert_isInvolutive⟩

end NonVacuity

end Papers.arxiv_2106_04946

end
