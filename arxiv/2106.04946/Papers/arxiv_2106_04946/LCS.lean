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

/-!
# CR-Submanifolds of `(LCS)_n`-Manifolds (`arXiv:2106.04946`, §1 and §2.1)

Formalizes the §1 `(LCS)_n` identities and `(1.19)` refutation together with all general §2.1
results on CR-submanifolds of `(LCS)_n`-manifolds:
- §1 `(1.10)` (`eq_1_10_rho_eq`), `(1.12)` rank (`finrank_range_φ_eq`), `(1.14)` (`eq_1_14`),
  `(1.15)` (`eq_1_15`), repaired `(1.17)` (`eq_1_17_repaired`), and `(1.19)` refutation
  (`not_satisfies_eq_1_19`);
- §2.1 structural collapse lemmas (`mem_span_ξ_tan_of_mem_vert`, `finrank_vert_le_one`,
  `vert_eq_bot_of_ξ_tan_mem_horiz`, `sff_ξ_tan_eq_zero_of_isLCSManifold`);
- Propositions 2.1.1, 2.1.2, 2.1.3 (`prop_2_1_3_horiz`, `prop_2_1_3_vert`, and
  `prop_2_1_3_vert_unconditional`); Lemma 2.1.1; Theorems 2.1.2, 2.1.3, 2.1.4, 2.1.5, 2.1.6;
  Corollary 2.1.2; and Theorem 2.1.7 (both the vacuity theorem
  `no_unit_vert_of_xiHorizontal` and the four literal identities `(i)`–`(iv)`).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

/-! ### 1. Section 1 `(LCS)_n` Identities and `(1.19)` Refutation -/

section Section1

/-- **Equation `(1.10)`** (`main.tex:79`): if `dα = ρ η`, then `ρ x = -dα_x(ξ_x)`. -/
theorem eq_1_10_rho_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : LorentzianAlmostParacontactMetricStructure I M) {α ρ : M → ℝ}
    (hα : ∀ (x : M) (u : TangentSpace I x), mvfderiv I α x u = ρ x * S.η x u) (x : M) :
    ρ x = -mvfderiv I α x (S.ξ x) := by
  have h := hα x (S.ξ x)
  rw [S.η_ξ] at h
  linarith

/-- **Equation `(1.12)` (rank of `φ`)** (`main.tex:87`): `rank(φ_x) = dim M - 1` everywhere
(equals `2n` when ambient dimension is odd `2n + 1`). -/
theorem finrank_range_φ_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : LorentzianAlmostParacontactMetricStructure I M) (x : M) :
    Module.finrank ℝ (LinearMap.range (S.φ x)) = Module.finrank ℝ E - 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [S.φ_def, (S.toLorentzianParacontact x).range_φ,
    (S.toLorentzianParacontact x).finrank_ker_η]
  rfl

/-- **Equation `(1.14)`** (`main.tex:93`): on an `(LCS)_n`-manifold with `dα = ρ η`,
`R̄(u, v)ξ = (α² - ρ)(η(v) u - η(u) v)`. -/
theorem eq_1_14
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] (S : LorentzianAlmostParacontactMetricStructure I M) {α ρ : M → ℝ}
    (hLCS : S.IsLCSManifold α)
    (hα : ∀ (x : M) (u : TangentSpace I x), mvfderiv I α x u = ρ x * S.η x u)
    (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) =
      (α x ^ 2 - ρ x) • (S.η x v • u - S.η x u • v) := by
  rw [hLCS.curvatureTensor_ξ_right x u v, hα x u, hα x v]
  module

/-- **Equation `(1.15)`** (`main.tex:96`): on an `(LCS)_n`-manifold with `dα = ρ η`,
`R̄(ξ, u)ξ = (α² - ρ)(η(u) ξ + u)`. -/
theorem eq_1_15
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] (S : LorentzianAlmostParacontactMetricStructure I M) {α ρ : M → ℝ}
    (hLCS : S.IsLCSManifold α)
    (hα : ∀ (x : M) (u : TangentSpace I x), mvfderiv I α x u = ρ x * S.η x u)
    (x : M) (u : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) u (S.ξ x) =
      (α x ^ 2 - ρ x) • (S.η x u • S.ξ x + u) := by
  rw [eq_1_14 S hLCS hα x (S.ξ x) u, S.η_ξ]
  module

/-- **Repaired equation `(1.17)`** (`main.tex:103`): on an `(LCS)_n`-manifold with `dα = ρ η`,
`R̄(u, v) w = φ(R̄(u, v) w) - (α² - ρ)(g(v, w) η(u) - g(u, w) η(v)) ξ`. -/
theorem eq_1_17_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] (S : LorentzianAlmostParacontactMetricStructure I M) {α ρ : M → ℝ}
    (hLCS : S.IsLCSManifold α)
    (hα : ∀ (x : M) (u : TangentSpace I x), mvfderiv I α x u = ρ x * S.η x u)
    (x : M) (u v w : TangentSpace I x) :
    S.cov.curvatureTensor x u v w =
      S.φ x (S.cov.curvatureTensor x u v w) -
        ((α x ^ 2 - ρ x) * (S.metric x v w * S.η x u - S.metric x u w * S.η x v)) • S.ξ x := by
  have hη : S.η x (S.cov.curvatureTensor x u v w) =
      (α x ^ 2 - ρ x) * (S.metric x v w * S.η x u - S.metric x u w * S.η x v) := by
    rw [← S.metric_ξ_right,
      S.isLeviCivitaConnection.apply_curvatureTensor_eq_neg x u v w (S.ξ x),
      eq_1_14 S hLCS hα x u v, S.metric.apply_comm x w]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    ring
  rw [hLCS.φ_eq_add_η_smul_ξ x _, hη]
  abel

/-- **Refutation of `(1.19)`**: no nonempty Lorentzian almost paracontact metric manifold can
satisfy `(∇_X φ) Y = g(X, Y) ξ + 2 η(X) η(Y) ξ` identically (already failing at `X = Y = ξ`). -/
theorem not_satisfies_eq_1_19
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Nonempty M] (S : LorentzianAlmostParacontactMetricStructure I M) :
    ¬ ∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
      MDiffAt (T% Y) x →
      S.covDerivPhi Y x u =
        S.metric x u (Y x) • S.ξ x + (2 * S.η x u * S.η x (Y x)) • S.ξ x := by
  intro h
  let x : M := Classical.arbitrary M
  have heq := congrArg (S.η x) (h S.ξ x (S.ξ x) (S.mdifferentiableAt_ξ x))
  rw [S.covDerivPhi_ξ, map_neg, S.η_φ, neg_zero, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, S.metric_ξ_ξ, S.η_ξ] at heq
  norm_num at heq

end Section1

/-! ### 2. Section 2.1 Structural Collapse Lemmas on `(LCS)_n`-CR-Submanifolds -/

section LCSStructural

variable
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  {S : LorentzianAlmostParacontactMetricStructure I_N N}
  {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
  (C : LorentzianCRSubmanifold S g_M ι)

/-- On an `(LCS)_n`-manifold, every vertical vector satisfies `v = -(η_tan x v) • ξ_tan x`. -/
theorem eq_neg_η_tan_smul_ξ_tan_of_mem_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    v = -(C.η_tan x v) • C.ξ_tan x := by
  have hφ : S.φ (ι x) (mfderiv I_M I_N ι x v) =
      mfderiv I_M I_N ι x (v + C.η_tan x v • C.ξ_tan x) := by
    rw [hLCS.φ_eq_add_η_smul_ξ, map_add, map_smul, C.mfderiv_ξ_tan, C.η_tan_eq_η]
  have hnorm : S.φ (ι x) (mfderiv I_M I_N ι x v) ∈ normalSpace (I_M := I_M) S.metric ι x :=
    C.φ_vert x hv
  have h0 : mfderiv I_M I_N ι x (v + C.η_tan x v • C.ξ_tan x) = 0 := by
    have hp := normalProj_apply_of_mem_normalSpace g_M x hnorm
    rw [hφ, normalProj_apply_mfderiv C.isImmersion] at hp
    exact hp.symm
  have hsum : v + C.η_tan x v • C.ξ_tan x = 0 :=
    C.isImmersion.mfderiv_injective x (h0.trans (map_zero _).symm)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hsum

/-- On an `(LCS)_n`-manifold, every vector in `D^⊥_x` lies in `ℝ ∙ ξ_tan x`. -/
theorem mem_span_ξ_tan_of_mem_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    v ∈ ℝ ∙ C.ξ_tan x := by
  rw [Submodule.mem_span_singleton]
  exact ⟨-(C.η_tan x v), (eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv).symm⟩

/-- On an `(LCS)_n`-manifold, `dim (D^⊥_x) ≤ 1` at every point `x : M`. -/
theorem finrank_vert_le_one {α : N → ℝ} (hLCS : S.IsLCSManifold α) (x : M) :
    Module.finrank ℝ (C.vert x) ≤ 1 := by
  have hle : C.vert x ≤ ℝ ∙ C.ξ_tan x := fun _ hv ↦ mem_span_ξ_tan_of_mem_vert C hLCS hv
  exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton (C.ξ_tan_ne_zero x))

/-- On an `(LCS)_n`-manifold, if `ξ_tan x ∈ D_x`, then `D^⊥_x = ⊥` and `D_x = ⊤`. -/
theorem vert_eq_bot_of_ξ_tan_mem_horiz {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} (hξ : C.ξ_tan x ∈ C.horiz x) :
    C.vert x = ⊥ ∧ C.horiz x = ⊤ := by
  have hv_bot : C.vert x = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hη : C.η_tan x v = 0 := C.orthogonal x hξ hv
    have heq := eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv
    rw [hη, neg_zero, zero_smul] at heq
    rw [heq]
    exact Submodule.zero_mem ⊥
  refine ⟨hv_bot, ?_⟩
  have hcod := (C.isCompl x).codisjoint
  rw [hv_bot, codisjoint_bot] at hcod
  exact hcod

/-- On an `(LCS)_n`-manifold, the second fundamental form vanishes whenever one slot is `ξ_tan`:
`h(u, ξ_tan) = 0`. -/
theorem sff_ξ_tan_eq_zero_of_isLCSManifold {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (x : M) (u : TangentSpace I_M x) :
    sff g_M S.metric ι C.isImmersion x u (C.ξ_tan x) = 0 := by
  rw [sff_eq_normalProj_of_section C.isImmersion (C.mdifferentiableAt_ξ_tan x) u]
  have hfun : (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y)) = fun y ↦ S.ξ (ι y) :=
    funext C.mfderiv_ξ_tan
  have hs_diff : PullbackMDiffAt C.isImmersion (fun y ↦ S.ξ (ι y)) x := by
    have hξ := mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_ξ_tan x)
    rwa [hfun] at hξ
  have hcongr := ambientCov_congr_of_eventuallyEq C.isImmersion
    (mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_ξ_tan x))
    hs_diff (Filter.Eventually.of_forall fun y ↦ C.mfderiv_ξ_tan y)
  rw [congrArg (fun L ↦ L u) hcongr,
    ambientCov_comp_apply C.isImmersion (S.mdifferentiableAt_ξ (ι x)) u,
    ← S.cov_def, hLCS.cov_ξ_eq_add_η_smul_ξ]
  have htan : α (ι x) • (mfderiv I_M I_N ι x u + S.η (ι x) (mfderiv I_M I_N ι x u) • S.ξ (ι x)) =
      mfderiv I_M I_N ι x (α (ι x) • (u + C.η_tan x u • C.ξ_tan x)) := by
    rw [map_smul, map_add, map_smul, C.mfderiv_ξ_tan, C.η_tan_eq_η]
  rw [htan, normalProj_apply_mfderiv C.isImmersion]

/-- Symmetry companion: `h(ξ_tan, u) = 0` on an `(LCS)_n`-manifold. -/
theorem sff_ξ_tan_left_eq_zero_of_isLCSManifold {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (x : M) (u : TangentSpace I_M x) :
    sff g_M S.metric ι C.isImmersion x (C.ξ_tan x) u = 0 := by
  rw [sff_symm C.isImmersion, sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x u]

/-- Consequently, `h(u, v) = 0` for all `v ∈ D^⊥_x` on an `(LCS)_n`-manifold. -/
theorem sff_eq_zero_of_mem_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} (u : TangentSpace I_M x) {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    sff g_M S.metric ι C.isImmersion x u v = 0 := by
  rw [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv, ← sffBilin_apply, map_smul, sffBilin_apply,
    sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x u, smul_zero]

include C in
/-- On an `(LCS)_n`-manifold, `φ` acts as the identity on the normal space `T^⊥_x M`. -/
theorem phi_apply_of_mem_normalSpace {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} {Nvec : TangentSpace I_N (ι x)}
    (hN : Nvec ∈ normalSpace (I_M := I_M) S.metric ι x) :
    S.φ (ι x) Nvec = Nvec := by
  rw [hLCS.φ_eq_add_η_smul_ξ]
  have hη : S.η (ι x) Nvec = 0 := by
    rw [← S.metric_ξ_left, ← C.mfderiv_ξ_tan]
    exact (mem_normalSpace_iff S.metric ι x Nvec).mp hN (C.ξ_tan x)
  rw [hη, zero_smul, add_zero]

private lemma η_tan_zero_apply (x : M) : C.η_tan x 0 = 0 := by
  change g_M x (C.ξ_tan x) 0 = 0
  rw [map_zero]

private theorem leviCivitaConnection_ξ_tan_of_mem_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    g_M.leviCivitaConnection C.ξ_tan x v = 0 := by
  apply C.isImmersion.mfderiv_injective x
  rw [map_zero]
  have hgauss := ambientCov_mfderiv_eq_add_sff C.isImmersion (C.mdifferentiableAt_ξ_tan x) v
  rw [sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x v, add_zero] at hgauss
  have hfun : (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y)) = fun y ↦ S.ξ (ι y) :=
    funext C.mfderiv_ξ_tan
  have hs_diff : PullbackMDiffAt C.isImmersion (fun y ↦ S.ξ (ι y)) x := by
    have hξ := mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_ξ_tan x)
    rwa [hfun] at hξ
  have hcongr := ambientCov_congr_of_eventuallyEq C.isImmersion
    (mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_ξ_tan x))
    hs_diff (Filter.Eventually.of_forall fun y ↦ C.mfderiv_ξ_tan y)
  rw [← hgauss, congrArg (fun L ↦ L v) hcongr,
    ambientCov_comp_apply C.isImmersion (S.mdifferentiableAt_ξ (ι x)) v,
    ← S.cov_def, hLCS.cov_ξ_eq, eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv,
    map_smul, map_smul, C.mfderiv_ξ_tan, S.φ_ξ, smul_zero, smul_zero]

end LCSStructural

/-! ### 3. Section 2.1 Propositions, Lemmas, Theorems, and Corollaries -/

section LCSTheorems

variable
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  {S : LorentzianAlmostParacontactMetricStructure I_N N}
  {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
  (C : LorentzianCRSubmanifold S g_M ι)

/-- **Proposition 2.1.1**: `M` is `D`-totally geodesic iff `A_N X ∈ D^⊥` for every `X ∈ D` and
every normal vector `N`. -/
theorem prop_2_1_1 :
    IsDistribTotallyGeodesic C.isImmersion C.horiz ↔
      ∀ (x : M) (u : TangentSpace I_M x) (Nvec : TangentSpace I_N (ι x)),
        u ∈ C.horiz x → Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
        shapeOp C.isImmersion x Nvec u ∈ C.vert x := by
  constructor
  · intro htg x u Nvec hu _
    rw [C.mem_vert_iff_forall_horiz]
    intro v hv
    rw [g_M.apply_comm, apply_shapeOp_apply, htg x hu hv, map_zero, zero_apply]
  · intro hsh x u v hu hv
    refine eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ ?_
    rw [← apply_shapeOp_apply C.isImmersion x Nvec u v, g_M.apply_comm]
    exact C.orthogonal x hv (hsh x u Nvec hu hN)

/-- **Proposition 2.1.2**: `M` is `D^⊥`-totally geodesic iff `A_N X ∈ D` for every `X ∈ D^⊥` and
every normal vector `N`. -/
theorem prop_2_1_2 :
    IsDistribTotallyGeodesic C.isImmersion C.vert ↔
      ∀ (x : M) (u : TangentSpace I_M x) (Nvec : TangentSpace I_N (ι x)),
        u ∈ C.vert x → Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
        shapeOp C.isImmersion x Nvec u ∈ C.horiz x := by
  constructor
  · intro htg x u Nvec hu _
    rw [C.mem_horiz_iff_forall_vert]
    intro v hv
    rw [apply_shapeOp_apply, htg x hu hv, map_zero, zero_apply]
  · intro hsh x u v hu hv
    refine eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ ?_
    rw [← apply_shapeOp_apply C.isImmersion x Nvec u v]
    exact C.orthogonal x (hsh x u Nvec hu hN) hv

/-- **Theorem 2.1.2 (Part 1)**: If `M` is a `ξ`-horizontal CR-submanifold of an `(LCS)_n`-manifold,
then `D` is involutive iff `h(X, φ Y) = h(φ X, Y)` for all `X, Y ∈ D`. -/
theorem thm_2_1_2_horiz {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiHorizontal) :
    TauCeti.IsInvolutiveDistribution I_M C.horiz ↔
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
        sff g_M S.metric ι C.isImmersion x u (C.tanPhi x v) =
          sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) v := by
  have htop : ∀ x : M, C.horiz x = ⊤ :=
    fun x ↦ (vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).2
  have hinv : TauCeti.IsInvolutiveDistribution I_M C.horiz := by
    rw [TauCeti.isInvolutiveDistribution_iff]
    intro U _ V W _ _ _ _ x _
    rw [htop x]
    exact Submodule.mem_top
  have hsff : ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
      sff g_M S.metric ι C.isImmersion x u (C.tanPhi x v) =
        sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) v := by
    intro x u v _ _
    have htan : ∀ w : TangentSpace I_M x, C.tanPhi x w = w + C.η_tan x w • C.ξ_tan x := by
      intro w
      apply C.isImmersion.mfderiv_injective x
      have hwh : w ∈ C.horiz x := by rw [htop x]; exact Submodule.mem_top
      rw [C.mfderiv_tanPhi_of_mem_horiz hwh, hLCS.φ_eq_add_η_smul_ξ, map_add, map_smul,
        C.mfderiv_ξ_tan, C.η_tan_eq_η]
    rw [htan v, htan u]
    simp only [← sffBilin_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    simp only [sffBilin_apply, sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x u,
      sff_ξ_tan_left_eq_zero_of_isLCSManifold C hLCS x v, smul_zero, add_zero]
  exact ⟨fun _ ↦ hsff, fun _ ↦ hinv⟩

/-- **Theorem 2.1.2 (Part 2)**: If `M` is a `ξ`-vertical CR-submanifold of an `(LCS)_n`-manifold,
then `D^⊥` is involutive iff `A_{φ X} Y - A_{φ Y} X = α (η(Y) X - η(X) Y)` for all `X, Y ∈ D^⊥`. -/
theorem thm_2_1_2_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiVertical) :
    TauCeti.IsInvolutiveDistribution I_M C.vert ↔
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.vert x →
        shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x u)) v -
            shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u =
          α (ι x) • (C.η_tan x v • u - C.η_tan x u • v) := by
  have hinv : TauCeti.IsInvolutiveDistribution I_M C.vert := by
    rw [TauCeti.isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    have htor := g_M.isLeviCivitaConnection_leviCivitaConnection.torsion
    rw [CovariantDerivative.torsion_eq_zero_iff] at htor
    have hV_at : MDiffAt (T% V) x := (hV x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hW_at : MDiffAt (T% W) x := (hW x hx).mdifferentiableAt (hU.mem_nhds hx)
    rw [← htor hV_at hW_at]
    have hcov_mem : ∀ {A B : Π y : M, TangentSpace I_M y},
        MDiff[U] (T% A) → MDiff[U] (T% B) →
        (∀ y ∈ U, A y ∈ C.vert y) → (∀ y ∈ U, B y ∈ C.vert y) →
        g_M.leviCivitaConnection B x (A x) ∈ C.vert x := by
      intro A B hA hB hAD hBD
      have hB_at : MDiffAt (T% B) x := (hB x hx).mdifferentiableAt (hU.mem_nhds hx)
      let f : M → ℝ := fun y ↦ -(C.η_tan y (B y))
      have hf_at : MDiffAt f x := by
        have hη : MDiffAt (fun y ↦ g_M y (C.ξ_tan y) (B y)) x :=
          g_M.mdifferentiableAt_apply (C.mdifferentiableAt_ξ_tan x) hB_at
        exact hη.neg
      have hev : B =ᶠ[𝓝 x] f • C.ξ_tan := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS (hBD y hy)
      have hcongr := g_M.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hB_at (hf_at.smul_section (C.mdifferentiableAt_ξ_tan x)) Filter.univ_mem hev
      rw [congrArg (fun L ↦ L (A x)) hcongr,
        g_M.leviCivitaConnection.covariantDerivative_smul_section_apply
          hf_at (C.mdifferentiableAt_ξ_tan x) (A x),
        leviCivitaConnection_ξ_tan_of_mem_vert C hLCS (hAD x hx), smul_zero, zero_add]
      exact (C.vert x).smul_mem _ (hξ x)
    exact (C.vert x).sub_mem (hcov_mem hV hW hVD hWD) (hcov_mem hW hV hWD hVD)
  have hshape : ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.vert x →
      shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x u)) v -
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u =
        α (ι x) • (C.η_tan x v • u - C.η_tan x u • v) := by
    intro x u v hu hv
    have hφu : S.φ (ι x) (mfderiv I_M I_N ι x u) = 0 := by
      rw [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hu, map_smul, map_smul,
        C.mfderiv_ξ_tan, S.φ_ξ, smul_zero]
    have hφv : S.φ (ι x) (mfderiv I_M I_N ι x v) = 0 := by
      rw [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv, map_smul, map_smul,
        C.mfderiv_ξ_tan, S.φ_ξ, smul_zero]
    simp only [hφu, hφv, shapeOp_zero, LinearMap.zero_apply, sub_self]
    nth_rw 1 [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hu]
    nth_rw 2 [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hv]
    simp only [smul_smul]
    module
  exact ⟨fun _ ↦ hshape, fun _ ↦ hinv⟩

/-- **Theorem 2.1.2 (Combined)**: Both parts of Theorem 2.1.2 packaged together. -/
theorem thm_2_1_2 {α : N → ℝ} (hLCS : S.IsLCSManifold α) :
    (C.IsXiHorizontal →
      (TauCeti.IsInvolutiveDistribution I_M C.horiz ↔
        ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
          sff g_M S.metric ι C.isImmersion x u (C.tanPhi x v) =
            sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) v)) ∧
    (C.IsXiVertical →
      (TauCeti.IsInvolutiveDistribution I_M C.vert ↔
        ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.vert x → v ∈ C.vert x →
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x u)) v -
              shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x v)) u =
            α (ι x) • (C.η_tan x v • u - C.η_tan x u • v))) :=
  ⟨fun hξ ↦ thm_2_1_2_horiz C hLCS hξ, fun hξ ↦ thm_2_1_2_vert C hLCS hξ⟩

/-- **Proposition 2.1.3 (Horizontal part)**: If `M` is `D`-umbilic and `ξ`-horizontal in an
`(LCS)_n`-manifold, then `M` is `D`-totally geodesic. -/
theorem prop_2_1_3_horiz {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (humb : IsDistribUmbilic C.isImmersion C.horiz) (hξ : C.IsXiHorizontal) :
    IsDistribTotallyGeodesic C.isImmersion C.horiz := by
  intro x u v hu hv
  obtain ⟨L, _, hL⟩ := humb x
  have hξ_sff := hL (hξ x) (hξ x)
  rw [sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x (C.ξ_tan x), C.metric_ξ_tan_ξ_tan,
    neg_one_smul, eq_comm, neg_eq_zero] at hξ_sff
  rw [hL hu hv, hξ_sff, smul_zero]

/-- **Proposition 2.1.3 (Vertical branch — unconditional)**: any CR-submanifold of an
`(LCS)_n`-manifold is automatically `D^⊥`-totally geodesic (without needing `D`-umbilicity or
`ξ`-verticality). -/
theorem prop_2_1_3_vert_unconditional {α : N → ℝ} (hLCS : S.IsLCSManifold α) :
    IsDistribTotallyGeodesic C.isImmersion C.vert := by
  intro _ u _ _ hv
  exact sff_eq_zero_of_mem_vert C hLCS u hv

/-- **Proposition 2.1.3 (Vertical proof variant)**: If `M` is `D^⊥`-umbilic and `ξ`-vertical
in an `(LCS)_n`-manifold, then `M` is `D^⊥`-totally geodesic. -/
theorem prop_2_1_3_vert {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (humb : IsDistribUmbilic C.isImmersion C.vert) (hξ : C.IsXiVertical) :
    IsDistribTotallyGeodesic C.isImmersion C.vert := by
  intro x u v hu hv
  obtain ⟨L, _, hL⟩ := humb x
  have hξ_sff := hL (hξ x) (hξ x)
  rw [sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x (C.ξ_tan x), C.metric_ξ_tan_ξ_tan,
    neg_one_smul, eq_comm, neg_eq_zero] at hξ_sff
  rw [hL hu hv, hξ_sff, smul_zero]

/-- **Lemma 2.1.1**: `M` is mixed totally geodesic iff for every `x` and every normal vector `N`,
`A_N(D_x) ⊆ D_x` and `A_N(D^⊥_x) ⊆ D^⊥_x`. -/
theorem lemma_2_1_1 :
    IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert ↔
      ∀ (x : M) (Nvec : TangentSpace I_N (ι x)),
        Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
        (∀ u ∈ C.horiz x, shapeOp C.isImmersion x Nvec u ∈ C.horiz x) ∧
        (∀ v ∈ C.vert x, shapeOp C.isImmersion x Nvec v ∈ C.vert x) := by
  constructor
  · intro hmix x Nvec _
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rw [C.mem_horiz_iff_forall_vert]
      intro v hv
      rw [apply_shapeOp_apply, hmix x hu hv, map_zero, zero_apply]
    · rw [C.mem_vert_iff_forall_horiz]
      intro u hu
      rw [g_M.apply_comm, apply_shapeOp_apply, sff_symm C.isImmersion x v u, hmix x hu hv,
        map_zero, zero_apply]
  · intro hsh x u v hu hv
    refine eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero C.isImmersion x
      (sff_mem_normalSpace C.isImmersion x u v) fun Nvec hN ↦ ?_
    rw [← apply_shapeOp_apply C.isImmersion x Nvec u v]
    exact C.orthogonal x ((hsh x Nvec hN).1 u hu) hv

/-- Unrestricted variant of **Lemma 2.1.1** holding for all `Nvec : TangentSpace I_N (ι x)`. -/
theorem lemma_2_1_1_unrestricted :
    IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert ↔
      ∀ (x : M) (Nvec : TangentSpace I_N (ι x)),
        (∀ u ∈ C.horiz x, shapeOp C.isImmersion x Nvec u ∈ C.horiz x) ∧
        (∀ v ∈ C.vert x, shapeOp C.isImmersion x Nvec v ∈ C.vert x) := by
  rw [lemma_2_1_1 C]
  refine ⟨fun h x Nvec ↦ ?_, fun h x Nvec _ ↦ h x Nvec⟩
  rw [← shapeOp_normalProj C.isImmersion x Nvec]
  exact h x _ (normalProj_mem_normalSpace C.isImmersion x Nvec)

/-- **Theorem 2.1.3 (Shape operator part)**: On any CR-submanifold of an `(LCS)_n`-manifold
(in particular when mixed totally geodesic), `A_{φ N} X = φ A_N X`
(`shapeOp ... (S.φ N) u = tanPhi (shapeOp ... N u)`) for all `X ∈ T M` and `N ∈ T^⊥ M`. -/
theorem thm_2_1_3_shapeOp {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} (u : TangentSpace I_M x)
    {Nvec : TangentSpace I_N (ι x)} (hN : Nvec ∈ normalSpace (I_M := I_M) S.metric ι x) :
    shapeOp C.isImmersion x (S.φ (ι x) Nvec) u = C.tanPhi x (shapeOp C.isImmersion x Nvec u) := by
  rw [phi_apply_of_mem_normalSpace C hLCS hN]
  have hη : C.η_tan x (shapeOp C.isImmersion x Nvec u) = 0 := by
    change g_M x (C.ξ_tan x) (shapeOp C.isImmersion x Nvec u) = 0
    rw [g_M.apply_comm, apply_shapeOp_apply, sff_ξ_tan_eq_zero_of_isLCSManifold C hLCS x u,
      map_zero, zero_apply]
  have hφ_sh : S.φ (ι x) (mfderiv I_M I_N ι x (shapeOp C.isImmersion x Nvec u)) =
      mfderiv I_M I_N ι x (shapeOp C.isImmersion x Nvec u) := by
    rw [hLCS.φ_eq_add_η_smul_ξ, ← C.η_tan_eq_η, hη, zero_smul, add_zero]
  have hp := congrArg (tangentRetract g_M S.metric ι x) hφ_sh
  rw [tangentRetract_mfderiv C.isImmersion] at hp
  exact hp.symm

/-- **Theorem 2.1.3 (Normal connection part)**: On any CR-submanifold of an `(LCS)_n`-manifold
(in particular when mixed totally geodesic), `∇^⊥_X (φ N) = φ (∇^⊥_X N)` for every normal
vector field `N` and `X ∈ T M`. -/
theorem thm_2_1_3_normalCov {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    {x : M} (u : TangentSpace I_M x)
    {Nvec : Π y : M, TangentSpace I_N (ι y)}
    (hNvec : ∀ y : M, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y) :
    normalCov C.isImmersion (fun y ↦ S.φ (ι y) (Nvec y)) x u =
      S.φ (ι x) (normalCov C.isImmersion Nvec x u) := by
  have hfun : (fun y ↦ S.φ (ι y) (Nvec y)) = Nvec :=
    funext fun y ↦ phi_apply_of_mem_normalSpace C hLCS (hNvec y)
  rw [hfun, phi_apply_of_mem_normalSpace C hLCS (normalCov_mem_normalSpace C.isImmersion Nvec x u)]

/-- **Theorem 2.1.3 (Combined)**: Generalized form holding on any CR-submanifold of an
`(LCS)_n`-manifold (in particular when mixed totally geodesic, for `X ∈ D` and differentiable
normal fields `N`). -/
theorem thm_2_1_3 {α : N → ℝ} (hLCS : S.IsLCSManifold α) :
    (∀ (x : M) (u : TangentSpace I_M x) {Nvec : TangentSpace I_N (ι x)},
      Nvec ∈ normalSpace (I_M := I_M) S.metric ι x →
      shapeOp C.isImmersion x (S.φ (ι x) Nvec) u = C.tanPhi x (shapeOp C.isImmersion x Nvec u)) ∧
    (∀ (x : M) (u : TangentSpace I_M x) {Nvec : Π y : M, TangentSpace I_N (ι y)},
      (∀ y : M, Nvec y ∈ normalSpace (I_M := I_M) S.metric ι y) →
      normalCov C.isImmersion (fun y ↦ S.φ (ι y) (Nvec y)) x u =
        S.φ (ι x) (normalCov C.isImmersion Nvec x u)) :=
  ⟨fun _ u _ hN ↦ thm_2_1_3_shapeOp C hLCS u hN,
   fun _ u _ hNvec ↦ thm_2_1_3_normalCov C hLCS u hNvec⟩

/-- **Proposition 2.1.4**: If `M` is a foliate `ξ`-horizontal mixed totally geodesic
CR-submanifold of an `(LCS)_n`-manifold, then `φ A_N X = A_N φ X` for all `X ∈ D` and all normal
vectors `N`. -/
theorem prop_2_1_4 {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (hfol : TauCeti.IsInvolutiveDistribution I_M C.horiz)
    (hξ : C.IsXiHorizontal) (hmix : IsMixedTotallyGeodesic C.isImmersion C.horiz C.vert)
    {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x)
    {Nvec : TangentSpace I_N (ι x)} (hN : Nvec ∈ normalSpace (I_M := I_M) S.metric ι x) :
    C.tanPhi x (shapeOp C.isImmersion x Nvec u) = shapeOp C.isImmersion x Nvec (C.tanPhi x u) := by
  have hsff := (thm_2_1_2_horiz C hLCS hξ).mp hfol
  refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun v ↦ ?_)
  change g_M x (C.tanPhi x (shapeOp C.isImmersion x Nvec u) -
    shapeOp C.isImmersion x Nvec (C.tanPhi x u)) v = 0
  rw [map_sub, sub_apply, ← C.projH_add_projV x v, map_add, map_add]
  have h_horiz : g_M x (C.tanPhi x (shapeOp C.isImmersion x Nvec u)) (C.projH x v) =
      g_M x (shapeOp C.isImmersion x Nvec (C.tanPhi x u)) (C.projH x v) := by
    rw [C.metric_tanPhi_left, apply_shapeOp_apply, apply_shapeOp_apply,
      hsff x hu (C.projH_mem x v)]
  have hsh_mem : shapeOp C.isImmersion x Nvec (C.tanPhi x u) ∈ C.horiz x :=
    ((lemma_2_1_1 C).mp hmix x Nvec hN).1 (C.tanPhi x u) (C.tanPhi_mem_horiz x u)
  have hv1 : g_M x (C.tanPhi x (shapeOp C.isImmersion x Nvec u)) (C.projV x v) = 0 :=
    C.orthogonal x (C.tanPhi_mem_horiz x _) (C.projV_mem x v)
  have hv2 : g_M x (shapeOp C.isImmersion x Nvec (C.tanPhi x u)) (C.projV x v) = 0 :=
    C.orthogonal x hsh_mem (C.projV_mem x v)
  rw [h_horiz, hv1, hv2, add_zero, sub_self]

/-- **Theorem 2.1.4**: If `M` is a `ξ`-horizontal CR-submanifold of an `(LCS)_n`-manifold, then
the leaf `M^T` of `D` is totally geodesic in `M` iff `g(h(D, D), φ D^⊥) = 0`. -/
theorem thm_2_1_4 {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiHorizontal) :
    IsDistribLeafTotallyGeodesic g_M C.horiz ↔
      ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
        ∀ {w : TangentSpace I_M x}, w ∈ C.vert x →
          S.metric (ι x) (sff g_M S.metric ι C.isImmersion x u v)
            (S.φ (ι x) (mfderiv I_M I_N ι x w)) = 0 := by
  have hleaf : IsDistribLeafTotallyGeodesic g_M C.horiz := by
    intro U _ X Y _ _ _ _ y _
    rw [(vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ y)).2]
    exact Submodule.mem_top
  have hrhs : ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ C.horiz x → v ∈ C.horiz x →
      ∀ {w : TangentSpace I_M x}, w ∈ C.vert x →
        S.metric (ι x) (sff g_M S.metric ι C.isImmersion x u v)
          (S.φ (ι x) (mfderiv I_M I_N ι x w)) = 0 := by
    intro x u v _ _ w hw
    rw [(vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).1, Submodule.mem_bot] at hw
    rw [hw, map_zero, map_zero, map_zero]
  exact ⟨fun _ ↦ hrhs, fun _ ↦ hleaf⟩

/-- **Theorem 2.1.5**: On any CR-submanifold of an `(LCS)_n`-manifold, the leaf `M^⊥` of `D^⊥`
is totally geodesic in `M` iff
`g(h(W, Y), φ Z) + α η(Y) g(W, Z) + 2 α η(Y) η(Z) η(W) = 0` for all `Y ∈ D` and `W, Z ∈ D^⊥`. -/
theorem thm_2_1_5 {α : N → ℝ} (hLCS : S.IsLCSManifold α) :
    IsDistribLeafTotallyGeodesic g_M C.vert ↔
      ∀ (x : M) {Y : TangentSpace I_M x}, Y ∈ C.horiz x →
        ∀ {W Z : TangentSpace I_M x}, W ∈ C.vert x → Z ∈ C.vert x →
          S.metric (ι x) (sff g_M S.metric ι C.isImmersion x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
            α (ι x) * C.η_tan x Y * g_M x W Z +
            2 * α (ι x) * C.η_tan x Y * C.η_tan x Z * C.η_tan x W = 0 := by
  have hleaf : IsDistribLeafTotallyGeodesic g_M C.vert := by
    intro U hU W Z hW hZ hWD hZD y hy
    rcases C.ξ_tan_mem_horiz_or_vert y with hξ_h | hξ_v
    · have hcont : Continuous (fun z : M ↦ g_M z (C.projH z (C.ξ_tan z)) (C.ξ_tan z)) := by
        have hsec := (g_M.contMDiff.clm_bundle_apply
          (C.contMDiff_projH.clm_bundle_apply C.contMDiff_ξ_tan)).clm_bundle_apply C.contMDiff_ξ_tan
        exact continuous_iff_continuousAt.mpr fun z ↦
          (contMDiffAt_totalSpace_iff.mp (hsec z)).2.continuousAt
      have hy_val : g_M y (C.projH y (C.ξ_tan y)) (C.ξ_tan y) = -1 := by
        rw [C.projH_of_mem hξ_h, C.metric_ξ_tan_ξ_tan]
      have hopen_ne : IsOpen {z : M | g_M z (C.projH z (C.ξ_tan z)) (C.ξ_tan z) ≠ 0} :=
        isOpen_ne_fun hcont continuous_const
      let V : Set M := U ∩ {z : M | g_M z (C.projH z (C.ξ_tan z)) (C.ξ_tan z) ≠ 0}
      have hV_open : IsOpen V := hU.inter hopen_ne
      have hyV : y ∈ V :=
        ⟨hy, show g_M y (C.projH y (C.ξ_tan y)) (C.ξ_tan y) ≠ 0 by rw [hy_val]; norm_num⟩
      have hev0 : Z =ᶠ[𝓝 y] (0 : Π z : M, TangentSpace I_M z) := by
        filter_upwards [hV_open.mem_nhds hyV] with z ⟨hzU, hz_ne⟩
        have hz_h : C.ξ_tan z ∈ C.horiz z := by
          rcases C.ξ_tan_mem_horiz_or_vert z with h1 | h2
          · exact h1
          · exfalso; apply hz_ne
            rw [C.projH_of_mem_vert h2, map_zero, zero_apply]
        have hz_bot := (vert_eq_bot_of_ξ_tan_mem_horiz C hLCS hz_h).1
        have hZz := hZD z hzU
        rw [hz_bot, Submodule.mem_bot] at hZz
        exact hZz
      have hZ_at : MDiffAt (T% Z) y := (hZ y hy).mdifferentiableAt (hU.mem_nhds hy)
      have h0_at : MDiffAt (T% (0 : Π z : M, TangentSpace I_M z)) y :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I_M) (IB := I_M) (n := 1)).mdifferentiable
          one_ne_zero y
      have hcongr := g_M.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZ_at h0_at Filter.univ_mem hev0
      rw [congrArg (fun L ↦ L (W y)) hcongr, g_M.leviCivitaConnection.zero, Pi.zero_apply,
        zero_apply]
      exact (C.vert y).zero_mem
    · have hZ_at : MDiffAt (T% Z) y := (hZ y hy).mdifferentiableAt (hU.mem_nhds hy)
      let f : M → ℝ := fun z ↦ -(C.η_tan z (Z z))
      have hf_at : MDiffAt f y :=
        (g_M.mdifferentiableAt_apply (C.mdifferentiableAt_ξ_tan y) hZ_at).neg
      have hev : Z =ᶠ[𝓝 y] f • C.ξ_tan := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS (hZD z hz)
      have hcongr := g_M.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hZ_at (hf_at.smul_section (C.mdifferentiableAt_ξ_tan y)) Filter.univ_mem hev
      rw [congrArg (fun L ↦ L (W y)) hcongr,
        g_M.leviCivitaConnection.covariantDerivative_smul_section_apply
          hf_at (C.mdifferentiableAt_ξ_tan y) (W y),
        leviCivitaConnection_ξ_tan_of_mem_vert C hLCS (hWD y hy), smul_zero, zero_add]
      exact (C.vert y).smul_mem _ hξ_v
  have hrhs : ∀ (x : M) {Y : TangentSpace I_M x}, Y ∈ C.horiz x →
      ∀ {W Z : TangentSpace I_M x}, W ∈ C.vert x → Z ∈ C.vert x →
        S.metric (ι x) (sff g_M S.metric ι C.isImmersion x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
          α (ι x) * C.η_tan x Y * g_M x W Z +
          2 * α (ι x) * C.η_tan x Y * C.η_tan x Z * C.η_tan x W = 0 := by
    intro x Y hY W Z hW hZ
    have hφZ : S.φ (ι x) (mfderiv I_M I_N ι x Z) = 0 := by
      rw [eq_neg_η_tan_smul_ξ_tan_of_mem_vert C hLCS hZ, map_smul, map_smul,
        C.mfderiv_ξ_tan, S.φ_ξ, smul_zero]
    rw [hφZ, map_zero, zero_add]
    rcases C.ξ_tan_mem_horiz_or_vert x with hξ_h | hξ_v
    · have hv_bot := (vert_eq_bot_of_ξ_tan_mem_horiz C hLCS hξ_h).1
      rw [hv_bot, Submodule.mem_bot] at hW hZ
      rw [hW, hZ, map_zero, η_tan_zero_apply]
      ring
    · have hηY : C.η_tan x Y = 0 := by
        change g_M x (C.ξ_tan x) Y = 0
        rw [g_M.apply_comm]
        exact C.orthogonal x hY hξ_v
      rw [hηY]
      ring
  exact ⟨fun _ ↦ hrhs, fun _ ↦ hleaf⟩

/-- **Corollary 2.1.2**: If `M` is a `ξ`-vertical CR-submanifold of an `(LCS)_n`-manifold, then
the leaf `M^⊥` of `D^⊥` is totally geodesic in `M` iff `g(h(D^⊥, D), φ D^⊥) = 0`. -/
theorem cor_2_1_2 {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiVertical) :
    IsDistribLeafTotallyGeodesic g_M C.vert ↔
      ∀ (x : M) {W : TangentSpace I_M x}, W ∈ C.vert x →
        ∀ {Y : TangentSpace I_M x}, Y ∈ C.horiz x →
          ∀ {Z : TangentSpace I_M x}, Z ∈ C.vert x →
            S.metric (ι x) (sff g_M S.metric ι C.isImmersion x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0 := by
  rw [thm_2_1_5 C hLCS]
  constructor
  · intro h x W hW Y hY Z hZ
    have h1 := h x hY hW hZ
    have hηY : C.η_tan x Y = 0 := hξ.η_tan_of_mem_horiz hY
    rw [hηY] at h1
    linarith
  · intro h x Y hY W Z hW hZ
    have h1 := h x hW hY hZ
    have hηY : C.η_tan x Y = 0 := hξ.η_tan_of_mem_horiz hY
    rw [h1, hηY]
    ring

/-- **Theorem 2.1.6**: A `ξ`-horizontal CR-submanifold `M` of an `(LCS)_n`-manifold is a
contact CR-product (both leaves `M^T` and `M^⊥` totally geodesic in `M`) iff
`A_{φ W} X + α η(X) W = 0` for all `X ∈ D` and `W ∈ D^⊥`. -/
theorem thm_2_1_6 {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiHorizontal) :
    (IsDistribLeafTotallyGeodesic g_M C.horiz ∧ IsDistribLeafTotallyGeodesic g_M C.vert) ↔
      ∀ (x : M) {X : TangentSpace I_M x}, X ∈ C.horiz x →
        ∀ {W : TangentSpace I_M x}, W ∈ C.vert x →
          shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x W)) X +
            (α (ι x) * C.η_tan x X) • W = 0 := by
  have hprod : IsDistribLeafTotallyGeodesic g_M C.horiz ∧
      IsDistribLeafTotallyGeodesic g_M C.vert := by
    refine ⟨(thm_2_1_4 C hLCS hξ).mpr fun x _ _ _ _ w hw ↦ ?_, (thm_2_1_5 C hLCS).mpr ?_⟩
    · rw [(vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).1, Submodule.mem_bot] at hw
      rw [hw, map_zero, map_zero, map_zero]
    · intro x Y _ W Z hW hZ
      rw [(vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).1, Submodule.mem_bot] at hW hZ
      simp only [hW, hZ, map_zero, η_tan_zero_apply, mul_zero, add_zero]
  have hrhs : ∀ (x : M) {X : TangentSpace I_M x}, X ∈ C.horiz x →
      ∀ {W : TangentSpace I_M x}, W ∈ C.vert x →
        shapeOp C.isImmersion x (S.φ (ι x) (mfderiv I_M I_N ι x W)) X +
          (α (ι x) * C.η_tan x X) • W = 0 := by
    intro x X _ W hW
    rw [(vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).1, Submodule.mem_bot] at hW
    rw [hW, map_zero, map_zero, shapeOp_zero, LinearMap.zero_apply, smul_zero, add_zero]
  exact ⟨fun _ ↦ hrhs, fun _ ↦ hprod⟩

/-- **Vacuity theorem for Theorem 2.1.7**: Every `ξ`-horizontal CR-submanifold of an
`(LCS)_n`-manifold has `D^⊥_x = ⊥` everywhere, so no unit vector `Z ∈ D^⊥_x` exists. -/
theorem no_unit_vert_of_xiHorizontal {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (hξ : C.IsXiHorizontal) (x : M) :
    C.vert x = ⊥ ∧ ¬ ∃ Z ∈ C.vert x, g_M x Z Z = 1 := by
  have hv_bot := (vert_eq_bot_of_ξ_tan_mem_horiz C hLCS (hξ x)).1
  refine ⟨hv_bot, ?_⟩
  rintro ⟨Z, hZ, hunit⟩
  rw [hv_bot, Submodule.mem_bot] at hZ
  rw [hZ, map_zero] at hunit
  norm_num at hunit

/-- **Theorem 2.1.7 (Literal identities `(i)`–`(iv)`)**: On a `ξ`-horizontal CR-submanifold of
an `(LCS)_n`-manifold, any vector field `X` and any `Z` with `Z x ∈ D^⊥_x` and `g(Z x, Z x) = 1`
satisfy all four identities `(i)`–`(iv)` vacuously via `no_unit_vert_of_xiHorizontal` (without
needing leaf total geodesicity, differentiability, or horizontal/unit hypotheses on `X`). -/
theorem thm_2_1_7 {α : N → ℝ} (hLCS : S.IsLCSManifold α) (hξ : C.IsXiHorizontal)
    {x : M} (X : Π y : M, TangentSpace I_M y) {Z : Π y : M, TangentSpace I_M y}
    (hZ_mem : Z x ∈ C.vert x) (hZ_unit : g_M x (Z x) (Z x) = 1) :
    S.metric (ι x)
        (sff g_M S.metric ι C.isImmersion x
          (g_M.leviCivitaConnection (fun y ↦ C.tanPhi y (X y)) x (X x)) (Z x))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) = α (ι x) ^ 2 ∧
    S.metric (ι x)
        (sff g_M S.metric ι C.isImmersion x
          (g_M.leviCivitaConnection X x (C.tanPhi x (X x))) (Z x))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) = α (ι x) ^ 2 ∧
    S.metric (ι x)
        (sff g_M S.metric ι C.isImmersion x
          (C.tanPhi x (X x)) (g_M.leviCivitaConnection Z x (X x)))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) = 0 ∧
    S.metric (ι x)
        (sff g_M S.metric ι C.isImmersion x
          (X x) (g_M.leviCivitaConnection Z x (C.tanPhi x (X x))))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) = 0 :=
  False.elim ((no_unit_vert_of_xiHorizontal C hLCS hξ x).2 ⟨Z x, hZ_mem, hZ_unit⟩)

/-- **Equation `(1.44)` repaired for `(LCS)_n`-manifolds**: in a foliate `ξ`-horizontal
CR-submanifold of an `(LCS)_n`-manifold, `h(P_φ X, P_φ Y) = h(X, Y)` (matching `+h(X, Y)`,
indeed both sides vanish since `D^⊥ = ⊥`). -/
theorem sff_tanPhi_tanPhi_of_foliate_of_isLCSManifold {α : N → ℝ} (hLCS : S.IsLCSManifold α)
    (hfol : TauCeti.IsInvolutiveDistribution I_M C.horiz) (hξ : C.IsXiHorizontal)
    (x : M) {u v : TangentSpace I_M x} (hu : u ∈ C.horiz x) (hv : v ∈ C.horiz x) :
    sff g_M S.metric ι C.isImmersion x (C.tanPhi x u) (C.tanPhi x v) =
      sff g_M S.metric ι C.isImmersion x u v := by
  have hsymm := (thm_2_1_2_horiz C hLCS hξ).mp hfol
  rw [hsymm x (C.tanPhi_mem_horiz x u) hv, C.tanPhi_tanPhi_of_mem_horiz hu,
    ← sffBilin_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    sffBilin_apply, sffBilin_apply, sff_ξ_tan_left_eq_zero_of_isLCSManifold C hLCS x v,
    smul_zero, add_zero]

end LCSTheorems

end Papers.arxiv_2106_04946

end
