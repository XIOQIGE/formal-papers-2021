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

public import PaperLib.Geometry.Contact.FramedMetric
public import Papers.arxiv_2106_04946.FramedDefs

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# CR-Submanifolds of Kenmotsu `S`-Manifolds (GKM-Manifolds) for `arXiv:2106.04946` (§1, §2.4)

Formalizes the general §1 `(1.26)`–`(1.27)` and §2.4 (`L647–L678`) theory of
`main.tex`:
- Triviality `unrepaired_kenmotsu_phi_eq_zero` of the unrepaired `(1.26)` + `(1.27)`
  Kenmotsu `S`-manifold axioms for `s ≥ 1`.
- The pointwise identity `covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold` on repaired Kenmotsu
  `S`-manifolds (`S.IsKenmotsuSManifold`), showing `(∇̄_{ξ_j} φ) W = 0` everywhere.
- The tangential `(2.14)` identity `tangentRetract_covDerivPhi_eq_of_isKenmotsuSManifold` and
  connection formulas `inner_leviCivitaConnection_tanPhi_of_isKenmotsuSManifold` and
  `inner_leviCivitaConnection_ξ_tan_eq_of_isKenmotsuSManifold`.
- The `ξ`-horizontal obstruction
  `xiHorizontal_vert_eq_bot_of_isDistribLeafTotallyGeodesic_isKenmotsuSManifold` (`D^⊥ = ⊥`),
  the sharp repaired characterization `thm_2_4_2_repaired` under `IsAllXiSplit`, the
  `IsAllXiVert` specialization `thm_2_4_2_of_isAllXiVert`, and the unconditional `s ≤ 1` (`s = 1`)
  specializations `thm_2_4_2_of_le_one` and `thm_2_4_2_of_s_eq_one`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

/-! ### 1. Section 1 `(1.26)–(1.27)` Triviality and Theorem 2.4.1 Identity -/

section UnrepairedAndThm241

variable
  {s : ℕ}
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Triviality of unrepaired `(1.26)` + `(1.27)`**: for any `s ≥ 1` framed metric `φ`-structure,
literal `(1.26)` (`- η_i(Y) φ² X`) together with `(1.27)` (`∇̄_X ξ_i = -φ² X`) forces
`φ = 0` everywhere. -/
theorem unrepaired_kenmotsu_phi_eq_zero
    {S : FramedMetricPhiStructure s I_N N} (hs : 0 < s)
    (hcovPhi : ∀ ⦃Y : Π y : N, TangentSpace I_N y⦄ (x : N) (u : TangentSpace I_N x),
      MDiffAt (T% Y) x →
        S.covDerivPhi Y x u =
          ∑ α : Fin s, (inner ℝ (S.φ x u) (Y x) • S.ξ x α -
            S.η x α (Y x) • S.φ x (S.φ x u)))
    (hcovXi : ∀ (α : Fin s) (x : N) (u : TangentSpace I_N x),
      CovariantDerivative.leviCivitaConnection I_N N (fun y ↦ S.ξ y α) x u =
        -S.φ x (S.φ x u))
    (x : N) (u : TangentSpace I_N x) : S.φ x u = 0 := by
  let α₀ : Fin s := ⟨0, hs⟩
  have hL : S.covDerivPhi (fun y ↦ S.ξ y α₀) x u = -S.φ x u := by
    rw [S.covDerivPhi_ξ α₀ x u, hcovXi α₀ x u, map_neg, neg_neg, S.φ_φ_φ]
  have hR := hcovPhi x u (S.mdifferentiableAt_ξ α₀ x)
  have hsum : ∑ α : Fin s, (inner ℝ (S.φ x u) (S.ξ x α₀) • S.ξ x α -
      S.η x α (S.ξ x α₀) • S.φ x (S.φ x u)) = -S.φ x (S.φ x u) := by
    simp only [S.inner_ξ_right, S.η_φ, zero_smul, zero_sub, S.η_ξ, ite_smul, one_smul]
    simp
  rw [hL, hsum] at hR
  have hsq : S.φ x (S.φ x u) = S.φ x u := neg_inj.mp hR.symm
  have h3 := congrArg (S.φ x) hsq
  rw [S.φ_φ_φ] at h3
  have h2φ : (2 : ℝ) • S.φ x u = 0 := by
    calc (2 : ℝ) • S.φ x u = S.φ x u + S.φ x u := two_smul ℝ _
      _ = -S.φ x u + S.φ x u := by nth_rw 1 [← h3.trans hsq]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2φ).resolve_left two_ne_zero

/-- Whenever `s ≥ 1`, `φ ≠ 0` at some point, and `∇̄_X ξ_i = -φ² X`, the unrepaired `(1.26)`
covariant derivative identity cannot hold. -/
theorem not_unrepaired_kenmotsu_of_exists_phi_ne_zero
    {S : FramedMetricPhiStructure s I_N N} (hs : 0 < s)
    (hne : ∃ (x : N) (u : TangentSpace I_N x), S.φ x u ≠ 0)
    (hcovXi : ∀ (α : Fin s) (x : N) (u : TangentSpace I_N x),
      CovariantDerivative.leviCivitaConnection I_N N (fun y ↦ S.ξ y α) x u =
        -S.φ x (S.φ x u)) :
    ¬ (∀ ⦃Y : Π y : N, TangentSpace I_N y⦄ (x : N) (u : TangentSpace I_N x),
        MDiffAt (T% Y) x →
          S.covDerivPhi Y x u =
            ∑ α : Fin s, (inner ℝ (S.φ x u) (Y x) • S.ξ x α -
              S.η x α (Y x) • S.φ x (S.φ x u))) := by
  intro hcovPhi
  obtain ⟨x, u, hu⟩ := hne
  exact hu (unrepaired_kenmotsu_phi_eq_zero hs hcovPhi hcovXi x u)

/-- On every repaired Kenmotsu `S`-manifold (`S.IsKenmotsuSManifold`), `(∇̄_{ξ_j} φ) W = 0` holds
for every differentiable vector field `W` at every point `x`. -/
theorem covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold
    {S : FramedMetricPhiStructure s I_N N} (hK : S.IsKenmotsuSManifold)
    (j : Fin s) {W : Π y : N, TangentSpace I_N y} {x : N} (hW : MDiffAt (T% W) x) :
    S.covDerivPhi W x (S.ξ x j) = 0 := by
  rw [hK.covDerivPhi_eq x (S.ξ x j) hW]
  simp [S.φ_ξ]

/-- Pointwise inner-product identity for Theorem 2.4.1 (`L656–L658`): on any repaired Kenmotsu
`S`-manifold, `⟪(∇̄_{ξ_j} φ) W, ξ_j⟫ = 0` for every differentiable vector field `W`. -/
theorem inner_covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold
    {S : FramedMetricPhiStructure s I_N N} (hK : S.IsKenmotsuSManifold)
    (j : Fin s) {W : Π y : N, TangentSpace I_N y} {x : N} (hW : MDiffAt (T% W) x) :
    inner ℝ (S.covDerivPhi W x (S.ξ x j)) (S.ξ x j) = 0 := by
  rw [covDerivPhi_ξ_eq_zero_of_isKenmotsuSManifold hK j hW, inner_zero_left]

end UnrepairedAndThm241

/-! ### 2. Repaired Theorem 2.4.2 (`IsAllXiSplit`) and `ξ`-Horizontal Obstruction -/

namespace FramedCRSubmanifold

section RepairedThm242

variable
  {s : ℕ}
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι)

/-- Tangential `(2.14)` identity specialized to a repaired Kenmotsu `S`-manifold. -/
theorem tangentRetract_covDerivPhi_eq_of_isKenmotsuSManifold
    (hK : S.IsKenmotsuSManifold) {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    C.covDerivTanPhi Y x u - shapeOp C.pseudoImm x (C.normPhi x (Y x)) u -
      C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) =
      ∑ α : Fin s, (inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x u))
          (mfderiv I_M I_N ι x (Y x)) • C.ξ_tan x α -
        C.η_tan x α (Y x) • C.tanPhi x u) := by
  let dιu : TangentSpace I_N (ι x) := mfderiv I_M I_N ι x u
  let F : TangentSpace I_N (ι x) →ₗ[ℝ] TangentSpace I_N (ι x) :=
    { toFun := fun v ↦ ∑ α : Fin s, (inner ℝ (S.φ (ι x) dιu) v • S.ξ (ι x) α -
        S.η (ι x) α v • S.φ (ι x) dιu)
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, inner_add_right, add_smul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ by abel
      map_smul' := fun r v ↦ by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul, smul_smul,
          Finset.smul_sum, smul_sub] }
  have hF : ∀ Z : Π z : N, TangentSpace I_N z, MDiffAt (T% Z) (ι x) →
      S.covDerivPhi Z (ι x) dιu = F (Z (ι x)) := fun Z hZ ↦ hK.covDerivPhi_eq (ι x) dιu hZ
  have hdecomp := C.tangentRetract_covDerivPhi_eq hY u
  rw [C.ambientCov_φ_sub_eq_of_covDerivPhi_tensor hY u F hF] at hdecomp
  rw [← hdecomp]
  change tangentRetract C.metricM C.metricN ι x
      (∑ α : Fin s, (inner ℝ (S.φ (ι x) dιu) (mfderiv I_M I_N ι x (Y x)) •
          S.ξ (ι x) α -
        S.η (ι x) α (mfderiv I_M I_N ι x (Y x)) • S.φ (ι x) dιu)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sub, map_smul, map_smul, C.η_tan_eq_η, ← C.mfderiv_ξ_tan x α,
    tangentRetract_mfderiv C.pseudoImm]
  rfl

/-- Inner product of `∇_W Z̃` with `tanPhi x Y` for a differentiable local vertical section `Z̃`
and `W ∈ D^⊥ x`, `Y ∈ D x`, on a Kenmotsu `S`-manifold. -/
theorem inner_leviCivitaConnection_tanPhi_of_isKenmotsuSManifold
    (hK : S.IsKenmotsuSManifold)
    {U : Set M} (hU : IsOpen U) {Z : Π y : M, TangentSpace I_M y}
    (hZ : MDiff[U] (T% Z)) (hZU : ∀ y ∈ U, Z y ∈ C.vert y)
    {x : M} (hx : x ∈ U) {W Y : TangentSpace I_M x} (hW : W ∈ C.vert x)
    (hY : Y ∈ C.horiz x) :
    inner ℝ (C.metricM.leviCivitaConnection Z x W) (C.tanPhi x Y) =
      inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
  have hZ_md : MDiffAt (T% Z) x := (hZ x hx).mdifferentiableAt (hU.mem_nhds hx)
  have htanZ_ev : (fun y ↦ C.tanPhi y (Z y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact C.tanPhi_of_mem_vert (hZU y hy)
  have htanZ_md : MDiffAt (T% fun y ↦ C.tanPhi y (Z y)) x := C.mdifferentiableAt_tanPhi_apply hZ_md
  have hzero_md : MDiffAt (T% (0 : Π y : M, TangentSpace I_M y)) x :=
    (Bundle.contMDiff_zeroSection (n := ∞) (B := M) (F := E_M) (IB := I_M) ℝ
      (TangentSpace I_M) x).mdifferentiableAt (by simp)
  have hcov_zero : C.metricM.leviCivitaConnection (fun y ↦ C.tanPhi y (Z y)) x W = 0 := by
    rw [leviCivitaConnection_ofRiemannianBundle_eq htanZ_md]
    have hcongr := ((CovariantDerivative.leviCivitaConnection I_M M).isCovariantDerivativeOn
      (s := Set.univ)).congr_of_eventuallyEq htanZ_md hzero_md Filter.univ_mem htanZ_ev
    rw [congrArg (fun L ↦ L W) hcongr,
      ((CovariantDerivative.leviCivitaConnection I_M M).isCovariantDerivativeOn
        (s := Set.univ)).zero (Set.mem_univ x), zero_apply]
  have hcov_tan : C.covDerivTanPhi Z x W = -C.tanPhi x (C.metricM.leviCivitaConnection Z x W) := by
    change C.metricM.leviCivitaConnection (fun y ↦ C.tanPhi y (Z y)) x W -
      C.tanPhi x (C.metricM.leviCivitaConnection Z x W) = _
    rw [hcov_zero, zero_sub]
  have heq := congrArg (fun v ↦ inner ℝ v Y)
    (C.tangentRetract_covDerivPhi_eq_of_isKenmotsuSManifold hK hZ_md W)
  rw [inner_sub_left, inner_sub_left, hcov_tan, inner_neg_left,
    C.inner_tanPhi_left, neg_neg] at heq
  have hshape : inner ℝ (shapeOp C.pseudoImm x (C.normPhi x (Z x)) W) Y =
      inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
    rw [← C.metricM_apply, apply_shapeOp_apply, C.metricN_apply,
      C.normPhi_of_mem_vert (hZU x hx)]
  have htanPhiN :
      inner ℝ (C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x W (Z x))) Y = 0 := by
    rw [real_inner_comm]
    exact C.orthogonal x hY (C.tanPhiN_mem_vert (sff_mem_normalSpace C.pseudoImm x W (Z x)))
  have hφW_orth :
      inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W)) (mfderiv I_M I_N ι x (Z x)) = 0 := by
    rw [real_inner_comm, ← C.metricN_apply]
    exact (mem_normalSpace_iff C.metricN ι x _).mp (C.φ_vert x hW) (Z x)
  have hrhs_vec :
      ∑ α : Fin s, (inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
          (mfderiv I_M I_N ι x (Z x)) • C.ξ_tan x α -
        C.η_tan x α (Z x) • C.tanPhi x W) = 0 := by
    simp [hφW_orth, C.tanPhi_of_mem_vert hW]
  rw [hshape, htanPhiN, sub_zero, hrhs_vec, inner_zero_left] at heq
  linarith

omit [T2Space N] in
/-- Under `IsAllXiSplit`, any characteristic vector `ξ_tan x α ∈ D x` stays in `D y` near `x`,
and `∇̄_u ξ_α = -φ² u` yields `⟪∇_W Z̃, ξ_tan x α⟫ = -⟪φ(dι W), φ(dι(Z̃ x))⟫` for differentiable
local vertical sections `Z̃`. -/
theorem inner_leviCivitaConnection_ξ_tan_eq_of_isKenmotsuSManifold
    (hK : S.IsKenmotsuSManifold) (hsplit : C.IsAllXiSplit)
    {U : Set M} (hU : IsOpen U) {Z : Π y : M, TangentSpace I_M y}
    (hZ : MDiff[U] (T% Z)) (hZU : ∀ y ∈ U, Z y ∈ C.vert y)
    {x : M} (hx : x ∈ U) (W : TangentSpace I_M x)
    {α : Fin s} (hξH : C.ξ_tan x α ∈ C.horiz x) :
    inner ℝ (C.metricM.leviCivitaConnection Z x W) (C.ξ_tan x α) =
      -inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
  have hZ_md : MDiffAt (T% Z) x := (hZ x hx).mdifferentiableAt (hU.mem_nhds hx)
  let pξ : Π y : M, TangentSpace I_M y := fun y ↦ C.projH y (C.ξ_tan y α)
  have hpξ_sm : CMDiff ∞ (T% pξ) := C.contMDiff_projH.clm_bundle_apply (C.contMDiff_ξ_tan α)
  let f : M → ℝ := fun y ↦ inner ℝ (pξ y) (pξ y)
  have hf_sm : ContMDiff I_M 𝓘(ℝ) ∞ f :=
    ContMDiff.inner_bundle (IB := I_M) (F := E_M) (E := fun y : M ↦ TangentSpace I_M y)
      hpξ_sm hpξ_sm
  have hf_cont : ContinuousAt f x := hf_sm.continuous.continuousAt
  have hfx : 0 < f x := by
    have hpx : pξ x = C.ξ_tan x α := C.projH_of_mem hξH
    change 0 < inner ℝ (pξ x) (pξ x)
    rw [hpx, C.inner_ξ_tan_ξ_tan, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hev_H : ∀ᶠ y in 𝓝 x, C.ξ_tan y α ∈ C.horiz y := by
    filter_upwards [hf_cont.preimage_mem_nhds (Ioi_mem_nhds hfx)] with y hy
    have hy' : 0 < f y := hy
    have hp0 : pξ y ≠ 0 := fun h0 ↦ by
      have hy0 : f y = 0 := by simp [f, h0]
      linarith
    rcases hsplit y α with hH | hV
    · exact hH
    · exfalso; exact hp0 (C.projH_of_mem_vert hV)
  have h0_ev : (fun y ↦ inner ℝ (Z y) (C.ξ_tan y α)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx, hev_H] with y hyU hyH
    rw [Pi.zero_apply, real_inner_comm]
    exact C.orthogonal y hyH (hZU y hyU)
  have hder := (isMetricCompatible_leviCivitaConnection (I := I_M) (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E_M W) hZ_md (C.mdifferentiableAt_ξ_tan α x)
  dsimp only at hder
  have hpair :
      inner ℝ (Z x) (tangentRetract C.metricM C.metricN ι x
        (S.φ (ι x) (S.φ (ι x) (mfderiv I_M I_N ι x W)))) =
      -inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
    rw [← C.metricM_apply, apply_tangentRetract_right, C.metricN_apply,
      S.inner_φ_right, real_inner_comm]
  rw [h0_ev.mvfderiv_eq, mvfderiv_zero, zero_apply, FiberBundle.extend_apply_self,
    ← leviCivitaConnection_ofRiemannianBundle_eq hZ_md,
    C.leviCivitaConnection_ξ_tan_eq_tangentRetract_cov_ξ α x W,
    hK.cov_ξ_eq α (ι x) (mfderiv I_M I_N ι x W), map_neg, inner_neg_right,
    hpair, neg_neg] at hder
  linarith

omit [T2Space N] in
private theorem vert_eq_bot_at_of_inner_φ_self_eq_zero_of_all_ξ_mem_horiz {x : M}
    (hξ : ∀ α : Fin s, C.ξ_tan x α ∈ C.horiz x)
    (hφ : ∀ v ∈ C.vert x,
      inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x v))
        (S.φ (ι x) (mfderiv I_M I_N ι x v)) = 0) :
    C.vert x = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have hφ0 : S.φ (ι x) (mfderiv I_M I_N ι x v) = 0 := inner_self_eq_zero.mp (hφ v hv)
  have hφ2 := congrArg (S.φ (ι x)) hφ0
  rw [S.φ_apply_φ, map_zero] at hφ2
  have hη : ∀ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x v) = 0 := fun α ↦ by
    rw [← C.η_tan_eq_η]
    exact C.orthogonal x (hξ α) hv
  simp only [hη, zero_smul, Finset.sum_const_zero, add_zero, neg_eq_zero] at hφ2
  exact C.pseudoImm.mfderiv_injective x (hφ2.trans (map_zero _).symm)

omit [T2Space N] in
/-- **`ξ`-horizontal obstruction on Kenmotsu `S`-manifolds**: if `s ≥ 1` and all characteristic
vector fields `ξ_α` lie in `D` (`IsAllXiHorizontal`), then totally geodesic vertical leaves force
`D^⊥ = ⊥` everywhere. -/
theorem xiHorizontal_vert_eq_bot_of_isDistribLeafTotallyGeodesic_isKenmotsuSManifold
    (hs : 0 < s) (hK : S.IsKenmotsuSManifold) (hξH : C.IsAllXiHorizontal)
    (hTG : IsDistribLeafTotallyGeodesic C.metricM C.vert) (x : M) :
    C.vert x = ⊥ := by
  let α₀ : Fin s := ⟨0, hs⟩
  refine C.vert_eq_bot_at_of_inner_φ_self_eq_zero_of_all_ξ_mem_horiz (hξH x) fun v hv ↦ ?_
  obtain ⟨U, hU, hx, Z, hZsm, hZU, hZx⟩ := C.exists_contMDiffOn_vert hv
  have hZmd : MDiff[U] (T% Z) := hZsm.mdifferentiableOn (by simp)
  have hTGx : C.metricM.leviCivitaConnection Z x (Z x) ∈ C.vert x :=
    hTG hU hZmd hZmd hZU hZU x hx
  have horth : inner ℝ (C.metricM.leviCivitaConnection Z x v) (C.ξ_tan x α₀) = 0 := by
    rw [real_inner_comm]
    exact C.orthogonal x (hξH x α₀) (hZx ▸ hTGx)
  have hid := C.inner_leviCivitaConnection_ξ_tan_eq_of_isKenmotsuSManifold hK
    (isAllXiSplit_of_isAllXiHorizontal hξH) hU hZmd hZU hx v (hξH x α₀)
  rw [hZx, horth] at hid
  linarith

/-- **Sharp repaired Theorem 2.4.2 (`L663`)**: under `IsAllXiSplit`, the leaves of `D^⊥` in a
CR-submanifold of a Kenmotsu `S`-manifold are totally geodesic in `M` if and only if:
1. `⟪h(W, Y), φ(dι Z)⟫ = 0` for all `Y ∈ D` and `W, Z ∈ D^⊥`, AND
2. at every point `x` where some `ξ_tan x α ∈ D_x`, `⟪φ(dι W), φ(dι Z)⟫ = 0` for all
   `W, Z ∈ D^⊥_x`. -/
theorem thm_2_4_2_repaired (hK : S.IsKenmotsuSManifold) (hsplit : C.IsAllXiSplit) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      (∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0) ∧
      (∀ x : M, (∃ α : Fin s, C.ξ_tan x α ∈ C.horiz x) →
        ∀ {W Z : TangentSpace I_M x}, W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0) := by
  classical
  constructor
  · intro hTG
    refine ⟨fun x Y W Z hY hW hZ ↦ ?_, fun x ⟨α, hξH⟩ W Z hW hZ ↦ ?_⟩
    · obtain ⟨U_W, hU_W, hxW, Wsec, hWsec_sm, hWsec_V, hWsec_x⟩ := C.exists_contMDiffOn_vert hW
      obtain ⟨U_Z, hU_Z, hxZ, Zsec, hZsec_sm, hZsec_V, hZsec_x⟩ := C.exists_contMDiffOn_vert hZ
      let U := U_W ∩ U_Z
      have hU : IsOpen U := hU_W.inter hU_Z
      have hx : x ∈ U := ⟨hxW, hxZ⟩
      have hWmd : MDiff[U] (T% Wsec) :=
        (hWsec_sm.mdifferentiableOn (by simp)).mono inter_subset_left
      have hZmd : MDiff[U] (T% Zsec) :=
        (hZsec_sm.mdifferentiableOn (by simp)).mono inter_subset_right
      have hTGx : C.metricM.leviCivitaConnection Zsec x (Wsec x) ∈ C.vert x :=
        hTG hU hWmd hZmd (fun y hy ↦ hWsec_V y hy.1) (fun y hy ↦ hZsec_V y hy.2) x hx
      rw [hWsec_x] at hTGx
      have horth : inner ℝ (C.metricM.leviCivitaConnection Zsec x W) (C.tanPhi x Y) = 0 := by
        rw [real_inner_comm]
        exact C.orthogonal x (C.tanPhi_mem_horiz x Y) hTGx
      have hid := C.inner_leviCivitaConnection_tanPhi_of_isKenmotsuSManifold hK hU hZmd
        (fun y hy ↦ hZsec_V y hy.2) hx hW hY
      rw [hZsec_x, horth] at hid
      exact hid.symm
    · obtain ⟨U_W, hU_W, hxW, Wsec, hWsec_sm, hWsec_V, hWsec_x⟩ := C.exists_contMDiffOn_vert hW
      obtain ⟨U_Z, hU_Z, hxZ, Zsec, hZsec_sm, hZsec_V, hZsec_x⟩ := C.exists_contMDiffOn_vert hZ
      let U := U_W ∩ U_Z
      have hU : IsOpen U := hU_W.inter hU_Z
      have hx : x ∈ U := ⟨hxW, hxZ⟩
      have hWmd : MDiff[U] (T% Wsec) :=
        (hWsec_sm.mdifferentiableOn (by simp)).mono inter_subset_left
      have hZmd : MDiff[U] (T% Zsec) :=
        (hZsec_sm.mdifferentiableOn (by simp)).mono inter_subset_right
      have hTGx : C.metricM.leviCivitaConnection Zsec x (Wsec x) ∈ C.vert x :=
        hTG hU hWmd hZmd (fun y hy ↦ hWsec_V y hy.1) (fun y hy ↦ hZsec_V y hy.2) x hx
      rw [hWsec_x] at hTGx
      have horth : inner ℝ (C.metricM.leviCivitaConnection Zsec x W) (C.ξ_tan x α) = 0 := by
        rw [real_inner_comm]
        exact C.orthogonal x hξH hTGx
      have hid := C.inner_leviCivitaConnection_ξ_tan_eq_of_isKenmotsuSManifold hK hsplit hU hZmd
        (fun y hy ↦ hZsec_V y hy.2) hx W hξH
      rw [hZsec_x, horth] at hid
      linarith
  · rintro ⟨hA, hB⟩ U hU X Z hX hZ hXU hZU x hx
    rw [C.mem_vert_iff_forall_horiz]
    intro Y hY
    rw [real_inner_comm]
    let SH : Finset (Fin s) := Finset.univ.filter fun α ↦ C.ξ_tan x α ∈ C.horiz x
    let Y₀ : TangentSpace I_M x := Y - ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α
    have hsum_H : ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α ∈ C.horiz x :=
      (C.horiz x).sum_mem fun α hα ↦
        (C.horiz x).smul_mem _ (Finset.mem_filter.mp hα).2
    have hY₀_H : Y₀ ∈ C.horiz x := (C.horiz x).sub_mem hY hsum_H
    have hη₀ : ∀ β : Fin s, C.η_tan x β Y₀ = 0 := by
      intro β
      have hη_inner (γ : Fin s) (u : TangentSpace I_M x) :
          C.η_tan x γ u = inner ℝ (C.ξ_tan x γ) u := rfl
      dsimp only [Y₀]
      simp only [hη_inner, inner_sub_right, inner_sum, real_inner_smul_right]
      by_cases hβ : C.ξ_tan x β ∈ C.horiz x
      · have hβS : β ∈ SH := Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩
        have hsum : ∑ α ∈ SH, inner ℝ (C.ξ_tan x α) Y *
            inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = inner ℝ (C.ξ_tan x β) Y := by
          simp only [C.inner_ξ_tan_ξ_tan, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq SH β (fun α ↦ inner ℝ (C.ξ_tan x α) Y),
            ite_eq_left_iff.mpr (fun h ↦ (h hβS).elim)]
        rw [hsum, sub_self]
      · have hβV : C.ξ_tan x β ∈ C.vert x := (hsplit x β).resolve_left hβ
        have h1 : inner ℝ (C.ξ_tan x β) Y = 0 := by
          rw [real_inner_comm]; exact C.orthogonal x hY hβV
        have h2 : ∑ α ∈ SH, inner ℝ (C.ξ_tan x α) Y *
            inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = 0 := by
          refine Finset.sum_eq_zero fun α hα ↦ ?_
          have hαH : C.ξ_tan x α ∈ C.horiz x := (Finset.mem_filter.mp hα).2
          have hor : inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = 0 := by
            rw [real_inner_comm]; exact C.orthogonal x hαH hβV
          rw [hor, mul_zero]
        rw [h1, h2, sub_zero]
    have htan_sq : C.tanPhi x (-C.tanPhi x Y₀) = Y₀ := by
      rw [map_neg, C.tanPhi_tanPhi_of_mem_horiz hY₀_H]
      simp only [hη₀, zero_smul, Finset.sum_const_zero, add_zero, neg_neg]
    have hY₀_eq : Y = C.tanPhi x (-C.tanPhi x Y₀) + ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α := by
      rw [htan_sq]; dsimp only [Y₀]; abel
    have hpart1 : inner ℝ (C.metricM.leviCivitaConnection Z x (X x))
        (C.tanPhi x (-C.tanPhi x Y₀)) = 0 := by
      rw [C.inner_leviCivitaConnection_tanPhi_of_isKenmotsuSManifold hK hU hZ hZU hx
        (hXU x hx) ((C.horiz x).neg_mem (C.tanPhi_mem_horiz x Y₀))]
      exact hA x ((C.horiz x).neg_mem (C.tanPhi_mem_horiz x Y₀)) (hXU x hx) (hZU x hx)
    have hpart2 : inner ℝ (C.metricM.leviCivitaConnection Z x (X x))
        (∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hαH : C.ξ_tan x α ∈ C.horiz x := (Finset.mem_filter.mp hα).2
      rw [real_inner_smul_right,
        C.inner_leviCivitaConnection_ξ_tan_eq_of_isKenmotsuSManifold hK hsplit hU hZ hZU hx
          (X x) hαH,
        hB x ⟨α, hαH⟩ (hXU x hx) (hZU x hx), neg_zero, mul_zero]
    rw [hY₀_eq, inner_add_right, hpart1, hpart2, add_zero]

/-- Specialization of repaired Theorem 2.4.2 when all characteristic vector fields are vertical
(`IsAllXiVert`): `D^⊥`-leaves are totally geodesic iff `⟪h(D^⊥, D), φ D^⊥⟫ = 0`. -/
theorem thm_2_4_2_of_isAllXiVert (hK : S.IsKenmotsuSManifold) (hξ : C.IsAllXiVert) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      ∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0 := by
  rw [C.thm_2_4_2_repaired hK (isAllXiSplit_of_isAllXiVert hξ)]
  refine ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, fun x ⟨α, hαH⟩ _ _ _ _ ↦ ?_⟩⟩
  have h1 := C.inner_ξ_tan_ξ_tan x α α
  have h0 := C.orthogonal x hαH (hξ x α)
  simp only [ite_true] at h1
  linarith

/-- **Unconditional Theorem 2.4.2 when `s ≤ 1`** (covering classical Kenmotsu manifolds `s = 1`,
where `IsAllXiSplit` holds automatically via `isAllXiSplit_of_le_one`). -/
theorem thm_2_4_2_of_le_one (hK : S.IsKenmotsuSManifold) (hs : s ≤ 1) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      (∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0) ∧
      (∀ x : M, (∃ α : Fin s, C.ξ_tan x α ∈ C.horiz x) →
        ∀ {W Z : TangentSpace I_M x}, W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0) :=
  C.thm_2_4_2_repaired hK (C.isAllXiSplit_of_le_one hs)

/-- **Unconditional Theorem 2.4.2 for `s = 1`**: leaves of `D^⊥` are totally geodesic iff
`⟪h(D^⊥, D), φ D^⊥⟫ = 0` and `D^⊥_x = ⊥` at every point `x` where `ξ_tan x 0 ∈ D_x`. -/
theorem thm_2_4_2_of_s_eq_one {S : FramedMetricPhiStructure 1 I_N N}
    (C : FramedCRSubmanifold I_M S ι) (hK : S.IsKenmotsuSManifold) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      (∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0) ∧
      (∀ x : M, C.ξ_tan x 0 ∈ C.horiz x → C.vert x = ⊥) := by
  rw [C.thm_2_4_2_of_le_one hK (le_refl 1)]
  refine ⟨fun ⟨hA, hB⟩ ↦ ⟨hA, fun x hξ0 ↦ ?_⟩, fun ⟨hA, hB⟩ ↦ ⟨hA, fun x ⟨α, hα⟩ W Z hW hZ ↦ ?_⟩⟩
  · refine C.vert_eq_bot_at_of_inner_φ_self_eq_zero_of_all_ξ_mem_horiz
      (fun α ↦ by simpa [Fin.eq_zero α] using hξ0) fun v hv ↦ ?_
    exact hB x ⟨0, hξ0⟩ hv hv
  · have hv : C.vert x = ⊥ := hB x (by simpa [Fin.eq_zero α] using hα)
    rw [hv, Submodule.mem_bot] at hW
    simp [hW]

end RepairedThm242

end FramedCRSubmanifold

end Papers.arxiv_2106_04946

end
