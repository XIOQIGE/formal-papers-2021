/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01441.AreaCoarea
public import Papers.arxiv_2110_01441.SampleDistribution

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.MeasureTheory.Function.Coarea.Measurability

/-!
# Constant-Rank Local Straightening and Coarea Formula on Open Loci

This module proves the coarea formula for `C^1` maps of constant Jacobian rank `m` on an open
subset `U ⊆ EuclideanSpace ℝ (Fin k)`:

1. **Local rank-`m` straightening**: near any `a ∈ U`, `φ` factors locally as `φ = ι ∘ π_chart`
   into a submersion `π_chart` onto `EuclideanSpace ℝ (Fin m)` and an injective immersion `ι`
   into `EuclideanSpace ℝ (Fin n)` satisfying `J_m φ(x) = J_m ι(π_chart x) * J_m π_chart(x)`.
2. **Countable Lindelöf disjoint patching**: covers `U` by countably many disjoint Borel sets
   inside straightening neighborhoods to derive `coareaFormula_constantRank_lintegral`,
   `aemeasurable_fiber_setLIntegral_of_constantRank`, and `coareaFormula_constantRank_measure`.

## Main declarations

* `Papers.arxiv_2110_01441.coareaFormula_constantRank_lintegral`
* `Papers.arxiv_2110_01441.aemeasurable_fiber_setLIntegral_of_constantRank`
* `Papers.arxiv_2110_01441.coareaFormula_constantRank_measure`

## Source correspondence

* `SamplingDistrTheory.tex` (Theorem 3.4 `\label{Coarea gen}`,
  lines 389–403).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_01441

/-! ### 1. Multiplicativity of `mJacobian` and Constant-Rank Local Straightening -/

section ConstantRankStraightening

private lemma mJacobianLinear_comp_of_finrank_eq {E M F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] M) (g : M →ₗ[ℝ] F) {m : ℕ} (hm : Module.finrank ℝ M = m) :
    mJacobianLinear (g ∘ₗ f) m = mJacobianLinear g m * mJacobianLinear f m := by
  have h1 : mJacobianLinear (g ∘ₗ f) m = mJacobianLinear (g ∘ₗ f).adjoint m := by
    simp only [mJacobianLinear_def, LinearMap.singularValues_adjoint]
  have hnorm : ∀ w : F, ‖(g ∘ₗ f).adjoint w‖ = ‖(f.adjoint.operatorAbs ∘ₗ g.adjoint) w‖ := by
    intro w
    rw [LinearMap.adjoint_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.norm_operatorAbs_apply]
  have h2 : mJacobianLinear (g ∘ₗ f).adjoint m =
      mJacobianLinear (f.adjoint.operatorAbs ∘ₗ g.adjoint) m := by
    simp only [mJacobianLinear_def, LinearMap.singularValues_eq_of_norm_apply_eq hnorm]
  have h3 : mJacobianLinear (f.adjoint.operatorAbs ∘ₗ g.adjoint) m =
      mJacobianLinear (g ∘ₗ f.adjoint.operatorAbs.adjoint) m := by
    simp only [mJacobianLinear_def]
    congr 1; ext i
    rw [← LinearMap.singularValues_adjoint (f.adjoint.operatorAbs ∘ₗ g.adjoint),
      LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have h4 : mJacobianLinear (g ∘ₗ f.adjoint.operatorAbs.adjoint) m =
      (g ∘ₗ f.adjoint.operatorAbs.adjoint).normDet := by
    rw [← hm]; exact mJacobianLinear_eq_normDet _
  have h5 : (g ∘ₗ f.adjoint.operatorAbs.adjoint).normDet =
      g.normDet * f.adjoint.operatorAbs.adjoint.normDet :=
    LinearMap.normDet_comp_of_finrank_eq _ _ rfl
  have hg : g.normDet = mJacobianLinear g m := by
    rw [← hm]; exact (mJacobianLinear_eq_normDet g).symm
  have hf : f.adjoint.operatorAbs.adjoint.normDet = mJacobianLinear f m := by
    rw [← hm, ← mJacobianLinear_eq_normDet]
    simp only [mJacobianLinear_def, LinearMap.singularValues_adjoint,
      LinearMap.singularValues_operatorAbs]
  rw [h1, h2, h3, h4, h5, hg, hf]

private lemma snd_apply_zero_eq_zero_of_finrank_range_eq {q k p : ℕ}
    {M : ((Fin q → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ))}
    (hfst : ∀ z, (M z).1 = z.1) (hrank : finrank ℝ (LinearMap.range M) = q)
    (w : Fin k → ℝ) : (M (0, w)).2 = 0 := by
  let proj₁ : LinearMap.range M →ₗ[ℝ] (Fin q → ℝ) :=
    (LinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (LinearMap.range M).subtype
  have hsurj : Surjective proj₁ := fun u ↦
    ⟨⟨M (u, 0), LinearMap.mem_range_self M (u, 0)⟩, hfst (u, 0)⟩
  have hker_zero : finrank ℝ (LinearMap.ker proj₁) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi, Fintype.card_fin, hrank] at hrn
    omega
  have hsub : Subsingleton (LinearMap.ker proj₁) := Module.finrank_zero_iff.mp hker_zero
  have hmem : (⟨M (0, w), LinearMap.mem_range_self M (0, w)⟩ : LinearMap.range M) ∈
      LinearMap.ker proj₁ := hfst (0, w)
  have h0 : (⟨⟨M (0, w), LinearMap.mem_range_self M (0, w)⟩, hmem⟩ : LinearMap.ker proj₁) = 0 :=
    Subsingleton.elim _ _
  exact congrArg Prod.snd
    (congrArg (fun x : LinearMap.ker proj₁ ↦ (x.1 : (Fin q → ℝ) × (Fin p → ℝ))) h0)

private lemma exists_linear_rank_splitting {k n m : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hm : finrank ℝ (LinearMap.range L.toLinearMap) = m) :
    ∃ (p : ℕ) (eF : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin m → ℝ) × (Fin p → ℝ))
      (πK : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k - m) → ℝ))
      (eE : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin m → ℝ) × (Fin (k - m) → ℝ)),
      ∀ x, eE x = ((eF (L x)).1, πK x) := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range L.toLinearMap
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker L.toLinearMap
  have hmk : m ≤ k := by
    have h1 := hm ▸ LinearMap.finrank_range_le L.toLinearMap
    simpa [finrank_euclideanSpace_fin] using h1
  have hKdim : finrank ℝ K = k - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hm, finrank_euclideanSpace_fin] at hrn
    change m + finrank ℝ K = k at hrn
    omega
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let eFW : EuclideanSpace ℝ (Fin n) ≃L[ℝ] W × W' :=
    (Submodule.prodEquivOfIsCompl W W' hWW').symm.toContinuousLinearEquiv
  set p : ℕ := finrank ℝ W'
  let eW : W ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  let eW' : W' ≃L[ℝ] (Fin p → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [p])
  let eF : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin m → ℝ) × (Fin p → ℝ) :=
    eFW.trans (eW.prodCongr eW')
  let pq : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin p → ℝ)).comp (eF : _ →L[ℝ] _)
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  let eEK : EuclideanSpace ℝ (Fin k) ≃L[ℝ] K × K' :=
    (Submodule.prodEquivOfIsCompl K K' hKK').symm.toContinuousLinearEquiv
  let eK : K ≃L[ℝ] (Fin (k - m) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hKdim])
  let πK : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k - m) → ℝ) :=
    (eK : K →L[ℝ] _).comp ((ContinuousLinearMap.fst ℝ K K').comp (eEK : _ →L[ℝ] _))
  let T : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin m → ℝ) × (Fin (k - m) → ℝ) := (pq.comp L).prod πK
  have hT_inj : Injective T := by
    intro x₁ x₂ hx
    rw [← sub_eq_zero]
    set z := x₁ - x₂
    have h0 : T z = 0 := by rw [map_sub, hx, sub_self]
    have hLz : L z = 0 := by
      have hmem : L z ∈ W := LinearMap.mem_range_self L.toLinearMap z
      have hfw : (eFW (L z)).1 = ⟨L z, hmem⟩ := by
        have hsymm : eFW.symm (⟨L z, hmem⟩, 0) = L z := by
          change (W.subtype.coprod W'.subtype) (⟨L z, hmem⟩, 0) = L z; simp
        exact (congrArg (fun t ↦ (eFW t).1) hsymm).symm.trans (by simp)
      simpa [T, pq, eF, hfw] using congrArg Prod.fst h0
    have hek : (eEK z).1 = ⟨z, hLz⟩ := by
      have hsymm : eEK.symm (⟨z, hLz⟩, 0) = z := by
        change (K.subtype.coprod K'.subtype) (⟨z, hLz⟩, 0) = z; simp
      exact (congrArg (fun t ↦ (eEK t).1) hsymm).symm.trans (by simp)
    have hsub : (⟨z, hLz⟩ : K) = 0 := by simpa [T, πK, hek] using congrArg Prod.snd h0
    exact congrArg Subtype.val hsub
  have hfin_eq : finrank ℝ (EuclideanSpace ℝ (Fin k)) =
      finrank ℝ ((Fin m → ℝ) × (Fin (k - m) → ℝ)) := by
    rw [finrank_euclideanSpace_fin, finrank_prod, finrank_pi, finrank_pi,
      Fintype.card_fin, Fintype.card_fin]; omega
  exact ⟨p, eF, πK,
    (LinearEquiv.ofBijective (T : _ →ₗ[ℝ] _)
      ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
    ).toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- Local constant-rank straightening and coarea identity on an open ball around `a ∈ U`. -/
private lemma exists_local_coarea_nhd_of_constantRank {k n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ U)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ∈ U) :
    ∃ W : Set (EuclideanSpace ℝ (Fin k)),
      IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      ∀ {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞}, Measurable u →
        (∫⁻ x in W, ENNReal.ofReal (mJacobian m φ x) * u x =
          ∫⁻ y, ∫⁻ x in W ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]) ∧
        AEMeasurable (fun y ↦ ∫⁻ x in W ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] := by
  classical
  have hmk : m ≤ k := by
    have h1 := (hrank a ha) ▸ LinearMap.finrank_range_le (fderiv ℝ φ a).toLinearMap
    simpa [finrank_euclideanSpace_fin] using h1
  obtain ⟨p, eF, πK, eE, heE⟩ := exists_linear_rank_splitting (fderiv ℝ φ a) (hrank a ha)
  let pq : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin p → ℝ)).comp (eF : _ →L[ℝ] _)
  let prem : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin p → ℝ)).comp (eF : _ →L[ℝ] _)
  let Φ₀ : EuclideanSpace ℝ (Fin k) → (Fin m → ℝ) × (Fin (k - m) → ℝ) := fun x ↦ (pq (φ x), πK x)
  have hφa : ContDiffAt ℝ 1 φ a := hφ.contDiffAt (hU.mem_nhds ha)
  have hΦ₀c : ContDiffAt ℝ 1 Φ₀ a :=
    (pq.contDiff.comp_contDiffAt a hφa).prodMk πK.contDiff.contDiffAt
  have hΦ₀d : HasFDerivAt Φ₀ (eE : _ →L[ℝ] _) a := by
    rw [show (eE : _ →L[ℝ] _) = (pq.comp (fderiv ℝ φ a)).prod πK from ContinuousLinearMap.ext heE]
    exact (pq.hasFDerivAt.comp a (hφa.differentiableAt one_ne_zero).hasFDerivAt).prodMk
      πK.hasFDerivAt
  set Ψ := hΦ₀c.localInverse hΦ₀d one_ne_zero
  have hΨc : ContDiffAt ℝ 1 Ψ (Φ₀ a) := hΦ₀c.to_localInverse hΦ₀d one_ne_zero
  have hleft : ∀ᶠ x in 𝓝 a, Ψ (Φ₀ x) = x :=
    (hΦ₀c.hasStrictFDerivAt hΦ₀d one_ne_zero).eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (Φ₀ a), Φ₀ (Ψ z) = z :=
    (hΦ₀c.hasStrictFDerivAt hΦ₀d one_ne_zero).eventually_right_inverse
  have hΨa : Ψ (Φ₀ a) = a := hleft.self_of_nhds
  obtain ⟨Φ, hΦ_cd, -, hΦ_eq⟩ := hΦ₀c.exists_contDiff_eventuallyEq_of_finiteDimensional 1
  let toEucl : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv
  let π_chart : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m) := fun x ↦ toEucl (Φ x).1
  have hπ_cd : ContDiff ℝ 1 π_chart := toEucl.contDiff.comp (contDiff_fst.comp hΦ_cd)
  have hπ_lip : LocallyLipschitz π_chart := hπ_cd.locallyLipschitz
  let u₀ : Fin m → ℝ := (Φ₀ a).1
  let v₀ : Fin (k - m) → ℝ := (Φ₀ a).2
  let ι₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ φ (Ψ (toEucl.symm y, v₀))
  have hι₀c : ContDiffAt ℝ 1 ι₀ (toEucl u₀) := by
    have heq0 : (toEucl.symm (toEucl u₀), v₀) = Φ₀ a := by simp [u₀, v₀]
    have hΨ0 : Ψ (toEucl.symm (toEucl u₀), v₀) = a := by rw [heq0, hΨa]
    exact (hΨ0.symm ▸ hφa).comp (toEucl u₀)
      (hΨc.comp (toEucl u₀) (toEucl.symm.contDiff.contDiffAt.prodMk contDiffAt_const))
  obtain ⟨ι, hι_cd, -, hι_eq⟩ := hι₀c.exists_contDiff_eventuallyEq_of_finiteDimensional 1
  have hι_lip : LocallyLipschitz ι := hι_cd.locallyLipschitz
  have hVev : ∀ᶠ z in 𝓝 (u₀, v₀),
      Ψ z ∈ U ∧ Φ₀ (Ψ z) = z ∧ ContDiffAt ℝ 1 Ψ z ∧ ι (toEucl z.1) = ι₀ (toEucl z.1) ∧
        ∀ᶠ w in 𝓝 (Ψ z), Ψ (Φ₀ w) = w := by
    have hΨU : ∀ᶠ z in 𝓝 (u₀, v₀), Ψ z ∈ U :=
      hΨc.continuousAt.preimage_mem_nhds (by rw [hΨa]; exact hU.mem_nhds ha)
    have hι_ev : ∀ᶠ z : (Fin m → ℝ) × (Fin (k - m) → ℝ) in 𝓝 (u₀, v₀),
        ι (toEucl z.1) = ι₀ (toEucl z.1) :=
      (toEucl.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds hι_eq
    have hleft_z : ∀ᶠ z in 𝓝 (u₀, v₀), ∀ᶠ w in 𝓝 (Ψ z), Ψ (Φ₀ w) = w := by
      change ∀ᶠ z in 𝓝 (Φ₀ a), _
      exact hΨc.continuousAt.preimage_mem_nhds (by rw [hΨa]; exact hleft.eventually_nhds)
    filter_upwards [hΨU, hright, hΨc.eventually (by simp), hι_ev, hleft_z] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_iff] at hVev
  obtain ⟨A_u, hAu, A_v, hAv, hProdSub⟩ := hVev
  obtain ⟨r₁, hr₁, hBu_sub⟩ := Metric.mem_nhds_iff.mp hAu
  obtain ⟨r₂, hr₂, hBv_sub⟩ := Metric.mem_nhds_iff.mp hAv
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let B_u : Set (Fin m → ℝ) := Metric.ball u₀ r
  let B_v : Set (Fin (k - m) → ℝ) := Metric.ball v₀ r
  have hBuv_prop : ∀ u ∈ B_u, ∀ v ∈ B_v,
      Ψ (u, v) ∈ U ∧ Φ₀ (Ψ (u, v)) = (u, v) ∧ ContDiffAt ℝ 1 Ψ (u, v) ∧
        ι (toEucl u) = ι₀ (toEucl u) ∧ ∀ᶠ w in 𝓝 (Ψ (u, v)), Ψ (Φ₀ w) = w := fun u hu v hv ↦
    hProdSub ⟨hBu_sub (Metric.ball_subset_ball (min_le_left _ _) hu),
      hBv_sub (Metric.ball_subset_ball (min_le_right _ _) hv)⟩
  let g₀ : (Fin m → ℝ) × (Fin (k - m) → ℝ) → (Fin p → ℝ) := fun z ↦ prem (φ (Ψ z))
  have hconst_v : ∀ u ∈ B_u, ∀ v ∈ B_v, g₀ (u, v) = g₀ (u, v₀) := by
    intro u hu v hv
    have hdiff : DifferentiableOn ℝ (fun v' ↦ g₀ (u, v')) B_v := fun v' hv' ↦ by
      obtain ⟨hΨU, -, hΨc', -⟩ := hBuv_prop u hu v' hv'
      exact (prem.differentiableAt.comp _
        (((hφ.contDiffAt (hU.mem_nhds hΨU)).differentiableAt one_ne_zero).comp _
          (hΨc'.differentiableAt one_ne_zero))).comp v'
        ((differentiableAt_const u).prodMk differentiableAt_id) |>.differentiableWithinAt
    have hderiv0 : ∀ v' ∈ B_v, fderivWithin ℝ (fun v' ↦ g₀ (u, v')) B_v v' = 0 := by
      intro v' hv'
      rw [(hdiff v' hv').differentiableAt (Metric.isOpen_ball.mem_nhds hv') |>.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hv')]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      obtain ⟨hΨU, -, hΨc', -, hleft_z⟩ := hBuv_prop u hu v' hv'
      set z := (u, v')
      have hΨz_diff : DifferentiableAt ℝ Ψ z := hΨc'.differentiableAt one_ne_zero
      have hφΨ_diff : DifferentiableAt ℝ φ (Ψ z) :=
        (hφ.contDiffAt (hU.mem_nhds hΨU)).differentiableAt one_ne_zero
      have hg₀_diff : DifferentiableAt ℝ g₀ z :=
        prem.differentiableAt.comp z (hφΨ_diff.comp z hΨz_diff)
      have hopen : IsOpen (B_u ×ˢ B_v) := Metric.isOpen_ball.prod Metric.isOpen_ball
      have hcomp_eq : (fun y ↦ eF (φ (Ψ y))) =ᶠ[𝓝 z] (fun y ↦ (y.1, g₀ y)) := by
        filter_upwards [hopen.mem_nhds (mk_mem_prod hu hv')] with y hy
        change (pq (φ (Ψ y)), prem (φ (Ψ y))) = (y.1, g₀ y)
        have h1 : pq (φ (Ψ y)) = y.1 := congrArg Prod.fst (hBuv_prop y.1 hy.1 y.2 hy.2).2.1
        exact Prod.ext h1 rfl
      have hM_eq : fderiv ℝ (fun y ↦ eF (φ (Ψ y))) z =
          (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin (k - m) → ℝ)).prod (fderiv ℝ g₀ z) := by
        rw [hcomp_eq.fderiv_eq]; exact (hasFDerivAt_fst.prodMk hg₀_diff.hasFDerivAt).fderiv
      have hchain_id : (fderiv ℝ Ψ z).comp (fderiv ℝ Φ₀ (Ψ z)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
        have hΦ₀_diff : DifferentiableAt ℝ Φ₀ (Ψ z) :=
          (pq.differentiableAt.comp _ hφΨ_diff).prodMk πK.differentiableAt
        have hz_fix : Φ₀ (Ψ z) = z := (hBuv_prop u hu v' hv').2.1
        have hΨΦ_diff : DifferentiableAt ℝ Ψ (Φ₀ (Ψ z)) := by rw [hz_fix]; exact hΨz_diff
        conv_lhs => arg 1; rw [← hz_fix]
        rw [← (HasFDerivAt.comp (Ψ z) hΨΦ_diff.hasFDerivAt hΦ₀_diff.hasFDerivAt).fderiv,
          (show (Ψ ∘ Φ₀) =ᶠ[𝓝 (Ψ z)] id from hleft_z).fderiv_eq, fderiv_id]
      have hΨ_surj : Surjective (fderiv ℝ Ψ z) := fun ξ ↦
        ⟨fderiv ℝ Φ₀ (Ψ z) ξ, by simpa using congrArg (fun f ↦ f ξ) hchain_id⟩
      have hchain_f : fderiv ℝ (fun y ↦ eF (φ (Ψ y))) z =
          (eF : _ →L[ℝ] _).comp ((fderiv ℝ φ (Ψ z)).comp (fderiv ℝ Ψ z)) :=
        (eF.hasFDerivAt.comp z (hφΨ_diff.hasFDerivAt.comp z hΨz_diff.hasFDerivAt)).fderiv
      have hM_rank : finrank ℝ (LinearMap.range (fderiv ℝ (fun y ↦ eF (φ (Ψ y))) z).toLinearMap) =
          m := by
        rw [hchain_f]
        have hrange : LinearMap.range
            ((eF : _ →L[ℝ] _).comp ((fderiv ℝ φ (Ψ z)).comp (fderiv ℝ Ψ z))).toLinearMap =
            Submodule.map eF.toLinearEquiv.toLinearMap
              (LinearMap.range (fderiv ℝ φ (Ψ z)).toLinearMap) := by
          ext y
          simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
            ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe,
            ContinuousLinearEquiv.coe_toLinearEquiv]
          exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨fderiv ℝ φ (Ψ z) (fderiv ℝ Ψ z ξ), ⟨_, rfl⟩, hξ⟩,
            fun ⟨_, ⟨ξ, rfl⟩, hξ⟩ ↦ let ⟨η, hη⟩ := hΨ_surj ξ; ⟨η, by rw [hη]; exact hξ⟩⟩
        rw [hrange, LinearEquiv.finrank_map_eq eF.toLinearEquiv, hrank _ hΨU]
      have hres := snd_apply_zero_eq_zero_of_finrank_range_eq
        (M := (fderiv ℝ (fun y ↦ eF (φ (Ψ y))) z).toLinearMap)
        (fun y ↦ by rw [hM_eq]; rfl) hM_rank w
      have hcur : HasFDerivAt (fun v'' ↦ g₀ (u, v''))
          ((fderiv ℝ g₀ z).comp ((0 : (Fin (k - m) → ℝ) →L[ℝ] (Fin m → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin (k - m) → ℝ)))) v' :=
        hg₀_diff.hasFDerivAt.comp v' ((hasFDerivAt_const u v').prodMk (hasFDerivAt_id v'))
      rw [hcur.fderiv]; simpa [hM_eq] using hres
    exact (convex_ball v₀ r).is_const_of_fderivWithin_eq_zero hdiff hderiv0 hv
      (Metric.mem_ball_self hr)
  have hWev : ∀ᶠ x in 𝓝 a, x ∈ U ∧ Φ x = Φ₀ x ∧ Ψ (Φ₀ x) = x ∧ Φ₀ x ∈ B_u ×ˢ B_v := by
    have hopen : IsOpen (B_u ×ˢ B_v) := Metric.isOpen_ball.prod Metric.isOpen_ball
    filter_upwards [hU.mem_nhds ha, hΦ_eq, hleft,
      hΦ₀c.continuousAt.preimage_mem_nhds (hopen.mem_nhds ⟨Metric.mem_ball_self hr,
        Metric.mem_ball_self hr⟩)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hBallSub⟩ := Metric.mem_nhds_iff.mp hWev
  let W : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball a δ
  have hW_fact : ∀ x ∈ W, ι (π_chart x) = φ x := by
    intro x hx
    obtain ⟨-, hΦx, hΨx, hBu, hBv⟩ := hBallSub hx
    have hιx : ι (π_chart x) = φ (Ψ ((Φ₀ x).1, v₀)) := by
      have h1 := (hBuv_prop (Φ₀ x).1 hBu (Φ₀ x).2 hBv).2.2.2.1
      simpa [π_chart, hΦx, ι₀] using h1
    have hφ_eq : φ (Ψ ((Φ₀ x).1, v₀)) = φ (Ψ (Φ₀ x)) := by
      apply eF.injective
      have hfst1 := congrArg Prod.fst (hBuv_prop (Φ₀ x).1 hBu v₀ (Metric.mem_ball_self hr)).2.1
      have hfst2 := congrArg Prod.fst (hBuv_prop (Φ₀ x).1 hBu (Φ₀ x).2 hBv).2.1
      exact Prod.ext (hfst1.trans hfst2.symm) (hconst_v (Φ₀ x).1 hBu (Φ₀ x).2 hBv).symm
    rw [hιx, hφ_eq, hΨx]
  have hι_inj : InjOn ι (π_chart '' W) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    obtain ⟨-, hΦ₁, -, hBu₁, -⟩ := hBallSub hx₁
    obtain ⟨-, hΦ₂, -, hBu₂, -⟩ := hBallSub hx₂
    have h1 : ι (π_chart x₁) = φ (Ψ ((Φ₀ x₁).1, v₀)) := by
      simpa [π_chart, hΦ₁, ι₀] using
        (hBuv_prop (Φ₀ x₁).1 hBu₁ v₀ (Metric.mem_ball_self hr)).2.2.2.1
    have h2 : ι (π_chart x₂) = φ (Ψ ((Φ₀ x₂).1, v₀)) := by
      simpa [π_chart, hΦ₂, ι₀] using
        (hBuv_prop (Φ₀ x₂).1 hBu₂ v₀ (Metric.mem_ball_self hr)).2.2.2.1
    have hp1 := congrArg Prod.fst (hBuv_prop (Φ₀ x₁).1 hBu₁ v₀ (Metric.mem_ball_self hr)).2.1
    have hp2 := congrArg Prod.fst (hBuv_prop (Φ₀ x₂).1 hBu₂ v₀ (Metric.mem_ball_self hr)).2.1
    have hu_eq : (Φ₀ x₁).1 = (Φ₀ x₂).1 :=
      hp1.symm.trans ((congrArg pq (h1.symm.trans (heq.trans h2))).trans hp2)
    simp [π_chart, hΦ₁, hΦ₂, hu_eq]
  have hπW_meas : MeasurableSet (π_chart '' W) := by
    have hcov : W = ⋃ N : ℕ, Metric.closedBall a (δ * ((N : ℝ) / ((N : ℝ) + 1))) := by
      ext x
      simp only [W, Metric.mem_ball, Metric.mem_closedBall, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨N, hN⟩ := exists_nat_gt (dist x a / (δ - dist x a))
        have hden : 0 < δ - dist x a := sub_pos.mpr hx
        rw [div_lt_iff₀ hden] at hN
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        refine ⟨N, ?_⟩
        rw [← mul_div_assoc, le_div_iff₀ hposN]
        nlinarith
      · rintro ⟨N, hN⟩
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        exact hN.trans_lt (mul_lt_of_lt_one_right hδ ((div_lt_one hposN).mpr (by linarith)))
    rw [hcov, image_iUnion]
    exact MeasurableSet.iUnion fun N ↦
      ((isCompact_closedBall a _).image hπ_lip.continuous).isClosed.measurableSet
  refine ⟨W, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun x hx ↦ (hBallSub hx).1, ?_⟩
  intro u hu
  have hπ_loc : LocallyLipschitzOn (Metric.closedBall a δ) π_chart := fun x _ ↦
    let ⟨K, t, ht, hK⟩ := hπ_lip x
    ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨Kπ, hKπ⟩ := hπ_loc.exists_lipschitzOnWith_of_compact (isCompact_closedBall a δ)
  have hg_aem : AEMeasurable
      (fun y₀ ↦ ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, u x ∂μHE[k - m]) μHE[m] := by
    rw [euclideanHausdorffMeasure_fin_eq_volume]
    refine Measurable.ennreal_induction ?_ ?_ ?_ hu
    · intro c t ht
      have hcongr : (fun y₀ ↦ ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, t.indicator (fun _ ↦ c) x ∂μHE[k - m]) =
          fun y₀ ↦ c * μHE[k - m] ((W ∩ t) ∩ π_chart ⁻¹' {y₀}) := by
        ext y₀
        rw [lintegral_indicator ht, Measure.restrict_restrict ht, setLIntegral_const]
        have hset : t ∩ (W ∩ π_chart ⁻¹' {y₀}) = (W ∩ t) ∩ π_chart ⁻¹' {y₀} := by ac_rfl
        rw [hset, mul_comm]
      rw [hcongr]
      have hdim' : finrank ℝ (EuclideanSpace ℝ (Fin k)) ≤
          finrank ℝ (EuclideanSpace ℝ (Fin m)) + (k - m) := by
        simp only [finrank_euclideanSpace_fin]; omega
      have hlip_Wt : LipschitzOnWith Kπ π_chart (W ∩ t) :=
        hKπ.mono (inter_subset_left.trans Metric.ball_subset_closedBall)
      have hloc_Wt : LocallyLipschitzOn (W ∩ t) π_chart :=
        fun _ _ ↦ ⟨Kπ, W ∩ t, self_mem_nhdsWithin, hlip_Wt⟩
      exact (hloc_Wt.aemeasurable_euclideanHausdorffMeasure_inter_preimage
        volume (Metric.isOpen_ball.measurableSet.inter ht).nullMeasurableSet hdim').const_mul c
    · intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
      have hcongr : (fun y₀ ↦ ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, (f₁ + f₂) x ∂μHE[k - m]) =
          fun y₀ ↦ (∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, f₁ x ∂μHE[k - m]) +
            (∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, f₂ x ∂μHE[k - m]) :=
        funext fun y₀ ↦ lintegral_add_left hf₁ _
      rw [hcongr]; exact ih₁.add ih₂
    · intro f hf hmono ih
      have hcongr : (fun y₀ ↦ ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, ⨆ n, f n x ∂μHE[k - m]) =
          fun y₀ ↦ ⨆ n, ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, f n x ∂μHE[k - m] :=
        funext fun y₀ ↦ lintegral_iSup hf hmono
      rw [hcongr]; exact AEMeasurable.iSup ih
  let g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun y₀ ↦ ∫⁻ x in W ∩ π_chart ⁻¹' {y₀}, u x ∂μHE[k - m]
  let g' : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := hg_aem.mk g
  have hg'_meas : Measurable g' := hg_aem.measurable_mk
  have hg'_ae : g =ᵐ[μHE[m]] g' := hg_aem.ae_eq_mk
  have hpre_eq : ∀ y₀ ∈ π_chart '' W, W ∩ φ ⁻¹' {ι y₀} = W ∩ π_chart ⁻¹' {y₀} := by
    rintro y₀ ⟨x₀, hx₀, rfl⟩; ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hxW, hφx⟩ ↦ ⟨hxW, hι_inj ⟨x, hxW, rfl⟩ ⟨x₀, hx₀, rfl⟩ ((hW_fact x hxW).trans hφx)⟩,
      fun ⟨hxW, hπx⟩ ↦ ⟨hxW, (hW_fact x hxW).symm.trans (congrArg ι hπx)⟩⟩
  have hpre_empty : ∀ y ∉ ι '' (π_chart '' W), W ∩ φ ⁻¹' {y} = ∅ := by
    intro y hy; ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxW, rfl⟩; exact hy ⟨π_chart x, ⟨x, hxW, rfl⟩, hW_fact x hxW⟩
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ x in W ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]
  let G' : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ if y ∈ ι '' (π_chart '' W) then g' (Function.invFunOn ι (π_chart '' W) y) else 0
  have hG'_meas : Measurable G' := by
    intro B hB
    have hpreB : G' ⁻¹' B =
        (if (0 : ℝ≥0∞) ∈ B then (ι '' (π_chart '' W))ᶜ else ∅) ∪
          (ι '' ((π_chart '' W) ∩ g' ⁻¹' B)) := by
      ext y
      by_cases hy : y ∈ ι '' (π_chart '' W)
      · obtain ⟨y₀, hy₀, rfl⟩ := hy
        have hinv := hι_inj.leftInvOn_invFunOn hy₀
        have hnotc : ι y₀ ∉ (ι '' (π_chart '' W))ᶜ := not_not.mpr ⟨y₀, hy₀, rfl⟩
        dsimp only [G']; rw [mem_preimage]
        split_ifs with h1 h0
        · simp only [mem_union, hnotc, false_or, mem_image, mem_inter_iff, hinv]
          exact ⟨fun h ↦ ⟨y₀, ⟨hy₀, h⟩, rfl⟩,
            fun ⟨y₁, ⟨hy₁, h1⟩, heq⟩ ↦ (hι_inj hy₁ hy₀ heq) ▸ h1⟩
        · simp only [mem_union, mem_empty_iff_false, false_or, mem_image, mem_inter_iff, hinv]
          exact ⟨fun h ↦ ⟨y₀, ⟨hy₀, h⟩, rfl⟩,
            fun ⟨y₁, ⟨hy₁, h1⟩, heq⟩ ↦ (hι_inj hy₁ hy₀ heq) ▸ h1⟩
        · exact absurd ⟨y₀, hy₀, rfl⟩ h1
        · exact absurd ⟨y₀, hy₀, rfl⟩ h1
      · dsimp only [G']; rw [mem_preimage]
        split_ifs with h0
        · simp [hy, h0]
        · simp only [h0, mem_union, mem_empty_iff_false, false_or, mem_image, false_iff]
          rintro ⟨y₀, ⟨hy₀, -⟩, rfl⟩; exact hy ⟨y₀, hy₀, rfl⟩
    rw [hpreB]
    have himg1 : MeasurableSet (ι '' (π_chart '' W)) :=
      hπW_meas.image_of_continuousOn_injOn hι_lip.continuous.continuousOn hι_inj
    have himg2 : MeasurableSet (ι '' ((π_chart '' W) ∩ g' ⁻¹' B)) :=
      (hπW_meas.inter (hg'_meas hB)).image_of_continuousOn_injOn
        hι_lip.continuous.continuousOn (hι_inj.mono inter_subset_left)
    split_ifs
    · exact himg1.compl.union himg2
    · exact MeasurableSet.empty.union himg2
  have hGG'_ae : G =ᵐ[μHE[m]] G' := by
    obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hg'_ae)
    rw [euclideanHausdorffMeasure_fin_eq_volume m] at hN₀_null
    let S : Set (EuclideanSpace ℝ (Fin m)) := (π_chart '' W) ∩ N₀
    have hS_meas : MeasurableSet S := hπW_meas.inter hN₀_meas
    have hιS_null : μHE[m] (ι '' S) = 0 := by
      rw [parametrizedManifold_measure_eq_lintegral hι_lip hS_meas (hι_inj.mono inter_subset_left)]
      exact setLIntegral_measure_zero S _ (measure_mono_null inter_subset_right hN₀_null)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hιS_null] with y hyS
    by_cases hy : y ∈ ι '' (π_chart '' W)
    · obtain ⟨y₀, hy₀, rfl⟩ := hy
      have hy₀_eq : g y₀ = g' y₀ := by
        by_contra hne; exact hyS ⟨y₀, ⟨hy₀, hN₀_sub hne⟩, rfl⟩
      dsimp only [G, G']
      split_ifs with h0
      · rw [hι_inj.leftInvOn_invFunOn hy₀, hpre_eq y₀ hy₀]; exact hy₀_eq
      · exact absurd ⟨y₀, hy₀, rfl⟩ h0
    · dsimp only [G, G']
      split_ifs
      rw [hpre_empty y hy, setLIntegral_measure_zero _ _ (by simp)]
  have hlhs : (∫⁻ x in W, ENNReal.ofReal (mJacobian m φ x) * u x) =
      ∫⁻ y₀ in π_chart '' W, ENNReal.ofReal (mJacobian m ι y₀) * g y₀ ∂μHE[m] := by
    have h1 : (∫⁻ x in W, ENNReal.ofReal (mJacobian m φ x) * u x) =
        ∫⁻ x, ENNReal.ofReal (mJacobian m π_chart x) *
          (ENNReal.ofReal (mJacobian m ι (π_chart x)) * W.indicator u x) := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW, indicator_of_mem hxW]
        have hev : φ =ᶠ[𝓝 x] ι ∘ π_chart := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxW] with z hz; exact (hW_fact z hz).symm
        have hfd : fderiv ℝ φ x = (fderiv ℝ ι (π_chart x)).comp (fderiv ℝ π_chart x) := by
          rw [hev.fderiv_eq]
          exact ((hι_cd.differentiable one_ne_zero _).hasFDerivAt.comp x
            (hπ_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
        have hJ : mJacobian m φ x = mJacobian m ι (π_chart x) * mJacobian m π_chart x := by
          simp only [mJacobian_def, hfd, ContinuousLinearMap.toLinearMap_comp]
          exact mJacobianLinear_comp_of_finrank_eq _ _ (finrank_euclideanSpace_fin (n := m))
        rw [hJ, ENNReal.ofReal_mul (mJacobian_nonneg m ι (π_chart x))]; ring
      · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]; simp
    have hmeas_w : Measurable
        (fun x ↦ ENNReal.ofReal (mJacobian m ι (π_chart x)) * W.indicator u x) := by
      have hJι : Measurable (fun x ↦ ENNReal.ofReal (mJacobian m ι (π_chart x))) := by
        simp_rw [mJacobian_fin_source_eq_normDet]
        exact ENNReal.measurable_ofReal.comp
          (ContinuousLinearMap.continuous_normDet.measurable.comp
            ((measurable_fderiv ℝ ι).comp hπ_lip.continuous.measurable))
      exact hJι.mul (hu.indicator Metric.isOpen_ball.measurableSet)
    rw [h1, coareaFormula_lintegral_of_locallyLipschitz hmk hπ_lip hmeas_w,
      ← euclideanHausdorffMeasure_fin_eq_volume m, ← lintegral_indicator hπW_meas]
    refine lintegral_congr fun y₀ ↦ ?_
    have hinner : (∫⁻ x in π_chart ⁻¹' {y₀},
        ENNReal.ofReal (mJacobian m ι (π_chart x)) * W.indicator u x ∂μHE[k - m]) =
        ENNReal.ofReal (mJacobian m ι y₀) * g y₀ := by
      have hcongr : (∫⁻ x in π_chart ⁻¹' {y₀},
          ENNReal.ofReal (mJacobian m ι (π_chart x)) * W.indicator u x ∂μHE[k - m]) =
          ∫⁻ x in π_chart ⁻¹' {y₀},
            ENNReal.ofReal (mJacobian m ι y₀) * W.indicator u x ∂μHE[k - m] := by
        refine setLIntegral_congr_fun
          ((measurableSet_singleton y₀).preimage hπ_lip.continuous.measurable) fun x hx ↦ ?_
        have hxy₀ : π_chart x = y₀ := hx; rw [hxy₀]
      rw [hcongr, lintegral_const_mul _ (hu.indicator Metric.isOpen_ball.measurableSet)]
      dsimp only [g]
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
        Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
    rw [hinner]
    by_cases hy₀ : y₀ ∈ π_chart '' W
    · rw [indicator_of_mem hy₀]
    · rw [indicator_of_notMem hy₀]
      have hemp : W ∩ π_chart ⁻¹' {y₀} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
          iff_false]
        rintro ⟨hxW, rfl⟩; exact hy₀ ⟨x, hxW, rfl⟩
      simp [g, hemp]
  have hrhs : (∫⁻ y₀ in π_chart '' W, ENNReal.ofReal (mJacobian m ι y₀) * g y₀ ∂μHE[m]) =
      ∫⁻ y, G y ∂μHE[m] := by
    have hstep1 : (∫⁻ y₀ in π_chart '' W, ENNReal.ofReal (mJacobian m ι y₀) * g y₀ ∂μHE[m]) =
        ∫⁻ y₀ in π_chart '' W, ENNReal.ofReal (mJacobian m ι y₀) * G' (ι y₀) := by
      rw [euclideanHausdorffMeasure_fin_eq_volume m] at hg'_ae ⊢
      refine setLIntegral_congr_fun_ae hπW_meas (hg'_ae.mono fun y₀ hy₀ hy₀W ↦ ?_)
      dsimp only [G']
      split_ifs with h0
      · rw [hι_inj.leftInvOn_invFunOn hy₀W, hy₀]
      · exact absurd ⟨y₀, hy₀W, rfl⟩ h0
    rw [hstep1, ← parametrizedManifold_lintegral_image hι_lip hπW_meas hι_inj hG'_meas]
    have himg_m : MeasurableSet (ι '' (π_chart '' W)) :=
      hπW_meas.image_of_continuousOn_injOn hι_lip.continuous.continuousOn hι_inj
    have hstep2 : (∫⁻ y in ι '' (π_chart '' W), G' y ∂μHE[m]) =
        ∫⁻ y in ι '' (π_chart '' W), G y ∂μHE[m] :=
      setLIntegral_congr_fun_ae himg_m (hGG'_ae.symm.mono fun y hy _ ↦ hy)
    rw [hstep2, ← lintegral_indicator himg_m]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ ι '' (π_chart '' W)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; simp [G, hpre_empty y hy]
  exact ⟨hlhs.trans hrhs, hG'_meas.aemeasurable.congr hGG'_ae.symm⟩

end ConstantRankStraightening

/-! ### 2. Coarea Formula on an Open Constant-Rank Locus -/

section ConstantRankCoarea

private lemma coareaFormula_constantRank_lintegral_aux {k n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ U)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x in U, ENNReal.ofReal (mJacobian m φ x) * u x =
      ∫⁻ y, ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]) ∧
    AEMeasurable (fun y ↦ ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp only [Measure.restrict_empty, lintegral_zero_measure, empty_inter]
    exact ⟨lintegral_zero.symm, aemeasurable_const⟩
  have : Nonempty U := hUne.to_subtype
  choose W_pt hW_open hW_mem hW_sub hW_co using fun a : U ↦
    exists_local_coarea_nhd_of_constantRank hU hφ hrank a.2
  have hcov_sub : U ⊆ ⋃ a : U, W_pt a := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩
  obtain ⟨idx, hidx_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover W_pt hW_open hcov_sub
  let W : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun i ↦ W_pt (idx i)
  have hW_union : (⋃ i : ℕ, W i) = U :=
    Subset.antisymm (iUnion_subset fun i ↦ hW_sub (idx i)) hidx_cov
  let D : ℕ → Set (EuclideanSpace ℝ (Fin k)) := disjointed W
  have hD_meas : ∀ i : ℕ, MeasurableSet (D i) :=
    MeasurableSet.disjointed fun i ↦ (hW_open (idx i)).measurableSet
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed W
  have hD_union : (⋃ i : ℕ, D i) = U := (iUnion_disjointed (f := W)).trans hW_union
  have hD_piece (i : ℕ) :
      (∫⁻ x in D i, ENNReal.ofReal (mJacobian m φ x) * u x =
        ∫⁻ y, ∫⁻ x in D i ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]) ∧
      AEMeasurable (fun y ↦ ∫⁻ x in D i ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] := by
    have hsub : D i ⊆ W i := disjointed_subset W i
    obtain ⟨hco_i, haem_i⟩ := hW_co (idx i) (hu.indicator (hD_meas i))
    have hlhs_i : (∫⁻ x in W i, ENNReal.ofReal (mJacobian m φ x) * (D i).indicator u x) =
        ∫⁻ x in D i, ENNReal.ofReal (mJacobian m φ x) * u x := by
      rw [← lintegral_indicator (hW_open (idx i)).measurableSet,
        ← lintegral_indicator (hD_meas i)]
      refine lintegral_congr fun x ↦ ?_
      change (W i).indicator _ x = (D i).indicator _ x
      by_cases hxD : x ∈ D i
      · simp [hxD, hsub hxD]
      · simp [hxD]
    have hrhs_i : (fun y ↦ ∫⁻ x in W i ∩ φ ⁻¹' {y}, (D i).indicator u x ∂μHE[k - m]) =
        fun y ↦ ∫⁻ x in D i ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] := by
      ext y
      rw [lintegral_indicator (hD_meas i), Measure.restrict_restrict (hD_meas i),
        ← inter_assoc, inter_eq_left.mpr hsub]
    exact ⟨by rw [← hlhs_i, ← hrhs_i]; exact hco_i, by rw [← hrhs_i]; exact haem_i⟩
  have hU_meas : MeasurableSet U := hU.measurableSet
  have hfib_sum (y : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) =
        ∑' i : ℕ, ∫⁻ x in D i ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] := by
    have hunion_y : U ∩ φ ⁻¹' {y} = ⋃ i : ℕ, D i ∩ φ ⁻¹' {y} := by
      rw [← hD_union, iUnion_inter]
    have hmeas_y (i : ℕ) : MeasurableSet (D i ∩ φ ⁻¹' {y}) := by
      have hsubU : D i ⊆ U := (disjointed_subset W i).trans (hW_sub (idx i))
      have heq : (Subtype.val ''
          ((Subtype.val ⁻¹' D i : Set U) ∩ (U.domRestrict φ ⁻¹' {y}))) = D i ∩ φ ⁻¹' {y} := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_preimage, domRestrict_apply, mem_singleton_iff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hsubU h.1, h.1⟩, h.2⟩⟩
      rw [← heq]
      refine (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr ?_
      exact (measurable_subtype_coe (hD_meas i)).inter
        ((measurableSet_singleton y).preimage hφ.continuousOn.domRestrict.measurable)
    have hdisj_y : Pairwise (Disjoint on fun i ↦ D i ∩ φ ⁻¹' {y}) :=
      fun i j hij ↦ (hD_disj hij).mono inter_subset_left inter_subset_left
    rw [hunion_y, lintegral_iUnion hmeas_y hdisj_y]
  have haem_U : AEMeasurable (fun y ↦ ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] := by
    rw [show (fun y ↦ ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) =
      fun y ↦ ∑' i : ℕ, ∫⁻ x in D i ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] from funext hfib_sum]
    exact AEMeasurable.tsum fun i ↦ (hD_piece i).2
  refine ⟨?_, haem_U⟩
  rw [← hD_union, lintegral_iUnion hD_meas hD_disj, hD_union]
  simp_rw [(hD_piece _).1, hfib_sum]
  rw [lintegral_tsum fun i ↦ (hD_piece i).2]

/-- **Constant-rank weighted coarea formula**: for a `C^1` map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` of constant rank `m` on an open set
`U ⊆ EuclideanSpace ℝ (Fin k)` and any Borel measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x in U, ENNReal.ofReal (J_m φ(x)) * u x = ∫⁻ y, ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m]`.
-/
theorem coareaFormula_constantRank_lintegral {k n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ U)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x in U, ENNReal.ofReal (mJacobian m φ x) * u x =
      ∫⁻ y, ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m] ∂μHE[m] :=
  (coareaFormula_constantRank_lintegral_aux hU hφ hrank hu).1

/-- Almost-everywhere `μHE[m]`-measurability of the `(k - m)`-dimensional fiber integral on an
open constant-rank locus `U`. -/
theorem aemeasurable_fiber_setLIntegral_of_constantRank {k n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ U)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∫⁻ x in U ∩ φ ⁻¹' {y}, u x ∂μHE[k - m]) μHE[m] :=
  (coareaFormula_constantRank_lintegral_aux hU hφ hrank hu).2

/-- **Constant-rank Hausdorff fiber-measure coarea formula**: for a `C^1` map
`φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` of constant rank `m` on an open set `U`
and any Borel set `E`,
`∫⁻ x in U ∩ E, ENNReal.ofReal (J_m φ(x)) = ∫⁻ y, μHE[k - m] (U ∩ E ∩ φ ⁻¹' {y}) ∂μHE[m]`. -/
theorem coareaFormula_constantRank_measure {k n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiffOn ℝ 1 φ U)
    (hrank : ∀ x ∈ U, finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) = m)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) :
    ∫⁻ x in U ∩ E, ENNReal.ofReal (mJacobian m φ x) =
      ∫⁻ y, μHE[k - m] (U ∩ E ∩ φ ⁻¹' {y}) ∂μHE[m] := by
  have h1 := coareaFormula_constantRank_lintegral hU hφ hrank (measurable_one.indicator hE)
  have hlhs : (∫⁻ x in U, ENNReal.ofReal (mJacobian m φ x) * E.indicator 1 x) =
      ∫⁻ x in U ∩ E, ENNReal.ofReal (mJacobian m φ x) := by
    have hcongr : (∫⁻ x in U, ENNReal.ofReal (mJacobian m φ x) * E.indicator 1 x) =
        ∫⁻ x in U, E.indicator (fun x ↦ ENNReal.ofReal (mJacobian m φ x)) x := by
      refine setLIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hcongr, lintegral_indicator hE, Measure.restrict_restrict hE, inter_comm]
  rw [← hlhs, h1]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_indicator hE, Measure.restrict_restrict hE]
  simp only [Pi.one_apply, setLIntegral_const, one_mul, inter_comm E (U ∩ φ ⁻¹' {y}),
    inter_assoc, inter_comm (φ ⁻¹' {y}) E]

end ConstantRankCoarea

end Papers.arxiv_2110_01441
