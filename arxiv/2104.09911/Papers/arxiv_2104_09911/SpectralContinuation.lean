/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import Papers.arxiv_2104_09911.SymReducing
public import TauCeti.Analysis.Contour.Curve.Rectangle

import PaperLib.Analysis.Spectral.RieszPerturbation
import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import PaperLib.Analysis.UnboundedOperator.BorelCalculus
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Riesz Resolvent Continuation and Morse-Index Constancy

General spectral continuation machinery for Subsection 3.2.3 (`Proposition \ref{Appanti}`) and
Theorem `\ref{trimain}` part 2 from Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Idempotent proximity**: `finiteDimensional_finrank_of_idempotent_norm_sub_lt_one` preserves
   finite dimensionality and `finrank` when `‖P₁ - P₂‖ < 1`.
2. **Riesz projection identification**: `range_rieszProjection_resolvent_eq_range_proj_Iio`
   identifies `range (E_A((-∞, 0)))` for a lower-semibounded self-adjoint operator `A ≥ -B`
   (`0 ∈ ρ(A)`) with the range of the Dunford–Riesz projection of `A.resolvent ((-M : ℝ) : ℂ)`.
3. **Morse-index continuation and resolvent estimates**: `hasMorseIndex_const_of_resolvent_tendsto`,
   `norm_resolvent_le_inv_sub_of_hasLowerBound`, `norm_resolvent_vadd_sub_resolvent_vadd_le`,
   `tricrystalLaplacianExt_hasLowerBound_of_le_neg`, `tricrystalLaplacianExt_resolvent_tendsto`,
   and `potentialCLM_complexifyL2_norm_sub_le`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification)
open TauCeti.Contour (Cycle)

/-! ### 1. Idempotent Proximity and Dimension Preservation -/

private lemma injective_comp_subtype_of_idempotent_norm_sub_lt_one {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {P₁ P₂ : H →L[ℂ] H}
    (hP₁ : P₁ * P₁ = P₁) (hlt : ‖P₁ - P₂‖ < 1) :
    Function.Injective (P₂.toLinearMap.comp (LinearMap.range P₁.toLinearMap).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx1 : P₁ (x : H) = (x : H) := by
    obtain ⟨y, hy⟩ := x.2
    have hy' : P₁ y = (x : H) := hy
    rw [← hy', ← mul_apply_eq_comp, hP₁]
  have hx2 : P₂ (x : H) = 0 := hx
  have hdiff : (x : H) = (P₁ - P₂) (x : H) := by rw [sub_apply, hx1, hx2, sub_zero]
  have hle : ‖(x : H)‖ ≤ ‖P₁ - P₂‖ * ‖(x : H)‖ := by
    conv_lhs => rw [hdiff]
    exact (P₁ - P₂).le_opNorm (x : H)
  have hx0 : (x : H) = 0 := by
    by_contra hne
    have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hne
    nlinarith
  exact Subtype.ext hx0

lemma finiteDimensional_finrank_of_idempotent_norm_sub_lt_one {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {P₁ P₂ : H →L[ℂ] H}
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) (hlt : ‖P₁ - P₂‖ < 1)
    (hfd : FiniteDimensional ℂ (LinearMap.range P₁.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range P₂.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range P₂.toLinearMap) =
        Module.finrank ℂ (LinearMap.range P₁.toLinearMap) := by
  have hinj12 := injective_comp_subtype_of_idempotent_norm_sub_lt_one hP₁ hlt
  have hinj21 := injective_comp_subtype_of_idempotent_norm_sub_lt_one hP₂ (by rwa [norm_sub_rev])
  let f₂₁ : LinearMap.range P₂.toLinearMap →ₗ[ℂ] LinearMap.range P₁.toLinearMap :=
    (P₁.toLinearMap.comp (LinearMap.range P₂.toLinearMap).subtype).codRestrict
      (LinearMap.range P₁.toLinearMap) fun x ↦ ⟨(x : H), rfl⟩
  let f₁₂ : LinearMap.range P₁.toLinearMap →ₗ[ℂ] LinearMap.range P₂.toLinearMap :=
    (P₂.toLinearMap.comp (LinearMap.range P₁.toLinearMap).subtype).codRestrict
      (LinearMap.range P₂.toLinearMap) fun x ↦ ⟨(x : H), rfl⟩
  have hf21 : Function.Injective f₂₁ := fun _ _ hab ↦ hinj21 (congrArg Subtype.val hab)
  have hf12 : Function.Injective f₁₂ := fun _ _ hab ↦ hinj12 (congrArg Subtype.val hab)
  have hfd2 : FiniteDimensional ℂ (LinearMap.range P₂.toLinearMap) :=
    Module.Finite.of_injective f₂₁ hf21
  exact ⟨hfd2, le_antisymm (LinearMap.finrank_le_finrank_of_injective hf21)
    (LinearMap.finrank_le_finrank_of_injective hf12)⟩

/-! ### 2. Riesz Projection on Resolvent Identifies `E_A((-∞, 0))` -/

private lemma mem_spectrum_neg_iff_mem_spectrum {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (B : H →L[ℂ] H) (z : ℂ) :
    z ∈ _root_.spectrum ℂ (-B) ↔ -z ∈ _root_.spectrum ℂ B := by
  simp only [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : z • (1 : H →L[ℂ] H) - (-B) = -((-z) • (1 : H →L[ℂ] H) - B) := by
    simp only [neg_smul, neg_sub]; abel
  rw [hneg, IsUnit.neg_iff]

lemma rieszCycle_resolvent_at_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {B M : ℝ}
    (hB0 : 0 ≤ B) (hB : A.HasLowerBound (-B)) (hz0 : (0 : ℂ) ∈ A.resolventSet)
    (hM : B + 1 ≤ M) :
    let R := A.resolvent ((-M : ℝ) : ℂ)
    let R_op := R.toLinearMap.toPMap ⊤
    let z₀ : ℂ := (-2 : ℝ) - Complex.I
    let w₀ : ℂ := (-(M⁻¹) : ℝ) + Complex.I
    R_op.IsSpectralCycle (R_op.spectrum ∩ Complex.Rectangle z₀ w₀)
      (Complex.rectPolygon z₀ w₀).contourCycle := by
  intro R R_op z₀ w₀
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMz : ((-M : ℝ) : ℂ) ∈ A.resolventSet :=
    LinearPMap.HasLowerBound.ofReal_mem_resolventSet hB hA (show (-M : ℝ) < -B by linarith)
  have hMinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hre : z₀.re < w₀.re := by
    simp only [z₀, w₀, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.add_re,
      add_zero]
    linarith
  have him : z₀.im < w₀.im := by
    simp only [z₀, w₀, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, Complex.add_im,
      zero_add]
    norm_num
  refine LinearPMap.isSpectralCycle_rectPolygon_contourCycle hre him fun s hs ↦ ?_
  rw [Complex.frontier_rectangle, mem_union] at hs
  have him_ne_zero : ∀ u : ℂ, u.im ≠ 0 → u ∈ R_op.resolventSet := fun u hu ↦ by
    have hu0 : u ≠ 0 := fun h0 ↦ hu (by rw [h0, Complex.zero_im])
    rw [ContinuousLinearMap.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff]
    by_contra hnot
    refine (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hMz hu0).mpr ?_
      (_root_.spectrum.mem_iff.mpr hnot)
    refine hA.mem_resolventSet_of_im_ne_zero ?_
    rw [RCLike.im_to_complex, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero,
      Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hu) (Complex.normSq_pos.mpr hu0).ne'
  rcases hs with hhor | hver
  · rw [Complex.mem_reProdIm] at hhor
    apply him_ne_zero
    rcases hhor.2 with h1 | h1
    · rw [mem_singleton_iff.mp h1]; simp [z₀]
    · rw [mem_singleton_iff.mp h1]; simp [w₀]
  · rw [Complex.mem_reProdIm] at hver
    by_cases him0 : s.im = 0
    · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
      rcases hver.1 with hre2 | hreM
      · have hsre : s.re = -2 := by simpa [z₀] using hre2
        have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hsre; norm_num at hsre
        rw [ContinuousLinearMap.mem_resolventSet_toPMap_top_iff,
          _root_.spectrum.mem_resolventSet_iff]
        by_contra hnot
        refine (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hMz hs0).mpr ?_
          (_root_.spectrum.mem_iff.mpr hnot)
        have hs_val : ((-M : ℝ) : ℂ) - s⁻¹ = ((-M + 2⁻¹ : ℝ) : ℂ) := by
          rw [hs_eq, hsre]; push_cast; norm_num
        rw [hs_val]
        exact LinearPMap.HasLowerBound.ofReal_mem_resolventSet hB hA
          (show (-M + 2⁻¹ : ℝ) < -B by linarith)
      · have hsre : s.re = -(M⁻¹) := by simpa [w₀] using mem_singleton_iff.mp hreM
        have hs0 : s ≠ 0 := fun h0 ↦ by
          rw [h0, Complex.zero_re] at hsre
          linarith [inv_pos.mpr hMpos]
        rw [ContinuousLinearMap.mem_resolventSet_toPMap_top_iff,
          _root_.spectrum.mem_resolventSet_iff]
        by_contra hnot
        refine (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hMz hs0).mpr ?_
          (_root_.spectrum.mem_iff.mpr hnot)
        have hs_val : ((-M : ℝ) : ℂ) - s⁻¹ = 0 := by
          rw [hs_eq, hsre]; push_cast; field_simp [hMpos.ne']; ring
        rwa [hs_val]
    · exact him_ne_zero s him0

lemma range_rieszProjection_resolvent_eq_range_proj_Iio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B M : ℝ} (hB0 : 0 ≤ B) (hB : A.HasLowerBound (-B)) (hz0 : (0 : ℂ) ∈ A.resolventSet)
    (hM : B + 1 ≤ M) :
    let R := A.resolvent ((-M : ℝ) : ℂ)
    let R_op := R.toLinearMap.toPMap ⊤
    let z₀ : ℂ := (-2 : ℝ) - Complex.I
    let w₀ : ℂ := (-(M⁻¹) : ℝ) + Complex.I
    let C := (Complex.rectPolygon z₀ w₀).contourCycle
    LinearMap.range (R_op.rieszProjection C).toLinearMap =
      LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap := by
  intro R R_op z₀ w₀ C
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMz : ((-M : ℝ) : ℂ) ∈ A.resolventSet :=
    LinearPMap.HasLowerBound.ofReal_mem_resolventSet hB hA (show (-M : ℝ) < -B by linarith)
  have hC := rieszCycle_resolvent_at_neg hA hB0 hB hz0 hM
  dsimp only at hC
  let P_R := R_op.rieszProjection C
  let P_A := A.realSpectralPVM hA
  let Q := P_A.proj (Iio 0) measurableSet_Iio
  have hQR_comm : Q * R = R * Q := by
    have hAR : A.Intertwines A R :=
      (A.intertwines_iff_comp_resolvent_eq hMz hMz).mpr rfl
    exact (((LinearPMap.intertwines_iff_forall_commute_realSpectralPVM_proj hA R).mp hAR)
      (Iio 0) measurableSet_Iio).eq.symm
  have hRop_Q : R_op.Intertwines R_op Q :=
    (ContinuousLinearMap.intertwines_toPMap_top_iff R R Q).mpr hQR_comm
  have hQP_comm : Q * P_R = P_R * Q := by
    let f : ℂ → (H →L[ℂ] H) := fun s ↦ R_op.resolvent s
    have hcont : ContinuousOn f (Cycle.trace C) :=
      R_op.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hC.isIn_resolventSet)
    have hL : (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Q) (Cycle.integral f C) =
        Cycle.integral (fun s ↦ Q * f s) C :=
      (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
        (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Q)).symm
    have hR : ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Q) (Cycle.integral f C) =
        Cycle.integral (fun s ↦ f s * Q) C :=
      (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
        ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Q)).symm
    have hcongr : Cycle.integral (fun s ↦ Q * f s) C = Cycle.integral (fun s ↦ f s * Q) C := by
      refine Cycle.integral_congr fun s hs ↦ ?_
      have hs_res := Cycle.isIn_iff.mp hC.isIn_resolventSet hs
      have heq := (R_op.intertwines_iff_comp_resolvent_eq hs_res hs_res).mp hRop_Q
      simpa only [f, ContinuousLinearMap.mul_def] using heq
    have hint : Q * Cycle.integral f C = Cycle.integral f C * Q := by
      change ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Q (Cycle.integral f C) =
        (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Q (Cycle.integral f C)
      rw [hL, hR, hcongr]
    have hP_def : P_R = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral f C := by
      dsimp only [P_R, f]
      rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
      refine congrArg _ (Cycle.integral_congr fun s _ ↦ one_smul ℂ _)
    rw [hP_def, mul_smul_comm, smul_mul_assoc, hint]
  have hR_SA : IsSelfAdjoint R := hA.isSelfAdjoint_resolvent hMz (by simp)
  have hRop_SA : IsSelfAdjoint R_op := LinearPMap.isSelfAdjoint_toPMap_top hR_SA
  have hPR_comm : P_R * R = R * P_R := by
    have hz_i : Complex.I ∈ R_op.resolventSet := hRop_SA.I_mem_resolventSet
    have hcomm := LinearPMap.rieszProjection_comm_resolvent hC.isIn_resolventSet hz_i
    have hIR : R_op.Intertwines R_op P_R := LinearPMap.intertwines_of_comp_eq_of_isResolventAt
      (R_op.isResolventAt_resolvent hz_i) (R_op.isResolventAt_resolvent hz_i)
      (by simpa only [P_R, R_op, R, C, z₀, w₀, ContinuousLinearMap.mul_def] using hcomm)
    exact (ContinuousLinearMap.intertwines_toPMap_top_iff R R P_R).mp hIR
  have hMinv_res : ((-(M⁻¹) : ℝ) : ℂ) ∈ R_op.resolventSet := by
    have hmem : ((-(M⁻¹) : ℝ) : ℂ) ∈ frontier (Complex.Rectangle z₀ w₀) := by
      rw [Complex.frontier_rectangle]
      refine Or.inr (Complex.mem_reProdIm.mpr ⟨Or.inr (by simp [w₀]), ?_⟩)
      rw [Complex.ofReal_im, mem_uIcc]
      exact Or.inl ⟨by simp [z₀], by simp [w₀]⟩
    have htr := hC.isIn_resolventSet
    rw [Cycle.isIn_iff, _root_.Polygon.trace_contourCycle, Complex.boundary_rectPolygon] at htr
    exact htr hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp R_op.isOpen_resolventSet _ hMinv_res
  let M_R := LinearMap.range P_R.toLinearMap
  let N_R := LinearMap.ker P_R.toLinearMap
  have _ : CompleteSpace M_R := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  have _ : CompleteSpace N_R := (R_op.isClosed_ker_rieszProjection C).completeSpace_coe
  have hM_ub : ∀ u : M_R, RCLike.re ⟪(u : H), R (u : H)⟫_ℂ ≤ -(M⁻¹ + ε) * ‖(u : H)‖ ^ 2 := by
    intro u
    let S := R_op.spectralPartOnRange hC
    have hS_SA : IsSelfAdjoint S := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪(S x : H), (y : H)⟫_ℂ = ⟪(x : H), (S y : H)⟫_ℂ
      rw [LinearPMap.coe_spectralPartOnRange_apply, LinearPMap.coe_spectralPartOnRange_apply]
      change ⟪R (x : H), (y : H)⟫_ℂ = ⟪(x : H), R (y : H)⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hR_SA]
    let negS_op := (-S).toLinearMap.toPMap ⊤
    have hnegS_SA : IsSelfAdjoint negS_op := LinearPMap.isSelfAdjoint_toPMap_top hS_SA.neg
    have hnegS_lb : negS_op.HasLowerBound (M⁻¹ + ε) := by
      refine hasLowerBound_of_forall_realSpectrum hnegS_SA fun r hr ↦ ?_
      have hr' : ((-r : ℝ) : ℂ) ∈ R_op.spectrum ∩ Complex.Rectangle z₀ w₀ := by
        rw [← LinearPMap.spectrum_toPMap_spectralPartOnRange hC,
          ContinuousLinearMap.spectrum_toPMap_top]
        rw [ContinuousLinearMap.spectrum_toPMap_top] at hr
        simpa only [S, Complex.ofReal_neg] using
          (mem_spectrum_neg_iff_mem_spectrum S (r : ℂ)).mp hr
      have hre_le : -r ≤ -(M⁻¹) := by
        have hmem := (Complex.mem_reProdIm.mp hr'.2).1
        rw [mem_uIcc] at hmem
        rcases hmem with ⟨_, h1⟩ | ⟨h1, h2⟩
        · simpa [w₀] using h1
        · exfalso
          have hMinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
          have hzw : w₀.re ≤ (-r : ℝ) := by simpa [w₀] using h1
          have hzr : (-r : ℝ) ≤ z₀.re := by simpa [z₀] using h2
          have hle : w₀.re ≤ z₀.re := hzw.trans hzr
          simp only [w₀, z₀, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
            Complex.sub_re, sub_zero] at hle
          linarith [hMinv_le]
      have hnot_ball : ((-r : ℝ) : ℂ) ∉ Metric.ball ((-(M⁻¹) : ℝ) : ℂ) ε := fun hb ↦
        (R_op.mem_spectrum_iff _).mp hr'.1 (hball hb)
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, not_lt] at hnot_ball
      have habs : r - M⁻¹ = |(-r) - (-(M⁻¹))| := by
        rw [abs_of_nonpos (by linarith)]; ring
      linarith
    have hu_lb := hnegS_lb ⟨u, Submodule.mem_top⟩
    change (M⁻¹ + ε) * ‖(u : M_R)‖ ^ 2 ≤ RCLike.re ⟪(u : M_R), -S u⟫_ℂ at hu_lb
    have hre_eq : RCLike.re ⟪(u : M_R), -S u⟫_ℂ = -RCLike.re ⟪(u : H), R (u : H)⟫_ℂ := by
      change (⟪u, -S u⟫_ℂ).re = -(⟪(u : H), R (u : H)⟫_ℂ).re
      rw [inner_neg_right, Complex.neg_re]
      congr 1
      change (⟪(u : H), (S u : H)⟫_ℂ).re = _
      rw [LinearPMap.coe_spectralPartOnRange_apply]
      rfl
    rw [hre_eq] at hu_lb
    change (M⁻¹ + ε) * ‖(u : H)‖ ^ 2 ≤ -RCLike.re ⟪(u : H), R (u : H)⟫_ℂ at hu_lb
    change RCLike.re ⟪(u : H), R (u : H)⟫_ℂ ≤ _
    linarith
  have hN_lb : ∀ v : N_R, (-M⁻¹ + ε) * ‖(v : H)‖ ^ 2 ≤ RCLike.re ⟪(v : H), R (v : H)⟫_ℂ := by
    intro v
    have hR_inv : ∀ y : N_R, R (y : H) ∈ N_R := fun y ↦ by
      change P_R (R (y : H)) = 0
      rw [← mul_apply_eq_comp, hPR_comm, mul_apply_eq_comp, show P_R (y : H) = 0 from y.2,
        map_zero]
    let R_N : N_R →L[ℂ] N_R := (R.comp N_R.subtypeL).codRestrict N_R hR_inv
    have hR_N_SA : IsSelfAdjoint R_N := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪R (x : H), (y : H)⟫_ℂ = ⟪(x : H), R (y : H)⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hR_SA]
    let R_N_op := R_N.toLinearMap.toPMap ⊤
    have hRN_op_SA : IsSelfAdjoint R_N_op := LinearPMap.isSelfAdjoint_toPMap_top hR_N_SA
    have hRN_eq : R_N_op = R_op.spectralPartOnKer hC.isIn_resolventSet := by
      refine LinearPMap.ext ?_ fun x hx1 hx2 ↦ Subtype.ext ?_
      · ext x
        exact ⟨fun _ ↦ (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
            (by simp),
          fun _ ↦ Submodule.mem_top⟩
      · change R (x : H) = ((R_op.spectralPartOnKer hC.isIn_resolventSet ⟨x, hx2⟩ : N_R) : H)
        rw [LinearPMap.coe_spectralPartOnKer_apply]
        rfl
    have hN_spec : R_N_op.HasLowerBound (-M⁻¹ + ε) := by
      refine hasLowerBound_of_forall_realSpectrum hRN_op_SA fun r hr ↦ ?_
      rw [hRN_eq, LinearPMap.spectrum_spectralPartOnKer hC] at hr
      have hnot_ball : (r : ℂ) ∉ Metric.ball ((-(M⁻¹) : ℝ) : ℂ) ε := fun hb ↦
        (R_op.mem_spectrum_iff _).mp hr.1 (hball hb)
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, not_lt] at hnot_ball
      by_contra hlt
      push Not at hlt
      have hr_le : r ≤ -(M⁻¹) - ε := by
        rcases le_or_gt r (-(M⁻¹)) with h1 | h1
        · rw [abs_of_nonpos (by linarith)] at hnot_ball; linarith
        · exfalso; rw [abs_of_pos (by linarith)] at hnot_ball; linarith
      have hr_neg : r < 0 := by linarith [inv_pos.mpr hMpos]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_neg.ne
      have hA_spec : ((-M : ℝ) : ℂ) - (r : ℂ)⁻¹ ∈ A.spectrum := by
        rw [A.mem_spectrum_iff]
        intro hres
        have hnot := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hMz hr_ne).mpr hres
        exact hnot (by simpa only [R, ContinuousLinearMap.spectrum_toPMap_top] using hr.1)
      have hA_val : ((-M : ℝ) : ℂ) - (r : ℂ)⁻¹ = ((-M - r⁻¹ : ℝ) : ℂ) := by push_cast; ring
      have hB_le := hA.hasLowerBound_imp_bddBelow_realSpectrum hB (-M - r⁻¹) (hA_val ▸ hA_spec)
      have hinv_le : r⁻¹ ≤ -1 := by linarith
      have hm1_le_r : -1 ≤ r := by
        have hmul : -r ≤ 1 := by
          calc -r = (-r) * 1 := (mul_one _).symm
            _ ≤ (-r) * (-r⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ = 1 := by field_simp [hr_neg.ne]
        linarith
      have hrect : (r : ℂ) ∈ Complex.Rectangle z₀ w₀ := by
        rw [Complex.Rectangle, Complex.mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im, mem_uIcc,
          mem_uIcc]
        exact ⟨Or.inl ⟨by simp [z₀]; linarith, by simp [w₀]; linarith⟩,
          Or.inl ⟨by simp [z₀], by simp [w₀]⟩⟩
      exact hr.2 ⟨hr.1, hrect⟩
    have hv_lb := hN_spec ⟨v, Submodule.mem_top⟩
    change (-M⁻¹ + ε) * ‖(v : H)‖ ^ 2 ≤ RCLike.re ⟪(v : H), R (v : H)⟫_ℂ at hv_lb
    exact hv_lb
  have hQ_range_est : ∀ y ∈ LinearMap.range Q.toLinearMap,
      RCLike.re ⟪y, R y⟫_ℂ ≤ -(M⁻¹) * ‖y‖ ^ 2 := by
    rintro y ⟨x, hx⟩
    let u := R y
    have hu_dom : u ∈ A.domain := A.resolvent_mem_domain hMz y
    have hy_eq : ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ = y := A.smul_sub_apply_resolvent hMz y
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P_A.diag u) :=
      (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA u).mp hu_dom
    have hint1 : Integrable (fun t : ℝ ↦ t) (P_A.diag u) :=
      (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; change |t| ≤ t ^ 2 + 1; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
    have hAint_eq : ⟪u, A ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂(P_A.diag u) :=
      LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA ⟨u, hu_dom⟩
    have hre_A : RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, t ∂(P_A.diag u) := by
      have hre : (∫ t : ℝ, (t : ℂ) ∂(P_A.diag u)).re = ∫ t : ℝ, t ∂(P_A.diag u) := by
        simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
      rw [RCLike.re_to_complex, hAint_eq, hre]
    have hy_norm_sq : ‖y‖ ^ 2 = ∫ t : ℝ, (M + t) ^ 2 ∂(P_A.diag u) := by
      have hAsq := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨u, hu_dom⟩
      have hre_neg : RCLike.re ⟪((-M : ℝ) : ℂ) • u, A ⟨u, hu_dom⟩⟫_ℂ =
          -M * ∫ t : ℝ, t ∂(P_A.diag u) := by
        rw [inner_smul_left, RCLike.re_to_complex, conj_ofReal, Complex.re_ofReal_mul, ← hre_A]
        simp
      have hy_eq' : y = ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ := hy_eq.symm
      rw [hy_eq', @norm_sub_sq ℂ, hAsq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, hre_neg]
      have h1 : M ^ 2 * ‖u‖ ^ 2 = ∫ _ : ℝ, M ^ 2 ∂(P_A.diag u) := by
        rw [integral_const, smul_eq_mul, P_A.diag_real_univ, mul_comm]
      have hint_a : Integrable (fun t : ℝ ↦ M ^ 2 + 2 * M * t) (P_A.diag u) :=
        (integrable_const (M ^ 2)).add (hint1.const_mul (2 * M))
      have h2 : (fun t : ℝ ↦ (M + t) ^ 2) = fun t ↦ (M ^ 2 + 2 * M * t) + t ^ 2 := by
        ext t; ring
      rw [h2, integral_add (f := fun t ↦ M ^ 2 + 2 * M * t) (g := fun t ↦ t ^ 2) hint_a hint2,
        integral_add (f := fun _ ↦ M ^ 2) (g := fun t ↦ 2 * M * t)
          (integrable_const (M ^ 2)) (hint1.const_mul (2 * M)),
        integral_const_mul, ← h1]
      dsimp only [P_A]
      ring
    have hinner_eq : RCLike.re ⟪y, R y⟫_ℂ = ∫ t : ℝ, (-M - t) ∂(P_A.diag u) := by
      have hy_eq' : y = ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ := hy_eq.symm
      have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
        rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq (𝕜 := ℂ) u
      change RCLike.re ⟪y, u⟫_ℂ = _
      rw [hy_eq', inner_sub_left, map_sub, inner_smul_left, RCLike.re_to_complex, conj_ofReal,
        Complex.re_ofReal_mul, huu,
        show RCLike.re ⟪A ⟨u, hu_dom⟩, u⟫_ℂ = RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ by
          rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re, RCLike.re_to_complex],
        hre_A]
      have h1 : -M * ‖u‖ ^ 2 = ∫ _ : ℝ, -M ∂(P_A.diag u) := by
        rw [integral_const, smul_eq_mul, P_A.diag_real_univ, mul_comm]
      rw [h1, ← integral_sub (integrable_const (-M)) hint1]
    have hQu : Q u = u := by
      have hQy : Q y = y := by
        have hx' : Q x = y := hx
        rw [← hx', ← mul_apply_eq_comp, P_A.proj_idem]
      dsimp only [u]; rw [← mul_apply_eq_comp, hQR_comm, mul_apply_eq_comp, hQy]
    have hae_lt : ∀ᵐ t ∂(P_A.diag u), t < 0 := by
      have hcompl : P_A.proj (Iio 0)ᶜ measurableSet_Iio.compl u = 0 := by
        rw [P_A.proj_compl (Iio 0) measurableSet_Iio, sub_apply, ContinuousLinearMap.id_apply, hQu,
          sub_self]
      have h0 : (P_A.diag u) (Iio 0)ᶜ = 0 := by
        have hsq := congrArg (fun z : H ↦ ‖z‖ ^ 2) hcompl
        rw [P_A.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hsq.resolve_right (measure_ne_top _ _)
      rw [ae_iff]; exact h0
    have hae_lb : ∀ᵐ t ∂(P_A.diag u), -B ≤ t := by
      have hdisj : Disjoint (Iio (-B)) (Complex.ofReal ⁻¹' A.spectrum) :=
        disjoint_left.mpr fun t ht hspec ↦ (A.mem_spectrum_iff _).mp hspec
          (LinearPMap.HasLowerBound.ofReal_mem_resolventSet hB hA ht)
      have hP0 := LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Iio
        hdisj
      have h0 : (P_A.diag u) (Iio (-B)) = 0 := by
        have hsq := congrArg (fun z : H ↦ ‖z‖ ^ 2) (DFunLike.congr_fun hP0 u)
        rw [P_A.norm_sq_proj_apply, zero_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hsq.resolve_right (measure_ne_top _ _)
      rw [ae_iff]; exact measure_mono_null (fun t ht ↦ not_le.mp ht) h0
    have hint_lhs : Integrable (fun t : ℝ ↦ -M - t) (P_A.diag u) :=
      (integrable_const (-M)).sub hint1
    have hint_rhs : Integrable (fun t : ℝ ↦ -(M⁻¹) * (M + t) ^ 2) (P_A.diag u) := by
      have heq : (fun t : ℝ ↦ -(M⁻¹) * (M + t) ^ 2) =
          fun t ↦ -(M⁻¹) * ((M ^ 2 + 2 * M * t) + t ^ 2) := by ext t; ring
      rw [heq]; exact (((integrable_const _).add (hint1.const_mul _)).add hint2).const_mul _
    rw [hinner_eq, hy_norm_sq, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hae_lt, hae_lb] with t ht_lt ht_lb
    have hpos1 : 0 ≤ M + t := by linarith
    have hle1 : M + t ≤ M := by linarith
    have hsq : (M + t) ^ 2 ≤ M * (M + t) := by nlinarith
    have hdiv : M⁻¹ * (M + t) ^ 2 ≤ M + t := by
      calc M⁻¹ * (M + t) ^ 2 ≤ M⁻¹ * (M * (M + t)) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = M + t := by field_simp [hMpos.ne']
    linarith
  have hQ_ker_est : ∀ y ∈ LinearMap.ker Q.toLinearMap,
      -(M⁻¹) * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, R y⟫_ℂ := by
    intro y hy
    let u := R y
    have hu_dom : u ∈ A.domain := A.resolvent_mem_domain hMz y
    have hy_eq : ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ = y := A.smul_sub_apply_resolvent hMz y
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P_A.diag u) :=
      (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA u).mp hu_dom
    have hint1 : Integrable (fun t : ℝ ↦ t) (P_A.diag u) :=
      (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; change |t| ≤ t ^ 2 + 1; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
    have hAint_eq : ⟪u, A ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂(P_A.diag u) :=
      LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA ⟨u, hu_dom⟩
    have hre_A : RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ = ∫ t : ℝ, t ∂(P_A.diag u) := by
      have hre : (∫ t : ℝ, (t : ℂ) ∂(P_A.diag u)).re = ∫ t : ℝ, t ∂(P_A.diag u) := by
        simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
      rw [RCLike.re_to_complex, hAint_eq, hre]
    have hy_norm_sq : ‖y‖ ^ 2 = ∫ t : ℝ, (M + t) ^ 2 ∂(P_A.diag u) := by
      have hAsq := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨u, hu_dom⟩
      have hre_neg : RCLike.re ⟪((-M : ℝ) : ℂ) • u, A ⟨u, hu_dom⟩⟫_ℂ =
          -M * ∫ t : ℝ, t ∂(P_A.diag u) := by
        rw [inner_smul_left, RCLike.re_to_complex, conj_ofReal, Complex.re_ofReal_mul, ← hre_A]
        simp
      have hy_eq' : y = ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ := hy_eq.symm
      rw [hy_eq', @norm_sub_sq ℂ, hAsq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, hre_neg]
      have h1 : M ^ 2 * ‖u‖ ^ 2 = ∫ _ : ℝ, M ^ 2 ∂(P_A.diag u) := by
        rw [integral_const, smul_eq_mul, P_A.diag_real_univ, mul_comm]
      have hint_a : Integrable (fun t : ℝ ↦ M ^ 2 + 2 * M * t) (P_A.diag u) :=
        (integrable_const (M ^ 2)).add (hint1.const_mul (2 * M))
      have h2 : (fun t : ℝ ↦ (M + t) ^ 2) = fun t ↦ (M ^ 2 + 2 * M * t) + t ^ 2 := by
        ext t; ring
      rw [h2, integral_add (f := fun t ↦ M ^ 2 + 2 * M * t) (g := fun t ↦ t ^ 2) hint_a hint2,
        integral_add (f := fun _ ↦ M ^ 2) (g := fun t ↦ 2 * M * t)
          (integrable_const (M ^ 2)) (hint1.const_mul (2 * M)),
        integral_const_mul, ← h1]
      dsimp only [P_A]
      ring
    have hinner_eq : RCLike.re ⟪y, R y⟫_ℂ = ∫ t : ℝ, (-M - t) ∂(P_A.diag u) := by
      have hy_eq' : y = ((-M : ℝ) : ℂ) • u - A ⟨u, hu_dom⟩ := hy_eq.symm
      have huu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
        rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq (𝕜 := ℂ) u
      change RCLike.re ⟪y, u⟫_ℂ = _
      rw [hy_eq', inner_sub_left, map_sub, inner_smul_left, RCLike.re_to_complex, conj_ofReal,
        Complex.re_ofReal_mul, huu,
        show RCLike.re ⟪A ⟨u, hu_dom⟩, u⟫_ℂ = RCLike.re ⟪u, A ⟨u, hu_dom⟩⟫_ℂ by
          rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re, RCLike.re_to_complex],
        hre_A]
      have h1 : -M * ‖u‖ ^ 2 = ∫ _ : ℝ, -M ∂(P_A.diag u) := by
        rw [integral_const, smul_eq_mul, P_A.diag_real_univ, mul_comm]
      rw [h1, ← integral_sub (integrable_const (-M)) hint1]
    have hQu : Q u = 0 := by
      have hQy : Q y = 0 := hy
      dsimp only [u]; rw [← mul_apply_eq_comp, hQR_comm, mul_apply_eq_comp, hQy, map_zero]
    have hae_ge : ∀ᵐ t ∂(P_A.diag u), 0 ≤ t := by
      have h0 : (P_A.diag u) (Iio 0) = 0 := by
        have hsq := congrArg (fun z : H ↦ ‖z‖ ^ 2) hQu
        rw [P_A.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hsq.resolve_right (measure_ne_top _ _)
      rw [ae_iff]; exact measure_mono_null (fun t ht ↦ not_le.mp ht) h0
    have hint_lhs : Integrable (fun t : ℝ ↦ -(M⁻¹) * (M + t) ^ 2) (P_A.diag u) := by
      have heq : (fun t : ℝ ↦ -(M⁻¹) * (M + t) ^ 2) =
          fun t ↦ -(M⁻¹) * ((M ^ 2 + 2 * M * t) + t ^ 2) := by ext t; ring
      rw [heq]; exact (((integrable_const _).add (hint1.const_mul _)).add hint2).const_mul _
    have hint_rhs : Integrable (fun t : ℝ ↦ -M - t) (P_A.diag u) :=
      (integrable_const (-M)).sub hint1
    rw [hinner_eq, hy_norm_sq, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hae_ge] with t ht
    have hsq : M * (M + t) ≤ (M + t) ^ 2 := by nlinarith
    have hdiv : M + t ≤ M⁻¹ * (M + t) ^ 2 := by
      calc M + t = M⁻¹ * (M * (M + t)) := by field_simp [hMpos.ne']
        _ ≤ M⁻¹ * (M + t) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hPR_Q : ∀ x : H, P_R (Q x) = Q x := fun x ↦ by
    let v : H := Q x - P_R (Q x)
    have hv_N : v ∈ N_R := by
      change P_R (Q x - P_R (Q x)) = 0
      rw [map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
    have hv_Q : v ∈ LinearMap.range Q.toLinearMap := by
      refine ⟨x - P_R x, ?_⟩
      change Q (x - P_R x) = Q x - P_R (Q x)
      rw [map_sub, ← mul_apply_eq_comp, hQP_comm, mul_apply_eq_comp]
    have h1 : (-M⁻¹ + ε) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, R v⟫_ℂ := hN_lb ⟨v, hv_N⟩
    have h2 : RCLike.re ⟪v, R v⟫_ℂ ≤ -M⁻¹ * ‖v‖ ^ 2 := hQ_range_est v hv_Q
    have hεv : ε * ‖v‖ ^ 2 ≤ 0 := by linarith
    have hv_sq : ‖v‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hεv hε) (sq_nonneg _)
    have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
    exact (sub_eq_zero.mp hv0).symm
  have hQ_PR : ∀ x : H, Q (P_R x) = P_R x := fun x ↦ by
    let w : H := P_R x - Q (P_R x)
    have hw_M : w ∈ M_R := by
      refine ⟨x - Q x, ?_⟩
      change P_R (x - Q x) = P_R x - Q (P_R x)
      rw [map_sub, ← mul_apply_eq_comp, ← hQP_comm, mul_apply_eq_comp]
    have hw_ker : w ∈ LinearMap.ker Q.toLinearMap := by
      change Q (P_R x - Q (P_R x)) = 0
      rw [map_sub, ← mul_apply_eq_comp Q Q (P_R x), P_A.proj_idem, sub_self]
    have h1 : RCLike.re ⟪w, R w⟫_ℂ ≤ -(M⁻¹ + ε) * ‖w‖ ^ 2 := hM_ub ⟨w, hw_M⟩
    have h2 : -M⁻¹ * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, R w⟫_ℂ := hQ_ker_est w hw_ker
    have hεw : ε * ‖w‖ ^ 2 ≤ 0 := by linarith
    have hw_sq : ‖w‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hεw hε) (sq_nonneg _)
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
    exact (sub_eq_zero.mp hw0).symm
  ext y; constructor
  · rintro ⟨x, rfl⟩; exact ⟨P_R x, hQ_PR x⟩
  · rintro ⟨x, rfl⟩; exact ⟨Q x, hPR_Q x⟩

/-! ### 3. Morse-Index Continuation and Resolvent Difference Bounds -/

private lemma hasMorseIndex_iff_range_rieszProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B M : ℝ} (hB0 : 0 ≤ B) (hB : A.HasLowerBound (-B)) (hz0 : (0 : ℂ) ∈ A.resolventSet)
    (hM : B + 1 ≤ M) (k : ℕ) :
    let R_op := (A.resolvent ((-M : ℝ) : ℂ)).toLinearMap.toPMap ⊤
    let z₀ : ℂ := (-2 : ℝ) - Complex.I
    let w₀ : ℂ := (-(M⁻¹) : ℝ) + Complex.I
    let C := (Complex.rectPolygon z₀ w₀).contourCycle
    HasMorseIndex A hA k ↔
      FiniteDimensional ℂ (LinearMap.range (R_op.rieszProjection C).toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range (R_op.rieszProjection C).toLinearMap) = k := by
  dsimp only
  rw [hasMorseIndex_iff_finiteDimensional_finrank,
    range_rieszProjection_resolvent_eq_range_proj_Iio hA hB0 hB hz0 hM]

/-- Constancy of `HasMorseIndex` along connected parameter sets under norm-resolvent continuity,
locally uniform lower semiboundedness, and `0 ∈ ρ(A(l))`. -/
theorem hasMorseIndex_const_of_resolvent_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : Set ℝ} (hs : IsPreconnected s)
    {l₀ : ℝ} (hl₀ : l₀ ∈ s) {A : ℝ → H →ₗ.[ℂ] H} (hSA : ∀ l ∈ s, IsSelfAdjoint (A l))
    {k : ℕ} (hm₀ : HasMorseIndex (A l₀) (hSA l₀ hl₀) k)
    (hloc : ∀ l ∈ s, ∃ (B M : ℝ), 0 ≤ B ∧ B + 1 ≤ M ∧
      (∀ᶠ x in 𝓝[s] l, (A x).HasLowerBound (-B) ∧ (0 : ℂ) ∈ (A x).resolventSet) ∧
      Tendsto (fun x ↦ (A x).resolvent ((-M : ℝ) : ℂ)) (𝓝[s] l)
        (𝓝 ((A l).resolvent ((-M : ℝ) : ℂ)))) :
    ∀ l (hl : l ∈ s), HasMorseIndex (A l) (hSA l hl) k := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  let S : Set s := {x : s | HasMorseIndex (A x) (hSA x x.2) k}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨B, M, hB0, hM, hbd, htend⟩ := hloc x x.2
    have hl_bd : (A x).HasLowerBound (-B) ∧ (0 : ℂ) ∈ (A x).resolventSet :=
      hbd.self_of_nhdsWithin x.2
    let z₀ : ℂ := (-2 : ℝ) - Complex.I
    let w₀ : ℂ := (-(M⁻¹) : ℝ) + Complex.I
    let C := (Complex.rectPolygon z₀ w₀).contourCycle
    let R : ℝ → (H →L[ℂ] H) := fun y ↦ (A y).resolvent ((-M : ℝ) : ℂ)
    let P : ℝ → (H →L[ℂ] H) := fun y ↦ ((R y).toLinearMap.toPMap ⊤).rieszProjection C
    have hC_x := rieszCycle_resolvent_at_neg (hSA x x.2) hB0 hl_bd.1 hl_bd.2 hM
    dsimp only at hC_x
    have hP_tend : Tendsto (fun y ↦ P y) (𝓝[s] x) (𝓝 (P x)) :=
      ContinuousLinearMap.tendsto_rieszProjection_of_tendsto htend
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
          (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff (R x) z).mp
            (TauCeti.Contour.Cycle.isIn_iff.mp hC_x.isIn_resolventSet hz))
    have hnorm_ev : ∀ᶠ y in 𝓝[s] x, ‖P x - P y‖ < 1 := by
      have hball : Metric.ball (P x) 1 ∈ 𝓝 (P x) := Metric.ball_mem_nhds _ zero_lt_one
      filter_upwards [hP_tend.eventually hball] with y hy
      rwa [dist_comm, dist_eq_norm] at hy
    have hcyc_ev := ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto htend hC_x
    have hx_rng := (hasMorseIndex_iff_range_rieszProjection (hSA x x.2) hB0 hl_bd.1 hl_bd.2
      hM k).mp hx
    have hev : ∀ᶠ y in 𝓝[s] x, ∀ hy_s : y ∈ s, HasMorseIndex (A y) (hSA y hy_s) k := by
      filter_upwards [hbd, hcyc_ev, hnorm_ev] with y hy_bd hy_cyc hy_lt hy_s
      have hres := finiteDimensional_finrank_of_idempotent_norm_sub_lt_one
        (LinearPMap.rieszProjection_mul_self hC_x)
        (LinearPMap.rieszProjection_mul_self hy_cyc) hy_lt hx_rng.1
      exact (hasMorseIndex_iff_range_rieszProjection (hSA y hy_s) hB0 hy_bd.1 hy_bd.2 hM k).mpr
        ⟨hres.1, hres.2.trans hx_rng.2⟩
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hev.comap Subtype.val).mono fun y hy ↦ hy y.2
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨B, M, hB0, hM, hbd, htend⟩ := hloc x x.2
    have hl_bd : (A x).HasLowerBound (-B) ∧ (0 : ℂ) ∈ (A x).resolventSet :=
      hbd.self_of_nhdsWithin x.2
    let z₀ : ℂ := (-2 : ℝ) - Complex.I
    let w₀ : ℂ := (-(M⁻¹) : ℝ) + Complex.I
    let C := (Complex.rectPolygon z₀ w₀).contourCycle
    let R : ℝ → (H →L[ℂ] H) := fun y ↦ (A y).resolvent ((-M : ℝ) : ℂ)
    let P : ℝ → (H →L[ℂ] H) := fun y ↦ ((R y).toLinearMap.toPMap ⊤).rieszProjection C
    have hC_x := rieszCycle_resolvent_at_neg (hSA x x.2) hB0 hl_bd.1 hl_bd.2 hM
    dsimp only at hC_x
    have hP_tend : Tendsto (fun y ↦ P y) (𝓝[s] x) (𝓝 (P x)) :=
      ContinuousLinearMap.tendsto_rieszProjection_of_tendsto htend
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
          (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff (R x) z).mp
            (TauCeti.Contour.Cycle.isIn_iff.mp hC_x.isIn_resolventSet hz))
    have hnorm_ev : ∀ᶠ y in 𝓝[s] x, ‖P y - P x‖ < 1 := by
      have hball : Metric.ball (P x) 1 ∈ 𝓝 (P x) := Metric.ball_mem_nhds _ zero_lt_one
      filter_upwards [hP_tend.eventually hball] with y hy
      rwa [dist_eq_norm] at hy
    have hcyc_ev := ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto htend hC_x
    have hev : ∀ᶠ y in 𝓝[s] x, ∀ hy_s : y ∈ s, ¬HasMorseIndex (A y) (hSA y hy_s) k := by
      filter_upwards [hbd, hcyc_ev, hnorm_ev] with y hy_bd hy_cyc hy_lt hy_s hy_m
      have hy_rng := (hasMorseIndex_iff_range_rieszProjection (hSA y hy_s) hB0 hy_bd.1 hy_bd.2
        hM k).mp hy_m
      have hres := finiteDimensional_finrank_of_idempotent_norm_sub_lt_one
        (LinearPMap.rieszProjection_mul_self hy_cyc)
        (LinearPMap.rieszProjection_mul_self hC_x) hy_lt hy_rng.1
      exact hx ((hasMorseIndex_iff_range_rieszProjection (hSA x x.2) hB0 hl_bd.1 hl_bd.2
        hM k).mpr ⟨hres.1, hres.2.trans hy_rng.2⟩)
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hev.comap Subtype.val).mono fun y hy ↦ hy y.2
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = univ := hS_clopen.eq_univ ⟨⟨l₀, hl₀⟩, hm₀⟩
  intro l hl
  have hmem : (⟨l, hl⟩ : s) ∈ S := hS_univ ▸ trivial
  exact hmem

/-- Uniform resolvent norm bound `‖(A + M I)⁻¹‖ ≤ (M - B)⁻¹` when `A ≥ -B` and `B < M`. -/
lemma norm_resolvent_le_inv_sub_of_hasLowerBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B M : ℝ} (hB : A.HasLowerBound (-B)) (hBM : B < M) :
    ((-M : ℝ) : ℂ) ∈ A.resolventSet ∧ ‖A.resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - B)⁻¹ := by
  have hz : ((-M : ℝ) : ℂ) ∈ A.resolventSet :=
    LinearPMap.HasLowerBound.ofReal_mem_resolventSet hB hA (show (-M : ℝ) < -B by linarith)
  refine ⟨hz, hA.norm_resolvent_le_of_norm_le (c := M - B) (by linarith) fun x ↦ ?_⟩
  by_cases hx0 : ‖(x : H)‖ = 0
  · simp [hx0]
  have hx_pos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  have hlb := hB x
  change -B * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re at hlb
  have hre_id : -(⟪(x : H), ((-M : ℝ) : ℂ) • (x : H) - A x⟫_ℂ).re =
      M * ‖(x : H)‖ ^ 2 + (⟪(x : H), A x⟫_ℂ).re := by
    have hx_re : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := by
      rw [← RCLike.re_to_complex]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
    rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul, hx_re]
    ring
  have hle_sq : (M - B) * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖((-M : ℝ) : ℂ) • (x : H) - A x‖ := by
    calc (M - B) * ‖(x : H)‖ ^ 2 ≤ M * ‖(x : H)‖ ^ 2 + (⟪(x : H), A x⟫_ℂ).re := by linarith
      _ = -(⟪(x : H), ((-M : ℝ) : ℂ) • (x : H) - A x⟫_ℂ).re := hre_id.symm
      _ ≤ ‖⟪(x : H), ((-M : ℝ) : ℂ) • (x : H) - A x⟫_ℂ‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖(x : H)‖ * ‖((-M : ℝ) : ℂ) • (x : H) - A x‖ := norm_inner_le_norm _ _
  have hmul : (M - B) * ‖(x : H)‖ * ‖(x : H)‖ ≤ ‖((-M : ℝ) : ℂ) • (x : H) - A x‖ * ‖(x : H)‖ := by
    linarith [sq (‖(x : H)‖)]
  exact le_of_mul_le_mul_right hmul hx_pos

/-- Domain-disjoint second resolvent difference bound for bounded perturbations `B +ᵥ T` with
varying base resolvents `T₁, T₀`. -/
lemma norm_resolvent_vadd_sub_resolvent_vadd_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T₁ T₀ : H →ₗ.[ℂ] H} {B₁ B₀ : H →L[ℂ] H} {z : ℂ}
    (hres₁ : z ∈ (B₁.toLinearMap +ᵥ T₁).resolventSet)
    (hres₀ : z ∈ (B₀.toLinearMap +ᵥ T₀).resolventSet)
    (hT₁ : z ∈ T₁.resolventSet) (hT₀ : z ∈ T₀.resolventSet) :
    let R₁ := (B₁.toLinearMap +ᵥ T₁).resolvent z
    let R₀ := (B₀.toLinearMap +ᵥ T₀).resolvent z
    let S₁ := T₁.resolvent z
    let S₀ := T₀.resolvent z
    ‖R₁ - R₀‖ ≤ (‖S₁ - S₀‖ + ‖R₁‖ * (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖)) *
      (1 + ‖B₀‖ * ‖R₀‖) := by
  intro R₁ R₀ S₁ S₀
  refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
  let u := R₀ y
  let w := y + B₀ u
  have hu_vadd : u ∈ (B₀.toLinearMap +ᵥ T₀).domain :=
    LinearPMap.resolvent_mem_domain hres₀ y
  have hu_T₀ : u ∈ T₀.domain := by
    rwa [LinearPMap.vadd_domain] at hu_vadd
  have hsmul_u : z • u - T₀ ⟨u, hu_T₀⟩ = w := by
    have h0 := LinearPMap.smul_sub_apply_resolvent hres₀ y
    change z • u - (B₀.toLinearMap +ᵥ T₀) ⟨u, hu_vadd⟩ = y at h0
    rw [LinearPMap.vadd_apply] at h0
    change z • u - (B₀ u + T₀ ⟨u, hu_T₀⟩) = y at h0
    dsimp only [w]
    rw [← h0]; abel
  have hS₀w : S₀ w = u := by
    rw [← hsmul_u]
    exact LinearPMap.resolvent_smul_sub_apply hT₀ ⟨u, hu_T₀⟩
  let v := S₁ w
  have hv_T₁ : v ∈ T₁.domain := LinearPMap.resolvent_mem_domain hT₁ w
  have hv_vadd : v ∈ (B₁.toLinearMap +ᵥ T₁).domain := by
    rwa [LinearPMap.vadd_domain]
  have hsmul_v : z • v - (B₁.toLinearMap +ᵥ T₁) ⟨v, hv_vadd⟩ = y - (B₁ v - B₀ u) := by
    have h1 := LinearPMap.smul_sub_apply_resolvent hT₁ w
    change z • v - T₁ ⟨v, hv_T₁⟩ = w at h1
    rw [LinearPMap.vadd_apply]
    change z • v - (B₁ v + T₁ ⟨v, hv_T₁⟩) = y - (B₁ v - B₀ u)
    dsimp only [w] at h1
    calc z • v - (B₁ v + T₁ ⟨v, hv_T₁⟩)
        = (z • v - T₁ ⟨v, hv_T₁⟩) - B₁ v := by abel
      _ = (y + B₀ u) - B₁ v := by rw [h1]
      _ = y - (B₁ v - B₀ u) := by abel
  have hv_diff : R₁ y - v = R₁ (B₁ v - B₀ u) := by
    have h2 := LinearPMap.resolvent_smul_sub_apply hres₁ ⟨v, hv_vadd⟩
    rw [hsmul_v, map_sub] at h2
    change R₁ y - R₁ (B₁ v - B₀ u) = v at h2
    nth_rw 1 [← h2]; abel
  have hsplit : R₁ y - R₀ y = (S₁ - S₀) w + R₁ (B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w)) := by
    have hvu : v - u = (S₁ - S₀) w := by rw [← hS₀w]; rfl
    have hBdiff : B₁ v - B₀ u = B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w) := by
      rw [← hvu, hS₀w, map_sub, sub_apply]; abel
    rw [show R₁ y - R₀ y = (v - u) + (R₁ y - v) from by dsimp only [u]; abel, hv_diff, hvu,
      hBdiff]
  have hw_norm : ‖w‖ ≤ (1 + ‖B₀‖ * ‖R₀‖) * ‖y‖ := by
    calc ‖y + B₀ (R₀ y)‖ ≤ ‖y‖ + ‖B₀ (R₀ y)‖ := norm_add_le _ _
      _ ≤ ‖y‖ + ‖B₀‖ * ‖R₀ y‖ := add_le_add (le_refl ‖y‖) (B₀.le_opNorm (R₀ y))
      _ ≤ ‖y‖ + ‖B₀‖ * (‖R₀‖ * ‖y‖) := by gcongr; exact R₀.le_opNorm y
      _ = (1 + ‖B₀‖ * ‖R₀‖) * ‖y‖ := by ring
  have hB_norm : ‖B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w)‖ ≤
      (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖) * ‖w‖ := by
    calc ‖B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w)‖
        ≤ ‖B₁ ((S₁ - S₀) w)‖ + ‖(B₁ - B₀) (S₀ w)‖ := norm_add_le _ _
      _ ≤ ‖B₁‖ * ‖(S₁ - S₀) w‖ + ‖B₁ - B₀‖ * ‖S₀ w‖ :=
          add_le_add (B₁.le_opNorm _) ((B₁ - B₀).le_opNorm _)
      _ ≤ ‖B₁‖ * (‖S₁ - S₀‖ * ‖w‖) + ‖B₁ - B₀‖ * (‖S₀‖ * ‖w‖) := by
          gcongr
          · exact (S₁ - S₀).le_opNorm w
          · exact S₀.le_opNorm w
      _ = (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖) * ‖w‖ := by ring
  calc ‖(R₁ - R₀) y‖ = ‖R₁ y - R₀ y‖ := rfl
    _ = ‖(S₁ - S₀) w + R₁ (B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w))‖ := congrArg norm hsplit
    _ ≤ ‖(S₁ - S₀) w‖ + ‖R₁ (B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w))‖ := norm_add_le _ _
    _ ≤ ‖S₁ - S₀‖ * ‖w‖ + ‖R₁‖ * ‖B₁ ((S₁ - S₀) w) + (B₁ - B₀) (S₀ w)‖ :=
        add_le_add ((S₁ - S₀).le_opNorm _) (R₁.le_opNorm _)
    _ ≤ ‖S₁ - S₀‖ * ‖w‖ + ‖R₁‖ * ((‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖) * ‖w‖) := by
        gcongr
    _ = (‖S₁ - S₀‖ + ‖R₁‖ * (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖)) * ‖w‖ := by ring
    _ ≤ (‖S₁ - S₀‖ + ‖R₁‖ * (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖)) * ((1 + ‖B₀‖ * ‖R₀‖) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hw_norm (by positivity)
    _ = (‖S₁ - S₀‖ + ‖R₁‖ * (‖B₁‖ * ‖S₁ - S₀‖ + ‖B₁ - B₀‖ * ‖S₀‖)) * (1 + ‖B₀‖ * ‖R₀‖) * ‖y‖ := by
        ring

/-- Uniform lower semiboundedness of `T_λ` on `(-∞, -δ]` for `δ > 0`. -/
lemma tricrystalLaplacianExt_hasLowerBound_of_le_neg (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {lam : ℝ} (hlam : lam ≤ -δ) :
    (tricrystalLaplacianExt c lam).HasLowerBound (-((∑ j : Fin 3, |c j|) / δ) ^ 2) := by
  have hlt : lam < 0 := lt_of_le_of_lt hlam (neg_neg_of_pos hδ)
  obtain ⟨_, _, hspec, _, _⟩ := pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg c hc hlt
  have hC_lb : (tricrystalLaplacianExt c lam).complexifyL2.HasLowerBound
      (-((∑ j : Fin 3, |c j|) / δ) ^ 2) := by
    refine hasLowerBound_of_forall_realSpectrum
      (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc lam) fun r hr ↦ ?_
    rw [hspec] at hr
    rcases hr with heq | ⟨s, hs, hsr⟩
    · have hr_eq : r = -((∑ j : Fin 3, |c j|) / lam) ^ 2 := Complex.ofReal_injective heq
      rw [hr_eq, neg_le_neg_iff]
      have hSc : 0 ≤ ∑ j : Fin 3, |c j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (c j)
      have hdiv : ∑ j : Fin 3, |c j| / (-lam) ≤ ∑ j : Fin 3, |c j| / δ := by
        have h1 : (∑ j : Fin 3, |c j|) / (-lam) ≤ (∑ j : Fin 3, |c j|) / δ :=
          div_le_div_of_nonneg_left hSc hδ (by linarith)
        simpa only [← Finset.sum_div] using h1
      rw [show (∑ j : Fin 3, |c j|) / lam = -((∑ j : Fin 3, |c j|) / (-lam)) by ring, neg_sq]
      refine pow_le_pow_left₀ (div_nonneg hSc (by linarith)) ?_ 2
      simpa only [Finset.sum_div] using hdiv
    · have hr_eq : s = r := Complex.ofReal_injective hsr
      have hs0 : 0 ≤ r := hr_eq ▸ hs
      exact (neg_nonpos.mpr (sq_nonneg _)).trans hs0
  intro x
  have hxC := hC_lb ⟨WithLp.toLp 2 (Complexification.ofReal (x : TricrystalL2)),
    mem_complexifyL2_domain_ofReal _ x.2⟩
  simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner,
    WithLp.complexification_norm_sq_eq, real_inner_comm] using hxC

/-- Norm-resolvent continuity of `(T_λ)_ℂ` at `λ₀` for `M > 0` with `λ₀ √M + ∑ |c_j| ≠ 0`. -/
lemma tricrystalLaplacianExt_resolvent_tendsto (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam₀ : ℝ) {M : ℝ} (hM : 0 < M)
    (hden : lam₀ * Real.sqrt M + ∑ j : Fin 3, |c j| ≠ 0) :
    Tendsto (fun lam ↦ (tricrystalLaplacianExt c lam).complexifyL2.resolvent ((-M : ℝ) : ℂ))
      (𝓝 lam₀) (𝓝 ((tricrystalLaplacianExt c lam₀).complexifyL2.resolvent ((-M : ℝ) : ℂ))) := by
  let α : ℝ := Real.sqrt M
  have hα : 0 < α := Real.sqrt_pos.mpr hM
  have hM_eq : -α ^ 2 = -M := by rw [Real.sq_sqrt hM.le]
  let S_c : ℝ := ∑ j : Fin 3, |c j|
  let d : ℝ → ℝ := fun lam ↦ lam * α + S_c
  have hd_cont : Continuous d := (continuous_id.mul continuous_const).add continuous_const
  have hd_ev : ∀ᶠ lam in 𝓝 lam₀, d lam ≠ 0 := hd_cont.continuousAt.eventually_ne hden
  let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c hc α hα)
  let R_neu := tricrystalNeumannResolventCLM c hc α hα
  let K0 : TricrystalL2 →L[ℝ] TricrystalL2 := (innerSL ℝ ψL2).smulRight ψL2
  have hres_eq : ∀ lam : ℝ, d lam ≠ 0 →
      (tricrystalLaplacianExt c lam).complexifyL2.resolvent ((-M : ℝ) : ℂ) =
        -R_neu.complexifyL2 + ((α * d lam)⁻¹ : ℝ) • K0.complexifyL2 := fun lam hd ↦ by
    have hR := isResolventAt_tricrystalLaplacianExt c hc lam α hα hd
    have hRC := isResolventAt_complexifyL2_ofReal hR
    have hreal : -tricrystalExtResolventCLM c hc lam α hα =
        -R_neu + (α * d lam)⁻¹ • K0 := by
      ext1 z
      simp only [neg_apply, tricrystalExtResolventCLM_eq, add_apply, smulRight_apply, smul_apply,
        R_neu, K0, ψL2, d, S_c, neg_add, neg_smul, neg_neg, smul_eq_mul, mul_smul]
    rw [show ((-M : ℝ) : ℂ) = ((-(α ^ 2) : ℝ) : ℂ) by rw [hM_eq],
      LinearPMap.resolvent_eq_of_isResolventAt hRC, hreal,
      ← ContinuousLinearMap.complexifyL2ₗᵢ_apply (T := -R_neu + (α * d lam)⁻¹ • K0),
      map_add, map_neg, map_smul, ContinuousLinearMap.complexifyL2ₗᵢ_apply,
      ContinuousLinearMap.complexifyL2ₗᵢ_apply]
  have htend_rhs : Tendsto (fun lam ↦ -R_neu.complexifyL2 + ((α * d lam)⁻¹ : ℝ) • K0.complexifyL2)
      (𝓝 lam₀)
      (𝓝 (-R_neu.complexifyL2 + ((α * d lam₀)⁻¹ : ℝ) • K0.complexifyL2)) := by
    have hcoeff : ContinuousAt (fun lam : ℝ ↦ (α * d lam)⁻¹) lam₀ :=
      (continuousAt_const.mul hd_cont.continuousAt).inv₀ (mul_ne_zero hα.ne' hden)
    exact tendsto_const_nhds.add (hcoeff.tendsto.smul tendsto_const_nhds)
  rw [← hres_eq lam₀ hden] at htend_rhs
  exact htend_rhs.congr' (hd_ev.mono fun lam hlam ↦ (hres_eq lam hlam).symm)

/-- Operator norm perturbation bound for complexified `potentialCLM`. -/
lemma potentialCLM_complexifyL2_norm_sub_le (V₁ V₀ : Fin 3 → ℝ → ℝ)
    (hVm₁ : ∀ j : Fin 3, AEStronglyMeasurable (V₁ j) (volume.restrict (Ioi 0)))
    (hVb₁ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V₁ j x| ≤ C)
    (hVm₀ : ∀ j : Fin 3, AEStronglyMeasurable (V₀ j) (volume.restrict (Ioi 0)))
    (hVb₀ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V₀ j x| ≤ C)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (Ioi 0), |V₁ j x - V₀ j x| ≤ C) :
    ‖(potentialCLM V₁ hVm₁ hVb₁).complexifyL2 -
        (potentialCLM V₀ hVm₀ hVb₀).complexifyL2‖ ≤ C := by
  rw [← ContinuousLinearMap.complexifyL2ₗᵢ_apply (T := potentialCLM V₁ hVm₁ hVb₁),
    ← ContinuousLinearMap.complexifyL2ₗᵢ_apply (T := potentialCLM V₀ hVm₀ hVb₀),
    ← map_sub, ContinuousLinearMap.complexifyL2ₗᵢ_apply,
    ContinuousLinearMap.norm_complexifyL2]
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    setInt_hl, setInt_hl, ← MeasureTheory.integral_const_mul]
  have hsub_ae : ((((potentialCLM V₁ hVm₁ hVb₁ - potentialCLM V₀ hVm₀ hVb₀) u) j :
      HalfLineL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (V₁ j x - V₀ j x) * ((u j : HalfLineL2) : ℝ → ℝ) x := by
    filter_upwards [ae_hl.mp (Lp.coeFn_sub (potentialCLM V₁ hVm₁ hVb₁ u j)
        (potentialCLM V₀ hVm₀ hVb₀ u j)),
      potentialCLM_apply_ae V₁ hVm₁ hVb₁ u j, potentialCLM_apply_ae V₀ hVm₀ hVb₀ u j] with
        x hs h1 h0
    change (((potentialCLM V₁ hVm₁ hVb₁ u j - potentialCLM V₀ hVm₀ hVb₀ u j : HalfLineL2) :
        ℝ → ℝ) x) = _
    rw [hs, Pi.sub_apply, h1, h0, sub_mul]
  refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
    (((Lp.memLp (u j)).integrable_mul (Lp.memLp (u j))).const_mul _) ?_
  filter_upwards [hsub_ae, hbound j] with x hx hbx
  simp only [RCLike.inner_apply, conj_trivial, hx]
  rw [show ((V₁ j x - V₀ j x) * (u j : ℝ → ℝ) x) * ((V₁ j x - V₀ j x) * (u j : ℝ → ℝ) x) =
    |V₁ j x - V₀ j x| ^ 2 * ((u j : ℝ → ℝ) x * (u j : ℝ → ℝ) x) by rw [sq_abs]; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbx 2) (mul_self_nonneg _)

/-! ### 4. Unique Negative Eigenvalue, Gap, and Symmetric Continuation Helpers -/

private lemma mem_range_proj_Iio_of_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r < 0) {v : H} (hv_dom : v ∈ A.domain) (hv_eig : A ⟨v, hv_dom⟩ = (r : ℂ) • v) :
    v ∈ LinearMap.range
      ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap := by
  set P := A.realSpectralPVM hA
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag v) :=
    (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA v).mp hv_dom
  have hint1 : Integrable (fun t : ℝ ↦ t) (P.diag v) :=
    (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; change |t| ≤ t ^ 2 + 1; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
  have hint_diff : Integrable (fun t : ℝ ↦ t ^ 2 - (2 * r) * t) (P.diag v) := by
    simpa only [Pi.sub_def] using hint2.sub (hint1.const_mul (2 * r))
  have heq : (fun t : ℝ ↦ (t - r) ^ 2) = fun t ↦ (t ^ 2 - (2 * r) * t) + r ^ 2 := by
    ext t; ring
  have hint_sub : Integrable (fun t : ℝ ↦ (t - r) ^ 2) (P.diag v) :=
    heq ▸ hint_diff.add (integrable_const (r ^ 2))
  have hsq : ∫ t : ℝ, (t - r) ^ 2 ∂(P.diag v) = 0 := by
    have h2 := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hA ⟨v, hv_dom⟩
    have h1 := LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hA ⟨v, hv_dom⟩
    have hint_re : ∫ t : ℝ, t ∂(P.diag v) = r * ‖v‖ ^ 2 := by
      have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag v)).re = ∫ t : ℝ, t ∂(P.diag v) := by
        simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
      rw [← hre, ← h1, hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K]
      change ((r : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2).re = r * ‖v‖ ^ 2; norm_cast
    have hint2_val : ∫ t : ℝ, t ^ 2 ∂(P.diag v) = r ^ 2 * ‖v‖ ^ 2 := by
      rw [← h2, hv_eig, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq, integral_add hint_diff (integrable_const (r ^ 2)),
      integral_sub (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ (2 * r) * t)
        hint2 (hint1.const_mul (2 * r)),
      integral_const_mul, integral_const, smul_eq_mul, P.diag_real_univ, hint2_val, hint_re]
    ring
  have hzero_ae : (fun t : ℝ ↦ (t - r) ^ 2) =ᵐ[P.diag v] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ sq_nonneg _) hint_sub).mp hsq
  have hcompl : (P.diag v) (Iio (0 : ℝ))ᶜ = 0 := by
    refine measure_mono_null (fun t (ht : ¬t < 0) ↦ ?_) (ae_iff.mp hzero_ae)
    change ¬(t - r) ^ 2 = 0
    exact pow_ne_zero 2 (sub_ne_zero.mpr (by linarith))
  have hPc : P.proj (Iio (0 : ℝ))ᶜ measurableSet_Iio.compl v = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, P.norm_sq_proj_apply, hcompl, ENNReal.toReal_zero]
  rw [P.proj_compl (Iio 0) measurableSet_Iio, sub_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero] at hPc
  exact ⟨v, hPc.symm⟩

/-- For a self-adjoint operator `A` with Morse index `1`, no essential spectrum in `(-∞, 0]`,
and `0 ∉ σ_p(A)`, `A` admits a unique negative eigenvalue `λ₀ < 0` and satisfies
`σ(A) ⊆ {λ₀} ∪ [r₀, ∞)` for some `r₀ > 0`. -/
theorem morseIndex_one_unique_neg_eigenvalue_and_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hmorse : HasMorseIndex A hA 1)
    (hnd_le : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ A.nonDiscreteSpectrum)
    (hpt0 : (0 : ℂ) ∉ A.pointSpectrum) :
    ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧ (lam₀ : ℂ) ∈ A.spectrum ∧
      A.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  obtain ⟨hfd, hfin⟩ := (hasMorseIndex_iff_finiteDimensional_finrank A hA 1).mp hmorse
  have _ : FiniteDimensional ℂ
      (LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap) := hfd
  have hex_lam : ∃ lam₀ : ℝ, lam₀ < 0 ∧ (lam₀ : ℂ) ∈ A.spectrum := by
    by_contra hnone; push Not at hnone
    have hP0 := LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Iio
      (disjoint_left.mpr hnone)
    have hbot : ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨z, hz⟩ ↦ by rw [← hz, hP0]; rfl
    rw [hbot, finrank_bot] at hfin; exact one_ne_zero hfin.symm
  obtain ⟨lam₀, hlam₀_lt, hlam₀_spec⟩ := hex_lam
  have hdisc0 : (lam₀ : ℂ) ∈ A.discreteSpectrum :=
    (A.discreteSpectrum_union_nonDiscreteSpectrum ▸ hlam₀_spec).resolve_right
      (hnd_le lam₀ hlam₀_lt.le)
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := A.discreteSpectrum_subset_pointSpectrum hdisc0
  have hv₀_rng : (v₀ : H) ∈
      LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap :=
    mem_range_proj_Iio_of_eig hA hlam₀_lt v₀.2 hv₀_eig
  have hv₀_sub_ne : (⟨(v₀ : H), hv₀_rng⟩ :
      LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap) ≠ 0 :=
    fun h ↦ hv₀_ne (congrArg Subtype.val h)
  have hspan : Submodule.span ℂ {(⟨(v₀ : H), hv₀_rng⟩ :
      LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_sub_ne, hfin])
  have huniq : ∀ r : ℝ, r < 0 → (r : ℂ) ∈ A.spectrum → r = lam₀ := fun r hr_lt hr_spec ↦ by
    have hr_disc : (r : ℂ) ∈ A.discreteSpectrum :=
      (A.discreteSpectrum_union_nonDiscreteSpectrum ▸ hr_spec).resolve_right (hnd_le r hr_lt.le)
    obtain ⟨v, hv_ne, hv_eig⟩ := A.discreteSpectrum_subset_pointSpectrum hr_disc
    have hv_rng : (v : H) ∈
        LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap :=
      mem_range_proj_Iio_of_eig hA hr_lt v.2 hv_eig
    have hmem_span : (⟨(v : H), hv_rng⟩ :
        LinearMap.range ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).toLinearMap) ∈
        Submodule.span ℂ {⟨(v₀ : H), hv₀_rng⟩} := hspan ▸ Submodule.mem_top
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hv_eq : (v : H) = α • (v₀ : H) := congrArg Subtype.val hα.symm
    have hsub_eq : v = α • v₀ := Subtype.ext hv_eq
    have hAv1 : A v = (r : ℂ) • (v : H) := hv_eig
    have hAv2 : A v = (lam₀ : ℂ) • (v : H) := by
      calc (A v : H) = A (α • v₀) := congrArg A hsub_eq
        _ = α • A v₀ := A.map_smul α v₀
        _ = α • ((lam₀ : ℂ) • (v₀ : H)) := by rw [hv₀_eig]
        _ = (lam₀ : ℂ) • (α • (v₀ : H)) := smul_comm _ _ _
        _ = (lam₀ : ℂ) • (v : H) := by rw [← hv_eq]
    have hdiff : ((r : ℂ) - (lam₀ : ℂ)) • (v : H) = 0 := by
      rw [sub_smul, ← hAv1, ← hAv2, sub_self]
    have hc0 : (r : ℂ) - (lam₀ : ℂ) = 0 := (smul_eq_zero.mp hdiff).resolve_right hv_ne
    exact Complex.ofReal_injective (sub_eq_zero.mp hc0)
  obtain ⟨r₀, hr₀, hgap⟩ := spectral_gap_of_morseIndex_one hA huniq (hnd_le 0 le_rfl) hpt0
  exact ⟨lam₀, r₀, hlam₀_lt, hr₀, hlam₀_spec, hgap⟩

/-- Resolvent-continuation of Morse index `1` on `symmetricL2Subspace` (`C₁`) along `Iic l₀`
(`l₀ < 0`) for a symmetric Schrödinger family whose potential has the cosine-kink form
`cos(kinkComponent)` with continuous shifts. -/
theorem hasMorseIndex_const_tricrystalSchrodingerSymOp_kinkComponent
    {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    {l₀ : ℝ} (hl₀ : l₀ < 0) (V : ℝ → Fin 3 → ℝ → ℝ) (shift : ℝ → Fin 3 → ℝ)
    (hVm : ∀ l : ℝ, ∀ j : Fin 3, AEStronglyMeasurable (V l j) (volume.restrict (Ioi 0)))
    (hVb : ∀ l : ℝ, ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V l j x| ≤ C)
    (hV₀₁ : ∀ l : ℝ, V l 0 =ᵐ[volume.restrict (Ioi 0)] V l 1)
    (hV₁₂ : ∀ l : ℝ, V l 1 =ᵐ[volume.restrict (Ioi 0)] V l 2)
    (hV1 : ∀ l ∈ Iic l₀, ∀ j x, |V l j x| ≤ 1)
    (hVcos : ∀ l ∈ Iic l₀, ∀ j : Fin 3, ∀ {x : ℝ}, 0 ≤ x →
      V l j x = Real.cos (kinkComponent (c j) (shift l j) x))
    (hshift_cont : ∀ l ∈ Iic l₀, ∀ j : Fin 3, ContinuousAt (fun t ↦ shift t j) l)
    (hnd0 : ∀ l ∈ Iic l₀,
      (0 : ℂ) ∉
        (tricrystalSchrodingerOp c l (V l) (hVm l) (hVb l)).complexifyL2.nonDiscreteSpectrum)
    (hpt0 : ∀ l ∈ Iic l₀,
      let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
      (0 : ℂ) ∉ (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ l (V l) (hVm l) (hVb l)
        (hV₀₁ l) (hV₁₂ l)).complexifyL2.pointSpectrum)
    (hm₀ :
      let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
      HasMorseIndex (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ l₀ (V l₀) (hVm l₀) (hVb l₀)
          (hV₀₁ l₀) (hV₁₂ l₀)).complexifyL2
        (isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 (fun j ↦ (hc j).ne') hc₀₁ hc₁₂ l₀
          (V l₀) (hVm l₀) (hVb l₀) (hV₀₁ l₀) (hV₁₂ l₀)) 1) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    ∀ l ∈ Iic l₀,
      HasMorseIndex (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ l (V l) (hVm l) (hVb l)
          (hV₀₁ l) (hV₁₂ l)).complexifyL2
        (isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 (fun j ↦ (hc j).ne') hc₀₁ hc₁₂ l
          (V l) (hVm l) (hVb l) (hV₀₁ l) (hV₁₂ l)) 1 := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  let hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  let A_sym : ℝ →
      WithLp 2 (Complexification symmetricL2Subspace) →ₗ.[ℂ]
        WithLp 2 (Complexification symmetricL2Subspace) :=
    fun l ↦ (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ l (V l) (hVm l) (hVb l)
      (hV₀₁ l) (hV₁₂ l)).complexifyL2
  have hSA_sym : ∀ l ∈ Iic l₀, IsSelfAdjoint (A_sym l) := fun l _ ↦
    isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 hc_ne hc₀₁ hc₁₂ l
      (V l) (hVm l) (hVb l) (hV₀₁ l) (hV₁₂ l)
  let K0 : ℝ := ((∑ j : Fin 3, |c j|) / (-l₀)) ^ 2
  let B : ℝ := K0 + 1
  let M : ℝ := max (B + 1) (((∑ j : Fin 3, |c j| + 1) / (-l₀)) ^ 2 + 1)
  have hK0_nn : 0 ≤ K0 := sq_nonneg _
  have hB0 : 0 ≤ B := by dsimp only [B]; linarith
  have hBM : B + 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_gt_B : B < M := by linarith
  have hM_gt_K0 : K0 < M := by dsimp only [B] at hBM; linarith
  have hT_lb : ∀ x ∈ Iic l₀, (tricrystalLaplacianExt c x).complexifyL2.HasLowerBound (-K0) :=
    fun x hx ↦ complexifyL2_hasLowerBound
      (tricrystalLaplacianExt_hasLowerBound_of_le_neg c hc_ne (by linarith : 0 < -l₀)
        (by linarith [mem_Iic.mp hx]))
  have hL_lb : ∀ x ∈ Iic l₀,
      (tricrystalSchrodingerOp c x (V x) (hVm x) (hVb x)).complexifyL2.HasLowerBound (-B) :=
    fun x hx ↦ by
      refine complexifyL2_hasLowerBound fun u ↦ ?_
      have hx_ext : (u : TricrystalL2) ∈ (tricrystalLaplacianExt c x).domain := by
        rw [tricrystalLaplacianExt_domain,
          ← tricrystalSchrodingerOp_domain c x (V x) (hVm x) (hVb x)]
        exact u.2
      have hT := tricrystalLaplacianExt_hasLowerBound_of_le_neg c hc_ne (by linarith : 0 < -l₀)
        (by linarith [mem_Iic.mp hx]) ⟨(u : TricrystalL2), hx_ext⟩
      have hV := (abs_le.mp (inner_potentialCLM_norm_le (V x) (hVm x) (hVb x) (hV1 x hx)
        (u : TricrystalL2))).1
      have hvadd := tricrystalSchrodingerOp_eq_vadd c x (V x) (hVm x) (hVb x)
      have hx_vadd : (u : TricrystalL2) ∈ ((potentialCLM (V x) (hVm x) (hVb x)).toLinearMap +ᵥ
          tricrystalLaplacianExt c x).domain :=
        (LinearPMap.vadd_domain _ (tricrystalLaplacianExt c x)).symm ▸ hx_ext
      have hu_eq : tricrystalSchrodingerOp c x (V x) (hVm x) (hVb x) u =
          potentialCLM (V x) (hVm x) (hVb x) (u : TricrystalL2) +
            tricrystalLaplacianExt c x ⟨(u : TricrystalL2), hx_ext⟩ := by
        rw [pmap_apply_eq_of_eq hvadd u.2 hx_vadd, LinearPMap.vadd_apply]; rfl
      change -K0 * ‖(u : TricrystalL2)‖ ^ 2 ≤
          ⟪(u : TricrystalL2), tricrystalLaplacianExt c x ⟨(u : TricrystalL2), hx_ext⟩⟫_ℝ at hT
      rw [hu_eq, inner_add_right, RCLike.re_to_real]
      change -B * ‖(u : TricrystalL2)‖ ^ 2 ≤ _
      dsimp only [B]; linarith
  have hden : ∀ l ∈ Iic l₀, l * Real.sqrt M + ∑ j : Fin 3, |c j| ≠ 0 := fun l hl ↦ by
    have hlt_M : ((∑ j : Fin 3, |c j| + 1) / (-l₀)) ^ 2 < M := by
      have h1 : ((∑ j : Fin 3, |c j| + 1) / (-l₀)) ^ 2 + 1 ≤ M := le_max_right _ _
      linarith
    have hlt_sq : (∑ j : Fin 3, |c j| + 1) / (-l₀) < Real.sqrt M := by
      rw [← Real.sqrt_sq (div_nonneg (by positivity) (by linarith : 0 ≤ -l₀))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_M
    have hmul : ∑ j : Fin 3, |c j| + 1 < (-l₀) * Real.sqrt M := by
      rwa [div_lt_iff₀ (by linarith : 0 < -l₀), mul_comm] at hlt_sq
    have hle_neg : -l₀ ≤ -l := by linarith [mem_Iic.mp hl]
    have hmul2 : (-l₀) * Real.sqrt M ≤ (-l) * Real.sqrt M :=
      mul_le_mul_of_nonneg_right hle_neg (Real.sqrt_nonneg _)
    linarith
  have hz0 : ∀ l ∈ Iic l₀, (0 : ℂ) ∈ (A_sym l).resolventSet := fun l hl ↦ by
    by_contra hnot
    rw [← LinearPMap.mem_spectrum_iff] at hnot
    have hnd_sym : (0 : ℂ) ∉ (A_sym l).nonDiscreteSpectrum := fun h ↦
      hnd0 l hl (tricrystalSchrodingerSymOp_nonDiscreteSpectrum_subset hc_ne hc₀₁ hc₁₂ l
        (V l) (hVm l) (hVb l) (hV₀₁ l) (hV₁₂ l) h)
    exact hpt0 l hl ((A_sym l).discreteSpectrum_subset_pointSpectrum
      (((A_sym l).discreteSpectrum_union_nonDiscreteSpectrum ▸ hnot).resolve_right hnd_sym))
  refine hasMorseIndex_const_of_resolvent_tendsto isPreconnected_Iic (mem_Iic.mpr le_rfl) hSA_sym
    hm₀ fun l hl ↦ ⟨B, M, hB0, hBM, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨tricrystalSchrodingerSymOp_hasLowerBound hc₀₁ hc₁₂ x (V x) (hVm x) (hVb x)
      (hV₀₁ x) (hV₁₂ x) (hL_lb x hx), hz0 x hx⟩
  · let L_C : ℝ → TricrystalL2C →ₗ.[ℂ] TricrystalL2C :=
      fun x ↦ (tricrystalSchrodingerOp c x (V x) (hVm x) (hVb x)).complexifyL2
    let T_C : ℝ → TricrystalL2C →ₗ.[ℂ] TricrystalL2C :=
      fun x ↦ (tricrystalLaplacianExt c x).complexifyL2
    let B_op : ℝ → TricrystalL2C →L[ℂ] TricrystalL2C :=
      fun x ↦ (potentialCLM (V x) (hVm x) (hVb x)).complexifyL2
    have hSA_L : ∀ x : ℝ, IsSelfAdjoint (L_C x) := fun x ↦ by
      dsimp only [L_C]
      rw [LinearPMap.isSelfAdjoint_complexifyL2_iff, tricrystalSchrodingerOp_eq_vadd]
      exact LinearPMap.isSelfAdjoint_perturb_bounded
        (isSelfAdjoint_tricrystalLaplacianExt c hc_ne x) (isSelfAdjoint_potentialCLM _ _ _)
    have hc0_pos : 0 < c 0 := hc 0
    have hB_norm : ∀ x ∈ Iic l₀, ‖B_op x‖ ≤ 1 := fun x hx ↦ by
      let zeroV : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
      have hzm : ∀ j : Fin 3, AEStronglyMeasurable (zeroV j) (volume.restrict (Ioi 0)) :=
        fun _ ↦ aestronglyMeasurable_const
      have hzb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioi 0), |zeroV j t| ≤ C :=
        fun _ ↦ ⟨0, Eventually.of_forall fun _ ↦ by simp [zeroV]⟩
      have h0 : (potentialCLM zeroV hzm hzb).complexifyL2 = 0 := by
        ext1 z; apply WithLp.ofLp_injective 2
        have hp0 : potentialCLM zeroV hzm hzb = 0 := by
          ext1 y; ext j : 1; apply Lp.ext
          filter_upwards [ae_hl.mpr (potentialCLM_apply_ae zeroV hzm hzb y j),
            ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ)))]
              with t ht hz
          rw [ht]
          change zeroV j t * ((y j : HalfLineL2) : ℝ → ℝ) t = ((0 : HalfLineL2) : ℝ → ℝ) t
          rw [hz]
          simp [zeroV]
        simp [hp0]
      have hbd := potentialCLM_complexifyL2_norm_sub_le (V x) zeroV (hVm x) (hVb x) hzm hzb
        zero_le_one fun j ↦ Eventually.of_forall fun t ↦ by
          simpa [zeroV] using hV1 x hx j t
      rwa [h0, sub_zero] at hbd
    have hL_res : ∀ x ∈ Iic l₀, ((-M : ℝ) : ℂ) ∈ (L_C x).resolventSet ∧
        ‖(L_C x).resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - B)⁻¹ := fun x hx ↦
      norm_resolvent_le_inv_sub_of_hasLowerBound (hSA_L x) (hL_lb x hx) hM_gt_B
    have hT_res : ∀ x ∈ Iic l₀, ((-M : ℝ) : ℂ) ∈ (T_C x).resolventSet ∧
        ‖(T_C x).resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - K0)⁻¹ := fun x hx ↦
      norm_resolvent_le_inv_sub_of_hasLowerBound
        (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c hc_ne x) (hT_lb x hx) hM_gt_K0
    have hB_diff : ∀ x ∈ Iic l₀, ‖B_op x - B_op l‖ ≤
        (2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j| := fun x hx ↦ by
      refine potentialCLM_complexifyL2_norm_sub_le (V x) (V l) (hVm x) (hVb x) (hVm l) (hVb l)
        (by positivity : 0 ≤ (2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) fun j ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htl := (mem_Ioi.mp ht).le
      rw [hVcos x hx j htl, hVcos l hl j htl]
      have hcj : c j = c 0 := by fin_cases j; exacts [rfl, hc₀₁.symm, (hc₀₁.trans hc₁₂).symm]
      calc |Real.cos (kinkComponent (c j) (shift x j) t) -
              Real.cos (kinkComponent (c j) (shift l j) t)|
          ≤ (2 / c j) * |shift x j - shift l j| :=
              abs_cos_kinkComponent_sub_le (hc j) (shift x j) (shift l j) t
        _ = (2 / c 0) * |shift x j - shift l j| := by rw [hcj]
        _ ≤ (2 / c 0) * ∑ k : Fin 3, |shift x k - shift l k| :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun k _ ↦ abs_nonneg (shift x k - shift l k))
                  (Finset.mem_univ j))
                (by positivity)
    have hbound_ev : ∀ᶠ x in 𝓝[Iic l₀] l,
        ‖(A_sym x).resolvent ((-M : ℝ) : ℂ) - (A_sym l).resolvent ((-M : ℝ) : ℂ)‖ ≤
          ((1 + (M - B)⁻¹) * (1 + (M - B)⁻¹)) *
            ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
          ((M - B)⁻¹ * (M - K0)⁻¹ * (1 + (M - B)⁻¹)) *
            ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hL_eq : ∀ y : ℝ, L_C y = (B_op y).toLinearMap +ᵥ T_C y := fun y ↦ by
        dsimp only [L_C, B_op, T_C]
        rw [tricrystalSchrodingerOp_eq_vadd, complexifyL2_vadd]
      have hsub1 : ‖(A_sym x).resolvent ((-M : ℝ) : ℂ) - (A_sym l).resolvent ((-M : ℝ) : ℂ)‖ ≤
          ‖(L_C x).resolvent ((-M : ℝ) : ℂ) - (L_C l).resolvent ((-M : ℝ) : ℂ)‖ :=
        tricrystalSchrodingerSymOp_norm_resolvent_sub_le hc₀₁ hc₁₂
          (hL_res x hx).1 (hL_res l hl).1
      have hres_x : ((-M : ℝ) : ℂ) ∈ ((B_op x).toLinearMap +ᵥ T_C x).resolventSet := by
        rw [← hL_eq x]; exact (hL_res x hx).1
      have hres_l : ((-M : ℝ) : ℂ) ∈ ((B_op l).toLinearMap +ᵥ T_C l).resolventSet := by
        rw [← hL_eq l]; exact (hL_res l hl).1
      have hsub2 := norm_resolvent_vadd_sub_resolvent_vadd_le hres_x hres_l
        (hT_res x hx).1 (hT_res l hl).1
      rw [← hL_eq x, ← hL_eq l] at hsub2
      have hR_x : ‖(L_C x).resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - B)⁻¹ := (hL_res x hx).2
      have hR_l : ‖(L_C l).resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - B)⁻¹ := (hL_res l hl).2
      have hS_l : ‖(T_C l).resolvent ((-M : ℝ) : ℂ)‖ ≤ (M - K0)⁻¹ := (hT_res l hl).2
      have hBx : ‖B_op x‖ ≤ 1 := hB_norm x hx
      have hBl : ‖B_op l‖ ≤ 1 := hB_norm l hl
      have hSdiff_nn : 0 ≤ ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ :=
        norm_nonneg _
      have hBdiff_nn : 0 ≤ ‖B_op x - B_op l‖ := norm_nonneg _
      have hprod1 : 1 + ‖B_op l‖ * ‖(L_C l).resolvent ((-M : ℝ) : ℂ)‖ ≤ 1 + (M - B)⁻¹ := by
        calc 1 + ‖B_op l‖ * ‖(L_C l).resolvent ((-M : ℝ) : ℂ)‖
            ≤ 1 + 1 * (M - B)⁻¹ := by gcongr
          _ = 1 + (M - B)⁻¹ := by ring
      have hprod2 : ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
            ‖(L_C x).resolvent ((-M : ℝ) : ℂ)‖ *
              (‖B_op x‖ * ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
                ‖B_op x - B_op l‖ * ‖(T_C l).resolvent ((-M : ℝ) : ℂ)‖) ≤
            (1 + (M - B)⁻¹) *
              ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
              ((M - B)⁻¹ * (M - K0)⁻¹) * ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) := by
        have hBd := hB_diff x hx
        have h1 : ‖B_op x‖ * ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ ≤
            1 * ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ := by gcongr
        have h2 : ‖B_op x - B_op l‖ * ‖(T_C l).resolvent ((-M : ℝ) : ℂ)‖ ≤
            ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) * (M - K0)⁻¹ := by gcongr
        have h3 : ‖(L_C x).resolvent ((-M : ℝ) : ℂ)‖ *
              (‖B_op x‖ * ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
                ‖B_op x - B_op l‖ * ‖(T_C l).resolvent ((-M : ℝ) : ℂ)‖) ≤
            (M - B)⁻¹ *
              (1 * ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
                ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) * (M - K0)⁻¹) :=
          mul_le_mul hR_x (add_le_add h1 h2) (by positivity) (by positivity)
        linarith
      calc ‖(A_sym x).resolvent ((-M : ℝ) : ℂ) - (A_sym l).resolvent ((-M : ℝ) : ℂ)‖
          ≤ ‖(L_C x).resolvent ((-M : ℝ) : ℂ) - (L_C l).resolvent ((-M : ℝ) : ℂ)‖ := hsub1
        _ ≤ _ := hsub2
        _ ≤ ((1 + (M - B)⁻¹) *
                ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
              ((M - B)⁻¹ * (M - K0)⁻¹) * ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|)) *
              (1 + (M - B)⁻¹) :=
            mul_le_mul hprod2 hprod1 (by positivity) (by positivity)
        _ = ((1 + (M - B)⁻¹) * (1 + (M - B)⁻¹)) *
              ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
            ((M - B)⁻¹ * (M - K0)⁻¹ * (1 + (M - B)⁻¹)) *
              ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|) := by ring
    have hT_tend : Tendsto (fun x ↦ ‖(T_C x).resolvent ((-M : ℝ) : ℂ) -
        (T_C l).resolvent ((-M : ℝ) : ℂ)‖) (𝓝[Iic l₀] l) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp <|
        (tricrystalLaplacianExt_resolvent_tendsto c hc_ne l hM_pos (hden l hl)).mono_left
          nhdsWithin_le_nhds
    have hS_tend : Tendsto (fun x ↦ ∑ j : Fin 3, |shift x j - shift l j|) (𝓝[Iic l₀] l) (𝓝 0) := by
      have hterm : ∀ j : Fin 3,
          Tendsto (fun x ↦ |shift x j - shift l j|) (𝓝[Iic l₀] l) (𝓝 0) := fun j ↦ by
        have ht := ((hshift_cont l hl j).tendsto.sub (tendsto_const_nhds (x := shift l j))).norm
        rw [sub_self, norm_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      simp_rw [Fin.sum_univ_three]
      simpa using ((hterm 0).add (hterm 1)).add (hterm 2)
    have hrhs_tend : Tendsto (fun x ↦
        ((1 + (M - B)⁻¹) * (1 + (M - B)⁻¹)) *
          ‖(T_C x).resolvent ((-M : ℝ) : ℂ) - (T_C l).resolvent ((-M : ℝ) : ℂ)‖ +
        ((M - B)⁻¹ * (M - K0)⁻¹ * (1 + (M - B)⁻¹)) *
          ((2 / c 0) * ∑ j : Fin 3, |shift x j - shift l j|)) (𝓝[Iic l₀] l) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hT_tend).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hS_tend))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev hrhs_tend

end Papers.arxiv_2104_09911

end
