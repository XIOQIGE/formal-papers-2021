module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2108_05024.SpectralRadius
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2108_05024.NonCompactC1GS
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CoordinateChange
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Automatic Chart-Derivative Contraction from Continuity of the Linear GS Operator

This file proves that the literal hypotheses of Theorem 3.1 (`RC21.tex:306-319`) of Grigoryeva,
Hart, and Ortega (*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`)
automatically imply a uniform chart-derivative contraction bound
`‖A^k‖ · ‖D(chart_i ∘ φ^{-k} ∘ chart_{i₀}⁻¹)(z)‖² ≤ B₀` without any additional spectral-gap
hypothesis, and hence uniform termwise convergence and tail control for the first-derivative
series of `Θ ω`.

## Main declarations

* `summable_norm_matrixCLM_pow_rpow_half`: summability of `k ↦ ‖matrixCLM A ^ k‖ ^ (1 / 2)` when
  `ρ(A) < 1`.
* `tendsto_tsum_norm_matrixCLM_pow_rpow_half`: vanishing of the tail
  `T ↦ ∑' k, ‖matrixCLM A ^ (k + T)‖ ^ (1 / 2)` as `T → ∞`.
* `exists_chart_deriv_tail_bound_of_continuous_linearGS`: uniform first-derivative tail bound
  for a continuous linear generalized synchronization operator `Θ : C²(M, ℝ) →ₗ[ℝ] C²(M, ℝ^N)`
  in terms of `finiteAtlasSeminorm c K 1` and `∑' t, ‖matrixCLM A ^ (t + T)‖ ^ (1 / 2)`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 3 (`RC21.tex:306-319`, Theorem 3.1 `Theorem immersion`):
    `summable_norm_matrixCLM_pow_rpow_half`, `tendsto_tsum_norm_matrixCLM_pow_rpow_half`,
    `exists_chart_deriv_tail_bound_of_continuous_linearGS`.
-/

public section

namespace Papers.arxiv_2108_05024

open Filter Manifold Metric Set Topology
open scoped Manifold NNReal TauCeti.ManifoldWeakWhitney

section SquareRootSummability

private theorem tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun T : ℕ ↦ ∑' k : ℕ, f (k + T)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℕ ↦ (∑' k : ℕ, f k) - ∑ k ∈ Finset.range T, f k) atTop (𝓝 0) := by
    simpa only [sub_self] using hf.hasSum.tendsto_sum_nat.const_sub (∑' k : ℕ, f k)
  refine hlim.congr fun T ↦ ?_
  linarith [hf.sum_add_tsum_nat_add T]

/-- If `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`, then
`fun k ↦ ‖matrixCLM A ^ k‖ ^ ((1 : ℝ) / 2)` is summable. -/
theorem summable_norm_matrixCLM_pow_rpow_half {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    Summable (fun k : ℕ ↦ ‖matrixCLM A ^ k‖ ^ ((1 : ℝ) / 2)) := by
  have hgr : gelfandRadius (matrixCLM A) < 1 := by
    rw [spectralRadius_map_ofReal_eq_gelfandRadius] at hρ
    exact ENNReal.ofReal_lt_one.mp hρ
  let r : ℝ := (gelfandRadius (matrixCLM A) + 1) / 2
  have hr0 : 0 < r := by have := gelfandRadius_nonneg (matrixCLM A); dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨K, hK0, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (matrixCLM A)
    (by dsimp [r]; linarith : gelfandRadius (matrixCLM A) < r)
  let q : ℝ := r ^ ((1 : ℝ) / 2)
  have hgeom : Summable (fun k : ℕ ↦ K ^ ((1 : ℝ) / 2) * q ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hr0.le _)
      (Real.rpow_lt_one hr0.le hr1 (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun k ↦ ?_) hgeom
  calc ‖matrixCLM A ^ k‖ ^ ((1 : ℝ) / 2)
      ≤ (K * r ^ k) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) (hK k) (by norm_num)
    _ = K ^ ((1 : ℝ) / 2) * (r ^ k) ^ ((1 : ℝ) / 2) :=
        Real.mul_rpow hK0.le (pow_nonneg hr0.le k)
    _ = K ^ ((1 : ℝ) / 2) * q ^ k := by
        congr 1
        rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr0.le, mul_comm,
          Real.rpow_mul hr0.le, Real.rpow_natCast]

/-- If `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`, then the tail sum
`T ↦ ∑' k, ‖matrixCLM A ^ (k + T)‖ ^ ((1 : ℝ) / 2)` tends to `0` as `T → ∞`. -/
theorem tendsto_tsum_norm_matrixCLM_pow_rpow_half {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    Tendsto (fun T : ℕ ↦ ∑' k : ℕ, ‖matrixCLM A ^ (k + T)‖ ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
  tendsto_tsum_nat_add_zero (summable_norm_matrixCLM_pow_rpow_half A hρ)

end SquareRootSummability

section PrivateHelpers

private theorem exists_unit_norm_apply_ge_half {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : 0 < ‖T‖) :
    ∃ w : E, ‖w‖ = 1 ∧ (1 / 2 : ℝ) * ‖T‖ ≤ ‖T w‖ := by
  by_contra hall
  push Not at hall
  have hle : ‖T‖ ≤ (1 / 2 : ℝ) * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : E := ‖x‖⁻¹ • x
      have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hscale : T x = ‖x‖ • T w := by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rw [hscale, norm_smul, Real.norm_of_nonneg hx_pos.le]
      calc ‖x‖ * ‖T w‖ ≤ ‖x‖ * ((1 / 2 : ℝ) * ‖T‖) :=
            mul_le_mul_of_nonneg_left (hall w hw).le hx_pos.le
        _ = (1 / 2 : ℝ) * ‖T‖ * ‖x‖ := by ring
  linarith

private theorem second_diff_norm_le_of_norm_deriv_deriv_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {s₀ M : ℝ}
    (hf_diff : ∀ s ∈ Icc (-s₀) s₀, DifferentiableAt ℝ f s)
    (hf'_diff : ∀ s ∈ Icc (-s₀) s₀, DifferentiableAt ℝ (deriv f) s)
    (hbound : ∀ s ∈ Icc (-s₀) s₀, ‖deriv (deriv f) s‖ ≤ M)
    {h : ℝ} (hh0 : 0 < h) (hhs : h ≤ s₀) :
    ‖(h ^ 2)⁻¹ • (f h - (2 : ℝ) • f 0 + f (-h))‖ ≤ M := by
  let ψ : ℝ → F := fun t ↦ f t - f (t - h)
  have hψ_diff : ∀ t ∈ Icc (0 : ℝ) h, DifferentiableAt ℝ ψ t := fun t ht ↦
    (hf_diff t ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
      ((hf_diff (t - h) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
        (differentiableAt_id.sub_const h))
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) h, ‖deriv ψ t‖ ≤ M * h := by
    intro t ht
    have ht1 : t ∈ Icc (-s₀) s₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : t - h ∈ Icc (-s₀) s₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd2 : HasDerivAt (fun s ↦ f (s - h)) (deriv f (t - h)) t := by
      have hcomp := (hf_diff (t - h) ht2).hasDerivAt.scomp t ((hasDerivAt_id t).sub_const h)
      simpa only [Function.comp_def, id_eq, one_smul] using hcomp
    have hψd : HasDerivAt ψ (deriv f t - deriv f (t - h)) t :=
      (hf_diff t ht1).hasDerivAt.sub hd2
    rw [hψd.deriv]
    simpa [sub_sub_cancel, Real.norm_of_nonneg hh0.le] using
      Convex.norm_image_sub_le_of_norm_deriv_le hf'_diff hbound (convex_Icc (-s₀) s₀) ht2 ht1
  have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le hψ_diff hψ_deriv (convex_Icc (0 : ℝ) h)
    ⟨le_rfl, hh0.le⟩ ⟨hh0.le, le_rfl⟩
  have hψ_eq : ψ h - ψ 0 = f h - (2 : ℝ) • f 0 + f (-h) := by
    simp only [ψ, sub_self, zero_sub]; rw [two_smul]; abel
  rw [hψ_eq, sub_zero, Real.norm_of_nonneg hh0.le] at hmvt2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg h))]
  calc (h ^ 2)⁻¹ * ‖f h - (2 : ℝ) • f 0 + f (-h)‖
      ≤ (h ^ 2)⁻¹ * (M * h * h) :=
        mul_le_mul_of_nonneg_left hmvt2 (inv_nonneg.mpr (sq_nonneg h))
    _ = M := by field_simp

private theorem norm_iteratedFDeriv_cos_linear_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : StrongDual ℝ E) (hℓ : ‖ℓ‖ ≤ 1) (z₀ : E) {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) (hm : m ≤ 2) (z : E) :
    ‖iteratedFDeriv ℝ m (fun y : E ↦ Real.cos (lam * ℓ (y - z₀))) z‖ ≤ lam ^ m := by
  let L : E →L[ℝ] ℝ := lam • ℓ
  have hfun : (fun y : E ↦ Real.cos (lam * ℓ (y - z₀))) =
      fun y : E ↦ (Real.cos ∘ L) (y + (-z₀)) := by
    ext y; simp [L, sub_eq_add_neg]
  rw [hfun, iteratedFDeriv_comp_add_right]
  have hcos_bd : ∀ t : ℝ, ‖iteratedFDeriv ℝ m Real.cos t‖ ≤ 1 := fun t ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    interval_cases m
    · simp [iteratedDeriv_zero, Real.abs_cos_le_one]
    · simp [iteratedDeriv_one, Real.deriv_cos, Real.abs_sin_le_one]
    · rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv Real.cos = fun x ↦ -Real.sin x from funext fun _ ↦ Real.deriv_cos]
      have h2 : deriv (fun x ↦ -Real.sin x) t = -Real.cos t :=
        (Real.hasDerivAt_sin t).neg.deriv
      rw [h2, norm_neg, Real.norm_eq_abs]; exact Real.abs_cos_le_one t
  have hL : ‖L‖ ≤ lam := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_of_le_one_right hlam.le hℓ
  calc ‖iteratedFDeriv ℝ m (Real.cos ∘ L) (z + (-z₀))‖
      ≤ ‖iteratedFDeriv ℝ m Real.cos (L (z + (-z₀)))‖ * ‖L‖ ^ m :=
        L.norm_iteratedFDeriv_comp_right_le
          (Real.contDiff_cos.of_le (le_top : (2 : WithTop ℕ∞) ≤ ⊤)) (z + (-z₀))
          (by exact_mod_cast hm)
    _ ≤ 1 * lam ^ m :=
        mul_le_mul (hcos_bd _) (pow_le_pow_left₀ (norm_nonneg _) hL m)
          (pow_nonneg (norm_nonneg _) m) zero_le_one
    _ = lam ^ m := one_mul _

private theorem dense_compl_periodicPts_of_finrank_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {r : WithTop ℕ∞} (hdim : 0 < Module.finrank ℝ E)
    (φ : M ≃ₘ^r⟮I, I⟯ M) (hper_fin : (Function.periodicPts φ.symm).Finite) :
    Dense (Function.periodicPts φ.symm)ᶜ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  have hopen_tgt : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  have hz_mem : extChartAt I x x ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U :=
    ⟨mem_extChartAt_target x,
      by simpa only [mem_preimage, (extChartAt I x).left_inv (mem_extChartAt_source x)] using hx⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_tgt _ hz_mem
  let f : ℝ → M := fun t ↦ (extChartAt I x).symm (extChartAt I x x + t • v₀)
  have hmem_ball : ∀ t ∈ Ioo (0 : ℝ) (ε / ‖v₀‖),
      extChartAt I x x + t • v₀ ∈ ball (extChartAt I x x) ε := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    exact (lt_div_iff₀ hv₀_pos).mp ht.2
  have hf_inj : InjOn f (Ioo (0 : ℝ) (ε / ‖v₀‖)) := fun t₁ ht₁ t₂ ht₂ hfeq ↦
    smul_left_injective ℝ hv₀ <| add_left_cancel <|
      (extChartAt I x).symm.injOn (hball (hmem_ball t₁ ht₁)).1 (hball (hmem_ball t₂ ht₂)).1 hfeq
  have hU_inf : U.Infinite :=
    ((Ioo_infinite (div_pos hε_pos hv₀_pos)).image hf_inj).mono
      (MapsTo.image_subset fun t ht ↦ (hball (hmem_ball t ht)).2)
  exact (hU_inf.sdiff hper_fin).nonempty

private theorem iterate_symm_injective_of_notMem_periodicPts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {r : WithTop ℕ∞} (φ : M ≃ₘ^r⟮I, I⟯ M) {m : M}
    (hm : m ∉ Function.periodicPts φ.symm) :
    Function.Injective (fun t : ℕ ↦ (φ.symm^[t]) m) := by
  intro t₁ t₂ h
  dsimp only at h
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hiter : (φ.symm^[t₁]) ((φ.symm^[t₂ - t₁]) m) = (φ.symm^[t₁]) m := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, h]
  exact hm ⟨t₂ - t₁, Nat.sub_pos_of_lt hlt, (φ.symm.injective.iterate t₁) hiter⟩

private theorem contDiffAt_chart_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (2 : WithTop ℕ∞) M]
    {ψ : M → M} (hψ : ContMDiff I I (2 : WithTop ℕ∞) ψ)
    {c₁ c₂ : M} {z : E} (hz : z ∈ (extChartAt I c₁).target)
    (hψz : ψ ((extChartAt I c₁).symm z) ∈ (extChartAt I c₂).source) :
    ContDiffAt ℝ (2 : WithTop ℕ∞) (extChartAt I c₂ ∘ ψ ∘ (extChartAt I c₁).symm) z := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E) (2 : WithTop ℕ∞) (extChartAt I c₂ ∘ ψ)
      ((extChartAt I c₁).symm z) :=
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hψz)).comp _ hψ.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E) I (2 : WithTop ℕ∞) (extChartAt I c₁).symm z :=
    (contMDiffOn_extChartAt_symm c₁).contMDiffAt ((isOpen_extChartAt_target c₁).mem_nhds hz)
  exact (h1.comp z h2).contDiffAt

private theorem exists_finiteAtlasSeminorm_le_chartCkSeminorm_of_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    {N_cov : ℕ} (c : Fin N_cov → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target) :
    ∃ C_trans > 0, ∀ (i : Fin N_cov) (u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯),
      tsupport (u : M → ℝ) ⊆
        (extChartAt I (c i)).symm '' (Subtype.val '' (K i : Set (extChartAt I (c i)).target)) →
      ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl u ≤
        C_trans * ContMDiffMap.chartCkSeminorm (c i) (K i) 2 le_rfl u := by
  have hpair : ∀ (i' i : Fin N_cov), ∃ C : ℝ, 0 < C ∧
      ∀ u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
        tsupport (u : M → ℝ) ⊆
          (extChartAt I (c i)).symm '' (Subtype.val '' (K i : Set (extChartAt I (c i)).target)) →
        ContMDiffMap.chartCkSeminorm (c i') (K i') 2 le_rfl u ≤
          C * ContMDiffMap.chartCkSeminorm (c i) (K i) 2 le_rfl u := by
    intro i' i
    let S_M : Set M :=
      (extChartAt I (c i)).symm '' (Subtype.val '' (K i : Set (extChartAt I (c i)).target))
    have hK_sub : Subtype.val '' (K i : Set (extChartAt I (c i)).target) ⊆
        (extChartAt I (c i)).target := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hSM_closed : IsClosed S_M :=
      (((K i).isCompact.image continuous_subtype_val).image_of_continuousOn
        ((continuousOn_extChartAt_symm (c i)).mono hK_sub)).isClosed
    have hsymm_cont : Continuous (fun z : (extChartAt I (c i')).target ↦
        (extChartAt I (c i')).symm z) :=
      (continuousOn_extChartAt_symm (c i')).comp_continuous continuous_subtype_val (fun z ↦ z.2)
    let L : TopologicalSpace.Compacts (extChartAt I (c i')).target :=
      ⟨(K i' : Set _) ∩ ((fun z : (extChartAt I (c i')).target ↦
          (extChartAt I (c i')).symm z) ⁻¹' S_M),
        (K i').isCompact.inter_right (hSM_closed.preimage hsymm_cont)⟩
    have hoverlap : ∀ z ∈ L, (extChartAt I (c i')).symm z ∈ (extChartAt I (c i)).source := by
      intro z hz
      obtain ⟨_, ⟨w, _, rfl⟩, heq⟩ := hz.2
      dsimp only at heq
      rw [← heq]
      exact (extChartAt I (c i)).map_target w.2
    have himage : ∀ (z : (extChartAt I (c i')).target) (hz : z ∈ L),
        ⟨extChartAt I (c i) ((extChartAt I (c i')).symm z),
          (extChartAt I (c i)).map_source (hoverlap z hz)⟩ ∈ K i := by
      intro z hz
      obtain ⟨_, ⟨w, hwK, rfl⟩, heq⟩ := hz.2
      dsimp only at heq
      have hsub : (⟨extChartAt I (c i) ((extChartAt I (c i')).symm z),
          (extChartAt I (c i)).map_source (hoverlap z hz)⟩ : (extChartAt I (c i)).target) = w :=
        Subtype.ext (by dsimp only; rw [← heq, (extChartAt I (c i)).right_inv w.2])
      exact hsub.symm ▸ hwK
    obtain ⟨C, hC_pos, hC⟩ := ContMDiffMap.exists_chartCkSeminorm_le_coordChange (F := ℝ)
      (c i') (c i) L (K i) hoverlap himage 2 le_rfl
    refine ⟨C, hC_pos, fun u hu_supp ↦ ?_⟩
    have hnonneg : 0 ≤ C * ContMDiffMap.chartCkSeminorm (c i) (K i) 2 le_rfl u :=
      mul_nonneg hC_pos.le (apply_nonneg _ _)
    refine (ContMDiffMap.chartCkSeminorm_le_iff (c i') (K i') 2 le_rfl u hnonneg).mpr
      fun m hm z hz ↦ ?_
    by_cases hzS : (extChartAt I (c i')).symm z ∈ S_M
    · exact ((ContMDiffMap.chartCkSeminorm_le_iff (c i') L 2 le_rfl u
        (apply_nonneg _ _)).mp le_rfl m hm z ⟨hz, hzS⟩).trans (hC u)
    · have hnot : (extChartAt I (c i')).symm z ∉ tsupport (u : M → ℝ) := fun h ↦ hzS (hu_supp h)
      have hev_M : (u : M → ℝ) =ᶠ[𝓝 ((extChartAt I (c i')).symm z)] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hev_E : ((u : M → ℝ) ∘ (extChartAt I (c i')).symm) =ᶠ[𝓝 z.1] 0 :=
        ((continuousOn_extChartAt_symm (c i')).continuousAt
          ((isOpen_extChartAt_target (c i')).mem_nhds z.2)).eventually hev_M
      rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
        iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target (c i')) z.2,
        (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev_E m).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact hnonneg
  choose C hC_pos hC using hpair
  have hsum_nn : 0 ≤ ∑ i' : Fin N_cov, ∑ j : Fin N_cov, C i' j :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ (hC_pos a b).le
  have hC_trans_pos : 0 < 1 + ∑ i' : Fin N_cov, ∑ j : Fin N_cov, C i' j := by linarith
  refine ⟨1 + ∑ i' : Fin N_cov, ∑ j : Fin N_cov, C i' j, hC_trans_pos, fun i u hu_supp ↦ ?_⟩
  have hnonneg : 0 ≤ (1 + ∑ i' : Fin N_cov, ∑ j : Fin N_cov, C i' j) *
      ContMDiffMap.chartCkSeminorm (c i) (K i) 2 le_rfl u :=
    mul_nonneg hC_trans_pos.le (apply_nonneg _ _)
  refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 2 le_rfl u hnonneg).mpr
    fun i' m hm z hz ↦ ?_
  have h1 := (ContMDiffMap.chartCkSeminorm_le_iff (c i') (K i') 2 le_rfl u
    (apply_nonneg _ _)).mp le_rfl m hm z hz
  have hC_le : C i' i ≤ 1 + ∑ a : Fin N_cov, ∑ b : Fin N_cov, C a b := by
    have hinner : C i' i ≤ ∑ b : Fin N_cov, C i' b :=
      Finset.single_le_sum (fun b _ ↦ (hC_pos i' b).le) (Finset.mem_univ i)
    have houter : ∑ b : Fin N_cov, C i' b ≤ ∑ a : Fin N_cov, ∑ b : Fin N_cov, C a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ (hC_pos a b).le)
        (Finset.mem_univ i')
    linarith
  exact h1.trans ((hC i' i u hu_supp).trans
    (mul_le_mul_of_nonneg_right hC_le (apply_nonneg _ _)))

private theorem finiteAtlasSeminorm_comp_clm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (2 : WithTop ℕ∞) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N_cov : ℕ} (c : Fin N_cov → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (L : F →L[ℝ] F) (f : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, F), F⟯) :
    let g : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨L ∘ f, L.contMDiff.comp f.contMDiff⟩
    ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl g ≤
      ‖L‖ * ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl f := by
  intro g
  refine (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 2 le_rfl g
    (mul_nonneg (norm_nonneg L) (apply_nonneg _ _))).mpr fun i m hm z hz ↦ ?_
  have hm_le : (m : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := Nat.cast_le.mpr hm
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hcd : ContDiffWithinAt ℝ (2 : WithTop ℕ∞) ((f : M → F) ∘ (extChartAt I (c i)).symm)
      (extChartAt I (c i)).target z.1 :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (c i))).contDiffOn _ z.2
  have hclm := L.norm_iteratedFDerivWithin_comp_left hcd (uniqueDiffOn_extChartAt_target (c i))
    z.2 hm_le
  have hfa := (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 2 le_rfl f
    (apply_nonneg _ _)).mp le_rfl i m hm z hz
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hfa
  exact hclm.trans (mul_le_mul_of_nonneg_left hfa (norm_nonneg L))

private theorem exists_reachability_op_family {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C)) :
    ∃ (P : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
      (C_basis : ℝ), 0 < C_basis ∧
      (∀ w, ‖P w‖ ≤ C_basis * ‖w‖) ∧
      (∀ (w : EuclideanSpace ℝ (Fin N)) (t : ℕ),
        P w ((matrixCLM A ^ t) C) = (matrixCLM A ^ t) w) := by
  let b : Module.Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C) hreach
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  let α : Fin N → StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    fun j ↦ (b.coord j).toContinuousLinearMap
  let P : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun w ↦ ∑ j : Fin N, α j w • (matrixCLM A ^ (j : ℕ))
  let C_basis : ℝ := 1 + ∑ j : Fin N, ‖α j‖ * ‖matrixCLM A ^ (j : ℕ)‖
  refine ⟨P, C_basis, by positivity, fun w ↦ ?_, fun w t ↦ ?_⟩
  · calc ‖P w‖
        ≤ ∑ j : Fin N, ‖α j w • (matrixCLM A ^ (j : ℕ))‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖α j w‖ * ‖matrixCLM A ^ (j : ℕ)‖ :=
          Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ j : Fin N, (‖α j‖ * ‖w‖) * ‖matrixCLM A ^ (j : ℕ)‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((α j).le_opNorm w) (norm_nonneg _)
      _ = (∑ j : Fin N, ‖α j‖ * ‖matrixCLM A ^ (j : ℕ)‖) * ‖w‖ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ C_basis * ‖w‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_basis]; linarith) (norm_nonneg w)
  · have hsum_w : ∑ j : Fin N, α j w • (matrixCLM A ^ (j : ℕ)) C = w := by
      have hb := b.sum_repr w
      simpa only [b, α, coe_basisOfLinearIndependentOfCardEqFinrank',
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using hb
    have hcomm : ∀ j : Fin N,
        (matrixCLM A ^ (j : ℕ)) ((matrixCLM A ^ t) C) =
          (matrixCLM A ^ t) ((matrixCLM A ^ (j : ℕ)) C) := fun j ↦ by
      change (matrixCLM A ^ (j : ℕ) * matrixCLM A ^ t) C =
        (matrixCLM A ^ t * matrixCLM A ^ (j : ℕ)) C
      rw [← pow_add, ← pow_add, Nat.add_comm]
    calc P w ((matrixCLM A ^ t) C)
        = ∑ j : Fin N, α j w • (matrixCLM A ^ (j : ℕ)) ((matrixCLM A ^ t) C) := by simp [P]
      _ = ∑ j : Fin N, α j w • (matrixCLM A ^ t) ((matrixCLM A ^ (j : ℕ)) C) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcomm j]
      _ = (matrixCLM A ^ t) (∑ j : Fin N, α j w • (matrixCLM A ^ (j : ℕ)) C) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
      _ = (matrixCLM A ^ t) w := by rw [hsum_w]

private theorem exists_bump_deriv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {z₀ : E} (χ : ContDiffBump z₀) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ z : E, ‖iteratedFDeriv ℝ 1 χ z‖ ≤ B₁) ∧
      (∀ z : E, ‖iteratedFDeriv ℝ 2 χ z‖ ≤ B₂) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hχ_cd : ContDiff ℝ (2 : WithTop ℕ∞) χ := by
    simpa using (χ.contDiff (n := (2 : ℕ∞)))
  have hbd : ∀ m : ℕ, m ≤ 2 → ∃ B : ℝ, 0 ≤ B ∧ ∀ z : E, ‖iteratedFDeriv ℝ m χ z‖ ≤ B := by
    intro m hm
    obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ χ.rOut).exists_bound_of_continuousOn
      ((hχ_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousOn)
    refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall z₀ χ.rOut
    · exact (hC z hz).trans (le_max_left _ _)
    · have hev : (χ : E → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
          (by rwa [χ.tsupport_eq])] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev m).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  obtain ⟨B₁, hB₁0, hB₁⟩ := hbd 1 (by norm_num)
  obtain ⟨B₂, hB₂0, hB₂⟩ := hbd 2 le_rfl
  exact ⟨B₁, B₂, hB₁0, hB₂0, hB₁, hB₂⟩

private theorem exists_cos_bump_test_fun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (c_i : M) (K_i : TopologicalSpace.Compacts (extChartAt I c_i).target)
    {z₀ : E} (χ : ContDiffBump z₀)
    (hcb_sub_Ki : closedBall z₀ χ.rOut ⊆ Subtype.val '' (K_i : Set (extChartAt I c_i).target))
    {B₁ B₂ : ℝ} (hB₁0 : 0 ≤ B₁) (hB₂0 : 0 ≤ B₂)
    (hB₁ : ∀ z : E, ‖iteratedFDeriv ℝ 1 χ z‖ ≤ B₁)
    (hB₂ : ∀ z : E, ‖iteratedFDeriv ℝ 2 χ z‖ ≤ B₂)
    (ℓ : StrongDual ℝ E) (hℓ : ‖ℓ‖ ≤ 1)
    {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam_B : 4 * B₁ + 2 * B₂ + 1 ≤ lam) :
    ∃ u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      tsupport (u : M → ℝ) ⊆ (extChartAt I c_i).symm '' closedBall z₀ χ.rOut ∧
      (∀ y ∈ (extChartAt I c_i).target,
        u ((extChartAt I c_i).symm y) = (lam ^ 2)⁻¹ * (χ y * Real.cos (lam * ℓ (y - z₀)))) ∧
      (∀ x : M, |u x| ≤ (lam ^ 2)⁻¹) ∧
      ContMDiffMap.chartCkSeminorm c_i K_i 2 le_rfl u ≤ 2 := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hcb_sub_tgt : closedBall z₀ χ.rOut ⊆ (extChartAt I c_i).target :=
    fun z hz ↦ by obtain ⟨w, _, rfl⟩ := hcb_sub_Ki hz; exact w.2
  have hχ_cd : ContDiff ℝ (2 : WithTop ℕ∞) χ := by simpa using (χ.contDiff (n := (2 : ℕ∞)))
  let g_lam : E → ℝ := fun z ↦ Real.cos (lam * ℓ (z - z₀))
  let w_lam : E → ℝ := fun z ↦ (lam ^ 2)⁻¹ * (χ z * g_lam z)
  have hg_cd : ContDiff ℝ (2 : WithTop ℕ∞) g_lam :=
    (Real.contDiff_cos.of_le le_top).comp
      (contDiff_const.mul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hw_tsupp : tsupport w_lam ⊆ closedBall z₀ χ.rOut := by
    rw [← χ.tsupport_eq]
    refine closure_minimal (fun z hz ↦ subset_tsupport χ fun h0 ↦ hz (by simp [w_lam, h0]))
      (isClosed_tsupport χ)
  have hw_comp : HasCompactSupport w_lam :=
    (isCompact_closedBall z₀ χ.rOut).of_isClosed_subset (isClosed_tsupport w_lam) hw_tsupp
  obtain ⟨u_fun, hu_cm, _, hu_tsupp, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
      (contDiff_const.mul (hχ_cd.mul hg_cd)) hw_comp (hw_tsupp.trans hcb_sub_tgt)
  let u : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨u_fun, hu_cm⟩
  refine ⟨u, hu_tsupp.trans (Set.image_mono hw_tsupp), hu_eq, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ (extChartAt I c_i).source
    · have h1 : u x = w_lam (extChartAt I c_i x) := by
        have := hu_eq (extChartAt I c_i x) ((extChartAt I c_i).map_source hx)
        rwa [(extChartAt I c_i).left_inv hx] at this
      rw [h1]
      dsimp only [w_lam, g_lam]
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg lam)),
        abs_of_nonneg χ.nonneg]
      have hle1 : χ (extChartAt I c_i x) * |Real.cos (lam * ℓ (extChartAt I c_i x - z₀))| ≤ 1 := by
        calc χ _ * |Real.cos _| ≤ 1 * 1 :=
              mul_le_mul χ.le_one (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg lam)) hle1
    · have hnot : x ∉ tsupport (u : M → ℝ) := fun hmem ↦ by
        obtain ⟨y, hy, rfl⟩ := hu_tsupp hmem
        exact hx ((extChartAt I c_i).map_target (hcb_sub_tgt (hw_tsupp hy)))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact inv_nonneg.mpr (sq_nonneg lam)
  · refine (ContMDiffMap.chartCkSeminorm_le_iff c_i K_i 2 le_rfl u (by norm_num)).mpr
      fun m hm z _ ↦ ?_
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
      iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target c_i) z.2]
    have hev_w : ((u : M → ℝ) ∘ (extChartAt I c_i).symm) =ᶠ[𝓝 z.1] w_lam := by
      filter_upwards [(isOpen_extChartAt_target c_i).mem_nhds z.2] with y hy
      exact hu_eq y hy
    have hw_eq : w_lam = (lam ^ 2)⁻¹ • fun y ↦ χ y * g_lam y := rfl
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev_w m).eq_of_nhds, hw_eq,
      iteratedFDeriv_const_smul_apply ((hχ_cd.mul hg_cd).contDiffAt.of_le (by exact_mod_cast hm)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg lam))]
    have hmul_bd := norm_iteratedFDeriv_mul_le hχ_cd hg_cd z.1 (by exact_mod_cast hm)
    have hg_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g_lam z.1‖ ≤ lam ^ j :=
      fun j hj ↦ norm_iteratedFDeriv_cos_linear_le ℓ hℓ z₀ hlam_pos j hj z.1
    have hχ0 : ‖iteratedFDeriv ℝ 0 χ z.1‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
    have hprod_le : ‖iteratedFDeriv ℝ m (fun y ↦ χ y * g_lam y) z.1‖ ≤ 2 * lam ^ 2 := by
      interval_cases m
      · calc ‖iteratedFDeriv ℝ 0 (fun y ↦ χ y * g_lam y) z.1‖
            ≤ ∑ j ∈ Finset.range 1, ((0 : ℕ).choose j : ℝ) *
                ‖iteratedFDeriv ℝ j χ z.1‖ * ‖iteratedFDeriv ℝ (0 - j) g_lam z.1‖ := hmul_bd
          _ = ‖iteratedFDeriv ℝ 0 χ z.1‖ * ‖iteratedFDeriv ℝ 0 g_lam z.1‖ := by simp
          _ ≤ 1 * lam ^ 0 := mul_le_mul hχ0 (hg_bd 0 (by norm_num)) (norm_nonneg _) zero_le_one
          _ ≤ 2 * lam ^ 2 := by nlinarith
      · calc ‖iteratedFDeriv ℝ 1 (fun y ↦ χ y * g_lam y) z.1‖
            ≤ ∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℝ) *
                ‖iteratedFDeriv ℝ j χ z.1‖ * ‖iteratedFDeriv ℝ (1 - j) g_lam z.1‖ := hmul_bd
          _ = ‖iteratedFDeriv ℝ 0 χ z.1‖ * ‖iteratedFDeriv ℝ 1 g_lam z.1‖ +
              ‖iteratedFDeriv ℝ 1 χ z.1‖ * ‖iteratedFDeriv ℝ 0 g_lam z.1‖ := by
                simp [Finset.sum_range_succ]
          _ ≤ 1 * lam ^ 1 + B₁ * lam ^ 0 :=
              add_le_add (mul_le_mul hχ0 (hg_bd 1 (by norm_num)) (norm_nonneg _) zero_le_one)
                (mul_le_mul (hB₁ z.1) (hg_bd 0 (by norm_num)) (norm_nonneg _) hB₁0)
          _ ≤ 2 * lam ^ 2 := by nlinarith
      · calc ‖iteratedFDeriv ℝ 2 (fun y ↦ χ y * g_lam y) z.1‖
            ≤ ∑ j ∈ Finset.range 3, ((2 : ℕ).choose j : ℝ) *
                ‖iteratedFDeriv ℝ j χ z.1‖ * ‖iteratedFDeriv ℝ (2 - j) g_lam z.1‖ := hmul_bd
          _ = ‖iteratedFDeriv ℝ 0 χ z.1‖ * ‖iteratedFDeriv ℝ 2 g_lam z.1‖ +
              2 * ‖iteratedFDeriv ℝ 1 χ z.1‖ * ‖iteratedFDeriv ℝ 1 g_lam z.1‖ +
              ‖iteratedFDeriv ℝ 2 χ z.1‖ * ‖iteratedFDeriv ℝ 0 g_lam z.1‖ := by
                simp [Finset.sum_range_succ]
          _ ≤ 1 * lam ^ 2 + 2 * B₁ * lam ^ 1 + B₂ * lam ^ 0 := by
              refine add_le_add (add_le_add
                (mul_le_mul hχ0 (hg_bd 2 le_rfl) (norm_nonneg _) zero_le_one) ?_)
                (mul_le_mul (hB₂ z.1) (hg_bd 0 (by norm_num)) (norm_nonneg _) hB₂0)
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hB₁ z.1) (hg_bd 1 (by norm_num)) (norm_nonneg _) hB₁0) (by norm_num)
          _ ≤ 2 * lam ^ 2 := by nlinarith
    calc (lam ^ 2)⁻¹ * ‖iteratedFDeriv ℝ m (fun y ↦ χ y * g_lam y) z.1‖
        ≤ (lam ^ 2)⁻¹ * (2 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr (sq_nonneg lam))
      _ = 2 := by field_simp [hlam_pos.ne']

private theorem second_diff_chart_le_chartCkSeminorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (2 : WithTop ℕ∞) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c₀ : M) (K₀ : TopologicalSpace.Compacts (extChartAt I c₀).target)
    (R_map : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, F), F⟯)
    {z_m v₀ : E} (hv₀ : ‖v₀‖ = 1) {s₁ : ℝ}
    (hγ_sub : ∀ s ∈ ball (0 : ℝ) s₁,
      z_m + s • v₀ ∈ Subtype.val '' (K₀ : Set (extChartAt I c₀).target))
    {h : ℝ} (hh0 : 0 < h) (hhs : h ≤ s₁ / 2) :
    let F_line : ℝ → F := fun s ↦ R_map ((extChartAt I c₀).symm (z_m + s • v₀))
    ‖(h ^ 2)⁻¹ • (F_line h - (2 : ℝ) • F_line 0 + F_line (-h))‖ ≤
      ContMDiffMap.chartCkSeminorm c₀ K₀ 2 le_rfl R_map := by
  intro F_line
  let γ : ℝ → E := fun s ↦ z_m + s • v₀
  let G : E → F := (R_map : M → F) ∘ (extChartAt I c₀).symm
  have hγ_tgt : ∀ s ∈ ball (0 : ℝ) s₁, γ s ∈ (extChartAt I c₀).target := fun s hs ↦ by
    obtain ⟨w, _, hweq⟩ := hγ_sub s hs; dsimp only [γ]; rw [← hweq]; exact w.2
  have hG_cd : ∀ s ∈ ball (0 : ℝ) s₁, ContDiffAt ℝ (2 : WithTop ℕ∞) G (γ s) := fun s hs ↦
    (R_map.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm c₀)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target c₀).mem_nhds (hγ_tgt s hs))
  have hF_d1 : ∀ s ∈ ball (0 : ℝ) s₁,
      HasDerivAt F_line (iteratedFDeriv ℝ 1 G (γ s) (fun _ ↦ v₀)) s := fun s hs ↦ by
    have hhd := ((hG_cd s hs).differentiableAt (by norm_num)).hasFDerivAt
    have hγd : HasDerivAt γ v₀ s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const v₀).const_add z_m
    have hcomp : HasDerivAt F_line (fderiv ℝ G (γ s) v₀) s := hhd.comp_hasDerivAt s hγd
    have h1 : iteratedFDeriv ℝ 1 G (γ s) (fun _ ↦ v₀) = fderiv ℝ G (γ s) v₀ := by
      rw [iteratedFDeriv_one_apply]
    rwa [h1]
  have hIcc_ball : ∀ s ∈ Icc (-(s₁ / 2)) (s₁ / 2), s ∈ ball (0 : ℝ) s₁ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF_d2 : ∀ s ∈ Icc (-(s₁ / 2)) (s₁ / 2),
      HasDerivAt (deriv F_line) (iteratedFDeriv ℝ 2 G (γ s) (fun _ ↦ v₀)) s := by
    intro s hs
    have hs_b := hIcc_ball s hs
    let ev : (E [×1]→L[ℝ] F) →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F (fun _ ↦ v₀)
    have hev_eq : deriv F_line =ᶠ[𝓝 s] fun t ↦ ev (iteratedFDeriv ℝ 1 G (γ t)) := by
      filter_upwards [isOpen_ball.mem_nhds hs_b] with t ht; exact (hF_d1 t ht).deriv
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 G) (γ s) :=
      (hG_cd s hs_b).differentiableAt_iteratedFDeriv (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2)
    have hγd : HasDerivAt γ v₀ s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const v₀).const_add z_m
    have hcomp : HasDerivAt (fun t ↦ ev (iteratedFDeriv ℝ 1 G (γ t)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ 1 G) (γ s) v₀)) s :=
      (ev.hasFDerivAt.comp (γ s) hd1.hasFDerivAt).comp_hasDerivAt s hγd
    have hval : ev (fderiv ℝ (iteratedFDeriv ℝ 1 G) (γ s) v₀) =
        iteratedFDeriv ℝ 2 G (γ s) (fun _ ↦ v₀) := by
      rw [iteratedFDeriv_succ_apply_left]; rfl
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev_eq
  refine second_diff_norm_le_of_norm_deriv_deriv_le (s₀ := s₁ / 2)
    (fun s hs ↦ (hF_d1 s (hIcc_ball s hs)).differentiableAt)
    (fun s hs ↦ (hF_d2 s hs).differentiableAt) (fun s hs ↦ ?_) hh0 hhs
  rw [(hF_d2 s hs).deriv]
  have hnorm_ev : ‖iteratedFDeriv ℝ 2 G (γ s) (fun _ ↦ v₀)‖ ≤ ‖iteratedFDeriv ℝ 2 G (γ s)‖ := by
    simpa [hv₀] using (iteratedFDeriv ℝ 2 G (γ s)).le_opNorm (fun _ ↦ v₀)
  obtain ⟨w', hw', hweq⟩ := hγ_sub s (hIcc_ball s hs)
  have hfa := (ContMDiffMap.chartCkSeminorm_le_iff c₀ K₀ 2 le_rfl R_map
    (apply_nonneg _ _)).mp le_rfl 2 le_rfl w' hw'
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    iteratedFDerivWithin_of_isOpen 2 (isOpen_extChartAt_target c₀) w'.2, hweq] at hfa
  exact hnorm_ev.trans hfa

private theorem tendsto_cos_rescaled_neg_one {θ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hθ0 : θ 0 = 0) (hθ : HasDerivAt θ L 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun lam : ℝ ↦ Real.cos (lam * θ (σ * Real.pi / (lam * L)))) atTop (𝓝 (-1)) := by
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hθ
  have hh_tendsto : Tendsto (fun lam : ℝ ↦ σ * Real.pi / (lam * L)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const hL tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact div_ne_zero (mul_ne_zero hσ_ne Real.pi_pos.ne') (mul_pos hlam hL).ne'
  have harg : Tendsto (fun lam : ℝ ↦ lam * θ (σ * Real.pi / (lam * L)))
      atTop (𝓝 (σ * Real.pi)) := by
    have h1 := (hslope.comp hh_tendsto).const_mul (σ * Real.pi / L)
    have hlim : (σ * Real.pi / L) * L = σ * Real.pi := div_mul_cancel₀ _ hL.ne'
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp only [Function.comp_apply, zero_add, hθ0, sub_zero, smul_eq_mul]
    field_simp [hL.ne', hlam.ne', hσ_ne, Real.pi_pos.ne']
  have hcos_σ : Real.cos (σ * Real.pi) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hcomp : Tendsto (fun lam : ℝ ↦ Real.cos (lam * θ (σ * Real.pi / (lam * L))))
      atTop (𝓝 (Real.cos (σ * Real.pi))) :=
    (Real.continuous_cos.tendsto (σ * Real.pi)).comp harg
  rwa [hcos_σ] at hcomp

private theorem exists_uniform_chart_iterate_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (hdim : 0 < Module.finrank ℝ E)
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (Function.periodicPts φ.symm).Finite)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ ω m, Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    {N_cov : ℕ} (c : Fin N_cov → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target)) :
    ∃ B₀ > 0, ∀ (i₀ i : Fin N_cov) (k : ℕ) (m : M)
      (hm₀ : m ∈ (extChartAt I (c i₀)).source)
      (hmk : (φ.symm^[k]) m ∈ (extChartAt I (c i)).source),
      (⟨extChartAt I (c i₀) m, (extChartAt I (c i₀)).map_source hm₀⟩ :
        (extChartAt I (c i₀)).target) ∈ interior (K i₀ : Set (extChartAt I (c i₀)).target) →
      (⟨extChartAt I (c i) ((φ.symm^[k]) m), (extChartAt I (c i)).map_source hmk⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target) →
      ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ
        (extChartAt I (c i) ∘ (φ.symm^[k]) ∘ (extChartAt I (c i₀)).symm)
        (extChartAt I (c i₀)).target (extChartAt I (c i₀) m)‖ ≤
        Real.sqrt B₀ * ‖matrixCLM A ^ k‖ ^ ((1 : ℝ) / 2) := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  -- Step 1: Continuity of Θ gives a uniform C² finite-atlas bound C_Θ.
  have hp := ContMDiffMap.withSeminorms_finiteAtlasSeminorm (I := I) (M := M) (F := ℝ)
    (c := c) (K := K) 2 hK
  have hq_cont : Continuous ((ContMDiffMap.finiteAtlasSeminorm (F := EuclideanSpace ℝ (Fin N))
      c K 2 le_rfl).comp Θ) :=
    (ContMDiffMap.continuous_finiteAtlasSeminorm c K 2 le_rfl).comp hΘ_cont
  obtain ⟨t_s, C_Θ_nn, _, hΘ_bd_raw⟩ := Seminorm.bound_of_continuous hp _ hq_cont
  let C_Θ : ℝ := (C_Θ_nn : ℝ) + 1
  have hC_Θ_pos : 0 < C_Θ := by positivity
  have hΘ_bd : ∀ ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯,
      ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl (Θ ω) ≤
        C_Θ * ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl ω := fun ω ↦ by
    have hsup_le : (t_s.sup fun _ : Unit ↦
        ContMDiffMap.finiteAtlasSeminorm (F := ℝ) c K 2 le_rfl) ω ≤
        ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl ω :=
      Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun _ _ ↦ le_rfl
    exact ((hΘ_bd_raw ω).trans (mul_le_mul_of_nonneg_left hsup_le C_Θ_nn.coe_nonneg)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_Θ]; linarith) (apply_nonneg _ _))
  -- Step 2: Reachability operator family P_w and uniform chart-transition bound C_trans.
  obtain ⟨P, C_basis, hC_basis_pos, hP_norm, hP_pow⟩ := exists_reachability_op_family A C hreach
  obtain ⟨C_trans, hC_trans_pos, hC_trans⟩ :=
    exists_finiteAtlasSeminorm_le_chartCkSeminorm_of_tsupport c K
  let M_bd : ℝ := C_basis * C_Θ * (2 * C_trans)
  have hM_bd_pos : 0 < M_bd := by positivity
  let B₀ : ℝ := 2 * Real.pi ^ 2 * M_bd
  have hB₀_pos : 0 < B₀ := by positivity
  have hiter_cm : ∀ t : ℕ, ContMDiff I I (2 : WithTop ℕ∞) (φ.symm^[t]) := fun t ↦ by
    induction t with
    | zero => exact contMDiff_id
    | succ s ih => rw [Function.iterate_succ']; exact φ.symm.contMDiff.comp ih
  -- Step 3: Core directional bound at a non-periodic point m and unit vector v₀.
  have hcore_dir : ∀ (i₀ i : Fin N_cov) (k : ℕ) (m : M)
      (hm_np : m ∉ Function.periodicPts φ.symm)
      (hm₀ : m ∈ (extChartAt I (c i₀)).source)
      (hmk : (φ.symm^[k]) m ∈ (extChartAt I (c i)).source),
      (⟨extChartAt I (c i₀) m, (extChartAt I (c i₀)).map_source hm₀⟩ :
        (extChartAt I (c i₀)).target) ∈ interior (K i₀ : Set (extChartAt I (c i₀)).target) →
      (⟨extChartAt I (c i) ((φ.symm^[k]) m), (extChartAt I (c i)).map_source hmk⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target) →
      ∀ (v₀ : E), ‖v₀‖ = 1 →
      ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ
        (extChartAt I (c i) ∘ (φ.symm^[k]) ∘ (extChartAt I (c i₀)).symm)
        (extChartAt I (c i₀)).target (extChartAt I (c i₀) m) v₀‖ ^ 2 ≤ B₀ := by
    intro i₀ i k m hm_np hm₀ hmk hm₀_int hmk_int v₀ hv₀
    let z_m : E := extChartAt I (c i₀) m
    let y₀ : M := (φ.symm^[k]) m
    let z₀ : E := extChartAt I (c i) y₀
    let Φ : E → E := extChartAt I (c i) ∘ (φ.symm^[k]) ∘ (extChartAt I (c i₀)).symm
    let DΦ : E →L[ℝ] E := fderivWithin ℝ Φ (extChartAt I (c i₀)).target z_m
    let L : ℝ := ‖DΦ v₀‖
    by_cases hAk0 : ‖matrixCLM A ^ k‖ = 0
    · rw [hAk0, zero_mul]; exact hB₀_pos.le
    by_cases hL0 : L = 0
    · simp only [L] at hL0; rw [hL0]; norm_num; exact hB₀_pos.le
    have hAk_pos : 0 < ‖matrixCLM A ^ k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAk0)
    have hL_pos : 0 < L := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
    obtain ⟨w, hw_norm, hw_ge⟩ := exists_unit_norm_apply_ge_half hAk_pos
    -- Tail index S ≥ k with ∑' t, ‖A^(t + S + 1)‖ ≤ (1/4) * ‖A^k‖.
    have hsumA := summable_norm_matrixCLM_pow A hρ
    have hS_ev : ∀ᶠ S : ℕ in atTop,
        k ≤ S ∧ ∑' t : ℕ, ‖matrixCLM A ^ (t + (S + 1))‖ ≤ (1 / 4 : ℝ) * ‖matrixCLM A ^ k‖ := by
      filter_upwards [eventually_ge_atTop k,
        ((tendsto_tsum_nat_add_zero hsumA).comp (tendsto_add_atTop_nat 1)).eventually
          (Iic_mem_nhds (show (0 : ℝ) < (1 / 4 : ℝ) * ‖matrixCLM A ^ k‖ by positivity))]
        with S hSk hStail
      exact ⟨hSk, hStail⟩
    obtain ⟨S, hSk, hStail⟩ := hS_ev.exists
    obtain ⟨ℓ, hℓ_norm, hℓ_eval⟩ := exists_dual_vector ℝ (DΦ v₀) hL_pos.ne'
    -- Small radius r > 0 so closedBall z₀ r ⊆ interior(K i) and avoids {φ^{-t}(m) | t ≤ S, t ≠ k}.
    let badPts : Set M := (fun t : ℕ ↦ (φ.symm^[t]) m) '' {t : ℕ | t ≤ S ∧ t ≠ k}
    have hbad_fin : badPts.Finite :=
      ((Set.finite_le_nat S).subset fun _ (ht : _ ∈ {t : ℕ | t ≤ S ∧ t ≠ k}) ↦ ht.1).image _
    have hy₀_not_bad : y₀ ∉ badPts := by
      rintro ⟨t, ⟨_, htk⟩, hteq⟩
      exact htk (iterate_symm_injective_of_notMem_periodicPts φ hm_np hteq)
    have hint_open_i : IsOpen (Subtype.val '' interior (K i : Set (extChartAt I (c i)).target)) :=
      (isOpen_extChartAt_target (c i)).isOpenMap_subtype_val _ isOpen_interior
    have hnhds_z₀ : ((extChartAt I (c i)).symm ⁻¹' badPtsᶜ) ∩
        (Subtype.val '' interior (K i : Set (extChartAt I (c i)).target)) ∈ 𝓝 z₀ := by
      refine Filter.inter_mem ?_ (hint_open_i.mem_nhds ⟨⟨z₀, (extChartAt I (c i)).map_source hmk⟩,
        hmk_int, rfl⟩)
      refine ((continuousOn_extChartAt_symm (c i)).continuousAt
        ((isOpen_extChartAt_target (c i)).mem_nhds
          ((extChartAt I (c i)).map_source hmk))).preimage_mem_nhds
        (hbad_fin.isClosed.isOpen_compl.mem_nhds ?_)
      change (extChartAt I (c i)).symm z₀ ∉ badPts
      rw [show (extChartAt I (c i)).symm z₀ = y₀ from (extChartAt I (c i)).left_inv hmk]
      exact hy₀_not_bad
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds_z₀
    have hcb_sub_Ki : closedBall z₀ r ⊆
        Subtype.val '' (K i : Set (extChartAt I (c i)).target) := fun z hz ↦ by
      obtain ⟨w', hw', rfl⟩ := (hr_sub hz).2; exact ⟨w', interior_subset hw', rfl⟩
    let χ : ContDiffBump z₀ := ⟨r / 2, r, by linarith, by linarith⟩
    obtain ⟨B₁, B₂, hB₁0, hB₂0, hB₁, hB₂⟩ := exists_bump_deriv_bounds χ
    -- Step-size interval around 0 along γ(s) = z_m + s • v₀.
    let γ : ℝ → E := fun s ↦ z_m + s • v₀
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = z_m := by simp [γ]
    let p : ℕ → ℝ → M := fun t s ↦ (φ.symm^[t]) ((extChartAt I (c i₀)).symm (γ s))
    have hp_cont : ∀ t : ℕ, ContinuousAt (p t) 0 := fun t ↦
      ((hiter_cm t).continuous.continuousAt).comp
        (((continuousOn_extChartAt_symm (c i₀)).continuousAt
          ((isOpen_extChartAt_target (c i₀)).mem_nhds
            (by rw [hγ0]; exact (extChartAt I (c i₀)).map_source hm₀))).comp hγ_cont.continuousAt)
    have hp0 : ∀ t : ℕ, p t 0 = (φ.symm^[t]) m := fun t ↦ by
      change (φ.symm^[t]) ((extChartAt I (c i₀)).symm (γ 0)) = (φ.symm^[t]) m
      rw [hγ0, (extChartAt I (c i₀)).left_inv hm₀]
    have hΦ0 : Φ (γ 0) = z₀ := by
      change extChartAt I (c i) ((φ.symm^[k]) ((extChartAt I (c i₀)).symm (γ 0))) =
        extChartAt I (c i) ((φ.symm^[k]) m)
      rw [hγ0, (extChartAt I (c i₀)).left_inv hm₀]
    let supp_M : Set M := (extChartAt I (c i)).symm '' closedBall z₀ r
    have hcb_sub_tgt : closedBall z₀ r ⊆ (extChartAt I (c i)).target :=
      fun z hz ↦ by obtain ⟨w', _, rfl⟩ := hcb_sub_Ki hz; exact w'.2
    have hsupp_M_closed : IsClosed supp_M :=
      ((isCompact_closedBall z₀ r).image_of_continuousOn
        ((continuousOn_extChartAt_symm (c i)).mono hcb_sub_tgt)).isClosed
    have hnhds_zero :
        (γ ⁻¹' (Subtype.val '' interior (K i₀ : Set (extChartAt I (c i₀)).target))) ∩
        (p k ⁻¹' (extChartAt I (c i)).source) ∩
        ((Φ ∘ γ) ⁻¹' closedBall z₀ (r / 2)) ∩
        (⋂ t ∈ (Finset.range (S + 1)).erase k, p t ⁻¹' supp_Mᶜ) ∈ 𝓝 (0 : ℝ) := by
      refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_)
        ((Filter.biInter_finset_mem _).mpr fun t ht ↦ ?_)
      · exact hγ_cont.continuousAt.preimage_mem_nhds
          (((isOpen_extChartAt_target (c i₀)).isOpenMap_subtype_val _ isOpen_interior).mem_nhds
            ⟨⟨z_m, (extChartAt I (c i₀)).map_source hm₀⟩, hm₀_int, hγ0.symm⟩)
      · exact (hp_cont k).preimage_mem_nhds
          ((isOpen_extChartAt_source (c i)).mem_nhds (by rw [hp0]; exact hmk))
      · have hpk0_src : p k 0 ∈ (extChartAt I (c i)).source := by rw [hp0]; exact hmk
        have hΦγ_cont : ContinuousAt (Φ ∘ γ) 0 :=
          ((continuousOn_extChartAt (c i)).continuousAt
            ((isOpen_extChartAt_source (c i)).mem_nhds hpk0_src)).comp (hp_cont k)
        exact hΦγ_cont.preimage_mem_nhds (by
          simpa [Function.comp_apply, hΦ0] using
            Metric.closedBall_mem_nhds z₀ (by positivity : 0 < r / 2))
      · refine (hp_cont t).preimage_mem_nhds (hsupp_M_closed.isOpen_compl.mem_nhds ?_)
        rw [hp0]; rintro ⟨z, hz, hzeq⟩
        exact (hr_sub hz).1
          ⟨t, ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp ht).2),
            (Finset.mem_erase.mp ht).1⟩, hzeq.symm⟩
    obtain ⟨s₁, hs₁_pos, hs₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_zero
    -- Derivative of θ(s) = ℓ(Φ(γ(s)) - z₀) at 0 is L, giving cosine asymptotics.
    have hΦ_diff : HasFDerivAt Φ DΦ z_m := by
      have harg : (φ.symm^[k]) ((extChartAt I (c i₀)).symm z_m) ∈ (extChartAt I (c i)).source := by
        rw [(extChartAt I (c i₀)).left_inv hm₀]; exact hmk
      have hcd := contDiffAt_chart_comp (hiter_cm k) ((extChartAt I (c i₀)).map_source hm₀) harg
      have heq : fderiv ℝ Φ z_m = DΦ := (fderivWithin_of_mem_nhds
        ((isOpen_extChartAt_target (c i₀)).mem_nhds ((extChartAt I (c i₀)).map_source hm₀))).symm
      have hhd := (hcd.differentiableAt (by norm_num)).hasFDerivAt
      rwa [heq] at hhd
    have hθ_deriv : HasDerivAt (fun s : ℝ ↦ ℓ (Φ (γ s) - z₀)) L 0 := by
      have hγd : HasDerivAt γ v₀ 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add z_m
      have h1 : HasDerivAt (fun s ↦ Φ (γ s)) (DΦ v₀) 0 :=
        (hγ0.symm ▸ hΦ_diff).comp_hasDerivAt 0 hγd
      have h2 : HasDerivAt (fun s ↦ Φ (γ s) - z₀) (DΦ v₀) 0 := h1.sub_const z₀
      have h3 : HasDerivAt (fun s ↦ ℓ (Φ (γ s) - z₀)) (ℓ (DΦ v₀)) 0 :=
        ℓ.hasFDerivAt.comp_hasDerivAt 0 h2
      rwa [hℓ_eval] at h3
    have hcos_pos := tendsto_cos_rescaled_neg_one hL_pos (by simp [hΦ0]) hθ_deriv (Or.inl rfl)
    have hcos_neg := tendsto_cos_rescaled_neg_one hL_pos (by simp [hΦ0]) hθ_deriv (Or.inr rfl)
    have hdelta_lim : Tendsto (fun lam : ℝ ↦
        |Real.cos (lam * ℓ (Φ (γ (Real.pi / (lam * L))) - z₀)) - 2 +
          Real.cos (lam * ℓ (Φ (γ (-(Real.pi / (lam * L)))) - z₀))|) atTop (𝓝 4) := by
      have h1 : Tendsto (fun lam : ℝ ↦
          Real.cos (lam * ℓ (Φ (γ (Real.pi / (lam * L))) - z₀))) atTop (𝓝 (-1)) := by
        simpa [one_mul] using hcos_pos
      have h2 : Tendsto (fun lam : ℝ ↦
          Real.cos (lam * ℓ (Φ (γ (-(Real.pi / (lam * L)))) - z₀))) atTop (𝓝 (-1)) := by
        simpa [neg_one_mul, neg_div] using hcos_neg
      have h4 : |(-1 : ℝ) - 2 + (-1)| = 4 := by norm_num
      simpa only [h4] using ((h1.sub (tendsto_const_nhds (x := (2 : ℝ)))).add h2).abs
    -- Pick ONE large λ satisfying all asymptotic bounds.
    have hh_le : ∀ᶠ lam : ℝ in atTop, Real.pi / (lam * L) ≤ s₁ / 2 := by
      filter_upwards [eventually_ge_atTop (Real.pi / ((s₁ / 2) * L) + 1)] with lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
      rw [div_le_iff₀ (mul_pos hlam_pos hL_pos)]
      have h2 := (div_le_iff₀ (mul_pos (by positivity : 0 < s₁ / 2) hL_pos)).mp
        (show Real.pi / ((s₁ / 2) * L) ≤ lam by linarith)
      linarith
    obtain ⟨lam, hlam_ge, hh_le_s₀, hdelta_ge3⟩ := (Filter.Eventually.and
      (eventually_ge_atTop (max 1 (4 * B₁ + 2 * B₂ + 1)))
      (Filter.Eventually.and hh_le
        (hdelta_lim.eventually (Ici_mem_nhds (by norm_num : (3 : ℝ) < 4))))).exists
    have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam_ge
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    -- Construct the test function u_lam and the auxiliary map R_map = P_w ∘ Θ(u_lam).
    obtain ⟨u_lam, hu_tsupp, hu_eq, hu_abs_le, hu_chart_bd⟩ :=
      exists_cos_bump_test_fun (c i) (K i) χ hcb_sub_Ki hB₁0 hB₂0 hB₁ hB₂ ℓ hℓ_norm.le
        hlam1 ((le_max_right _ _).trans hlam_ge)
    have hu_atlas_bd : ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl u_lam ≤ 2 * C_trans := by
      have hsupp_sub : tsupport (u_lam : M → ℝ) ⊆
          (extChartAt I (c i)).symm '' (Subtype.val '' (K i : Set (extChartAt I (c i)).target)) :=
        hu_tsupp.trans (Set.image_mono hcb_sub_Ki)
      calc ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl u_lam
          ≤ C_trans * ContMDiffMap.chartCkSeminorm (c i) (K i) 2 le_rfl u_lam :=
            hC_trans i u_lam hsupp_sub
        _ ≤ C_trans * 2 := mul_le_mul_of_nonneg_left hu_chart_bd hC_trans_pos.le
        _ = 2 * C_trans := by ring
    let R_map : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
        EuclideanSpace ℝ (Fin N)⟯ :=
      ⟨P w ∘ (Θ u_lam), (P w).contMDiff.comp (Θ u_lam).contMDiff⟩
    have hR_atlas_bd : ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl R_map ≤ M_bd := by
      calc ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl R_map
          ≤ ‖P w‖ * ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl (Θ u_lam) :=
            finiteAtlasSeminorm_comp_clm_le c K (P w) (Θ u_lam)
        _ ≤ (C_basis * ‖w‖) * (C_Θ * ContMDiffMap.finiteAtlasSeminorm c K 2 le_rfl u_lam) :=
            mul_le_mul (hP_norm w) (hΘ_bd u_lam) (apply_nonneg _ _) (by positivity)
        _ ≤ (C_basis * 1) * (C_Θ * (2 * C_trans)) := by
            rw [hw_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_atlas_bd hC_Θ_pos.le) (by positivity)
        _ = M_bd := by dsimp [M_bd]; ring
    -- Second finite-difference upper bound on F_lam(s) = R_map (chart⁻¹ (γ s)).
    let h_lam : ℝ := Real.pi / (lam * L)
    have hh_pos : 0 < h_lam := div_pos Real.pi_pos (mul_pos hlam_pos hL_pos)
    let F_lam : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun s ↦ R_map ((extChartAt I (c i₀)).symm (γ s))
    have hdiff_bd : ‖(h_lam ^ 2)⁻¹ • (F_lam h_lam - (2 : ℝ) • F_lam 0 + F_lam (-h_lam))‖ ≤
        M_bd := by
      have h1 := second_diff_chart_le_chartCkSeminorm (c i₀) (K i₀) R_map hv₀
        (fun s hs ↦ by
          obtain ⟨w', hw', hweq⟩ := (hs₁_sub hs).1.1.1
          exact ⟨w', interior_subset hw', hweq⟩)
        hh_pos hh_le_s₀
      exact h1.trans ((ContMDiffMap.chartCkSeminorm_le_finiteAtlasSeminorm c K 2 le_rfl i₀
        R_map).trans hR_atlas_bd)
    -- Series expansion and split at S + 1.
    have hu_bdd : BddAbove (Set.range fun x : M ↦ ‖(u_lam : M → ℝ) x‖) :=
      (isCompact_range u_lam.contMDiff.continuous.norm).bddAbove
    have hR_series : ∀ x : M,
        R_map x = ∑' t : ℕ, u_lam ((φ.symm^[t]) x) • (matrixCLM A ^ t) w := fun x ↦ by
      change P w (Θ u_lam x) = _
      rw [hΘ_apply, linearGS_apply,
        (P w).map_tsum (linearGS_summable_of_spectralRadius_lt_one A C φ u_lam hρ hu_bdd x)]
      refine tsum_congr fun t ↦ ?_
      rw [map_smul, hP_pow w t, congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ t) x]
    have hsum_R : ∀ s : ℝ, Summable (fun t : ℕ ↦ u_lam (p t s) • (matrixCLM A ^ t) w) :=
      fun s ↦ Summable.of_norm_bounded (hsumA.mul_left (lam ^ 2)⁻¹) fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        calc |u_lam (p t s)| * ‖(matrixCLM A ^ t) w‖
            ≤ (lam ^ 2)⁻¹ * (‖matrixCLM A ^ t‖ * ‖w‖) :=
              mul_le_mul (hu_abs_le _) ((matrixCLM A ^ t).le_opNorm w)
                (norm_nonneg _) (by positivity)
          _ = (lam ^ 2)⁻¹ * ‖matrixCLM A ^ t‖ := by rw [hw_norm, mul_one]
    let Δ : ℕ → ℝ := fun t ↦ u_lam (p t h_lam) - 2 * u_lam (p t 0) + u_lam (p t (-h_lam))
    have hsum_Δ : Summable (fun t : ℕ ↦ Δ t • (matrixCLM A ^ t) w) :=
      (((hsum_R h_lam).sub ((hsum_R 0).const_smul (2 : ℝ))).add (hsum_R (-h_lam))).congr
        fun t ↦ by simp only [Δ, sub_smul, add_smul, mul_smul]
    have hF_diff_eq : F_lam h_lam - (2 : ℝ) • F_lam 0 + F_lam (-h_lam) =
        ∑' t : ℕ, Δ t • (matrixCLM A ^ t) w := by
      rw [show F_lam h_lam = _ from hR_series _, show F_lam 0 = _ from hR_series _,
        show F_lam (-h_lam) = _ from hR_series _, ← tsum_const_smul'' (2 : ℝ),
        ← (hsum_R h_lam).tsum_sub ((hsum_R 0).const_smul (2 : ℝ)),
        ← ((hsum_R h_lam).sub ((hsum_R 0).const_smul (2 : ℝ))).tsum_add (hsum_R (-h_lam))]
      exact tsum_congr fun t ↦ by simp only [Δ, sub_smul, add_smul, mul_smul]
    have hpm_ball : ∀ s ∈ ({h_lam, (0 : ℝ), -h_lam} : Set ℝ), s ∈ ball (0 : ℝ) s₁ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      rcases hs with rfl | rfl | rfl
      · rw [abs_of_pos hh_pos]; linarith
      · rw [abs_zero]; exact hs₁_pos
      · rw [abs_neg, abs_of_pos hh_pos]; linarith
    have hsplit_eq : ∑' t : ℕ, Δ t • (matrixCLM A ^ t) w =
        Δ k • (matrixCLM A ^ k) w +
          ∑' t : ℕ, Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w := by
      rw [← hsum_Δ.sum_add_tsum_nat_add (S + 1)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hSk))]
      have hrest : ∑ t ∈ (Finset.range (S + 1)).erase k, Δ t • (matrixCLM A ^ t) w = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hzero_s : ∀ s ∈ ({h_lam, (0 : ℝ), -h_lam} : Set ℝ), u_lam (p t s) = 0 := fun s hs ↦ by
          have hnot_suppM : p t s ∉ supp_M := by
            have hmem := (hs₁_sub (hpm_ball s hs)).2
            simp only [mem_iInter] at hmem
            exact hmem t ht
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hnot_suppM (hu_tsupp h)
        have hΔ0 : Δ t = 0 := by
          simp only [Δ, hzero_s h_lam (by simp), hzero_s 0 (by simp), hzero_s (-h_lam) (by simp)]
          ring
        rw [hΔ0, zero_smul]
      rw [hrest, add_zero]
    -- Evaluate Δ k and compare main term vs tail term.
    have huk_eval : ∀ s ∈ ({h_lam, (0 : ℝ), -h_lam} : Set ℝ),
        u_lam (p k s) = (lam ^ 2)⁻¹ * Real.cos (lam * ℓ (Φ (γ s) - z₀)) := fun s hs ↦ by
      have hsb := hpm_ball s hs
      have hsrc : p k s ∈ (extChartAt I (c i)).source := (hs₁_sub hsb).1.1.2
      have h1 : u_lam (p k s) =
          (lam ^ 2)⁻¹ * (χ (Φ (γ s)) * Real.cos (lam * ℓ (Φ (γ s) - z₀))) := by
        have := hu_eq (extChartAt I (c i) (p k s)) ((extChartAt I (c i)).map_source hsrc)
        rwa [(extChartAt I (c i)).left_inv hsrc] at this
      have hχ1 : χ (Φ (γ s)) = 1 := χ.one_of_mem_closedBall (hs₁_sub hsb).1.2
      rw [h1, hχ1, one_mul]
    have hΔk_eq : Δ k = (lam ^ 2)⁻¹ *
        (Real.cos (lam * ℓ (Φ (γ h_lam) - z₀)) - 2 +
          Real.cos (lam * ℓ (Φ (γ (-h_lam)) - z₀))) := by
      simp only [Δ, huk_eval h_lam (by simp), huk_eval 0 (by simp), huk_eval (-h_lam) (by simp),
        hΦ0, sub_self, map_zero, mul_zero, Real.cos_zero, mul_one]
      ring
    have hfac : (h_lam ^ 2)⁻¹ * (lam ^ 2)⁻¹ = L ^ 2 / Real.pi ^ 2 := by
      dsimp only [h_lam]; field_simp [hlam_pos.ne', hL_pos.ne', Real.pi_pos.ne']
    have hmain_ge : (3 / 2 : ℝ) * (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖ ≤
        ‖(h_lam ^ 2)⁻¹ • (Δ k • (matrixCLM A ^ k) w)‖ := by
      rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg h_lam)), hΔk_eq, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg lam)), ← mul_assoc, hfac]
      calc (3 / 2 : ℝ) * (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖
          = (L ^ 2 / Real.pi ^ 2) * 3 * ((1 / 2 : ℝ) * ‖matrixCLM A ^ k‖) := by ring
        _ ≤ (L ^ 2 / Real.pi ^ 2) *
              |Real.cos (lam * ℓ (Φ (γ h_lam) - z₀)) - 2 +
                Real.cos (lam * ℓ (Φ (γ (-h_lam)) - z₀))| * ‖(matrixCLM A ^ k) w‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdelta_ge3 (by positivity)) hw_ge
              (by positivity) (by positivity)
    have htail_le : ‖(h_lam ^ 2)⁻¹ •
        (∑' t : ℕ, Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w)‖ ≤
        (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg h_lam))]
      have hΔ_bd : ∀ t : ℕ, |Δ t| ≤ 4 * (lam ^ 2)⁻¹ := fun t ↦ by
        have h1 := hu_abs_le (p t h_lam)
        have h2 := hu_abs_le (p t 0)
        have h3 := hu_abs_le (p t (-h_lam))
        have htri := (abs_add_le (u_lam (p t h_lam) - 2 * u_lam (p t 0))
          (u_lam (p t (-h_lam)))).trans (add_le_add (abs_sub _ _) le_rfl)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        dsimp only [Δ]; linarith
      have hterm_bd : ∀ t : ℕ, ‖Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w‖ ≤
          (4 * (lam ^ 2)⁻¹) * ‖matrixCLM A ^ (t + (S + 1))‖ := fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        calc |Δ (t + (S + 1))| * ‖(matrixCLM A ^ (t + (S + 1))) w‖
            ≤ (4 * (lam ^ 2)⁻¹) * (‖matrixCLM A ^ (t + (S + 1))‖ * ‖w‖) :=
              mul_le_mul (hΔ_bd _) ((matrixCLM A ^ _).le_opNorm w) (norm_nonneg _) (by positivity)
          _ = 4 * (lam ^ 2)⁻¹ * ‖matrixCLM A ^ (t + (S + 1))‖ := by rw [hw_norm, mul_one]
      have hsum_maj := ((summable_nat_add_iff (S + 1)).mpr hsumA).mul_left (4 * (lam ^ 2)⁻¹)
      have hsum_tn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_maj
      have htsum_bd : ‖∑' t : ℕ, Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w‖ ≤
          (lam ^ 2)⁻¹ * ‖matrixCLM A ^ k‖ :=
        calc _ ≤ ∑' t : ℕ, ‖Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w‖ :=
              norm_tsum_le_tsum_norm hsum_tn
          _ ≤ ∑' t : ℕ, (4 * (lam ^ 2)⁻¹) * ‖matrixCLM A ^ (t + (S + 1))‖ :=
              hsum_tn.tsum_le_tsum hterm_bd hsum_maj
          _ = (4 * (lam ^ 2)⁻¹) * ∑' t : ℕ, ‖matrixCLM A ^ (t + (S + 1))‖ := tsum_mul_left
          _ ≤ (4 * (lam ^ 2)⁻¹) * ((1 / 4 : ℝ) * ‖matrixCLM A ^ k‖) :=
              mul_le_mul_of_nonneg_left hStail (by positivity)
          _ = (lam ^ 2)⁻¹ * ‖matrixCLM A ^ k‖ := by ring
      calc (h_lam ^ 2)⁻¹ * ‖∑' t : ℕ, Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w‖
          ≤ (h_lam ^ 2)⁻¹ * ((lam ^ 2)⁻¹ * ‖matrixCLM A ^ k‖) :=
            mul_le_mul_of_nonneg_left htsum_bd (inv_nonneg.mpr (sq_nonneg h_lam))
        _ = (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖ := by rw [← mul_assoc, hfac]
    rw [hF_diff_eq, hsplit_eq, smul_add] at hdiff_bd
    have hrev := norm_sub_norm_le
      ((h_lam ^ 2)⁻¹ • (Δ k • (matrixCLM A ^ k) w))
      (-((h_lam ^ 2)⁻¹ • (∑' t : ℕ, Δ (t + (S + 1)) • (matrixCLM A ^ (t + (S + 1))) w)))
    rw [sub_neg_eq_add, norm_neg] at hrev
    have hhalf : (1 / 2 : ℝ) * (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖ ≤ M_bd := by
      linarith [hrev.trans hdiff_bd]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)
    have hlhs : 2 * Real.pi ^ 2 * ((1 / 2 : ℝ) * (L ^ 2 / Real.pi ^ 2) * ‖matrixCLM A ^ k‖) =
        ‖matrixCLM A ^ k‖ * L ^ 2 := by field_simp [Real.pi_pos.ne']
    linarith
  -- Step 4: Upgrade to operator norm at non-periodic points, then extend by density & continuity.
  refine ⟨B₀, hB₀_pos, fun i₀ i k m hm₀ hmk hm₀_int hmk_int ↦ ?_⟩
  by_cases hAk0 : ‖matrixCLM A ^ k‖ = 0
  · rw [hAk0, zero_mul, Real.zero_rpow (by norm_num), mul_zero]
  have hAk_pos : 0 < ‖matrixCLM A ^ k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAk0)
  let Φ : E → E := extChartAt I (c i) ∘ (φ.symm^[k]) ∘ (extChartAt I (c i₀)).symm
  let U : Set M :=
    ((extChartAt I (c i₀)).source ∩
      extChartAt I (c i₀) ⁻¹' (Subtype.val '' interior (K i₀ : Set (extChartAt I (c i₀)).target))) ∩
    ((φ.symm^[k]) ⁻¹' ((extChartAt I (c i)).source ∩
      extChartAt I (c i) ⁻¹' (Subtype.val '' interior (K i : Set (extChartAt I (c i)).target))))
  have hU_open : IsOpen U :=
    ((continuousOn_extChartAt (c i₀)).isOpen_inter_preimage (isOpen_extChartAt_source (c i₀))
      ((isOpen_extChartAt_target (c i₀)).isOpenMap_subtype_val _ isOpen_interior)).inter
      (((continuousOn_extChartAt (c i)).isOpen_inter_preimage (isOpen_extChartAt_source (c i))
        ((isOpen_extChartAt_target (c i)).isOpenMap_subtype_val _ isOpen_interior)).preimage
          (hiter_cm k).continuous)
  have hm_U : m ∈ U :=
    ⟨⟨hm₀, ⟨⟨extChartAt I (c i₀) m, (extChartAt I (c i₀)).map_source hm₀⟩, hm₀_int, rfl⟩⟩,
      ⟨hmk, ⟨⟨extChartAt I (c i) ((φ.symm^[k]) m), (extChartAt I (c i)).map_source hmk⟩,
        hmk_int, rfl⟩⟩⟩
  have hbound_np : ∀ x ∈ U ∩ (Function.periodicPts φ.symm)ᶜ,
      ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target
        (extChartAt I (c i₀) x)‖ ≤ Real.sqrt B₀ * ‖matrixCLM A ^ k‖ ^ ((1 : ℝ) / 2) := by
    intro x ⟨hxU, hx_np⟩
    obtain ⟨w₀, hw₀_int, hw₀_eq⟩ := hxU.1.2
    obtain ⟨wk, hwk_int, hwk_eq⟩ := hxU.2.2
    have hsub₀ : (⟨extChartAt I (c i₀) x, (extChartAt I (c i₀)).map_source hxU.1.1⟩ :
        (extChartAt I (c i₀)).target) = w₀ := Subtype.ext hw₀_eq.symm
    have hsubk : (⟨extChartAt I (c i) ((φ.symm^[k]) x),
        (extChartAt I (c i)).map_source hxU.2.1⟩ : (extChartAt I (c i)).target) = wk :=
      Subtype.ext hwk_eq.symm
    have hx₀_int : (⟨extChartAt I (c i₀) x, (extChartAt I (c i₀)).map_source hxU.1.1⟩ :
        (extChartAt I (c i₀)).target) ∈ interior (K i₀ : Set (extChartAt I (c i₀)).target) :=
      hsub₀.symm ▸ hw₀_int
    have hxk_int : (⟨extChartAt I (c i) ((φ.symm^[k]) x),
        (extChartAt I (c i)).map_source hxU.2.1⟩ : (extChartAt I (c i)).target) ∈
        interior (K i : Set (extChartAt I (c i)).target) :=
      hsubk.symm ▸ hwk_int
    have hop : ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target (extChartAt I (c i₀) x)‖ ≤
        Real.sqrt B₀ / Real.sqrt ‖matrixCLM A ^ k‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let v₀ : E := ‖v‖⁻¹ • v
        have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        have hsq := hcore_dir i₀ i k x hx_np hxU.1.1 hxU.2.1 hx₀_int hxk_int v₀ hv₀_norm
        rw [show ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target (extChartAt I (c i₀) x) v₀‖ =
            ‖v‖⁻¹ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target (extChartAt I (c i₀) x) v‖ by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]] at hsq
        have hsq' : (Real.sqrt ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target
            (extChartAt I (c i₀) x) v‖) ^ 2 ≤ (Real.sqrt B₀ * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hAk_pos.le, Real.sq_sqrt hB₀_pos.le]
          have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖v‖)
          have h2 : ‖matrixCLM A ^ k‖ *
              (‖v‖⁻¹ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target
                (extChartAt I (c i₀) x) v‖) ^ 2 * ‖v‖ ^ 2 =
              ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target
                (extChartAt I (c i₀) x) v‖ ^ 2 := by field_simp [hv_pos.ne']
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hAk_pos)]
        linarith [le_of_sq_le_sq hsq' (by positivity)]
    rw [← Real.sqrt_eq_rpow]
    calc ‖matrixCLM A ^ k‖ * ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target
            (extChartAt I (c i₀) x)‖
        ≤ ‖matrixCLM A ^ k‖ * (Real.sqrt B₀ / Real.sqrt ‖matrixCLM A ^ k‖) :=
          mul_le_mul_of_nonneg_left hop hAk_pos.le
      _ = Real.sqrt B₀ * Real.sqrt ‖matrixCLM A ^ k‖ := by
          have := Real.mul_self_sqrt hAk_pos.le
          field_simp [(Real.sqrt_pos.mpr hAk_pos).ne']; linarith
  have hcont_m : ContinuousAt (fun x : M ↦ ‖matrixCLM A ^ k‖ *
      ‖fderivWithin ℝ Φ (extChartAt I (c i₀)).target (extChartAt I (c i₀) x)‖) m := by
    have harg : (φ.symm^[k]) ((extChartAt I (c i₀)).symm (extChartAt I (c i₀) m)) ∈
        (extChartAt I (c i)).source := by
      rw [(extChartAt I (c i₀)).left_inv hm₀]; exact hmk
    have hΦ_cd := contDiffAt_chart_comp (hiter_cm k) ((extChartAt I (c i₀)).map_source hm₀) harg
    have hcomp_cont : ContinuousAt (fun x ↦ ‖matrixCLM A ^ k‖ *
        ‖fderiv ℝ Φ (extChartAt I (c i₀) x)‖) m :=
      continuousAt_const.mul (((hΦ_cd.continuousAt_fderiv (by norm_num)).comp
        ((continuousOn_extChartAt (c i₀)).continuousAt
          ((isOpen_extChartAt_source (c i₀)).mem_nhds hm₀))).norm)
    refine hcomp_cont.congr ?_
    filter_upwards [(isOpen_extChartAt_source (c i₀)).mem_nhds hm₀] with x hx
    rw [fderivWithin_of_mem_nhds
      ((isOpen_extChartAt_target (c i₀)).mem_nhds ((extChartAt I (c i₀)).map_source hx))]
  have hmem_cl : m ∈ closure (U ∩ (Function.periodicPts φ.symm)ᶜ) := by
    rw [_root_.mem_closure_iff]
    intro V hV hmV
    obtain ⟨x, hx⟩ := (dense_iff_inter_open.mp
      (dense_compl_periodicPts_of_finrank_pos hdim φ hper_fin))
      (V ∩ U) (hV.inter hU_open) ⟨m, hmV, hm_U⟩
    exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
  have _ : (𝓝[U ∩ (Function.periodicPts φ.symm)ᶜ] m).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  exact le_of_tendsto (hcont_m.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hbound_np)

end PrivateHelpers

section MainTheorem

/-- **Automatic chart-derivative contraction and first-derivative tail bound**.
For a continuous linear generalized synchronization operator `Θ : C²(M, ℝ) →ₗ[ℝ] C²(M, ℝ^N)`
with `ρ(A) < 1`, reachability of `(A, C)`, and finitely many periodic points of `φ⁻¹` on a
compact boundaryless `C²` manifold `M`, the first-derivative series of `Θ ω` converges uniformly
on every compact coordinate subset `K₀ ⊆ (extChartAt I m₀).target`, with a uniform tail bound
controlled by `finiteAtlasSeminorm c K 1` and `∑' t, ‖matrixCLM A ^ (t + T)‖ ^ (1 / 2)`. -/
theorem exists_chart_deriv_tail_bound_of_continuous_linearGS
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (Function.periodicPts φ.symm).Finite)
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ ω m, Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    {N_cov : ℕ} (c : Fin N_cov → M)
    (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))
    (m₀ : M) {K₀ : Set E} (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ (extChartAt I m₀).target) :
    ∃ C_tail > 0, ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯), ∀ u ∈ K₀, ∀ T : ℕ,
      ‖fderivWithin ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm)
          (extChartAt I m₀).target u -
        ∑ t ∈ Finset.range T,
          (fderivWithin ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm)
            (extChartAt I m₀).target u).smulRight ((matrixCLM A ^ t) C)‖ ≤
        C_tail * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
          (∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2)) := by
  classical
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  -- Degenerate case 1: dim M = 0.
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    refine ⟨1, zero_lt_one, fun ω u _ T ↦ ?_⟩
    have hclm_zero : ∀ (L : E →L[ℝ] EuclideanSpace ℝ (Fin N)), L = 0 := fun L ↦
      ContinuousLinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]
    have h1 : fderivWithin ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm)
        (extChartAt I m₀).target u = 0 := hclm_zero _
    have h2 : ∑ t ∈ Finset.range T,
        (fderivWithin ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm)
          (extChartAt I m₀).target u).smulRight ((matrixCLM A ^ t) C) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ hclm_zero _
    rw [h1, h2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (apply_nonneg _ _))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  -- Degenerate case 2: N = 0.
  rcases Nat.eq_zero_or_pos N with rfl | _
  · refine ⟨1, zero_lt_one, fun ω u _ T ↦ ?_⟩
    have hclm_zero : ∀ (L : E →L[ℝ] EuclideanSpace ℝ (Fin 0)), L = 0 := fun L ↦
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have h1 : fderivWithin ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin 0)) ∘ (extChartAt I m₀).symm)
        (extChartAt I m₀).target u = 0 := hclm_zero _
    have h2 : ∑ t ∈ Finset.range T,
        (fderivWithin ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm)
          (extChartAt I m₀).target u).smulRight ((matrixCLM A ^ t) C) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ hclm_zero _
    rw [h1, h2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (apply_nonneg _ _))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  -- Main case: dim M > 0 and N > 0.
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_uniform_chart_iterate_deriv_bound hdim_pos φ hper_fin A C hρ
    hreach Θ hΘ_apply hΘ_cont c K hK
  have hiter_cm : ∀ t : ℕ, ContMDiff I I (2 : WithTop ℕ∞) (φ.symm^[t]) := fun t ↦ by
    induction t with
    | zero => exact contMDiff_id
    | succ s ih => rw [Function.iterate_succ']; exact φ.symm.contMDiff.comp ih
  -- Cover K₀ by finitely many balls mapped into interior(K i₀) with bounded transition deriv.
  have hloc_ball : ∀ u ∈ K₀, ∃ (δ : ℝ) (i₀ : Fin N_cov) (M_u : ℝ),
      0 < δ ∧ 0 < M_u ∧ ball u δ ⊆ (extChartAt I m₀).target ∧
      (∀ z ∈ ball u δ, ∃ hz : (extChartAt I m₀).symm z ∈ (extChartAt I (c i₀)).source,
        (⟨extChartAt I (c i₀) ((extChartAt I m₀).symm z),
          (extChartAt I (c i₀)).map_source hz⟩ : (extChartAt I (c i₀)).target) ∈
            interior (K i₀ : Set (extChartAt I (c i₀)).target) ∧
        ‖fderiv ℝ (extChartAt I (c i₀) ∘ (extChartAt I m₀).symm) z‖ ≤ M_u) := by
    intro u hu
    obtain ⟨i₀, hx_src, hx_int⟩ := hK ((extChartAt I m₀).symm u)
    have hW_open : IsOpen ((extChartAt I m₀).target ∩
        (extChartAt I m₀).symm ⁻¹' ((extChartAt I (c i₀)).source ∩
          extChartAt I (c i₀) ⁻¹'
            (Subtype.val '' interior (K i₀ : Set (extChartAt I (c i₀)).target)))) :=
      (continuousOn_extChartAt_symm m₀).isOpen_inter_preimage (isOpen_extChartAt_target m₀)
        ((continuousOn_extChartAt (c i₀)).isOpen_inter_preimage (isOpen_extChartAt_source (c i₀))
          ((isOpen_extChartAt_target (c i₀)).isOpenMap_subtype_val _ isOpen_interior))
    obtain ⟨δ, hδ_pos, hcb_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hW_open.mem_nhds ⟨hK₀_sub hu, hx_src,
        ⟨⟨extChartAt I (c i₀) ((extChartAt I m₀).symm u), (extChartAt I (c i₀)).map_source hx_src⟩,
          hx_int, rfl⟩⟩)
    have hτ_cont : ContinuousOn
        (fun z ↦ fderiv ℝ (extChartAt I (c i₀) ∘ (extChartAt I m₀).symm) z) (closedBall u δ) := by
      intro z hz
      have hcd := contDiffAt_chart_comp (ψ := id) contMDiff_id (hcb_sub hz).1 (hcb_sub hz).2.1
      exact (hcd.continuousAt_fderiv (by norm_num)).continuousWithinAt
    obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBall u δ).exists_bound_of_continuousOn hτ_cont
    refine ⟨δ, i₀, max M_raw 0 + 1, hδ_pos, by positivity,
      fun z hz ↦ (hcb_sub (ball_subset_closedBall hz)).1, fun z hz ↦ ?_⟩
    have hcb_z := hcb_sub (ball_subset_closedBall hz)
    obtain ⟨w', hw'_int, hw'_eq⟩ := hcb_z.2.2
    have hsub : (⟨extChartAt I (c i₀) ((extChartAt I m₀).symm z),
        (extChartAt I (c i₀)).map_source hcb_z.2.1⟩ : (extChartAt I (c i₀)).target) = w' :=
      Subtype.ext hw'_eq.symm
    refine ⟨hcb_z.2.1, hsub.symm ▸ hw'_int,
      (hM_raw z (ball_subset_closedBall hz)).trans ((le_max_left _ _).trans (by linarith))⟩
  choose δ_u i₀_u M_u hδ_pos hMu_pos hball_tgt hball_prop using hloc_ball
  let idx : Type _ := {u : E // u ∈ K₀}
  obtain ⟨s_fin, hs_cov⟩ := hK₀_comp.elim_finite_subcover
    (fun p : idx ↦ ball p.1 (δ_u p.1 p.2)) (fun _ ↦ isOpen_ball)
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδ_pos u hu)⟩)
  let M₀ : ℝ := 1 + ∑ p ∈ s_fin, M_u p.1 p.2
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ p ∈ s_fin, M_u p.1 p.2 := Finset.sum_nonneg fun p _ ↦ (hMu_pos p.1 p.2).le
    dsimp [M₀]; linarith
  let C_tail : ℝ := M₀ * Real.sqrt B₀ * ‖C‖ + 1
  refine ⟨C_tail, by positivity, fun ω u hu T ↦ ?_⟩
  obtain ⟨p, hp_s, hu_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hu)
  let U : Set E := ball p.1 (δ_u p.1 p.2)
  have hU_tgt : U ⊆ (extChartAt I m₀).target := hball_tgt p.1 p.2
  have hMp_le : M_u p.1 p.2 ≤ M₀ := by
    have h1 := Finset.single_le_sum (fun q _ ↦ (hMu_pos q.1 q.2).le) hp_s
    dsimp [M₀]; linarith
  let F_t : ℕ → E → EuclideanSpace ℝ (Fin N) :=
    fun t z ↦ ω ((φ.symm^[t]) ((extChartAt I m₀).symm z)) • (matrixCLM A ^ t) C
  let F'_t : ℕ → E → (E →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun t z ↦ (fderiv ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm) z).smulRight
      ((matrixCLM A ^ t) C)
  have hFt_diff : ∀ (t : ℕ) (z : E), z ∈ U → HasFDerivAt (F_t t) (F'_t t z) z := fun t z hz ↦ by
    have hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm) z :=
      ((ω.contMDiff.comp (hiter_cm t)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm m₀)).contDiffOn.contDiffAt
          ((isOpen_extChartAt_target m₀).mem_nhds (hU_tgt hz))
    exact (hcd.differentiableAt (by norm_num)).hasFDerivAt.smul_const ((matrixCLM A ^ t) C)
  let u_bd : ℕ → ℝ := fun t ↦
    C_tail * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
      ‖matrixCLM A ^ t‖ ^ ((1 : ℝ) / 2)
  have hu_sum : Summable u_bd := (summable_norm_matrixCLM_pow_rpow_half A hρ).mul_left _
  have hFt_bd : ∀ (t : ℕ) (z : E), z ∈ U → ‖F'_t t z‖ ≤ u_bd t := by
    intro t z hz
    obtain ⟨hz_src, hz_int, hτ_bd⟩ := hball_prop p.1 p.2 z hz
    let x : M := (extChartAt I m₀).symm z
    let y : M := (φ.symm^[t]) x
    obtain ⟨i, hy_src, hy_int⟩ := hK y
    let i₀ := i₀_u p.1 p.2
    let f1 : E → ℝ := (ω : M → ℝ) ∘ (extChartAt I (c i)).symm
    let f2 : E → E := extChartAt I (c i) ∘ (φ.symm^[t]) ∘ (extChartAt I (c i₀)).symm
    let f3 : E → E := extChartAt I (c i₀) ∘ (extChartAt I m₀).symm
    have hf3z : f3 z = extChartAt I (c i₀) x := rfl
    have hf23z : f2 (f3 z) = extChartAt I (c i) y := by
      change extChartAt I (c i)
          ((φ.symm^[t]) ((extChartAt I (c i₀)).symm (extChartAt I (c i₀) x))) =
        extChartAt I (c i) y
      rw [(extChartAt I (c i₀)).left_inv hz_src]
    have hfac_ev : ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm) =ᶠ[𝓝 z] (f1 ∘ f2 ∘ f3) := by
      have h1 : (extChartAt I m₀).symm ⁻¹' (extChartAt I (c i₀)).source ∈ 𝓝 z :=
        ((continuousOn_extChartAt_symm m₀).continuousAt
          ((isOpen_extChartAt_target m₀).mem_nhds (hU_tgt hz))).preimage_mem_nhds
            ((isOpen_extChartAt_source (c i₀)).mem_nhds hz_src)
      have h2 : ((φ.symm^[t]) ∘ (extChartAt I m₀).symm) ⁻¹' (extChartAt I (c i)).source ∈ 𝓝 z :=
        (((hiter_cm t).continuous.continuousAt).comp
          ((continuousOn_extChartAt_symm m₀).continuousAt
            ((isOpen_extChartAt_target m₀).mem_nhds (hU_tgt hz)))).preimage_mem_nhds
              ((isOpen_extChartAt_source (c i)).mem_nhds hy_src)
      filter_upwards [h1, h2] with w hw1 hw2
      change ω ((φ.symm^[t]) ((extChartAt I m₀).symm w)) =
        ω ((extChartAt I (c i)).symm (extChartAt I (c i)
          ((φ.symm^[t]) ((extChartAt I (c i₀)).symm
            (extChartAt I (c i₀) ((extChartAt I m₀).symm w))))))
      change ((φ.symm^[t]) ((extChartAt I m₀).symm w)) ∈ (extChartAt I (c i)).source at hw2
      rw [(extChartAt I (c i₀)).left_inv hw1, (extChartAt I (c i)).left_inv hw2]
    have hf3_diff : DifferentiableAt ℝ f3 z :=
      (contDiffAt_chart_comp (ψ := id) contMDiff_id (hU_tgt hz) hz_src).differentiableAt
        (by norm_num)
    have hf2_diff : DifferentiableAt ℝ f2 (f3 z) := by
      rw [hf3z]
      have harg : (φ.symm^[t]) ((extChartAt I (c i₀)).symm (extChartAt I (c i₀) x)) ∈
          (extChartAt I (c i)).source := by
        rw [(extChartAt I (c i₀)).left_inv hz_src]; exact hy_src
      exact (contDiffAt_chart_comp (hiter_cm t) ((extChartAt I (c i₀)).map_source hz_src)
        harg).differentiableAt (by norm_num)
    have hf1_diff : DifferentiableAt ℝ f1 (f2 (f3 z)) := by
      rw [hf23z]
      have hcd1 := (ω.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (c i))).contDiffOn.contDiffAt
          ((isOpen_extChartAt_target (c i)).mem_nhds ((extChartAt I (c i)).map_source hy_src))
      exact hcd1.differentiableAt (by norm_num)
    have hfderiv_eq : fderiv ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm) z =
        (fderiv ℝ f1 (f2 (f3 z))).comp ((fderiv ℝ f2 (f3 z)).comp (fderiv ℝ f3 z)) := by
      rw [hfac_ev.fderiv_eq]
      exact (hf1_diff.hasFDerivAt.comp z (hf2_diff.hasFDerivAt.comp z hf3_diff.hasFDerivAt)).fderiv
    have hf1_bd : ‖fderiv ℝ f1 (f2 (f3 z))‖ ≤
        ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω := by
      rw [hf23z]
      have hfa := (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 1 (by norm_num) ω
        (apply_nonneg _ _)).mp le_rfl i 1 le_rfl
        ⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy_src⟩ (interior_subset hy_int)
      rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
        norm_iteratedFDerivWithin_one _
          ((uniqueDiffOn_extChartAt_target (c i)) _ ((extChartAt I (c i)).map_source hy_src)),
        fderivWithin_of_mem_nhds
          ((isOpen_extChartAt_target (c i)).mem_nhds ((extChartAt I (c i)).map_source hy_src))]
        at hfa
      exact hfa
    have hf2_bd : ‖matrixCLM A ^ t‖ * ‖fderiv ℝ f2 (f3 z)‖ ≤
        Real.sqrt B₀ * ‖matrixCLM A ^ t‖ ^ ((1 : ℝ) / 2) := by
      rw [hf3z, ← fderivWithin_of_mem_nhds
        ((isOpen_extChartAt_target (c i₀)).mem_nhds ((extChartAt I (c i₀)).map_source hz_src))]
      exact hB₀ i₀ i t x hz_src hy_src hz_int hy_int
    dsimp only [F'_t, u_bd]
    rw [ContinuousLinearMap.norm_smulRight_apply, hfderiv_eq]
    calc ‖(fderiv ℝ f1 (f2 (f3 z))).comp ((fderiv ℝ f2 (f3 z)).comp (fderiv ℝ f3 z))‖ *
            ‖(matrixCLM A ^ t) C‖
        ≤ (‖fderiv ℝ f1 (f2 (f3 z))‖ * (‖fderiv ℝ f2 (f3 z)‖ * ‖fderiv ℝ f3 z‖)) *
            (‖matrixCLM A ^ t‖ * ‖C‖) := by
          refine mul_le_mul ?_ ((matrixCLM A ^ t).le_opNorm C) (norm_nonneg _) (by positivity)
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ f3 z‖ * ‖fderiv ℝ f1 (f2 (f3 z))‖ *
            (‖matrixCLM A ^ t‖ * ‖fderiv ℝ f2 (f3 z)‖) * ‖C‖ := by ring
      _ ≤ M₀ * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
            (Real.sqrt B₀ * ‖matrixCLM A ^ t‖ ^ ((1 : ℝ) / 2)) * ‖C‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg C)
          exact mul_le_mul (mul_le_mul (hτ_bd.trans hMp_le) hf1_bd (norm_nonneg _) hM₀_pos.le)
            hf2_bd (by positivity) (by positivity)
      _ = (M₀ * Real.sqrt B₀ * ‖C‖) * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
            ‖matrixCLM A ^ t‖ ^ ((1 : ℝ) / 2) := by ring
      _ ≤ C_tail * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
            ‖matrixCLM A ^ t‖ ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [C_tail]; linarith) (apply_nonneg _ _))
            (Real.rpow_nonneg (norm_nonneg _) _)
  have hω_bdd : BddAbove (Set.range fun y : M ↦ ‖(ω : M → ℝ) y‖) :=
    (isCompact_range ω.contMDiff.continuous.norm).bddAbove
  have hf0 : Summable (fun t : ℕ ↦ F_t t u) :=
    (linearGS_summable_of_spectralRadius_lt_one A C φ ω hρ hω_bdd ((extChartAt I m₀).symm u)).congr
      fun t ↦ by
        change ω ((φ.toEquiv ^ (-(t : ℤ))) ((extChartAt I m₀).symm u)) • (matrixCLM A ^ t) C =
          ω ((φ.symm^[t]) ((extChartAt I m₀).symm u)) • (matrixCLM A ^ t) C
        rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ t) ((extChartAt I m₀).symm u)]
  have hhasFDeriv := hasFDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
    (convex_ball p.1 (δ_u p.1 p.2)).isPreconnected hFt_diff hFt_bd hu_ball hf0 hu_ball
  have hF_eq : (fun z ↦ ∑' t : ℕ, F_t t z) =
      (Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm := by
    ext z j
    simp only [Function.comp_apply, hΘ_apply, linearGS_apply]
    refine congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) (tsum_congr fun t ↦ ?_)
    change ω ((φ.symm^[t]) ((extChartAt I m₀).symm z)) • (matrixCLM A ^ t) C =
      ω ((φ.toEquiv ^ (-(t : ℤ))) ((extChartAt I m₀).symm z)) • (matrixCLM A ^ t) C
    rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ t) ((extChartAt I m₀).symm z)]
  rw [hF_eq] at hhasFDeriv
  have hfderiv_Θ : fderivWithin ℝ ((Θ ω : M → EuclideanSpace ℝ (Fin N)) ∘ (extChartAt I m₀).symm)
      (extChartAt I m₀).target u = ∑' t : ℕ, F'_t t u := by
    rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds (hK₀_sub hu)),
      hhasFDeriv.fderiv]
  have hsum_F' : Summable (fun t : ℕ ↦ F'_t t u) :=
    Summable.of_norm_bounded hu_sum fun t ↦ hFt_bd t u hu_ball
  have hsum_eq : ∑ t ∈ Finset.range T,
      (fderivWithin ℝ ((ω ∘ (φ.symm^[t])) ∘ (extChartAt I m₀).symm)
        (extChartAt I m₀).target u).smulRight ((matrixCLM A ^ t) C) =
      ∑ t ∈ Finset.range T, F'_t t u :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [F'_t]
      rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target m₀).mem_nhds (hK₀_sub hu))]
  rw [hfderiv_Θ, hsum_eq,
    show (∑' t : ℕ, F'_t t u) - ∑ t ∈ Finset.range T, F'_t t u = ∑' t : ℕ, F'_t (t + T) u by
      rw [← hsum_F'.sum_add_tsum_nat_add T, add_sub_cancel_left]]
  have hsum_tn : Summable (fun t : ℕ ↦ ‖F'_t (t + T) u‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ hFt_bd (t + T) u hu_ball)
      ((summable_nat_add_iff T).mpr hu_sum)
  calc ‖∑' t : ℕ, F'_t (t + T) u‖
      ≤ ∑' t : ℕ, ‖F'_t (t + T) u‖ := norm_tsum_le_tsum_norm hsum_tn
    _ ≤ ∑' t : ℕ, u_bd (t + T) :=
        hsum_tn.tsum_le_tsum (fun t ↦ hFt_bd (t + T) u hu_ball)
          ((summable_nat_add_iff T).mpr hu_sum)
    _ = C_tail * ContMDiffMap.finiteAtlasSeminorm c K 1 (by norm_num) ω *
          ∑' t : ℕ, ‖matrixCLM A ^ (t + T)‖ ^ ((1 : ℝ) / 2) := tsum_mul_left

end MainTheorem

end Papers.arxiv_2108_05024
