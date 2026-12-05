module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality

import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Papers.arxiv_2104_14448.LogSeries
import Papers.arxiv_2104_14448.SmoothPerturbation
import Papers.arxiv_2104_14448.SubharmonicDimOne
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Topology.ConnectedComponents

/-!
# Separation of the Continuous and `C¹`-Smooth Plurisubharmonic Cores on Pseudoconvex Domains

This module formalizes the separation `pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω` on unbounded
pseudoconvex domains `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`2 ≤ n`) from Tobias Harz,
"On smoothing of plurisubharmonic functions on unbounded domains" (`arXiv:2104.14448`).

For every `n ≥ 2`, we construct a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open polydisc `ω ⊆ Ω` such that:

1. There exists a bounded (both above by `0` and below) continuous plurisubharmonic function
   `φ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` with `φ < 0` on `Ω` that is strictly plurisubharmonic
   on `ω`, witnessing `Disjoint ω (pshCoreSmooth 0 Ω)`.
2. Every `C¹`-smooth plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` with
   `ψ < 0` on `Ω` is constant on `ω`, witnessing `ω ⊆ pshCoreSmooth 1 Ω`.

Consequently, `pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω` and `pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω`.

## Main declarations

* `Papers.arxiv_2104_14448.theorem_C0C1_bounded`: strengthened form producing `(Ω, ω)` together
  with a bounded (above and below) continuous negative plurisubharmonic witness `φ` strictly
  plurisubharmonic on `ω`, `C¹` rigidity on `ω`, and the full core relations
  `Disjoint ω (pshCoreSmooth 0 Ω)`, `ω ⊆ pshCoreSmooth 1 Ω`,
  `pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω`, and `pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω`.
* `Papers.arxiv_2104_14448.theorem_C0C1`: separation of continuous and `C¹` plurisubharmonic
  cores on a pseudoconvex domain in `EuclideanSpace ℂ (Fin n)` for every `2 ≤ n`.

## Source correspondence

In `main.tex`:

* `` (Section 1, lines 246–253; proof in Section 3, lines 351–394; lower-bound
  observation in Section 4, line 433): `Papers.arxiv_2104_14448.theorem_C0C1_bounded`,
  `Papers.arxiv_2104_14448.theorem_C0C1`.

## Formalization Notes

In `main.tex` (Section 3, line 375), the proof chooses `‖w₀‖ = 4`
and sublevel threshold `3` and writes `log ‖w - w₀‖ ≤ log 5 < 3 / 4` on `closedBall 0 1`, whereas
`log 5 > 1 > 3 / 4`. Choosing shifted parameters `‖w₀‖ = 5`, sublevel threshold `8`, collar
`3 ≤ ‖w‖ ≤ 4`, and cutoff radius `7 / 2` establishes the exact theorem statement as written.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-! ### Plurisubharmonicity of `log ‖w - w₀‖` on complex inner product spaces -/

section InnerProductLogNorm

private lemma isPlurisubharmonicOn_log_ofReal_norm_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] :
    IsPlurisubharmonicOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) univ := by
  have hcont : ContinuousOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w‖)) univ :=
    (ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp continuous_norm)).continuousOn
  refine ⟨fun _ _ ↦ ENNReal.log_lt_top_iff.2 ENNReal.ofReal_lt_top,
    hcont.upperSemicontinuousOn, fun w _ v hD M hM ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    let ℓ : W →L[ℂ] ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) • innerSL ℂ w
    have hℓ_psh : IsPlurisubharmonicOn (fun y : W ↦ ENNReal.log (ENNReal.ofReal ‖ℓ y‖)) univ :=
      isPlurisubharmonicOn_log_ofReal_norm isOpen_univ ℓ.differentiableOn
    have hℓ_le : ∀ y : W, ‖ℓ y‖ ≤ ‖y‖ := fun y ↦ by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, y⟫_ℂ‖ ≤ ‖y‖
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_le_iff₀ hw_pos]
      exact norm_inner_le_norm w y
    have hℓ_eq : ‖ℓ w‖ = ‖w‖ := by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) * ⟪w, w⟫_ℂ‖ = ‖w‖
      rw [inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hw_pos.le)]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.norm_of_nonneg (sq_nonneg ‖w‖)]
      field_simp [hw_pos.ne']
    have hlog_le : ∀ y : W,
        ENNReal.log (ENNReal.ofReal ‖ℓ y‖) ≤ ENNReal.log (ENNReal.ofReal ‖y‖) := fun y ↦
      ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (hℓ_le y))
    have hdef := hℓ_psh.deficit_lintegral_le (mem_univ w) hD fun θ hθ ↦
      (hlog_le _).trans (hM θ hθ)
    rw [hℓ_eq] at hdef
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_)
      zero_le).trans hdef
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hlog_le _))

private lemma isPlurisubharmonicOn_log_ofReal_norm_sub_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (w₀ : W) :
    IsPlurisubharmonicOn (fun w : W ↦ ENNReal.log (ENNReal.ofReal ‖w - w₀‖)) univ := by
  have hpull := isPlurisubharmonicOn_log_ofReal_norm_inner.comp_continuousLinearMap_add_const
    (ContinuousLinearMap.id ℂ W) (-w₀)
  refine (hpull.mono fun _ _ ↦ trivial).congr fun w _ ↦ ?_
  simp [sub_eq_add_neg]

end InnerProductLogNorm

/-! ### Planar Poisson extension and maximum-principle gluing of continuous PSH functions -/

section PlanarPoissonGluing

private lemma exists_harmonic_extension_unitDisc {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧
      IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((-P ζ : ℝ) : EReal)) (ball 0 1) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = f ζ) ∧
      P 0 = Real.circleAverage f 0 1 := by
  classical
  have hf_abs : ContinuousOn f (sphere 0 |(1 : ℝ)|) := by simpa using hf
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral f 0 1) f
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral f 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = f ζ := fun ζ hζ ↦ piecewise_eq_of_notMem _ _ _ (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hf_abs.circleIntegrable'
  have hfc : CircleIntegrable (fun ζ ↦ (f ζ : ℂ)) 0 1 :=
    (continuous_ofReal.comp_continuousOn hf_abs).circleIntegrable'
  have hF := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hfc
  have hcompl : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1, P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral f 0 1 :=
    fun w hw ↦ Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦ hPb y hy
  have hP_c2 : ContDiffOn ℝ 2 P (ball 0 1) := fun w hw ↦
    ((hhar w (hcompl w hw)).1.congr_of_eventuallyEq (heq_ball w hw)).contDiffWithinAt
  have hP_levi : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.leviForm P w = 0 := fun w hw ↦ by
    have heq2 : TauCeti.planarPoissonIntegral f 0 1 =ᶠ[𝓝 w]
        fun z ↦ (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (f ζ : ℂ)) 0 1).re := by
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds (hcompl w hw)] with z hz
      rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
      exact (re_circleAverage_herglotzRieszKernel_smul hf_abs.circleIntegrable' hz).symm
    rw [TauCeti.leviForm_congr_of_eventuallyEq ((heq_ball w hw).trans heq2)]
    exact TauCeti.leviForm_re_eq_zero (hF w (hcompl w hw)).contDiffAt
  refine ⟨P, ?_, ?_, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact ((hhar ζ (hcompl ζ hζb)).1.continuousAt.congr (heq_ball ζ hζb).symm).continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hf_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hf ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hP_c2.neg).2
      fun w hw v ↦ ?_
    change 0 ≤ (TauCeti.leviForm (-P) w v v).re
    rw [TauCeti.leviForm_neg, hP_levi w hw]; simp
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
      simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]

private lemma nonempty_frontier_of_nonempty_subset_ball {V₀ : Set ℂ} (hopen : IsOpen V₀)
    (hne : V₀.Nonempty) (hsub : V₀ ⊆ ball (0 : ℂ) 1) : (frontier V₀).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClosed V₀ := closure_subset_iff_isClosed.1 fun z hz ↦ by
    by_contra hzV
    have hmem : z ∈ frontier V₀ := ⟨hz, by rwa [hopen.interior_eq]⟩
    rw [hfr] at hmem
    exact hmem
  rcases isPreconnected_univ.subset_or_subset hopen hcl.isOpen_compl disjoint_compl_right
      (fun z _ ↦ em (z ∈ V₀)) with huniv | hcompl
  · have h2 : (2 : ℂ) ∈ ball (0 : ℂ) 1 := hsub (huniv (mem_univ 2))
    rw [mem_ball_zero_iff] at h2
    norm_num at h2
  · obtain ⟨z₀, hz₀⟩ := hne
    exact hcompl (mem_univ z₀) hz₀

private lemma isPlurisubharmonicOn_coe_of_dominate_and_open_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U O : Set V} (hO : IsOpen O) {F G H : V → ℝ}
    (hF_cont : ContinuousOn F U) (hG_cont : ContinuousOn G U)
    (hG_psh : IsPlurisubharmonicOn (fun q ↦ (G q : EReal)) U)
    (hH_psh : IsPlurisubharmonicOn (fun q ↦ (H q : EReal)) (U ∩ O))
    (hGF : ∀ q ∈ U, G q ≤ F q)
    (hFG_out : ∀ q ∈ U, q ∉ O → F q = G q)
    (hFH_in : ∀ q ∈ U ∩ O, F q = H q) :
    IsPlurisubharmonicOn (fun q ↦ (F q : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hF_cont).2 fun q₀ _ v hD ↦ ?_
  let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let γ : ℂ → V := fun ζ ↦ L ζ + q₀
  have hγ_eq : ∀ ζ : ℂ, γ ζ = q₀ + ζ • v := fun ζ ↦ by simp [γ, L, add_comm]
  have hγ_cont : Continuous γ := L.continuous.add continuous_const
  have hγ_cb : ∀ ζ ∈ closedBall (0 : ℂ) 1, γ ζ ∈ U := fun ζ hζ ↦ by
    rw [hγ_eq]; exact hD (mem_image_of_mem _ hζ)
  let f : ℂ → ℝ := fun ζ ↦ F (γ ζ)
  let g : ℂ → ℝ := fun ζ ↦ G (γ ζ)
  let h₀ : ℂ → ℝ := fun ζ ↦ H (γ ζ)
  have hf_cb : ContinuousOn f (closedBall 0 1) := hF_cont.comp hγ_cont.continuousOn hγ_cb
  have hg_cb : ContinuousOn g (closedBall 0 1) := hG_cont.comp hγ_cont.continuousOn hγ_cb
  obtain ⟨P, hP_cont, hnegP_psh, hP_sph, hP0⟩ :=
    exists_harmonic_extension_unitDisc (hf_cb.mono sphere_subset_closedBall)
  have hg_psh : IsPlurisubharmonicOn (fun ζ ↦ (g ζ : EReal)) (ball 0 1) :=
    (hG_psh.comp_continuousLinearMap_add_const L q₀).mono fun ζ hζ ↦
      hγ_cb ζ (ball_subset_closedBall hζ)
  have hgw_psh : IsPlurisubharmonicOn (fun ζ ↦ ((g ζ - P ζ : ℝ) : EReal)) (ball 0 1) :=
    (hg_psh.add hnegP_psh).congr fun ζ _ ↦ by simp [sub_eq_add_neg, EReal.coe_add]
  have hgw_le_zero : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ - P ζ ≤ 0 := by
    have husc : UpperSemicontinuousOn (fun ζ ↦ ((g ζ - P ζ : ℝ) : EReal)) (closedBall 0 1) :=
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
        (hg_cb.sub hP_cont)).upperSemicontinuousOn
    obtain ⟨ζ_fr, hζ_fr, hmax_fr⟩ :=
      (hgw_psh.mono (interior_closedBall (0 : ℂ) one_ne_zero).le).exists_mem_frontier_forall_le
        (isCompact_closedBall (0 : ℂ) 1) (nonempty_closedBall.2 zero_le_one) husc
    have hsph : ζ_fr ∈ sphere (0 : ℂ) 1 := frontier_closedBall_subset_sphere hζ_fr
    have hfr_le : g ζ_fr - P ζ_fr ≤ 0 := by
      rw [hP_sph ζ_fr hsph]
      exact sub_nonpos.2 (hGF _ (hγ_cb ζ_fr (sphere_subset_closedBall hsph)))
    exact fun ζ hζ ↦ (EReal.coe_le_coe_iff.1 (hmax_fr ζ hζ)).trans hfr_le
  let w : ℂ → ℝ := fun ζ ↦ f ζ - P ζ
  have hw_cont : ContinuousOn w (closedBall 0 1) := hf_cb.sub hP_cont
  have hw_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, w ζ = 0 := fun ζ hζ ↦ by simp [w, hP_sph ζ hζ]
  have hw_out : ∀ ζ ∈ closedBall (0 : ℂ) 1, γ ζ ∉ O → w ζ ≤ 0 := fun ζ hζ hout ↦ by
    dsimp only [w, f]
    rw [hFG_out (γ ζ) (hγ_cb ζ hζ) hout]
    exact hgw_le_zero ζ hζ
  have hw_le_zero : ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ 0 := by
    by_contra! hpos_ex
    obtain ⟨ζ_pos, hζ_pos_cb, hζ_pos⟩ := hpos_ex
    obtain ⟨ζ_star, hζ_star_cb, hζ_star_max⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨ζ_pos, hζ_pos_cb⟩ hw_cont
    let M : ℝ := w ζ_star
    have hM_pos : 0 < M := hζ_pos.trans_le (isMaxOn_iff.1 hζ_star_max ζ_pos hζ_pos_cb)
    have hζ_star_b : ζ_star ∈ ball (0 : ℂ) 1 := by
      rw [← ball_union_sphere] at hζ_star_cb
      refine hζ_star_cb.resolve_right fun hsph ↦ ?_
      linarith [hw_sph ζ_star hsph]
    have hζ_star_O : γ ζ_star ∈ O := by
      by_contra hout
      linarith [hw_out ζ_star hζ_star_cb hout]
    let V : Set ℂ := ball (0 : ℂ) 1 ∩ γ ⁻¹' O
    have hV_open : IsOpen V := isOpen_ball.inter (hO.preimage hγ_cont)
    have hζ_star_V : ζ_star ∈ V := ⟨hζ_star_b, hζ_star_O⟩
    let V₀ : Set ℂ := connectedComponentIn V ζ_star
    have hV₀_open : IsOpen V₀ := hV_open.connectedComponentIn
    have hV₀_conn : IsConnected V₀ := isConnected_connectedComponentIn_iff.2 hζ_star_V
    have hV₀_sub : V₀ ⊆ V := connectedComponentIn_subset V ζ_star
    have hh_psh : IsPlurisubharmonicOn (fun ζ ↦ (h₀ ζ : EReal)) V₀ :=
      (hH_psh.comp_continuousLinearMap_add_const L q₀).mono fun ζ hζ ↦
        ⟨hγ_cb ζ (ball_subset_closedBall (hV₀_sub hζ).1), (hV₀_sub hζ).2⟩
    have hw_psh_V₀ : IsPlurisubharmonicOn (fun ζ ↦ (w ζ : EReal)) V₀ := by
      refine (hh_psh.add (hnegP_psh.mono fun ζ hζ ↦ (hV₀_sub hζ).1)).congr fun ζ hζ ↦ ?_
      have heq_fh : f ζ = h₀ ζ :=
        hFH_in (γ ζ) ⟨hγ_cb ζ (ball_subset_closedBall (hV₀_sub hζ).1), (hV₀_sub hζ).2⟩
      simp [w, heq_fh, sub_eq_add_neg, EReal.coe_add]
    have hw_eq_V₀ : ∀ ζ ∈ V₀, w ζ = M := fun ζ hζ ↦ EReal.coe_eq_coe_iff.1 <|
      hw_psh_V₀.eq_of_le_of_isConnected hV₀_open hV₀_conn (mem_connectedComponentIn hζ_star_V)
        (fun ξ hξ ↦ EReal.coe_le_coe_iff.2
          (isMaxOn_iff.1 hζ_star_max ξ (ball_subset_closedBall (hV₀_sub hξ).1))) ζ hζ
    obtain ⟨ζ₁, hζ₁_fr⟩ := nonempty_frontier_of_nonempty_subset_ball hV₀_open
      ⟨ζ_star, mem_connectedComponentIn hζ_star_V⟩ (hV₀_sub.trans inter_subset_left)
    have hcl_sub : closure V₀ ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal ((hV₀_sub.trans inter_subset_left).trans ball_subset_closedBall)
        isClosed_closedBall
    have hζ₁_cb : ζ₁ ∈ closedBall (0 : ℂ) 1 := hcl_sub hζ₁_fr.1
    have hw_ζ₁ : w ζ₁ = M := by
      have : (𝓝[V₀] ζ₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ₁_fr.1
      have ht1 : Tendsto w (𝓝[V₀] ζ₁) (𝓝 (w ζ₁)) :=
        (hw_cont ζ₁ hζ₁_cb).tendsto.mono_left (nhdsWithin_mono ζ₁ (subset_closure.trans hcl_sub))
      have ht2 : Tendsto w (𝓝[V₀] ζ₁) (𝓝 M) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (hw_eq_V₀ ξ hξ).symm)
      exact tendsto_nhds_unique ht1 ht2
    have hζ₁_not_V : ζ₁ ∉ V := TauCeti.frontier_connectedComponentIn_subset_compl hV_open ζ_star
      hζ₁_fr
    rw [← ball_union_sphere] at hζ₁_cb
    rcases hζ₁_cb with hζ₁_b | hζ₁_sph
    · have hout : γ ζ₁ ∉ O := fun hO₁ ↦ hζ₁_not_V ⟨hζ₁_b, hO₁⟩
      linarith [hw_out ζ₁ (ball_subset_closedBall hζ₁_b) hout]
    · linarith [hw_sph ζ₁ hζ₁_sph]
  have hw0 : w 0 ≤ 0 := hw_le_zero 0 (mem_closedBall_self zero_le_one)
  have hf_congr : Real.circleAverage f 0 1 =
      Real.circleAverage (fun ζ ↦ F (q₀ + ζ • v)) 0 1 :=
    Real.circleAverage_congr_sphere fun ζ _ ↦ by dsimp only [f]; rw [hγ_eq]
  have hf0 : f 0 = F q₀ := by simp [f, γ]
  linarith [show f 0 - P 0 ≤ 0 from hw0, hP0, hf_congr, hf0]

end PlanarPoissonGluing

/-! ### Construction and geometric properties of the pseudoconvex domain `Ω` -/

section DomainConstruction

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  refine ⟨⟨0, EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, fun h ↦ ?_⟩⟩
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) (⟨0, by omega⟩ : Fin n) =
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)) (⟨0, by omega⟩ : Fin n) :=
    congrArg (fun p : EuclideanSpace ℂ (Fin n) ↦ p (⟨0, by omega⟩ : Fin n)) h
  simp at h0

private noncomputable def sec3Pot {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) (p : EuclideanSpace ℂ (Fin n)) : EReal :=
  logPotentialSeries a δ (fstCoordCLM hn p) +
    ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
    ((‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)

private noncomputable def sec3Sublevel {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) : Set (EuclideanSpace ℂ (Fin n)) :=
  {p | sec3Pot hn a δ w₀ p < (8 : EReal)}

private noncomputable def sec3Domain {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℂ) (δ : ℕ → ℝ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) : Set (EuclideanSpace ℂ (Fin n)) :=
  connectedComponentIn (sec3Sublevel hn a δ w₀) 0

private lemma isPlurisubharmonicOn_sec3Pot {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (w₀ : EuclideanSpace ℂ (Fin (n - 1))) :
    IsPlurisubharmonicOn (sec3Pot hn (circleApproxPt θ) δ w₀) univ := by
  have h1 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p)) univ := by
    simpa only [preimage_univ] using hσ_psh.comp_continuousLinearMap (fstCoordCLM hn)
  have h2 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖)) univ := by
    simpa only [preimage_univ] using
      (isPlurisubharmonicOn_log_ofReal_norm_sub_inner w₀).comp_continuousLinearMap
        (tailCoordsCLM hn)
  have h3 : IsPlurisubharmonicOn
      (fun p : EuclideanSpace ℂ (Fin n) ↦
        ((‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal)) univ :=
    ((isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ univ_nonempty).isPlurisubharmonicOn).congr
      fun p _ ↦ by simp only [norm_sq_eq_fst_add_tail hn p]
  exact ((h1.add h2).add h3).congr fun _ _ ↦ rfl

private lemma closedPolydisc_subset_sec3Sublevel {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5) :
    prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) ⊆
      sec3Sublevel hn (circleApproxPt θ) δ w₀ := by
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  change sec3Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (z, w)) < (8 : EReal)
  dsimp only [sec3Pot]
  rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hsub_ge : 4 ≤ ‖w - w₀‖ := by
    have htri := norm_sub_norm_le w₀ w
    rw [norm_sub_rev, hw₀] at htri
    linarith
  have hsub_le : ‖w - w₀‖ ≤ 6 :=
    (norm_sub_le w w₀).trans (by linarith [hw₀])
  have hsub_pos : 0 < ‖w - w₀‖ := by linarith
  have hlog_le : Real.log ‖w - w₀‖ ≤ 5 := by
    have hlog6 : Real.log 6 ≤ 5 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact (Real.log_le_log hsub_pos hsub_le).trans hlog6
  have hsq_le : ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg w]
  rw [ENNReal.log_ofReal_of_pos hsub_pos]
  calc
    logPotentialSeries (circleApproxPt θ) δ z +
        ((Real.log ‖w - w₀‖ : ℝ) : EReal) + ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal)
      ≤ ((1 / 4 : ℝ) : EReal) + ((5 : ℝ) : EReal) + ((2 : ℝ) : EReal) :=
        add_le_add (add_le_add (hσ_cb z hz).le (EReal.coe_le_coe_iff.2 hlog_le))
          (EReal.coe_le_coe_iff.2 hsq_le)
    _ = ((29 / 4 : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add]; norm_num
    _ < (8 : EReal) := by
        rw [show (8 : EReal) = ((8 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
        norm_num

private lemma closedPolydisc_subset_sec3Domain {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hσ_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5) :
    prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) ⊆
      sec3Domain hn (circleApproxPt θ) δ w₀ := by
  have hsub := closedPolydisc_subset_sec3Sublevel hn θ hσ_cb hw₀
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) :=
    ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩, map_zero _⟩
  have hpre : IsPreconnected (prodToEuclideanCLE hn ''
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1)) :=
    ((convex_closedBall (0 : ℂ) 1).prod (convex_closedBall 0 1)).isPreconnected.image _
      (prodToEuclideanCLE hn).continuous.continuousOn
  exact hpre.subset_connectedComponentIn h0_mem hsub

private lemma lines_subset_sec3Domain {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δ j)
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5) :
    (∀ z : ℂ, prodToEuclideanCLE hn (z, w₀) ∈ sec3Domain hn (circleApproxPt θ) δ w₀) ∧
      (∀ (j : ℕ) (w : EuclideanSpace ℂ (Fin (n - 1))),
        prodToEuclideanCLE hn (circleApproxPt θ j, w) ∈
          sec3Domain hn (circleApproxPt θ) δ w₀) := by
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω₀ := sec3Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec3Domain hn (circleApproxPt θ) δ w₀
  have hΩ₀_open : IsOpen Ω₀ :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec3Pot hn θ hσ_psh w₀) 8).isOpen
  have hpoly_Ω : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆ Ω :=
    closedPolydisc_subset_sec3Domain hn θ hσ_cb hw₀
  have hsub_Ω : ∀ {S : Set (EuclideanSpace ℂ (Fin n))},
      IsPreconnected S → S ⊆ Ω₀ → (∃ q ∈ S, q ∈ Ω) → S ⊆ Ω := by
    rintro S hS hSΩ₀ ⟨q, hqS, hqΩ⟩
    have heq : connectedComponentIn (sec3Sublevel hn (circleApproxPt θ) δ w₀) q =
        sec3Domain hn (circleApproxPt θ) δ w₀ :=
      (connectedComponentIn_eq hqΩ).symm
    change S ⊆ sec3Domain hn (circleApproxPt θ) δ w₀
    rw [← heq]
    exact hS.subset_connectedComponentIn hqS hSΩ₀
  have hV_sub_Ω₀ : ∀ j : ℕ, (fun w : W ↦ prodToEuclideanCLE hn (circleApproxPt θ j, w)) '' univ ⊆
      Ω₀ := by
    rintro j _ ⟨w, _, rfl⟩
    change sec3Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (circleApproxPt θ j, w)) < 8
    dsimp only [sec3Pot]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE,
      logPotentialSeries_eq_bot_of_eq (hδ_pos j) rfl, EReal.bot_add, EReal.bot_add]
    exact EReal.bot_lt_coe 8
  have hH_sub_Ω₀ : (fun z : ℂ ↦ prodToEuclideanCLE hn (z, w₀)) '' univ ⊆ Ω₀ := by
    rintro _ ⟨z, _, rfl⟩
    change sec3Pot hn (circleApproxPt θ) δ w₀ (prodToEuclideanCLE hn (z, w₀)) < 8
    dsimp only [sec3Pot]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE, sub_self, norm_zero,
      ENNReal.ofReal_zero, ENNReal.log_zero, EReal.add_bot, EReal.bot_add]
    exact EReal.bot_lt_coe 8
  let γ₀ : ℂ → EuclideanSpace ℂ (Fin n) := fun z ↦ prodToEuclideanCLE hn (z, 0)
  have hγ₀_cont : Continuous γ₀ := by fun_prop
  have hcb_γ₀ : closedBall (0 : ℂ) 1 ⊆ γ₀ ⁻¹' Ω₀ := fun z hz ↦
    (hpoly_Ω ⟨(z, 0), ⟨hz, mem_closedBall_self zero_le_one⟩, rfl⟩ |>
      connectedComponentIn_subset Ω₀ 0)
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hΩ₀_open.preimage hγ₀_cont) hcb_γ₀
  obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hδ₀_pos
  let z₀ : ℂ := Complex.exp (Complex.I * (θ j₀ : ℂ))
  have hz₀_cb : z₀ ∈ closedBall (0 : ℂ) 1 := by
    dsimp only [z₀]
    rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have haj₀_ball : circleApproxPt θ j₀ ∈ ball z₀ δ₀ := by
    rw [mem_ball, dist_eq_norm]
    have hdiff : circleApproxPt θ j₀ - z₀ = ((((j₀ : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z₀ := by
      rw [circleApproxPt_def]; dsimp only [z₀]; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_of_nonneg (by positivity),
      show ‖z₀‖ = 1 by dsimp only [z₀]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I],
      mul_one]
    simpa only [one_div] using hj₀
  have hball_Ω : γ₀ '' ball z₀ δ₀ ⊆ Ω := hsub_Ω
    ((convex_ball z₀ δ₀).isPreconnected.image _ hγ₀_cont.continuousOn)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact hthick (Metric.mem_thickening_iff.2 ⟨z₀, hz₀_cb, mem_ball.1 hw⟩))
    ⟨γ₀ z₀, mem_image_of_mem γ₀ (mem_ball_self hδ₀_pos),
      hpoly_Ω ⟨(z₀, 0), ⟨hz₀_cb, mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  have haj₀_zero_Ω : prodToEuclideanCLE hn (circleApproxPt θ j₀, 0) ∈ Ω :=
    hball_Ω (mem_image_of_mem γ₀ haj₀_ball)
  have hVj₀_Ω : (fun w : W ↦ prodToEuclideanCLE hn (circleApproxPt θ j₀, w)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) (hV_sub_Ω₀ j₀)
      ⟨_, mem_image_of_mem _ (mem_univ 0), haj₀_zero_Ω⟩
  have haj₀_w₀_Ω : prodToEuclideanCLE hn (circleApproxPt θ j₀, w₀) ∈ Ω :=
    hVj₀_Ω (mem_image_of_mem _ (mem_univ w₀))
  have hH_Ω : (fun z : ℂ ↦ prodToEuclideanCLE hn (z, w₀)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) hH_sub_Ω₀
      ⟨_, mem_image_of_mem _ (mem_univ (circleApproxPt θ j₀)), haj₀_w₀_Ω⟩
  refine ⟨fun z ↦ hH_Ω (mem_image_of_mem _ (mem_univ z)), fun j w ↦ ?_⟩
  have hVj_Ω : (fun y : W ↦ prodToEuclideanCLE hn (circleApproxPt θ j, y)) '' univ ⊆ Ω :=
    hsub_Ω (isPreconnected_univ.image _ (by fun_prop)) (hV_sub_Ω₀ j)
      ⟨_, mem_image_of_mem _ (mem_univ w₀), hH_Ω (mem_image_of_mem _ (mem_univ _))⟩
  exact hVj_Ω (mem_image_of_mem _ (mem_univ w))

private lemma norm_fst_le_three_of_mem_sec3Sublevel {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ) {δ : ℕ → ℝ}
    (hδ_pos : ∀ j, 0 < δ j) (hδ_sum : Summable δ)
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5)
    {p : EuclideanSpace ℂ (Fin n)} (hp : p ∈ sec3Sublevel hn (circleApproxPt θ) δ w₀)
    (hw_le : ‖tailCoordsCLM hn p‖ ≤ 4) :
    ‖fstCoordCLM hn p‖ ≤ 3 := by
  by_contra! hz_gt
  let z : ℂ := fstCoordCLM hn p
  let w : EuclideanSpace ℂ (Fin (n - 1)) := tailCoordsCLM hn p
  have hgt_one : ∀ j : ℕ, 1 < ‖z - circleApproxPt θ j‖ := fun j ↦ by
    have htri := norm_sub_norm_le z (circleApproxPt θ j)
    have ha_le := norm_circleApproxPt_le_two θ j
    change 3 < ‖z‖ at hz_gt
    linarith
  have hσ_pos : (0 : EReal) < logPotentialSeries (circleApproxPt θ) δ z :=
    logPotentialSeries_pos_of_one_lt_norm_sub (fun j ↦ (hδ_pos j).le) hδ_sum
      ⟨2, norm_circleApproxPt_le_two θ⟩ ⟨0, hδ_pos 0⟩ hgt_one
  have hsub_ge : 1 ≤ ‖w - w₀‖ := by
    have htri := norm_sub_norm_le w₀ w
    rw [norm_sub_rev, hw₀] at htri
    change ‖w‖ ≤ 4 at hw_le
    linarith
  have hlog_nn : (0 : EReal) ≤ ENNReal.log (ENNReal.ofReal ‖w - w₀‖) := by
    rw [ENNReal.log_ofReal_of_pos (zero_lt_one.trans_le hsub_ge)]
    exact EReal.coe_nonneg.2 (Real.log_nonneg hsub_ge)
  have hsq_ge : ((9 : ℝ) : EReal) ≤ ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) := by
    refine EReal.coe_le_coe_iff.2 ?_
    change 3 < ‖z‖ at hz_gt
    nlinarith [sq_nonneg ‖w‖]
  have hge9 : (9 : EReal) ≤ sec3Pot hn (circleApproxPt θ) δ w₀ p := by
    dsimp only [sec3Pot]
    calc
      (9 : EReal) = (0 : EReal) + (0 : EReal) + ((9 : ℝ) : EReal) := by
          rw [zero_add, zero_add]; rfl
      _ ≤ logPotentialSeries (circleApproxPt θ) δ z +
            ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
            ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) :=
          add_le_add (add_le_add hσ_pos.le hlog_nn) hsq_ge
  have hlt8 : sec3Pot hn (circleApproxPt θ) δ w₀ p < (8 : EReal) := hp
  have hlt_lt : (9 : EReal) < (8 : EReal) := hge9.trans_lt hlt8
  rw [show (9 : EReal) = ((9 : ℝ) : EReal) from rfl,
    show (8 : EReal) = ((8 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff] at hlt_lt
  norm_num at hlt_lt

private lemma exists_mem_ball_of_mem_sec3Sublevel_collar {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ)
    {ρ δ : ℕ → ℝ}
    (hσ_out : ∀ z : ℂ, (∀ j, ρ j ≤ ‖z - circleApproxPt θ j‖) →
      ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z)
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5)
    {p : EuclideanSpace ℂ (Fin n)} (hp : p ∈ sec3Sublevel hn (circleApproxPt θ) δ w₀)
    (hw_ge : 3 ≤ ‖tailCoordsCLM hn p‖) (hw_le : ‖tailCoordsCLM hn p‖ ≤ 4) :
    ∃ j : ℕ, fstCoordCLM hn p ∈ ball (circleApproxPt θ j) (ρ j) := by
  by_contra! hnot
  let z : ℂ := fstCoordCLM hn p
  let w : EuclideanSpace ℂ (Fin (n - 1)) := tailCoordsCLM hn p
  have hσ_ge : ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z :=
    hσ_out z fun j ↦ not_lt.1 (by simpa [z, mem_ball, dist_eq_norm] using hnot j)
  have hsub_ge : 1 ≤ ‖w - w₀‖ := by
    have htri := norm_sub_norm_le w₀ w
    rw [norm_sub_rev, hw₀] at htri
    change ‖w‖ ≤ 4 at hw_le
    linarith
  have hlog_nn : (0 : EReal) ≤ ENNReal.log (ENNReal.ofReal ‖w - w₀‖) := by
    rw [ENNReal.log_ofReal_of_pos (zero_lt_one.trans_le hsub_ge)]
    exact EReal.coe_nonneg.2 (Real.log_nonneg hsub_ge)
  have hsq_ge : ((9 : ℝ) : EReal) ≤ ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) := by
    refine EReal.coe_le_coe_iff.2 ?_
    change 3 ≤ ‖w‖ at hw_ge
    nlinarith [sq_nonneg ‖z‖]
  have hge8 : (8 : EReal) ≤ sec3Pot hn (circleApproxPt θ) δ w₀ p := by
    dsimp only [sec3Pot]
    calc
      (8 : EReal) = ((-1 : ℝ) : EReal) + (0 : EReal) + ((9 : ℝ) : EReal) := by
          rw [add_zero, ← EReal.coe_add, show (8 : EReal) = ((8 : ℝ) : EReal) from rfl,
            EReal.coe_eq_coe_iff]
          norm_num
      _ ≤ logPotentialSeries (circleApproxPt θ) δ z +
            ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
            ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) :=
          add_le_add (add_le_add hσ_ge hlog_nn) hsq_ge
  exact (hge8.trans_lt hp).false

end DomainConstruction

/-! ### Continuous bounded strictly PSH witness on `ω` and `C¹` rigidity -/

section WitnessAndRigidity

private lemma exists_bounded_continuous_psh_strictlyPsh {n : ℕ} (hn : 2 ≤ n) (θ : ℕ → ℝ)
    {u : ℂ → ℝ} {ρ δ : ℕ → ℝ} (hu_cont : Continuous u)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (hu_cb : ∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2)
    (hu_bounds : ∀ z : ℂ, 0 ≤ u z ∧ u z ≤ ‖z‖ ^ 2)
    (hdiscs : ∀ j : ℕ, 0 < ρ j ∧ ρ j < 1 ∧
      Disjoint (closedBall (circleApproxPt θ j) (ρ j)) (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (circleApproxPt θ j) (ρ j), u z = 1)
    (hδ_pos : ∀ j, 0 < δ j) (hδ_sum : Summable δ)
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_out : ∀ z : ℂ, (∀ j, ρ j ≤ ‖z - circleApproxPt θ j‖) →
      ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z)
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5) :
    ∃ φ : EuclideanSpace ℂ (Fin n) → ℝ,
      IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) (sec3Domain hn (circleApproxPt θ) δ w₀) ∧
      ContinuousOn φ (sec3Domain hn (circleApproxPt θ) δ w₀) ∧
      (∀ p ∈ sec3Domain hn (circleApproxPt θ) δ w₀, φ p < 0) ∧
      (∃ m : ℝ, ∀ p ∈ sec3Domain hn (circleApproxPt θ) δ w₀, m ≤ φ p) ∧
      IsStrictlyPlurisubharmonicOn (fun p ↦ (φ p : EReal))
        (prodToEuclideanCLE hn ''
          (ball (0 : ℂ) 1 ×ˢ ball (0 : EuclideanSpace ℂ (Fin (n - 1))) 1)) := by
  classical
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω₀ := sec3Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec3Domain hn (circleApproxPt θ) δ w₀
  let ω₀ := prodToEuclideanCLE hn '' (ball (0 : ℂ) 1 ×ˢ ball (0 : W) 1)
  have hΩ_pconv : IsPseudoconvex Ω :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec3Pot hn θ hσ_psh w₀) 8).connectedComponentIn 0
  have hΩ_open : IsOpen Ω := hΩ_pconv.isOpen
  have hΩ_sub_Ω₀ : Ω ⊆ Ω₀ := connectedComponentIn_subset Ω₀ 0
  have hω_open : IsOpen ω₀ :=
    (prodToEuclideanCLE hn).toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hω_ne : ω₀.Nonempty :=
    ⟨0, ⟨(0, 0), ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩, map_zero _⟩⟩
  obtain ⟨lam, hlam_smooth, hlam_range, hlam_pos, hlam_one⟩ := exists_smooth_cutoff_unitInterval
  have hlam_zero : ∀ {t : ℝ}, 1 ≤ t → lam t = 0 := fun {t} ht ↦ by
    have ht0 : t ∈ Ici (0 : ℝ) := zero_le_one.trans ht
    exact le_antisymm (not_lt.1 fun hp ↦ ((hlam_pos t ht0).1 hp).not_ge ht) (hlam_range t ht0).1
  obtain ⟨C, hC_pos, hS_pack⟩ := exists_const_psh_and_strictlyPsh_cutoff_prod (W := W)
    hlam_smooth.contDiffOn hlam_range hlam_pos hlam_one (by norm_num : (0 : ℝ) < 7 / 2)
  rcases hS_pack with ⟨hS_smooth, hS_psh, hS_strict⟩
  let S : ℂ × W → ℝ := fun q ↦ lam (‖q.1‖ ^ 2) * ‖q.2‖ ^ 2 + C * ‖q.1‖ ^ 2
  let c : ℝ := C⁻¹
  have hc_pos : 0 < c := inv_pos.2 hC_pos
  let F : ℂ × W → ℝ := fun q ↦ u q.1 + c * lam (‖q.1‖ ^ 2) * ‖q.2‖ ^ 2
  have hF_cont : Continuous F := by fun_prop
  let U_prod : Set (ℂ × W) := univ ×ˢ ball (0 : W) (7 / 2)
  let O_prod : Set (ℂ × W) := {q : ℂ × W | ‖q.1‖ < 1}
  have hO_prod_open : IsOpen O_prod := isOpen_lt continuous_fst.norm continuous_const
  have hG_psh : IsPlurisubharmonicOn (fun q : ℂ × W ↦ (u q.1 : EReal)) U_prod :=
    (hu_psh.comp_continuousLinearMap (ContinuousLinearMap.fst ℂ ℂ W)).mono (subset_univ _)
  have hH_psh : IsPlurisubharmonicOn (fun q : ℂ × W ↦ ((c * S q : ℝ) : EReal))
      (U_prod ∩ O_prod) :=
    ((hS_psh.const_mul hc_pos.le).congr fun _ _ ↦ (EReal.coe_mul _ _).symm).mono inter_subset_left
  have hF_psh : IsPlurisubharmonicOn (fun q ↦ (F q : EReal)) U_prod :=
    isPlurisubharmonicOn_coe_of_dominate_and_open_eq hO_prod_open hF_cont.continuousOn
      (hu_cont.comp continuous_fst).continuousOn hG_psh hH_psh
      (fun q _ ↦ by
        have hlam_nn := (hlam_range (‖q.1‖ ^ 2) (sq_nonneg _)).1
        change u q.1 ≤ u q.1 + c * lam (‖q.1‖ ^ 2) * ‖q.2‖ ^ 2
        nlinarith [sq_nonneg ‖q.2‖, mul_nonneg hc_pos.le hlam_nn])
      (fun q _ hout ↦ by
        have h1 : 1 ≤ ‖q.1‖ := not_lt.1 hout
        have hsq1 : 1 ≤ ‖q.1‖ ^ 2 := by nlinarith
        change u q.1 + c * lam (‖q.1‖ ^ 2) * ‖q.2‖ ^ 2 = u q.1
        rw [hlam_zero hsq1]; ring)
      (fun q hq ↦ by
        have hq_cb : q.1 ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hq.2.le
        dsimp only [F, S, c]
        rw [hu_cb q.1 hq_cb]
        field_simp [hC_pos.ne']
        ring)
  let φ₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun p ↦
    if ‖tailCoordsCLM hn p‖ < 7 / 2 then F ((prodToEuclideanCLE hn).symm p) else 1
  let U₁ : Set (EuclideanSpace ℂ (Fin n)) := Ω ∩ {p | ‖tailCoordsCLM hn p‖ < 7 / 2}
  let U₂ : Set (EuclideanSpace ℂ (Fin n)) := Ω ∩ {p | 3 < ‖tailCoordsCLM hn p‖}
  have hU₁_open : IsOpen U₁ :=
    hΩ_open.inter (isOpen_lt (tailCoordsCLM hn).continuous.norm continuous_const)
  have hU₂_open : IsOpen U₂ :=
    hΩ_open.inter (isOpen_lt continuous_const (tailCoordsCLM hn).continuous.norm)
  have hφ₀_U₁ : ∀ p ∈ U₁, φ₀ p = F ((prodToEuclideanCLE hn).symm p) := fun _ hp ↦ by
    dsimp only [φ₀]; split_ifs with hlt <;> [rfl; exact (hlt hp.2).elim]
  have hφ₀_U₂ : ∀ p ∈ U₂, φ₀ p = 1 := fun p ⟨hpΩ, hgt3⟩ ↦ by
    dsimp only [φ₀]
    split_ifs with hlt
    · obtain ⟨j, hj⟩ := exists_mem_ball_of_mem_sec3Sublevel_collar hn θ hσ_out hw₀
        (hΩ_sub_Ω₀ hpΩ) (by change 3 < ‖tailCoordsCLM hn p‖ at hgt3; linarith) (by linarith)
      have hu1 : u (fstCoordCLM hn p) = 1 := (hdiscs j).2.2.2 _ hj
      have hnot_cb : fstCoordCLM hn p ∉ closedBall (0 : ℂ) 1 :=
        Set.disjoint_left.1 (hdiscs j).2.2.1 (ball_subset_closedBall hj)
      have hgt1 : 1 < ‖fstCoordCLM hn p‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hnot_cb)
      have hsq1 : 1 ≤ ‖fstCoordCLM hn p‖ ^ 2 := by nlinarith
      dsimp only [F]
      rw [prodToEuclideanCLE_symm_apply, hu1, hlam_zero hsq1]
      ring
    · rfl
  have hF_pull_cont : Continuous fun p ↦ F ((prodToEuclideanCLE hn).symm p) :=
    hF_cont.comp (prodToEuclideanCLE hn).symm.continuous
  have hF_pull_psh : IsPlurisubharmonicOn
      (fun p ↦ (F ((prodToEuclideanCLE hn).symm p) : EReal)) U₁ :=
    (hF_psh.comp_continuousLinearMap
      ((prodToEuclideanCLE hn).symm : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ × W)).mono fun p hp ↦
        ⟨mem_univ _, by simpa [mem_ball_zero_iff] using hp.2⟩
  have hφ₀_cont_U₁ : ContinuousOn φ₀ U₁ := hF_pull_cont.continuousOn.congr hφ₀_U₁
  have hφ₀_cont_U₂ : ContinuousOn φ₀ U₂ := continuousOn_const.congr hφ₀_U₂
  have hφ₀_psh_U₁ : IsPlurisubharmonicOn (fun p ↦ (φ₀ p : EReal)) U₁ :=
    hF_pull_psh.congr fun p hp ↦ by dsimp only; rw [hφ₀_U₁ p hp]
  have hφ₀_psh_U₂ : IsPlurisubharmonicOn (fun p ↦ (φ₀ p : EReal)) U₂ :=
    (isPlurisubharmonicOn_coe_const 1 U₂).congr fun p hp ↦ by dsimp only; rw [hφ₀_U₂ p hp]
  have hcover : ∀ p ∈ Ω, p ∈ U₁ ∨ p ∈ U₂ := fun p hp ↦ by
    rcases lt_or_ge ‖tailCoordsCLM hn p‖ (7 / 2) with hlt | hge
    · exact .inl ⟨hp, hlt⟩
    · exact .inr ⟨hp, by change 3 < ‖tailCoordsCLM hn p‖; linarith⟩
  have hφ₀_cont : ContinuousOn φ₀ Ω := fun p hp ↦ by
    rcases hcover p hp with hp1 | hp2
    · exact (hφ₀_cont_U₁.continuousAt (hU₁_open.mem_nhds hp1)).continuousWithinAt
    · exact (hφ₀_cont_U₂.continuousAt (hU₂_open.mem_nhds hp2)).continuousWithinAt
  have hφ₀_psh : IsPlurisubharmonicOn (fun p ↦ (φ₀ p : EReal)) Ω :=
    isPlurisubharmonicOn_of_locally hΩ_open fun p hp ↦ by
      rcases hcover p hp with hp1 | hp2
      · exact ⟨U₁, hU₁_open, hp1, inter_subset_left, hφ₀_psh_U₁⟩
      · exact ⟨U₂, hU₂_open, hp2, inter_subset_left, hφ₀_psh_U₂⟩
  let M₀ : ℝ := 10 + c * (7 / 2) ^ 2
  have hφ₀_bounds : ∀ p ∈ Ω, 0 ≤ φ₀ p ∧ φ₀ p ≤ M₀ := fun p hp ↦ by
    dsimp only [φ₀, M₀]
    split_ifs with hlt
    · have hz_le3 : ‖fstCoordCLM hn p‖ ≤ 3 :=
        norm_fst_le_three_of_mem_sec3Sublevel hn θ hδ_pos hδ_sum hw₀ (hΩ_sub_Ω₀ hp) (by linarith)
      have hu_b := hu_bounds (fstCoordCLM hn p)
      have hu_le9 : u (fstCoordCLM hn p) ≤ 9 :=
        hu_b.2.trans (by nlinarith [norm_nonneg (fstCoordCLM hn p)])
      have hlam_b := hlam_range (‖fstCoordCLM hn p‖ ^ 2) (sq_nonneg _)
      have hw_sq : ‖tailCoordsCLM hn p‖ ^ 2 ≤ (7 / 2) ^ 2 := by
        nlinarith [norm_nonneg (tailCoordsCLM hn p)]
      have hterm_le : c * lam (‖fstCoordCLM hn p‖ ^ 2) * ‖tailCoordsCLM hn p‖ ^ 2 ≤
          c * (7 / 2) ^ 2 := by
        have h1 : lam (‖fstCoordCLM hn p‖ ^ 2) * ‖tailCoordsCLM hn p‖ ^ 2 ≤ 1 * (7 / 2) ^ 2 :=
          mul_le_mul hlam_b.2 hw_sq (sq_nonneg _) zero_le_one
        nlinarith
      have hterm_nn : 0 ≤ c * lam (‖fstCoordCLM hn p‖ ^ 2) * ‖tailCoordsCLM hn p‖ ^ 2 :=
        mul_nonneg (mul_nonneg hc_pos.le hlam_b.1) (sq_nonneg _)
      dsimp only [F]
      rw [prodToEuclideanCLE_symm_apply]
      exact ⟨by linarith [hu_b.1], by linarith⟩
    · exact ⟨zero_le_one, by linarith [hc_pos]⟩
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun p ↦ φ₀ p - (M₀ + 1)
  let g_inv : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ × W := (prodToEuclideanCLE hn).symm
  let φ_sm : EuclideanSpace ℂ (Fin n) → ℝ := fun p ↦ c * S (g_inv p) - (M₀ + 1)
  have hφ_sm_smooth : ContDiff ℝ (⊤ : ℕ∞) φ_sm :=
    (contDiff_const.mul (hS_smooth.comp (g_inv.restrictScalars ℝ).contDiff)).sub contDiff_const
  have hφ_eq_sm : EqOn φ_sm φ ω₀ := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw_lt : ‖w‖ < 7 / 2 := (mem_ball_zero_iff.1 hw).trans (by norm_num)
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hgi : g_inv (prodToEuclideanCLE hn (z, w)) = (z, w) :=
      (prodToEuclideanCLE hn).symm_apply_apply (z, w)
    dsimp only [φ_sm, φ, φ₀]
    rw [hgi, tailCoordsCLM_prodToEuclideanCLE]
    split_ifs
    dsimp only [F, S, c]
    rw [(prodToEuclideanCLE hn).symm_apply_apply, hu_cb z hz_cb]
    field_simp [hC_pos.ne']
    ring
  have hφ_sm_strict : ∀ p ∈ ω₀, TauCeti.IsStrictlyPlurisubharmonicAt φ_sm p := by
    rintro p ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hgi : g_inv (prodToEuclideanCLE hn (z, w)) = (z, w) :=
      (prodToEuclideanCLE hn).symm_apply_apply (z, w)
    have hq_mem :
        g_inv (prodToEuclideanCLE hn (z, w)) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : W) (7 / 2) := by
      rw [hgi]
      exact ⟨hz, ball_subset_ball (by norm_num) hw⟩
    have hg_fderiv : fderiv ℂ g_inv (prodToEuclideanCLE hn (z, w)) = g_inv := g_inv.fderiv
    have hcomp_strict : TauCeti.IsStrictlyPlurisubharmonicAt (S ∘ g_inv)
        (prodToEuclideanCLE hn (z, w)) :=
      (hS_strict _ hq_mem).comp ((hS_smooth.of_le (by simp)).contDiffAt)
        g_inv.contDiff.contDiffAt (by
          rw [hg_fderiv]
          exact (prodToEuclideanCLE hn).symm.injective)
    rw [TauCeti.isStrictlyPlurisubharmonicAt_iff] at hcomp_strict ⊢
    intro v hv
    have hfun : φ_sm = c • (S ∘ g_inv) + fun _ ↦ -(M₀ + 1) :=
      funext fun q ↦ by simp [φ_sm, sub_eq_add_neg]
    have hsm_c2 : ContDiffAt ℝ 2 (c • (S ∘ g_inv)) (prodToEuclideanCLE hn (z, w)) :=
      (((hS_smooth.comp (g_inv.restrictScalars ℝ).contDiff).const_smul c).of_le
        (by simp)).contDiffAt
    have hconst_levi : TauCeti.leviForm (fun _ : EuclideanSpace ℂ (Fin n) ↦ -(M₀ + 1))
        (prodToEuclideanCLE hn (z, w)) = 0 := by
      change TauCeti.leviForm (fun _ ↦ (( -(M₀ + 1) : ℝ) : ℂ).re) _ = 0
      exact TauCeti.leviForm_re_eq_zero contDiffAt_const
    rw [hfun, TauCeti.leviForm_add hsm_c2 contDiffAt_const, TauCeti.leviForm_smul,
      hconst_levi, add_zero]
    simp only [LinearMap.smul_apply, smul_eq_mul, re_ofReal_mul]
    exact mul_pos hc_pos (hcomp_strict v hv)
  have hφ_strict : IsStrictlyPlurisubharmonicOn (fun p ↦ (φ p : EReal)) ω₀ :=
    (isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hω_open hω_ne
      (hφ_sm_smooth.of_le (by simp)).contDiffOn hφ_sm_strict).congr
      fun p hp ↦ congrArg ((↑) : ℝ → EReal) (hφ_eq_sm hp)
  refine ⟨φ, ?_, hφ₀_cont.sub continuousOn_const, fun p hp ↦ ?_,
    ⟨-(M₀ + 1), fun p hp ↦ by dsimp only [φ]; linarith [(hφ₀_bounds p hp).1]⟩, hφ_strict⟩
  · exact (hφ₀_psh.add (isPlurisubharmonicOn_coe_const (-(M₀ + 1)) Ω)).congr fun p _ ↦ by
      simp [φ, sub_eq_add_neg, EReal.coe_add]
  · dsimp only [φ]; linarith [(hφ₀_bounds p hp).2]

private lemma const_on_polydisc_of_contDiffOn_one_psh_neg {n : ℕ} (hn : 2 ≤ n) {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ))
    {δ : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ j)
    (hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ)
    (hσ_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal))
    {w₀ : EuclideanSpace ℂ (Fin (n - 1))} (hw₀ : ‖w₀‖ = 5)
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hψ_psh : IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal))
      (sec3Domain hn (circleApproxPt θ) δ w₀))
    (hψ_c1 : ContDiffOn ℝ 1 ψ (sec3Domain hn (circleApproxPt θ) δ w₀))
    (hψ_neg : ∀ p ∈ sec3Domain hn (circleApproxPt θ) δ w₀, ψ p < 0) :
    ∃ c : ℝ, ∀ p ∈ prodToEuclideanCLE hn ''
      (ball (0 : ℂ) 1 ×ˢ ball (0 : EuclideanSpace ℂ (Fin (n - 1))) 1), ψ p = c := by
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω := sec3Domain hn (circleApproxPt θ) δ w₀
  have hΩ_open : IsOpen Ω :=
    ((isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec3Pot hn θ hσ_psh w₀) 8).connectedComponentIn 0).isOpen
  have hpoly_Ω : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆ Ω :=
    closedPolydisc_subset_sec3Domain hn θ hσ_cb hw₀
  obtain ⟨hH_mem, hV_mem⟩ := lines_subset_sec3Domain hn θ hδ_pos hσ_psh hσ_cb hw₀
  let L_fst : ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (prodToEuclideanCLE hn : ℂ × W →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.inl ℂ ℂ W)
  let L_snd : W →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (prodToEuclideanCLE hn : ℂ × W →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.inr ℂ ℂ W)
  have hL_fst_add : ∀ (z : ℂ) (w : W),
      L_fst z + prodToEuclideanCLE hn (0, w) = prodToEuclideanCLE hn (z, w) := fun z w ↦ by
    dsimp only [L_fst]
    change prodToEuclideanCLE hn (z, 0) + prodToEuclideanCLE hn (0, w) = _
    rw [← map_add]; simp
  have hL_snd_add : ∀ (z : ℂ) (w : W),
      L_snd w + prodToEuclideanCLE hn (z, 0) = prodToEuclideanCLE hn (z, w) := fun z w ↦ by
    dsimp only [L_snd]
    change prodToEuclideanCLE hn (0, w) + prodToEuclideanCLE hn (z, 0) = _
    rw [← map_add]; simp
  let c₀ : ℝ := ψ (prodToEuclideanCLE hn (0, w₀))
  have hH_const : ∀ z : ℂ, ψ (prodToEuclideanCLE hn (z, w₀)) = c₀ := fun z ↦ by
    have hpsh_H : IsPlurisubharmonicOn
        (fun ζ : ℂ ↦ (ψ (L_fst ζ + prodToEuclideanCLE hn (0, w₀)) : EReal)) univ := by
      have hp := hψ_psh.comp_continuousLinearMap_add_const L_fst (prodToEuclideanCLE hn (0, w₀))
      have huniv : {w : ℂ | L_fst w + prodToEuclideanCLE hn (0, w₀) ∈ Ω} = univ := by
        ext ζ
        change L_fst ζ + prodToEuclideanCLE hn (0, w₀) ∈ Ω ↔ ζ ∈ univ
        rw [hL_fst_add]
        exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hH_mem ζ⟩
      change IsPlurisubharmonicOn _ {w : ℂ | L_fst w + prodToEuclideanCLE hn (0, w₀) ∈ Ω} at hp
      rwa [huniv] at hp
    have heq := hpsh_H.eq_const_of_bddAbove_complex (M := 0)
      (fun ζ ↦ EReal.coe_le_coe_iff.2 (by rw [hL_fst_add]; exact (hψ_neg _ (hH_mem ζ)).le)) z 0
    rw [hL_fst_add, hL_fst_add] at heq
    exact EReal.coe_eq_coe_iff.1 heq
  have hV_const : ∀ (j : ℕ) (w : W), ψ (prodToEuclideanCLE hn (circleApproxPt θ j, w)) = c₀ :=
    fun j w ↦ by
      let z_j : ℂ := circleApproxPt θ j
      have hpsh_V : IsPlurisubharmonicOn
          (fun y : W ↦ (ψ (L_snd y + prodToEuclideanCLE hn (z_j, 0)) : EReal)) univ := by
        have hp := hψ_psh.comp_continuousLinearMap_add_const L_snd (prodToEuclideanCLE hn (z_j, 0))
        have huniv : {y : W | L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω} = univ := by
          ext y
          change L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω ↔ y ∈ univ
          rw [hL_snd_add]
          exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hV_mem j y⟩
        change IsPlurisubharmonicOn _ {y : W | L_snd y + prodToEuclideanCLE hn (z_j, 0) ∈ Ω} at hp
        rwa [huniv] at hp
      have heq := hpsh_V.eq_const_of_bddAbove_univ (M := 0)
        (fun y ↦ EReal.coe_le_coe_iff.2 (by rw [hL_snd_add]; exact (hψ_neg _ (hV_mem j y)).le))
        w w₀
      rw [hL_snd_add, hL_snd_add] at heq
      exact (EReal.coe_eq_coe_iff.1 heq).trans (hH_const z_j)
  refine ⟨c₀, ?_⟩
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  let ι_w : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ L_fst ζ + prodToEuclideanCLE hn (0, w)
  have hι_eq : ∀ ζ : ℂ, ι_w ζ = prodToEuclideanCLE hn (ζ, w) := fun ζ ↦ hL_fst_add ζ w
  have hι_c1 : ContDiff ℝ 1 ι_w :=
    ((L_fst.restrictScalars ℝ).contDiff.add contDiff_const).of_le le_top
  let U_w : Set ℂ := {ζ : ℂ | ι_w ζ ∈ Ω}
  have hUw_open : IsOpen U_w := hΩ_open.preimage hι_c1.continuous
  have hcb_Uw : closedBall (0 : ℂ) 1 ⊆ U_w := fun ζ hζ ↦ by
    change ι_w ζ ∈ Ω
    rw [hι_eq]
    exact hpoly_Ω ⟨(ζ, w), ⟨hζ, ball_subset_closedBall hw⟩, rfl⟩
  let v : ℂ → ℝ := fun ζ ↦ ψ (ι_w ζ) - c₀ + 1
  have hv_c1 : ContDiffOn ℝ 1 v U_w :=
    ((hψ_c1.comp hι_c1.contDiffOn fun _ hζ ↦ hζ).sub contDiffOn_const).add contDiffOn_const
  have hv_psh : IsPlurisubharmonicOn (fun ζ ↦ (v ζ : EReal)) U_w :=
    ((hψ_psh.comp_continuousLinearMap_add_const L_fst (prodToEuclideanCLE hn (0, w))).add
      (isPlurisubharmonicOn_coe_const (-c₀ + 1) U_w)).congr fun ζ _ ↦ by
        simp [v, ι_w, sub_eq_add_neg, add_assoc, EReal.coe_add]
  have hv_pts : ∀ j : ℕ,
      ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) ∈ U_w →
      v (((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) = 1 :=
    fun j _ ↦ by
      rw [← circleApproxPt_def]
      dsimp only [v]
      rw [hι_eq, hV_const j w]
      ring
  have hv1 := eq_one_on_closedBall_of_contDiffOn_one_subharmonic hθ_dense hUw_open hcb_Uw hv_c1
    hv_psh hv_pts z (ball_subset_closedBall hz)
  dsimp only [v] at hv1
  rw [hι_eq] at hv1
  linarith

end WitnessAndRigidity

/-! ### Main theorems: separation of `c⁰(Ω)` and `c¹(Ω)` on a pseudoconvex domain -/

section MainTheorems

/-- For every `n ≥ 2`, there exist a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open subset `ω ⊆ Ω` such that:
1. `Ω` admits a continuous plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ` that is
   strictly negative on `Ω`, bounded from below on `Ω`, and strictly plurisubharmonic on `ω`;
2. every `C¹`-smooth plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` with `ψ < 0` on
   `Ω` is constant on `ω`;
3. `Disjoint ω (pshCoreSmooth 0 Ω)`, `ω ⊆ pshCoreSmooth 1 Ω`,
   `pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω`, and `pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω`. -/
theorem theorem_C0C1_bounded {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (ω₀ : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsOpen ω₀ ∧ ω₀.Nonempty ∧ ω₀ ⊆ Ω ∧
      (∃ φ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) Ω ∧
        ContinuousOn φ Ω ∧
        (∀ p ∈ Ω, φ p < 0) ∧
        (∃ m : ℝ, ∀ p ∈ Ω, m ≤ φ p) ∧
        IsStrictlyPlurisubharmonicOn (fun p ↦ (φ p : EReal)) ω₀) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
        ContDiffOn ℝ 1 ψ Ω →
        (∀ p ∈ Ω, ψ p < 0) →
        ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c) ∧
      Disjoint ω₀ (pshCoreSmooth 0 Ω) ∧
      ω₀ ⊆ pshCoreSmooth 1 Ω ∧
      pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω ∧
      pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace hn
  obtain ⟨θ, _, hθ_dense⟩ := exists_dense_seq_Icc_two_pi
  obtain ⟨u, ρ, hu_cont, hu_psh, hu_cb, hu_bounds, hdiscs₀⟩ :=
    exists_continuous_subharmonic_eq_one_on_discs (θ := θ)
  have hdiscs : ∀ j : ℕ, 0 < ρ j ∧ ρ j < 1 ∧
      Disjoint (closedBall (circleApproxPt θ j) (ρ j)) (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (circleApproxPt θ j) (ρ j), u z = 1 := by
    simpa only [← circleApproxPt_def] using hdiscs₀
  obtain ⟨δ, hδ_pos, hδ_sum, hσ_psh, hσ_cb, hσ_out⟩ :=
    exists_weights_logPotential_sec3 θ fun j ↦ ⟨(hdiscs j).1, (hdiscs j).2.1⟩
  obtain ⟨w₀, hw₀⟩ := exists_norm_eq_in_tail hn (by norm_num : (0 : ℝ) ≤ 5)
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let Ω₀ := sec3Sublevel hn (circleApproxPt θ) δ w₀
  let Ω := sec3Domain hn (circleApproxPt θ) δ w₀
  let ω₀ := prodToEuclideanCLE hn '' (ball (0 : ℂ) 1 ×ˢ ball (0 : W) 1)
  have hΩ_pconv : IsPseudoconvex Ω :=
    (isPseudoconvex_sublevel_of_isPlurisubharmonicOn
      (isPlurisubharmonicOn_sec3Pot hn θ hσ_psh w₀) 8).connectedComponentIn 0
  have hΩ_open : IsOpen Ω := hΩ_pconv.isOpen
  have hpoly_Ω := closedPolydisc_subset_sec3Domain hn θ hσ_cb hw₀
  have h0_Ω₀ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₀ :=
    connectedComponentIn_subset Ω₀ 0
      (hpoly_Ω ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩,
        map_zero _⟩)
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.2 h0_Ω₀
  have hω_open : IsOpen ω₀ :=
    (prodToEuclideanCLE hn).toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hω_ne : ω₀.Nonempty :=
    ⟨0, ⟨(0, 0), ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩, map_zero _⟩⟩
  have hω_sub : ω₀ ⊆ Ω :=
    (image_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)).trans hpoly_Ω
  obtain ⟨φ, hφ_psh, hφ_cont, hφ_neg, hφ_lb, hφ_strict⟩ :=
    exists_bounded_continuous_psh_strictlyPsh hn θ hu_cont hu_psh hu_cb hu_bounds hdiscs hδ_pos
      hδ_sum hσ_psh hσ_out hw₀
  have hpart2 : ∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
      IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
      ContDiffOn ℝ 1 ψ Ω → (∀ p ∈ Ω, ψ p < 0) → ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c :=
    fun _ hψ_psh hψ_c1 hψ_neg ↦
      const_on_polydisc_of_contDiffOn_one_psh_neg hn hθ_dense hδ_pos hσ_psh hσ_cb hw₀
        hψ_psh hψ_c1 hψ_neg
  have hdisj : Disjoint ω₀ (pshCoreSmooth 0 Ω) := by
    rw [pshCoreSmooth_def]
    exact disjoint_pshCoreWith_of_exists_strictlyPsh_of_ne_bot hω_open hω_sub hφ_psh
      ⟨φ, by rwa [WithTop.coe_zero, contDiffOn_zero], eqOn_refl _ _⟩
      ⟨0, fun p hp ↦ EReal.coe_le_coe_iff.2 (hφ_neg p hp).le⟩
      (fun _ _ ↦ EReal.coe_ne_bot _) hφ_strict
  have hsub_core1 : ω₀ ⊆ pshCoreSmooth 1 Ω := by
    rw [pshCoreSmooth_def]
    refine subset_pshCoreWith_of_forall_constOn hω_open hω_sub
      (fun _ c ⟨f, hf, heq⟩ ↦ ⟨fun p ↦ f p + c, hf.add contDiffOn_const,
        fun p hp ↦ by dsimp only; rw [heq hp, EReal.coe_add]⟩)
      fun ψE hψE ⟨f, hf_c1, heq⟩ hlt0 ↦ ?_
    obtain ⟨c, hc⟩ := hpart2 f (hψE.congr heq) hf_c1 fun p hp ↦
      EReal.coe_lt_coe_iff.1 ((heq hp).symm.trans_lt (hlt0 p hp))
    exact ⟨(c : EReal), fun p hp ↦ (heq (hω_sub hp)).trans (congrArg ((↑) : ℝ → EReal) (hc p hp))⟩
  have hne_cores : pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω := fun heq ↦ by
    obtain ⟨p₀, hp₀⟩ := hω_ne
    exact disjoint_left.1 hdisj hp₀ (heq ▸ hsub_core1 hp₀)
  have hssub : pshCoreSmooth 0 Ω ⊂ pshCoreSmooth 1 Ω :=
    ssubset_iff_subset_ne.2 ⟨pshCoreSmooth_mono (by norm_num : (0 : ℕ∞) ≤ 1) Ω, hne_cores⟩
  exact ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_cont, hφ_neg, hφ_lb, hφ_strict⟩,
    hpart2, hdisj, hsub_core1, hssub, hne_cores⟩

/-- For every `n ≥ 2`, there exist a connected pseudoconvex open domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)` and a nonempty open subset `ω ⊆ Ω` such that:
1. there exists a continuous plurisubharmonic function `φ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω`
   with `φ < 0` on `Ω` that is strictly plurisubharmonic on `ω`;
2. every `C¹`-smooth plurisubharmonic function `ψ : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` with
   `ψ < 0` on `Ω` is constant on `ω`;
and in particular `pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω`. -/
theorem theorem_C0C1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Set (EuclideanSpace ℂ (Fin n))) (ω₀ : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen Ω ∧ IsConnected Ω ∧ IsPseudoconvex Ω ∧
      IsOpen ω₀ ∧ ω₀.Nonempty ∧ ω₀ ⊆ Ω ∧
      (∃ φ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (φ p : EReal)) Ω ∧
        ContinuousOn φ Ω ∧
        (∀ p ∈ Ω, φ p < 0) ∧
        IsStrictlyPlurisubharmonicOn (fun p ↦ (φ p : EReal)) ω₀) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
        IsPlurisubharmonicOn (fun p ↦ (ψ p : EReal)) Ω →
        ContDiffOn ℝ 1 ψ Ω →
        (∀ p ∈ Ω, ψ p < 0) →
        ∃ c : ℝ, ∀ p ∈ ω₀, ψ p = c) ∧
      pshCoreSmooth 0 Ω ≠ pshCoreSmooth 1 Ω := by
  obtain ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_cont, hφ_neg, _, hφ_strict⟩, hpart2, _, _, _, hne⟩ := theorem_C0C1_bounded hn
  exact ⟨Ω, ω₀, hΩ_open, hΩ_conn, hΩ_pconv, hω_open, hω_ne, hω_sub,
    ⟨φ, hφ_psh, hφ_cont, hφ_neg, hφ_strict⟩, hpart2, hne⟩

end MainTheorems

end Papers.arxiv_2104_14448
