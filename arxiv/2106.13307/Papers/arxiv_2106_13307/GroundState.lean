module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.PrincipalEigenvalue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2106_13307.DysonPDE
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Ground State Construction, Strict Positivity, Simplicity, and Far-Field Asymptotics

Formalizes the normalized strictly positive ground state `ψ = groundState` of `L = (1/2) Δ + v`
at `λ₀ = principalEigenvalue`, simplicity of `λ₀` (`stationaryOp_eigenfunction_principal_eq_smul`),
rank-1 spectral projection `proj_singleton_principalEigenvalue_eq`, orthogonal-complement decay
`norm_dysonOp_le_of_orthogonal`, Helmholtz integral representation `groundState_eq_helmholtzConv`,
and directional far-field asymptotics `groundState_asymptotic_atInfty` (`\label{ppsi}`,
`\label{intrep}`) from Sections 1–2 (`main.tex` lines 143–145, 202–216, 360–365) of Koralov and
Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Distributions ENNReal LinearPMap NNReal ZeroAtInfty

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Strict Sign Rigidity, Ground State Existence, and Basic API -/

section GroundStateConstruction

variable {d : ℕ}

private lemma inner_pos_of_pos_on_L2 {f g : Space d → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x)
    (hf_mem : MemLp f 2 (volume : Measure (Space d)))
    (hg_mem : MemLp g 2 (volume : Measure (Space d))) :
    0 < ⟪hf_mem.toLp f, hg_mem.toLp g⟫_ℝ := by
  have hint_pos : 0 < ∫ x : Space d, f x * g x := by
    have hfg_int : Integrable (fun x : Space d ↦ f x * g x) volume :=
      (hf_mem.integrable_mul hg_mem).congr (ae_of_all _ fun _ ↦ rfl)
    obtain ⟨x_min, _, hmin⟩ := (isCompact_closedBall (0 : Space d) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (hf.mul hg).continuousOn
    let c₀ : ℝ := f x_min * g x_min
    have hc₀ : 0 < c₀ := mul_pos (hf_pos x_min) (hg_pos x_min)
    have hball_pos : 0 < (volume : Measure (Space d)).real (Metric.closedBall 0 1) := by
      rw [Measure.real_def, ENNReal.toReal_pos_iff]
      exact ⟨(Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall), measure_closedBall_lt_top⟩
    have hlow : (Metric.closedBall (0 : Space d) 1).indicator (fun _ ↦ c₀) ≤
        fun x ↦ f x * g x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : Space d) 1
      · rw [Set.indicator_of_mem hx]; exact hmin hx
      · rw [Set.indicator_of_notMem hx]; exact (mul_pos (hf_pos x) (hg_pos x)).le
    have hint_ind : Integrable ((Metric.closedBall (0 : Space d) 1).indicator (fun _ ↦ c₀))
        volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hle := integral_mono hint_ind hfg_int hlow
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hle
    exact (mul_pos hball_pos hc₀).trans_le hle
  rw [L2.inner_def]
  refine hint_pos.trans_eq (integral_congr_ae ?_)
  filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_toLp_of_continuous_eq {f : Space d → ℝ}
    (hf_mem : MemLp f 2 (volume : Measure (Space d)))
    (g : Lp ℝ 2 (volume : Measure (Space d))) (hg : (f : Space d → ℝ) =ᵐ[volume] g) :
    hf_mem.toLp f = g :=
  Lp.ext (hf_mem.coeFn_toLp.trans hg)

private theorem eigenRep_sign_of_principal [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    {u : TauCeti.LaplacianH2Space (Space d)} (hu_ne : u ≠ 0)
    (hu_eig : stationaryOp hv_cont hv_supp u =
      principalEigenvalue hv_cont hv_supp • TauCeti.LaplacianH2Space.toL2CLM u) :
    (∀ x, 0 < eigenRep hv_cont hv_supp (principalEigenvalue hv_cont hv_supp) u x) ∨
      (∀ x, eigenRep hv_cont hv_supp (principalEigenvalue hv_cont hv_supp) u x < 0) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let lam₀ := principalEigenvalue hv_cont hv_supp
  have hlam₀_le : lam₀ ≤ M := principalEigenvalue_le_bound hv_cont hv_supp hpos hM hvM
  let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
  let φ : Lp ℝ 2 (volume : Measure (Space d)) := castTop (TauCeti.LaplacianH2Space.toL2CLM u)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 : TauCeti.LaplacianH2Space.toL2CLM u = 0 :=
      castTop.injective (by dsimp only [φ] at h0; rw [h0, map_zero])
    exact hu_ne (TauCeti.LaplacianH2Space.toL2CLM_injective (by rw [h1, map_zero]))
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let f := eigenRep hv_cont hv_supp lam₀ u
  obtain ⟨hf_cont, _, hf_ae⟩ := eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM u hu_eig
  have hf_ne_zero : ∀ x : Space d, f x ≠ 0 := fun x hx0 ↦ by
    have hφ₁_norm : ‖‖φ‖⁻¹ • φ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hφ_pos.ne']
    let absf : Space d → ℝ := fun z ↦ |‖φ‖⁻¹ * f z|
    have habsf_mem : MemLp absf 2 (volume : Measure (Space d)) :=
      ((Lp.memLp (‖φ‖⁻¹ • φ)).norm).ae_eq (by
        filter_upwards [hf_ae, Lp.coeFn_smul (‖φ‖⁻¹) φ] with z hz1 hz2
        dsimp only [absf, f]
        rw [hz2, Pi.smul_apply, smul_eq_mul, ← hz1, Real.norm_eq_abs])
    let absφ : Lp ℝ 2 volume := habsf_mem.toLp absf
    have habsφ_norm : ‖absφ‖ = 1 := by
      rw [← hφ₁_norm]
      have hsq : ‖absφ‖ ^ 2 = ‖‖φ‖⁻¹ • φ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [habsf_mem.coeFn_toLp, hf_ae, Lp.coeFn_smul (‖φ‖⁻¹) φ] with z h1 h2 h3
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, ← h2, RCLike.inner_apply, RCLike.inner_apply,
          conj_trivial, conj_trivial]
        dsimp only [absf, f]
        rw [abs_mul_abs_self]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let V₀ := potentialC0 hv_cont hv_supp
    have hvM' : ∀ z, |V₀ z| ≤ M := fun z ↦ by simpa [V₀] using hvM z
    have hv_fun : (⇑V₀.toContinuousMap : Space d → ℝ) = v :=
      funext fun z ↦ potentialC0_apply hv_cont hv_supp z
    let P₁ := dysonOp V₀.continuous.measurable hM hvM' 1 zero_lt_one
    have hP₁_ae : (P₁ absφ : Space d → ℝ) =ᵐ[volume] fun w ↦
        ∫ y, dysonKernel v 1 w y * absf y := by
      filter_upwards [dysonOp_ae_eq V₀.continuous.measurable hM hvM' zero_lt_one absφ] with w hw
      rw [hw]; refine integral_congr_ae (habsf_mem.coeFn_toLp.mono fun y hy ↦ by
        dsimp only; rw [hv_fun, hy])
    have hf_int_pos : ∀ w : Space d, Integrable (fun y ↦ dysonKernel v 1 w y * absf y) volume :=
      fun w ↦ by
        have hm := (aestronglyMeasurable_dysonKernel_of_pos hv_cont.measurable (μ := volume)
          (f := fun y : Space d ↦ (1, w, y)) (by fun_prop)
          (ae_of_all _ fun _ ↦ zero_lt_one)).mul habsf_mem.aestronglyMeasurable
        exact ((memLp_dysonKernel_right hv_cont.measurable hM hvM zero_lt_one w).integrable_mul
          habsf_mem).mono' hm (ae_of_all _ fun y ↦ by
            dsimp only [Pi.mul_apply]
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (dysonKernel_pos hv_cont.measurable hM hvM
              zero_lt_one w y), Real.norm_of_nonneg (abs_nonneg _)])
    have hpt_le : ∀ w : Space d, Real.exp lam₀ * absf w ≤ ∫ y, dysonKernel v 1 w y * absf y :=
      fun w ↦ by
        have heq_w : Real.exp lam₀ * (‖φ‖⁻¹ * f w) =
            ∫ y, dysonKernel v 1 w y * (‖φ‖⁻¹ * f y) := by
          have h1 : Real.exp lam₀ * f w = ∫ y, dysonKernel v 1 w y * f y := by
            dsimp only [f]
            rw [eigenRep_def, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            exact integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
          rw [show Real.exp lam₀ * (‖φ‖⁻¹ * f w) = ‖φ‖⁻¹ * (Real.exp lam₀ * f w) by ring, h1,
            ← integral_const_mul]
          congr 1 with y; ring
        dsimp only [absf]
        rw [← abs_of_pos (Real.exp_pos lam₀), ← abs_mul, heq_w]
        calc |∫ y, dysonKernel v 1 w y * (‖φ‖⁻¹ * f y)|
            = ‖∫ y, dysonKernel v 1 w y * (‖φ‖⁻¹ * f y)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y, ‖dysonKernel v 1 w y * (‖φ‖⁻¹ * f y)‖ := norm_integral_le_integral_norm _
          _ = ∫ y, dysonKernel v 1 w y * absf y := integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (dysonKernel_pos hv_cont.measurable hM hvM zero_lt_one w y)])
    have hinner_ge : Real.exp lam₀ ≤ ⟪absφ, P₁ absφ⟫_ℝ := by
      have heq_n : Real.exp lam₀ = ∫ w, absf w * (Real.exp lam₀ * absf w) := by
        have h1 : Real.exp lam₀ = Real.exp lam₀ * ‖absφ‖ ^ 2 := by rw [habsφ_norm, one_pow, mul_one]
        conv_lhs => rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [habsf_mem.coeFn_toLp] with w hw
        rw [hw, RCLike.inner_apply, conj_trivial]; ring
      rw [heq_n, L2.inner_def]
      refine integral_mono_ae ((habsf_mem.integrable_mul habsf_mem).const_mul _ |>.congr
          (ae_of_all _ fun w ↦ by dsimp only [Pi.mul_apply]; ring))
        (L2.integrable_inner absφ (P₁ absφ)) ?_
      filter_upwards [habsf_mem.coeFn_toLp, hP₁_ae] with w hw1 hw2
      rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm (absf w)]
      exact mul_le_mul_of_nonneg_right (hpt_le w) (abs_nonneg _)
    let Q := (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
    let wℂ : Lp ℂ 2 volume := Complex.ofRealCLM.compLp absφ
    have hw_norm : ‖wℂ‖ = 1 := (norm_ofReal_compLp absφ).trans habsφ_norm
    have hw_inner : Real.exp (-((-2 * lam₀) / 2) * ((1 : ℝ≥0) : ℝ)) * ‖wℂ‖ ^ 2 ≤
        RCLike.re ⟪wℂ, Q.integral (expHalfNegSymbol M (1 : ℝ≥0)) wℂ⟫_ℂ := by
      have hsp := ofReal_dysonOp_eq_spectralIntegral hv_cont hv_supp hM hvM zero_lt_one absφ
      have hsp' : Complex.ofRealCLM.compLp (P₁ absφ) =
          Q.integral (expHalfNegSymbol M (1 : ℝ≥0)) wℂ := by
        have h1nn : (1 : ℝ≥0) = (1 : ℝ).toNNReal := by simp
        dsimp only [Q, wℂ]
        rw [h1nn, ← hsp]
        congr 1; apply Lp.ext
        filter_upwards [dysonOp_ae_eq V₀.continuous.measurable hM hvM' zero_lt_one absφ,
          dysonOp_ae_eq hv_cont.measurable hM hvM zero_lt_one absφ] with z h1 h2
        rw [h1, h2, hv_fun]
      rw [← hsp', inner_ofReal_compLp absφ (P₁ absφ)]
      change Real.exp (-((-2 * lam₀) / 2) * ((1 : ℝ≥0) : ℝ)) * ‖wℂ‖ ^ 2 ≤
        ((⟪absφ, P₁ absφ⟫_ℝ : ℝ) : ℂ).re
      rw [Complex.ofReal_re, hw_norm, one_pow, mul_one, NNReal.coe_one, mul_one,
        show -((-2 * lam₀) / 2) = lam₀ by ring]
      exact hinner_ge
    obtain ⟨hw_dom, hw_eig⟩ := (realSpectralPVM_proj_eq_self_iff_apply_eq_smul
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) (-2 * lam₀) wℂ).mp
      (proj_singleton_eq_self_of_le_re_inner_spectralIntegral Q (by linarith)
        (proj_Iio_principalEigenvalue_eq_zero hv_cont hv_supp hpos) zero_lt_one hw_inner)
    obtain ⟨uAbs, huAbs_L2, huAbs_eig⟩ :=
      exists_H2_eigenfunction_of_ofReal_mem_ker hv_cont hR hv_supp hw_dom hw_eig
    let fAbs := eigenRep hv_cont hv_supp lam₀ uAbs
    obtain ⟨hfAbs_cont, _, hfAbs_ae⟩ :=
      eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM uAbs huAbs_eig
    have hfAbs_eq : ∀ z, fAbs z = absf z := continuous_eq_of_ae_eq hfAbs_cont
      (continuous_const.mul hf_cont).abs
      (hfAbs_ae.trans ((congrArg (fun g : Lp ℝ 2 volume ↦ (g : Space d → ℝ))
        huAbs_L2).eventuallyEq.trans habsf_mem.coeFn_toLp))
    have hint_eq0 : ∫ y, dysonKernel v 1 x y * absf y = 0 := by
      have h1 : Real.exp lam₀ * fAbs x = ∫ y, dysonKernel v 1 x y * absf y := by
        dsimp only [fAbs]
        rw [eigenRep_def, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        exact integral_congr_ae ((congrArg (fun g : Lp ℝ 2 volume ↦ (g : Space d → ℝ))
          huAbs_L2).eventuallyEq.trans habsf_mem.coeFn_toLp |>.mono fun y hy ↦ by
            dsimp only; rw [hy])
      rw [hfAbs_eq x] at h1
      dsimp only [absf] at h1
      rw [hx0, mul_zero, abs_zero, mul_zero] at h1
      exact h1.symm
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦
      mul_nonneg (dysonKernel_pos hv_cont.measurable hM hvM zero_lt_one x y).le (abs_nonneg _))
      (hf_int_pos x)).mp hint_eq0
    have h0_ae : (absφ : Space d → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [hae0, habsf_mem.coeFn_toLp] with y hy1 hy2
      rw [hy2, Pi.zero_apply]
      exact (mul_eq_zero.mp hy1).resolve_left
        (dysonKernel_pos hv_cont.measurable hM hvM zero_lt_one x y).ne'
    have h0 : absφ = 0 := Lp.ext (h0_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)
    linarith [habsφ_norm, show ‖absφ‖ = 0 by rw [h0, norm_zero]]
  by_cases h0 : 0 < f 0
  · refine Or.inl fun x ↦ ?_
    have hsub := (isConnected_univ (α := Space d)).isPreconnected.intermediate_value
      (Set.mem_univ x) (Set.mem_univ (0 : Space d)) hf_cont.continuousOn
    by_contra! hle
    obtain ⟨c, _, hc⟩ := hsub (show (0 : ℝ) ∈ Set.Icc (f x) (f 0) from
      ⟨(lt_of_le_of_ne hle (hf_ne_zero x)).le, h0.le⟩)
    exact hf_ne_zero c hc
  · have hneg0 : f 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hf_ne_zero 0)
    refine Or.inr fun x ↦ ?_
    have hsub := (isConnected_univ (α := Space d)).isPreconnected.intermediate_value
      (Set.mem_univ (0 : Space d)) (Set.mem_univ x) hf_cont.continuousOn
    by_contra! hge
    obtain ⟨c, _, hc⟩ := hsub (show (0 : ℝ) ∈ Set.Icc (f 0) (f x) from
      ⟨hneg0.le, (lt_of_le_of_ne hge (hf_ne_zero x).symm).le⟩)
    exact hf_ne_zero c hc

private theorem groundStateWitness [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ u : TauCeti.LaplacianH2Space (Space d), ∃ ψ : Space d → ℝ,
      Continuous ψ ∧ (∀ x, 0 < ψ x) ∧
      (∃ B ≥ 0, ∀ x, |ψ x| ≤ B) ∧
      MemLp ψ 2 (volume : Measure (Space d)) ∧
      ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
        (TauCeti.LaplacianH2Space.toL2CLM u) : Space d → ℝ) =ᵐ[volume] ψ) ∧
      ‖TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
        (TauCeti.LaplacianH2Space.toL2CLM u)‖ = 1 ∧
      stationaryOp hv_cont hv_supp u =
        principalEigenvalue hv_cont hv_supp • TauCeti.LaplacianH2Space.toL2CLM u := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let lam₀ := principalEigenvalue hv_cont hv_supp
  obtain ⟨_, u₀, hu₀_ne, hu₀_eig⟩ :=
    (mem_positiveEigenvalues_iff hv_cont hv_supp lam₀).mp
      (principalEigenvalue_mem_and_max hv_cont hv_supp hpos).1
  let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
  let φ₀ : Lp ℝ 2 (volume : Measure (Space d)) := castTop (TauCeti.LaplacianH2Space.toL2CLM u₀)
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
    have h1 : TauCeti.LaplacianH2Space.toL2CLM u₀ = 0 :=
      castTop.injective (by dsimp only [φ₀] at h0; rw [h0, map_zero])
    exact hu₀_ne (TauCeti.LaplacianH2Space.toL2CLM_injective (by rw [h1, map_zero]))
  have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  let u₁ : TauCeti.LaplacianH2Space (Space d) := ‖φ₀‖⁻¹ • u₀
  have hu₁_ne : u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hφ₀_pos.ne') hu₀_ne
  have hu₁_eig : stationaryOp hv_cont hv_supp u₁ =
      lam₀ • TauCeti.LaplacianH2Space.toL2CLM u₁ := by
    dsimp only [u₁]; rw [map_smul, hu₀_eig, map_smul, smul_comm]
  let φ₁ : Lp ℝ 2 (volume : Measure (Space d)) := castTop (TauCeti.LaplacianH2Space.toL2CLM u₁)
  have hφ₁_norm : ‖φ₁‖ = 1 := by
    dsimp only [φ₁, u₁]; rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hφ₀_pos.ne']
  obtain ⟨hf_cont, hf_bd, hf_ae⟩ :=
    eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM u₁ hu₁_eig
  let f := eigenRep hv_cont hv_supp lam₀ u₁
  rcases eigenRep_sign_of_principal hv_cont hv_supp hpos hu₁_ne hu₁_eig with hf_pos | hf_neg
  · exact ⟨u₁, f, hf_cont, hf_pos, hf_bd,
      (Lp.memLp φ₁).ae_eq hf_ae.symm, hf_ae.symm, hφ₁_norm, hu₁_eig⟩
  · refine ⟨-u₁, fun x ↦ -f x, hf_cont.neg, fun x ↦ neg_pos.mpr (hf_neg x), ?_,
      (Lp.memLp φ₁).neg.ae_eq (hf_ae.symm.mono fun x hx ↦ by
        rw [Pi.neg_apply, neg_inj]; dsimp only [φ₁, f]; exact hx), ?_, ?_, ?_⟩
    · obtain ⟨B, hB, hfB⟩ := hf_bd
      exact ⟨B, hB, fun x ↦ by simpa [abs_neg] using hfB x⟩
    · filter_upwards [hf_ae, Lp.coeFn_neg φ₁] with x hx1 hx2
      change (castTop (TauCeti.LaplacianH2Space.toL2CLM (-u₁)) : Space d → ℝ) x = -f x
      rw [map_neg, map_neg]
      change ((-φ₁ : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ) x = -f x
      rw [hx2, Pi.neg_apply]
      dsimp only [f]
      rw [hx1]
    · rw [map_neg, map_neg, norm_neg]; exact hφ₁_norm
    · rw [map_neg, map_neg, hu₁_eig, smul_neg]

/-- Ground-state `H²(ℝᵈ)` eigenfunction `u` of `stationaryOp` at `principalEigenvalue`. -/
def groundStateH2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)) :=
  (groundStateWitness hv_cont hv_supp hpos).choose

/-- Normalized continuous strictly positive ground-state eigenfunction `ψ` of `L = (1/2) Δ + v`
(`main.tex` line 144). -/
def groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose x

/-- `L²(ℝᵈ)` element associated with `groundState`. -/
def groundStateL2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    (TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos))

theorem groundStateL2_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    groundStateL2 hv_cont hv_supp hpos =
      TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
        (TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos)) := by
  unfold groundStateL2; rfl

theorem continuous_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Continuous (groundState hv_cont hv_supp hpos) :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.1

theorem groundState_pos [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (x : EuclideanSpace ℝ (Fin d)) :
    0 < groundState hv_cont hv_supp hpos x :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.1 x

theorem bounded_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ B ≥ 0, ∀ x, |groundState hv_cont hv_supp hpos x| ≤ B :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.2.1

theorem memLp_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    MemLp (groundState hv_cont hv_supp hpos) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.2.2.1

theorem groundStateL2_ae_eq_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    (groundStateL2 hv_cont hv_supp hpos : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      groundState hv_cont hv_supp hpos :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.2.2.2.1

theorem norm_groundStateL2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ‖groundStateL2 hv_cont hv_supp hpos‖ = 1 :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.2.2.2.2.1

theorem integral_sq_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∫ x : EuclideanSpace ℝ (Fin d), groundState hv_cont hv_supp hpos x ^ 2 = 1 := by
  have h1 : ‖groundStateL2 hv_cont hv_supp hpos‖ ^ 2 = 1 := by
    rw [norm_groundStateL2 hv_cont hv_supp hpos, one_pow]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h1
  refine (integral_congr_ae ?_).symm.trans h1
  filter_upwards [groundStateL2_ae_eq_groundState hv_cont hv_supp hpos] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

theorem stationaryOp_groundStateH2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    stationaryOp hv_cont hv_supp (groundStateH2 hv_cont hv_supp hpos) =
      principalEigenvalue hv_cont hv_supp •
        TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos) :=
  (groundStateWitness hv_cont hv_supp hpos).choose_spec.choose_spec.2.2.2.2.2.2

end GroundStateConstruction

/-! ### 2. Semigroup Action, Helmholtz Identity, Simplicity, and Spectral Projection -/

section GroundStateProperties

variable {d : ℕ}

theorem dysonOp_groundStateL2 [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    dysonOp hv_cont.measurable hM hvM t ht (groundStateL2 hv_cont hv_supp hpos) =
      Real.exp (principalEigenvalue hv_cont hv_supp * t) • groundStateL2 hv_cont hv_supp hpos := by
  let V₀ := potentialC0 hv_cont hv_supp
  have hvM' : ∀ z, |V₀ z| ≤ M := fun z ↦ by simpa [V₀] using hvM z
  have hv_fun : (⇑V₀.toContinuousMap : Space d → ℝ) = v :=
    funext fun z ↦ potentialC0_apply hv_cont hv_supp z
  have hsch := (stationaryOp_eq_smul_iff hv_cont hv_supp (groundStateH2 hv_cont hv_supp hpos)
    (principalEigenvalue hv_cont hv_supp)).mp (stationaryOp_groundStateH2 hv_cont hv_supp hpos)
  have hdop := dysonOp_apply_eigenfunction V₀ hM hvM' (groundStateH2 hv_cont hv_supp hpos)
    (principalEigenvalue hv_cont hv_supp) hsch ht
  dsimp only at hdop
  rw [← groundStateL2_def hv_cont hv_supp hpos] at hdop
  apply Lp.ext
  filter_upwards [dysonOp_ae_eq hv_cont.measurable hM hvM ht (groundStateL2 hv_cont hv_supp hpos),
    dysonOp_ae_eq V₀.continuous.measurable hM hvM' ht (groundStateL2 hv_cont hv_supp hpos),
    (congrArg (fun g : Lp ℝ 2 volume ↦ (g : Space d → ℝ)) hdop).eventuallyEq]
    with x hx1 hx2 hx3
  rw [hx1]
  have hx1' : ∫ y, dysonKernel v t x y * groundStateL2 hv_cont hv_supp hpos y =
      ∫ y, dysonKernel (⇑V₀.toContinuousMap) t x y * groundStateL2 hv_cont hv_supp hpos y := by
    rw [hv_fun]
  rw [hx1', ← hx2, hx3]

/-- Pointwise Helmholtz integral representation `ψ(x) = (K_{λ₀} ⋆ (v ψ))(x)` everywhere on `ℝᵈ`
(`main.tex` line 213). -/
theorem groundState_eq_helmholtzConv [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (x : EuclideanSpace ℝ (Fin d)) :
    groundState hv_cont hv_supp hpos x =
      helmholtzConv (principalEigenvalue hv_cont hv_supp)
        (fun z ↦ v z * groundState hv_cont hv_supp hpos z) x := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let lam₀ := principalEigenvalue hv_cont hv_supp
  have hlam₀_pos : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  let u := groundStateH2 hv_cont hv_supp hpos
  let ψ := groundState hv_cont hv_supp hpos
  have heq := eigenRep_eq_helmholtzConv hv_cont hlam₀_pos hR hv_supp hM hvM u
    (stationaryOp_groundStateH2 hv_cont hv_supp hpos)
  have hrep_eq : ∀ z, eigenRep hv_cont hv_supp lam₀ u z = ψ z := by
    obtain ⟨hcont_rep, _, hae_rep⟩ := eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM u
      (stationaryOp_groundStateH2 hv_cont hv_supp hpos)
    exact continuous_eq_of_ae_eq hcont_rep (continuous_groundState hv_cont hv_supp hpos)
      (hae_rep.trans (groundStateL2_ae_eq_groundState hv_cont hv_supp hpos))
  simpa [hrep_eq] using heq x

/-- Pointwise eigenfunction propagation `∫ y, p(t, x, y) ψ(y) dy = exp(λ₀ t) ψ(x)` everywhere
on `ℝᵈ` for all `t > 0`. -/
theorem integral_dysonKernel_mul_groundState [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, dysonKernel v t x y * groundState hv_cont hv_supp hpos y =
      Real.exp (principalEigenvalue hv_cont hv_supp * t) *
        groundState hv_cont hv_supp hpos x := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let ψ := groundState hv_cont hv_supp hpos
  let φ := groundStateL2 hv_cont hv_supp hpos
  let rhs : Space d → ℝ := fun z ↦
    Real.exp (-(principalEigenvalue hv_cont hv_supp * t)) * ∫ y, dysonKernel v t z y * ψ y
  have hcont_rhs : Continuous rhs := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let Cdom : ℝ := Real.exp (M * t) * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * t))
    refine continuousAt_const.mul ((MeasureTheory.continuousOn_of_dominated
      (F := fun z y : Space d ↦ dysonKernel v t z y * ψ y)
      (s := Metric.closedBall x₀ 1)
      (bound := fun y ↦ Cdom * (TauCeti.heatKernel t (x₀ - y) * ‖ψ y‖))
      (fun z _ ↦ ((aestronglyMeasurable_dysonKernel_of_pos hv_cont.measurable (μ := volume)
        (f := fun y : Space d ↦ (t, z, y)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ht)).mul (continuous_groundState hv_cont hv_supp hpos
          |>.aestronglyMeasurable)))
      (fun z hz ↦ ae_of_all _ fun y ↦ ?_)
      ?_ (ae_of_all _ fun y ↦ ?_)).continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one))
    · have hz1 : ‖z - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [norm_mul, Real.norm_eq_abs]
      have hp0_bd : p0 t (z - y) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * t)) *
          TauCeti.heatKernel t (x₀ - y) := by
        rw [p0_eq, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
          show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring,
          Real.mul_rpow zero_le_two (by positivity : 0 ≤ 2 * Real.pi * t)]
        have hpow : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add zero_lt_two, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
            Real.rpow_zero]
        have hexp : Real.exp (-‖z - y‖ ^ 2 / (2 * t)) ≤
            Real.exp (1 / (2 * t)) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * t)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have htri : ‖x₀ - y‖ ≤ ‖x₀ - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x₀ z y
          have hsq0 : ‖x₀ - y‖ ^ 2 ≤ (‖x₀ - z‖ + ‖z - y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hsq1 : ‖x₀ - z‖ ^ 2 ≤ 1 := by
            have : ‖x₀ - z‖ = ‖z - x₀‖ := norm_sub_rev x₀ z
            nlinarith [norm_nonneg (z - x₀)]
          have hsq2 : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖x₀ - z‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
            nlinarith [sq_nonneg (‖x₀ - z‖ - ‖z - y‖), hsq0]
          have hdiv : -‖z - y‖ ^ 2 / (2 * t) ≤ (-‖x₀ - y‖ ^ 2 / 2 + 1) / (2 * t) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [show (1 : ℝ) / (2 * t) + (-‖x₀ - y‖ ^ 2 / (4 * t)) =
            (-‖x₀ - y‖ ^ 2 / 2 + 1) / (2 * t) by ring]
        calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * t))
            = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
                ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * t))) := by
              rw [hpow, one_mul]
          _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
                ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
                  (Real.exp (1 / (2 * t)) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * t)))) := by gcongr
          _ = _ := by ring
      have hk := (abs_dysonKernel_le_exp_mul_p0 hv_cont.measurable hM hvM ht z y).trans
        (mul_le_mul_of_nonneg_left hp0_bd (Real.exp_pos _).le)
      exact (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq (by dsimp only [Cdom]; ring)
    · have hk_sq : Integrable (fun y : Space d ↦ TauCeti.heatKernel t (x₀ - y) ^ 2) volume := by
        have h1 : Integrable (fun y ↦ p0 (2 * t) (x₀ - y) ^ 2) volume :=
          Integrable.of_integral_ne_zero <| by
            have heq : (fun y : Space d ↦ p0 (2 * t) (x₀ - y) ^ 2) =
                fun y ↦ p0 (2 * t) (x₀ - y) * p0 (2 * t) (y - x₀) :=
              funext fun y ↦ by rw [sq, p0_eq, p0_eq, norm_sub_rev]
            rw [heq, integral_p0_mul_p0_add (by positivity) (by positivity) x₀ x₀, sub_self]
            exact (p0_pos (by positivity) _).ne'
        simpa [p0_def, show (2 * t) / 2 = t by ring] using h1
      have hk_aesm : AEStronglyMeasurable (fun y : Space d ↦ TauCeti.heatKernel t (x₀ - y))
          volume :=
        ((TauCeti.contDiff_heatKernel (E := Space d) (k := 2) t).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact (((memLp_two_iff_integrable_sq hk_aesm).mpr hk_sq).integrable_mul
        (memLp_groundState hv_cont hv_supp hpos).norm).const_mul _
    · exact ((continuousOn_dysonKernel hv_cont.measurable hM hvM).comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        fun _ ↦ ht).continuousOn.mul continuousOn_const
  have hae_rhs : rhs =ᵐ[volume] ψ := by
    have hdop := dysonOp_groundStateL2 hv_cont hv_supp hpos hM hvM ht
    filter_upwards [dysonOp_ae_eq hv_cont.measurable hM hvM ht φ,
      (congrArg (fun g : Lp ℝ 2 volume ↦ (g : Space d → ℝ)) hdop).eventuallyEq,
      Lp.coeFn_smul (Real.exp (principalEigenvalue hv_cont hv_supp * t)) φ,
      groundStateL2_ae_eq_groundState hv_cont hv_supp hpos] with z hz1 hz2 hz3 hz4
    have h4 : ∫ y, dysonKernel v t z y * ψ y = ∫ y, dysonKernel v t z y * φ y :=
      integral_congr_ae (groundStateL2_ae_eq_groundState hv_cont hv_supp hpos |>.mono fun y hy ↦ by
        dsimp only; rw [hy])
    dsimp only [rhs]
    rw [h4, ← hz1, hz2, hz3, Pi.smul_apply, smul_eq_mul, hz4, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  have heq :=
    continuous_eq_of_ae_eq hcont_rhs (continuous_groundState hv_cont hv_supp hpos) hae_rhs x
  calc ∫ y, dysonKernel v t x y * ψ y
      = Real.exp (principalEigenvalue hv_cont hv_supp * t) * rhs x := by
        dsimp only [rhs]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (principalEigenvalue hv_cont hv_supp * t) * ψ x := by rw [heq]

/-- **Simplicity of `principalEigenvalue`** (`main.tex` line 143): every `H²(ℝᵈ)` eigenfunction of
`stationaryOp` at `principalEigenvalue` is a scalar multiple of `groundStateH2`. -/
theorem stationaryOp_eigenfunction_principal_eq_smul [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)))
    (hu : stationaryOp hv_cont hv_supp u =
      principalEigenvalue hv_cont hv_supp • TauCeti.LaplacianH2Space.toL2CLM u) :
    ∃ c : ℝ, u = c • groundStateH2 hv_cont hv_supp hpos := by
  let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
  let φ_g := groundStateL2 hv_cont hv_supp hpos
  let φ_u := castTop (TauCeti.LaplacianH2Space.toL2CLM u)
  let c : ℝ := ⟪φ_g, φ_u⟫_ℝ
  let u₀ := u - c • groundStateH2 hv_cont hv_supp hpos
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hu₀_ne
  have hu₀_eig : stationaryOp hv_cont hv_supp u₀ =
      principalEigenvalue hv_cont hv_supp • TauCeti.LaplacianH2Space.toL2CLM u₀ := by
    dsimp only [u₀]
    rw [map_sub, map_smul, hu, stationaryOp_groundStateH2 hv_cont hv_supp hpos, map_sub, map_smul,
      smul_sub, smul_comm c]
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, _, hM, _, hvM⟩ := exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨hf_cont, _, hf_ae⟩ := eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM u₀ hu₀_eig
  let f := eigenRep hv_cont hv_supp (principalEigenvalue hv_cont hv_supp) u₀
  let φ₀ := castTop (TauCeti.LaplacianH2Space.toL2CLM u₀)
  have horth : ⟪φ_g, φ₀⟫_ℝ = 0 := by
    dsimp only [φ₀, u₀]
    rw [map_sub, map_smul, map_sub, map_smul]
    change ⟪φ_g, φ_u - c • φ_g⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_groundStateL2 hv_cont hv_supp hpos, one_pow, mul_one, sub_self]
  have hf_mem : MemLp f 2 (volume : Measure (Space d)) := (Lp.memLp φ₀).ae_eq hf_ae.symm
  have h_eq_mem : hf_mem.toLp f = φ₀ := norm_toLp_of_continuous_eq hf_mem φ₀ hf_ae
  rcases eigenRep_sign_of_principal hv_cont hv_supp hpos hu₀_ne hu₀_eig with hf_pos | hf_neg
  · have hpos_in := inner_pos_of_pos_on_L2 (continuous_groundState hv_cont hv_supp hpos) hf_cont
      (groundState_pos hv_cont hv_supp hpos) hf_pos (memLp_groundState hv_cont hv_supp hpos) hf_mem
    rw [norm_toLp_of_continuous_eq (memLp_groundState hv_cont hv_supp hpos) φ_g
        (groundStateL2_ae_eq_groundState hv_cont hv_supp hpos).symm, h_eq_mem, horth] at hpos_in
    exact lt_irrefl 0 hpos_in
  · have hf_mem_neg : MemLp (-f) 2 (volume : Measure (Space d)) := hf_mem.neg
    have hpos_in := inner_pos_of_pos_on_L2 (continuous_groundState hv_cont hv_supp hpos)
      hf_cont.neg (groundState_pos hv_cont hv_supp hpos) (fun x ↦ neg_pos.mpr (hf_neg x))
      (memLp_groundState hv_cont hv_supp hpos) hf_mem_neg
    have heq_neg : hf_mem_neg.toLp (-f) = -φ₀ := Lp.ext (by
      filter_upwards [hf_mem_neg.coeFn_toLp, Lp.coeFn_neg φ₀, hf_ae] with x h1 h2 h3
      rw [h1, h2, Pi.neg_apply, Pi.neg_apply]
      dsimp only [f]
      rw [h3])
    rw [norm_toLp_of_continuous_eq (memLp_groundState hv_cont hv_supp hpos) φ_g
        (groundStateL2_ae_eq_groundState hv_cont hv_supp hpos).symm, heq_neg,
      inner_neg_right, horth, neg_zero] at hpos_in
    exact lt_irrefl 0 hpos_in

/-- Rank-1 formula for the spectral projection onto `{-2λ₀}` (`main.tex` line 361). -/
theorem proj_singleton_principalEigenvalue_eq [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)).proj
      {-2 * principalEigenvalue hv_cont hv_supp} (measurableSet_singleton _) w =
      ⟪Complex.ofRealCLM.compLp (groundStateL2 hv_cont hv_supp hpos), w⟫_ℂ •
        Complex.ofRealCLM.compLp (groundStateL2 hv_cont hv_supp hpos) := by
  let Q := (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let ψ_C : Lp ℂ 2 (volume : Measure (Space d)) :=
    Complex.ofRealCLM.compLp (groundStateL2 hv_cont hv_supp hpos)
  have hψ_norm : ‖ψ_C‖ = 1 :=
    (norm_ofReal_compLp (groundStateL2 hv_cont hv_supp hpos)).trans
      (norm_groundStateL2 hv_cont hv_supp hpos)
  obtain ⟨hψ_dom0, hψ_eig0⟩ := ofReal_toL2CLM_mem_domain_and_apply 0
    (-(2 : ℝ) • potentialC0 hv_cont hv_supp) (groundStateH2 hv_cont hv_supp hpos)
  have hψ_dom : ψ_C ∈ (minusTwoStationaryPMap hv_cont hv_supp).domain := by
    dsimp only [ψ_C]
    rw [groundStateL2_def, minusTwoStationaryPMap_def]
    exact hψ_dom0
  have hψ_eig' : minusTwoStationaryPMap hv_cont hv_supp ⟨ψ_C, hψ_dom⟩ =
      ((-2 * lam₀ : ℝ) : ℂ) • ψ_C := by
    have hval : minusTwoStationaryPMap hv_cont hv_supp ⟨ψ_C, hψ_dom⟩ =
        TauCeti.schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp)
          ⟨Complex.ofRealCLM.compLp ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
            (volume_restrict_top_eq (d := d)))
            (TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos))),
            hψ_dom0⟩ := by
      have h1 : ∀ (T : Lp ℂ 2 volume →ₗ.[ℂ] Lp ℂ 2 volume),
          T = TauCeti.schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp) →
          ∀ (x : Lp ℂ 2 volume) (hx : x ∈ T.domain) (y : Lp ℂ 2 volume)
            (hy : y ∈ (TauCeti.schrodingerPMap 0 (-(2 : ℝ) • potentialC0 hv_cont hv_supp)).domain),
            x = y → T ⟨x, hx⟩ = TauCeti.schrodingerPMap 0
              (-(2 : ℝ) • potentialC0 hv_cont hv_supp) ⟨y, hy⟩ := by
        rintro _ rfl x hx y hy rfl; rfl
      exact h1 _ (minusTwoStationaryPMap_def hv_cont hv_supp) _ hψ_dom _ hψ_dom0
        (by dsimp only [ψ_C]; rw [groundStateL2_def])
    have hstat := (stationaryOp_eq_smul_iff hv_cont hv_supp (groundStateH2 hv_cont hv_supp hpos)
      lam₀).mp (stationaryOp_groundStateH2 hv_cont hv_supp hpos)
    rw [hval, hψ_eig0, hstat, map_smul]
    change (Complex.ofRealCLM.compLpL 2 (volume : Measure (Space d)))
      (-(2 * lam₀) • (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
        (volume_restrict_top_eq (d := d)))
        (TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos))) = _
    rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      show (Complex.ofRealCLM.compLpL 2 (volume : Measure (Space d)))
        ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d)))
          (TauCeti.LaplacianH2Space.toL2CLM (groundStateH2 hv_cont hv_supp hpos))) = ψ_C from by
        dsimp only [ψ_C]; rw [groundStateL2_def]; rfl,
      show (-(2 * lam₀) : ℝ) = -2 * lam₀ by ring]
    rfl
  have hψ_proj : Q.proj {-2 * lam₀} (measurableSet_singleton _) ψ_C = ψ_C :=
    (realSpectralPVM_proj_eq_self_iff_apply_eq_smul
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) (-2 * lam₀) ψ_C).mpr
      ⟨hψ_dom, hψ_eig'⟩
  let c : ℂ := ⟪ψ_C, w⟫_ℂ
  let r : Lp ℂ 2 (volume : Measure (Space d)) := w - c • ψ_C
  let p : Lp ℂ 2 (volume : Measure (Space d)) := Q.proj {-2 * lam₀} (measurableSet_singleton _) r
  have hp_proj : Q.proj {-2 * lam₀} (measurableSet_singleton _) p = p :=
    Q.proj_apply_proj {-2 * lam₀} (measurableSet_singleton _) r
  have hp_orth : ⟪ψ_C, p⟫_ℂ = 0 := by
    let sym := TauCeti.BoundedBorelFunction.indicator {-2 * lam₀} (measurableSet_singleton _) 1
    have hsym_star : star sym = sym := by
      ext s
      dsimp only [sym]
      rw [TauCeti.BoundedBorelFunction.star_apply,
        TauCeti.BoundedBorelFunction.indicator_apply]
      by_cases hs : s = -(2 * lam₀) <;> simp [hs]
    have hsa : IsSelfAdjoint (Q.integral sym) := by rw [IsSelfAdjoint, ← map_star, hsym_star]
    have hadj := ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa
    have hp_eq : p = Q.integral sym r := by
      dsimp only [p, sym]; rw [← Q.integral_indicator (measurableSet_singleton _)]
    have hψ_eq : ψ_C = Q.integral sym ψ_C := by
      dsimp only [sym]
      rw [Q.integral_indicator (measurableSet_singleton _)]
      exact hψ_proj.symm
    calc ⟪ψ_C, p⟫_ℂ = ⟪ψ_C, Q.integral sym r⟫_ℂ := by rw [hp_eq]
      _ = ⟪ContinuousLinearMap.adjoint (Q.integral sym) ψ_C, r⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (Q.integral sym) r ψ_C).symm
      _ = ⟪Q.integral sym ψ_C, r⟫_ℂ := by rw [hadj]
      _ = ⟪ψ_C, r⟫_ℂ := by rw [← hψ_eq]
      _ = ⟪ψ_C, w⟫_ℂ - c * ⟪ψ_C, ψ_C⟫_ℂ := by
          dsimp only [r]; rw [inner_sub_right, inner_smul_right]
      _ = c - c * 1 := by
          congr 2; simp [inner_self_eq_norm_sq_to_K, hψ_norm]
      _ = 0 := by ring
  obtain ⟨hp_dom, hp_eig⟩ := (realSpectralPVM_proj_eq_self_iff_apply_eq_smul
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) (-2 * lam₀) p).mp hp_proj
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨uRe, uIm, hRe_L2, hIm_L2, hRe_eig, hIm_eig⟩ :=
    real_im_eigenfunction_of_mem_ker hv_cont hR hv_supp hp_dom hp_eig
  obtain ⟨a, ha⟩ := stationaryOp_eigenfunction_principal_eq_smul hv_cont hv_supp hpos uRe hRe_eig
  obtain ⟨b, hb⟩ := stationaryOp_eigenfunction_principal_eq_smul hv_cont hv_supp hpos uIm hIm_eig
  have hp_re : Complex.reCLM.compLp p = a • groundStateL2 hv_cont hv_supp hpos := by
    rw [← hRe_L2, ha, map_smul, map_smul]; rfl
  have hp_im : Complex.imCLM.compLp p = b • groundStateL2 hv_cont hv_supp hpos := by
    rw [← hIm_L2, hb, map_smul, map_smul]; rfl
  have hp_recon : p = ((a : ℂ) + (b : ℂ) * Complex.I) • ψ_C := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp p, Complex.imCLM.coeFn_compLp p,
      Complex.ofRealCLM.coeFn_compLp (groundStateL2 hv_cont hv_supp hpos),
      Lp.coeFn_smul ((a : ℂ) + (b : ℂ) * Complex.I) ψ_C,
      Lp.coeFn_smul a (groundStateL2 hv_cont hv_supp hpos),
      Lp.coeFn_smul b (groundStateL2 hv_cont hv_supp hpos)] with x hre him hC hsm hsa hsb
    have h1 : Complex.re (p x) = a * groundStateL2 hv_cont hv_supp hpos x := by
      have := congrArg (fun g : Lp ℝ 2 volume ↦ g x) hp_re
      rw [hre, Complex.reCLM_apply] at this
      rw [hsa, Pi.smul_apply, smul_eq_mul] at this
      exact this
    have h2 : Complex.im (p x) = b * groundStateL2 hv_cont hv_supp hpos x := by
      have := congrArg (fun g : Lp ℝ 2 volume ↦ g x) hp_im
      rw [him, Complex.imCLM_apply] at this
      rw [hsb, Pi.smul_apply, smul_eq_mul] at this
      exact this
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    dsimp only [ψ_C]
    rw [hC, Complex.ofRealCLM_apply]
    apply Complex.ext
    · simp [h1]
    · simp [h2]
  have hp0 : p = 0 := by
    rw [hp_recon, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm] at hp_orth
    have hcoef : (a : ℂ) + (b : ℂ) * Complex.I = 0 := by simpa using hp_orth
    rw [hp_recon, hcoef, zero_smul]
  have hw_eq : w = c • ψ_C + r := by dsimp only [r]; abel
  conv_lhs => rw [hw_eq]
  rw [map_add, map_smul, hψ_proj,
    show Q.proj {-2 * lam₀} (measurableSet_singleton _) r = p from rfl,
    hp0, add_zero]

/-- Orthogonal complement decay bound for `dysonOp`: if `f ∈ L²(ℝᵈ)` satisfies `⟪ψ, f⟫ = 0`, then
`‖P_t f‖₂ ≤ exp((λ₀ - ϰ) t) ‖f‖₂` for all `t > 0`. -/
theorem norm_dysonOp_le_of_orthogonal [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    {t : ℝ} (ht : 0 < t) {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (horth : ⟪groundStateL2 hv_cont hv_supp hpos, f⟫_ℝ = 0) :
    ‖dysonOp hv_cont.measurable hM hvM t ht f‖ ≤
      Real.exp ((principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp) * t) *
        ‖f‖ := by
  let Q := (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  let r₁ := -2 * (lam₀ - gap)
  have hle_M : -2 * M ≤ r₁ := by
    have h1 := principalEigenvalue_le_bound hv_cont hv_supp hpos hM hvM
    have h2 := spectralGap_pos hv_cont hv_supp hpos
    dsimp [r₁, lam₀, gap]; linarith
  let w := Complex.ofRealCLM.compLp f
  have hproj_sub : Q.proj (Set.Iio r₁) measurableSet_Iio w = 0 := by
    rw [proj_Iio_principal_sub_gap_eq hv_cont hv_supp hpos,
      proj_singleton_principalEigenvalue_eq hv_cont hv_supp hpos w,
      inner_ofReal_compLp, horth, Complex.ofReal_zero, zero_smul]
  have hproj_Ici : Q.proj (Set.Ici r₁) measurableSet_Ici w = w := by
    rw [Q.proj_congr Set.compl_Iio.symm measurableSet_Ici measurableSet_Iio.compl,
      Q.proj_compl (Set.Iio r₁) measurableSet_Iio, _root_.sub_apply, ContinuousLinearMap.id_apply,
      hproj_sub, sub_zero]
  rw [← norm_ofReal_compLp (dysonOp hv_cont.measurable hM hvM t ht f),
    ofReal_dysonOp_eq_spectralIntegral hv_cont hv_supp hM hvM ht f, ← norm_ofReal_compLp f]
  change ‖Q.integral (expHalfNegSymbol M t.toNNReal) w‖ ≤ _
  rw [← hproj_Ici]
  have hbd := norm_spectralIntegral_proj_le Q measurableSet_Ici hle_M Subset.rfl t.toNNReal w
  rw [Real.coe_toNNReal t ht.le, show -(r₁ / 2) = lam₀ - gap by dsimp [r₁]; ring] at hbd
  simpa only [hproj_Ici] using hbd

end GroundStateProperties

/-! ### 3. Ground State Far-Field Amplitude and Asymptotics (`\label{ppsi}`, `\label{intrep}`) -/

section GroundStateFarField

variable {d : ℕ}

/-- Directional far-field amplitude `C(x̂)` of `groundState` (`\label{intrep}`,
`main.tex` line 208). -/
def groundStateFarField [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (dir : EuclideanSpace ℝ (Fin d)) : ℝ :=
  helmholtzFarField (principalEigenvalue hv_cont hv_supp)
    (fun z ↦ v z * groundState hv_cont hv_supp hpos z) dir

theorem groundStateFarField_def [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (dir : EuclideanSpace ℝ (Fin d)) :
    groundStateFarField hv_cont hv_supp hpos dir =
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) *
        (2 * principalEigenvalue hv_cont hv_supp) ^ (((d : ℝ) - 3) / 4) *
        ∫ z, Real.exp (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ⟪dir, z⟫_ℝ) *
          (v z * groundState hv_cont hv_supp hpos z) := by
  unfold groundStateFarField
  rw [helmholtzFarField_def]

theorem continuous_groundStateFarField [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Continuous (groundStateFarField hv_cont hv_supp hpos) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨R₀, M, _, _, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, hB, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let g : Space d → ℝ := fun z ↦ v z * groundState hv_cont hv_supp hpos z
  have hg_cont : Continuous g := hv_cont.mul (continuous_groundState hv_cont hv_supp hpos)
  rw [continuous_iff_continuousAt]
  intro x₀
  let s := Real.sqrt (2 * lam₀)
  rw [show groundStateFarField hv_cont hv_supp hpos = fun dir ↦
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * lam₀) ^ (((d : ℝ) - 3) / 4) *
        ∫ z, Real.exp (s * ⟪dir, z⟫_ℝ) * g z from
    funext (groundStateFarField_def hv_cont hv_supp hpos)]
  refine continuousAt_const.mul ((MeasureTheory.continuousOn_of_dominated
    (F := fun dir z : Space d ↦ Real.exp (s * ⟪dir, z⟫_ℝ) * g z)
    (s := Metric.closedBall x₀ 1)
    (bound := (Metric.closedBall (0 : Space d) R₀).indicator fun _ ↦
      Real.exp (s * (‖x₀‖ + 1) * R₀) * (M * B))
    (fun dir _ ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.inner continuous_id))).aestronglyMeasurable.mul
      hg_cont.aestronglyMeasurable)
    (fun dir hdir ↦ ae_of_all _ fun z ↦ ?_)
    ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun z ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.inner continuous_const))).continuousOn.mul continuousOn_const)).continuousAt
    (Metric.closedBall_mem_nhds x₀ zero_lt_one))
  by_cases hz : z ∈ Metric.closedBall (0 : Space d) R₀
  · have hzR₀ : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hdir1 : ‖dir‖ ≤ ‖x₀‖ + 1 := by
      have h1 : dist dir x₀ ≤ 1 := Metric.mem_closedBall.mp hdir
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le dir x₀]
    rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (s * ⟪dir, z⟫_ℝ) ≤ Real.exp (s * (‖x₀‖ + 1) * R₀) :=
      Real.exp_le_exp.mpr <| by
        have h1 : ⟪dir, z⟫_ℝ ≤ (‖x₀‖ + 1) * R₀ :=
          (real_inner_le_norm dir z).trans (mul_le_mul hdir1 hzR₀ (norm_nonneg z) (by positivity))
        have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
        nlinarith
    have hg_bd : |g z| ≤ M * B := by
      dsimp only [g]; rw [abs_mul]; exact mul_le_mul (hvM z) (hψB z) (abs_nonneg _) hM
    exact mul_le_mul hexp hg_bd (abs_nonneg _) (Real.exp_pos _).le
  · have hzR₀ : R₀ < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [Set.indicator_of_notMem hz]; simp [g, hv_supp₀ z hzR₀]

/-- Uniform strict positivity `c_min ≤ C(x̂)` of `groundStateFarField` on the unit sphere
(`\label{intrep}`, `main.tex` lines 208, 216). -/
theorem exists_le_groundStateFarField [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ c_min > 0, ∀ dir : EuclideanSpace ℝ (Fin d), ‖dir‖ = 1 →
      c_min ≤ groundStateFarField hv_cont hv_supp hpos dir := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨R₀, M, hR₀, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, _, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  have hlam₀_pos : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  refine exists_le_helmholtzFarField hlam₀_pos hR₀ hR₀R
    (hv_cont.measurable.mul (continuous_groundState hv_cont hv_supp hpos).measurable)
    (fun z ↦ by rw [abs_mul]; exact mul_le_mul (hvM z) (hψB z) (abs_nonneg _) hM)
    (fun z hz ↦ by rw [hv_supp₀ z hz, zero_mul]) fun x _ ↦ ?_
  rw [← groundState_eq_helmholtzConv hv_cont hv_supp hpos x]
  exact groundState_pos hv_cont hv_supp hpos x

/-- Directional far-field asymptotic expansion of `groundState` at spatial infinity
(`\label{ppsi}`, `main.tex` line 204). -/
theorem groundState_asymptotic_atInfty [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ X₀ ≥ R + 1, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), X₀ ≤ ‖x‖ →
      |groundState hv_cont hv_supp hpos x -
          groundStateFarField hv_cont hv_supp hpos (unitDir x) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
            Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖)| ≤
        C * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) *
          Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) := by
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨R₀, M, hR₀, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, _, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  let lam₀ := principalEigenvalue hv_cont hv_supp
  have hlam₀_pos : 0 < lam₀ := principalEigenvalue_pos hv_cont hv_supp hpos
  obtain ⟨X₀, hX₀, C, hC, hasymp⟩ := helmholtzConv_asymptotic_atInfty
    (g := fun z ↦ v z * groundState hv_cont hv_supp hpos z) hlam₀_pos hR₀
    (hv_cont.measurable.mul (continuous_groundState hv_cont hv_supp hpos).measurable)
    (fun z ↦ by rw [abs_mul]; exact mul_le_mul (hvM z) (hψB z) (abs_nonneg _) hM)
    (fun z hz ↦ by rw [hv_supp₀ z hz, zero_mul])
  refine ⟨max X₀ (R + 1), le_max_right _ _, C, hC, fun x hx ↦ ?_⟩
  rw [groundState_eq_helmholtzConv hv_cont hv_supp hpos x]
  exact hasymp x ((le_max_left _ _).trans hx)

end GroundStateFarField

end Papers.arxiv_2106_13307
