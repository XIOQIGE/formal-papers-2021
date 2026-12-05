module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.HardyBessel
public import Papers.arxiv_2101_07008.SubellipticExamples

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Counterexamples for Source Discrepancies (`arXiv:2101.07008`)

Compiling Lean 4 counterexamples on genuine canonical carriers satisfying all standing and local
assumptions of Michael Ruzhansky and Bolys Sabitbek, *"Hardy and Rellich inequalities with Bessel
pairs"* (`arXiv:2101.07008`), documenting the discrepancies recorded in
`README.md#formalization-notes`:

1. **Missing `r₀`–`Ω` separation in Theorem 2.2 ((2.10), lines 296–308)
   and the Euclidean `\Omega = \mathbb{R}^n` corollary (lines 401–413)**:
   `erratum_main_thm_counterexample` constructs positive radial smooth functions `W_rad, H_rad`
   and `r₀ > 0` satisfying (2.9)–(2.10) on `EuclideanSpace ℝ (Fin 3)` (`p = 2`,
   `Q = 3`, `A = I_3`, `d(x) = ‖x‖`) together with a smooth compactly supported test function
   `u : 𝓓^{1}(B(0, 1), ℂ)` for which the Hardy inequality fails strictly on both `B(0, 1)` and
   `\mathbb{R}^3`.
2. **Lemma 2.4 equality characterization (line 331)**:
   * `erratum_picone_nonneg_counterexample` exhibits a smooth complex-valued `u = i v` (and real
     negative `u = -v`) with `v > 0` on `B(0, 1)` where `L(u, v) = R(u, v) = 0` everywhere, yet
     `u ≥ 0` fails everywhere.
   * `erratum_picone_ae_diff_counterexample` exhibits a nonnegative a.e.-differentiable step
     function on connected `B(0, 1)` with `L(u, v) = 0` a.e. that is not a single constant
     multiple of `v` a.e.
3. **Baouendi–Grushin matrix `A(x)` (line 455) and gauge calculation `|∇_γ d_γ|^2` (lines
   461–468)**:
   * `erratum_bg_matrix_mismatch` shows at `γ = 2, ξ = 1, ζ = 1` that the quadratic form of the
     matrix on line 455 (`diag(1, γ |ξ|^γ)`) disagrees with `|∇_γ f|^2` on line 457.
   * `erratum_bg_psi_mismatch` shows for `k = 1, l = 1, γ = 2` at `(ξ, ζ) = (2, 1)` that the
     gauge `d_γ(x) = (|ξ|^{2γ} + |ζ|^2)^{1/(2γ)}` of line 461 satisfies
     `|∇_γ d_γ|^2(x) = 80 * 17^{-3/2} ≠ 16 / 17 = |ξ|^{2γ} d_γ^{-2γ}(x)`.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient RealInnerProductSpace

section ErratumMainThm

/-- Counterexample to Theorem 2.2 ((2.10), lines 296–308) when no lower
bound `r₀ ≤ d(x)` on `Ω` is imposed (and simultaneously to the Euclidean corollary on
`Ω = \mathbb{R}^3`, lines 401–413): on `EuclideanSpace ℝ (Fin 3)` with `A = I_3`, `p = 2`,
`Q = 3`, `d(x) = ‖x‖`, and `Ω = Metric.ball 0 1`, there exist smooth strictly positive radial
weights `W_rad, H_rad`, a threshold `r₀ > 0` satisfying (2.9)–(2.10), and a
smooth compactly supported test function `u : 𝓓^{1}(Ω, ℂ)` such that
`∫ x in Ω, W_rad ‖x‖ * (‖∇(Re u) x‖^2 + ‖∇(Im u) x‖^2) ∂μ < ∫ x in Ω, H_rad ‖x‖ * ‖u x‖^2 ∂μ`.
-/
theorem erratum_main_thm_counterexample
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (W_rad H_rad : ℝ → ℝ) (r₀ : ℝ) (u : 𝓓^{1}(Ω, ℂ)),
      0 < r₀ ∧
      (∀ r, 0 < W_rad r ∧ 0 < H_rad r) ∧
      Continuous W_rad ∧ Continuous H_rad ∧
      IntegrableOn (fun s ↦ s ^ (2 : ℝ) * H_rad s) (Set.Ici r₀) ∧
      IntegrableOn (fun s ↦ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s))
        (Set.Ici r₀) ∧
      (∫ s in Set.Ici r₀,
        ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) ≤ 1 / 2) ∧
      ∫ x in (Ω : Set _), W_rad ‖x‖ *
          (‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
            ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2) ∂μ <
        ∫ x in (Ω : Set _), H_rad ‖x‖ * ‖u x‖ ^ 2 ∂μ := by
  intro Ω
  let uFun : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
    (Real.smoothTransition (1 / 4 - ‖x‖ ^ 2) : ℂ)
  have hu_cd : ContDiff ℝ 1 uFun :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hsupp_sub : Function.support uFun ⊆ Metric.closedBall 0 (1 / 2) := by
    intro x hx
    rw [Function.mem_support, ne_eq] at hx
    have hpos : 0 < 1 / 4 - ‖x‖ ^ 2 := by
      by_contra hle
      have h0 := Real.smoothTransition.zero_of_nonpos (not_lt.mp hle)
      exact hx (by dsimp [uFun]; rw [h0, Complex.ofReal_zero])
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  have huc : HasCompactSupport uFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) hsupp_sub
  have hts_sub : tsupport uFun ⊆ (Ω : Set _) := by
    refine (closure_minimal hsupp_sub Metric.isClosed_closedBall).trans ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let u : 𝓓^{1}(Ω, ℂ) := ⟨uFun, hu_cd, huc, hts_sub⟩
  let C_u : ℝ := ∫ x in (Ω : Set _), ‖(u : _ → ℂ) x‖ ^ 2 ∂μ
  let E_u : ℝ := ∫ x in (Ω : Set _),
    (‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
      ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2) ∂μ
  have hCu_pos : 0 < C_u := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖(u : _ → ℂ) x‖ ^ 2) :=
      u.contDiff.continuous.norm.pow 2
    have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖(u : _ → ℂ) x‖ ^ 2) :=
      huc.mono fun x hx ↦ by
        rw [Function.mem_support, ne_eq] at hx ⊢
        intro h0; apply hx; simp [u, h0]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖(u : _ → ℂ) x‖ ^ 2) μ :=
      hcont.integrable_of_hasCompactSupport hsupp
    have hset_eq : C_u = ∫ x, ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnx : x ∉ tsupport uFun := fun h ↦ hx (hts_sub h)
      simp [u, image_eq_zero_of_notMem_tsupport hnx]
    rw [hset_eq, integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
    have h0_pos : 0 < ‖(u : _ → ℂ) 0‖ ^ 2 := by
      have hst : 0 < Real.smoothTransition (1 / 4 - ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by
        apply Real.smoothTransition.pos_of_pos
        norm_num
      have hnorm : 0 < ‖(u : _ → ℂ) 0‖ := by
        change 0 < ‖(Real.smoothTransition (1 / 4 - ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hst.le]
        exact hst
      exact sq_pos_of_pos hnorm
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp hcont.isOpen_support 0 (Function.mem_support.mpr h0_pos.ne')
    exact lt_of_lt_of_le (Metric.measure_ball_pos μ 0 hr_pos) (measure_mono hr_sub)
  have hEu_nn : 0 ≤ E_u := setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ by positivity
  let M : ℝ := 4 * (E_u + 1) / C_u
  have hM_pos : 0 < M := by positivity
  let W_rad : ℝ → ℝ := fun _ ↦ 1
  let H_rad : ℝ → ℝ := fun r ↦ M / (1 + r ^ 4)
  let r₀ : ℝ := max 1 (Real.sqrt (2 * M) + 1)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_sq : 2 * M ≤ r₀ ^ 2 := by
    have h1 : Real.sqrt (2 * M) ≤ r₀ :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  have hH_int : IntegrableOn (fun s ↦ s ^ (2 : ℝ) * H_rad s) (Set.Ici r₀) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hdom : IntegrableOn (fun s : ℝ ↦ M * s ^ (-2 : ℝ)) (Set.Ioi r₀) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hr₀_pos).const_mul M
    refine hdom.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).restrict) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_trans hr₀_pos hs
    have hnn : 0 ≤ s ^ (2 : ℝ) * H_rad s := mul_nonneg (Real.rpow_nonneg hs_pos.le _)
      (div_nonneg hM_pos.le (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp [H_rad]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hden : s ^ 4 ≤ 1 + s ^ 4 := le_add_of_nonneg_left zero_le_one
    calc s ^ 2 * (M / (1 + s ^ 4))
        ≤ s ^ 2 * (M / s ^ 4) := by gcongr
      _ = M * (s ^ 2)⁻¹ := by field_simp
  have habl_bound : ∀ s ∈ Set.Ioi r₀,
      ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s ≤ 2 * M * s ^ (-1 : ℝ) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans hr₀_pos hs
    have htail_dom : IntegrableOn (fun t : ℝ ↦ M * t ^ (-2 : ℝ)) (Set.Ici s) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hs_pos).const_mul M
    have htail_sub : IntegrableOn (fun t ↦ t ^ (2 : ℝ) * H_rad t) (Set.Ici s) :=
      hH_int.mono_set (Set.Ici_subset_Ici.mpr hs.le)
    have hle : ∫ t in Set.Ici s, t ^ (2 : ℝ) * H_rad t ≤ ∫ t in Set.Ici s, M * t ^ (-2 : ℝ) := by
      refine setIntegral_mono_on htail_sub htail_dom measurableSet_Ici fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht
      dsimp [H_rad]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hden : t ^ 4 ≤ 1 + t ^ 4 := le_add_of_nonneg_left zero_le_one
      calc t ^ 2 * (M / (1 + t ^ 4))
          ≤ t ^ 2 * (M / t ^ 4) := by gcongr
        _ = M * (t ^ 2)⁻¹ := by field_simp
    have hval : ∫ t in Set.Ici s, M * t ^ (-2 : ℝ) = M * s ^ (-1 : ℝ) := by
      rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num) hs_pos]
      norm_num
    rw [ablPhi_apply]
    linarith
  have hcond_dom : IntegrableOn (fun s : ℝ ↦ 2 * M * s ^ (-3 : ℝ)) (Set.Ioi r₀) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr₀_pos).const_mul (2 * M)
  have hcond_meas : AEStronglyMeasurable
      (fun s ↦ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s))
      (volume.restrict (Set.Ioi r₀)) := by
    have hcont : ContinuousOn (fun s ↦ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s /
        (s ^ (2 : ℝ) * W_rad s)) (Set.Ioi r₀) := by
      refine ((ablPhi_continuousOn hH_int).mono Set.Ioi_subset_Ici_self).div ?_ fun s hs ↦ ?_
      · exact (continuousOn_id.rpow_const fun s hs ↦
          Or.inl (lt_trans hr₀_pos hs).ne').mul continuousOn_const
      · have hs_pos : 0 < s := lt_trans hr₀_pos hs
        dsimp [W_rad]; positivity
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hcond_int_Ioi : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s))
      (Set.Ioi r₀) := by
    refine hcond_dom.mono' hcond_meas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_trans hr₀_pos hs
    have hnn : 0 ≤ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) := by
      refine div_nonneg (ablPhi_nonneg fun t ht ↦ ?_) (by dsimp [W_rad]; positivity)
      exact mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hs_pos ht).le _)
        (div_nonneg hM_pos.le (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hb := habl_bound s hs
    have hdiv_le : ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) ≤
        (2 * M * s ^ (-1 : ℝ)) / s ^ (2 : ℝ) := by
      dsimp [W_rad]
      rw [mul_one]
      exact div_le_div_of_nonneg_right hb (Real.rpow_nonneg hs_pos.le _)
    refine hdiv_le.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, mul_assoc, ← Real.rpow_add hs_pos]
    congr 2; norm_num
  have hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s))
      (Set.Ici r₀) :=
    hcond_int_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) ≤ 1 / 2 := by
    rw [integral_Ici_eq_integral_Ioi]
    have h1 : ∫ s in Set.Ioi r₀,
        ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) ≤
        ∫ s in Set.Ioi r₀, 2 * M * s ^ (-3 : ℝ) := by
      refine setIntegral_mono_on hcond_int_Ioi hcond_dom measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_trans hr₀_pos hs
      have hdiv_le : ablPhi (fun t ↦ t ^ (2 : ℝ) * H_rad t) s / (s ^ (2 : ℝ) * W_rad s) ≤
          (2 * M * s ^ (-1 : ℝ)) / s ^ (2 : ℝ) := by
        dsimp [W_rad]
        rw [mul_one]
        exact div_le_div_of_nonneg_right (habl_bound s hs) (Real.rpow_nonneg hs_pos.le _)
      refine hdiv_le.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, mul_assoc, ← Real.rpow_add hs_pos]
      congr 2; norm_num
    have h2 : ∫ s in Set.Ioi r₀, 2 * M * s ^ (-3 : ℝ) = M * r₀ ^ (-2 : ℝ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr₀_pos]
      norm_num
      ring
    have h3 : M * r₀ ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀_pos.le, Real.rpow_natCast,
        mul_inv_le_iff₀ (sq_pos_of_pos hr₀_pos)]
      linarith
    linarith
  refine ⟨W_rad, H_rad, r₀, u, hr₀_pos, fun _ ↦ ⟨zero_lt_one, by dsimp [H_rad]; positivity⟩,
    continuous_const, continuous_const.div (continuous_const.add (continuous_pow 4))
      fun _ ↦ by positivity,
    hH_int, hcond_int, hcond_le, ?_⟩
  have hLHS_eq : ∫ x in (Ω : Set _), W_rad ‖x‖ *
      (‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
        ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2) ∂μ = E_u := by
    simp [W_rad, E_u]
  have hRHS_lb : 2 * (E_u + 1) ≤ ∫ x in (Ω : Set _), H_rad ‖x‖ * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    have hint1 : IntegrableOn (fun x ↦ (M / 2) * ‖(u : _ → ℂ) x‖ ^ 2) Ω μ := by
      have hcont : ContinuousOn (fun x ↦ (M / 2) * ‖(u : _ → ℂ) x‖ ^ 2)
          (tsupport (u : _ → ℂ)) :=
        (continuousOn_const.mul (u.contDiff.continuous.norm.pow 2).continuousOn)
      have hsupp : Function.support (fun x ↦ (M / 2) * ‖(u : _ → ℂ) x‖ ^ 2) ⊆
          tsupport (u : _ → ℂ) := fun x hx ↦ by
        rw [Function.mem_support, ne_eq] at hx
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
      rw [IntegrableOn, ← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
        Measure.restrict_restrict u.hasCompactSupport.isCompact.measurableSet,
        Set.inter_eq_self_of_subset_left u.tsupport_subset]
      exact hcont.integrableOn_compact u.hasCompactSupport.isCompact
    have hint2 : IntegrableOn (fun x ↦ H_rad ‖x‖ * ‖(u : _ → ℂ) x‖ ^ 2) Ω μ := by
      have hcont : ContinuousOn (fun x ↦ H_rad ‖x‖ * ‖(u : _ → ℂ) x‖ ^ 2)
          (tsupport (u : _ → ℂ)) :=
        (((continuous_const.div (continuous_const.add (continuous_pow 4))
          fun x ↦ by dsimp; have := Even.pow_nonneg (by decide : Even 4) x; linarith).comp
          continuous_norm).continuousOn.mul
          (u.contDiff.continuous.norm.pow 2).continuousOn)
      have hsupp : Function.support (fun x ↦ H_rad ‖x‖ * ‖(u : _ → ℂ) x‖ ^ 2) ⊆
          tsupport (u : _ → ℂ) := fun x hx ↦ by
        rw [Function.mem_support, ne_eq] at hx
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
      rw [IntegrableOn, ← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
        Measure.restrict_restrict u.hasCompactSupport.isCompact.measurableSet,
        Set.inter_eq_self_of_subset_left u.tsupport_subset]
      exact hcont.integrableOn_compact u.hasCompactSupport.isCompact
    have hmono := setIntegral_mono_on hint1 hint2 Ω.isOpen.measurableSet fun x hx ↦ by
      have hx_lt : ‖x‖ < 1 := by
        change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 at hx
        rwa [Metric.mem_ball, dist_zero_right] at hx
      have hx4 : 1 + ‖x‖ ^ 4 ≤ 2 := by
        have h1 : ‖x‖ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 4
        linarith
      have hH_lb : M / 2 ≤ H_rad ‖x‖ := by
        dsimp [H_rad]
        exact div_le_div_of_nonneg_left hM_pos.le (by positivity) hx4
      exact mul_le_mul_of_nonneg_right hH_lb (sq_nonneg _)
    have hconst_int : ∫ x in (Ω : Set _), (M / 2) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ = (M / 2) * C_u :=
      integral_const_mul (M / 2) _
    have hMC : (M / 2) * C_u = 2 * (E_u + 1) := by
      dsimp [M]
      have hCu_ne : C_u ≠ 0 := hCu_pos.ne'
      field_simp
      norm_num
    linarith
  linarith

end ErratumMainThm

section ErratumPiconeEquality

private lemma piconeFirstL_of_grad_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hp : 0 < p)
    (hv : gradient v x = 0) (hre : gradient (fun y ↦ (u y).re) x = 0)
    (him : gradient (fun y ↦ (u y).im) x = 0) (hnorm : gradient (fun y ↦ ‖u y‖) x = 0) :
    piconeFirstL A p u v x = 0 := by
  simp only [piconeFirstL_apply, matrixGradNorm_apply, matrixGradNormSq_apply,
    matrixGradNormSqReal_apply, matrixGradNormReal_apply, matrixGradInner_apply,
    hv, hre, him, hnorm, TauCeti.PDE.matrixBilinearForm_apply,
    WithLp.ofLp_zero, dotProduct_zero, Matrix.mulVec_zero,
    Real.sqrt_zero, Real.zero_rpow hp.ne', mul_zero, add_zero, sub_zero]

private lemma piconeFirstR_of_grad_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hp : 0 < p)
    (hv : gradient v x = 0) (hre : gradient (fun y ↦ (u y).re) x = 0)
    (him : gradient (fun y ↦ (u y).im) x = 0)
    (hquot : gradient (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x = 0) :
    piconeFirstR A p u v x = 0 := by
  simp only [piconeFirstR_apply, matrixGradNorm_apply, matrixGradNormSq_apply,
    matrixGradNormSqReal_apply, matrixGradNormReal_apply, matrixGradInner_apply,
    hv, hre, him, hquot, TauCeti.PDE.matrixBilinearForm_apply,
    WithLp.ofLp_zero, dotProduct_zero, Matrix.mulVec_zero,
    Real.sqrt_zero, Real.zero_rpow hp.ne', zero_mul, add_zero, sub_zero]

private lemma gradient_of_eq_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hf : ∀ y, f y = c) (x : EuclideanSpace ℝ (Fin n)) :
    gradient f x = 0 := by
  rw [gradient, show f = fun _ ↦ c from funext hf, fderiv_const_apply]; simp

/-- Counterexample to the `u ≥ 0` necessity claim in Lemma 2.4 (line 331):
on `Ω = B(0, 1) ⊂ ℝ^3` with `A = I_3`, `p = 2`, `v(x) = 1`, the smooth function `u(x) = i`
satisfies `u = i * v` and `L(u, v) = R(u, v) = 0` everywhere on `Ω`, yet `u x` is nowhere real
and nonnegative. -/
theorem erratum_picone_nonneg_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ x, A x = 1) ∧
      (∀ x, v x = 1) ∧
      (∀ x, u x = Complex.I) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        0 < v x ∧ piconeFirstL A 2 u v x = 0 ∧ piconeFirstR A 2 u v x = 0 ∧
          (u x).im ≠ 0) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Complex.I, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun x ↦ ?_⟩
  have hgrad_v : gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x = 0 :=
    gradient_of_eq_const 1 (fun _ ↦ rfl) x
  have hgrad_re : gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Complex.I.re) x = 0 :=
    gradient_of_eq_const Complex.I.re (fun _ ↦ rfl) x
  have hgrad_im : gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Complex.I.im) x = 0 :=
    gradient_of_eq_const Complex.I.im (fun _ ↦ rfl) x
  have hgrad_norm : gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖Complex.I‖) x = 0 :=
    gradient_of_eq_const ‖Complex.I‖ (fun _ ↦ rfl) x
  have hgrad_quot :
      gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖Complex.I‖ ^ (2 : ℝ) / (1 : ℝ) ^ ((2 : ℝ) - 1))
        x = 0 :=
    gradient_of_eq_const (‖Complex.I‖ ^ (2 : ℝ) / (1 : ℝ) ^ ((2 : ℝ) - 1)) (fun _ ↦ rfl) x
  refine ⟨zero_lt_one,
    piconeFirstL_of_grad_zero _ 2 _ _ x zero_lt_two hgrad_v hgrad_re hgrad_im hgrad_norm,
    piconeFirstR_of_grad_zero _ 2 _ _ x zero_lt_two hgrad_v hgrad_re hgrad_im hgrad_quot,
    by simp⟩

/-- Counterexample to the `a.e.` differentiability equality claim in Lemma 2.4
(line 331): on the connected open ball `Ω = B(0, 1) ⊂ ℝ^3` with `A = I_3`, `p = 2`, `v(x) = 1`,
the nonnegative function `u(x) = if 0 < x 0 then 1 else 2` is differentiable a.e. in `Ω` and
satisfies `L(u, v) = 0` a.e. in `Ω`, yet there is no constant `c : ℂ` with `u = c * v` a.e.
in `Ω`. -/
theorem erratum_picone_ae_diff_counterexample
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (v : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → ℂ),
      Ω = Metric.ball 0 1 ∧
      (∀ x, A x = 1) ∧
      (∀ x, v x = 1) ∧
      (∀ x, u x = if 0 < x 0 then 1 else 2) ∧
      IsPreconnected Ω ∧
      (∀ᵐ x ∂(μ.restrict Ω), DifferentiableAt ℝ u x ∧ piconeFirstL A 2 u v x = 0) ∧
      ¬∃ c : ℂ, ∀ᵐ x ∂(μ.restrict Ω), u x = c * (v x : ℂ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ if 0 < x 0 then 1 else 2
  refine ⟨Ω, A, v, u, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · exact (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  · let H : Set (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ⁻¹' {0}
    have hH_meas0 : μ H = 0 := by
      have hproper : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap ≠ 0 →
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap ≠ ⊤ :=
        fun hne htop ↦ by
        apply hne
        ext x
        have : x ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap := by
          rw [htop]; trivial
        exact this
      have hneq0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
        simp at this
      exact Measure.addHaar_submodule μ _ (hproper hneq0)
    have hae_H : ∀ᵐ x ∂(μ.restrict Ω), x ∉ H := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      have hnotH : ∀ᵐ x ∂μ, x ∉ H := ae_iff.mpr (by simpa using hH_meas0)
      filter_upwards [hnotH] with x hx _
      exact hx
    filter_upwards [hae_H] with x hxH
    have hx0 : x 0 ≠ 0 := hxH
    have hnear_u : u =ᶠ[𝓝 x] Function.const _ (u x) := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          continuous_const).mem_nhds hlt] with y hy
        change y 0 < 0 at hy
        simp [u, not_lt.mpr hy.le, not_lt.mpr hlt.le]
      · filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mem_nhds hgt] with y hy
        change 0 < y 0 at hy
        simp [u, hy, hgt]
    have hud : DifferentiableAt ℝ u x :=
      (differentiableAt_const (u x)).congr_of_eventuallyEq hnear_u
    have hre : gradient (fun y ↦ (u y).re) x = 0 := by
      have hn : (fun y ↦ (u y).re) =ᶠ[𝓝 x] Function.const _ (u x).re :=
        hnear_u.mono fun y hy ↦ congrArg Complex.re hy
      rw [gradient, hn.fderiv_eq, fderiv_const]; simp
    have him : gradient (fun y ↦ (u y).im) x = 0 := by
      have hn : (fun y ↦ (u y).im) =ᶠ[𝓝 x] Function.const _ (u x).im :=
        hnear_u.mono fun y hy ↦ congrArg Complex.im hy
      rw [gradient, hn.fderiv_eq, fderiv_const]; simp
    have hnorm : gradient (fun y ↦ ‖u y‖) x = 0 := by
      have hn : (fun y ↦ ‖u y‖) =ᶠ[𝓝 x] Function.const _ ‖u x‖ :=
        hnear_u.mono fun y hy ↦ congrArg norm hy
      rw [gradient, hn.fderiv_eq, fderiv_const]; simp
    have hv_grad : gradient v x = 0 := gradient_of_eq_const 1 (fun _ ↦ rfl) x
    exact ⟨hud, piconeFirstL_of_grad_zero A 2 u v x zero_lt_two hv_grad hre him hnorm⟩
  · rintro ⟨c, hc⟩
    let B₁ : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) (1 / 4)
    let B₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)) (1 / 4)
    have hB₁_sub : B₁ ⊆ Ω := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ = 1 / 2 := by
        simp
      calc ‖y‖ = ‖(y - EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) +
            EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ := by abel_nf
        _ ≤ ‖y - EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ +
            ‖EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by linarith
        _ < 1 := by norm_num
    have hB₂_sub : B₂ ⊆ Ω := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)‖ = 1 / 2 := by
        simp
      calc ‖y‖ = ‖(y - EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)) +
            EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)‖ := by abel_nf
        _ ≤ ‖y - EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)‖ +
            ‖EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by linarith
        _ < 1 := by norm_num
    have hB₁_pos : 0 < (μ.restrict Ω) B₁ := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_left hB₁_sub]
      exact Metric.measure_ball_pos μ _ (by norm_num)
    have hB₂_pos : 0 < (μ.restrict Ω) B₂ := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_left hB₂_sub]
      exact Metric.measure_ball_pos μ _ (by norm_num)
    have h1 : ∃ x₁ ∈ B₁, u x₁ = c * (v x₁ : ℂ) := by
      by_contra hnone
      push Not at hnone
      have hsub : B₁ ⊆ {x | u x ≠ c * (v x : ℂ)} := fun x hx ↦ hnone x hx
      have : (μ.restrict Ω) B₁ = 0 := measure_mono_null hsub (ae_iff.mp hc)
      exact absurd this hB₁_pos.ne'
    have h2 : ∃ x₂ ∈ B₂, u x₂ = c * (v x₂ : ℂ) := by
      by_contra hnone
      push Not at hnone
      have hsub : B₂ ⊆ {x | u x ≠ c * (v x : ℂ)} := fun x hx ↦ hnone x hx
      have : (μ.restrict Ω) B₂ = 0 := measure_mono_null hsub (ae_iff.mp hc)
      exact absurd this hB₂_pos.ne'
    obtain ⟨x₁, hx₁B, hx₁eq⟩ := h1
    obtain ⟨x₂, hx₂B, hx₂eq⟩ := h2
    have hx₁_pos : 0 < x₁ 0 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx₁B
      have hcoord : |x₁ 0 - 1 / 2| ≤ ‖x₁ - EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x₁ - EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)) 0
      linarith [(abs_sub_lt_iff.mp (lt_of_le_of_lt hcoord hx₁B)).2]
    have hx₂_neg : x₂ 0 < 0 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx₂B
      have hcoord : |x₂ 0 - (-1 / 2)| ≤ ‖x₂ - EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x₂ - EuclideanSpace.single (0 : Fin 3) (-1 / 2 : ℝ)) 0
      linarith [(abs_sub_lt_iff.mp (lt_of_le_of_lt hcoord hx₂B)).1]
    simp only [u, v, hx₁_pos, ite_true, Complex.ofReal_one, mul_one] at hx₁eq
    simp only [u, v, not_lt.mpr hx₂_neg.le, ite_false, Complex.ofReal_one, mul_one] at hx₂eq
    norm_num [← hx₁eq] at hx₂eq

end ErratumPiconeEquality

section ErratumBaouendiGrushin

/-- Counterexample showing that the matrix `A(x) = diag(I_k, γ |ξ|^γ I_l)` printed on line 455
of `main.tex` does not match `|∇_γ f|^2 = |∇_ξ f|^2 + γ^2 |ξ|^{2γ} |∇_ζ f|^2` from line 457:
for `k = 1, l = 1, γ = 2` at `x = (1, 1)` and `f(x) = x 1`, the matrix quadratic form gives `2`
whereas `|∇_γ f|^2` gives `4`. -/
theorem erratum_bg_matrix_mismatch :
    let A_source : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.diagonal ![1, 2 * |x 0| ^ (2 : ℝ)]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    matrixGradNormSqReal A_source f x = 2 ∧
      (fderiv ℝ f x (EuclideanSpace.single 0 1) ^ 2 +
        (2 * |x 0| ^ (2 : ℝ)) ^ 2 * fderiv ℝ f x (EuclideanSpace.single 1 1) ^ 2) = 4 := by
  intro A_source f x
  have hfd : fderiv ℝ f x = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv
  have hgrad : gradient f x = EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [gradient, hfd]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext w
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  refine ⟨?_, ?_⟩
  · rw [matrixGradNormSqReal_apply, matrixGradInner_apply, TauCeti.PDE.matrixBilinearForm_apply,
      hgrad, dotProduct, Fin.sum_univ_two]
    simp [A_source, x, Matrix.mulVec_diagonal]
  · rw [hfd]
    simp [x]
    norm_num

/-- Counterexample showing that the gauge `d_γ(x) = (|ξ|^{2γ} + |ζ|^2)^{1/(2γ)}` (line 461) and
horizontal gradient `∇_γ = (∇_ξ, γ |ξ|^γ ∇_ζ)` (line 457) do not satisfy lines 467–468
(`|∇_γ d_γ|^2(x) = |ξ|^{2γ} d_γ^{-2γ}(x)`) when `γ ≠ 1`: for `k = 1, l = 1, γ = 2` at
`x = (2, 1)`, `|∇_2 d_2|^2(x) = 80 * 17^{-3/2} ≠ 16 / 17 = |ξ|^4 d_2^{-4}(x)`. -/
theorem erratum_bg_psi_mismatch :
    let d_source : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ((x 0) ^ 4 + (x 1) ^ 2) ^ (1 / 4 : ℝ)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    (fderiv ℝ d_source x (EuclideanSpace.single 0 1) ^ 2 +
        (2 * |x 0| ^ (2 : ℝ)) ^ 2 * fderiv ℝ d_source x (EuclideanSpace.single 1 1) ^ 2) =
      80 * (17 : ℝ) ^ (-3 / 2 : ℝ) ∧
    (|x 0| ^ (4 : ℝ) * d_source x ^ (-4 : ℝ)) = 16 / 17 ∧
    (80 * (17 : ℝ) ^ (-3 / 2 : ℝ) ≠ (16 / 17 : ℝ)) := by
  intro d_source x
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 4 + (y 1) ^ 2
  have hρx : ρ x = 17 := by dsimp [ρ, x]; norm_num
  have hρ_fd : HasFDerivAt ρ
      ((4 * (x 0) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 4)
        ((4 * (x 0) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 4).congr_fderiv
        (by ext v; simp)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
        ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2).congr_fderiv
        (by ext v; simp)
    exact h0.add h1
  have hd_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ y ^ (1 / 4 : ℝ))
      ((1 / 4 * ρ x ^ ((1 / 4 : ℝ) - 1)) •
        ((4 * (x 0) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ))
      (Or.inl (by rw [hρx]; norm_num : ρ x ≠ 0))).comp_hasFDerivAt x hρ_fd
  have hfd_eq : fderiv ℝ d_source x =
      (1 / 4 * (17 : ℝ) ^ (-3 / 4 : ℝ)) •
        ((4 * (2 : ℝ) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * (1 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    change fderiv ℝ (fun y ↦ ρ y ^ (1 / 4 : ℝ)) x = _
    rw [hd_fd.fderiv, hρx, show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
    simp [x]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfd_eq]
    simp only [one_div, Fin.isValue, mul_one, smul_add, add_apply, smul_apply, PiLp.proj_apply,
      PiLp.single_eq_same, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
      mul_zero, add_zero, Real.rpow_ofNat, sq_abs, zero_ne_one, zero_add]
    have hsq : ((17 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 = (17 : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((17 : ℝ) ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; norm_num
    calc (4⁻¹ * (17 : ℝ) ^ (-3 / 4 : ℝ) * (4 * 2 ^ 3)) ^ 2 +
          (2 * (2 : ℝ) ^ 2) ^ 2 * (4⁻¹ * (17 : ℝ) ^ (-3 / 4 : ℝ) * 2) ^ 2
        = 80 * ((17 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := by ring
      _ = 80 * (17 : ℝ) ^ (-3 / 2 : ℝ) := by rw [hsq]
  · have hx0 : |x 0| = 2 := by simp [x]
    have hd_val : d_source x = (17 : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [d_source, x]; norm_num
    rw [hx0, hd_val, ← Real.rpow_mul (by norm_num)]
    norm_num
  · intro heq
    have hpos : 0 < (17 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul : 80 * (17 : ℝ) ^ (-3 / 2 : ℝ) * (17 : ℝ) ^ (3 / 2 : ℝ) =
        (16 / 17 : ℝ) * (17 : ℝ) ^ (3 / 2 : ℝ) := by rw [heq]
    have hcancel : (17 : ℝ) ^ (-3 / 2 : ℝ) * (17 : ℝ) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num), show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero]
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hpow2 : ((17 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 17 ^ 3 := by
      rw [← Real.rpow_natCast ((17 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsq : ((80 : ℝ) * 17 / 16) ^ 2 = 17 ^ 3 := by
      have hsub : (17 : ℝ) ^ (3 / 2 : ℝ) = 80 * 17 / 16 := by linarith
      rw [← hsub, hpow2]
    norm_num at hsq

end ErratumBaouendiGrushin

end Papers.arxiv_2101_07008
