module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09342.AnyonHeisenbergUR

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anyon HUR Darboux Factorization, Asymptotic Limits, and Table 1 Bounds

Completes the Heisenberg uncertainty relation (HUR) analysis for the relativistic Jackiw-Nair
anyon in 2+1 dimensions (`arXiv:2107.09342v2`, `EPL_clean.tex:333-366` and Table 1)
under standard Lean axioms:
1. 2D radial Darboux factorization for `V_α(q) = q² + α² / q²`, ground-state ODE and Rayleigh
   eigenvalue `α + 1` for `w_α(q) = q^α exp(-q² / 2)`, finite-energy Sobolev admissibility
   `IsAdmissibleHurState` (deriving boundary vanishing automatically via FTC/bounded variation),
   and exact infimum `sInf = α + 1`.
2. `d → 0` and `d → ∞` (`λ = 0`) limits for both the printed (`γ = 1 + √3`) and repaired
   (`γ = 1 + √(3 / 2)`) potentials, plus divergence for `λ > 0` as `d → ∞`.
3. Closed-form `λ = 1` potential identity, `λ = 0` potential bounds, and Table 1 eigenvalue bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped Topology

/-! ## Part 1: 2D Radial Darboux Factorization and Ground-State Spectrum -/

/-- Darboux radial potential `V_α(q) = q² + α² / q²`. -/
def darbouxPotential (α q : ℝ) : ℝ := q ^ 2 + α ^ 2 / q ^ 2

theorem darbouxPotential_def : darbouxPotential = fun α q ↦ q ^ 2 + α ^ 2 / q ^ 2 := by
  funext _ _; rw [darbouxPotential]

@[simp] theorem darbouxPotential_apply (α q : ℝ) :
    darbouxPotential α q = q ^ 2 + α ^ 2 / q ^ 2 := by rw [darbouxPotential]

/-- Darboux ground-state profile `w_α(q) = q^α exp(-q² / 2)`. -/
def darbouxGroundState (α q : ℝ) : ℂ := ((q ^ α * Real.exp (-(q ^ 2) / 2) : ℝ) : ℂ)

theorem darbouxGroundState_def :
    darbouxGroundState = fun α q ↦ ((q ^ α * Real.exp (-(q ^ 2) / 2) : ℝ) : ℂ) := by
  funext _ _; rw [darbouxGroundState]

@[simp] theorem darbouxGroundState_apply (α q : ℝ) :
    darbouxGroundState α q = ((q ^ α * Real.exp (-(q ^ 2) / 2) : ℝ) : ℂ) := by
  rw [darbouxGroundState]

/-- At `α = 0` and `q > 0`, `darbouxGroundState 0 q = exp(-q² / 2)`. -/
theorem darbouxGroundState_zero_eq {q : ℝ} (_hq : 0 < q) :
    darbouxGroundState 0 q = ((Real.exp (-(q ^ 2) / 2) : ℝ) : ℂ) := by
  simp [darbouxGroundState_apply]

private lemma rpow_sub_one_pos {q : ℝ} (hq : 0 < q) (s : ℝ) : q ^ (s - 1) = q ^ s / q := by
  rw [sub_eq_add_neg, Real.rpow_add hq, Real.rpow_neg_one, div_eq_mul_inv]

private lemma hasDerivAt_darbouxGroundState {α q : ℝ} (hq : 0 < q) :
    HasDerivAt (darbouxGroundState α) (((α / q - q : ℝ) : ℂ) * darbouxGroundState α q) q := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(q ^ 2) / 2) * (-q)) q :=
    (by convert ((hasDerivAt_pow 2 q).neg.div_const 2) using 1; ring :
      HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-q) q).exp
  have hreal : HasDerivAt (fun t : ℝ ↦ t ^ α * Real.exp (-(t ^ 2) / 2))
      ((α / q - q) * (q ^ α * Real.exp (-(q ^ 2) / 2))) q :=
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hq.ne')).mul hexp).congr_deriv
      (by rw [rpow_sub_one_pos hq]; field_simp [hq.ne']; ring)
  simpa only [darbouxGroundState_def, Complex.ofReal_mul] using hreal.ofReal_comp

private lemma deriv_darbouxGroundState {α q : ℝ} (hq : 0 < q) :
    deriv (darbouxGroundState α) q = ((α / q - q : ℝ) : ℂ) * darbouxGroundState α q :=
  (hasDerivAt_darbouxGroundState hq).deriv

/-- Ground-state radial eigenvalue ODE for `darbouxGroundState α` and `darbouxPotential α`. -/
theorem darbouxGroundState_ode {α q : ℝ} (hq : 0 < q) :
    (1 / 2 : ℂ) * (radLaplacianOp (darbouxGroundState α) q +
      (darbouxPotential α q : ℂ) * darbouxGroundState α q) =
      ((α + 1 : ℝ) : ℂ) * darbouxGroundState α q := by
  have hd1 : deriv (darbouxGroundState α) =ᶠ[𝓝 q]
      fun t ↦ ((α / t - t : ℝ) : ℂ) * darbouxGroundState α t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun _ ht ↦ deriv_darbouxGroundState ht
  have hdiv : HasDerivAt (fun t : ℝ ↦ α / t) (-α / q ^ 2) q := by
    rw [show (fun t : ℝ ↦ α / t) = fun t ↦ α * t⁻¹ from funext fun t ↦ div_eq_mul_inv α t]
    exact ((hasDerivAt_inv hq.ne').const_mul α).congr_deriv (by ring)
  have hprod := (hdiv.sub (hasDerivAt_id q)).ofReal_comp.mul
    (hasDerivAt_darbouxGroundState (α := α) hq)
  have hd2 : deriv (deriv (darbouxGroundState α)) q =
      (((-α / q ^ 2 - 1 + (α / q - q) ^ 2 : ℝ) : ℂ) * darbouxGroundState α q) := by
    rw [(hprod.congr_of_eventuallyEq hd1).deriv]; dsimp only [Pi.sub_apply, id_eq]; push_cast; ring
  rw [radLaplacianOp_apply, hd2, deriv_darbouxGroundState hq, darbouxPotential_apply]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'; push_cast; field_simp; ring

private lemma darbouxBoundary_hasDerivAt {α q : ℝ} {w : ℝ → ℂ} (hw : DifferentiableAt ℝ w q) :
    HasDerivAt (fun t : ℝ ↦ (α - t ^ 2) * ‖w t‖ ^ 2)
      (-2 * q * ‖w q‖ ^ 2 + 2 * (α - q ^ 2) * (star (w q) * deriv w q).re) q := by
  have hnorm : HasDerivAt (fun t ↦ ‖w t‖ ^ 2) (2 * (star (w q) * deriv w q).re) q := by
    rw [show (fun t ↦ ‖w t‖ ^ 2) = fun t ↦ (w t).re ^ 2 + (w t).im ^ 2 from
      funext fun t ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hw.hasDerivAt).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt q hw.hasDerivAt).pow 2)).congr_deriv
      (by simp [Complex.mul_re]; ring)
  have hpoly : HasDerivAt (fun t : ℝ ↦ α - t ^ 2) (-2 * q) q :=
    ((hasDerivAt_const q α).sub (hasDerivAt_pow 2 q)).congr_deriv (by simp)
  exact (hpoly.mul hnorm).congr_deriv (by ring)

/-- Pointwise 2D radial Darboux factorization identity for `darbouxPotential α`. -/
theorem darboux_factorization_pointwise {α q : ℝ} (hq : 0 < q) {w : ℝ → ℂ}
    (hw : DifferentiableAt ℝ w q) :
    q * (‖deriv w q‖ ^ 2 + darbouxPotential α q * ‖w q‖ ^ 2) =
      q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2 +
        2 * (α + 1) * (q * ‖w q‖ ^ 2) +
        deriv (fun t ↦ (α - t ^ 2) * ‖w t‖ ^ 2) q := by
  rw [(darbouxBoundary_hasDerivAt hw).deriv, darbouxPotential_apply]
  have hsq : ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2 =
      ‖deriv w q‖ ^ 2 - 2 * (α / q - q) * (star (w q) * deriv w q).re +
        (α / q - q) ^ 2 * ‖w q‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]; ring
  rw [hsq]; field_simp [hq.ne']; ring

/-- Finite-energy Sobolev admissibility conditions on `(0, ∞)` for radial HUR states. -/
structure IsAdmissibleHurState (V : ℝ → ℝ) (w : ℝ → ℂ) : Prop where
  diff : ∀ q ∈ Ioi (0 : ℝ), DifferentiableAt ℝ w q
  contDeriv : ContinuousOn (deriv w) (Ioi (0 : ℝ))
  intNorm : IntegrableOn (fun q ↦ q * ‖w q‖ ^ 2) (Ioi 0)
  intDeriv : IntegrableOn (fun q ↦ q * ‖deriv w q‖ ^ 2) (Ioi 0)
  intPot : IntegrableOn (fun q ↦ q * (V q * ‖w q‖ ^ 2)) (Ioi 0)
  normPos : 0 < ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2

private lemma IsAdmissibleHurState.cont {V : ℝ → ℝ} {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState V w) : ContinuousOn w (Ioi (0 : ℝ)) :=
  fun q hq ↦ (hw.diff q hq).continuousAt.continuousWithinAt

private lemma IsAdmissibleHurState.intNum {V : ℝ → ℝ} {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState V w) :
    IntegrableOn (fun q ↦ q * (‖deriv w q‖ ^ 2 + V q * ‖w q‖ ^ 2)) (Ioi 0) :=
  (hw.intDeriv.add hw.intPot).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi

private lemma darbouxBoundary_deriv_integrableOn {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    IntegrableOn (fun q ↦ -2 * q * ‖w q‖ ^ 2 +
      2 * (α - q ^ 2) * (star (w q) * deriv w q).re) (Ioi 0) := by
  have hcont : ContinuousOn (fun q ↦ -2 * q * ‖w q‖ ^ 2 +
      2 * (α - q ^ 2) * (star (w q) * deriv w q).re) (Ioi 0) :=
    ((continuousOn_const.mul continuousOn_id).mul (hw.cont.norm.pow 2)).add
      ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
        (Complex.continuous_re.comp_continuousOn
          ((continuous_star.comp_continuousOn hw.cont).mul hw.contDeriv)))
  refine ((hw.intNorm.const_mul 2).add (hw.intDeriv.add hw.intPot)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
  have hsq : 2 * |α - q ^ 2| * (‖w q‖ * ‖deriv w q‖) ≤
      q * ‖deriv w q‖ ^ 2 + q * (darbouxPotential α q * ‖w q‖ ^ 2) := by
    have h0 := sq_nonneg (q * ‖deriv w q‖ - |α - q ^ 2| * ‖w q‖)
    have hpot : (α - q ^ 2) ^ 2 ≤ α ^ 2 + q ^ 4 := by nlinarith [mul_nonneg hα (sq_nonneg q)]
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at h0
    refine le_of_mul_le_mul_right ?_ hq
    rw [darbouxPotential_apply, show (q * ‖deriv w q‖ ^ 2 + q * ((q ^ 2 + α ^ 2 / q ^ 2) *
      ‖w q‖ ^ 2)) * q = q ^ 2 * ‖deriv w q‖ ^ 2 + (α ^ 2 + q ^ 4) * ‖w q‖ ^ 2 by
        field_simp [hq.ne']; ring]
    nlinarith [sq_nonneg ‖w q‖]
  have h1 : ‖-2 * q * ‖w q‖ ^ 2‖ = 2 * (q * ‖w q‖ ^ 2) := by
    rw [Real.norm_eq_abs, show -2 * q * ‖w q‖ ^ 2 = -(2 * (q * ‖w q‖ ^ 2)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  have h2 : ‖2 * (α - q ^ 2) * (star (w q) * deriv w q).re‖ ≤
      2 * |α - q ^ 2| * (‖w q‖ * ‖deriv w q‖) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])) (by positivity)
  simp only [Pi.add_apply]; exact (norm_add_le _ _).trans (by linarith)

private lemma darbouxBoundary_tendsto_atTop {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    Tendsto (fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2) atTop (𝓝 0) := by
  let a : ℝ := max 1 √α; have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun q hq ↦ darbouxBoundary_hasDerivAt (hw.diff q (Ioi_subset_Ioi ha0.le hq)))
    ((darbouxBoundary_deriv_integrableOn hα hw).mono_set (Ioi_subset_Ioi ha0.le)) ?_
  refine (hw.intPot.mono_set (Ioi_subset_Ioi ha0.le)).mono'
    (((continuousOn_const.sub (continuousOn_id.pow 2)).mul
      ((hw.cont.mono (Ioi_subset_Ioi ha0.le)).norm.pow 2)).aestronglyMeasurable
        measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : a < q)
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hq2a : α < q ^ 2 := (Real.sq_sqrt hα).symm.trans_lt
    (sq_lt_sq' (by linarith [Real.sqrt_nonneg α]) (lt_of_le_of_lt (le_max_right _ _) hq))
  rw [Real.norm_eq_abs, show (α - q ^ 2) * ‖w q‖ ^ 2 = -((q ^ 2 - α) * ‖w q‖ ^ 2) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq2a.le) (sq_nonneg _)),
    darbouxPotential_apply]
  have hq_le : q ^ 2 - α ≤ q * (q ^ 2 + α ^ 2 / q ^ 2) := by
    have : 0 ≤ q * (α ^ 2 / q ^ 2) := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)).trans_eq (by ring)

private lemma not_inv_le_of_integrableOn_Ioi {f : ℝ → ℝ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hf_int : IntegrableOn f (Ioi (0 : ℝ))) (hf_nn : ∀ q ∈ Ioi (0 : ℝ), 0 ≤ f q)
    (hinv : ∀ q ∈ Ioo 0 δ, c / q ≤ f q) : False := by
  let b := δ / 2; let M := ∫ q in Ioi (0 : ℝ), f q; let ε := b * Real.exp (-(M + 1) / c)
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi hf_nn
  have hb : 0 < b := by positivity
  have hε : 0 < ε := by positivity
  have hεb : ε < b := mul_lt_of_lt_one_right hb
    (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))
  have hm1 : ∫ q in ε..b, c * q⁻¹ ≤ ∫ q in ε..b, f q :=
    intervalIntegral.integral_mono_on hεb.le
      ((continuousOn_const.mul (continuousOn_id.inv₀ fun q hq ↦
        ne_of_gt (lt_of_lt_of_le hε (uIcc_of_le hεb.le ▸ hq).1))).intervalIntegrable)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hεb.le).mpr
        (hf_int.mono_set fun _ hq ↦ lt_trans hε hq.1)) fun q hq ↦ by
      rw [← div_eq_mul_inv]; exact hinv q
        ⟨lt_of_lt_of_le hε hq.1, lt_of_le_of_lt hq.2 (half_lt_self hδ)⟩
  have hlog : ∫ q in ε..b, c * q⁻¹ = M + 1 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε hb,
      show b / ε = Real.exp ((M + 1) / c) by
        dsimp [ε]; rw [div_mul_cancel_left₀ hb.ne', ← Real.exp_neg]; ring_nf,
      Real.log_exp]; field_simp [hc.ne']
  have hm2 : ∫ q in ε..b, f q ≤ M := by
    rw [intervalIntegral.integral_of_le hεb.le]
    exact setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
      (Eventually.of_forall fun _ hq ↦ lt_trans hε hq.1)
  linarith

private lemma darbouxBoundary_tendsto_Ioc_sub {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    Tendsto (fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((α - 1 ^ 2) * ‖w 1‖ ^ 2 - ∫ t in Ioc (0 : ℝ) 1,
        (-2 * t * ‖w t‖ ^ 2 + 2 * (α - t ^ 2) * (star (w t) * deriv w t).re))) := by
  let F : ℝ → ℝ := fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2
  let F' : ℝ → ℝ := fun q ↦ -2 * q * ‖w q‖ ^ 2 + 2 * (α - q ^ 2) * (star (w q) * deriv w q).re
  have hF'_int := darbouxBoundary_deriv_integrableOn hα hw
  have hF'_Ioc : IntegrableOn F' (Ioc (0 : ℝ) 1) := hF'_int.mono_set Ioc_subset_Ioi_self
  have hlim_int : Tendsto (fun q : ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, (Ioc q 1).indicator F' t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioc (0 : ℝ) 1, F' t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F' t‖)
      (Eventually.of_forall fun _ ↦ hF'_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hF'_Ioc.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with q (hq : q ∈ Ioo 0 t)
    exact (indicator_of_mem (s := Ioc q 1) ⟨hq.2, ht.2⟩ F').symm
  refine ((tendsto_const_nhds (x := F 1)).sub hlim_int).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  have hftc : ∫ t in q..1, F' t = F 1 - F q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ darbouxBoundary_hasDerivAt (hw.diff t
      (lt_of_lt_of_le hq.1 (uIcc_of_le hq.2.le ▸ ht).1)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.2.le).mpr
      (hF'_int.mono_set fun _ ht ↦ lt_trans hq.1 ht.1))
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_left hq.1.le),
    ← intervalIntegral.integral_of_le hq.2.le, hftc]; ring

private lemma Ioo_subset_of_mem_nhdsGT {s : Set ℝ} (hs : s ∈ 𝓝[>] (0 : ℝ)) :
    ∃ δ > 0, Ioo 0 δ ⊆ s := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
  exact ⟨δ, hδ, fun q hq ↦ hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq.1]; exact hq.2, hq.1⟩⟩

private lemma darbouxBoundary_tendsto_zero {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    Tendsto (fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2
  let L : ℝ := F 1 - ∫ t in Ioc (0 : ℝ) 1,
    (-2 * t * ‖w t‖ ^ 2 + 2 * (α - t ^ 2) * (star (w t) * deriv w t).re)
  have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 L) := darbouxBoundary_tendsto_Ioc_sub hα hw
  suffices hL0 : L = 0 from hL0 ▸ hF_lim
  by_contra hLne; rcases hα.eq_or_lt with rfl | hα_pos
  · have hL_lt : L < 0 := lt_of_le_of_ne (le_of_tendsto hF_lim (by
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      dsimp [F]; nlinarith [sq_nonneg q, sq_nonneg ‖w q‖])) hLne
    obtain ⟨δ, hδ_pos, hδ⟩ := Ioo_subset_of_mem_nhdsGT ((tendsto_order.1 hF_lim).2 (L / 2)
      (by linarith))
    refine not_inv_le_of_integrableOn_Ioi (c := -L / 2) (δ := δ) (by linarith) hδ_pos
      hw.intNorm (fun q (hq : 0 < q) ↦ mul_nonneg hq.le (sq_nonneg _)) fun q hq ↦ ?_
    have hFq : F q < L / 2 := hδ hq; rw [div_le_iff₀ hq.1]; dsimp [F] at hFq; linarith
  · have hIoo : Ioo 0 (√α) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hα_pos)
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto hF_lim (by
      filter_upwards [hIoo] with q hq
      have hq2 : q ^ 2 < α := (sq_lt_sq' (by linarith [hq.1, Real.sqrt_nonneg α]) hq.2).trans_eq
        (Real.sq_sqrt hα)
      dsimp [F]; exact mul_nonneg (sub_nonneg.mpr hq2.le) (sq_nonneg _))) (Ne.symm hLne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Ioo_subset_of_mem_nhdsGT
      (((tendsto_order.1 hF_lim).1 (L / 2) (by linarith)).and hIoo)
    refine not_inv_le_of_integrableOn_Ioi (c := α * (L / 2)) (δ := δ) (by positivity) hδ_pos
      hw.intPot (fun q (hq : 0 < q) ↦ by rw [darbouxPotential_apply]; positivity) fun q hq ↦ ?_
    have hhw : α * (L / 2) ≤ α * (α * ‖w q‖ ^ 2) := mul_le_mul_of_nonneg_left ((hδ hq).1.le.trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg q]) (sq_nonneg _))) hα
    rw [div_le_iff₀ hq.1, darbouxPotential_apply]
    nlinarith [pow_nonneg hq.1.le 4, sq_nonneg ‖w q‖,
      show q * ((q ^ 2 + α ^ 2 / q ^ 2) * ‖w q‖ ^ 2) * q =
        q ^ 4 * ‖w q‖ ^ 2 + α ^ 2 * ‖w q‖ ^ 2 by field_simp [hq.1.ne']]

private lemma integral_darbouxBoundary_deriv_eq_zero {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    ∫ q in Ioi (0 : ℝ),
      (-2 * q * ‖w q‖ ^ 2 + 2 * (α - q ^ 2) * (star (w q) * deriv w q).re) = 0 := by
  let F : ℝ → ℝ := fun q ↦ (α - q ^ 2) * ‖w q‖ ^ 2
  let F' : ℝ → ℝ := fun q ↦ -2 * q * ‖w q‖ ^ 2 + 2 * (α - q ^ 2) * (star (w q) * deriv w q).re
  have hF'_int := darbouxBoundary_deriv_integrableOn hα hw
  have hIoc : ∫ t in Ioc (0 : ℝ) 1, F' t = F 1 := by
    linarith [tendsto_nhds_unique (darbouxBoundary_tendsto_Ioc_sub hα hw)
      (darbouxBoundary_tendsto_zero hα hw)]
  have hIoi1 : ∫ t in Ioi (1 : ℝ), F' t = -F 1 := by
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto
      (darbouxBoundary_hasDerivAt (hw.diff 1 zero_lt_one)).continuousAt.continuousWithinAt
      (fun q hq ↦ darbouxBoundary_hasDerivAt (hw.diff q (lt_trans zero_lt_one hq)))
      (hF'_int.mono_set (Ioi_subset_Ioi zero_le_one)) (darbouxBoundary_tendsto_atTop hα hw)]
  change ∫ q in Ioi (0 : ℝ), F' q = 0
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hF'_int.mono_set Ioc_subset_Ioi_self) (hF'_int.mono_set (Ioi_subset_Ioi zero_le_one)),
    hIoc, hIoi1]; ring

private lemma darbouxGroundState_norm_sq {α q : ℝ} (hq : 0 < q) :
    ‖darbouxGroundState α q‖ ^ 2 = q ^ (2 * α) * Real.exp (-1 * q ^ 2) := by
  have hnn : 0 ≤ q ^ α * Real.exp (-(q ^ 2) / 2) :=
    mul_nonneg (Real.rpow_nonneg hq.le α) (Real.exp_pos _).le
  rw [darbouxGroundState_apply, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow,
    ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(q ^ 2) / 2) = -1 * q ^ 2 by ring,
    ← Real.rpow_natCast (q ^ α) 2, ← Real.rpow_mul hq.le, Nat.cast_ofNat, mul_comm α 2]

private lemma continuousOn_darbouxGroundState (α : ℝ) :
    ContinuousOn (darbouxGroundState α) (Ioi (0 : ℝ)) := by
  simp_rw [darbouxGroundState_def]
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_id.rpow_const fun _ (hq : 0 < _) ↦ Or.inl hq.ne').mul
      (Real.continuous_exp.comp
        ((continuous_neg.comp (continuous_pow 2)).div_const 2)).continuousOn)

private lemma darbouxGroundState_intNorm {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun q ↦ q * ‖darbouxGroundState α q‖ ^ 2) (Ioi (0 : ℝ)) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos
    (by linarith : (-1 : ℝ) < 2 * α + 1)).congr_fun (fun q (hq : 0 < q) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [darbouxGroundState_norm_sq hq, Real.rpow_add hq, Real.rpow_one]; ring

private lemma darbouxGroundState_intPot {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun q ↦ q * (darbouxPotential α q * ‖darbouxGroundState α q‖ ^ 2))
      (Ioi (0 : ℝ)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 3)).congr_fun
        (fun q (hq : 0 < q) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [darbouxPotential_apply, darbouxGroundState_norm_sq hq,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp; ring
  · have h1 := integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by linarith : (-1 : ℝ) < 2 * α + 3)
    have h2 := (integrableOn_rpow_mul_exp_neg_mul_sq one_pos
      (by linarith : (-1 : ℝ) < 2 * α - 1)).mul_const (α ^ 2)
    refine (h1.add h2).congr_fun (fun q (hq : 0 < q) ↦ ?_) measurableSet_Ioi
    rw [darbouxPotential_apply, darbouxGroundState_norm_sq hq]; simp only [Pi.add_apply]
    rw [rpow_sub_one_pos hq, Real.rpow_add hq, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; field_simp [hq.ne']

/-- Admissibility of the Darboux ground state `darbouxGroundState α` for `0 ≤ α`. -/
theorem darbouxGroundState_admissible {α : ℝ} (hα : 0 ≤ α) :
    IsAdmissibleHurState (darbouxPotential α) (darbouxGroundState α) where
  diff q hq := (hasDerivAt_darbouxGroundState hq).differentiableAt
  contDeriv :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div continuousOn_id
        fun _ (hq : 0 < _) ↦ hq.ne').sub continuousOn_id)).mul
      (continuousOn_darbouxGroundState α)).congr fun _ hq ↦ deriv_darbouxGroundState hq
  intNorm := darbouxGroundState_intNorm hα
  intDeriv := by
    refine ((darbouxGroundState_intPot hα).sub
      ((darbouxGroundState_intNorm hα).const_mul (2 * α))).congr_fun
      (fun q (hq : 0 < q) ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [deriv_darbouxGroundState hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, darbouxPotential_apply]; field_simp [hq.ne']; ring
  intPot := darbouxGroundState_intPot hα
  normPos := by
    have hc : ContinuousOn (darbouxGroundState α) (Icc (1 : ℝ) 2) :=
      (continuousOn_darbouxGroundState α).mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    have hpos : 0 < ∫ q in (1 : ℝ)..2, q * ‖darbouxGroundState α q‖ ^ 2 := by
      refine intervalIntegral.integral_pos (by norm_num) (continuousOn_id.mul (hc.norm.pow 2))
        (fun _ hx ↦ mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
        ⟨(3 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [darbouxGroundState_norm_sq (by norm_num : (0 : ℝ) < 3 / 2)]; positivity
    rw [intervalIntegral.integral_of_le (by norm_num)] at hpos
    exact lt_of_lt_of_le hpos (setIntegral_mono_set (darbouxGroundState_intNorm hα)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun q (hq : 0 < q) ↦ by positivity)
      (Eventually.of_forall fun _ hq ↦ lt_trans zero_lt_one hq.1))

private lemma hurRayleigh_darbouxPotential_eq {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    hurRayleigh (darbouxPotential α) w = α + 1 + (1 / 2 : ℝ) *
      (∫ q in Ioi (0 : ℝ), q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2) /
      (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2) := by
  let F' : ℝ → ℝ := fun q ↦ -2 * q * ‖w q‖ ^ 2 + 2 * (α - q ^ 2) * (star (w q) * deriv w q).re
  have hF'_int := darbouxBoundary_deriv_integrableOn hα hw
  have hlin_int := hw.intNorm.const_mul (2 * (α + 1))
  have hsq_eq : Set.EqOn
      (fun q ↦ q * (‖deriv w q‖ ^ 2 + darbouxPotential α q * ‖w q‖ ^ 2) -
        2 * (α + 1) * (q * ‖w q‖ ^ 2) - F' q)
      (fun q ↦ q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2) (Ioi (0 : ℝ)) := by
    intro q (hq : 0 < q)
    have hpt := darboux_factorization_pointwise (α := α) hq (hw.diff q hq)
    rw [(darbouxBoundary_hasDerivAt (hw.diff q hq)).deriv] at hpt; dsimp only [F']; linarith
  have hsq_int : IntegrableOn
      (fun q ↦ q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2) (Ioi (0 : ℝ)) :=
    ((hw.intNum.sub hlin_int).sub hF'_int).congr_fun hsq_eq measurableSet_Ioi
  have hcongr : ∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + darbouxPotential α q * ‖w q‖ ^ 2) =
      ∫ q in Ioi (0 : ℝ), ((q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2 +
        2 * (α + 1) * (q * ‖w q‖ ^ 2)) + F' q) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hq ↦ by
      have hq' := hsq_eq hq; dsimp only [F'] at hq' ⊢; linarith
  have h12 : IntegrableOn (fun q ↦ q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2 +
      2 * (α + 1) * (q * ‖w q‖ ^ 2)) (Ioi 0) :=
    (hsq_int.add hlin_int).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  rw [hurRayleigh_apply, hcongr, integral_add h12 hF'_int,
    integral_darbouxBoundary_deriv_eq_zero hα hw, add_zero, integral_add hsq_int hlin_int,
    integral_const_mul]
  have hN : (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2) ≠ 0 := hw.normPos.ne'; field_simp; ring

/-- Lower bound `α + 1 ≤ hurRayleigh (darbouxPotential α) w` for every admissible state `w`. -/
theorem hurRayleigh_darbouxPotential_ge {α : ℝ} (hα : 0 ≤ α) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (darbouxPotential α) w) :
    α + 1 ≤ hurRayleigh (darbouxPotential α) w := by
  rw [hurRayleigh_darbouxPotential_eq hα hw]
  have hsq_nn : 0 ≤ ∫ q in Ioi (0 : ℝ), q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun q (hq : 0 < q) ↦ mul_nonneg hq.le (sq_nonneg _)
  have hden_nn : 0 ≤ ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2 := hw.normPos.le
  linarith [show 0 ≤ (1 / 2 : ℝ) *
    (∫ q in Ioi (0 : ℝ), q * ‖deriv w q - ((α / q - q : ℝ) : ℂ) * w q‖ ^ 2) /
    (∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2) by positivity]

/-- Exact Rayleigh eigenvalue `α + 1` achieved by `darbouxGroundState α`. -/
theorem hurRayleigh_darbouxGroundState_eq {α : ℝ} (hα : 0 ≤ α) :
    hurRayleigh (darbouxPotential α) (darbouxGroundState α) = α + 1 := by
  rw [hurRayleigh_darbouxPotential_eq hα (darbouxGroundState_admissible hα)]
  have hzero : ∫ q in Ioi (0 : ℝ), q * ‖deriv (darbouxGroundState α) q -
      ((α / q - q : ℝ) : ℂ) * darbouxGroundState α q‖ ^ 2 = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ by
      rw [deriv_darbouxGroundState hq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]]; simp
  rw [hzero]; simp

/-- Exact infimum of `hurRayleigh (darbouxPotential α)` over admissible radial states. -/
theorem sInf_hurRayleigh_darbouxPotential_eq {α : ℝ} (hα : 0 ≤ α) :
    sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential α) w ∧
      hurRayleigh (darbouxPotential α) w = γ } = α + 1 := by
  have hmem : α + 1 ∈ { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential α) w ∧
      hurRayleigh (darbouxPotential α) w = γ } :=
    ⟨darbouxGroundState α, darbouxGroundState_admissible hα, hurRayleigh_darbouxGroundState_eq hα⟩
  have hbdd : ∀ γ ∈ { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential α) w ∧
      hurRayleigh (darbouxPotential α) w = γ }, α + 1 ≤ γ :=
    fun _ ⟨_, hw, h⟩ ↦ h ▸ hurRayleigh_darbouxPotential_ge hα hw
  have hne : { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential α) w ∧
      hurRayleigh (darbouxPotential α) w = γ }.Nonempty := ⟨α + 1, hmem⟩
  have hBdd : BddBelow { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential α) w ∧
      hurRayleigh (darbouxPotential α) w = γ } := ⟨α + 1, hbdd⟩
  exact le_antisymm (csInf_le hBdd hmem) (le_csInf hne hbdd)

/-! ## Part 2: `d → 0` and `d → ∞` Asymptotic Limits (`EPL_clean.tex:333-350`) -/

/-- Non-relativistic limit `d → 0` for the printed potential `paperHurPotentialTwo`. -/
theorem paperHurPotentialTwo_tendsto_zero_d (lam : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ paperHurPotentialTwo d lam q) (𝓝 0) (𝓝 (darbouxPotential 0 q)) := by
  have h1 : Continuous fun d : ℝ ↦ 1 + q ^ 2 * d ^ 2 :=
    continuous_const.add (continuous_const.mul (continuous_pow 2))
  have h2 : Continuous fun d : ℝ ↦ q ^ 2 * d ^ 2 + 1 :=
    (continuous_const.mul (continuous_pow 2)).add continuous_const
  have hs := h2.sqrt
  have ht1 : Continuous fun d : ℝ ↦ -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2 :=
    (continuous_const.mul (continuous_pow 4)).div ((continuous_pow 2).comp h1) fun _ ↦ by positivity
  have ht2 : Continuous fun d : ℝ ↦ lam * d ^ 2 * (1 / (q ^ 2 * d ^ 2 + 1) + 2 * lam + 1) :=
    (continuous_const.mul (continuous_pow 2)).mul
      (((continuous_const.div h2 fun _ ↦ by positivity).add continuous_const).add continuous_const)
  have ht3 : Continuous fun d : ℝ ↦ 4 * (lam - 1) * (√(q ^ 2 * d ^ 2 + 1) - 1) *
      (lam * √(q ^ 2 * d ^ 2 + 1) + 1) / (q ^ 2 * √(q ^ 2 * d ^ 2 + 1)) :=
    ((continuous_const.mul (hs.sub continuous_const)).mul
      ((continuous_const.mul hs).add continuous_const)).div (continuous_const.mul hs)
      fun _ ↦ mul_ne_zero (pow_ne_zero 2 hq) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont : Continuous fun d : ℝ ↦ paperHurPotentialTwo d lam q := by
    simp only [paperHurPotentialTwo_def]; exact ((ht1.add ht2).sub ht3).add continuous_const
  simpa [paperHurPotentialTwo_apply, darbouxPotential_apply] using
    hcont.continuousAt.tendsto (x := (0 : ℝ))

/-- Non-relativistic limit `d → 0` for the repaired potential `trueHurPotentialTwo`. -/
theorem trueHurPotentialTwo_tendsto_zero_d (lam q : ℝ) :
    Tendsto (fun d ↦ trueHurPotentialTwo d lam q) (𝓝 0) (𝓝 (darbouxPotential 0 q)) := by
  have htp : Continuous (fun d : ℝ ↦ truePotentialRP lam 1 (d * q)) := by
    simp only [truePotentialRP_def, energy2D_def]
    refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun d ↦ by
      have := Real.sqrt_pos.mpr (by positivity : 0 < 1 ^ 2 + (d * q) ^ 2 + 0 ^ 2); positivity)
      (Continuous.div (by fun_prop) (by fun_prop) fun d ↦ by
        have := Real.sqrt_pos.mpr (by positivity : 0 < 1 ^ 2 + (d * q) ^ 2 + 0 ^ 2); positivity)
  have hcont : Continuous (fun d : ℝ ↦ trueHurPotentialTwo d lam q) := by
    simp only [trueHurPotentialTwo_def]; exact continuous_const.add ((continuous_pow 2).mul htp)
  simpa [trueHurPotentialTwo_apply, darbouxPotential_apply] using
    hcont.continuousAt.tendsto (x := (0 : ℝ))

/-- Non-relativistic `d = 0` harmonic-oscillator ODE (`EPL_clean.tex:335`) for
`darbouxGroundState 0`. -/
theorem hurLimitZero_ode {q : ℝ} (hq : 0 < q) :
    (1 / 2 : ℂ) * (radLaplacianOp (darbouxGroundState 0) q +
      (q ^ 2 : ℂ) * darbouxGroundState 0 q) = (1 : ℂ) * darbouxGroundState 0 q := by
  simpa [darbouxPotential_apply] using darbouxGroundState_ode (α := 0) hq

/-- Non-relativistic `d = 0` ground-state Rayleigh eigenvalue `γ₀ = 1` (`EPL_clean.tex:340`). -/
theorem hurLimitZero_groundState_rayleigh :
    hurRayleigh (darbouxPotential 0) (darbouxGroundState 0) = 1 := by
  simpa using hurRayleigh_darbouxGroundState_eq (α := 0) le_rfl

/-- Non-relativistic `d = 0` variational infimum `sInf = 1`. -/
theorem hurLimitZero_sInf :
    sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential 0) w ∧
      hurRayleigh (darbouxPotential 0) w = γ } = 1 := by
  simpa using sInf_hurRayleigh_darbouxPotential_eq (α := 0) le_rfl

/-- Ultrarelativistic limit `d → ∞` at `λ = 0` for the printed potential `paperHurPotentialTwo`. -/
theorem paperHurPotentialTwo_tendsto_infty_d_zero {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ paperHurPotentialTwo d 0 q) atTop (𝓝 (darbouxPotential √3 q)) := by
  have hpoly : Tendsto (fun d : ℝ ↦ q ^ 2 * d ^ 2 + 1) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
      (sq_pos_iff.mpr hq)).atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun d : ℝ ↦ √(q ^ 2 * d ^ 2 + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ (tendsto_atTop_atTop.mp hpoly (max b 0 ^ 2)).imp
      fun _ hd a ha ↦ le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le (hd a ha))
  have ht1 : Tendsto (fun d : ℝ ↦ -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2)
      atTop (𝓝 (-1 / q ^ 2)) := by
    have hden : Tendsto (fun d : ℝ ↦ q ^ 4 + 2 * q ^ 2 * (d ^ 2)⁻¹ + (d ^ 4)⁻¹)
        atTop (𝓝 (q ^ 4)) := by
      simpa using ((tendsto_const_nhds (x := q ^ 4)).add ((tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (2 * q ^ 2))).add
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0)))
    have hdiv : Tendsto (fun d : ℝ ↦ -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2)
        atTop (𝓝 (-q ^ 2 / q ^ 4)) := by
      refine ((tendsto_const_nhds (x := -q ^ 2)).div hden (pow_ne_zero 4 hq)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      have hd0 : d ≠ 0 := hd.ne'; dsimp only [Pi.div_apply]; field_simp; ring
    convert hdiv using 2; field_simp
  have ht3 : Tendsto (fun d : ℝ ↦ 4 * (√(q ^ 2 * d ^ 2 + 1) - 1) /
      (q ^ 2 * √(q ^ 2 * d ^ 2 + 1))) atTop (𝓝 (4 / q ^ 2)) := by
    refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hsqrt)).const_mul (4 / q ^ 2) :
      Tendsto (fun d : ℝ ↦ 4 / q ^ 2 * (1 - (√(q ^ 2 * d ^ 2 + 1))⁻¹))
        atTop (𝓝 (4 / q ^ 2))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _hd
    have hs0 : √(q ^ 2 * d ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; field_simp [hs0]
  have heq : (fun d : ℝ ↦ paperHurPotentialTwo d 0 q) = fun d ↦
      -q ^ 2 * d ^ 4 / (1 + q ^ 2 * d ^ 2) ^ 2 +
        4 * (√(q ^ 2 * d ^ 2 + 1) - 1) / (q ^ 2 * √(q ^ 2 * d ^ 2 + 1)) + q ^ 2 := by
    ext d; rw [paperHurPotentialTwo_apply]; ring
  rw [heq]; convert (ht1.add ht3).add (tendsto_const_nhds (x := q ^ 2)) using 2
  rw [darbouxPotential_apply, Real.sq_sqrt (by norm_num)]; field_simp; ring

/-- Ultrarelativistic `d = ∞, λ = 0` ODE (`EPL_clean.tex:345`) for `darbouxGroundState √3`. -/
theorem hurLimitInfty_ode {q : ℝ} (hq : 0 < q) :
    (1 / 2 : ℂ) * (radLaplacianOp (darbouxGroundState √3) q +
      ((q ^ 2 + 3 / q ^ 2 : ℝ) : ℂ) * darbouxGroundState √3 q) =
      ((1 + √3 : ℝ) : ℂ) * darbouxGroundState √3 q := by
  have h := darbouxGroundState_ode (α := √3) hq
  rw [darbouxPotential_apply, Real.sq_sqrt (by norm_num)] at h; simpa [add_comm] using h

/-- Ultrarelativistic `d = ∞, λ = 0` ground-state Rayleigh eigenvalue `1 + √3`
(`EPL_clean.tex:350`). -/
theorem hurLimitInfty_groundState_eigenvalue :
    hurRayleigh (darbouxPotential √3) (darbouxGroundState √3) = 1 + √3 := by
  simpa [add_comm] using hurRayleigh_darbouxGroundState_eq (α := √3) (Real.sqrt_nonneg 3)

/-- Ultrarelativistic `d = ∞, λ = 0` variational infimum `sInf = 1 + √3`. -/
theorem hurLimitInfty_sInf :
    sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential √3) w ∧
      hurRayleigh (darbouxPotential √3) w = γ } = 1 + √3 := by
  simpa [add_comm] using sInf_hurRayleigh_darbouxPotential_eq (α := √3) (Real.sqrt_nonneg 3)

/-- Rigorous Table 1 numerical enclosure `(2.732 : ℝ) < 1 + √3 < 2.7321`. -/
theorem hurLimitInfty_table1_bounds : (2.732 : ℝ) < 1 + √3 ∧ 1 + √3 < 2.7321 :=
  ⟨by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1.732 : ℝ) ^ 2 < 3)],
   by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < 1.7321 ^ 2)]⟩

/-- Ultrarelativistic limit `d → ∞` at `λ = 0` for the repaired potential `trueHurPotentialTwo`. -/
theorem trueHurPotentialTwo_tendsto_infty_d_zero {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ trueHurPotentialTwo d 0 q) atTop (𝓝 (darbouxPotential √(3 / 2) q)) := by
  have hev : (fun d ↦ q ^ 2 + (1 / 2 : ℝ) * (paperHurPotentialTwo d 0 q - q ^ 2)) =ᶠ[atTop]
      fun d ↦ trueHurPotentialTwo d 0 q := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with d hd
    linarith [paperHurPotentialTwo_sub_q_sq_eq_two_mul (d := d) (lam := 0) hd hq]
  have hlim := (tendsto_const_nhds (x := q ^ 2)).add
    (((paperHurPotentialTwo_tendsto_infty_d_zero hq).sub (tendsto_const_nhds (x := q ^ 2))
      ).const_mul (1 / 2))
  refine (hlim.congr' hev).trans_eq ?_
  congr 1
  rw [darbouxPotential_apply, darbouxPotential_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]; ring

/-- Repaired ultrarelativistic `d = ∞, λ = 0` variational infimum `sInf = 1 + √(3 / 2)`. -/
theorem trueHurLimitInfty_sInf :
    sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (darbouxPotential √(3 / 2)) w ∧
      hurRayleigh (darbouxPotential √(3 / 2)) w = γ } = 1 + √(3 / 2) := by
  simpa [add_comm] using sInf_hurRayleigh_darbouxPotential_eq (α := √(3 / 2)) (Real.sqrt_nonneg _)

/-- Divergence of `trueHurPotentialTwo d lam q` as `d → ∞` for `λ > 0`. -/
theorem trueHurPotentialTwo_tendsto_atTop_of_pos {lam q : ℝ} (hlam : 0 < lam) (_hq : q ≠ 0) :
    Tendsto (fun d ↦ trueHurPotentialTwo d lam q) atTop atTop := by
  refine tendsto_atTop_mono (fun d ↦ ?_) ((tendsto_const_nhds (x := q ^ 2)).add_atTop
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity : 0 < lam / 2)))
  rw [trueHurPotentialTwo_apply]
  have hge := truePotentialRP_ge hlam.le zero_lt_one (d * q)
  rw [show lam / (2 * (1 : ℝ) ^ 2) = lam / 2 by ring] at hge
  linarith [mul_le_mul_of_nonneg_left hge (sq_nonneg d)]

/-- Divergence of `paperHurPotentialTwo d lam q` as `d → ∞` for `λ > 0`. -/
theorem paperHurPotentialTwo_tendsto_atTop_of_pos {lam q : ℝ} (hlam : 0 < lam) (hq : q ≠ 0) :
    Tendsto (fun d ↦ paperHurPotentialTwo d lam q) atTop atTop := by
  refine (((trueHurPotentialTwo_tendsto_atTop_of_pos hlam hq).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).atTop_add (tendsto_const_nhds (x := -(q ^ 2)))).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with d hd
  linarith [paperHurPotentialTwo_sub_q_sq_eq_two_mul (d := d) (lam := lam) hd hq]

/-! ## Part 3: Closed-Form `λ = 1`, `λ = 0` Bounds, and Table 1 Eigenvalue Bounds -/

/-- Closed-form algebraic simplification of `paperHurPotentialTwo d 1 q` at `λ = 1`. -/
theorem paperHurPotentialTwo_lam_one (d q : ℝ) :
    paperHurPotentialTwo d 1 q = q ^ 2 + 3 * d ^ 2 + d ^ 2 / (1 + q ^ 2 * d ^ 2) ^ 2 := by
  rw [paperHurPotentialTwo_apply]
  have h1 : 1 + q ^ 2 * d ^ 2 ≠ 0 := by positivity
  have h2 : q ^ 2 * d ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Uniform sandwich bounds `q² ≤ paperHurPotentialTwo d 0 q ≤ q² + 3 / q²` at `λ = 0`. -/
theorem paperHurPotentialTwo_lam_zero_bounds (d : ℝ) {q : ℝ} (hq : q ≠ 0) :
    q ^ 2 ≤ paperHurPotentialTwo d 0 q ∧ paperHurPotentialTwo d 0 q ≤ darbouxPotential √3 q := by
  constructor
  · by_cases hd : d = 0
    · subst hd; simp [paperHurPotentialTwo_apply]
    · have h2 := paperHurPotentialTwo_sub_q_sq_eq_two_mul (d := d) (lam := 0) hd hq
      rw [trueHurPotentialTwo_apply] at h2
      nlinarith [sq_nonneg d, truePotentialRP_nonneg (lam := 0) le_rfl zero_lt_one (d * q)]
  · rw [← sub_nonneg, darbouxPotential_apply, Real.sq_sqrt (by norm_num),
      paperHurPotentialTwo_apply]
    set s : ℝ := √(q ^ 2 * d ^ 2 + 1)
    have hs1 : 1 ≤ s := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by
      linarith [sq_nonneg (q * d)]))
    have hs0 : s ≠ 0 := (by linarith : 0 < s).ne'
    have hs2 : s ^ 2 = q ^ 2 * d ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hqd4 : -q ^ 2 * d ^ 4 = -((s ^ 2 - 1) ^ 2) / q ^ 2 := by
      calc -q ^ 2 * d ^ 4 = -((q ^ 2 * d ^ 2) ^ 2) / q ^ 2 := by field_simp
        _ = -((s ^ 2 - 1) ^ 2) / q ^ 2 := by rw [show q ^ 2 * d ^ 2 = s ^ 2 - 1 by linarith]
    rw [show 1 + q ^ 2 * d ^ 2 = s ^ 2 by linarith, show q ^ 2 * d ^ 2 + 1 = s ^ 2 by linarith,
      hqd4]
    have hid : q ^ 2 + 3 / q ^ 2 - (-((s ^ 2 - 1) ^ 2) / q ^ 2 / (s ^ 2) ^ 2 +
        0 * d ^ 2 * (1 / s ^ 2 + 2 * 0 + 1) -
        4 * (0 - 1) * (s - 1) * (0 * s + 1) / (q ^ 2 * s) + q ^ 2) =
        (2 * s ^ 2 * (2 * s - 1) + 1) / (q ^ 2 * s ^ 4) := by field_simp; ring
    rw [hid]; have hnum : 0 ≤ 2 * s ^ 2 * (2 * s - 1) + 1 := by nlinarith
    positivity

private lemma continuousOn_paperHurPotentialTwo (d lam : ℝ) :
    ContinuousOn (paperHurPotentialTwo d lam) (Ioi (0 : ℝ)) := by
  intro q (hq : 0 < q); simp only [paperHurPotentialTwo_def]
  have h1 : ContinuousAt (fun t : ℝ ↦ (1 + t ^ 2 * d ^ 2) ^ 2) q :=
    (continuous_pow 2).continuousAt.comp
      (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
  have h2 : ContinuousAt (fun t : ℝ ↦ t ^ 2 * d ^ 2 + 1) q :=
    ((continuousAt_id.pow 2).mul continuousAt_const).add continuousAt_const
  have hs := h2.sqrt
  exact ((((continuousAt_id.pow 2).neg.mul continuousAt_const).div h1 (by positivity)).add
    (continuousAt_const.mul
      (((continuousAt_const.div h2 (by positivity)).add continuousAt_const).add
        continuousAt_const)) |>.sub
    (((continuousAt_const.mul (hs.sub continuousAt_const)).mul
      ((continuousAt_const.mul hs).add continuousAt_const)).div ((continuousAt_id.pow 2).mul hs)
      (mul_ne_zero (pow_ne_zero 2 hq.ne') (Real.sqrt_pos.mpr (by positivity)).ne'))).add
    (continuousAt_id.pow 2) |>.continuousWithinAt

private lemma continuousOn_darbouxPotential (α : ℝ) :
    ContinuousOn (darbouxPotential α) (Ioi (0 : ℝ)) := fun q (hq : 0 < q) ↦ by
  simp only [darbouxPotential_def]
  exact ((continuousAt_id.pow 2).add
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hq.ne'))).continuousWithinAt

private lemma isAdmissibleHurState_of_le {V₁ V₂ : ℝ → ℝ} {c : ℝ} {w : ℝ → ℂ}
    (hV₁_cont : ContinuousOn V₁ (Ioi (0 : ℝ))) (hV₁_nn : ∀ q ∈ Ioi (0 : ℝ), 0 ≤ V₁ q)
    (hV_le : ∀ q ∈ Ioi (0 : ℝ), V₁ q ≤ V₂ q + c) (hw : IsAdmissibleHurState V₂ w) :
    IsAdmissibleHurState V₁ w := by
  have h2c : IntegrableOn (fun q ↦ q * ((V₂ q + c) * ‖w q‖ ^ 2)) (Ioi (0 : ℝ)) :=
    (hw.intPot.add (hw.intNorm.const_mul c)).congr_fun
      (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have h1 : IntegrableOn (fun q ↦ q * (V₁ q * ‖w q‖ ^ 2)) (Ioi (0 : ℝ)) := by
    refine h2c.mono' ((continuousOn_id.mul (hV₁_cont.mul
      (hw.cont.norm.pow 2))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
    rw [Real.norm_of_nonneg (mul_nonneg hq.le (mul_nonneg (hV₁_nn q hq) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hV_le q hq) (sq_nonneg _)) hq.le
  exact ⟨hw.diff, hw.contDeriv, hw.intNorm, hw.intDeriv, h1, hw.normPos⟩

private lemma hurRayleigh_le_add_of_le {V₁ V₂ : ℝ → ℝ} {c : ℝ} {w : ℝ → ℂ}
    (hw₁ : IsAdmissibleHurState V₁ w) (hw₂ : IsAdmissibleHurState V₂ w)
    (hV_le : ∀ q ∈ Ioi (0 : ℝ), V₁ q ≤ V₂ q + c) :
    hurRayleigh V₁ w ≤ hurRayleigh V₂ w + c / 2 := by
  have h2c : IntegrableOn (fun q ↦ q * ((V₂ q + c) * ‖w q‖ ^ 2)) (Ioi (0 : ℝ)) :=
    (hw₂.intPot.add (hw₂.intNorm.const_mul c)).congr_fun
      (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hnum2c : IntegrableOn (fun q ↦ q * (‖deriv w q‖ ^ 2 + (V₂ q + c) * ‖w q‖ ^ 2)) (Ioi 0) :=
    (hw₂.intDeriv.add h2c).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have hmono : ∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V₁ q * ‖w q‖ ^ 2) ≤
      (∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V₂ q * ‖w q‖ ^ 2)) +
        c * ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2 := by
    have h1 := setIntegral_mono_on hw₁.intNum hnum2c measurableSet_Ioi fun q (hq : 0 < q) ↦ by
      gcongr; exact hV_le q hq
    have hadd : ∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + (V₂ q + c) * ‖w q‖ ^ 2) =
        (∫ q in Ioi (0 : ℝ), q * (‖deriv w q‖ ^ 2 + V₂ q * ‖w q‖ ^ 2)) +
          c * ∫ q in Ioi (0 : ℝ), q * ‖w q‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_add hw₂.intNum (hw₂.intNorm.const_mul c)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    linarith
  have hden := hw₂.normPos; rw [hurRayleigh_apply, hurRayleigh_apply]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1 / 2)) hden.le).trans_eq ?_
  field_simp [hden.ne']

private lemma hurRayleigh_paperHurPotentialTwo_ge_of_rp {d lam c : ℝ} (hc : 0 ≤ c)
    (hrp : ∀ r, c ≤ truePotentialRP lam 1 r) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (paperHurPotentialTwo d lam) w) :
    1 + c * d ^ 2 ≤ hurRayleigh (paperHurPotentialTwo d lam) w := by
  have hge_pot : ∀ q ∈ Ioi (0 : ℝ),
      darbouxPotential 0 q + 2 * c * d ^ 2 ≤ paperHurPotentialTwo d lam q := fun q (hq : 0 < q) ↦ by
    rw [darbouxPotential_apply, zero_pow two_ne_zero, zero_div, add_zero]
    by_cases hd : d = 0
    · subst hd; simp [paperHurPotentialTwo_apply]
    · have h2 := paperHurPotentialTwo_sub_q_sq_eq_two_mul (d := d) (lam := lam) hd hq.ne'
      rw [trueHurPotentialTwo_apply] at h2; nlinarith [sq_nonneg d, hrp (d * q)]
  have hw0 := isAdmissibleHurState_of_le (c := 0) (continuousOn_darbouxPotential 0)
    (fun q _ ↦ by rw [darbouxPotential_apply]; positivity)
    (fun q hq ↦ by linarith [hge_pot q hq, show 0 ≤ 2 * c * d ^ 2 by positivity]) hw
  have hle := hurRayleigh_le_add_of_le hw0 hw (c := -(2 * c * d ^ 2)) fun q hq ↦ by
    linarith [hge_pot q hq]
  linarith [hurRayleigh_darbouxPotential_ge le_rfl hw0]

/-- Uniform Rayleigh lower bound `1 + λ d² / 2 ≤ hurRayleigh (paperHurPotentialTwo d lam) w`
for `0 ≤ λ`. -/
theorem hurRayleigh_paperHurPotentialTwo_ge_one {d lam : ℝ} (hlam : 0 ≤ lam) {w : ℝ → ℂ}
    (hw : IsAdmissibleHurState (paperHurPotentialTwo d lam) w) :
    1 + lam * d ^ 2 / 2 ≤ hurRayleigh (paperHurPotentialTwo d lam) w := by
  have h := hurRayleigh_paperHurPotentialTwo_ge_of_rp (d := d) (lam := lam) (c := lam / 2)
    (by positivity) (fun r ↦ by simpa using truePotentialRP_ge hlam zero_lt_one r) hw
  linarith

/-- Sharp uniform Rayleigh lower bound `1 + λ (1 + 2 λ) d² / 2 ≤ hurRayleigh` for `0 ≤ λ ≤ 1`. -/
theorem hurRayleigh_paperHurPotentialTwo_ge_sharp {d lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {w : ℝ → ℂ} (hw : IsAdmissibleHurState (paperHurPotentialTwo d lam) w) :
    1 + lam * (1 + 2 * lam) * d ^ 2 / 2 ≤ hurRayleigh (paperHurPotentialTwo d lam) w := by
  have h := hurRayleigh_paperHurPotentialTwo_ge_of_rp (d := d) (lam := lam)
    (c := lam * (1 + 2 * lam) / 2) (by positivity)
    (fun r ↦ by simpa using truePotentialRP_ge_sharp hlam0 hlam1 zero_lt_one r) hw
  linarith

private lemma sInf_paper_bounds {d lam c a b : ℝ} {V₀ : ℝ → ℝ} {w₀ : ℝ → ℂ}
    (hw₀ : IsAdmissibleHurState V₀ w₀) (hV_nn : ∀ q ∈ Ioi (0 : ℝ), 0 ≤ paperHurPotentialTwo d lam q)
    (hV_le : ∀ q ∈ Ioi (0 : ℝ), paperHurPotentialTwo d lam q ≤ V₀ q + c)
    (hlb : ∀ {w}, IsAdmissibleHurState (paperHurPotentialTwo d lam) w →
      a ≤ hurRayleigh (paperHurPotentialTwo d lam) w)
    (hub : hurRayleigh V₀ w₀ + c / 2 ≤ b) :
    a ≤ sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d lam) w ∧
        hurRayleigh (paperHurPotentialTwo d lam) w = γ } ∧
      sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d lam) w ∧
        hurRayleigh (paperHurPotentialTwo d lam) w = γ } ≤ b := by
  have hw_adm :=
    isAdmissibleHurState_of_le (continuousOn_paperHurPotentialTwo d lam) hV_nn hV_le hw₀
  have hmem : hurRayleigh (paperHurPotentialTwo d lam) w₀ ∈
      { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d lam) w ∧
        hurRayleigh (paperHurPotentialTwo d lam) w = γ } := ⟨w₀, hw_adm, rfl⟩
  have hlb' : ∀ γ ∈ { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d lam) w ∧
      hurRayleigh (paperHurPotentialTwo d lam) w = γ }, a ≤ γ := fun _ ⟨_, hw, h⟩ ↦ h ▸ hlb hw
  exact ⟨le_csInf ⟨_, hmem⟩ hlb', (csInf_le ⟨a, hlb'⟩ hmem).trans
    ((hurRayleigh_le_add_of_le hw_adm hw₀ hV_le).trans hub)⟩

/-- Rigorous Table 1 eigenvalue bounds `1 ≤ γ_{(d, 0)} ≤ 1 + √3` for all `d`. -/
theorem hurRayleigh_paperHurPotentialTwo_lam_zero_bounds (d : ℝ) :
    1 ≤ sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d 0) w ∧
        hurRayleigh (paperHurPotentialTwo d 0) w = γ } ∧
      sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d 0) w ∧
        hurRayleigh (paperHurPotentialTwo d 0) w = γ } ≤ 1 + √3 :=
  sInf_paper_bounds (darbouxGroundState_admissible (Real.sqrt_nonneg 3)) (c := 0)
    (fun q (hq : 0 < q) ↦ by
      have := (paperHurPotentialTwo_lam_zero_bounds d hq.ne').1; nlinarith [sq_nonneg q])
    (fun q (hq : 0 < q) ↦ by simpa using (paperHurPotentialTwo_lam_zero_bounds d hq.ne').2)
    (fun hw ↦ by have := hurRayleigh_paperHurPotentialTwo_ge_one (d := d) le_rfl hw; linarith)
    (by rw [hurLimitInfty_groundState_eigenvalue]; linarith)

/-- Rigorous Table 1 eigenvalue bounds `1 + 3 d² / 2 ≤ γ_{(d, 1)} ≤ 1 + 2 d²` for all `d`. -/
theorem hurRayleigh_paperHurPotentialTwo_lam_one_bounds (d : ℝ) :
    1 + 3 * d ^ 2 / 2 ≤ sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d 1) w ∧
        hurRayleigh (paperHurPotentialTwo d 1) w = γ } ∧
      sInf { γ : ℝ | ∃ w, IsAdmissibleHurState (paperHurPotentialTwo d 1) w ∧
        hurRayleigh (paperHurPotentialTwo d 1) w = γ } ≤ 1 + 2 * d ^ 2 :=
  sInf_paper_bounds (darbouxGroundState_admissible le_rfl) (c := 4 * d ^ 2)
    (fun q _hq ↦ by rw [paperHurPotentialTwo_lam_one]; positivity)
    (fun q _hq ↦ by
      rw [paperHurPotentialTwo_lam_one, darbouxPotential_apply, zero_pow two_ne_zero, zero_div,
        add_zero]
      have hden : 1 ≤ (1 + q ^ 2 * d ^ 2) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg d)]
      linarith [div_le_self (sq_nonneg d) hden])
    (fun hw ↦ by
      have := hurRayleigh_paperHurPotentialTwo_ge_sharp (d := d) zero_le_one le_rfl hw; linarith)
    (by rw [hurLimitZero_groundState_rayleigh]; linarith)

end Papers.arxiv_2107_09342

end

end
