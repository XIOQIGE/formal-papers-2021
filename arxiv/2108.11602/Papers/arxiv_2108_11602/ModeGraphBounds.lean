module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ModeOperators
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Mode Graph-Norm Separation and Weighted Mixed-Derivative Bounds

Weighted mixed-derivative membership, resolvent $y^2$-moment bootstrap bounds, dissipativity, and
quantitative graph-norm separation estimates for the 1D planar Poiseuille mode operator
$\mathcal{L}_{\nu, j} = \nu \Delta_j - i j y^2 + 2 \partial_x \Delta_j^{-1}$ on `ModeL2` under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Mixed weighted-derivative interpolation:
  `memModeY_modeDerivY_of_memModeH2_of_memModeY2`, `norm_modeMulY_modeDerivY_sq_le`,
  `memModeY_modeDerivY_of_memModePoiseuilleDomain`
- Weak resolvent $y^2$-moment bootstrap and dissipativity:
  `memModeY2_and_norm_sq_le_of_weak_eq`, `re_inner_modePoiseuilleApply_le`
- Graph-norm separation estimates (`0 < ν`):
  `exists_norm_modeDerivY_le_graphNorm`, `exists_norm_modeMulY2_le_graphNorm`,
  `exists_norm_modeMulY_le_graphNorm`, `exists_norm_modeLaplacian_le_graphNorm`,
  `exists_norm_modeDerivY2_le_graphNorm`, `exists_norm_modeMulY_modeDerivY_le_graphNorm`,
  `exists_modePoiseuille_graphNorm_bounds`

## Source correspondence

- Linearized Poiseuille mode operator $\mathcal{L}_{\nu, j}$ in `\eqref{IVP linearized}`
  (ll. 176–185) and domain/orbit regularity needed for time differentiation of Hypocoercive
  energy functionals in Proposition 2.3 (ll. 268–282):
  `memModeY_modeDerivY_of_memModePoiseuilleDomain`, `re_inner_modePoiseuilleApply_le`,
  `exists_modePoiseuille_graphNorm_bounds`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

/-! ### Weighted Mixed-Derivative Membership and Graph-Norm Separation Bounds -/

private lemma mode_real_inner_eq_re (u v : ModeL2) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  L2.real_inner_eq_re_inner u v

private lemma norm_sq_eq_integral_norm_sq (w : ModeL2) : ‖w‖ ^ 2 = ∫ y : ℝ, ‖w y‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  exact integral_congr_ae (.of_forall fun y ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (w y))

private lemma integrable_norm_sq (w : ModeL2) : Integrable (fun y : ℝ ↦ ‖w y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)

private lemma mul_conj_self_eq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.conj_mul']; norm_cast

private lemma im_inner_real_mul_self {χ : ℝ → ℝ} {u z : ModeL2}
    (hz : (z : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * u y) : (⟪u, z⟫_ℂ).im = 0 := by
  rw [L2.inner_def]; change Complex.imCLM (∫ y : ℝ, ⟪u y, z y⟫_ℂ) = 0
  rw [← Complex.imCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have h0 : (fun y : ℝ ↦ (⟪u y, z y⟫_ℂ).im) =ᵐ[volume] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hz] with y hy
    rw [hy, RCLike.inner_apply, show (χ y : ℂ) * u y * starRingEnd ℂ (u y) =
      ((χ y * ‖u y‖ ^ 2 : ℝ) : ℂ) by rw [mul_assoc, mul_conj_self_eq]; push_cast; ring,
      Complex.ofReal_im]
  simp only [Complex.imCLM_apply]; rw [integral_congr_ae h0, integral_zero]

private lemma norm_modeStreamDx_apply_le {j : ℤ} (hj : j ≠ 0) (w : ModeL2) :
    ‖modeStreamDx j w‖ ≤ ‖w‖ := by
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  calc ‖modeStreamDx j w‖ ≤ ‖modeStreamDx j‖ * ‖w‖ := (modeStreamDx j).le_opNorm w
    _ ≤ |(j : ℝ)|⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right (norm_modeStreamDx_le hj) (norm_nonneg w)
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hj1) (norm_nonneg w)
    _ = ‖w‖ := one_mul _

private lemma memLp_of_monotone_cutoffs {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    {ψ : ℕ → ℝ → ℝ} (hψ_meas : ∀ n, AEMeasurable (ψ n) volume) (hψ_nonneg : ∀ n y, 0 ≤ ψ n y)
    (hψ_mono : ∀ y, Monotone (fun n ↦ ψ n y))
    (hψ_lim : ∀ y, Tendsto (fun n ↦ ψ n y) atTop (𝓝 (‖g y‖ ^ 2)))
    {B : ℝ} (hB : 0 ≤ B) (hψ_int : ∀ n, Integrable (ψ n) volume ∧ ∫ y : ℝ, ψ n y ≤ B) :
    MemLp g 2 volume ∧ ∫ y : ℝ, ‖g y‖ ^ 2 ≤ B := by
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n y ↦ ENNReal.ofReal (ψ n y)
  have hfn_mono : ∀ y, Monotone (fun n ↦ fn n y) :=
    fun y _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hψ_mono y hmn)
  have hsup : ∀ y, (⨆ n, fn n y) = ENNReal.ofReal (‖g y‖ ^ 2) := fun y ↦
    tendsto_nhds_unique (tendsto_atTop_isLUB (hfn_mono y) isLUB_iSup)
      ((ENNReal.continuous_ofReal.tendsto _).comp (hψ_lim y))
  have hlin_le : (∫⁻ y : ℝ, ENNReal.ofReal (‖g y‖ ^ 2)) ≤ ENNReal.ofReal B := by
    simp_rw [← hsup]
    rw [lintegral_iSup' (fun n ↦ (hψ_meas n).ennreal_ofReal) (.of_forall hfn_mono)]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hψ_int n).1 (.of_forall (hψ_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hψ_int n).2
  have hint_sq : Integrable (fun y : ℝ ↦ ‖g y‖ ^ 2) volume :=
    ⟨hg_meas.norm.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hg_meas).mpr hint_sq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hlin_le

private def linSat (R y : ℝ) : ℝ := y / (1 + (y / R) ^ 2)

private def quadSat (R y : ℝ) : ℝ := y ^ 2 / (1 + (y / R) ^ 2)

private lemma linSat_props {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (linSat R ^ 2) ∧
      (∀ y, |(linSat R ^ 2) y| ≤ R ^ 2 ∧ (linSat R ^ 2) y ≤ y ^ 2) ∧
      (∀ y, |deriv (linSat R ^ 2) y| ≤ 2 * |linSat R y| ∧ |deriv (linSat R ^ 2) y| ≤ 2 * R) := by
  have hden : ∀ y : ℝ, 0 < 1 + (y / R) ^ 2 := fun _ ↦ by positivity
  have hcd_lin : ContDiff ℝ 1 (linSat R) :=
    contDiff_id.div (contDiff_const.add ((contDiff_id.div_const R).pow 2)) fun y ↦ (hden y).ne'
  have hder_lin : ∀ y : ℝ, deriv (linSat R) y =
      (1 - (y / R) ^ 2) / (1 + (y / R) ^ 2) ^ 2 := fun y ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + (t / R) ^ 2) (2 * (y / R) * R⁻¹) y := by
      simpa using ((hasDerivAt_id y).div_const R).pow 2 |>.const_add 1
    exact (((hasDerivAt_id' y).div hd (hden y).ne').deriv).trans (by field_simp [hR.ne']; ring)
  have habs_lin : ∀ y : ℝ, |linSat R y| ≤ R ∧ |linSat R y| ≤ |y| := fun y ↦ by
    rw [linSat, abs_div, abs_of_pos (hden y)]
    refine ⟨(div_le_iff₀ (hden y)).mpr ?_,
      div_le_self (abs_nonneg y) (le_add_of_nonneg_right (sq_nonneg _))⟩
    have h3 : (y / R) ^ 2 = (|y| / R) ^ 2 := by rw [← sq_abs, abs_div, abs_of_pos hR]
    rw [h3]; nlinarith [sq_nonneg (|y| / R - 1), mul_div_cancel₀ |y| hR.ne']
  have hder_lin_le : ∀ y : ℝ, |deriv (linSat R) y| ≤ 1 := fun y ↦ by
    have hden2 : 0 < (1 + (y / R) ^ 2) ^ 2 := sq_pos_of_pos (hden y)
    rw [hder_lin y, abs_div, abs_of_pos hden2]; refine (div_le_one hden2).mpr ?_
    have h1 : |1 - (y / R) ^ 2| ≤ 1 + (y / R) ^ 2 := by
      rcases le_or_gt ((y / R) ^ 2) 1 with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (y / R)]
      · rw [abs_of_neg (by linarith)]; linarith
    nlinarith [sq_nonneg (y / R)]
  refine ⟨hcd_lin.pow 2, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [Pi.pow_apply]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (linSat R y)]
    exact ⟨pow_le_pow_left₀ (abs_nonneg _) (habs_lin y).1 2,
      (pow_le_pow_left₀ (abs_nonneg _) (habs_lin y).2 2).trans_eq (sq_abs y)⟩
  · have hd2 : deriv (linSat R ^ 2) y = 2 * linSat R y * deriv (linSat R) y := by
      simpa [pow_one, mul_assoc] using
        ((hcd_lin.differentiable one_ne_zero y).hasDerivAt.pow 2).deriv
    rw [hd2, abs_mul, abs_mul, Nat.abs_ofNat]
    have hle1 : 2 * |linSat R y| * |deriv (linSat R) y| ≤ 2 * |linSat R y| := by
      nlinarith [abs_nonneg (linSat R y), hder_lin_le y]
    exact ⟨hle1, hle1.trans (by linarith [(habs_lin y).1])⟩

private lemma quadSat_props {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (quadSat R) ∧
      (∀ y, 0 ≤ quadSat R y ∧ quadSat R y ≤ R ^ 2 ∧ quadSat R y ≤ y ^ 2) ∧
      (∀ y, |deriv (quadSat R) y| ≤ 2 * |y| ∧ |deriv (quadSat R) y| ≤ R) := by
  have hden : ∀ y : ℝ, 0 < 1 + (y / R) ^ 2 := fun _ ↦ by positivity
  have hcd : ContDiff ℝ 1 (quadSat R) :=
    (contDiff_id.pow 2).div (contDiff_const.add ((contDiff_id.div_const R).pow 2))
      fun y ↦ (hden y).ne'
  have hder : ∀ y : ℝ, deriv (quadSat R) y = 2 * y / (1 + (y / R) ^ 2) ^ 2 := fun y ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (t / R) ^ 2) (2 * (y / R) * R⁻¹) y := by
      simpa using ((hasDerivAt_id y).div_const R).pow 2 |>.const_add 1
    exact ((hd1.div hd2 (hden y).ne').deriv).trans (by field_simp [hR.ne']; ring)
  refine ⟨hcd, fun y ↦ ?_, fun y ↦ ?_⟩
  · refine ⟨div_nonneg (sq_nonneg y) (hden y).le, (div_le_iff₀ (hden y)).mpr ?_,
      div_le_self (sq_nonneg y) (le_add_of_nonneg_right (sq_nonneg _))⟩
    have : R ^ 2 * (y / R) ^ 2 = y ^ 2 := by field_simp [hR.ne']
    linarith [sq_nonneg R]
  · have hden2 : 0 < (1 + (y / R) ^ 2) ^ 2 := sq_pos_of_pos (hden y)
    rw [hder y, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos hden2]
    refine ⟨div_le_self (mul_nonneg zero_le_two (abs_nonneg y))
      (by nlinarith [sq_nonneg (y / R)]), (div_le_iff₀ hden2).mpr ?_⟩
    have h3 : (y / R) ^ 2 = (|y| / R) ^ 2 := by rw [← sq_abs, abs_div, abs_of_pos hR]
    rw [h3]
    have hlin : 2 * |y| ≤ R * (1 + (|y| / R) ^ 2) := by
      nlinarith [sq_nonneg (|y| / R - 1), mul_div_cancel₀ |y| hR.ne']
    have hsq1 : 1 + (|y| / R) ^ 2 ≤ (1 + (|y| / R) ^ 2) ^ 2 := by nlinarith [sq_nonneg (|y| / R)]
    exact hlin.trans (mul_le_mul_of_nonneg_left hsq1 hR.le)

private theorem memModeY_modeDerivY_and_norm_sq_le {w : ModeL2}
    (hw2 : MemModeH2 w) (hy2 : MemModeY2 w) :
    MemModeY (modeDerivY w) ∧
      ‖modeMulY (modeDerivY w)‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 + 2 * ‖modeDerivY2 w‖ * ‖modeMulY2 w‖ := by
  have ⟨hw1, hdw1⟩ := memModeH2_iff_memModeH1_modeDerivY.mp hw2
  set B : ℝ := 4 * ‖w‖ ^ 2 + 2 * ‖modeDerivY2 w‖ * ‖modeMulY2 w‖
  have hB : 0 ≤ B := by positivity
  have hR_bound : ∀ {R : ℝ}, 0 < R →
      Integrable (fun y : ℝ ↦ linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2) volume ∧
        ∫ y : ℝ, linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2 ≤ B := by
    intro R hR; obtain ⟨hcd, hval, hder⟩ := linSat_props hR
    set χ : ℝ → ℝ := linSat R ^ 2
    have hχm : AEStronglyMeasurable χ volume := hcd.continuous.aestronglyMeasurable
    have hdχm : AEStronglyMeasurable (deriv χ) volume :=
      (hcd.continuous_deriv le_rfl).aestronglyMeasurable
    set uR := (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) (modeDerivY w)).toLp _
    have huR_ae :=
      (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) (modeDerivY w)).coeFn_toLp
    obtain ⟨huR1, hduR_ae⟩ := memModeH1_mul_of_contDiff_bounded hcd
      ⟨max (R ^ 2) (2 * R), fun y ↦ ⟨((hval y).1).trans (le_max_left _ _),
        ((hder y).2).trans (le_max_right _ _)⟩⟩ hdw1 huR_ae
    rw [← modeDerivY2_eq_modeDerivY_modeDerivY hw2] at hduR_ae
    have hint_IR : Integrable (fun y : ℝ ↦ linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2) volume := by
      refine ((integrable_norm_sq (modeDerivY w)).const_mul (R ^ 2)).mono'
        (hχm.mul ((Lp.aestronglyMeasurable (modeDerivY w)).norm.pow 2)) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : linSat R y ^ 2 ≤ R ^ 2 := by
        have := (hval y).1; dsimp only [χ, Pi.pow_apply] at this
        rwa [abs_of_nonneg (sq_nonneg _)] at this
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    set IR : ℝ := ∫ y : ℝ, linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2
    have hIR_nonneg : 0 ≤ IR := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hibp : (⟪uR, modeDerivY w⟫_ℂ).re = -(⟪modeDerivY uR, w⟫_ℂ).re := by
      rw [inner_modeDerivY_left huR1 hw1, Complex.neg_re, neg_neg]
    have hlhs : (⟪uR, modeDerivY w⟫_ℂ).re = IR := by
      rw [L2.inner_def]; change Complex.reCLM (∫ y : ℝ, ⟪uR y, modeDerivY w y⟫_ℂ) = IR
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [huR_ae] with y hy
      simp only [Complex.reCLM_apply]; rw [hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        show modeDerivY w y * ((χ y : ℂ) * starRingEnd ℂ (modeDerivY w y)) =
          ((linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2 : ℝ) : ℂ) by
          calc _ = (χ y : ℂ) * (modeDerivY w y * starRingEnd ℂ (modeDerivY w y)) := by ring
            _ = _ := by rw [mul_conj_self_eq]; simp [χ], Complex.ofReal_re]
    set aR := (memLp_ofReal_mul_of_bounded hdχm (fun y ↦ (hder y).2) (modeDerivY w)).toLp _
    set bR := (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) (modeDerivY2 w)).toLp _
    set cR := (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) w).toLp _
    have hduR_eq : modeDerivY uR = aR + bR := Lp.ext_iff.mpr <| by
      filter_upwards [hduR_ae, Lp.coeFn_add aR bR,
        (memLp_ofReal_mul_of_bounded hdχm (fun y ↦ (hder y).2) (modeDerivY w)).coeFn_toLp,
        (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) (modeDerivY2 w)).coeFn_toLp]
        with y h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, h3, h4]
    have haR_sq : ‖aR‖ ^ 2 ≤ 4 * IR := by
      rw [norm_sq_eq_integral_norm_sq aR, show 4 * IR = ∫ y : ℝ,
          4 * (linSat R y ^ 2 * ‖modeDerivY w y‖ ^ 2) from (integral_const_mul _ _).symm]
      refine integral_mono_ae (integrable_norm_sq aR) (hint_IR.const_mul 4) ?_
      filter_upwards [(memLp_ofReal_mul_of_bounded hdχm (fun y ↦ (hder y).2)
        (modeDerivY w)).coeFn_toLp] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hdy : |deriv χ y| ^ 2 ≤ 4 * linSat R y ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hder y).1 2).trans_eq (by rw [mul_pow, sq_abs]; ring)
      nlinarith [sq_nonneg ‖modeDerivY w y‖]
    have hcR_le : ‖cR‖ ≤ ‖modeMulY2 w‖ := by
      have hsq : ‖cR‖ ^ 2 ≤ ‖modeMulY2 w‖ ^ 2 := by
        rw [norm_sq_eq_integral_norm_sq cR, norm_sq_eq_integral_norm_sq (modeMulY2 w)]
        refine integral_mono_ae (integrable_norm_sq cR) (integrable_norm_sq (modeMulY2 w)) ?_
        filter_upwards [(memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) w).coeFn_toLp,
          coeFn_modeMulY2 hy2] with y h1 h2
        rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sq_nonneg _) (hval y).2 2) (sq_nonneg _)
      nlinarith [norm_nonneg cR, norm_nonneg (modeMulY2 w)]
    have hbR_inner : ⟪bR, w⟫_ℂ = ⟪modeDerivY2 w, cR⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1)
          (modeDerivY2 w)).coeFn_toLp,
        (memLp_ofReal_mul_of_bounded hχm (fun y ↦ (hval y).1) w).coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    have haR_re : -(⟪aR, w⟫_ℂ).re ≤ (1 / 2) * IR + 2 * ‖w‖ ^ 2 := by
      have hcs : -(⟪aR, w⟫_ℂ).re ≤ ‖aR‖ * ‖w‖ := by
        rw [← mode_real_inner_eq_re]; exact (neg_le_abs _).trans (abs_real_inner_le_norm aR w)
      have haR_n : ‖aR‖ ≤ 2 * Real.sqrt IR := by
        rw [← Real.sqrt_sq (norm_nonneg aR)]
        exact (Real.sqrt_le_sqrt haR_sq).trans_eq <| by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
      have hmul := mul_le_mul_of_nonneg_right haR_n (norm_nonneg w)
      nlinarith [sq_nonneg (Real.sqrt IR - 2 * ‖w‖), Real.sq_sqrt hIR_nonneg]
    have hbR_re : -(⟪bR, w⟫_ℂ).re ≤ ‖modeDerivY2 w‖ * ‖modeMulY2 w‖ := by
      rw [hbR_inner, ← mode_real_inner_eq_re]
      exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left hcR_le (norm_nonneg _))
    refine ⟨hint_IR, ?_⟩
    have hsum : IR ≤ ((1 / 2) * IR + 2 * ‖w‖ ^ 2) + ‖modeDerivY2 w‖ * ‖modeMulY2 w‖ :=
      calc IR = -(⟪aR, w⟫_ℂ).re + -(⟪bR, w⟫_ℂ).re := by
              rw [← hlhs, hibp, hduR_eq, inner_add_left, Complex.add_re, neg_add]
        _ ≤ _ := add_le_add haR_re hbR_re
    dsimp only [B]; linarith
  have hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) * modeDerivY w y) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (modeDerivY w))
  obtain ⟨hmem, hbound⟩ := memLp_of_monotone_cutoffs hg_meas
    (ψ := fun n y ↦ linSat (n + 1 : ℝ) y ^ 2 * ‖modeDerivY w y‖ ^ 2)
    (fun n ↦ (((linSat_props (by positivity : (0 : ℝ) < n + 1)).1.continuous.aemeasurable).mul
      ((Lp.aestronglyMeasurable (modeDerivY w)).norm.pow 2).aemeasurable))
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun y m n hmn ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hm : (0 : ℝ) < m + 1 := by positivity
      have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hq : (y / (n + 1 : ℝ)) ^ 2 ≤ (y / (m + 1 : ℝ)) ^ 2 := by
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
          (pow_le_pow_left₀ hm.le hmn' 2)
      have hdm : 0 < 1 + (y / (m + 1 : ℝ)) ^ 2 := by positivity
      have hdn : 0 < 1 + (y / (n + 1 : ℝ)) ^ 2 := by positivity
      have hle : |linSat (m + 1 : ℝ) y| ≤ |linSat (n + 1 : ℝ) y| := by
        rw [linSat, linSat, abs_div, abs_div, abs_of_pos hdm, abs_of_pos hdn]
        exact div_le_div_of_nonneg_left (abs_nonneg y) hdn (by linarith)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2)
    (fun y ↦ by
      have hlim0 : Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_sat : Tendsto (fun n : ℕ ↦ linSat (n + 1 : ℝ) y) atTop (𝓝 y) := by
        have hd := (tendsto_const_nhds (x := y)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hlim0.pow 2)) (by norm_num)
        simp only [zero_pow two_ne_zero, add_zero, div_one] at hd
        exact hd.congr fun _ ↦ Pi.div_apply _ _ _
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using
        (hlim_sat.pow 2).mul_const (‖modeDerivY w y‖ ^ 2))
    hB (fun n ↦ hR_bound (by positivity : (0 : ℝ) < n + 1))
  refine ⟨hmem, ?_⟩
  rw [norm_sq_eq_integral_norm_sq (modeMulY (modeDerivY w))]
  refine (integral_congr_ae ?_).le.trans hbound
  filter_upwards [coeFn_modeMulY hmem] with y hy; rw [hy]

/-- Mixed weighted-derivative membership: $w \in H^2(\mathbb{R})$ and $y^2 w \in L^2(\mathbb{R})$
imply $y \partial_y w \in L^2(\mathbb{R})$. -/
theorem memModeY_modeDerivY_of_memModeH2_of_memModeY2 {w : ModeL2}
    (hw2 : MemModeH2 w) (hy2 : MemModeY2 w) : MemModeY (modeDerivY w) :=
  (memModeY_modeDerivY_and_norm_sq_le hw2 hy2).1

/-- Quantitative interpolation bound $\|y \partial_y w\|^2 \le 4 \|w\|^2 +
2 \|\partial_y^2 w\| \|y^2 w\|$ for $w \in H^2(\mathbb{R}) \cap \{y^2 w \in L^2\}$. -/
theorem norm_modeMulY_modeDerivY_sq_le {w : ModeL2} (hw2 : MemModeH2 w) (hy2 : MemModeY2 w) :
    ‖modeMulY (modeDerivY w)‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 + 2 * ‖modeDerivY2 w‖ * ‖modeMulY2 w‖ :=
  (memModeY_modeDerivY_and_norm_sq_le hw2 hy2).2

/-- Every mode in `MemModePoiseuilleDomain j` ($j \ne 0$) satisfies
`MemModeY (modeDerivY w)`. -/
theorem memModeY_modeDerivY_of_memModePoiseuilleDomain {j : ℤ} (hj : j ≠ 0) {w : ModeL2}
    (hw : MemModePoiseuilleDomain j w) : MemModeY (modeDerivY w) :=
  memModeY_modeDerivY_of_memModeH2_of_memModeY2 hw.1 (hw.2 hj)

/-- Weak resolvent $y^2$-moment bootstrap: any $u \in H^1(\mathbb{R}) \cap \{y u \in L^2\}$
satisfying the weak mode resolvent identity for $j \ne 0$ and $\nu \ge 0$ lies in `MemModeY2`
with quantitative $L^2$ bound $\|y^2 u\|^2 \le \|f\|^2 + 4 \nu \|y u\| \|\partial_y u\|$. -/
theorem memModeY2_and_norm_sq_le_of_weak_eq {j : ℤ} (hj : j ≠ 0) {ν c : ℝ} (hν : 0 ≤ ν)
    {u f : ModeL2} (hu1 : MemModeH1 u) (huY : MemModeY u)
    (hweak : ∀ v : ModeL2, MemModeH1 v → MemModeY v →
      (((c + ν * (j : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪u, v⟫_ℂ +
        (ν : ℂ) * ⟪modeDerivY u, modeDerivY v⟫_ℂ +
        (Complex.I * (j : ℂ)) * ⟪modeMulY u, modeMulY v⟫_ℂ = ⟪f, v⟫_ℂ) :
    MemModeY2 u ∧ ‖modeMulY2 u‖ ^ 2 ≤ ‖f‖ ^ 2 + 4 * ν * ‖modeMulY u‖ * ‖modeDerivY u‖ := by
  have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  set B : ℝ := ‖f‖ ^ 2 + 4 * ν * ‖modeMulY u‖ * ‖modeDerivY u‖
  have hB : 0 ≤ B := by positivity
  have hR_bound : ∀ {R : ℝ}, 0 < R →
      Integrable (fun y : ℝ ↦ y ^ 2 * quadSat R y * ‖u y‖ ^ 2) volume ∧
        ∫ y : ℝ, y ^ 2 * quadSat R y * ‖u y‖ ^ 2 ≤ B := by
    intro R hR; obtain ⟨hcd, hval, hder⟩ := quadSat_props hR
    have hgm : AEStronglyMeasurable (quadSat R) volume := hcd.continuous.aestronglyMeasurable
    have hdgm : AEStronglyMeasurable (deriv (quadSat R)) volume :=
      (hcd.continuous_deriv le_rfl).aestronglyMeasurable
    have hbdd_g : ∀ y, |quadSat R y| ≤ R ^ 2 := fun y ↦ by
      rw [abs_of_nonneg (hval y).1]; exact (hval y).2.1
    set zR := (memLp_ofReal_mul_of_bounded hgm hbdd_g u).toLp _
    have hzR_ae := (memLp_ofReal_mul_of_bounded hgm hbdd_g u).coeFn_toLp
    obtain ⟨hzR1, hdzR_ae⟩ := memModeH1_mul_of_contDiff_bounded hcd
      ⟨max (R ^ 2) R, fun y ↦ ⟨(hbdd_g y).trans (le_max_left _ _),
        ((hder y).2).trans (le_max_right _ _)⟩⟩ hu1 hzR_ae
    have hzRY : MemModeY zR :=
      (memLp_ofReal_mul_of_bounded hgm hbdd_g (modeMulY u)).ae_eq <| by
        filter_upwards [hzR_ae, coeFn_modeMulY huY] with y h1 h2; rw [h1, h2]; ring
    have hmul_zR : (modeMulY zR : ℝ → ℂ) =ᵐ[volume]
        fun y : ℝ ↦ (quadSat R y : ℂ) * modeMulY u y := by
      filter_upwards [coeFn_modeMulY hzRY, hzR_ae, coeFn_modeMulY huY] with y h1 h2 h3
      rw [h1, h2, h3]; ring
    have hint_JR : Integrable (fun y : ℝ ↦ y ^ 2 * quadSat R y * ‖u y‖ ^ 2) volume := by
      refine ((integrable_norm_sq (modeMulY u)).const_mul (R ^ 2)).mono'
        (((continuous_pow 2).mul hcd.continuous).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable u).norm.pow 2)) ?_
      filter_upwards [coeFn_modeMulY huY] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg y) (hval y).1) (sq_nonneg _)),
        hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hle1 := mul_le_mul_of_nonneg_left (hval y).2.1 (sq_nonneg y)
      linarith [mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖u y‖)]
    set JR : ℝ := ∫ y : ℝ, y ^ 2 * quadSat R y * ‖u y‖ ^ 2
    have hJR_nonneg : 0 ≤ JR :=
      integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (sq_nonneg y) (hval y).1) (sq_nonneg _)
    have him_u : (⟪u, zR⟫_ℂ).im = 0 := im_inner_real_mul_self hzR_ae
    have hmul_inner : ⟪modeMulY u, modeMulY zR⟫_ℂ = (JR : ℂ) := by
      rw [L2.inner_def]
      change (∫ y : ℝ, ⟪modeMulY u y, modeMulY zR y⟫_ℂ) = Complex.ofRealCLM JR
      rw [← Complex.ofRealCLM.integral_comp_comm hint_JR]; refine integral_congr_ae ?_
      filter_upwards [hmul_zR, coeFn_modeMulY huY] with y h1 h2
      rw [h1, RCLike.inner_apply, mul_assoc, mul_conj_self_eq, h2, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [Complex.ofRealCLM_apply]; push_cast; ring
    set d1_mem : MemLp (fun y : ℝ ↦ ((deriv (quadSat R) y : ℝ) : ℂ) * u y) 2 volume :=
      ((Lp.memLp (modeMulY u)).const_smul (2 : ℝ)).mono
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hdgm).mul
          (Lp.aestronglyMeasurable u)) <| by
          filter_upwards [coeFn_modeMulY huY] with y hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
            Real.norm_of_nonneg zero_le_two, hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hder y).1 (norm_nonneg _)
    set d1 := d1_mem.toLp _
    set d2 := (memLp_ofReal_mul_of_bounded hgm hbdd_g (modeDerivY u)).toLp _
    have hdzR_eq : modeDerivY zR = d1 + d2 := Lp.ext_iff.mpr <| by
      filter_upwards [hdzR_ae, Lp.coeFn_add d1 d2, d1_mem.coeFn_toLp,
        (memLp_ofReal_mul_of_bounded hgm hbdd_g (modeDerivY u)).coeFn_toLp] with y h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    have hd1_norm : ‖d1‖ ≤ 2 * ‖modeMulY u‖ := by
      have hsq : ‖d1‖ ^ 2 ≤ (2 * ‖modeMulY u‖) ^ 2 := by
        rw [norm_sq_eq_integral_norm_sq d1, mul_pow, norm_sq_eq_integral_norm_sq (modeMulY u),
          ← integral_const_mul]
        refine integral_mono_ae (integrable_norm_sq d1)
          ((integrable_norm_sq (modeMulY u)).const_mul _) ?_
        filter_upwards [d1_mem.coeFn_toLp, coeFn_modeMulY huY] with y h1 h2
        rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, mul_pow]
        have hdy : |deriv (quadSat R) y| ^ 2 ≤ 4 * |y| ^ 2 :=
          (pow_le_pow_left₀ (abs_nonneg _) (hder y).1 2).trans_eq (by ring)
        nlinarith [sq_nonneg ‖u y‖]
      nlinarith [norm_nonneg d1, norm_nonneg (modeMulY u)]
    have him_d2 : (⟪modeDerivY u, d2⟫_ℂ).im = 0 :=
      im_inner_real_mul_self (memLp_ofReal_mul_of_bounded hgm hbdd_g (modeDerivY u)).coeFn_toLp
    have him_deriv : |(⟪modeDerivY u, modeDerivY zR⟫_ℂ).im| ≤
        2 * ‖modeMulY u‖ * ‖modeDerivY u‖ := by
      rw [hdzR_eq, inner_add_right, Complex.add_im, him_d2, add_zero]
      calc |(⟪modeDerivY u, d1⟫_ℂ).im| ≤ ‖modeDerivY u‖ * ‖d1‖ :=
            (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖modeDerivY u‖ * (2 * ‖modeMulY u‖) :=
            mul_le_mul_of_nonneg_left hd1_norm (norm_nonneg _)
        _ = 2 * ‖modeMulY u‖ * ‖modeDerivY u‖ := by ring
    have hzR_norm : ‖zR‖ ≤ Real.sqrt JR := by
      rw [← Real.sqrt_sq (norm_nonneg zR)]; refine Real.sqrt_le_sqrt ?_
      rw [norm_sq_eq_integral_norm_sq zR]
      refine integral_mono_ae (integrable_norm_sq zR) hint_JR ?_
      filter_upwards [hzR_ae] with y hy
      rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hval y).1, (hval y).2.2]) (sq_nonneg _)
    have hw_eq := congrArg Complex.im (hweak zR hzR1 hzRY)
    rw [hmul_inner] at hw_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, him_u, mul_zero, Complex.I_re, Complex.I_im, one_mul, Complex.intCast_re,
      Complex.intCast_im] at hw_eq
    have hjJR : |(j : ℝ)| * JR ≤ ‖f‖ * Real.sqrt JR + 2 * ν * ‖modeMulY u‖ * ‖modeDerivY u‖ := by
      have h1 : |(j : ℝ) * JR| = |(⟪f, zR⟫_ℂ).im - ν * (⟪modeDerivY u, modeDerivY zR⟫_ℂ).im| := by
        congr 1; linarith
      rw [abs_mul, abs_of_nonneg hJR_nonneg] at h1
      calc |(j : ℝ)| * JR
          ≤ |(⟪f, zR⟫_ℂ).im| + |ν * (⟪modeDerivY u, modeDerivY zR⟫_ℂ).im| :=
            h1.le.trans (abs_sub _ _)
        _ ≤ ‖f‖ * ‖zR‖ + ν * |(⟪modeDerivY u, modeDerivY zR⟫_ℂ).im| := by
            rw [abs_mul, abs_of_nonneg hν]
            exact add_le_add ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm f zR)) le_rfl
        _ ≤ ‖f‖ * Real.sqrt JR + ν * (2 * ‖modeMulY u‖ * ‖modeDerivY u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hzR_norm (norm_nonneg f))
              (mul_le_mul_of_nonneg_left him_deriv hν)
        _ = ‖f‖ * Real.sqrt JR + 2 * ν * ‖modeMulY u‖ * ‖modeDerivY u‖ := by ring
    refine ⟨hint_JR, ?_⟩
    have h1JR : JR ≤ |(j : ℝ)| * JR := le_mul_of_one_le_left hJR_nonneg hj_abs
    dsimp only [B]; nlinarith [sq_nonneg (Real.sqrt JR - ‖f‖), Real.sq_sqrt hJR_nonneg]
  have hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) ^ 2) * u y) volume :=
    (Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  obtain ⟨hmem, hbound⟩ := memLp_of_monotone_cutoffs hg_meas
    (ψ := fun n y ↦ y ^ 2 * quadSat (n + 1 : ℝ) y * ‖u y‖ ^ 2)
    (fun n ↦ ((((continuous_pow 2).mul
        (quadSat_props (by positivity : (0 : ℝ) < n + 1)).1.continuous).aemeasurable).mul
      ((Lp.aestronglyMeasurable u).norm.pow 2).aemeasurable))
    (fun n y ↦ mul_nonneg (mul_nonneg (sq_nonneg y)
      ((quadSat_props (by positivity : (0 : ℝ) < n + 1)).2.1 y).1) (sq_nonneg _))
    (fun y m n hmn ↦ by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)) (sq_nonneg _)
      have hm : (0 : ℝ) < m + 1 := by positivity
      have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hq : (y / (n + 1 : ℝ)) ^ 2 ≤ (y / (m + 1 : ℝ)) ^ 2 := by
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
          (pow_le_pow_left₀ hm.le hmn' 2)
      have hdn : 0 < 1 + (y / (n + 1 : ℝ)) ^ 2 := by positivity
      exact div_le_div_of_nonneg_left (sq_nonneg y) hdn (by linarith))
    (fun y ↦ by
      have hlim0 : Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_q : Tendsto (fun n : ℕ ↦ quadSat (n + 1 : ℝ) y) atTop (𝓝 (y ^ 2)) := by
        have hd := (tendsto_const_nhds (x := y ^ 2)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hlim0.pow 2)) (by norm_num)
        simp only [zero_pow two_ne_zero, add_zero, div_one] at hd
        exact hd.congr fun _ ↦ Pi.div_apply _ _ _
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        sq (y ^ 2)] using ((tendsto_const_nhds (x := y ^ 2)).mul hlim_q).mul_const (‖u y‖ ^ 2))
    hB (fun n ↦ hR_bound (by positivity : (0 : ℝ) < n + 1))
  refine ⟨hmem, ?_⟩
  rw [norm_sq_eq_integral_norm_sq (modeMulY2 u)]
  refine (integral_congr_ae ?_).le.trans hbound
  filter_upwards [coeFn_modeMulY2 hmem] with y hy; rw [hy]

/-- Dissipativity inequality $\mathrm{Re}\,\langle \mathcal{L}_{\nu, j} w, w \rangle \le 0$ for
$\nu \ge 0$ and `MemModePoiseuilleDomain j w`. -/
theorem re_inner_modePoiseuilleApply_le {ν : ℝ} (hν : 0 ≤ ν) {j : ℤ} {w : ModeL2}
    (hw : MemModePoiseuilleDomain j w) : (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re ≤ 0 := by
  rw [re_inner_modePoiseuilleApply_self ν hw]
  nlinarith [show 0 ≤ (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2 by positivity]

private lemma norm_modeMulY_sq_le_mul {w : ModeL2} (hy2 : MemModeY2 w) :
    ‖modeMulY w‖ ^ 2 ≤ ‖modeMulY2 w‖ * ‖w‖ := by
  have hy1 := memModeY_of_memModeY2 hy2
  have heq : ‖modeMulY w‖ ^ 2 = (⟪modeMulY2 w, w⟫_ℂ).re := by
    rw [norm_sq_eq_integral_norm_sq (modeMulY w), L2.inner_def]
    change (∫ y : ℝ, ‖modeMulY w y‖ ^ 2) = Complex.reCLM (∫ y : ℝ, ⟪modeMulY2 w y, w y⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
    filter_upwards [coeFn_modeMulY hy1, coeFn_modeMulY2 hy2] with y h1 h2
    simp only [Complex.reCLM_apply]
    rw [h1, h2, RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal,
      show w y * ((y : ℂ) ^ 2 * starRingEnd ℂ (w y)) = (((y ^ 2 * ‖w y‖ ^ 2 : ℝ)) : ℂ) by
        calc _ = (y : ℂ) ^ 2 * (w y * starRingEnd ℂ (w y)) := by ring
          _ = _ := by rw [mul_conj_self_eq]; push_cast; ring,
      Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, ← mode_real_inner_eq_re]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

private lemma norm_modeDerivY_sq_le_of_domain (ν : ℝ) {j : ℤ} {w : ModeL2}
    (hw : MemModePoiseuilleDomain j w) :
    ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2) ≤ ‖modePoiseuilleApply ν j w‖ * ‖w‖ := by
  have hre := re_inner_modePoiseuilleApply_self ν hw
  have hcs : -(⟪modePoiseuilleApply ν j w, w⟫_ℂ).re ≤ ‖modePoiseuilleApply ν j w‖ * ‖w‖ := by
    rw [← mode_real_inner_eq_re]; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  linarith

/-- Quantitative graph-norm bound on `modeDerivY w` for `MemModePoiseuilleDomain j w`
($\nu > 0$). -/
theorem exists_norm_modeDerivY_le_graphNorm {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeDerivY w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  refine ⟨Real.sqrt ν⁻¹ + 1, by positivity, fun w hw ↦ ?_⟩
  have h1 := norm_modeDerivY_sq_le_of_domain ν hw
  have h2 : ‖modeDerivY w‖ ^ 2 ≤ ν⁻¹ * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ^ 2 :=
    (le_inv_mul_iff₀ hν).mpr (by
      nlinarith [sq_nonneg ((j : ℝ) * ‖w‖), norm_nonneg w,
        norm_nonneg (modePoiseuilleApply ν j w)])
  calc ‖modeDerivY w‖ = Real.sqrt (‖modeDerivY w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (ν⁻¹ * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt ν⁻¹ * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ (Real.sqrt ν⁻¹ + 1) * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
        nlinarith [norm_nonneg w, norm_nonneg (modePoiseuilleApply ν j w)]

/-- Quantitative graph-norm bound on `modeMulY2 w` for `MemModePoiseuilleDomain j w`
($\nu > 0$, $j \ne 0$). -/
theorem exists_norm_modeMulY2_le_graphNorm {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeMulY2 w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  refine ⟨4 + 4 * ν, by positivity, fun w hw ↦ ?_⟩
  have hw1 := memModeH1_of_memModeH2 hw.1
  have hy2 := hw.2 hj
  have hy1 := memModeY_of_memModeY2 hy2
  set f0 := -(modePoiseuilleApply ν j w - (2 : ℂ) • modeStreamDx j w)
  have hweak : ∀ v : ModeL2, MemModeH1 v → MemModeY v →
      (((0 + ν * ((-j : ℤ) : ℝ) ^ 2 : ℝ)) : ℂ) * ⟪w, v⟫_ℂ +
        (ν : ℂ) * ⟪modeDerivY w, modeDerivY v⟫_ℂ +
        (Complex.I * ((-j : ℤ) : ℂ)) * ⟪modeMulY w, modeMulY v⟫_ℂ = ⟪f0, v⟫_ℂ := by
    intro v hv1 hvY
    have hf0_eq : f0 = -((ν : ℂ) • modeLaplacian j w) + (Complex.I * (j : ℂ)) • modeMulY2 w := by
      simp only [f0, modePoiseuilleApply_def]; abel
    have hmul_eq : ⟪modeMulY2 w, v⟫_ℂ = ⟪modeMulY w, modeMulY v⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_modeMulY2 hy2, coeFn_modeMulY hy1, coeFn_modeMulY hvY] with y h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul, map_pow,
        Complex.conj_ofReal]; ring
    rw [hf0_eq, inner_add_left, inner_neg_left, inner_smul_left, inner_smul_left,
      inner_modeLaplacian_left j hw.1 hv1, hmul_eq]
    simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, map_intCast, zero_add, Int.cast_neg]
    push_cast; ring
  have hbd := (memModeY2_and_norm_sq_le_of_weak_eq (neg_ne_zero.mpr hj) hν.le hw1 hy1 hweak).2
  have hy_interp := norm_modeMulY_sq_le_mul hy2
  have hd_bd : ν * ‖modeDerivY w‖ ^ 2 ≤ ‖modePoiseuilleApply ν j w‖ * ‖w‖ := by
    have := norm_modeDerivY_sq_le_of_domain ν hw; nlinarith [sq_nonneg ((j : ℝ) * ‖w‖)]
  have hf0_bd : ‖f0‖ ≤ 2 * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
    have hdx := norm_modeStreamDx_apply_le hj w
    rw [norm_neg]
    calc ‖modePoiseuilleApply ν j w - (2 : ℂ) • modeStreamDx j w‖
        ≤ ‖modePoiseuilleApply ν j w‖ + ‖(2 : ℂ) • modeStreamDx j w‖ := norm_sub_le _ _
      _ = ‖modePoiseuilleApply ν j w‖ + 2 * ‖modeStreamDx j w‖ := by rw [norm_smul]; norm_num
      _ ≤ 2 * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
          linarith [norm_nonneg (modePoiseuilleApply ν j w)]
  set G : ℝ := ‖w‖ + ‖modePoiseuilleApply ν j w‖
  have hG : 0 ≤ G := by positivity
  have hy1' : 4 * ν * ‖modeMulY w‖ * ‖modeDerivY w‖ ≤
      (1 / 2) * ‖modeMulY w‖ ^ 2 + 8 * ν ^ 2 * ‖modeDerivY w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖modeMulY w‖ - 4 * ν * ‖modeDerivY w‖)]
  have hy2' : (1 / 2) * (‖modeMulY2 w‖ * ‖w‖) ≤
      (1 / 4) * ‖modeMulY2 w‖ ^ 2 + (1 / 4) * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖modeMulY2 w‖ - ‖w‖)]
  have hsq : ‖modeMulY2 w‖ ^ 2 ≤ ((4 + 4 * ν) * G) ^ 2 := by
    have hf0_sq : ‖f0‖ ^ 2 ≤ 4 * G ^ 2 := by nlinarith [norm_nonneg f0]
    have hd_G : ν * ‖modeDerivY w‖ ^ 2 ≤ G ^ 2 := by
      nlinarith [norm_nonneg w, norm_nonneg (modePoiseuilleApply ν j w)]
    nlinarith [sq_nonneg G, mul_le_mul_of_nonneg_left hd_G hν.le, norm_nonneg w,
      norm_nonneg (modePoiseuilleApply ν j w)]
  nlinarith [norm_nonneg (modeMulY2 w), mul_nonneg (show (0 : ℝ) ≤ 4 + 4 * ν by positivity) hG]

/-- Quantitative graph-norm bound on `modeMulY w` for `MemModePoiseuilleDomain j w`
($\nu > 0$, $j \ne 0$). -/
theorem exists_norm_modeMulY_le_graphNorm {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeMulY w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  obtain ⟨C2, hC2, hbd2⟩ := exists_norm_modeMulY2_le_graphNorm hν hj
  refine ⟨C2 + 1, by positivity, fun w hw ↦ ?_⟩
  set G : ℝ := ‖w‖ + ‖modePoiseuilleApply ν j w‖
  have hsq : ‖modeMulY w‖ ^ 2 ≤ ((C2 + 1) * G) ^ 2 := by
    have h1 := norm_modeMulY_sq_le_mul (hw.2 hj)
    have hprod := mul_le_mul (hbd2 w hw)
      (le_add_of_nonneg_right (norm_nonneg (modePoiseuilleApply ν j w))) (norm_nonneg w)
      (by positivity)
    nlinarith [sq_nonneg G, sq_nonneg (C2 * G), mul_nonneg hC2.le (show 0 ≤ G by positivity)]
  nlinarith [norm_nonneg (modeMulY w), show (0 : ℝ) ≤ (C2 + 1) * G by positivity]

/-- Quantitative graph-norm bound on `modeLaplacian j w` for `MemModePoiseuilleDomain j w`
($\nu > 0$). -/
theorem exists_norm_modeLaplacian_le_graphNorm {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeLaplacian j w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  by_cases hj : j = 0
  · subst hj; refine ⟨ν⁻¹, by positivity, fun w _hw ↦ ?_⟩
    rw [modeLaplacian_zero_mode]
    have hp : ‖modePoiseuilleApply ν 0 w‖ = ν * ‖modeDerivY2 w‖ := by
      rw [modePoiseuilleApply_zero_mode, norm_smul, Complex.norm_real, Real.norm_of_nonneg hν.le]
    rw [show ‖modeDerivY2 w‖ = ν⁻¹ * ‖modePoiseuilleApply ν 0 w‖ by
      rw [hp, inv_mul_cancel_left₀ hν.ne']]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg w)) (by positivity)
  · obtain ⟨C2, hC2, hbd2⟩ := exists_norm_modeMulY2_le_graphNorm hν hj
    refine ⟨ν⁻¹ * (3 + |(j : ℝ)| * C2), by positivity, fun w hw ↦ ?_⟩
    set G : ℝ := ‖w‖ + ‖modePoiseuilleApply ν j w‖
    have hid : (ν : ℂ) • modeLaplacian j w = modePoiseuilleApply ν j w +
        (Complex.I * (j : ℂ)) • modeMulY2 w - (2 : ℂ) • modeStreamDx j w := by
      simp only [modePoiseuilleApply_def]; abel
    have hdx := norm_modeStreamDx_apply_le hj w
    have hn : ν * ‖modeLaplacian j w‖ ≤ (3 + |(j : ℝ)| * C2) * G := by
      rw [show ν * ‖modeLaplacian j w‖ = ‖(ν : ℂ) • modeLaplacian j w‖ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hν.le], hid]
      calc ‖modePoiseuilleApply ν j w + (Complex.I * (j : ℂ)) • modeMulY2 w -
              (2 : ℂ) • modeStreamDx j w‖
          ≤ ‖modePoiseuilleApply ν j w‖ + ‖(Complex.I * (j : ℂ)) • modeMulY2 w‖ +
              ‖(2 : ℂ) • modeStreamDx j w‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖modePoiseuilleApply ν j w‖ + |(j : ℝ)| * ‖modeMulY2 w‖ + 2 * ‖modeStreamDx j w‖ := by
            rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_smul]
            norm_num
        _ ≤ G + |(j : ℝ)| * (C2 * G) + 2 * G := by
            have h1 : ‖modePoiseuilleApply ν j w‖ ≤ G := le_add_of_nonneg_left (norm_nonneg w)
            have h2 := mul_le_mul_of_nonneg_left (hbd2 w hw) (abs_nonneg (j : ℝ))
            linarith [norm_nonneg (modePoiseuilleApply ν j w)]
        _ = (3 + |(j : ℝ)| * C2) * G := by ring
    rw [mul_assoc]; exact (le_inv_mul_iff₀ hν).mpr hn

/-- Quantitative graph-norm bound on `modeDerivY2 w` for `MemModePoiseuilleDomain j w`
($\nu > 0$). -/
theorem exists_norm_modeDerivY2_le_graphNorm {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeDerivY2 w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  obtain ⟨CL, hCL, hbdL⟩ := exists_norm_modeLaplacian_le_graphNorm hν j
  refine ⟨CL, hCL, fun w hw ↦ ?_⟩
  have hsq : ‖modeDerivY2 w‖ ^ 2 ≤ ‖modeLaplacian j w‖ ^ 2 := by
    rw [norm_modeLaplacian_sq j hw.1]
    linarith [show 0 ≤ (j : ℝ) ^ 4 * ‖w‖ ^ 2 by positivity,
      show 0 ≤ 2 * (j : ℝ) ^ 2 * ‖modeDerivY w‖ ^ 2 by positivity]
  exact (by nlinarith [norm_nonneg (modeDerivY2 w), norm_nonneg (modeLaplacian j w)] :
    ‖modeDerivY2 w‖ ≤ ‖modeLaplacian j w‖).trans (hbdL w hw)

/-- Quantitative graph-norm bound on the mixed term `modeMulY (modeDerivY w)` for
`MemModePoiseuilleDomain j w` ($\nu > 0$, $j \ne 0$). -/
theorem exists_norm_modeMulY_modeDerivY_le_graphNorm {ν : ℝ} (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeMulY (modeDerivY w)‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) := by
  obtain ⟨CD2, hCD2, hbdD2⟩ := exists_norm_modeDerivY2_le_graphNorm hν j
  obtain ⟨CY2, hCY2, hbdY2⟩ := exists_norm_modeMulY2_le_graphNorm hν hj
  refine ⟨2 + CD2 + CY2, by positivity, fun w hw ↦ ?_⟩
  set G : ℝ := ‖w‖ + ‖modePoiseuilleApply ν j w‖
  have hG : 0 ≤ G := by positivity
  have hsq : ‖modeMulY (modeDerivY w)‖ ^ 2 ≤ ((2 + CD2 + CY2) * G) ^ 2 := by
    have h1 := norm_modeMulY_modeDerivY_sq_le hw.1 (hw.2 hj)
    have hw_sq : ‖w‖ ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) (le_add_of_nonneg_right (norm_nonneg _)) 2
    have hprod := mul_le_mul (hbdD2 w hw) (hbdY2 w hw) (norm_nonneg _) (by positivity)
    have hexp : ((2 + CD2 + CY2) * G) ^ 2 = 4 * G ^ 2 + 2 * (CD2 * G) * (CY2 * G) +
        ((CD2 * G) ^ 2 + (CY2 * G) ^ 2 + 4 * (CD2 * G) * G + 4 * (CY2 * G) * G) := by ring
    linarith [show 0 ≤ (CD2 * G) ^ 2 + (CY2 * G) ^ 2 + 4 * (CD2 * G) * G + 4 * (CY2 * G) * G by
      positivity]
  nlinarith [norm_nonneg (modeMulY (modeDerivY w)),
    show (0 : ℝ) ≤ (2 + CD2 + CY2) * G by positivity]

/-- Combined graph-norm separation bounds on `MemModePoiseuilleDomain j w` ($\nu > 0$). -/
theorem exists_modePoiseuille_graphNorm_bounds {ν : ℝ} (hν : 0 < ν) (j : ℤ) :
    ∃ C > 0, ∀ w : ModeL2, MemModePoiseuilleDomain j w →
      ‖modeDerivY w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ∧
      ‖modeDerivY2 w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ∧
      ‖modeLaplacian j w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ∧
      (j ≠ 0 →
        ‖modeMulY w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ∧
        ‖modeMulY2 w‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖) ∧
        ‖modeMulY (modeDerivY w)‖ ≤ C * (‖w‖ + ‖modePoiseuilleApply ν j w‖)) := by
  obtain ⟨C1, hC1, h1⟩ := exists_norm_modeDerivY_le_graphNorm hν j
  obtain ⟨C2, _hC2, h2⟩ := exists_norm_modeDerivY2_le_graphNorm hν j
  obtain ⟨C3, _hC3, h3⟩ := exists_norm_modeLaplacian_le_graphNorm hν j
  by_cases hj : j = 0
  · subst hj; set C := max C1 (max C2 C3)
    refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _), fun w hw ↦ ?_⟩
    have hG : 0 ≤ ‖w‖ + ‖modePoiseuilleApply ν 0 w‖ := by positivity
    have hle2 : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hle3 : C3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨(h1 w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG),
      (h2 w hw).trans (mul_le_mul_of_nonneg_right hle2 hG),
      (h3 w hw).trans (mul_le_mul_of_nonneg_right hle3 hG),
      fun h0 ↦ absurd rfl h0⟩
  · obtain ⟨C4, _hC4, h4⟩ := exists_norm_modeMulY_le_graphNorm hν hj
    obtain ⟨C5, _hC5, h5⟩ := exists_norm_modeMulY2_le_graphNorm hν hj
    obtain ⟨C6, _hC6, h6⟩ := exists_norm_modeMulY_modeDerivY_le_graphNorm hν hj
    set C := max (max C1 C2) (max (max C3 C4) (max C5 C6))
    have hle1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hle2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hle3 : C3 ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hle4 : C4 ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hle5 : C5 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hle6 : C6 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨C, lt_of_lt_of_le hC1 hle1, fun w hw ↦ ?_⟩
    have hG : 0 ≤ ‖w‖ + ‖modePoiseuilleApply ν j w‖ := by positivity
    exact ⟨(h1 w hw).trans (mul_le_mul_of_nonneg_right hle1 hG),
      (h2 w hw).trans (mul_le_mul_of_nonneg_right hle2 hG),
      (h3 w hw).trans (mul_le_mul_of_nonneg_right hle3 hG),
      fun _ ↦ ⟨(h4 w hw).trans (mul_le_mul_of_nonneg_right hle4 hG),
        (h5 w hw).trans (mul_le_mul_of_nonneg_right hle5 hG),
        (h6 w hw).trans (mul_le_mul_of_nonneg_right hle6 hG)⟩⟩

end Papers.arxiv_2108_11602
