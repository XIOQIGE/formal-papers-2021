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

public import Papers.arxiv_2106_13307.GlobalAmplitudes

import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2106_13307.DysonPDE

/-!
# Global Limit Theorem (Theorem 1(c))

Formalizes Theorem 1(c) (`globalLimit_theorem`, `\label{tc}`), its unshifted far-field corollary
(`globalLimit_theorem_far`), and the supporting ground-state ratio, phase identity, error-function
tail, and interior-cone `p₀` comparison bounds from Sections 1–2 (`main.tex` lines 190–199,
820–831) of Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential*
(`arXiv:2106.13307`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped RealInnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Auxiliary Bounds, Duhamel Splitting, and Interior-Cone `p₀` Comparison -/

section GlobalLimitHelpers

variable {d : ℕ}

private lemma one_sub_dim_half_nonpos [NeZero d] : (1 - (d : ℝ)) / 2 ≤ 0 := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (NeZero.pos d); linarith

private lemma norm_sub_triangle (x : Space d) {y : Space d} {R : ℝ} (hy : ‖y‖ ≤ R) :
    ‖x - y‖ - R ≤ ‖x‖ ∧ ‖x‖ ≤ ‖x - y‖ + R :=
  ⟨by linarith [norm_sub_le x y],
    by linarith [show ‖x‖ ≤ ‖x - y‖ + ‖y‖ by simpa [sub_add_cancel] using norm_add_le (x - y) y]⟩

private lemma norm_unitDir_le_one (z : Space d) : ‖unitDir z‖ ≤ 1 := by
  by_cases hz : z = 0 <;>
    [rw [hz, show unitDir (0 : Space d) = 0 from smul_zero _, norm_zero]; rw [norm_unitDir hz]]
  norm_num

private lemma measurable_p0_pair : Measurable fun q : ℝ × Space d ↦ p0 q.1 q.2 := by
  rw [show (fun q : ℝ × Space d ↦ p0 q.1 q.2) = fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) from funext fun q ↦ p0_eq q.1 q.2]; fun_prop

private lemma pow_le_factorial_div_pow_mul_exp {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k ≤ ((Nat.factorial k : ℝ) / a ^ k) * Real.exp (a * t) := by
  have h := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos ha k)]
  linarith [mul_comm (Real.exp (a * t)) (Nat.factorial k : ℝ)]


private lemma v_groundState_setup [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < R ∧ 0 < principalEigenvalue hv_cont hv_supp ∧
      ∃ M ≥ 0, (∀ z : Space d, R < ‖z‖ → v z = 0) ∧ (∀ z, |v z| ≤ M) ∧
      ∃ B > 0, (∀ z, |groundState hv_cont hv_supp hpos z| ≤ B) ∧
      ∃ c_y > 0, ∀ y : Space d, ‖y‖ ≤ R → c_y ≤ groundState hv_cont hv_supp hpos y := by
  have hR := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  obtain ⟨_, M, _, hR₀R, hM, hv_supp₀, hvM⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  obtain ⟨B, _, hψB⟩ := bounded_groundState hv_cont hv_supp hpos
  obtain ⟨y_m, _, hmin_R⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (continuous_groundState hv_cont hv_supp hpos).continuousOn
  exact ⟨hR, principalEigenvalue_pos hv_cont hv_supp hpos, M, hM, fun z hz ↦ hv_supp₀ z
    (hR₀R.trans hz), hvM, B, (groundState_pos hv_cont hv_supp hpos 0).trans_le
    ((le_abs_self _).trans (hψB 0)), hψB, groundState hv_cont hv_supp hpos y_m,
    groundState_pos hv_cont hv_supp hpos y_m, fun y hy ↦ hmin_R (mem_closedBall_zero_iff.mpr hy)⟩

/-- Uniform asymptotic ratio bounds for `groundState x / groundStateFarField (unitDir x)` at
large `‖x‖` (`\label{ppsi}`). -/
theorem groundState_div_farField_bounds [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ X_m ≥ R + 1, ∃ C_as > 0, ∃ c_min > 0, ∀ x : EuclideanSpace ℝ (Fin d), X_m ≤ ‖x‖ →
      0 < groundStateFarField hv_cont hv_supp hpos (unitDir x) ∧
      c_min ≤ groundStateFarField hv_cont hv_supp hpos (unitDir x) ∧
      |groundState hv_cont hv_supp hpos x / groundStateFarField hv_cont hv_supp hpos (unitDir x) -
          ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
            Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖)| ≤
        (C_as / c_min) * ‖x‖⁻¹ * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) ∧
      (1 / 2 : ℝ) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) ≤
        groundState hv_cont hv_supp hpos x / groundStateFarField hv_cont hv_supp hpos (unitDir x) ∧
      groundState hv_cont hv_supp hpos x / groundStateFarField hv_cont hv_supp hpos (unitDir x) ≤
        (3 / 2 : ℝ) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
          Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) := by
  obtain ⟨c_min, hc_min, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  obtain ⟨X_as, hX_as, C_as, hC_as, hasymp⟩ := groundState_asymptotic_atInfty hv_cont hv_supp hpos
  refine ⟨max X_as (2 * C_as / c_min), hX_as.trans (le_max_left _ _), C_as, hC_as, c_min, hc_min,
    fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by
    linarith [hX_as.trans (le_max_left X_as (2 * C_as / c_min)),
      pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos]
  set C_x := groundStateFarField hv_cont hv_supp hpos (unitDir x)
  set F_x := ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
    Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖)
  have hC_ge := hfar (unitDir x) (norm_unitDir (norm_pos_iff.mp hx_pos))
  have hC_pos := hc_min.trans_le hC_ge
  have has := hasymp x ((le_max_left _ _).trans hx)
  rw [show (1 - (d : ℝ)) / 2 - 1 = (1 - (d : ℝ)) / 2 + (-1) by ring,
    Real.rpow_add hx_pos, Real.rpow_neg_one] at has
  have hdiv : |groundState hv_cont hv_supp hpos x / C_x - F_x| ≤ (C_as / c_min) * ‖x‖⁻¹ * F_x := by
    rw [show groundState hv_cont hv_supp hpos x / C_x - F_x =
        (groundState hv_cont hv_supp hpos x - C_x * F_x) / C_x by
        dsimp only [C_x]; field_simp [hC_pos.ne'], abs_div, abs_of_pos hC_pos,
      show (C_as / c_min) * ‖x‖⁻¹ * F_x = (C_as * ‖x‖⁻¹ * F_x) / c_min by ring]
    refine div_le_div₀ (by positivity) ?_ hc_min hC_ge
    rw [show C_x * F_x = groundStateFarField hv_cont hv_supp hpos (unitDir x) *
      ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
      Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) by
      dsimp only [C_x, F_x]; ring]
    exact has.trans_eq (by dsimp only [F_x]; ring)
  have hcas : (C_as / c_min) * ‖x‖⁻¹ ≤ 1 / 2 := by
    have h1 := (div_le_iff₀ hc_min).mp ((le_max_right _ _).trans hx)
    rw [← div_eq_mul_inv (C_as / c_min), div_div, div_le_iff₀ (mul_pos hc_min hx_pos)]; linarith
  have h_half := mul_le_mul_of_nonneg_right hcas (by dsimp [F_x]; positivity : 0 ≤ F_x)
  obtain ⟨_, _⟩ := abs_le.mp hdiv
  exact ⟨hC_pos, hC_ge, hdiv.trans_eq (by dsimp [F_x]; ring), by linarith, by linarith⟩

/-- Uniform far-field lower bound `(c_min / 2) ‖x‖^{(1-d)/2} exp(-√(2λ₀) ‖x‖) ≤ ψ(x)`. -/
theorem groundState_ge_half_farField [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∃ X_lb ≥ R + 1, ∃ c_min > 0, ∀ x : EuclideanSpace ℝ (Fin d), X_lb ≤ ‖x‖ →
      (c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) *
        Real.exp (-Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) * ‖x‖) ≤
        groundState hv_cont hv_supp hpos x := by
  obtain ⟨X_m, hXm, _, _, c_min, hc_min, hbds⟩ :=
    groundState_div_farField_bounds hv_cont hv_supp hpos
  refine ⟨X_m, hXm, c_min, hc_min, fun x hx ↦ ?_⟩
  obtain ⟨hC_pos, hC_ge, _, hlo, _⟩ := hbds x hx
  exact ((mul_le_mul_of_nonneg_left hC_ge (by positivity)).trans
    ((le_div_iff₀ hC_pos).mp hlo)).trans_eq' (by ring)


/-- Critical-cone phase identity
`λ₀ t - √(2λ₀) ‖x‖ - u² = -‖x - y‖² / (2 t) - √(2λ₀) (‖x‖ - ‖x - y‖)`. -/
theorem cone_phase_sub_erf_sq_eq {lam0 t : ℝ} (ht : 0 < t) (hlam : 0 ≤ lam0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let s₀ := Real.sqrt (2 * lam0)
    let u := Real.sqrt t * (s₀ - velocityParam t (x - y)) / Real.sqrt 2
    lam0 * t - s₀ * ‖x‖ - u ^ 2 = -‖x - y‖ ^ 2 / (2 * t) - s₀ * (‖x‖ - ‖x - y‖) := by
  intro s₀ u
  have hlam_eq : lam0 = s₀ ^ 2 / 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * lam0)]
  have hu2 : u ^ 2 = (s₀ * t - ‖x - y‖) ^ 2 / (2 * t) := by
    dsimp only [u]; rw [eq_div_of_mul_eq ht.ne' (velocityParam_mul_self ht.ne' _), div_pow,
      mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt zero_le_two]; field_simp [ht.ne']
  rw [hlam_eq, hu2]; field_simp [ht.ne']; ring

private lemma rpow_neg_one_le_neg_half {r : ℝ} (hr : 1 ≤ r) : r⁻¹ ≤ r ^ (-(1 / 2 : ℝ)) :=
  (Real.rpow_neg_one r).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ)))

private lemma rpow_neg_half_le_and_inv {r : ℝ} (hr : 1 ≤ r) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (1 + r) ^ (-(1 / 2 : ℝ)) ∧
      r⁻¹ ≤ Real.sqrt 2 * (1 + r) ^ (-(1 / 2 : ℝ)) := by
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r)
    (by linarith : 1 + r ≤ 2 * r) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow zero_le_two (zero_lt_one.trans_le hr).le, Real.rpow_neg zero_le_two,
    ← Real.sqrt_eq_rpow] at h
  have h1 := (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)).trans_eq'
    (by rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul])
  exact ⟨h1, (rpow_neg_one_le_neg_half hr).trans h1⟩

private lemma duhamel_piece_integrable_Ioc {v : Space d → ℝ} {M t : ℝ} (A C : ℝ)
    (hv_meas : Measurable v) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {K : ℝ → Space d → Space d → ℝ}
    (x y : Space d)
    (hKm : Measurable fun q : ℝ × Space d × Space d ↦ if 0 < q.1 then K q.1 q.2.1 q.2.2 else 0)
    (hK_bd : ∀ s ∈ Set.Ioo 0 t, ∀ z, |K s z y| ≤ A * p0 s (z - y) + C) :
    IntegrableOn (fun s ↦ ∫ z, p0 (t - s) (x - z) * v z * K s z y) (Set.Ioc 0 t) ∧
      ∀ s ∈ Set.Ioo 0 t, Integrable (fun z ↦ p0 (t - s) (x - z) * v z * K s z y) := by
  have hIoo : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), s ∈ Set.Ioo 0 t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs1 hs2
    exact ⟨hs2.1, lt_of_le_of_ne hs2.2 fun h ↦ hs1 (Set.mem_singleton_iff.mpr h)⟩
  let F : ℝ → Space d → ℝ := fun s z ↦ p0 (t - s) (x - z) * v z * (if 0 < s then K s z y else 0)
  have hF_m : Measurable F.uncurry :=
    ((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul (hv_meas.comp measurable_snd)).mul
      (hKm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hF_eq : ∀ s ∈ Set.Ioo 0 t, (fun z ↦ F s z) = fun z ↦ p0 (t - s) (x - z) * v z * K s z y :=
    fun s hs ↦ funext fun _ ↦ by dsimp [F]; rw [ite_eq_left_iff.mpr fun h ↦ (h hs.1).elim]
  have h_slice : ∀ s ∈ Set.Ioo 0 t, Integrable (fun z ↦ p0 (t - s) (x - z) * v z * K s z y) ∧
      (∫ z, ‖p0 (t - s) (x - z) * v z * K s z y‖) ≤ M * A * p0 t (x - y) + M * C := fun s hs ↦ by
    have hts := sub_pos.mpr hs.2; have hc_int := integrable_p0_mul_p0_add hts hs.1 x y
    have hp_int : Integrable (fun z ↦ p0 (t - s) (x - z)) :=
      ((TauCeti.integrable_heatKernel (half_pos hts)).comp_sub_left x).congr
        (ae_of_all _ fun z ↦ (p0_def (t - s) (x - z)).symm)
    have hdom_int := (hc_int.const_mul (M * A)).add (hp_int.const_mul (M * C))
    have hdom : ∀ z, ‖p0 (t - s) (x - z) * v z * K s z y‖ ≤
        (M * A) * (p0 (t - s) (x - z) * p0 s (z - y)) + (M * C) * p0 (t - s) (x - z) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hvM z) (p0_pos hts _).le) (hK_bd s hs z)
        (abs_nonneg _) (mul_nonneg (p0_pos hts _).le hM)).trans_eq (by ring)
    refine ⟨hdom_int.mono' ((hF_eq s hs ▸ hF_m.comp (measurable_const.prodMk measurable_id) :
        Measurable fun z ↦ p0 (t - s) (x - z) * v z * K s z y).aestronglyMeasurable)
        (ae_of_all _ hdom),
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int
        (ae_of_all _ hdom)).trans_eq ?_⟩
    simp only [Pi.add_apply]; rw [integral_add (hc_int.const_mul _) (hp_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_p0_mul_p0_add hts hs.1, sub_add_cancel,
      integral_sub_left_eq_self (μ := volume) (p0 (t - s)) x, integral_p0 hts, mul_one]
  refine ⟨(integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)
      (C := M * A * p0 t (x - y) + M * C)).mono'
    (hF_m.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable.restrict.congr
      (by filter_upwards [hIoo] with s hs; rw [hF_eq s hs])) ?_, fun s hs ↦ (h_slice s hs).1⟩
  filter_upwards [hIoo] with s hs; exact (norm_integral_le_integral_norm _).trans (h_slice s hs).2

private lemma duhamel_dysonKernel_split [NeZero d] {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {t : ℝ} (ht : 0 < t) (x y : Space d) :
    let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
    dysonKernel v t x y = p0 t (x - y) +
      (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * (Real.exp (lam₀ * s) * ψ z * ψ y)) +
      (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z *
        shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y) +
      (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z *
        dysonBetaTail hv_cont hv_supp hpos s z y) := by
  intro lam₀ ψ
  obtain ⟨_, hlam₀, M, hM, _, hvM, B, _, hψB, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  obtain ⟨C_st, _, hst⟩ := abs_dysonBeta_shortTime_le hv_cont hv_supp hpos
  obtain ⟨C_β, hC_β, hbeta⟩ := abs_dysonBeta_le hv_cont hv_supp hpos
  have hgap_nn := sub_nonneg.mpr (spectralGap_le_principalEigenvalue hv_cont hv_supp hpos)
  have hβm := measurable_dysonBetaPos hv_cont hv_supp hpos
  have hψm := (continuous_groundState hv_cont hv_supp hpos).measurable
  have hK0 := duhamel_piece_integrable_Ioc (t := t) 0 (Real.exp (lam₀ * t) * B ^ 2)
    hv_cont.measurable hM hvM x y (K := fun s z y ↦ Real.exp (lam₀ * s) * ψ z * ψ y)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (((measurable_fst.const_mul lam₀).exp.mul (hψm.comp measurable_snd.fst)).mul
        (hψm.comp measurable_snd.snd)) measurable_const) fun s hs z ↦ by
      rw [zero_mul, zero_add, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le
        hlam₀.le)) (hψB z) (abs_nonneg _) (by positivity)) (hψB y) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  have hK1 := duhamel_piece_integrable_Ioc (t := t) C_st C_st hv_cont.measurable hM hvM x y
    (K := shortTimeKernel (dysonBeta hv_cont hv_supp hpos))
    (by
      have h_eq : (fun q : ℝ × Space d × Space d ↦ if 0 < q.1 then
          shortTimeKernel (dysonBeta hv_cont hv_supp hpos) q.1 q.2.1 q.2.2 else 0) =
          fun q ↦ if q.1 ∈ Set.Ioo (0 : ℝ) 1 then
            (if 0 < q.1 then dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2 else 0) else 0 := by
        ext q; rw [shortTimeKernel_def]
        by_cases h1 : 0 < q.1 <;> by_cases h2 : q.1 ∈ Set.Ioo (0 : ℝ) 1 <;> simp [h1, h2]
      exact h_eq ▸ Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hβm measurable_const)
    fun s hs z ↦ by
      by_cases hs1 : s ∈ Set.Ioo (0 : ℝ) 1
      · rw [shortTimeKernel_of_mem _ hs1]; exact (hst s hs1 z y).trans_eq (by ring)
      · rw [shortTimeKernel_of_notMem _ hs1, abs_zero]; have := (p0_pos hs.1 (z - y)).le; positivity
  have hK2 := duhamel_piece_integrable_Ioc (t := t) 0
    (C_β * Real.exp ((lam₀ - spectralGap hv_cont hv_supp) * t)) hv_cont.measurable hM hvM x y
    (K := dysonBetaTail hv_cont hv_supp hpos)
    (by
      have h_eq : (fun q : ℝ × Space d × Space d ↦ if 0 < q.1 then
          dysonBetaTail hv_cont hv_supp hpos q.1 q.2.1 q.2.2 else 0) =
          fun q ↦ if q.1 ∈ Set.Ioo (0 : ℝ) 1 then 0 else
            (if 0 < q.1 then dysonBeta hv_cont hv_supp hpos q.1 q.2.1 q.2.2 else 0) := by
        ext q; rw [dysonBetaTail_def]
        by_cases h1 : 0 < q.1 <;> by_cases h2 : q.1 ∈ Set.Ioo (0 : ℝ) 1 <;> simp [h1, h2]
      exact h_eq ▸ Measurable.ite (measurableSet_Ioo.preimage measurable_fst) measurable_const hβm)
    fun s hs z ↦ by
      rw [zero_mul, zero_add, dysonBetaTail_def]; split_ifs with hs1
      · rw [abs_zero]; positivity
      · exact (hbeta (not_lt.mp fun h ↦ hs1 ⟨hs.1, h⟩) z y).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hgap_nn)) hC_β.le)
  rw [dysonKernel_eq_p0_add_duhamel hv_cont.measurable hM hvM ht x y]
  simp only [intervalIntegral.integral_of_le ht.le]
  let f0 s z := p0 (t - s) (x - z) * v z * (Real.exp (lam₀ * s) * ψ z * ψ y)
  let f1 s z := p0 (t - s) (x - z) * v z * shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y
  let f2 s z := p0 (t - s) (x - z) * v z * dysonBetaTail hv_cont hv_supp hpos s z y
  have hcongr : ∫ s in Set.Ioc 0 t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernel v s z y =
      ∫ s in Set.Ioc 0 t, ((∫ z, f0 s z) + (∫ z, f1 s z)) + (∫ z, f2 s z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have ho : s ∈ Set.Ioo 0 t := ⟨hs.1, hlt⟩
      have h12_z : (∫ z, f0 s z) + (∫ z, f1 s z) = ∫ z, f0 s z + f1 s z :=
        (integral_add (hK0.2 s ho) (hK1.2 s ho)).symm
      have h123_z : (∫ z, f0 s z + f1 s z) + (∫ z, f2 s z) =
          ∫ z, (f0 s z + f1 s z) + f2 s z :=
        (integral_add ((hK0.2 s ho).add (hK1.2 s ho)) (hK2.2 s ho)).symm
      rw [h12_z, h123_z]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp [f0, f1, f2]
      rw [shortTimeKernel_def, dysonBetaTail_def, dysonBeta_def]; split_ifs <;> ring
    · have hd0 : (-(d : ℝ) / 2) ≠ 0 := by
        have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); linarith
      simp [f0, f1, f2, p0_eq, hd0]
  have h12 : IntegrableOn (fun s ↦ (∫ z, f0 s z) + ∫ z, f1 s z) (Set.Ioc 0 t) := hK0.1.add hK1.1
  rw [hcongr, integral_add h12 hK2.1, integral_add hK0.1 hK1.1]; simp only [add_assoc]

/-- Exponential convergence of `(1 + erf u) / 2` to `1` in the interior cone `θ ≤ √(2λ₀) - ε`. -/
theorem interiorCone_erf_sub_one_le {lam₀ eps : ℝ} (heps : 0 < eps) :
    ∃ δ > 0, ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∀ {t θ : ℝ}, T₀ ≤ t → θ ≤ Real.sqrt (2 * lam₀) - eps →
      |(1 + TauCeti.Real.erf (Real.sqrt t * (Real.sqrt (2 * lam₀) - θ) / Real.sqrt 2)) *
          (1 / 2 : ℝ) - 1| ≤ C * Real.exp (-δ * t) := by
  refine ⟨eps ^ 2 / 2, by positivity, max 1 (2 / eps ^ 2), le_max_left _ _, 1 / 2, by positivity,
    fun {t θ} ht hθ ↦ ?_⟩
  have ht0 : 0 ≤ t := (zero_le_one.trans (le_max_left _ _)).trans ht
  set u := Real.sqrt t * (Real.sqrt (2 * lam₀) - θ) / Real.sqrt 2
  have hu2_lb : (eps ^ 2 / 2) * t ≤ u ^ 2 := by
    have h1 : Real.sqrt t * eps / Real.sqrt 2 ≤ u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg t))
        (Real.sqrt_nonneg 2)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt zero_le_two] at h2; linarith
  have hu_lb : 1 ≤ u := by
    have ht_eps : 2 ≤ t * eps ^ 2 := by
      have := (div_le_iff₀ (by positivity : 0 < eps ^ 2)).mp ((le_max_right _ _).trans ht); linarith
    exact (one_le_div (Real.sqrt_pos.mpr zero_lt_two)).mpr (((Real.sqrt_le_sqrt ht_eps).trans_eq
      (by rw [Real.sqrt_mul ht0, Real.sqrt_sq heps.le])).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg t)))
  have htail := one_add_erf_le_tail (neg_lt_zero.mpr (zero_lt_one.trans_le hu_lb))
  rw [abs_neg, neg_sq, abs_of_pos (zero_lt_one.trans_le hu_lb)] at htail
  have hinv : (Real.sqrt Real.pi * u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by nlinarith [Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)])
  rw [show (1 + TauCeti.Real.erf u) * (1 / 2 : ℝ) - 1 = -(1 + TauCeti.Real.erf (-u)) / 2 by
      rw [TauCeti.Real.erf_neg]; ring, abs_div, abs_neg,
    abs_of_nonneg (by linarith [TauCeti.Real.neg_one_lt_erf (-u)]), abs_of_pos zero_lt_two]
  calc (1 + TauCeti.Real.erf (-u)) / 2 ≤ ((Real.sqrt Real.pi * u)⁻¹ * Real.exp (-u ^ 2)) / 2 :=
        div_le_div_of_nonneg_right htail zero_le_two
    _ ≤ (1 * Real.exp (-(eps ^ 2 / 2 * t))) / 2 := by gcongr
    _ = (1 / 2 : ℝ) * Real.exp (-(eps ^ 2 / 2) * t) := by rw [one_mul, ← neg_mul]; ring

/-- On `interiorCone lam₀ eps y` (`ε > 0`, `t ≥ T₀`, `‖y‖ ≤ R`), `p₀(t, x - y)` is exponentially
smaller in `t` than `exp(λ₀ t) ψ(x) ψ(y)`. -/
theorem p0_le_exp_sub_mul_groundState_interiorCone [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) {eps : ℝ} (heps : 0 < eps) :
    ∃ δ > 0, ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
      T₀ ≤ t → (t, x) ∈ interiorCone (principalEigenvalue hv_cont hv_supp) eps y →
      ‖y‖ ≤ R →
      p0 t (x - y) ≤
        C * Real.exp ((principalEigenvalue hv_cont hv_supp - δ) * t) *
          groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y := by
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀)
  obtain ⟨hR, hlam₀, _, _, _, _, _, _, _, c_y, hc_y, hψ_minR⟩ :=
    v_groundState_setup hv_cont hv_supp hpos
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  let eps₁ := min eps s₀; have heps₁ : 0 < eps₁ := lt_min heps hs₀
  let δ := min (lam₀ / 2) (eps₁ ^ 2 / 4)
  obtain ⟨X_lb, _, c_min, hc_min, hψx_lb⟩ := groundState_ge_half_farField hv_cont hv_supp hpos
  obtain ⟨x_m, _, hmin_X₀⟩ := (isCompact_closedBall (0 : Space d) (max 1 X_lb)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  have hψ_min : 0 < ψ x_m := groundState_pos hv_cont hv_supp hpos x_m
  let C₁ := (2 * Real.pi) ^ (-(d : ℝ) / 2) / (ψ x_m * c_y)
  let C_p := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (s₀ * R) *
    (s₀ + R) ^ (((d : ℝ) - 1) / 2) * ((Nat.factorial d : ℝ) / (eps₁ ^ 2 / 4) ^ d)
  let C₂ := C_p / ((c_min / 2) * c_y)
  refine ⟨δ, lt_min (half_pos hlam₀) (by positivity), 1, le_rfl, max C₁ C₂,
    lt_max_of_lt_left (by positivity), fun {t x y} ht hcone hy ↦ ?_⟩
  have ht_pos := zero_lt_one.trans_le ht; have hψy_ge := hψ_minR y hy
  have hpi : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
  by_cases hx_le : ‖x‖ ≤ max 1 X_lb
  · have hψx_ge : ψ x_m ≤ ψ x := hmin_X₀ (mem_closedBall_zero_iff.mpr hx_le)
    have h_max := le_max_left C₁ C₂; have hC_max : 0 ≤ max C₁ C₂ := by dsimp [C₁]; positivity
    have hexp1 : 1 ≤ Real.exp ((lam₀ - δ) * t) :=
      Real.one_le_exp (mul_nonneg (by linarith [min_le_left (lam₀ / 2) (eps₁ ^ 2 / 4)]) ht_pos.le)
    have hψx_nn := (groundState_pos hv_cont hv_supp hpos x).le
    calc p0 t (x - y) ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * 1 := by
          rw [p0_eq]; gcongr; exact Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ C₁ * 1 * ψ x_m * c_y := by
          rw [mul_one, show C₁ * 1 * ψ x_m * c_y = (2 * Real.pi) ^ (-(d : ℝ) / 2) by
            dsimp [C₁]; field_simp [hψ_min.ne', hc_y.ne']]; exact hpi
      _ ≤ max C₁ C₂ * Real.exp ((lam₀ - δ) * t) * ψ x * ψ y := by gcongr
  · push Not at hx_le
    have hx_pos := lt_of_lt_of_le zero_lt_one ((le_max_left 1 X_lb).trans hx_le.le)
    have hxy_le : ‖x - y‖ ≤ (s₀ - eps₁) * t :=
      (div_le_iff₀ ht_pos).mp (interiorCone_mono (min_le_left eps s₀) y hcone).2
    have hexp_main : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤
        Real.exp (s₀ * R) * Real.exp ((lam₀ - eps₁ ^ 2 / 2) * t - s₀ * ‖x‖) := by
      have hc := cone_phase_sub_erf_sq_eq ht_pos hlam₀.le x y; dsimp only at hc
      have hquad : (eps₁ ^ 2 / 2) * t ≤ (Real.sqrt t * (s₀ - velocityParam t (x - y)) /
          Real.sqrt 2) ^ 2 := by
        have hv : velocityParam t (x - y) ≤ s₀ - eps₁ := (div_le_iff₀ ht_pos).mpr hxy_le
        have h1 : eps₁ * Real.sqrt t / Real.sqrt 2 ≤
            Real.sqrt t * (s₀ - velocityParam t (x - y)) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg t]) (Real.sqrt_nonneg 2)
        calc (eps₁ ^ 2 / 2) * t = (eps₁ * Real.sqrt t / Real.sqrt 2) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt zero_le_two]; ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
        (by nlinarith [hs₀.le, hy, (norm_sub_triangle x hy).2, hc, hquad])
    have hx_pow_bd : ‖x‖ ^ (((d : ℝ) - 1) / 2) ≤ (s₀ + R) ^ (((d : ℝ) - 1) / 2) *
        ((Nat.factorial d : ℝ) / (eps₁ ^ 2 / 4) ^ d * Real.exp (eps₁ ^ 2 / 4 * t)) := by
      have hd_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith [one_sub_dim_half_nonpos (d := d)]
      have ht_d := (Real.rpow_le_rpow_of_exponent_le ht (by linarith [Nat.cast_nonneg (α := ℝ) d] :
        ((d : ℝ) - 1) / 2 ≤ (d : ℕ))).trans_eq (Real.rpow_natCast t d)
      have hfac :=
        pow_le_factorial_div_pow_mul_exp (show 0 < eps₁ ^ 2 / 4 by positivity) ht_pos.le d
      calc ‖x‖ ^ (((d : ℝ) - 1) / 2) ≤ ((s₀ + R) * t) ^ (((d : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow hx_pos.le (by nlinarith [ht, hR.le, (norm_sub_triangle x hy).2]) hd_nn
        _ = (s₀ + R) ^ (((d : ℝ) - 1) / 2) * t ^ (((d : ℝ) - 1) / 2) :=
            Real.mul_rpow (by positivity) ht_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (ht_d.trans hfac) (by positivity)
    have h_inv : ‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖ ^ (((d : ℝ) - 1) / 2) = 1 := by
      rw [← Real.rpow_add hx_pos, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
        Real.rpow_zero]
    have hexp_δ : Real.exp ((lam₀ - eps₁ ^ 2 / 2) * t - s₀ * ‖x‖) * Real.exp (eps₁ ^ 2 / 4 * t) ≤
        Real.exp ((lam₀ - δ) * t) * Real.exp (-s₀ * ‖x‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [ht_pos, min_le_right (lam₀ / 2) (eps₁ ^ 2 / 4)])
    have h_x := hψx_lb x ((le_max_right 1 X_lb).trans hx_le.le)
    have h_max := le_max_right C₁ C₂; have hC_p : 0 ≤ C_p := by dsimp [C_p]; positivity
    have hxy_ψ : (c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) * c_y ≤
        ψ x * ψ y := by
      have := (groundState_pos hv_cont hv_supp hpos x).le; gcongr
    calc p0 t (x - y) = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
          (‖x‖ ^ ((1 - (d : ℝ)) / 2) * ‖x‖ ^ (((d : ℝ) - 1) / 2)) := by rw [p0_eq, h_inv, mul_one]
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (Real.exp (s₀ * R) * Real.exp ((lam₀ - eps₁ ^ 2 / 2) * t - s₀ * ‖x‖)) *
            (‖x‖ ^ ((1 - (d : ℝ)) / 2) * ((s₀ + R) ^ (((d : ℝ) - 1) / 2) *
              ((Nat.factorial d : ℝ) / (eps₁ ^ 2 / 4) ^ d * Real.exp (eps₁ ^ 2 / 4 * t)))) := by
          gcongr
      _ = C_p * (Real.exp ((lam₀ - eps₁ ^ 2 / 2) * t - s₀ * ‖x‖) * Real.exp (eps₁ ^ 2 / 4 * t)) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by dsimp [C_p]; ring
      _ ≤ C_p * (Real.exp ((lam₀ - δ) * t) * Real.exp (-s₀ * ‖x‖)) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by gcongr
      _ = C₂ * Real.exp ((lam₀ - δ) * t) *
            ((c_min / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖) * c_y) := by
          dsimp [C₂]; field_simp [hc_min.ne', hc_y.ne']
      _ ≤ max C₁ C₂ * Real.exp ((lam₀ - δ) * t) * ψ x * ψ y := by
          calc _ ≤ max C₁ C₂ * Real.exp ((lam₀ - δ) * t) * (ψ x * ψ y) := by gcongr
            _ = _ := by ring

end GlobalLimitHelpers


/-! ### 2. Main Global Limit Theorem (`\label{tc}`) and Far-Field Corollary -/

section GlobalLimitMain

variable {d : ℕ}

private lemma exp_neg_mul_le_rpow_neg_half {δ t r A : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t)
    (hr0 : 0 ≤ r) (hA : 0 ≤ A) (hr : 1 + r ≤ A * t) :
    Real.exp (-δ * t) ≤ (A ^ (1 / 2 : ℝ) * (1 / δ)) * (1 + r) ^ (-(1 / 2 : ℝ)) := by
  have ht0 := zero_le_one.trans ht
  have htfac : t ^ (1 / 2 : ℝ) ≤ δ⁻¹ * Real.exp (δ * t) :=
    ((Real.rpow_le_rpow_of_exponent_le ht (by norm_num)).trans_eq (Real.rpow_one t)).trans <| by
      simpa using pow_le_factorial_div_pow_mul_exp hδ ht0 1
  have h_prod : (1 + r) ^ (1 / 2 : ℝ) * Real.exp (-δ * t) ≤ A ^ (1 / 2 : ℝ) * (1 / δ) :=
    calc (1 + r) ^ (1 / 2 : ℝ) * Real.exp (-δ * t)
        ≤ (A * t) ^ (1 / 2 : ℝ) * Real.exp (-δ * t) := by gcongr
      _ = A ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.exp (-δ * t) := by
          rw [Real.mul_rpow hA ht0]
      _ ≤ A ^ (1 / 2 : ℝ) * (δ⁻¹ * Real.exp (δ * t)) * Real.exp (-δ * t) := by gcongr
      _ = A ^ (1 / 2 : ℝ) * (1 / δ) := by
          rw [mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add,
            show δ * t + -δ * t = 0 by ring, Real.exp_zero, mul_one, ← one_div δ]
  calc Real.exp (-δ * t)
      = ((1 + r) ^ (1 / 2 : ℝ) * Real.exp (-δ * t)) * (1 + r) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_comm ((1 + r) ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add (by positivity),
          add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (A ^ (1 / 2 : ℝ) * (1 / δ)) * (1 + r) ^ (-(1 / 2 : ℝ)) := by gcongr

/-- **Theorem 1(c) (Global Limit Theorem)** (`\label{tc}`, `main.tex` lines 190–198):
for every `ε₀ > 0`, there exist `T_large > 0` and `C > 0` such that for all `t > 0`,
`θ(t, x - y) ≤ ε₀⁻¹`, `‖y‖ ≤ R`, and `T_large ≤ t + ‖x - y‖`,
`|p(t, x, y) - (e^{λ₀ t} ψ x ψ y (1 + erf(√t (√(2λ₀) - θ) / √2)) a₁(θ, x̂, y) + p₀(t, x - y) a₂)|`
is bounded by
`C (e^{λ₀ t} ψ x ψ y (1 + erf(√t (√(2λ₀) - θ) / √2)) (1 + ‖x‖)^{-1/2} + p₀ (1 + ‖x - y‖)⁻¹)`. -/
theorem globalLimit_theorem [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps0 : ℝ}, 0 < eps0 → ∃ T_large > 0, ∃ C > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        0 < t → velocityParam t (x - y) ≤ eps0⁻¹ → ‖y‖ ≤ R → T_large ≤ t + ‖x - y‖ →
        |dysonKernel v t x y -
            (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
                groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
                (1 + TauCeti.Real.erf (Real.sqrt t *
                  (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                    velocityParam t (x - y)) / Real.sqrt 2)) *
                globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y +
              p0 t (x - y) *
                globalA2 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir (x - y)) y)| ≤
          C * (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
              groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
              (1 + TauCeti.Real.erf (Real.sqrt t *
                (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                  velocityParam t (x - y)) / Real.sqrt 2)) *
              (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) +
            p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := by
  intro eps0 heps0
  let lam₀ := principalEigenvalue hv_cont hv_supp; let ψ := groundState hv_cont hv_supp hpos
  let s₀ := Real.sqrt (2 * lam₀); let th_split := thetaSplit hv_cont hv_supp hpos
  obtain ⟨hR, hlam₀, _, _, hv_suppR, hvM, _⟩ := v_groundState_setup hv_cont hv_supp hpos
  have hth_pos := thetaSplit_pos hv_cont hv_supp hpos
  have hth_lt := thetaSplit_lt_sqrt hv_cont hv_supp hpos
  let eps_int := s₀ - th_split; have heps_int : 0 < eps_int := sub_pos.mpr hth_lt
  obtain ⟨δ_th, hδ_th, T_th, _, C_th, hC_th, h_int⟩ :=
    interiorLimit_theorem hv_cont hv_supp hpos heps_int
  obtain ⟨δ_erf, hδ_erf, T_erf, _, C_erf, hC_erf, h_erfb⟩ :=
    interiorCone_erf_sub_one_le (lam₀ := lam₀) heps_int
  obtain ⟨δ_p0, hδ_p0, T_p0, _, C_p0, hC_p0, h_p0⟩ :=
    p0_le_exp_sub_mul_groundState_interiorCone hv_cont hv_supp hpos heps_int
  obtain ⟨C_A1, hC_A1, hA1_bd⟩ := bounded_globalA1 hv_cont hv_supp hpos heps0
  obtain ⟨C_A2, hC_A2, hA2_bd⟩ := bounded_globalA2 hv_cont hv_supp hpos heps0
  let δ_min := min δ_th (min δ_erf δ_p0); let T_int := max T_th (max T_erf T_p0)
  have hδ_min : 0 < δ_min := lt_min hδ_th (lt_min hδ_erf hδ_p0)
  obtain ⟨X_sad, _, C_sad, hC_sad, h_sad⟩ := saddlePoint_duhamel_asymptotic (d := d) hlam₀ hR
    hth_pos heps0 hv_cont.measurable hvM hv_suppR
    (continuous_groundState hv_cont hv_supp hpos).continuousOn
  obtain ⟨X_st, _, C_st, hC_st, h_st⟩ := dysonBeta_shortTime_expansion hv_cont hv_supp hpos heps0
  obtain ⟨X_tl, _, C_tl, hC_tl, h_tl⟩ := dysonBetaTail_exterior_expansion hv_cont hv_supp hpos
  obtain ⟨X_lb, hX_lb, c_min, hc_min, hψx_lb⟩ := groundState_ge_half_farField hv_cont hv_supp hpos
  obtain ⟨c_far, hc_far, hfar⟩ := exists_le_groundStateFarField hv_cont hv_supp hpos
  obtain ⟨X_as, _, C_as, hC_as, hasymp⟩ := groundState_asymptotic_atInfty hv_cont hv_supp hpos
  let X_req := max (max X_sad (max X_tl (max X_as X_lb))) (max X_st (max 1 (R + 1))) + R
  let T_min := max (max 2 T_int) (X_req / th_split); let T_large := (1 + eps0⁻¹) * T_min
  let C_int := (C_th + C_erf + C_p0 * C_A2) * ((1 + th_split + R) ^ (1 / 2 : ℝ) * (1 / δ_min))
  let C_1ext := (2 / c_min) * (C_as * C_A1 + C_sad) * Real.sqrt 2
  let C_2ext := 2 * (C_sad + C_st + C_tl / th_split)
  refine ⟨T_large, by positivity, max C_int (max C_1ext C_2ext) + 1, by positivity,
    fun {t x y} ht hθ_ub hy hT ↦ ?_⟩
  set θ := velocityParam t (x - y); set α := unitDir (x - y); set xhat := unitDir x
  set u := Real.sqrt t * (s₀ - θ) / Real.sqrt 2
  have ht_Tmin : T_min ≤ t := (mul_le_mul_iff_right₀ (by positivity : 0 < 1 + eps0⁻¹)).mp
    (by have := (div_le_iff₀ ht).mp hθ_ub; dsimp only [T_large] at hT; linarith only [hT, this])
  have ht_2 : 2 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht_Tmin
  have ht_int : T_int ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht_Tmin
  have hp0_pos := p0_pos ht (x - y); have ht_1 : 1 ≤ t := by linarith only [ht_2]
  have hψx_pos := groundState_pos hv_cont hv_supp hpos x
  have hψy_pos := groundState_pos hv_cont hv_supp hpos y
  have herf_pos : 0 < 1 + TauCeti.Real.erf u := by linarith [TauCeti.Real.neg_one_lt_erf u]
  by_cases hθ_split : θ < th_split
  · have hcone : (t, x) ∈ interiorCone lam₀ eps_int y := ⟨ht, by dsimp [eps_int]; linarith⟩
    have hx_le : 1 + ‖x‖ ≤ (1 + th_split + R) * t := by
      have := ((div_lt_iff₀ ht).mp hθ_split).le
      nlinarith only [ht_1, this, (norm_sub_triangle x hy).2, hR.le]
    have h1_erf : 1 ≤ 1 + TauCeti.Real.erf u := by
      linarith [TauCeti.Real.erf_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg t)
        (sub_nonneg.mpr (hθ_split.le.trans hth_lt.le))) (Real.sqrt_nonneg 2))]
    have hexp_δ : ∀ d' : ℝ, δ_min ≤ d' →
        Real.exp ((lam₀ - d') * t) ≤ Real.exp (lam₀ * t) * Real.exp (-δ_min * t) := fun _ hd' ↦
      (Real.exp_le_exp.mpr (by nlinarith only [hd', ht])).trans_eq (Real.exp_add _ _)
    have h_t1 : |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y| ≤
        C_th * Real.exp (-δ_min * t) * (Real.exp (lam₀ * t) * ψ x * ψ y) := by
      have h1 := h_int ((le_max_left _ _).trans ht_int) hcone hy
      have h2 := hexp_δ δ_th (min_le_left _ _)
      dsimp only [lam₀, ψ] at h2 ⊢
      have h1' : |dysonKernel v t x y - Real.exp (principalEigenvalue hv_cont hv_supp * t) *
          groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y| ≤
          C_th * (Real.exp (principalEigenvalue hv_cont hv_supp * t) * Real.exp (-δ_min * t)) *
          groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y :=
        h1.trans (by gcongr)
      exact h1'.trans_eq (by ring)
    have h_t2 : Real.exp (lam₀ * t) * ψ x * ψ y * |(1 + TauCeti.Real.erf u) * (1 / 2 : ℝ) - 1| ≤
        C_erf * Real.exp (-δ_min * t) * (Real.exp (lam₀ * t) * ψ x * ψ y) :=
      ((mul_le_mul_of_nonneg_left ((h_erfb ((le_max_left _ _).trans ((le_max_right _ _).trans
        ht_int)) (show θ ≤ s₀ - eps_int by dsimp [eps_int]; linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) ht.le)) hC_erf.le))
        (by positivity))).trans_eq (by ring)
    have h_t3 : p0 t (x - y) * |globalA2 hv_cont hv_supp hpos θ α y| ≤
        (C_p0 * C_A2) * Real.exp (-δ_min * t) * (Real.exp (lam₀ * t) * ψ x * ψ y) := by
      have h1 := h_p0 ((le_max_right _ _).trans ((le_max_right _ _).trans ht_int)) hcone hy
      have h2 := hexp_δ δ_p0 ((min_le_right _ _).trans (min_le_right _ _))
      dsimp only [lam₀, ψ] at h2 ⊢
      have h1' : p0 t (x - y) ≤ C_p0 * (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
          Real.exp (-δ_min * t)) * groundState hv_cont hv_supp hpos x *
          groundState hv_cont hv_supp hpos y := h1.trans (by gcongr)
      exact (mul_le_mul h1' (hA2_bd hθ_ub (norm_unitDir_le_one (x - y)) hy)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hexp_half := exp_neg_mul_le_rpow_neg_half hδ_min ht_1 (norm_nonneg x) (by positivity) hx_le
    have h_Cint : C_int ≤ max C_int (max C_1ext C_2ext) + 1 :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc |dysonKernel v t x y - (Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
            globalA1 hv_cont hv_supp hpos θ xhat y +
            p0 t (x - y) * globalA2 hv_cont hv_supp hpos θ α y)|
        = |(dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y) - Real.exp (lam₀ * t) * ψ x *
            ψ y * ((1 + TauCeti.Real.erf u) * (1 / 2) - 1) -
            p0 t (x - y) * globalA2 hv_cont hv_supp hpos θ α y| := by
          rw [globalA1_of_le hv_cont hv_supp hpos (hθ_split.le.trans hth_lt.le)]; congr 1; ring
      _ ≤ |dysonKernel v t x y - Real.exp (lam₀ * t) * ψ x * ψ y| +
            Real.exp (lam₀ * t) * ψ x * ψ y * |(1 + TauCeti.Real.erf u) * (1 / 2) - 1| +
            p0 t (x - y) * |globalA2 hv_cont hv_supp hpos θ α y| := by
          refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq ?_
          rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp (lam₀ * t) * ψ x * ψ y),
            abs_mul, abs_of_pos hp0_pos]
      _ ≤ (C_th + C_erf + C_p0 * C_A2) * Real.exp (-δ_min * t) *
            (Real.exp (lam₀ * t) * ψ x * ψ y) := by linarith only [h_t1, h_t2, h_t3]
      _ ≤ C_int * (Real.exp (lam₀ * t) * ψ x * ψ y * 1 * (1 + ‖x‖) ^ (-(1 / 2 : ℝ))) := by
          rw [mul_one]; dsimp only [C_int]
          calc _ ≤ (C_th + C_erf + C_p0 * C_A2) * ((1 + th_split + R) ^ (1 / 2 : ℝ) * (1 / δ_min) *
                (1 + ‖x‖) ^ (-(1 / 2 : ℝ))) * (Real.exp (lam₀ * t) * ψ x * ψ y) := by gcongr
            _ = _ := by ring
      _ ≤ (max C_int (max C_1ext C_2ext) + 1) * (Real.exp (lam₀ * t) * ψ x * ψ y *
            (1 + TauCeti.Real.erf u) * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) +
            p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := by
          have hnn2 : 0 ≤ p0 t (x - y) * (1 + ‖x - y‖)⁻¹ := by positivity
          have hle1 : Real.exp (lam₀ * t) * ψ x * ψ y * 1 * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) ≤
              Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
                (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) := by gcongr
          calc _ ≤ C_int * (Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
                (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) + p0 t (x - y) * (1 + ‖x - y‖)⁻¹) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ _ := by gcongr
  · push Not at hθ_split
    have hxy_ge : X_req ≤ ‖x - y‖ := by
      have h1 : X_req ≤ th_split * t := ((div_le_iff₀ hth_pos).mp
        ((le_max_right _ _).trans ht_Tmin)).trans_eq (mul_comm _ _)
      linarith only [h1, (le_div_iff₀ ht).mp hθ_split]
    have hL1 : max X_sad (max X_tl (max X_as X_lb)) ≤ ‖x‖ :=
      (le_max_left _ _).trans (by dsimp [X_req] at hxy_ge; linarith [(norm_sub_triangle x hy).1])
    have hR1 : max X_st (max 1 (R + 1)) ≤ ‖x - y‖ :=
      (le_max_right _ _).trans (by dsimp [X_req] at hxy_ge; linarith only [hxy_ge, hR])
    have hx_lb : X_lb ≤ ‖x‖ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL1
    have hx1 : 1 ≤ ‖x‖ := by linarith only [hX_lb, hx_lb, hR.le]
    have hxy1 : 1 ≤ ‖x - y‖ := (by linarith only [hR] : (1 : ℝ) ≤ R + 1).trans
      (((le_max_right (1 : ℝ) (R + 1)).trans (le_max_right _ _)).trans hR1)
    have hx_pos := zero_lt_one.trans_le hx1; have hxy_pos := zero_lt_one.trans_le hxy1
    have hxhat : ‖xhat‖ = 1 := norm_unitDir (norm_pos_iff.mp hx_pos)
    obtain ⟨err1, err2, herr1, herr2, hsad_eq⟩ :=
      h_sad ht hθ_split hθ_ub hy ((le_max_left _ _).trans hL1)
    have hst_bd := h_st ht_2 hθ_split hθ_ub hy ((le_max_left _ _).trans hR1)
    have htl_bd := h_tl ht hy (((le_max_left _ _).trans (le_max_right _ _)).trans hL1) hθ_split
    have h_split := duhamel_dysonKernel_split hv_cont hv_supp hpos ht x y; dsimp only at h_split
    set C_x := groundStateFarField hv_cont hv_supp hpos xhat
    set A₁ := globalA1 hv_cont hv_supp hpos θ xhat y
    set F_x := ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s₀ * ‖x‖)
    set I_st := ∫ s in (0 : ℝ)..t, ∫ z,
      p0 (t - s) (x - z) * v z * shortTimeKernel (dysonBeta hv_cont hv_supp hpos) s z y
    set A_st := duhamelAmplitude v (shortTimeKernel (dysonBeta hv_cont hv_supp hpos)) θ α y
    set I_tl := ∫ s in (0 : ℝ)..t, ∫ z,
      p0 (t - s) (x - z) * v z * dysonBetaTail hv_cont hv_supp hpos s z y
    set A_tl := duhamelAmplitude v (dysonBetaTail hv_cont hv_supp hpos) θ α y
    have h_γ1_eq : gamma1Coeff d lam₀ v ψ θ xhat y = C_x * A₁ := by
      dsimp only [C_x, A₁]; rw [globalA1_eq_div_of_norm_eq_one hv_cont hv_supp hpos θ hxhat y,
        mul_div_cancel₀ _ (hc_far.trans_le (hfar xhat hxhat)).ne']
    have h_diff_eq : dysonKernel v t x y - (Real.exp (lam₀ * t) * ψ x * ψ y *
          (1 + TauCeti.Real.erf u) * A₁ + p0 t (x - y) * globalA2 hv_cont hv_supp hpos θ α y) =
        Real.exp (lam₀ * t) * ψ y * (1 + TauCeti.Real.erf u) *
          ((C_x * F_x - ψ x) * A₁ + F_x * err1) +
        (p0 t (x - y) * err2 + (I_st - p0 t (x - y) * A_st) + (I_tl - p0 t (x - y) * A_tl)) := by
      rw [h_split, hsad_eq, h_γ1_eq, globalA2_eq_of_ge hv_cont hv_supp hpos hθ_split α y,
        duhamelAmplitude_dysonBeta_eq_add hv_cont hv_supp hpos
          ((sqrt_sub_gap_lt_thetaSplit hv_cont hv_supp hpos).trans_le hθ_split) α y]
      dsimp only [θ, α, xhat, u, lam₀, ψ, s₀, C_x, A₁, F_x, I_st, A_st, I_tl, A_tl]
      rw [show Real.exp (lam₀ * t - s₀ * ‖x‖) = Real.exp (lam₀ * t) * Real.exp (-s₀ * ‖x‖) by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]]; ring
    obtain ⟨hx_sqrt_le, hx_inv_sqrt⟩ := rpow_neg_half_le_and_inv hx1
    have hψ_cmp : F_x ≤ (2 / c_min) * ψ x := by
      have := hψx_lb x hx_lb; dsimp [F_x, s₀, lam₀, ψ]
      rw [div_mul_eq_mul_div, le_div_iff₀' hc_min]; linarith only [this]
    have hpart1 : |Real.exp (lam₀ * t) * ψ y * (1 + TauCeti.Real.erf u) *
          ((C_x * F_x - ψ x) * A₁ + F_x * err1)| ≤ C_1ext * (Real.exp (lam₀ * t) * ψ x * ψ y *
          (1 + TauCeti.Real.erf u) * (1 + ‖x‖) ^ (-(1 / 2 : ℝ))) := by
      have h_as_x := hasymp x (((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))).trans hL1)
      rw [abs_sub_comm, show (1 - (d : ℝ)) / 2 - 1 = (1 - (d : ℝ)) / 2 + (-1) by ring,
        Real.rpow_add hx_pos, Real.rpow_neg_one] at h_as_x
      have h_as_x' : |C_x * F_x - ψ x| ≤ C_as * F_x * ‖x‖⁻¹ := by
        dsimp only [C_x, F_x, ψ, s₀, lam₀]; rw [← mul_assoc]; exact h_as_x.trans_eq (by ring)
      have herr1' : |err1| ≤ C_sad * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        rwa [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hx_pos.le] at herr1
      have hA1 := hA1_bd hθ_ub hxhat hy; have hF_nn : 0 ≤ F_x := by dsimp [F_x]; positivity
      have htAB : |(C_x * F_x - ψ x) * A₁ + F_x * err1| ≤
          C_1ext * ψ x * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) :=
        calc |(C_x * F_x - ψ x) * A₁ + F_x * err1|
            ≤ |C_x * F_x - ψ x| * |A₁| + F_x * |err1| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hF_nn]
          _ ≤ (C_as * F_x * ‖x‖⁻¹) * C_A1 + F_x * (C_sad * ‖x‖ ^ (-(1 / 2 : ℝ))) := by gcongr
          _ ≤ (C_as * ((2 / c_min) * ψ x) * (Real.sqrt 2 * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)))) * C_A1 +
                ((2 / c_min) * ψ x) * (C_sad * (Real.sqrt 2 * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)))) := by
              gcongr
          _ = C_1ext * ψ x * (1 + ‖x‖) ^ (-(1 / 2 : ℝ)) := by dsimp only [C_1ext]; ring
      rw [abs_mul, abs_of_pos (by positivity :
        0 < Real.exp (lam₀ * t) * ψ y * (1 + TauCeti.Real.erf u))]
      exact (mul_le_mul_of_nonneg_left htAB (by positivity)).trans_eq (by ring)
    have hpart2 : |p0 t (x - y) * err2 + (I_st - p0 t (x - y) * A_st) +
          (I_tl - p0 t (x - y) * A_tl)| ≤ C_2ext * (p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := by
      have hxy_inv : ‖x - y‖⁻¹ ≤ 2 * (1 + ‖x - y‖)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : 0 < 1 + ‖x - y‖)
          (by linarith only [hxy1] : 1 + ‖x - y‖ ≤ 2 * ‖x - y‖)) zero_le_two
        rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] at h1
      have ht_xy2 : t / ‖x - y‖ ^ 2 ≤ th_split⁻¹ / ‖x - y‖ :=
        (div_le_div_of_nonneg_right ((le_div_iff₀' hth_pos).mpr ((le_div_iff₀ ht).mp hθ_split))
          (sq_nonneg _)).trans_eq (by dsimp only [th_split]; field_simp [hth_pos.ne', hxy_pos.ne'])
      calc |p0 t (x - y) * err2 + (I_st - p0 t (x - y) * A_st) + (I_tl - p0 t (x - y) * A_tl)|
          ≤ p0 t (x - y) * |err2| + |I_st - p0 t (x - y) * A_st| +
              |I_tl - p0 t (x - y) * A_tl| := by
            refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
            rw [abs_mul, abs_of_pos hp0_pos]
        _ ≤ p0 t (x - y) * (C_sad * ‖x - y‖⁻¹) + C_st * p0 t (x - y) / ‖x - y‖ +
              C_tl * p0 t (x - y) * (th_split⁻¹ / ‖x - y‖) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left
              (herr2.trans_eq (div_eq_mul_inv _ _)) hp0_pos.le) hst_bd)
              (htl_bd.trans (mul_le_mul_of_nonneg_left ht_xy2 (by positivity)))
        _ = (C_sad + C_st + C_tl / th_split) * (p0 t (x - y) * ‖x - y‖⁻¹) := by ring
        _ ≤ (C_sad + C_st + C_tl / th_split) * (p0 t (x - y) * (2 * (1 + ‖x - y‖)⁻¹)) := by gcongr
        _ = C_2ext * (p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := by dsimp [C_2ext]; ring
    have hC1 : C_1ext ≤ max C_int (max C_1ext C_2ext) + 1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hC2 : C_2ext ≤ max C_int (max C_1ext C_2ext) + 1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    rw [h_diff_eq]
    calc _ ≤ |Real.exp (lam₀ * t) * ψ y * (1 + TauCeti.Real.erf u) *
              ((C_x * F_x - ψ x) * A₁ + F_x * err1)| +
            |p0 t (x - y) * err2 + (I_st - p0 t (x - y) * A_st) +
              (I_tl - p0 t (x - y) * A_tl)| := abs_add_le _ _
      _ ≤ C_1ext * (Real.exp (lam₀ * t) * ψ x * ψ y * (1 + TauCeti.Real.erf u) *
              (1 + ‖x‖) ^ (-(1 / 2 : ℝ))) +
            C_2ext * (p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := add_le_add hpart1 hpart2
      _ ≤ (max C_int (max C_1ext C_2ext) + 1) * (Real.exp (lam₀ * t) * ψ x * ψ y *
              (1 + TauCeti.Real.erf u) * (1 + ‖x‖) ^ (-(1 / 2 : ℝ))) +
            (max C_int (max C_1ext C_2ext) + 1) * (p0 t (x - y) * (1 + ‖x - y‖)⁻¹) := by gcongr
      _ = _ := by ring

/-- Unshifted far-field corollary of `globalLimit_theorem` (`\label{tc}`, `main.tex` lines
193–196) using `‖x‖ ^ (-(1 / 2 : ℝ))` and `‖x - y‖⁻¹` for `X₀ ≤ ‖x‖` and `1 ≤ ‖x - y‖`. -/
theorem globalLimit_theorem_far [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ∀ {eps0 : ℝ}, 0 < eps0 → ∃ X₀ ≥ (1 : ℝ), ∃ T_large > 0, ∃ C > 0,
      ∀ {t : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
        0 < t → velocityParam t (x - y) ≤ eps0⁻¹ → ‖y‖ ≤ R →
        T_large ≤ t + ‖x - y‖ → X₀ ≤ ‖x‖ → 1 ≤ ‖x - y‖ →
        |dysonKernel v t x y -
            (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
                groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
                (1 + TauCeti.Real.erf (Real.sqrt t *
                  (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                    velocityParam t (x - y)) / Real.sqrt 2)) *
                globalA1 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir x) y +
              p0 t (x - y) *
                globalA2 hv_cont hv_supp hpos (velocityParam t (x - y)) (unitDir (x - y)) y)| ≤
          C * (Real.exp (principalEigenvalue hv_cont hv_supp * t) *
              groundState hv_cont hv_supp hpos x * groundState hv_cont hv_supp hpos y *
              (1 + TauCeti.Real.erf (Real.sqrt t *
                (Real.sqrt (2 * principalEigenvalue hv_cont hv_supp) -
                  velocityParam t (x - y)) / Real.sqrt 2)) *
              ‖x‖ ^ (-(1 / 2 : ℝ)) +
            p0 t (x - y) * ‖x - y‖⁻¹) := by
  intro eps0 heps0
  obtain ⟨T_large, hT_large, C, hC, hthm⟩ := globalLimit_theorem hv_cont hv_supp hpos heps0
  refine ⟨1, le_rfl, T_large, hT_large, C, hC, fun {t x y} ht hθ hy hT hx hxy ↦ ?_⟩
  have herf_nn : 0 ≤ 1 + TauCeti.Real.erf (Real.sqrt t * (Real.sqrt (2 *
      principalEigenvalue hv_cont hv_supp) - velocityParam t (x - y)) / Real.sqrt 2) := by
    linarith [TauCeti.Real.neg_one_lt_erf (Real.sqrt t * (Real.sqrt (2 *
      principalEigenvalue hv_cont hv_supp) - velocityParam t (x - y)) / Real.sqrt 2)]
  have hψx := (groundState_pos hv_cont hv_supp hpos x).le
  have hψy := (groundState_pos hv_cont hv_supp hpos y).le
  have hx_rpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx)
    (by linarith : ‖x‖ ≤ 1 + ‖x‖) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hxy_inv := inv_anti₀ (zero_lt_one.trans_le hxy) (by linarith : ‖x - y‖ ≤ 1 + ‖x - y‖)
  have hp0_nn := (p0_pos ht (x - y)).le
  exact (hthm ht hθ hy hT).trans (by gcongr)

end GlobalLimitMain


end Papers.arxiv_2106_13307
