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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_09342.AnyonNoncommutative

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Repaired Anyon Coordinate Uncertainty Bounds and Standing-Hypothesis Non-Vacuity

This module proves the repaired positive uncertainty bounds on `anyonDispersionX` and
`anyonDispersionY` for the relativistic Jackiw-Nair anyon:
- a uniform positive radial lower bound `Δx² Δy² ≥ (λ / (4 m²))²` (sharpened to
  `(λ (1 + 2 λ) / (4 m²))²` for `0 ≤ λ ≤ 1`, and strictly positive for `λ > 0`), with `sInf = 0`
  in the spinless limit `λ = 0`;
- a state-dependent Berry-curvature lower bound `((1/2) ⟨F_xy⟩_v)² ≤ Δx²(v) Δy²(v)` for every fixed
  nonzero smooth compactly supported envelope `v`;
- a global unrestricted non-radial infimum `sInf = 0` for all `λ ≥ 0` and `m > 0` via
  anisotropic shifted wavepackets;
- a standing-hypothesis non-vacuity theorem jointly inhabiting `0 < λ < 1`, `0 < m`, `0 < d`,
  `0 < Θ`, the unit Jackiw-Nair anyon spinor solving both dynamical and subsidiary equations, and
  nontrivial radial and non-radial test envelopes.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology

/-! ## Private Helpers for Support and Integrability -/

private lemma eq_zero_of_not_mem_tsupport' {α β : Type*} [TopologicalSpace α] [Zero β]
    {f : α → β} {s : Set α} {x : α} (hsupp : tsupport f ⊆ s) (hx : x ∉ s) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)

private lemma deriv_eq_zero_of_not_mem_tsupport' {f : ℝ → ℂ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Icc a b) (hq : q ∉ Icc a b) : deriv f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp (tsupport_deriv_subset h))

private lemma derivR_eq_zero_of_not_mem_tsupport' {f : ℝ → ℝ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Icc a b) (hq : q ∉ Icc a b) : deriv f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp (tsupport_deriv_subset h))

private lemma mem_tsupport_of_ne' {α β : Type*} [TopologicalSpace α] [Zero β]
    {f : α → β} {s : Set α} {x₀ : α} (hsupp : tsupport f ⊆ s) (hx₀ : f x₀ ≠ 0) : x₀ ∈ s := by
  by_contra hnot; exact hx₀ (eq_zero_of_not_mem_tsupport' hsupp hnot)

private lemma exists_smooth_bump_Icc' (a b x₀ : ℝ) (ha : a < x₀) (hb : x₀ < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc a b ∧ φ x₀ = 1 := by
  obtain ⟨φ, hsupp, _, hsm, _, hval⟩ :=
    exists_contDiff_tsupport_subset (s := Ioo a b) (x := x₀) (n := (⊤ : ℕ∞)) (Ioo_mem_nhds ha hb)
  exact ⟨φ, hsm, hsupp.trans Ioo_subset_Icc_self, hval⟩

private lemma setIntegral_Ioi_eq_intervalIntegral_of_tsupport' {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) :
    ∫ q in Ioi (0 : ℝ), g q = ∫ q in (a / 2)..(b + 1), g q := by
  have hfull1 : ∫ q in Ioi (0 : ℝ), g q = ∫ q, g q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
      hg_supp q fun hmem ↦ hq (lt_of_lt_of_le ha hmem.1)
  by_cases hab : a ≤ b
  · have hfull2 : ∫ q in Ioc (a / 2) (b + 1), g q = ∫ q, g q :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
        hg_supp q fun hmem ↦ hq ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [hfull1, ← hfull2, intervalIntegral.integral_of_le (by linarith)]
  · have hg0 : g = 0 := by ext q; exact hg_supp q fun hmem ↦ hab (hmem.1.trans hmem.2)
    simp [hg0]

private lemma integrableOn_Ioi_of_tsupport' {g : ℝ → ℝ} (a b : ℝ)
    (hg_cont : Continuous g) (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) :
    IntegrableOn g (Ioi (0 : ℝ)) :=
  (hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun q hq ↦ by by_contra hnot; exact hq (hg_supp q hnot))).integrableOn

private lemma pos_integral_Ioi_of_tsupport' {g : ℝ → ℝ} {a b q₀ : ℝ}
    (ha : 0 < a) (hg_cont : Continuous g) (hg_nonneg : ∀ q, 0 ≤ g q)
    (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) (hq₀_mem : q₀ ∈ Icc a b) (hq₀_pos : 0 < g q₀) :
    0 < ∫ q in Ioi (0 : ℝ), g q := by
  have hab : a ≤ b := hq₀_mem.1.trans hq₀_mem.2
  rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport' ha hg_supp]
  exact intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
    (fun x _ ↦ hg_nonneg x) ⟨q₀, ⟨by linarith [hq₀_mem.1], by linarith [hq₀_mem.2]⟩, hq₀_pos⟩

/-! ## Repaired Positive Theorems on True Covariant Anyon Dispersions -/

/-- Nonnegativity of `anyonDispersionX` for every `0 ≤ λ`, `0 < m`, and envelope `v`. -/
theorem anyonDispersionX_nonneg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (v : ℝ × ℝ → ℂ) :
    0 ≤ anyonDispersionX lam m v := by
  rw [anyonDispersionX_apply, anyonNormSq_apply]
  refine div_nonneg (integral_nonneg fun p ↦ ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [covarDispersionX_eq_metric]
  have hq := (quantumMetricXX_pos hlam hm p.1 p.2).le; positivity

/-- Nonnegativity of `anyonDispersionY` for every `0 ≤ λ`, `0 < m`, and envelope `v`. -/
theorem anyonDispersionY_nonneg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (v : ℝ × ℝ → ℂ) :
    0 ≤ anyonDispersionY lam m v := by
  rw [anyonDispersionY_apply, anyonNormSq_apply]
  refine div_nonneg (integral_nonneg fun p ↦ ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [covarDispersionY_eq_metric]
  have hq := (quantumMetricYY_pos hlam hm p.1 p.2).le; positivity

private lemma continuous_truePotentialXY (lam : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (fun r : ℝ ↦ truePotentialXY lam m r) := by
  simp only [truePotentialXY_def, truePotentialRP_def, energy2D_def]
  refine (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ ?_).add
    (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ ?_) <;>
    · have hE : 0 < √(m ^ 2 + r ^ 2 + 0 ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity

/-- **Repaired Radial Uncertainty Lower Bound**: for radially symmetric envelopes with `0 ≤ λ` and
`0 < m`, `λ / (4 m²) ≤ Δx² = Δy²`, sharpened to `λ (1 + 2 λ) / (4 m²)` for `0 ≤ λ ≤ 1`, and
strictly positive whenever `0 < λ`. -/
theorem anyonDispersionXY_radial_ge {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} {v_rad v_rad' : ℝ → ℂ}
    (hv_eq : ∀ px py : ℝ, (px, py) ≠ (0, 0) → v (px, py) = v_rad √(px ^ 2 + py ^ 2))
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v_rad (v_rad' r) r)
    (hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0))
    (hv1 : IntegrableOn (fun r ↦ r * ‖v_rad' r‖ ^ 2) (Ioi 0))
    (hpos : 0 < ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2) :
    lam / (4 * m ^ 2) ≤ anyonDispersionX lam m v ∧
      anyonDispersionY lam m v = anyonDispersionX lam m v ∧
      (lam / (4 * m ^ 2)) ^ 2 ≤ anyonDispersionX lam m v * anyonDispersionY lam m v ∧
      (lam ≤ 1 → lam * (1 + 2 * lam) / (4 * m ^ 2) ≤ anyonDispersionX lam m v ∧
        (lam * (1 + 2 * lam) / (4 * m ^ 2)) ^ 2 ≤
          anyonDispersionX lam m v * anyonDispersionY lam m v) ∧
      (0 < lam → 0 < anyonDispersionX lam m v * anyonDispersionY lam m v) := by
  obtain ⟨hx_eq, hy_eq, _⟩ := anyonDispersion_radial hlam hm hv_eq hv hv0 hv1
  have hv0n_ae : AEStronglyMeasurable (fun r : ℝ ↦ ‖v_rad r‖ ^ 2) (volume.restrict (Ioi 0)) :=
    (Continuous.pow continuous_norm 2).comp_aestronglyMeasurable
      ((HasDerivAt.continuousOn hv).aestronglyMeasurable measurableSet_Ioi)
  have hpot_int :
      IntegrableOn (fun r ↦ r * (truePotentialXY lam m r * ‖v_rad r‖ ^ 2)) (Ioi 0) := by
    refine (hv0.const_mul ((lam + 1) * (lam + 2) / m ^ 2)).mono'
      (continuous_id.aestronglyMeasurable.mul
        ((continuous_truePotentialXY lam hm).aestronglyMeasurable.mul hv0n_ae)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [truePotentialXY_apply]
    have hnn := truePotentialRP_nonneg hlam hm r; have hle := truePotentialRP_le hlam hm r
    rw [Real.norm_of_nonneg (by positivity)]
    calc r * (truePotentialRP lam m r * ‖v_rad r‖ ^ 2)
        = truePotentialRP lam m r * (r * ‖v_rad r‖ ^ 2) := by ring
      _ ≤ (lam + 1) * (lam + 2) / m ^ 2 * (r * ‖v_rad r‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hnum_int :
      IntegrableOn (fun r ↦ r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2))
        (Ioi 0) := by convert hv1.add hpot_int using 1; funext r; simp only [Pi.add_apply]; ring
  have hgen : ∀ {c : ℝ}, (∀ r ∈ Ioi (0 : ℝ), c ≤ truePotentialXY lam m r) →
      c / 2 ≤ anyonDispersionX lam m v := fun {c} hc ↦ by
    have hmono : ∫ r in Ioi (0 : ℝ), c * (r * ‖v_rad r‖ ^ 2) ≤
        ∫ r in Ioi (0 : ℝ), r * (‖v_rad' r‖ ^ 2 + truePotentialXY lam m r * ‖v_rad r‖ ^ 2) := by
      refine setIntegral_mono_on (hv0.const_mul c) hnum_int measurableSet_Ioi fun r hr ↦ ?_
      have h1 : c * (r * ‖v_rad r‖ ^ 2) ≤ truePotentialXY lam m r * (r * ‖v_rad r‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hc r hr) (mul_nonneg hr.le (sq_nonneg _))
      have h2 : 0 ≤ r * ‖v_rad' r‖ ^ 2 := mul_nonneg hr.le (sq_nonneg _)
      linarith
    rw [integral_const_mul] at hmono; rw [hx_eq, le_div_iff₀ (by positivity)]; linarith
  have hlow : lam / (4 * m ^ 2) ≤ anyonDispersionX lam m v := by
    have h := hgen (c := lam / (2 * m ^ 2)) fun r _ ↦ by
      rw [truePotentialXY_apply]; exact truePotentialRP_ge hlam hm r
    rwa [show lam / (2 * m ^ 2) / 2 = lam / (4 * m ^ 2) by ring] at h
  have hsq : (lam / (4 * m ^ 2)) ^ 2 ≤ anyonDispersionX lam m v * anyonDispersionY lam m v := by
    rw [hy_eq, ← sq]; exact sq_le_sq' (by linarith [show 0 ≤ lam / (4 * m ^ 2) by positivity]) hlow
  have hsharp : lam ≤ 1 → lam * (1 + 2 * lam) / (4 * m ^ 2) ≤ anyonDispersionX lam m v ∧
      (lam * (1 + 2 * lam) / (4 * m ^ 2)) ^ 2 ≤
        anyonDispersionX lam m v * anyonDispersionY lam m v := fun hlam1 ↦ by
    have hs := hgen (c := lam * (1 + 2 * lam) / (2 * m ^ 2)) fun r _ ↦ by
      rw [truePotentialXY_apply]; exact truePotentialRP_ge_sharp hlam hlam1 hm r
    rw [show lam * (1 + 2 * lam) / (2 * m ^ 2) / 2 = lam * (1 + 2 * lam) / (4 * m ^ 2) by ring]
      at hs
    refine ⟨hs, ?_⟩
    rw [hy_eq, ← sq]
    exact sq_le_sq' (by linarith [show 0 ≤ lam * (1 + 2 * lam) / (4 * m ^ 2) by positivity]) hs
  exact ⟨hlow, hy_eq, hsq, hsharp, fun hlp ↦ lt_of_lt_of_le (by positivity) hsq⟩

/-- At `λ = 0`, for any `ε > 0`, there exists a smooth compactly supported radial profile with
`anyonDispersionX 0 m v * anyonDispersionY 0 m v < ε`. -/
theorem exists_smooth_radial_anyonDispersion_prod_lt_at_zero {m ε : ℝ} (hm : 0 < m)
    (hε : 0 < ε) :
    ∃ (a b : ℝ) (v_rad : ℝ → ℂ) (v : ℝ × ℝ → ℂ), 0 < a ∧ a < b ∧
      ContDiff ℝ ∞ v_rad ∧ tsupport v_rad ⊆ Icc a b ∧ (∃ q, v_rad q ≠ 0) ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ px py : ℝ, v (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧
      0 < anyonNormSq v ∧ anyonDispersionX 0 m v * anyonDispersionY 0 m v < ε := by
  obtain ⟨φ, hφ_smooth, hφ_cc, hφ_val⟩ := exists_smooth_bump_Icc' 1 3 2 (by norm_num) (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ1.continuous_deriv_one
  have hφ_supp : ∀ u, u ∉ Icc (1 : ℝ) 3 → φ u = 0 := fun u hu ↦
    eq_zero_of_not_mem_tsupport' hφ_cc hu
  let J0 : ℝ := ∫ u in Ioi (0 : ℝ), u * φ u ^ 2
  let J1 : ℝ := ∫ u in Ioi (0 : ℝ), u * deriv φ u ^ 2
  have hJ0_pos : 0 < J0 := pos_integral_Ioi_of_tsupport' (b := 3) (q₀ := 2) zero_lt_one
    (by fun_prop) (fun u ↦ by
      by_cases hu : u ∈ Icc (1 : ℝ) 3
      · exact mul_nonneg (by linarith [hu.1]) (sq_nonneg _)
      · simp [hφ_supp u hu])
    (fun u hu ↦ by simp [hφ_supp u hu]) ⟨by norm_num, by norm_num⟩ (by simp [hφ_val])
  have hJ1_nn : 0 ≤ J1 := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
    mul_nonneg hu.le (sq_nonneg _)
  let C : ℝ := J1 / (2 * J0) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let R : ℝ := max 1 (√(C ^ 2 / ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let v_rad : ℝ → ℂ := fun r ↦ ((φ (r / R) : ℝ) : ℂ)
  have hv_rad_smooth : ContDiff ℝ ∞ v_rad :=
    Complex.ofRealCLM.contDiff.comp (hφ_smooth.comp (contDiff_id.div_const R))
  have hv_rad_one : ContDiff ℝ 1 v_rad := hv_rad_smooth.of_le (by simp)
  have hv_rad_tsupp : tsupport v_rad ⊆ Icc R (3 * R) := closure_minimal (fun r hr ↦ by
    rw [Function.mem_support] at hr
    have hcc := hφ_cc (subset_closure (by simpa [v_rad] using hr))
    exact ⟨by linarith [(le_div_iff₀ hR_pos).mp hcc.1],
      by linarith [(div_le_iff₀ hR_pos).mp hcc.2]⟩) isClosed_Icc
  have hv_rad_ne : ∃ r, v_rad r ≠ 0 :=
    ⟨2 * R, by simp [v_rad, mul_div_cancel_right₀ _ hR_pos.ne', hφ_val]⟩
  let v : ℝ × ℝ → ℂ := radialExtension v_rad
  obtain ⟨hv_smooth, hv_cs⟩ := contDiff_radialExtension hR_pos hv_rad_smooth hv_rad_tsupp
  have hv_cont : Continuous v_rad := hv_rad_smooth.continuous
  have hdv_cont : Continuous (deriv v_rad) := hv_rad_one.continuous_deriv_one
  have hv0 : IntegrableOn (fun r ↦ r * ‖v_rad r‖ ^ 2) (Ioi 0) :=
    integrableOn_Ioi_of_tsupport' R (3 * R) (by fun_prop)
      fun r hr ↦ by simp [eq_zero_of_not_mem_tsupport' hv_rad_tsupp hr]
  have hv1 : IntegrableOn (fun r ↦ r * ‖deriv v_rad r‖ ^ 2) (Ioi 0) :=
    integrableOn_Ioi_of_tsupport' R (3 * R) (by fun_prop)
      fun r hr ↦ by simp [deriv_eq_zero_of_not_mem_tsupport' hv_rad_tsupp hr]
  have hv_rad_deriv : ∀ r : ℝ, deriv v_rad r = ((R⁻¹ * deriv φ (r / R) : ℝ) : ℂ) := fun r ↦ by
    have hd_r : HasDerivAt (fun t : ℝ ↦ φ (t / R)) (deriv φ (r / R) * R⁻¹) r :=
      HasDerivAt.comp r (hφ1.differentiable_one (r / R)).hasDerivAt
        (by simpa using (hasDerivAt_id r).div_const R)
    simpa [v_rad, mul_comm] using hd_r.ofReal_comp.deriv
  have hnorm_rad : ∫ r in Ioi (0 : ℝ), r * ‖v_rad r‖ ^ 2 = R ^ 2 * J0 := by
    have hfn : (fun r : ℝ ↦ r * ‖v_rad r‖ ^ 2) = fun r ↦ R * ((R⁻¹ * r) * φ (R⁻¹ * r) ^ 2) := by
      ext r; simp only [v_rad, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show r / R = R⁻¹ * r by ring]; field_simp [hR_pos.ne']
    rw [hfn, integral_const_mul]
    have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u * φ u ^ 2) 0 (inv_pos.mpr hR_pos)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp; rw [hcomp]; dsimp [J0]; ring
  have hkin_rad : ∫ r in Ioi (0 : ℝ), r * ‖deriv v_rad r‖ ^ 2 = J1 := by
    have hfn : (fun r : ℝ ↦ r * ‖deriv v_rad r‖ ^ 2) =
        fun r ↦ R⁻¹ * ((R⁻¹ * r) * deriv φ (R⁻¹ * r) ^ 2) := by
      ext r; rw [hv_rad_deriv r, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        show r / R = R⁻¹ * r by ring]; field_simp [hR_pos.ne']
    rw [hfn, integral_const_mul]
    have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u * deriv φ u ^ 2) 0 (inv_pos.mpr hR_pos)
    simp only [mul_zero, inv_inv,
      smul_eq_mul] at hcomp; rw [hcomp]; dsimp [J1]; field_simp [hR_pos.ne']
  have hnorm_2d : 0 < anyonNormSq v := by
    rw [anyonNormSq_apply,
      integral_norm_sq_radial (v_rad := v_rad) (fun px py _ ↦ radialExtension_apply v_rad (px, py)),
      hnorm_rad]; positivity
  obtain ⟨hx_eq, hy_eq, _⟩ := anyonDispersion_radial (v_rad := v_rad) le_rfl hm
    (fun px py _ ↦ radialExtension_apply v_rad (px, py))
    (fun r _ ↦ (hv_rad_one.differentiable_one r).hasDerivAt) hv0 hv1
  have hpot_le : ∀ {r : ℝ}, r ∈ Icc R (3 * R) → truePotentialXY 0 m r ≤ 2 / R ^ 2 := fun {r} hr ↦ by
    rw [truePotentialXY_apply, truePotentialRP_apply]; set E := energy2D m r 0
    have hE := energy2D_pos hm r 0; have hmE := le_energy2D hm.le r 0
    have hEadd := energy2D_add_pos hm r 0
    have hm0 : m ≠ 0 := hm.ne'; have hE0 : E ≠ 0 := hE.ne'; have hEadd0 : E + m ≠ 0 := hEadd.ne'
    have hRE : R ^ 2 ≤ E ^ 2 := by
      have : E ^ 2 = m ^ 2 + r ^ 2 := by rw [energy2D_sq]; ring
      nlinarith [hr.1]
    have h1 : (0 * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) ≤ 1 / R ^ 2 := by
      rw [zero_mul, zero_add]
      calc m ^ 2 * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4)
          = (E ^ 2 + m ^ 2) / (2 * E ^ 4) := by field_simp [hm0, hE0]
        _ ≤ (2 * E ^ 2) / (2 * E ^ 4) := by gcongr; nlinarith
        _ = 1 / E ^ 2 := by field_simp [hE0]
        _ ≤ 1 / R ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hR_pos) hRE
    have h2 : (E * 0 + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m)) ≤ 1 / R ^ 2 := by
      rw [mul_zero, zero_add]
      calc m ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m))
          = (E - m) / (E ^ 2 * (E + m)) := by field_simp [hm0, hE0, hEadd0]
        _ ≤ (E + m) / (E ^ 2 * (E + m)) := by gcongr; linarith
        _ = 1 / E ^ 2 := by field_simp [hE0, hEadd0]
        _ ≤ 1 / R ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hR_pos) hRE
    calc (0 * E ^ 2 + m ^ 2) * (E ^ 2 + m ^ 2) / (2 * m ^ 2 * E ^ 4) +
          (E * 0 + m) ^ 2 * (E - m) / (E ^ 2 * m ^ 2 * (E + m))
        ≤ 1 / R ^ 2 + 1 / R ^ 2 := add_le_add h1 h2
      _ = 2 / R ^ 2 := by ring
  have hi_pot : IntegrableOn (fun r ↦ r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_of_tsupport' R (3 * R)
      (continuous_id.mul ((continuous_truePotentialXY 0 hm).mul (by fun_prop)))
      fun r hr ↦ by simp [eq_zero_of_not_mem_tsupport' hv_rad_tsupp hr]
  have hpot_int_le : ∫ r in Ioi (0 : ℝ), r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2) ≤
      (2 / R ^ 2) * (R ^ 2 * J0) := by
    rw [← hnorm_rad, ← integral_const_mul]
    refine setIntegral_mono_on hi_pot (hv0.const_mul (2 / R ^ 2)) measurableSet_Ioi fun r _ ↦ ?_
    by_cases hmem : r ∈ Icc R (3 * R)
    · have hr0 : 0 ≤ r := hR_pos.le.trans hmem.1
      calc r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2)
          = truePotentialXY 0 m r * (r * ‖v_rad r‖ ^ 2) := by ring
        _ ≤ (2 / R ^ 2) * (r * ‖v_rad r‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hpot_le hmem) (by positivity)
    · simp [eq_zero_of_not_mem_tsupport' hv_rad_tsupp hmem]
  have hx_le : anyonDispersionX 0 m v ≤ C / R ^ 2 := by
    have hsplit : (fun r ↦ r * (‖deriv v_rad r‖ ^ 2 + truePotentialXY 0 m r * ‖v_rad r‖ ^ 2)) =
        fun r ↦ r * ‖deriv v_rad r‖ ^ 2 + r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2) := by
      ext r; ring
    rw [hx_eq, hsplit, integral_add hv1 hi_pot, hkin_rad, hnorm_rad]
    have hnum_le : J1 + ∫ r in Ioi (0 : ℝ), r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2) ≤
        2 * C * J0 := by
      calc J1 + ∫ r in Ioi (0 : ℝ), r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2)
          ≤ J1 + (2 / R ^ 2) * (R ^ 2 * J0) := by linarith [hpot_int_le]
        _ = 2 * C * J0 := by dsimp [C]; field_simp [hR_pos.ne', hJ0_pos.ne']
    calc (J1 + ∫ r in Ioi (0 : ℝ), r * (truePotentialXY 0 m r * ‖v_rad r‖ ^ 2)) / (2 * (R ^ 2 * J0))
        ≤ (2 * C * J0) / (2 * (R ^ 2 * J0)) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = C / R ^ 2 := by field_simp [hR_pos.ne', hJ0_pos.ne']
  have hprod_lt : anyonDispersionX 0 m v * anyonDispersionY 0 m v < ε := by
    rw [hy_eq]
    have hsq_le := mul_self_le_mul_self (anyonDispersionX_nonneg le_rfl hm v) hx_le
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have h4 : (C / R ^ 2) ^ 2 ≤ C ^ 2 / R ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg C) (sq_pos_of_pos hR_pos)
        (by have : 1 ≤ R ^ 2 := by nlinarith
            nlinarith [show (R ^ 2) ^ 2 = R ^ 4 by ring])
    have hR_gt : √(C ^ 2 / ε) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hR2_gt : C ^ 2 / ε < R ^ 2 := by
      calc C ^ 2 / ε = √(C ^ 2 / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (C ^ 2 / ε)]) hR_gt
    have hCR_lt : C ^ 2 / R ^ 2 < ε := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]; rw [div_lt_iff₀ hε] at hR2_gt; linarith
    linarith
  exact ⟨R, 3 * R, v_rad, v, hR_pos, by linarith, hv_rad_smooth, hv_rad_tsupp, hv_rad_ne,
    hv_smooth, hv_cs, fun px py ↦ radialExtension_apply v_rad (px, py), hnorm_2d, hprod_lt⟩

/-- At `λ = 0`, the radial infimum of `Δx² Δy²` equals `0` (recovery of commutative behavior in
the spinless limit). -/
theorem sInf_radial_anyonDispersion_prod_at_zero {m : ℝ} (hm : 0 < m) :
    sInf { r : ℝ | ∃ (a b : ℝ) (v_rad : ℝ → ℂ) (v : ℝ × ℝ → ℂ),
      0 < a ∧ a < b ∧ ContDiff ℝ ∞ v_rad ∧ tsupport v_rad ⊆ Icc a b ∧ (∃ q, v_rad q ≠ 0) ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ px py : ℝ, v (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧ 0 < anyonNormSq v ∧
      r = anyonDispersionX 0 m v * anyonDispersionY 0 m v } = 0 := by
  set S : Set ℝ :=
    { r : ℝ | ∃ (a b : ℝ) (v_rad : ℝ → ℂ) (v : ℝ × ℝ → ℂ),
      0 < a ∧ a < b ∧ ContDiff ℝ ∞ v_rad ∧ tsupport v_rad ⊆ Icc a b ∧ (∃ q, v_rad q ≠ 0) ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ px py : ℝ, v (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧ 0 < anyonNormSq v ∧
      r = anyonDispersionX 0 m v * anyonDispersionY 0 m v }
  have hne : S.Nonempty := by
    obtain ⟨a, b, vr, v, ha, hab, hvr, hsupp, hvr_ne, hv, hcs, heq, hn, _⟩ :=
      exists_smooth_radial_anyonDispersion_prod_lt_at_zero hm zero_lt_one
    exact ⟨_, a, b, vr, v, ha, hab, hvr, hsupp, hvr_ne, hv, hcs, heq, hn, rfl⟩
  have hbdd : BddBelow S := ⟨0, fun r ⟨_, _, _, v, _, _, _, _, _, _, _, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (anyonDispersionX_nonneg le_rfl hm v) (anyonDispersionY_nonneg le_rfl hm v)⟩
  refine le_antisymm ?_ (le_csInf hne fun r ⟨_, _, _, v, _, _, _, _, _, _, _, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (anyonDispersionX_nonneg le_rfl hm v) (anyonDispersionY_nonneg le_rfl hm v))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, b, vr, v, ha, hab, hvr, hsupp, hvr_ne, hv, hcs, heq, hn, hlt⟩ :=
    exists_smooth_radial_anyonDispersion_prod_lt_at_zero hm hε
  exact (csInf_le hbdd ⟨a, b, vr, v, ha, hab, hvr, hsupp, hvr_ne, hv, hcs, heq, hn, rfl⟩).trans
    hlt.le |>.trans (by linarith)

private lemma discriminant_le_of_quad_nonneg {A B C : ℝ} (hA0 : 0 ≤ A)
    (hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C) : B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · have hB : B = 0 := by
      by_contra hne
      have := hquad ((C + 1) / (2 * B))
      have hid : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by field_simp
      linarith
    simp [hB]
  · have h := hquad (B / A)
    have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma quantumMetricXX_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    quantumMetricXX lam m px py ≤ (lam + 1) / (2 * m ^ 2) := by
  rw [quantumMetricXX_apply]; set E := energy2D m px py
  have hE := energy2D_pos hm px py; have hE0 : E ≠ 0 := hE.ne'; have hm0 : m ≠ 0 := hm.ne'
  have hE2 : m ^ 2 + py ^ 2 ≤ E ^ 2 := by rw [energy2D_sq]; nlinarith [sq_nonneg px]
  have h1 : lam * E ^ 2 + m ^ 2 ≤ (lam + 1) * E ^ 2 := by nlinarith [le_energy2D hm.le px py]
  calc (lam * E ^ 2 + m ^ 2) * (m ^ 2 + py ^ 2) / (2 * m ^ 2 * E ^ 4)
      ≤ ((lam + 1) * E ^ 2) * E ^ 2 / (2 * m ^ 2 * E ^ 4) := by gcongr
    _ = (lam + 1) / (2 * m ^ 2) := by field_simp

private lemma quantumMetricYY_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    quantumMetricYY lam m px py ≤ (lam + 1) / (2 * m ^ 2) := by
  rw [quantumMetricYY_apply]; set E := energy2D m px py
  have hE := energy2D_pos hm px py; have hE0 : E ≠ 0 := hE.ne'; have hm0 : m ≠ 0 := hm.ne'
  have hE2 : m ^ 2 + px ^ 2 ≤ E ^ 2 := by rw [energy2D_sq]; nlinarith [sq_nonneg py]
  have h1 : lam * E ^ 2 + m ^ 2 ≤ (lam + 1) * E ^ 2 := by nlinarith [le_energy2D hm.le px py]
  calc (lam * E ^ 2 + m ^ 2) * (m ^ 2 + px ^ 2) / (2 * m ^ 2 * E ^ 4)
      ≤ ((lam + 1) * E ^ 2) * E ^ 2 / (2 * m ^ 2 * E ^ 4) := by gcongr
    _ = (lam + 1) / (2 * m ^ 2) := by field_simp

private lemma berryCurvatureXY_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    berryCurvatureXY lam m px py ≤ (lam + 1) / m ^ 2 := by
  rw [berryCurvatureXY_apply]; set E := energy2D m px py
  have hE := energy2D_pos hm px py; have hmE := le_energy2D hm.le px py
  have h1 : lam * E ^ 2 + m ^ 2 ≤ (lam + 1) * E ^ 2 := by nlinarith
  calc (lam * E ^ 2 + m ^ 2) / (m * E ^ 3) ≤ ((lam + 1) * E ^ 2) / (m * E ^ 3) := by gcongr
    _ = (lam + 1) / (m * E) := by field_simp [hm.ne', hE.ne']
    _ ≤ (lam + 1) / (m * m) := by gcongr
    _ = (lam + 1) / m ^ 2 := by ring

private lemma continuous_energy2D (m : ℝ) : Continuous (fun p : ℝ × ℝ ↦ energy2D m p.1 p.2) := by
  simp only [energy2D_def]; fun_prop

private lemma continuous_quantumMetricXX {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricXX lam m p.1 p.2) := by
  have hE := continuous_energy2D m; simp only [quantumMetricXX_def]
  exact (((continuous_const.mul (hE.pow 2)).add continuous_const).mul
    (continuous_const.add (continuous_snd.pow 2))).div (continuous_const.mul (hE.pow 4))
    fun p ↦ by have := energy2D_pos hm p.1 p.2; positivity

private lemma continuous_quantumMetricYY {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ quantumMetricYY lam m p.1 p.2) := by
  have hE := continuous_energy2D m; simp only [quantumMetricYY_def]
  exact (((continuous_const.mul (hE.pow 2)).add continuous_const).mul
    (continuous_const.add (continuous_fst.pow 2))).div (continuous_const.mul (hE.pow 4))
    fun p ↦ by have := energy2D_pos hm p.1 p.2; positivity

private lemma continuous_berryCurvatureXY {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryCurvatureXY lam m p.1 p.2) := by
  have hE := continuous_energy2D m; simp only [berryCurvatureXY_def]
  exact ((continuous_const.mul (hE.pow 2)).add continuous_const).div
    (continuous_const.mul (hE.pow 3)) fun p ↦ by have := energy2D_pos hm p.1 p.2; positivity

private lemma continuous_berryConnX {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryConnX lam m p.1 p.2) := by
  have hE := continuous_energy2D m; simp only [berryConnX_def]
  exact (((hE.mul continuous_const).add continuous_const).neg.mul continuous_snd).div
    ((hE.mul continuous_const).mul (hE.add continuous_const)) fun p ↦ by
      have := energy2D_pos hm p.1 p.2; have := energy2D_add_pos hm p.1 p.2; positivity

private lemma continuous_berryConnY {lam m : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ ↦ berryConnY lam m p.1 p.2) := by
  have hE := continuous_energy2D m; simp only [berryConnY_def]
  exact (((hE.mul continuous_const).add continuous_const).mul continuous_fst).div
    ((hE.mul continuous_const).mul (hE.add continuous_const)) fun p ↦ by
      have := energy2D_pos hm p.1 p.2; have := energy2D_add_pos hm p.1 p.2; positivity

private lemma integrable_bounded_mul {f : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℂ} (C : ℝ)
    (hf_cont : Continuous f) (hf0 : ∀ p, 0 ≤ f p) (hfC : ∀ p, f p ≤ C)
    (hn : Integrable (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2)) :
    Integrable (fun p : ℝ × ℝ ↦ f p * ‖v p‖ ^ 2) := by
  refine (hn.const_mul C).mono' (hf_cont.aestronglyMeasurable.mul hn.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 p) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hfC p) (sq_nonneg _)

/-- **Repaired State-Dependent Berry-Curvature Uncertainty Bound**: for all `0 ≤ λ`, `0 < m`,
and any normalized envelope `v` with integrable covariant dispersion densities,
`((1/2) ⟨F_xy⟩_v)² ≤ Δx²(v) Δy²(v)`. -/
theorem anyonDispersion_prod_ge_berryCurvature {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ}
    (hx : Integrable (fun p : ℝ × ℝ ↦
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)))
    (hy : Integrable (fun p : ℝ × ℝ ↦
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)))
    (hn : Integrable (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2))
    (hnorm : 0 < anyonNormSq v) :
    ((1 / 2 : ℝ) * (∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2) /
        anyonNormSq v) ^ 2 ≤
      anyonDispersionX lam m v * anyonDispersionY lam m v := by
  have hgxx_cont := continuous_quantumMetricXX (lam := lam) hm
  have hgyy_cont := continuous_quantumMetricYY (lam := lam) hm
  have hF_cont := continuous_berryCurvatureXY (lam := lam) hm
  have hgxx_int := integrable_bounded_mul ((lam + 1) / (2 * m ^ 2)) hgxx_cont
    (fun p ↦ (quantumMetricXX_pos hlam hm p.1 p.2).le)
    (fun p ↦ quantumMetricXX_le hlam hm p.1 p.2) hn
  have hgyy_int := integrable_bounded_mul ((lam + 1) / (2 * m ^ 2)) hgyy_cont
    (fun p ↦ (quantumMetricYY_pos hlam hm p.1 p.2).le)
    (fun p ↦ quantumMetricYY_le hlam hm p.1 p.2) hn
  have hgeom_int : Integrable (fun p : ℝ × ℝ ↦
      √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2) := by
    refine integrable_bounded_mul ((lam + 1) / (2 * m ^ 2)) ((hgxx_cont.mul hgyy_cont).sqrt)
      (fun _ ↦ Real.sqrt_nonneg _) (fun p ↦ ?_) hn
    rw [Real.sqrt_le_left (by positivity)]
    calc quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2
        ≤ ((lam + 1) / (2 * m ^ 2)) * ((lam + 1) / (2 * m ^ 2)) :=
          mul_le_mul (quantumMetricXX_le hlam hm p.1 p.2) (quantumMetricYY_le hlam hm p.1 p.2)
            (quantumMetricYY_pos hlam hm p.1 p.2).le (by positivity)
      _ = ((lam + 1) / (2 * m ^ 2)) ^ 2 := by ring
  have hF_int := integrable_bounded_mul ((lam + 1) / m ^ 2) hF_cont
    (fun p ↦ (berryCurvatureXY_pos hlam hm p.1 p.2).le)
    (fun p ↦ berryCurvatureXY_le hlam hm p.1 p.2) hn
  let Gxx := ∫ p : ℝ × ℝ, quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2
  let Gyy := ∫ p : ℝ × ℝ, quantumMetricYY lam m p.1 p.2 * ‖v p‖ ^ 2
  let Gxy :=
    ∫ p : ℝ × ℝ, √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2
  have hGxx_nn : 0 ≤ Gxx :=
    integral_nonneg fun p ↦ mul_nonneg (quantumMetricXX_pos hlam hm p.1 p.2).le (sq_nonneg _)
  have hGyy_nn : 0 ≤ Gyy :=
    integral_nonneg fun p ↦ mul_nonneg (quantumMetricYY_pos hlam hm p.1 p.2).le (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ Gxx * t ^ 2 - 2 * Gxy * t + Gyy := fun t ↦ by
    have hpt : ∀ p : ℝ × ℝ, 0 ≤ t ^ 2 * (quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2) -
        2 * t * (√(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2) +
        quantumMetricYY lam m p.1 p.2 * ‖v p‖ ^ 2 := fun p ↦ by
      have hmul : √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) =
          √(quantumMetricXX lam m p.1 p.2) * √(quantumMetricYY lam m p.1 p.2) :=
        Real.sqrt_mul (quantumMetricXX_pos hlam hm p.1 p.2).le _
      have hinner : 0 ≤ t ^ 2 * quantumMetricXX lam m p.1 p.2 -
          2 * t * √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) +
          quantumMetricYY lam m p.1 p.2 := by
        calc 0 ≤ (t * √(quantumMetricXX lam m p.1 p.2) - √(quantumMetricYY lam m p.1 p.2)) ^ 2 :=
              sq_nonneg _
          _ = _ := by
              rw [sub_sq, mul_pow, Real.sq_sqrt (quantumMetricXX_pos hlam hm p.1 p.2).le,
                Real.sq_sqrt (quantumMetricYY_pos hlam hm p.1 p.2).le, hmul]; ring
      calc 0 ≤ (t ^ 2 * quantumMetricXX lam m p.1 p.2 -
              2 * t * √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) +
              quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2 := mul_nonneg hinner (sq_nonneg _)
        _ = _ := by ring
    have hint : 0 ≤ ∫ p : ℝ × ℝ,
        (t ^ 2 * (quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2) -
          2 * t * (√(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2) +
          quantumMetricYY lam m p.1 p.2 * ‖v p‖ ^ 2) := integral_nonneg hpt
    have hsub : ∫ p : ℝ × ℝ,
          (t ^ 2 * (quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2) -
            2 * t * (√(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) *
              ‖v p‖ ^ 2)) =
        t ^ 2 * Gxx - 2 * t * Gxy := by
      simpa only [Pi.sub_apply, integral_const_mul] using
        integral_sub (hgxx_int.const_mul (t ^ 2)) (hgeom_int.const_mul (2 * t))
    have hadd : ∫ p : ℝ × ℝ,
          (t ^ 2 * (quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2) -
            2 * t * (√(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) *
              ‖v p‖ ^ 2) + quantumMetricYY lam m p.1 p.2 * ‖v p‖ ^ 2) =
        (∫ p : ℝ × ℝ,
          (t ^ 2 * (quantumMetricXX lam m p.1 p.2 * ‖v p‖ ^ 2) -
            2 * t * (√(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) *
              ‖v p‖ ^ 2))) +
          Gyy := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        integral_add ((hgxx_int.const_mul (t ^ 2)).sub (hgeom_int.const_mul (2 * t))) hgyy_int
    rw [hadd, hsub] at hint
    linarith
  have hCS : Gxy ^ 2 ≤ Gxx * Gyy := discriminant_le_of_quad_nonneg hGxx_nn hquad
  have hF_le_Gxy :
      (1 / 2 : ℝ) * (∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2) ≤ Gxy := by
    rw [← integral_const_mul]
    refine integral_mono (hF_int.const_mul (1 / 2)) hgeom_int fun p ↦ ?_
    have hsqF : (1 / 2 : ℝ) * berryCurvatureXY lam m p.1 p.2 ≤
        √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) := by
      rw [show (1 / 2 : ℝ) * berryCurvatureXY lam m p.1 p.2 =
        √((berryCurvatureXY lam m p.1 p.2 / 2) ^ 2) by
          rw [Real.sqrt_sq (div_nonneg (berryCurvatureXY_pos hlam hm p.1 p.2).le zero_le_two)]
          ring]
      exact Real.sqrt_le_sqrt (quantumMetric_prod_ge_berryCurvature_sq hm lam p.1 p.2)
    calc (1 / 2 : ℝ) * (berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2)
        = ((1 / 2 : ℝ) * berryCurvatureXY lam m p.1 p.2) * ‖v p‖ ^ 2 := by ring
      _ ≤ √(quantumMetricXX lam m p.1 p.2 * quantumMetricYY lam m p.1 p.2) * ‖v p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsqF (sq_nonneg _)
  have hF_nn : 0 ≤ (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun p ↦
      mul_nonneg (berryCurvatureXY_pos hlam hm p.1 p.2).le (sq_nonneg _))
  have hGxx_le : Gxx ≤ ∫ p : ℝ × ℝ,
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) :=
    integral_mono hgxx_int hx fun p ↦ by
      rw [covarDispersionX_eq_metric]
      linarith [sq_nonneg ‖deriv (fun x ↦ v (x, p.2)) p.1 +
        I * (berryConnX lam m p.1 p.2 : ℂ) * v p‖]
  have hGyy_le : Gyy ≤ ∫ p : ℝ × ℝ,
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) :=
    integral_mono hgyy_int hy fun p ↦ by
      rw [covarDispersionY_eq_metric]
      linarith [sq_nonneg ‖deriv (fun y ↦ v (p.1, y)) p.2 +
        I * (berryConnY lam m p.1 p.2 : ℂ) * v p‖]
  have hnum_sq : ((1 / 2 : ℝ) * ∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2) ^ 2 ≤
      (∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)) *
      (∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)) := by
    calc ((1 / 2 : ℝ) * ∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2) ^ 2
        ≤ Gxy ^ 2 := sq_le_sq' (by linarith) hF_le_Gxy
      _ ≤ Gxx * Gyy := hCS
      _ ≤ _ := mul_le_mul hGxx_le hGyy_le hGyy_nn (le_trans hGxx_nn hGxx_le)
  rw [anyonDispersionX_apply, anyonDispersionY_apply, div_pow, div_mul_div_comm, ← sq]
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hnorm)).mpr hnum_sq

/-- Strict positivity of `anyonDispersionX lam m v * anyonDispersionY lam m v` for EVERY fixed
nonzero `C¹` compactly supported envelope `v` (`0 ≤ λ`, `0 < m`). -/
theorem anyonDispersion_prod_pos_of_smooth {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ 1 v) (hcs : HasCompactSupport v) (hne : ∃ p, v p ≠ 0) :
    0 < anyonNormSq v ∧ 0 < anyonDispersionX lam m v * anyonDispersionY lam m v := by
  obtain ⟨v', hv'_cont, hv'⟩ := contDiff_one_iff_hasFDerivAt.mp hv
  have hdx : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ v (x, p.2)) p.1) = fun p ↦ v' p (1, 0) := by
    ext p
    simpa [Function.comp_def] using ((hv' p).comp p.1
      ((hasDerivAt_id p.1).hasFDerivAt.prodMk
        (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt.deriv
  have hdy : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ v (p.1, y)) p.2) = fun p ↦ v' p (0, 1) := by
    ext p
    simpa [Function.comp_def] using ((hv' p).comp p.2
      ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
        (hasDerivAt_id p.2).hasFDerivAt)).hasDerivAt.deriv
  have hcx : Continuous fun p : ℝ × ℝ ↦ deriv (fun x ↦ v (x, p.2)) p.1 := by
    rw [hdx]; exact hv'_cont.clm_apply continuous_const
  have hcy : Continuous fun p : ℝ × ℝ ↦ deriv (fun y ↦ v (p.1, y)) p.2 := by
    rw [hdy]; exact hv'_cont.clm_apply continuous_const
  have hv_cont : Continuous v := hv.continuous
  have hcovX_cont : Continuous fun p : ℝ × ℝ ↦
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) := by
    simp_rw [covarDispersionX_eq_metric]
    exact ((hcx.add ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_berryConnX hm))).mul hv_cont)).norm.pow 2).add
      ((continuous_quantumMetricXX hm).mul (hv_cont.norm.pow 2))
  have hcovY_cont : Continuous fun p : ℝ × ℝ ↦
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) := by
    simp_rw [covarDispersionY_eq_metric]
    exact ((hcy.add ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_berryConnY hm))).mul hv_cont)).norm.pow 2).add
      ((continuous_quantumMetricYY hm).mul (hv_cont.norm.pow 2))
  have hsupp_dx : ∀ p : ℝ × ℝ, p ∉ tsupport v → deriv (fun x ↦ v (x, p.2)) p.1 = 0 := fun p hp ↦
    ((hasDerivAt_const p.1 (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds hp] with x hx
      exact image_eq_zero_of_notMem_tsupport hx)).deriv
  have hsupp_dy : ∀ p : ℝ × ℝ, p ∉ tsupport v → deriv (fun y ↦ v (p.1, y)) p.2 = 0 := fun p hp ↦
    ((hasDerivAt_const p.2 (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hp] with y hy
      exact image_eq_zero_of_notMem_tsupport hy)).deriv
  have hcs_x : HasCompactSupport fun p : ℝ × ℝ ↦
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) :=
    HasCompactSupport.of_support_subset_isCompact hcs fun p hp ↦ by
      by_contra hnot
      have hvp := image_eq_zero_of_notMem_tsupport hnot; have hdxp := hsupp_dx p hnot
      simp only [Function.mem_support, covarDispersionX_eq_metric, hvp, hdxp, mul_zero, add_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, not_true_eq_false] at hp
  have hcs_y : HasCompactSupport fun p : ℝ × ℝ ↦
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) :=
    HasCompactSupport.of_support_subset_isCompact hcs fun p hp ↦ by
      by_contra hnot
      have hvp := image_eq_zero_of_notMem_tsupport hnot; have hdyp := hsupp_dy p hnot
      simp only [Function.mem_support, covarDispersionY_eq_metric, hvp, hdyp, mul_zero, add_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, not_true_eq_false] at hp
  have hcs_n : HasCompactSupport fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2 :=
    HasCompactSupport.of_support_subset_isCompact hcs fun p hp ↦ by
      by_contra hnot; simp [image_eq_zero_of_notMem_tsupport hnot] at hp
  have hx := hcovX_cont.integrable_of_hasCompactSupport (μ := volume) hcs_x
  have hy := hcovY_cont.integrable_of_hasCompactSupport (μ := volume) hcs_y
  have hn : Integrable (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2) :=
    (hv_cont.norm.pow 2).integrable_of_hasCompactSupport hcs_n
  obtain ⟨p₀, hp₀⟩ := hne
  have hnorm_pos : 0 < anyonNormSq v := by
    rw [anyonNormSq_apply]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := p₀) (by fun_prop) hn
      (fun _ ↦ sq_nonneg _) (by simp [hp₀])
  have hF_int := integrable_bounded_mul ((lam + 1) / m ^ 2) (continuous_berryCurvatureXY hm)
    (fun p ↦ (berryCurvatureXY_pos hlam hm p.1 p.2).le)
    (fun p ↦ berryCurvatureXY_le hlam hm p.1 p.2) hn
  have hF_pos : 0 < ∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := p₀)
      ((continuous_berryCurvatureXY hm).mul (by fun_prop)) hF_int
      (fun p ↦ mul_nonneg (berryCurvatureXY_pos hlam hm p.1 p.2).le (sq_nonneg _))
      (mul_ne_zero (berryCurvatureXY_pos hlam hm p₀.1 p₀.2).ne' (by simp [hp₀]))
  have hlb := anyonDispersion_prod_ge_berryCurvature hlam hm hx hy hn hnorm_pos
  have hsq_pos : 0 < ((1 / 2 : ℝ) * (∫ p : ℝ × ℝ, berryCurvatureXY lam m p.1 p.2 * ‖v p‖ ^ 2) /
      anyonNormSq v) ^ 2 := by positivity
  exact ⟨hnorm_pos, lt_of_lt_of_le hsq_pos hlb⟩

private lemma re_I_mul_ofReal_cross (A a b : ℝ) :
    (I * (A : ℂ) * ((starRingEnd ℂ) (a : ℂ) * (b : ℂ) -
      (a : ℂ) * (starRingEnd ℂ) (b : ℂ))).re = 0 := by simp [Complex.conj_ofReal]

private lemma berryConnX_sq_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    berryConnX lam m px py ^ 2 ≤ (lam + 1) ^ 2 / m ^ 2 := by
  rw [berryConnX_apply, ← sq_abs, abs_div]
  let E := energy2D m px py
  have hE : 0 < E := energy2D_pos hm px py; have hmE : m ≤ E := le_energy2D hm.le px py
  have hE0 : E ≠ 0 := hE.ne'; have hm0 : m ≠ 0 := hm.ne'
  have hEadd : 0 < E + m := energy2D_add_pos hm px py; have hEadd0 : E + m ≠ 0 := hEadd.ne'
  rw [abs_of_pos (by positivity : 0 < E * m * (E + m))]
  have hpyE : |py| ≤ E := by
    have hsq : py ^ 2 ≤ E ^ 2 := by rw [energy2D_sq]; nlinarith [sq_nonneg m, sq_nonneg px]
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hE.le] using Real.sqrt_le_sqrt hsq
  have hnum : |-(E * lam + m) * py| ≤ (lam + 1) * E * (E + m) := by
    rw [show -(E * lam + m) * py = -((E * lam + m) * py) by ring, abs_neg, abs_mul,
      abs_of_pos (by nlinarith : 0 < E * lam + m)]
    exact mul_le_mul (by nlinarith) (by linarith) (abs_nonneg _) (by positivity)
  have habs : |-(E * lam + m) * py| / (E * m * (E + m)) ≤ (lam + 1) / m :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)
  calc (|-(E * lam + m) * py| / (E * m * (E + m))) ^ 2 ≤ ((lam + 1) / m) ^ 2 := by gcongr
    _ = (lam + 1) ^ 2 / m ^ 2 := by ring

private lemma berryConnY_sq_le {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    berryConnY lam m px py ^ 2 ≤ (lam + 1) ^ 2 / m ^ 2 := by
  rw [berryConnY_apply, ← sq_abs, abs_div]
  let E := energy2D m px py
  have hE : 0 < E := energy2D_pos hm px py; have hmE : m ≤ E := le_energy2D hm.le px py
  have hE0 : E ≠ 0 := hE.ne'; have hm0 : m ≠ 0 := hm.ne'
  have hEadd : 0 < E + m := energy2D_add_pos hm px py; have hEadd0 : E + m ≠ 0 := hEadd.ne'
  rw [abs_of_pos (by positivity : 0 < E * m * (E + m))]
  have hpxE : |px| ≤ E := by
    have hsq : px ^ 2 ≤ E ^ 2 := by rw [energy2D_sq]; nlinarith [sq_nonneg m, sq_nonneg py]
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hE.le] using Real.sqrt_le_sqrt hsq
  have hnum : |(E * lam + m) * px| ≤ (lam + 1) * E * (E + m) := by
    rw [abs_mul, abs_of_pos (by nlinarith : 0 < E * lam + m)]
    exact mul_le_mul (by nlinarith) (by linarith) (abs_nonneg _) (by positivity)
  have habs : |(E * lam + m) * px| / (E * m * (E + m)) ≤ (lam + 1) / m :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)
  calc (|(E * lam + m) * px| / (E * m * (E + m))) ^ 2 ≤ ((lam + 1) / m) ^ 2 := by gcongr
    _ = (lam + 1) ^ 2 / m ^ 2 := by ring

private lemma integrable_prod_shift (f g : ℝ → ℝ) (a b c d R : ℝ) (hR : 0 < R)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : ∀ x, x ∉ Icc a b → f x = 0) (hg_supp : ∀ y, y ∉ Icc c d → g y = 0) :
    Integrable fun p : ℝ × ℝ ↦ f ((p.1 - R) / R) * g p.2 := by
  have hcf : HasCompactSupport fun x : ℝ ↦ f ((x - R) / R) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := R * a + R) (b := R * b + R)) fun x hx ↦ by
        by_contra hnot
        have : (x - R) / R ∉ Icc a b := fun ⟨h1, h2⟩ ↦ hnot
          ⟨by linarith [(le_div_iff₀ hR).mp h1], by linarith [(div_le_iff₀ hR).mp h2]⟩
        simp [hf_supp _ this] at hx
  have hcg : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c) (b := d))
      fun y hy ↦ by by_contra hnot; simp [hg_supp y hnot] at hy
  have hf_shift : Continuous fun x : ℝ ↦ f ((x - R) / R) :=
    hf_cont.comp ((continuous_id.sub continuous_const).div_const R)
  exact (hf_shift.integrable_of_hasCompactSupport hcf).mul_prod
    (hg_cont.integrable_of_hasCompactSupport hcg)

private lemma integral_prod_shift (f g : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ p : ℝ × ℝ, f ((p.1 - R) / R) * g p.2 = R * (∫ u : ℝ, f u) * ∫ y : ℝ, g y := by
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (fun x ↦ f ((x - R) / R)) g]
  have hs := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ f ((y - R) / R)) R
  simp only [add_sub_cancel_right] at hs
  have hm := Measure.integral_comp_mul_left (fun x : ℝ ↦ f (x / R)) R
  have hm' : ∫ u : ℝ, f u = R⁻¹ * ∫ y : ℝ, f (y / R) := by
    simpa [abs_of_pos hR, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne'] using hm
  have hy : ∫ y : ℝ, f (y / R) = R * ∫ u : ℝ, f u := by
    rw [hm', ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [← hs, hy]

private lemma shiftedBump_potX_le {lam m R : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (hR : 0 < R)
    {p : ℝ × ℝ} (hp : p ∈ Icc (R / 2) ((3 / 2) * R) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    quantumMetricXX lam m p.1 p.2 + berryConnX lam m p.1 p.2 ^ 2 ≤
      (2 * (lam + 1) * (m ^ 2 + 1 / 4) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2) / R ^ 2 := by
  rcases hp with ⟨hp1, hp2⟩; let E := energy2D m p.1 p.2
  have hE : 0 < E := energy2D_pos hm p.1 p.2; have hmE : m ≤ E := le_energy2D hm.le p.1 p.2
  have hE0 : E ≠ 0 := hE.ne'; have hm0 : m ≠ 0 := hm.ne'
  have hEadd : 0 < E + m := energy2D_add_pos hm p.1 p.2; have hEadd0 : E + m ≠ 0 := hEadd.ne'
  have hRE : R ^ 2 / 4 ≤ E ^ 2 := by
    have := energy2D_sq m p.1 p.2; nlinarith [hp1.1, sq_nonneg m, sq_nonneg p.2]
  have hpy2 : p.2 ^ 2 ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← sq_abs p.2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp2) 2
  have hlamE : lam * E ^ 2 + m ^ 2 ≤ (lam + 1) * E ^ 2 := by nlinarith
  have hg : quantumMetricXX lam m p.1 p.2 ≤ 2 * (lam + 1) * (m ^ 2 + 1 / 4) / (m ^ 2 * R ^ 2) := by
    rw [quantumMetricXX_apply]
    calc (lam * E ^ 2 + m ^ 2) * (m ^ 2 + p.2 ^ 2) / (2 * m ^ 2 * E ^ 4)
        ≤ ((lam + 1) * E ^ 2) * (m ^ 2 + 1 / 4) / (2 * m ^ 2 * E ^ 4) := by gcongr
      _ = (lam + 1) * (m ^ 2 + 1 / 4) / (2 * m ^ 2 * E ^ 2) := by field_simp
      _ ≤ (lam + 1) * (m ^ 2 + 1 / 4) / (2 * m ^ 2 * (R ^ 2 / 4)) := by gcongr
      _ = 2 * (lam + 1) * (m ^ 2 + 1 / 4) / (m ^ 2 * R ^ 2) := by ring
  have hAx : berryConnX lam m p.1 p.2 ^ 2 ≤ (lam + 1) ^ 2 / (m ^ 2 * R ^ 2) := by
    rw [berryConnX_apply, ← sq_abs, abs_div, abs_of_pos (by positivity : 0 < E * m * (E + m))]
    have hR_E : R / 2 ≤ E := by
      have hsq : (R / 2) ^ 2 ≤ E ^ 2 := by linarith
      rw [← abs_of_pos (by positivity : 0 < R / 2), ← abs_of_pos hE, ← sq_le_sq]; exact hsq
    have hnum : |-(E * lam + m) * p.2| ≤ (lam + 1) * E * (1 / 2) := by
      rw [show -(E * lam + m) * p.2 = -((E * lam + m) * p.2) by ring, abs_neg, abs_mul,
        abs_of_pos (by nlinarith : 0 < E * lam + m)]
      exact mul_le_mul (by nlinarith) (abs_le.mpr hp2) (abs_nonneg _) (by positivity)
    have habs : |-(E * lam + m) * p.2| / (E * m * (E + m)) ≤ (lam + 1) / (m * R) := by
      calc |-(E * lam + m) * p.2| / (E * m * (E + m))
          ≤ ((lam + 1) * E * (1 / 2)) / (E * m * (E + m)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((lam + 1) * E * (1 / 2)) / (E * m * (R / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith)
        _ = (lam + 1) / (m * R) := by field_simp [hR.ne']
    calc (|-(E * lam + m) * p.2| / (E * m * (E + m))) ^ 2
        ≤ ((lam + 1) / (m * R)) ^ 2 := by gcongr
      _ = (lam + 1) ^ 2 / (m ^ 2 * R ^ 2) := by ring
  linarith [show 2 * (lam + 1) * (m ^ 2 + 1 / 4) / (m ^ 2 * R ^ 2) +
      (lam + 1) ^ 2 / (m ^ 2 * R ^ 2) =
    (2 * (lam + 1) * (m ^ 2 + 1 / 4) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2) / R ^ 2 by ring]

private lemma shiftedBump_dispXY_le {lam m R : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφ_cc : tsupport φ ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hI0 : 0 < ∫ u : ℝ, φ u ^ 2) :
    let v : ℝ × ℝ → ℂ := fun p ↦ ((φ ((p.1 - R) / R) * φ p.2 : ℝ) : ℂ)
    anyonNormSq v = R * (∫ u : ℝ, φ u ^ 2) ^ 2 ∧
    anyonDispersionX lam m v ≤
      ((∫ u : ℝ, deriv φ u ^ 2) / (∫ u : ℝ, φ u ^ 2) +
        2 * (lam + 1) * (m ^ 2 + 1 / 4) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2) / R ^ 2 ∧
    anyonDispersionY lam m v ≤
      (∫ u : ℝ, deriv φ u ^ 2) / (∫ u : ℝ, φ u ^ 2) +
        (lam + 1) / (2 * m ^ 2) + (lam + 1) ^ 2 / m ^ 2 := by
  intro v
  have hφ_cont : Continuous φ := hφ1.continuous
  have hdφ_cont : Continuous (deriv φ) := hφ1.continuous_deriv_one
  have hφ_supp : ∀ u, u ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → φ u = 0 := fun u hu ↦
    eq_zero_of_not_mem_tsupport' hφ_cc hu
  have hdφ_supp : ∀ u, u ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → deriv φ u = 0 := fun u hu ↦
    derivR_eq_zero_of_not_mem_tsupport' hφ_cc hu
  have hv_supp_mem : ∀ p : ℝ × ℝ, v p ≠ 0 →
      p ∈ Icc (R / 2) ((3 / 2) * R) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun p hp ↦ by
    have h1 : φ ((p.1 - R) / R) ≠ 0 := fun hz ↦ hp (by simp [v, hz])
    have h2 : φ p.2 ≠ 0 := fun hz ↦ hp (by simp [v, hz])
    have hc1 := hφ_cc (subset_closure h1)
    exact ⟨⟨by linarith [(le_div_iff₀ hR).mp hc1.1],
      by linarith [(div_le_iff₀ hR).mp hc1.2]⟩, hφ_cc (subset_closure h2)⟩
  have hnorm_eq : anyonNormSq v = R * (∫ u : ℝ, φ u ^ 2) ^ 2 := by
    rw [anyonNormSq_apply]
    have hfn : (fun p : ℝ × ℝ ↦ ‖v p‖ ^ 2) = fun p ↦ φ ((p.1 - R) / R) ^ 2 * φ p.2 ^ 2 := by
      ext p; simp [v, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hfn, integral_prod_shift (fun u ↦ φ u ^ 2) (fun y ↦ φ y ^ 2) hR]; ring
  have hdx_pt : ∀ p : ℝ × ℝ, deriv (fun x ↦ v (x, p.2)) p.1 =
      ((R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2 : ℝ) : ℂ) := fun p ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - R) / R) R⁻¹ p.1 := by
      simpa using ((hasDerivAt_id p.1).sub_const R).div_const R
    have hd2 : HasDerivAt (fun x : ℝ ↦ φ ((x - R) / R) * φ p.2)
        (deriv φ ((p.1 - R) / R) * R⁻¹ * φ p.2) p.1 :=
      (HasDerivAt.comp p.1 (hφ1.differentiable_one _).hasDerivAt hd1).mul_const (φ p.2)
    simpa [mul_comm, mul_assoc, v] using hd2.ofReal_comp.deriv
  have hdy_pt : ∀ p : ℝ × ℝ, deriv (fun y ↦ v (p.1, y)) p.2 =
      ((φ ((p.1 - R) / R) * deriv φ p.2 : ℝ) : ℂ) := fun p ↦ by
    simpa [v] using ((hφ1.differentiable_one p.2).hasDerivAt.const_mul
      (φ ((p.1 - R) / R))).ofReal_comp.deriv
  have hcovX_eq : ∀ p : ℝ × ℝ,
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) =
        (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2 +
          (quantumMetricXX lam m p.1 p.2 + berryConnX lam m p.1 p.2 ^ 2) *
            (φ ((p.1 - R) / R) * φ p.2) ^ 2 := fun p ↦ by
    rw [covarDispersionX_apply, hdx_pt p]; dsimp [v]
    rw [re_I_mul_ofReal_cross, sub_zero, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hcovY_eq : ∀ p : ℝ × ℝ,
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) =
        (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2 +
          (quantumMetricYY lam m p.1 p.2 + berryConnY lam m p.1 p.2 ^ 2) *
            (φ ((p.1 - R) / R) * φ p.2) ^ 2 := fun p ↦ by
    rw [covarDispersionY_apply, hdy_pt p]; dsimp [v]
    rw [re_I_mul_ofReal_cross, sub_zero, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hvn_int : Integrable (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * φ p.2) ^ 2) := by
    rw [show (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * φ p.2) ^ 2) =
      fun p ↦ φ ((p.1 - R) / R) ^ 2 * φ p.2 ^ 2 from funext fun _ ↦ by ring]
    exact integrable_prod_shift (fun u ↦ φ u ^ 2) (fun u ↦ φ u ^ 2)
      (-(1 / 2)) (1 / 2) (-(1 / 2)) (1 / 2) R hR (by fun_prop) (by fun_prop)
      (fun u hu ↦ by simp [hφ_supp u hu]) (fun u hu ↦ by simp [hφ_supp u hu])
  have hvn_eq : ∫ p : ℝ × ℝ, (φ ((p.1 - R) / R) * φ p.2) ^ 2 = R * (∫ u : ℝ, φ u ^ 2) ^ 2 := by
    rw [show (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * φ p.2) ^ 2) = fun p ↦ ‖v p‖ ^ 2 by
      ext p; simp [v, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow], ← anyonNormSq_apply]
    exact hnorm_eq
  have hkinX_int : Integrable (fun p : ℝ × ℝ ↦ (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2) := by
    rw [show (fun p : ℝ × ℝ ↦ (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2) =
      fun p ↦ (R⁻¹ ^ 2 * deriv φ ((p.1 - R) / R) ^ 2) * φ p.2 ^ 2 from funext fun _ ↦ by ring]
    exact integrable_prod_shift (fun u ↦ R⁻¹ ^ 2 * deriv φ u ^ 2) (fun u ↦ φ u ^ 2)
      (-(1 / 2)) (1 / 2) (-(1 / 2)) (1 / 2) R hR
      (by fun_prop) (by fun_prop) (fun u hu ↦ by simp [hdφ_supp u hu])
      (fun u hu ↦ by simp [hφ_supp u hu])
  have hkinY_int : Integrable (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2) := by
    rw [show (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2) =
      fun p ↦ φ ((p.1 - R) / R) ^ 2 * deriv φ p.2 ^ 2 from funext fun _ ↦ by ring]
    exact integrable_prod_shift (fun u ↦ φ u ^ 2) (fun u ↦ deriv φ u ^ 2)
      (-(1 / 2)) (1 / 2) (-(1 / 2)) (1 / 2) R hR
      (by fun_prop) (by fun_prop) (fun u hu ↦ by simp [hφ_supp u hu])
      (fun u hu ↦ by simp [hdφ_supp u hu])
  have hkinX_eq : ∫ p : ℝ × ℝ, (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2 =
      R⁻¹ * (∫ u : ℝ, deriv φ u ^ 2) * (∫ u : ℝ, φ u ^ 2) := by
    rw [show (fun p : ℝ × ℝ ↦ (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2) =
        fun p ↦ (R⁻¹ ^ 2 * deriv φ ((p.1 - R) / R) ^ 2) * φ p.2 ^ 2 from funext fun _ ↦ by ring,
      integral_prod_shift (fun u ↦ R⁻¹ ^ 2 * deriv φ u ^ 2) (fun y ↦ φ y ^ 2) hR,
      integral_const_mul]; field_simp [hR.ne']
  have hkinY_eq : ∫ p : ℝ × ℝ, (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2 =
      R * (∫ u : ℝ, φ u ^ 2) * (∫ u : ℝ, deriv φ u ^ 2) := by
    rw [show (fun p : ℝ × ℝ ↦ (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2) =
        fun p ↦ φ ((p.1 - R) / R) ^ 2 * deriv φ p.2 ^ 2 from funext fun _ ↦ by ring,
      integral_prod_shift (fun u ↦ φ u ^ 2) (fun y ↦ deriv φ y ^ 2) hR]
  let Cpy : ℝ := (lam + 1) / (2 * m ^ 2) + (lam + 1) ^ 2 / m ^ 2
  have hcovX_int : Integrable (fun p : ℝ × ℝ ↦
      covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) := by
      simp_rw [hcovX_eq]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).add
        (((continuous_quantumMetricXX hm).add ((continuous_berryConnX hm).pow 2)).mul (by fun_prop))
    refine (hkinX_int.add (hvn_int.const_mul Cpy)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    have hnn : 0 ≤ covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) := by
      rw [covarDispersionX_eq_metric]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (quantumMetricXX_pos hlam hm p.1 p.2).le (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn, hcovX_eq p]
    change (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2 +
        (quantumMetricXX lam m p.1 p.2 + berryConnX lam m p.1 p.2 ^ 2) *
          (φ ((p.1 - R) / R) * φ p.2) ^ 2 ≤
      (R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2 + Cpy * (φ ((p.1 - R) / R) * φ p.2) ^ 2
    gcongr; exact add_le_add (quantumMetricXX_le hlam hm p.1 p.2) (berryConnX_sq_le hlam hm p.1 p.2)
  have hcovY_int : Integrable (fun p : ℝ × ℝ ↦
      covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) := by
      simp_rw [hcovY_eq]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).add
        (((continuous_quantumMetricYY hm).add ((continuous_berryConnY hm).pow 2)).mul (by fun_prop))
    refine (hkinY_int.add (hvn_int.const_mul Cpy)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    have hnn : 0 ≤ covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) := by
      rw [covarDispersionY_eq_metric]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (quantumMetricYY_pos hlam hm p.1 p.2).le (sq_nonneg _))
    rw [Real.norm_of_nonneg hnn, hcovY_eq p]
    change (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2 +
        (quantumMetricYY lam m p.1 p.2 + berryConnY lam m p.1 p.2 ^ 2) *
          (φ ((p.1 - R) / R) * φ p.2) ^ 2 ≤
      (φ ((p.1 - R) / R) * deriv φ p.2) ^ 2 + Cpy * (φ ((p.1 - R) / R) * φ p.2) ^ 2
    gcongr; exact add_le_add (quantumMetricYY_le hlam hm p.1 p.2) (berryConnY_sq_le hlam hm p.1 p.2)
  refine ⟨hnorm_eq, ?_, ?_⟩
  · rw [anyonDispersionX_apply, hnorm_eq]
    let Cpx := (2 * (lam + 1) * (m ^ 2 + 1 / 4) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2) / R ^ 2
    have hmono :
        ∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1) ≤
          R⁻¹ * (∫ u : ℝ, deriv φ u ^ 2) * (∫ u : ℝ, φ u ^ 2) +
            Cpx * (R * (∫ u : ℝ, φ u ^ 2) ^ 2) := by
      calc ∫ p : ℝ × ℝ, covarDispersionX lam m p.1 p.2 (v p) (deriv (fun x ↦ v (x, p.2)) p.1)
          ≤ ∫ p : ℝ × ℝ, ((R⁻¹ * deriv φ ((p.1 - R) / R) * φ p.2) ^ 2 +
              Cpx * (φ ((p.1 - R) / R) * φ p.2) ^ 2) := by
            refine integral_mono hcovX_int (hkinX_int.add (hvn_int.const_mul Cpx)) fun p ↦ ?_
            rw [hcovX_eq p]
            by_cases hv0 : v p = 0
            · have h1 : φ ((p.1 - R) / R) * φ p.2 = 0 := by simpa [v] using hv0
              simp [h1]
            · gcongr; exact shiftedBump_potX_le hlam hm hR (hv_supp_mem p hv0)
        _ = _ := by
            rw [integral_add hkinX_int (hvn_int.const_mul Cpx), hkinX_eq,
              integral_const_mul, hvn_eq]
    calc _ ≤ (R⁻¹ * (∫ u : ℝ, deriv φ u ^ 2) * (∫ u : ℝ, φ u ^ 2) +
            Cpx * (R * (∫ u : ℝ, φ u ^ 2) ^ 2)) / (R * (∫ u : ℝ, φ u ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hmono (by positivity)
      _ = _ := by dsimp [Cpx]; field_simp [hR.ne', hI0.ne']; ring
  · rw [anyonDispersionY_apply, hnorm_eq]
    have hmono :
        ∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2) ≤
          R * (∫ u : ℝ, φ u ^ 2) * (∫ u : ℝ, deriv φ u ^ 2) +
            Cpy * (R * (∫ u : ℝ, φ u ^ 2) ^ 2) := by
      calc ∫ p : ℝ × ℝ, covarDispersionY lam m p.1 p.2 (v p) (deriv (fun y ↦ v (p.1, y)) p.2)
          ≤ ∫ p : ℝ × ℝ, ((φ ((p.1 - R) / R) * deriv φ p.2) ^ 2 +
              Cpy * (φ ((p.1 - R) / R) * φ p.2) ^ 2) := by
            refine integral_mono hcovY_int (hkinY_int.add (hvn_int.const_mul Cpy)) fun p ↦ ?_
            rw [hcovY_eq p]; gcongr
            exact add_le_add (quantumMetricYY_le hlam hm p.1 p.2) (berryConnY_sq_le hlam hm p.1 p.2)
        _ = _ := by
            rw [integral_add hkinY_int (hvn_int.const_mul Cpy), hkinY_eq,
              integral_const_mul, hvn_eq]
    calc _ ≤ (R * (∫ u : ℝ, φ u ^ 2) * (∫ u : ℝ, deriv φ u ^ 2) +
            Cpy * (R * (∫ u : ℝ, φ u ^ 2) ^ 2)) / (R * (∫ u : ℝ, φ u ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hmono (by positivity)
      _ = _ := by dsimp [Cpy]; field_simp [hR.ne', hI0.ne']; ring

/-- **Repaired Unrestricted Non-Radial Global Infimum Witness**: for ALL `0 ≤ λ`, `0 < m`, and
`0 < ε`, the shifted anisotropic product bump `v_R(px, py) = φ((px - R) / R) φ(py)` yields
`anyonDispersionX lam m v_R * anyonDispersionY lam m v_R < ε`. -/
theorem exists_smooth_anyonDispersion_prod_lt {lam m ε : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (hε : 0 < ε) :
    ∃ v : ℝ × ℝ → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ 0 < anyonNormSq v ∧
      anyonDispersionX lam m v * anyonDispersionY lam m v < ε := by
  obtain ⟨φ, hφ_smooth, hφ_cc, hφ_val⟩ :=
    exists_smooth_bump_Icc' (-(1 / 2 : ℝ)) (1 / 2) 0 (by norm_num) (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_cs : HasCompactSupport (fun u ↦ φ u ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))
      fun u hu ↦ hφ_cc (subset_closure (by simpa using hu))
  let I0 : ℝ := ∫ u : ℝ, φ u ^ 2; let I1 : ℝ := ∫ u : ℝ, deriv φ u ^ 2
  have hI0_pos : 0 < I0 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop)
      ((by fun_prop : Continuous fun u ↦ φ u ^ 2).integrable_of_hasCompactSupport hφ_cs)
      (fun _ ↦ sq_nonneg _) (by simp [hφ_val])
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ sq_nonneg _
  let CX : ℝ := I1 / I0 + 2 * (lam + 1) * (m ^ 2 + 1 / 4) / m ^ 2 + (lam + 1) ^ 2 / m ^ 2
  let CY : ℝ := I1 / I0 + (lam + 1) / (2 * m ^ 2) + (lam + 1) ^ 2 / m ^ 2
  have hCX_pos : 0 < CX := by dsimp [CX]; positivity
  have hCY_pos : 0 < CY := by dsimp [CY]; positivity
  let R : ℝ := max 2 (√(CX * CY / ε) + 1)
  have hR_pos : 0 < R := by linarith [le_max_left 2 (√(CX * CY / ε) + 1)]
  let v : ℝ × ℝ → ℂ := fun p ↦ ((φ ((p.1 - R) / R) * φ p.2 : ℝ) : ℂ)
  have hv_smooth : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp
    ((hφ_smooth.comp ((contDiff_fst.sub contDiff_const).div_const R)).mul
      (hφ_smooth.comp contDiff_snd))
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := R / 2) (b := (3 / 2) * R)).prod
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))) fun p hp ↦ by
      have hne0 : v p ≠ 0 := hp
      have hp1 : φ ((p.1 - R) / R) ≠ 0 := fun hz ↦ hne0 (by simp [v, hz])
      have hp2 : φ p.2 ≠ 0 := fun hz ↦ hne0 (by simp [v, hz])
      have hc1 := hφ_cc (subset_closure hp1)
      have hc2 := hφ_cc (subset_closure hp2)
      exact ⟨⟨by linarith [(le_div_iff₀ hR_pos).mp hc1.1],
        by linarith [(div_le_iff₀ hR_pos).mp hc1.2]⟩, hc2⟩
  obtain ⟨hnorm_eq, hx_le, hy_le⟩ := shiftedBump_dispXY_le hlam hm hR_pos hφ1 hφ_cc hI0_pos
  have hnorm_pos : 0 < anyonNormSq v := by rw [hnorm_eq]; positivity
  have hR_gt : √(CX * CY / ε) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR2_gt : CX * CY / ε < R ^ 2 := by
    calc CX * CY / ε = √(CX * CY / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (CX * CY / ε)]) hR_gt
  have hC_lt : (CX / R ^ 2) * CY < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    rw [div_lt_iff₀ hε] at hR2_gt; linarith
  have hmul := mul_le_mul hx_le hy_le (anyonDispersionY_nonneg hlam hm v) (by positivity)
  exact ⟨v, hv_smooth, hv_cs, hnorm_pos, by linarith⟩

/-- **Repaired Unrestricted Global Infimum (`sInf = 0`)**: for ALL `0 ≤ λ` and `0 < m`, the
infimum of `anyonDispersionX lam m v * anyonDispersionY lam m v` over all smooth compactly
supported nonzero momentum envelopes `v : ℝ × ℝ → ℂ` equals `0`. -/
theorem sInf_anyonDispersion_prod_eq_zero {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) :
    sInf { r : ℝ | ∃ v : ℝ × ℝ → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      0 < anyonNormSq v ∧ r = anyonDispersionX lam m v * anyonDispersionY lam m v } = 0 := by
  set S : Set ℝ :=
    { r : ℝ | ∃ v : ℝ × ℝ → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      0 < anyonNormSq v ∧ r = anyonDispersionX lam m v * anyonDispersionY lam m v }
  have hne : S.Nonempty := by
    obtain ⟨v, hv, hcs, hn, _⟩ := exists_smooth_anyonDispersion_prod_lt hlam hm zero_lt_one
    exact ⟨_, v, hv, hcs, hn, rfl⟩
  have hbdd : BddBelow S := ⟨0, fun r ⟨v, _, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (anyonDispersionX_nonneg hlam hm v) (anyonDispersionY_nonneg hlam hm v)⟩
  refine le_antisymm ?_ (le_csInf hne fun r ⟨v, _, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (anyonDispersionX_nonneg hlam hm v) (anyonDispersionY_nonneg hlam hm v))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hcs, hn, hlt⟩ := exists_smooth_anyonDispersion_prod_lt hlam hm hε
  exact (csInf_le hbdd ⟨v, hv, hcs, hn, rfl⟩).trans hlt.le |>.trans (by linarith)

/-- **Standing-Hypothesis Non-Vacuity**: explicit joint instantiation of physical parameters
`0 < λ < 1, 0 < m, 0 < d, 0 < Θ`, unit Jackiw-Nair anyon spinor solving both dynamical and
subsidiary constraints, and nontrivial smooth compactly supported radial and non-radial test
envelopes with strictly positive norms and dispersions. -/
theorem standing_hypotheses_nonempty :
    ∃ (lam m d Θ : ℝ) (v_rad : ℝ → ℂ) (v₁ v₂ : ℝ × ℝ → ℂ),
      0 < lam ∧ lam < 1 ∧ 0 < m ∧ 0 < d ∧ 0 < Θ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ‖anyonSpinor lam m p‖ = 1) ∧
      (∀ px py n a,
        pDotKPlusJ lam m px py (anyonWavefunction lam m px py) n a +
          ((m * (1 - lam) : ℝ) : ℂ) * anyonWavefunction lam m px py n a = 0) ∧
      (∀ px py n, subsidiaryConstraint lam m px py (anyonWavefunction lam m px py) n = 0) ∧
      ContDiff ℝ ∞ v_rad ∧ tsupport v_rad ⊆ Icc 1 3 ∧ (∃ q, v_rad q ≠ 0) ∧
      ContDiff ℝ ∞ v₁ ∧ HasCompactSupport v₁ ∧
      (∀ px py : ℝ, v₁ (px, py) = v_rad √(px ^ 2 + py ^ 2)) ∧
      0 < anyonNormSq v₁ ∧ 0 < anyonDispersionX lam m v₁ * anyonDispersionY lam m v₁ ∧
      ContDiff ℝ ∞ v₂ ∧ HasCompactSupport v₂ ∧ v₂ (2, 0) ≠ v₂ (-2, 0) ∧
      0 < anyonNormSq v₂ ∧ 0 < anyonDispersionX lam m v₂ * anyonDispersionY lam m v₂ := by
  obtain ⟨ψ, hψ_smooth, hψ_cc, hψ_val⟩ := exists_smooth_bump_Icc' 1 3 2 (by norm_num) (by norm_num)
  let v_rad : ℝ → ℂ := fun u ↦ (ψ u : ℂ)
  have hvr_sm : ContDiff ℝ ∞ v_rad := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hvr_supp : tsupport v_rad ⊆ Icc 1 3 := (closure_minimal
    (fun x hx ↦ subset_closure (by simpa [v_rad] using hx)) isClosed_closure).trans hψ_cc
  have hvr_ne : ∃ q, v_rad q ≠ 0 := ⟨2, by simp [v_rad, hψ_val]⟩
  let v₁ : ℝ × ℝ → ℂ := radialExtension v_rad
  obtain ⟨hv1_sm, hv1_cs⟩ := contDiff_radialExtension zero_lt_one hvr_sm hvr_supp
  obtain ⟨hv1_norm, hv1_prod⟩ := anyonDispersion_prod_pos_of_smooth (by norm_num : (0 : ℝ) ≤ 1 / 2)
    zero_lt_one (hv1_sm.of_le (by simp)) hv1_cs ⟨(2, 0), by simp [v_rad, hψ_val]⟩
  obtain ⟨φ, hφ_smooth, hφ_cc, hφ_val⟩ :=
    exists_smooth_bump_Icc' (-(1 / 2 : ℝ)) (1 / 2) 0 (by norm_num) (by norm_num)
  let v₂ : ℝ × ℝ → ℂ := fun p ↦ ((φ ((p.1 - 2) / 2) * φ p.2 : ℝ) : ℂ)
  have hv2_sm : ContDiff ℝ ∞ v₂ := Complex.ofRealCLM.contDiff.comp
    ((hφ_smooth.comp ((contDiff_fst.sub contDiff_const).div_const 2)).mul
      (hφ_smooth.comp contDiff_snd))
  have hv2_cs : HasCompactSupport v₂ :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (1 : ℝ)) (b := 3)).prod
        (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)))
      fun p hp ↦ by
        have hne0 : v₂ p ≠ 0 := hp
        have hp1 : φ ((p.1 - 2) / 2) ≠ 0 := fun hz ↦ hne0 (by simp [v₂, hz])
        have hp2 : φ p.2 ≠ 0 := fun hz ↦ hne0 (by simp [v₂, hz])
        have hc1 := hφ_cc (subset_closure hp1)
        have hc2 := hφ_cc (subset_closure hp2)
        exact ⟨⟨by linarith [hc1.1], by linarith [hc1.2]⟩, hc2⟩
  have hv2_20 : v₂ (2, 0) = 1 := by simp [v₂, hφ_val]
  have hv2_n20 : v₂ (-2, 0) = 0 := by
    have h0 : φ ((-2 - 2) / 2) = 0 := eq_zero_of_not_mem_tsupport' hφ_cc (by norm_num)
    simp [v₂, h0]
  have hv2_asym : v₂ (2, 0) ≠ v₂ (-2, 0) := by rw [hv2_20, hv2_n20]; norm_num
  obtain ⟨hv2_norm, hv2_prod⟩ := anyonDispersion_prod_pos_of_smooth (by norm_num : (0 : ℝ) ≤ 1 / 2)
    zero_lt_one (hv2_sm.of_le (by simp)) hv2_cs ⟨(2, 0), by simp [hv2_20]⟩
  exact ⟨1 / 2, 1, 1, 1, v_rad, v₁, v₂, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    zero_lt_one, fun p ↦ anyonSpinor_norm (by norm_num) zero_lt_one p,
    fun px py n a ↦ anyonWavefunction_jackiwNair (by norm_num) zero_lt_one px py n a,
    fun px py n ↦ anyonWavefunction_subsidiary (by norm_num) zero_lt_one px py n,
    hvr_sm, hvr_supp, hvr_ne, hv1_sm, hv1_cs, fun px py ↦ radialExtension_apply v_rad (px, py),
    hv1_norm, hv1_prod, hv2_sm, hv2_cs, hv2_asym, hv2_norm, hv2_prod⟩

end Papers.arxiv_2107_09342

end

end
