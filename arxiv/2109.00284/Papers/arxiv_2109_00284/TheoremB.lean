module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.PartialLinearizationApprox
public import Papers.arxiv_2109_00284.LogChartDulacExpansion
public import Papers.arxiv_2109_00284.TheoremA
public import Papers.arxiv_2109_00284.AdmissibleExamples

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Dulac Linearization (`Theorem B`) and Homological Equations (`Lemma 4.4`)

Formalizes invariance of standard quadratic germs, **Lemma 4.4** (`prop:homological equation`),
**Theorem B**, parabolicity for nontrivial germs, the Schröder $z$-chart corollary (`eq:lineralog`),
real-Dulac counterexample, and joint non-vacuity witness for *Linearization of complex
hyperbolic Dulac germs* (`arXiv:2109.00284`), under standard Lean axioms.

## Source correspondence
* Section 2.2 (`main.tex`, lines 406–422, `Theorem B`).
* Section 4.2 (`main.tex`, lines 1180–1421).

## Formalization notes
* `main.tex:415, 1420` (Theorem B, real-Dulac invariance): `koenigsLimit` need not preserve
  `stdQuadDomain C' ∩ {im = 0}`; see `theorem_B_real_counterexample` and
  `README.md#formalization-notes`.
-/

public section
noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Invariance of Standard Quadratic Germs and Dulac-to-Log-Scale Reduction -/

private lemma domainTail_stdQuadDomain_self {C : ℝ} (hC : 0 < C) :
    domainTail (stdQuadDomain C) C = stdQuadDomain C :=
  Subset.antisymm (fun _ h ↦ (mem_domainTail_iff.mp h).1)
    fun _ h ↦ mem_domainTail_iff.mpr ⟨h, ((mem_stdQuadDomain_iff hC).mp h).1.le⟩

private lemma ofReal_mem_stdQuadDomain {C x : ℝ} (hC : 0 < C) (hx : C < x) :
    (x : ℂ) ∈ stdQuadDomain C := by
  have := hC.trans hx; rw [mem_stdQuadDomain_iff hC, stdQuadHalfWidth_def, ofReal_im, abs_zero,
    ofReal_re]; exact ⟨hx, mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith only [hC, hx]))⟩

private lemma norm_complexLogScale_one_zero {ζ : ℂ} (hnorm : 0 < ‖ζ‖) :
    ‖complexLogScale 1 0 ζ‖ = (‖ζ‖ ^ 2)⁻¹ := by
  rw [complexLogScale_zero, show -((1 + (1 : ℝ) : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, Real.rpow_neg hnorm.le, ← Real.rpow_natCast]; norm_num

private lemma evalTrunc_sub_affine_isLittleO_one {C : ℝ} (hC : 0 < C) (t : ComplexDulacSeries)
    (ν : ℝ) : (fun ζ ↦ t.evalTrunc ν ζ - ((t.linCoeff : ℂ) * ζ + t.constCoeff)) =o[
      domainFilter (stdQuadDomain C)] fun _ : ℂ ↦ (1 : ℝ) :=
  (((finset_sum_isLittleO (t.supportLE ν) _ fun γ hγ ↦ stdQuad_poly_mul_exp_isLittleO_exp hC
    (t.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1) _).congr'
    .rfl (.of_forall fun _ ↦ show Complex.exp (-(0 : ℝ) * _) = (1 : ℂ) by simp)).trans_isBigO
    (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)).congr' (.of_forall fun ζ ↦ by
      dsimp only; rw [ComplexDulacSeries.evalTrunc_def]; ring) .rfl

private lemma stdQuad_exp_neg_isLittleO_complexLogScale {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    (fun ζ ↦ Complex.exp (-(δ : ℂ) * ζ)) =o[domainFilter (stdQuadDomain C)]
      complexLogScale 1 0 := by
  rcases stdQuadDomain_norm_le hC with ⟨K, _, hK⟩; rw [Asymptotics.isLittleO_iff]; intro c hc
  have ht : Tendsto (fun x : ℝ ↦ K ^ 2 * (x ^ 4 * Real.exp (-δ * x))) atTop (𝓝 0) := by
    simpa only [mul_zero, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 δ hδ).const_mul (K ^ 2)
  rcases eventually_atTop.mp ((tendsto_order.mp ht).2 c hc) with ⟨R₀, hR₀⟩
  refine eventually_domainFilter_iff.mpr ⟨max (max C 1) R₀, fun ζ hζ hζR ↦ ?_⟩
  have hre1 : 1 ≤ ζ.re := (le_max_right C 1).trans ((le_max_left _ _).trans hζR)
  have hnorm : 0 < ‖ζ‖ := (zero_lt_one.trans_le hre1).trans_le (Complex.re_le_norm ζ)
  rw [norm_complexLogScale_one_zero hnorm, Complex.norm_exp,
    show (-(δ : ℂ) * ζ).re = -δ * ζ.re by simp [Complex.mul_re], le_mul_inv_iff₀ (pow_pos hnorm 2)]
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm.le (hK ζ hζ hre1) 2)
    (Real.exp_pos _).le).trans_eq (by ring)).trans (hR₀ ζ.re ((le_max_right _ _).trans hζR)).le

/-- Any hyperbolic Dulac map on `stdQuadDomain C` satisfies
`f ζ - (ζ + s.constCoeff) = o(complexLogScale 1 0)` along `domainFilter (stdQuadDomain C)`. -/
theorem hasDulacExpansionOn_isLittleO_complexLogScale {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) :
    (fun ζ ↦ f ζ - (ζ + s.constCoeff)) =o[domainFilter (stdQuadDomain C)]
      complexLogScale 1 0 := by
  have hhs1 : s.linCoeff = 1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  obtain ⟨δ, hδ, hδ1, hδα⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α ∈ s.supportLE 1, δ < α := by
    by_cases hSne : (s.supportLE 1).Nonempty
    · let m := (s.supportLE 1).min' hSne; have hm := s.pos_of_polyCoeff_ne_zero
        (ComplexDulacSeries.mem_supportLE_iff.mp ((s.supportLE 1).min'_mem hSne)).1
      exact ⟨min 1 m / 2, half_pos (lt_min one_pos hm), by linarith only [min_le_left 1 m],
        fun α hα ↦ by linarith only [min_le_right 1 m, (s.supportLE 1).min'_le α hα, hm]⟩
    · exact ⟨1 / 2, by norm_num, by norm_num, fun α hα ↦ absurd ⟨α, hα⟩ hSne⟩
  exact (((((hasDulacExpansionOn_iff.mp hfs 1 one_pos).trans_isBigO
    (stdQuad_exp_neg_mul_isBigO_of_le (C := C) hδ1)).add (finset_sum_isLittleO (s.supportLE 1) _
    fun α hα ↦ stdQuad_poly_mul_exp_isLittleO_exp hC (hδα α hα) (s.polyCoeff α))).congr'
    (.of_forall fun _ ↦ by
      dsimp only; rw [ComplexDulacSeries.evalTrunc_def, hhs1, ofReal_one, one_mul]; ring)
    .rfl)).trans (stdQuad_exp_neg_isLittleO_complexLogScale hC hδ)

/-- Standard quadratic germs `(stdQuadDomain C)_R` are eventually `f`-invariant for any hyperbolic
Dulac map `f` on `stdQuadDomain C`, and equal
`domainTail (maximalInvariantSub f (stdQuadDomain C)) R`. -/
theorem stdQuadGerm_invariant_of_hasDulacExpansionOn {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) :
    ∃ R₀ > max C 1, ∀ R ≥ R₀, (stdQuadGerm C R).Nonempty ∧
      MapsTo f (stdQuadGerm C R) (stdQuadGerm C R) ∧
      domainTail (maximalInvariantSub f (stdQuadDomain C)) R = stdQuadGerm C R := by
  have hβ : 0 < s.constCoeff.re := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
  rcases isTypeDomain_stdQuadGerm hC hβ one_pos 0 with ⟨R₁, _, htype⟩
  rcases prop_3_4_invariance hβ one_pos 0 (isAdmissibleDomain_stdQuadDomain hC hβ one_pos 0)
    (by simpa using hC) (by rwa [domainTail_stdQuadDomain_self hC])
    ((domainTail_stdQuadDomain_self hC).symm ▸ hasDulacExpansionOn_isLittleO_complexLogScale hC hs
      hfs) with ⟨R₂, _, hprop⟩
  refine ⟨max (max R₁ R₂) (max C 1 + 1), (lt_add_one _).trans_le (le_max_right _ _), fun R hR ↦ ?_⟩
  rcases hprop R (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans hR) with
    ⟨hmaps_bar, hbar_inv, hne_inv, _⟩
  rw [show domainTail (maximalTypeDomain s.constCoeff 1 0 (stdQuadDomain C)) R = stdQuadGerm C R
    from Subset.antisymm (fun _ hζ ↦ mem_stdQuadGerm_iff.mpr ⟨maximalTypeDomain_subset _ _ _ _
      (mem_domainTail_iff.mp hζ).1, (mem_domainTail_iff.mp hζ).2⟩) (fun _ hζ ↦
      mem_domainTail_iff.mpr ⟨mem_maximalTypeDomain_iff.mpr ⟨stdQuadGerm C R, fun _ hw ↦
        (mem_stdQuadGerm_iff.mp hw).1, htype R (((le_max_left R₁ R₂).trans
          (le_max_left _ _)).trans hR), hζ⟩, (mem_stdQuadGerm_iff.mp hζ).2⟩)]
    at hmaps_bar hbar_inv
  have hmax_eq : domainTail (maximalInvariantSub f (stdQuadDomain C)) R = stdQuadGerm C R :=
    Subset.antisymm (fun _ hζ ↦ mem_stdQuadGerm_iff.mpr ⟨maximalInvariantSub_subset f
      (stdQuadDomain C) (mem_domainTail_iff.mp hζ).1, (mem_domainTail_iff.mp hζ).2⟩) hbar_inv
  exact ⟨hmax_eq ▸ hne_inv, hmaps_bar, hmax_eq⟩

/-! ### 2. Lemma 4.4: Explicit Analytic Solutions to Abel-Type Homological Equations -/

/-- Explicit series solution $\psi(\zeta) = -\sum_{n=0}^{\infty} h(f^{\circ n}(\zeta))$ to the
Abel-type homological equation $\psi(f(\zeta)) - \psi(\zeta) = h(\zeta)$. -/
def homologicalSeries (f h : ℂ → ℂ) (ζ : ℂ) : ℂ := -∑' n : ℕ, h (f^[n] ζ)

/-- Definitional formula for `homologicalSeries`. -/
theorem homologicalSeries_def (f h : ℂ → ℂ) (ζ : ℂ) :
    homologicalSeries f h ζ = -∑' n : ℕ, h (f^[n] ζ) := by unfold homologicalSeries; rfl

private lemma orbit_re_ge_add_mul {C : ℝ} {f : ℂ → ℂ} {d R : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ ζ ∈ stdQuadDomain C, R ≤ ζ.re → ζ.re + d ≤ (f ζ).re) {ζ : ℂ} (hRζ : R ≤ ζ.re)
    (hforb : ∀ n : ℕ, f^[n] ζ ∈ stdQuadDomain C) (n : ℕ) :
    ζ.re + (n : ℝ) * d ≤ (f^[n] ζ).re := Nat.rec (by simp) (fun n ih ↦ by
  rw [Function.iterate_succ_apply']; push_cast
  exact (by linarith only [ih] : ζ.re + (n + 1 : ℝ) * d ≤ (f^[n] ζ).re + d).trans
    (hstep _ (hforb n) (by linarith only [hRζ, ih, mul_nonneg (Nat.cast_nonneg n) hd]))) n

private lemma complexLogScale_one_zero_isLittleO_one {C : ℝ} :
    complexLogScale 1 0 =o[domainFilter (stdQuadDomain C)] fun _ : ℂ ↦ (1 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  refine eventually_domainFilter_iff.mpr ⟨max 1 (Real.sqrt c⁻¹ + 1), fun ζ _ hζR ↦ ?_⟩
  have hre : 1 ≤ ζ.re := (le_max_left _ _).trans hζR
  have hrt : Real.sqrt c⁻¹ < ζ.re := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hζR)
  have hsq : c⁻¹ = Real.sqrt c⁻¹ ^ 2 := (Real.sq_sqrt (inv_nonneg.mpr hc.le)).symm
  rw [norm_complexLogScale_one_zero ((zero_lt_one.trans_le hre).trans_le (Complex.re_le_norm ζ)),
    norm_one, mul_one]
  exact inv_le_of_inv_le₀ hc
    (by nlinarith only [hre, hrt, hsq, Real.sqrt_nonneg c⁻¹, Complex.re_le_norm ζ])

/-- Existence, uniform convergence, analyticity, $O(\mathrm{e}^{-\alpha\zeta})$ bound, and
uniqueness on $(D_1)_R$ for $\psi(f(\zeta)) - \psi(\zeta) = h(\zeta)$. -/
theorem lemma_4_4_homological_equation {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hs : s.IsHyperbolicPos) (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) {h : ℂ → ℂ}
    (hh_ana : AnalyticOnNhd ℂ h (stdQuadDomain C)) {α : ℝ} (hα : 0 < α)
    (hh_asy : h =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(α : ℂ) * ζ)) :
    ∃ R₀ > C, ∀ R ≥ R₀, let D := stdQuadGerm C R; let ψ := homologicalSeries f h
      (D.Nonempty ∧ MapsTo f D D ∧
        TendstoUniformlyOn (fun N : ℕ ↦ fun ζ ↦ -∑ n ∈ Finset.range N, h (f^[n] ζ)) ψ atTop D ∧
        AnalyticOnNhd ℂ ψ (interior D) ∧ (∀ ζ ∈ D, ψ (f ζ) - ψ ζ = h ζ)) ∧
      ψ =O[domainFilter D] (fun ζ ↦ Complex.exp (-(α : ℂ) * ζ)) ∧
      (∀ {D₁ : Set ℂ} {ψ₁ : ℂ → ℂ}, D₁ ⊆ stdQuadDomain C → MapsTo f D₁ D₁ →
        (∀ ζ ∈ D₁, ψ₁ (f ζ) - ψ₁ ζ = h ζ) →
        ψ₁ =o[domainFilter D₁] (fun _ : ℂ ↦ (1 : ℝ)) → EqOn ψ₁ ψ (domainTail D₁ R)) := by
  let d : ℝ := s.constCoeff.re / 2
  have hd : 0 < d := half_pos (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
  rcases eventually_domainFilter_iff.mp (((hasDulacExpansionOn_isLittleO_complexLogScale hC hs
    hfs).trans complexLogScale_one_zero_isLittleO_one).bound hd) with ⟨R₁, hR₁⟩
  rcases eventually_domainFilter_iff.mp (hh_asy.bound one_pos) with ⟨R₂, hR₂⟩
  rcases stdQuadGerm_invariant_of_hasDulacExpansionOn hC hs hf_ana hfs with ⟨R₃, hR₃, hinv⟩
  refine ⟨max (max R₃ R₁) R₂, (lt_of_le_of_lt (le_max_left C 1) hR₃).trans_le
    ((le_max_left R₃ R₁).trans (le_max_left _ R₂)), fun R hR ↦ ?_⟩
  dsimp only; set D := stdQuadGerm C R; set ψ := homologicalSeries f h
  rcases hinv R (((le_max_left R₃ R₁).trans (le_max_left _ R₂)).trans hR) with ⟨hne, hmaps, _⟩
  have hRR₂ : R₂ ≤ R := (le_max_right _ R₂).trans hR
  have hstep_re : ∀ ζ ∈ stdQuadDomain C, R ≤ ζ.re → ζ.re + d ≤ (f ζ).re := fun ζ hζ hζR ↦ by
    have hbd := (abs_le.mp ((Complex.abs_re_le_norm _).trans (by
      simpa only [norm_one, mul_one] using hR₁ ζ hζ
        ((((le_max_right R₃ R₁).trans (le_max_left _ R₂)).trans hR).trans hζR)))).1
    rw [sub_re, add_re] at hbd; dsimp only [d] at *; linarith only [hbd]
  let r : ℝ := Real.exp (-α * d); have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [hα, hd])
  have hnorm_orb {ζ : ℂ} (hζ : ζ ∈ D) (n : ℕ) :
      ‖h (f^[n] ζ)‖ ≤ Real.exp (-α * ζ.re) * r ^ n := by
    have hre := orbit_re_ge_add_mul hd.le hstep_re (mem_stdQuadGerm_iff.mp hζ).2
      (fun k ↦ (mem_stdQuadGerm_iff.mp (hmaps.iterate k hζ)).1) n
    have hnn := mul_nonneg (Nat.cast_nonneg n) hd.le
    have hb := hR₂ (f^[n] ζ) (mem_stdQuadGerm_iff.mp (hmaps.iterate n hζ)).1
      (by linarith only [hRR₂, (mem_stdQuadGerm_iff.mp hζ).2, hre, hnn])
    rw [one_mul, Complex.norm_exp, show (-(α : ℂ) * f^[n] ζ).re = -α * (f^[n] ζ).re by
      simp [Complex.mul_re]] at hb
    dsimp only [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact hb.trans (Real.exp_le_exp.mpr (by nlinarith only [hα, hre]))
  have hnorm_u (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ D) : ‖h (f^[n] ζ)‖ ≤ Real.exp (-α * R) * r ^ n :=
    (hnorm_orb hζ n).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith only [hα, (mem_stdQuadGerm_iff.mp hζ).2])) (pow_nonneg hr_nn n))
  have hr_geom := summable_geometric_of_lt_one hr_nn hr_lt1
  have hsum_u := hr_geom.mul_left (Real.exp (-α * R))
  have hunif : TendstoUniformlyOn (fun N : ℕ ↦ fun ζ ↦ -∑ n ∈ Finset.range N, h (f^[n] ζ)) ψ
      atTop D := (tendstoUniformlyOn_tsum_nat (f := fun n ζ ↦ h (f^[n] ζ)) hsum_u
    fun n ζ hζ ↦ hnorm_u n hζ).neg.congr_right fun ζ _ ↦ (homologicalSeries_def f h ζ).symm
  have hana_ψ : AnalyticOnNhd ℂ ψ (interior D) := (Complex.analyticOnNhd_iff_differentiableOn
    isOpen_interior).mpr ((hunif.mono interior_subset).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun N ζ hζ ↦ (Finset.analyticAt_fun_sum _ fun n _ ↦ (hh_ana _
        (mem_stdQuadGerm_iff.mp (hmaps.iterate n (interior_subset hζ))).1).comp
          (Nat.rec (fun _ _ ↦ analyticAt_id) (fun m ih w hw ↦ Function.iterate_succ' f m ▸
            (hf_ana _ (mem_stdQuadGerm_iff.mp (hmaps.iterate m hw)).1).comp (ih w hw))
            n ζ (interior_subset hζ))).neg.differentiableAt.differentiableWithinAt) isOpen_interior)
  have hhom : ∀ ζ ∈ D, ψ (f ζ) - ψ ζ = h ζ := fun ζ hζ ↦ by
    dsimp only [ψ]; rw [homologicalSeries_def, homologicalSeries_def, (hsum_u.of_norm_bounded
      (hnorm_u · hζ)).tsum_eq_zero_add, Function.iterate_zero, id_eq]
    simp_rw [Function.iterate_succ_apply]; ring
  have hO_ψ : ψ =O[domainFilter D] (fun ζ ↦ Complex.exp (-(α : ℂ) * ζ)) :=
    Asymptotics.isBigO_iff.mpr ⟨(1 - r)⁻¹, eventually_domainFilter_iff.mpr ⟨R, fun ζ hζ _ ↦ by
      have hsum_ζ := hsum_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hnorm_u · hζ)
      rw [Complex.norm_exp, show (-(α : ℂ) * ζ).re = -α * ζ.re by simp [Complex.mul_re]]
      dsimp only [ψ]; rw [homologicalSeries_def, norm_neg]
      exact (norm_tsum_le_tsum_norm hsum_ζ).trans ((hsum_ζ.tsum_le_tsum (hnorm_orb hζ)
        (hr_geom.mul_left _)).trans_eq (by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, mul_comm]))⟩⟩
  refine ⟨⟨hne, hmaps, hunif, hana_ψ, hhom⟩, hO_ψ, fun {D₁ ψ₁} hD₁C hD₁f hψ₁_eq hψ₁_o ζ hζ ↦ ?_⟩
  rcases mem_domainTail_iff.mp hζ with ⟨hζD₁, hζR⟩
  have hre_orb : ∀ n : ℕ, R + (n : ℝ) * d ≤ (f^[n] ζ).re := fun n ↦
    (orbit_re_ge_add_mul hd.le hstep_re hζR (fun k ↦ hD₁C (hD₁f.iterate k hζD₁)) n).trans'
      (add_le_add hζR le_rfl)
  have hfn_D (n : ℕ) : f^[n] ζ ∈ D := mem_stdQuadGerm_iff.mpr ⟨hD₁C (hD₁f.iterate n hζD₁),
    by linarith only [hre_orb n, mul_nonneg (Nat.cast_nonneg n) hd.le]⟩
  have hE_inv : ∀ n : ℕ, ψ₁ (f^[n] ζ) - ψ (f^[n] ζ) = ψ₁ ζ - ψ ζ := Nat.rec rfl fun n ih ↦ by
    rw [Function.iterate_succ_apply']
    linear_combination ih + hψ₁_eq (f^[n] ζ) (hD₁f.iterate n hζD₁) - hhom (f^[n] ζ) (hfn_D n)
  have ht_dom {E' : Set ℂ} (hE' : ∀ n : ℕ, f^[n] ζ ∈ E') :
      Tendsto (fun n : ℕ ↦ f^[n] ζ) atTop (domainFilter E') := domainFilter_def _ ▸ tendsto_inf.mpr
    ⟨tendsto_comap_iff.mpr (tendsto_atTop_mono hre_orb (tendsto_atTop_add_const_left _ R
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd))), tendsto_principal.mpr (.of_forall hE')⟩
  exact sub_eq_zero.mp (by simpa using ((((Asymptotics.isLittleO_one_iff ℝ).mp hψ₁_o).comp
    (ht_dom fun n ↦ hD₁f.iterate n hζD₁)).sub ((hO_ψ.trans_tendsto
      ((stdQuad_exp_neg_mul_tendsto_zero hα).mono_left (domainFilter_mono fun _ hw ↦
        (mem_stdQuadGerm_iff.mp hw).1))).comp (ht_dom hfn_D))).congr hE_inv)

/-! ### 3. Theorem B and Parabolicity for Nontrivial Germs -/

/-- Any real Dulac germ on `stdQuadDomain C` is in particular real-axis preserving. -/
theorem IsRealDulacGerm.isRealAxisDulacGerm {f : ℂ → ℂ} {C : ℝ} (hf : IsRealDulacGerm f C) :
    IsRealAxisDulacGerm f C := isRealAxisDulacGerm_iff.mpr
  ⟨(isRealDulacGerm_iff.mp hf).1, (isRealDulacGerm_iff.mp hf).2.mono_right Set.inter_subset_right⟩

private lemma stdQuadDomain_subset_domainTail {C'' R C''' : ℝ} (hC'' : 0 < C'')
    (hgt : max C'' R < C''') : stdQuadDomain C''' ⊆ domainTail (stdQuadDomain C'') R :=
  fun _ hζ ↦ have hCC : C'' < C''' := (le_max_left C'' R).trans_lt hgt
  mem_domainTail_iff.mpr ⟨stdQuadDomain_mono hC'' hCC.le hζ, (((le_max_right C'' R).trans_lt
    hgt).trans ((mem_stdQuadDomain_iff (hC''.trans hCC)).mp hζ).1).le⟩

private lemma tendsto_ofReal_inv_atTop : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_inv_atTop_zero.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by simp [Real.norm_of_nonneg hx.le]))

private lemma re_im_bounds_of_norm_sub_le {z : ℂ} {x k : ℝ} (h : ‖z - (x : ℂ)‖ ≤ k) :
    x - k ≤ z.re ∧ |z.im| ≤ k :=
  ⟨by have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
      rw [sub_re, ofReal_re] at h1; linarith only [h1],
    by simpa [sub_im] using (Complex.abs_im_le_norm _).trans h⟩

private lemma mem_stdQuadDomain_of_abs_im_lt_half_re {C : ℝ} (hC : 0 < C) {z : ℂ}
    (hz_re : 2 * C < z.re) (hz_im : |z.im| < z.re / 2) : z ∈ stdQuadDomain C := by
  have hz0 : 0 < z.re := by linarith only [hC, hz_re]
  refine (mem_stdQuadDomain_iff hC).mpr ⟨by linarith only [hC, hz_re], ?_⟩
  rw [stdQuadHalfWidth_def]; exact (by linarith only [hz_im] : |z.im| < 1 * (z.re / 2)).trans_le
    (mul_le_mul (by linarith only [show 0 ≤ 2 * z.re / C ^ 2 by positivity])
      (Real.le_sqrt_of_sq_le (by nlinarith only [hC, hz_re])) (by positivity) (by positivity))

/-- **Theorem B**: `koenigsLimit f s.constCoeff` is an analytic Dulac linearization of `f` on
`interior (stdQuadGerm C R)` (`R ≥ R₀`) and `stdQuadDomain C'`, with expansion
`formalDulacLinearization s hs`, uniqueness, and the sharp real-Dulac repair. -/
theorem theorem_B {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hs : s.IsHyperbolicPos) (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) :
    let φ := koenigsLimit f s.constCoeff; let φhat := formalDulacLinearization s hs
    φhat.IsParabolic ∧ ∃ R₀ > max C 1, ∃ C' > max C R₀,
      stdQuadDomain C' ⊆ interior (stdQuadGerm C R₀) ∧ ∀ R ≥ R₀,
        ((stdQuadGerm C R).Nonempty ∧ MapsTo f (stdQuadGerm C R) (stdQuadGerm C R) ∧
          domainTail (maximalInvariantSub f (stdQuadDomain C)) R = stdQuadGerm C R) ∧
        AnalyticOnNhd ℂ φ (interior (stdQuadGerm C R)) ∧ AnalyticOnNhd ℂ φ (stdQuadDomain C') ∧
        IsTangentToIdOn φ (stdQuadGerm C R) ∧
        (∀ ζ ∈ stdQuadGerm C R, φ (f ζ) = φ ζ + s.constCoeff) ∧
        HasDulacExpansionOn φ φhat (stdQuadDomain C') ∧ IsComplexDulacGerm φ C' ∧
        (∀ {D₁ : Set ℂ} {ψ : ℂ → ℂ}, D₁ ⊆ stdQuadDomain C → MapsTo f D₁ D₁ →
          IsTangentToIdOn ψ D₁ → (∀ ζ ∈ D₁, ψ (f ζ) = ψ ζ + s.constCoeff) →
          EqOn ψ φ (domainTail D₁ R)) ∧
        (∀ {C'' : ℝ} {ψ : ℂ → ℂ}, 0 < C'' → stdQuadDomain C'' ⊆ stdQuadDomain C →
          MapsTo f (stdQuadDomain C'') (stdQuadDomain C'') →
          IsTangentToIdOn ψ (stdQuadDomain C'') →
          (∀ ζ ∈ stdQuadDomain C'', ψ (f ζ) = ψ ζ + s.constCoeff) →
          ∃ C''' > max C'' R, stdQuadDomain C''' ⊆ domainTail (stdQuadDomain C'') R ∧
            EqOn ψ φ (stdQuadDomain C''')) ∧
        (IsRealAxisDulacGerm f C → φhat.IsReal ∧ IsRealAxisDulacGerm φ C' ∧
          MapsTo φ (stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | 0 < ζ.re ∧ ζ.im = 0} ∧
          ∃ C'' > C', MapsTo φ (stdQuadDomain C'' ∩ {ζ : ℂ | ζ.im = 0})
            (stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0})) := by
  intro φ φhat; refine ⟨formalDulacLinearization_isParabolic s hs, ?_⟩
  have hβ := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
  rcases theorem_A hβ one_pos 0 (stdQuadDomain_subset_rightHalfPlane hC)
    (isAdmissibleDomain_stdQuadDomain hC hβ one_pos 0) (by simpa using hC)
    (by rwa [domainTail_stdQuadDomain_self hC]) ((domainTail_stdQuadDomain_self hC).symm ▸
      hasDulacExpansionOn_isLittleO_complexLogScale hC hs hfs) with ⟨R_A, _, hA⟩
  rcases stdQuadGerm_invariant_of_hasDulacExpansionOn hC hs hf_ana hfs with ⟨R_i, hR_i, hinv⟩
  let R₀ : ℝ := max R_A R_i
  rcases hA R₀ (le_max_left _ _) with ⟨_, _, _, hana0, habel0, hreal0, htan0, _, _⟩
  rw [(hinv R₀ (le_max_right _ _)).2.2] at hana0 habel0 hreal0 htan0
  rcases eventually_domainFilter_iff.mp ((isTangentToIdOn_iff.mp htan0).bound
    (by norm_num : (0 : ℝ) < 1 / 2)) with ⟨R_tan, hR_tan⟩
  let C' : ℝ := max (max C R₀) R_tan + 1
  have hC'_gt : max C R₀ < C' := (le_max_left (max C R₀) R_tan).trans_lt (lt_add_one _)
  have hC'_pos : 0 < C' := hC.trans ((le_max_left C R₀).trans_lt hC'_gt)
  have hCC' : C ≤ C' := (le_max_left C R₀).trans hC'_gt.le
  have hC'_sub : stdQuadDomain C' ⊆ interior (stdQuadGerm C R₀) := interior_maximal
    (fun _ hζ ↦ mem_stdQuadGerm_iff.mpr ⟨stdQuadDomain_mono hC hCC' hζ,
      ((le_max_right C R₀).trans_lt hC'_gt).le.trans
        ((mem_stdQuadDomain_iff hC'_pos).mp hζ).1.le⟩) (isOpen_stdQuadDomain C')
  have hφ_exp : HasDulacExpansionOn φ φhat (stdQuadDomain C') := by
    rw [hasDulacExpansionOn_iff]; intro ν hν; let φn := φhat.evalTrunc ν
    let h : ℂ → ℂ := fun ζ ↦ -(φn (f ζ) - φn ζ - s.constCoeff)
    rcases lemma_4_3_partial_linearization_trunc hC hs hfs ν hν.le with ⟨δ, hδ, h43⟩
    have hφn_ana : AnalyticOnNhd ℂ φn univ := fun ζ _ ↦ by
      rw [show φn = _ from funext fun z ↦ ComplexDulacSeries.evalTrunc_def _ _ _]
      simp_rw [Polynomial.eval_eq_sum_range]
      exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).add
        (Finset.analyticAt_fun_sum _ fun _ _ ↦ (Finset.analyticAt_fun_sum _ fun _ _ ↦
          analyticAt_const.mul (analyticAt_id.pow _)).mul (analyticAt_const.mul analyticAt_id).cexp)
    rcases lemma_4_4_homological_equation hC hs hf_ana hfs (h := h) (fun ζ hζ ↦ ((((hφn_ana
      (f ζ) trivial).comp (hf_ana ζ hζ)).sub (hφn_ana ζ trivial)).sub analyticAt_const).neg)
      (add_pos hν hδ) (h43.neg_left.congr' (.of_forall fun _ ↦ rfl) .rfl) with ⟨R₁, _, h44⟩
    rcases h44 R₁ le_rfl with ⟨_, hη_O, huniq⟩
    have hD₀_sub : stdQuadGerm C R₀ ⊆ stdQuadDomain C := fun _ hζ ↦ (mem_stdQuadGerm_iff.mp hζ).1
    have hφn_o : (fun ζ ↦ φn ζ - ζ) =o[domainFilter (stdQuadGerm C R₀)] fun _ : ℂ ↦ (1 : ℝ) :=
      ((evalTrunc_sub_affine_isLittleO_one hC φhat ν).mono (domainFilter_mono hD₀_sub)).congr'
        (.of_forall fun _ ↦ by dsimp only [φn, φhat]; simp [formalDulacLinearization_linCoeff,
          formalDulacLinearization_constCoeff]) .rfl
    have heq_on := huniq (ψ₁ := fun ζ ↦ φ ζ - φn ζ) hD₀_sub (hinv R₀ (le_max_right _ _)).2.1
      (fun ζ hζ ↦ by dsimp only [h, φ]; rw [habel0 ζ hζ]; ring) (((isTangentToIdOn_iff.mp
        htan0).sub hφn_o).congr' (.of_forall fun _ ↦ by dsimp only [φ, φn]; ring) .rfl)
    have hdom_le : domainFilter (stdQuadDomain C') ≤ domainFilter (stdQuadGerm C R₁) := by
      rw [domainFilter_def (stdQuadGerm C R₁)]
      exact le_inf (domainFilter_def (stdQuadDomain C') ▸ inf_le_left)
        (le_principal_iff.mpr (eventually_domainFilter_iff.mpr ⟨R₁, fun _ hζ hζR ↦
          mem_stdQuadGerm_iff.mpr ⟨stdQuadDomain_mono hC hCC' hζ, hζR⟩⟩))
    have hψ_O := (hη_O.mono hdom_le).congr'
      ((eventually_domainFilter_iff.mpr ⟨max R₀ R₁, fun _ hζ hζR ↦ mem_domainTail_iff.mpr
        ⟨mem_stdQuadGerm_iff.mpr ⟨stdQuadDomain_mono hC hCC' hζ, (le_max_left R₀ R₁).trans hζR⟩,
          (le_max_right R₀ R₁).trans hζR⟩⟩).mono fun _ hζ ↦ (heq_on hζ).symm) .rfl
    exact hψ_O.trans_isLittleO ((stdQuad_poly_mul_exp_isLittleO_exp hC'_pos
      (by linarith only [hδ] : ν < ν + δ) 1).congr' (.of_forall fun _ ↦ by simp) .rfl)
  have hφ_dulac := isComplexDulacGerm_iff.mpr ⟨hC'_pos, hana0.mono hC'_sub, ⟨φhat, hφ_exp⟩⟩
  refine ⟨R₀, hR_i.trans_le (le_max_right _ _), C', hC'_gt, hC'_sub, fun R hR ↦ ?_⟩
  have hinv_R := hinv R ((le_max_right _ _).trans hR)
  rcases hA R ((le_max_left _ _).trans hR) with ⟨_, _, _, hana_R, habel_R, _, htan_R, _, huniq_R⟩
  rw [hinv_R.2.2] at hana_R habel_R htan_R
  refine ⟨hinv_R, hana_R, hana0.mono hC'_sub, htan_R, habel_R, hφ_exp, hφ_dulac, huniq_R,
    fun {C'' ψ} hC'' hC''_sub hC''_maps hψ_tan hψ_abel ↦ ⟨max C'' R + 1, lt_add_one _,
      stdQuadDomain_subset_domainTail hC'' (lt_add_one _), fun _ hζ ↦ huniq_R hC''_sub hC''_maps
        hψ_tan hψ_abel (stdQuadDomain_subset_domainTail hC'' (lt_add_one _) hζ)⟩, fun hf_real ↦ ?_⟩
  have hf_real' := (isRealAxisDulacGerm_iff.mp hf_real).2
  have hmaps_pos : MapsTo φ (stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0})
      {ζ : ℂ | 0 < ζ.re ∧ ζ.im = 0} := fun _ hζ ↦ ((hreal0 ⟨((max C R₀ + 1 : ℝ) : ℂ),
        mem_stdQuadGerm_iff.mpr ⟨ofReal_mem_stdQuadDomain hC (by linarith only [le_max_left C R₀]),
          by simp only [ofReal_re]; linarith only [le_max_right C R₀]⟩, ofReal_im _⟩ fun ζ hζ ↦
        ⟨(hinv R₀ (le_max_right _ _)).2.1 hζ.1, hf_real' ⟨(mem_stdQuadGerm_iff.mp hζ.1).1,
          hζ.2⟩⟩).2) ⟨interior_subset (hC'_sub hζ.1), hζ.2⟩
  refine ⟨formalDulacLinearization_isReal s hs (isReal_of_hasDulacExpansionOn_realAxis hC hfs
      hf_real' hβ.le), isRealAxisDulacGerm_iff.mpr ⟨hφ_dulac, fun _ hζ ↦ (hmaps_pos hζ).2⟩,
    hmaps_pos, C' + 1, lt_add_one C', fun ζ hζ ↦ ?_⟩
  have hζC' : ζ ∈ stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0} :=
    ⟨stdQuadDomain_mono hC'_pos (lt_add_one C').le hζ.1, hζ.2⟩
  have hre_bd := (Complex.abs_re_le_norm _).trans (by
    simpa only [norm_one, mul_one] using hR_tan ζ (interior_subset (hC'_sub hζC'.1))
      (((le_max_right (max C R₀) R_tan).trans (lt_add_one _).le).trans
        ((mem_stdQuadDomain_iff hC'_pos).mp hζC'.1).1.le))
  rw [sub_re] at hre_bd; exact ⟨(Complex.ext rfl (hmaps_pos hζC').2 : φ ζ = ((φ ζ).re : ℂ)) ▸
    ofReal_mem_stdQuadDomain hC'_pos (by linarith only [(abs_le.mp hre_bd).1,
      ((mem_stdQuadDomain_iff (by linarith)).mp hζ.1).1]), (hmaps_pos hζC').2⟩

private lemma formalDulacLinearization_nontrivial {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    (hnontriv : ¬ EqOn f (fun ζ ↦ ζ + s.constCoeff) (stdQuadDomain C)) :
    ∃ γ₀ : ℝ, (formalDulacLinearization s hs).polyCoeff γ₀ ≠ 0 := by
  by_contra hall; push Not at hall; let φhat := formalDulacLinearization s hs
  have hφ_eq : φhat.toLogTransseries = zetaMonomial := by
    ext idx; rw [← toLex_ofLex idx]; rcases ofLex idx with ⟨α, k⟩
    rw [ComplexDulacSeries.coeff_toLogTransseries, zetaMonomial_coeff]
    rcases eq_or_ne α 0 with rfl | hα
    · rcases eq_or_ne k (-1) with rfl | hk
      · simp [φhat, formalDulacLinearization_linCoeff]
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp [φhat, formalDulacLinearization_constCoeff]
        · simp [hk, hk0]
    · simp [φhat, hα, hall]
  have hs1 : s.linCoeff = 1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hexp_pos : 0 < HahnSeries.orderTop (expTail s.toLogTransseries) := by
    rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
      ComplexDulacSeries.coeff_toLogTransseries]; simpa using orderTop_toLogTransseries_sub_pos hs1
  have hcomp := compExp_formalDulacLinearization s hs
  rw [show formalDulacLinearization s hs = φhat from rfl, hφ_eq, compExp_zeta hexp_pos] at hcomp
  exact hnontriv fun ζ hζ ↦ by
    simpa [hs1] using eq_affine_of_hasDulacExpansionOn_trivial hC hf_ana hfs (fun α ↦ by
      by_contra hα; have hα_pos := s.pos_of_polyCoeff_ne_zero hα
      let d := (s.polyCoeff α).natDegree
      have hd : (s.polyCoeff α).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hα
      have hc := congrArg (fun x : LogTransseries ↦ x.coeff (toLex (α.toNNReal, -(d : ℤ)))) hcomp
      rw [ComplexDulacSeries.coeff_toLogTransseries, HahnSeries.coeff_add, zetaMonomial_coeff,
        HahnSeries.C_apply, HahnSeries.coeff_single] at hc
      simp [(Real.toNNReal_pos.mpr hα_pos).ne', Real.coe_toNNReal α hα_pos.le,
        Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d), hd] at hc) ζ hζ

private lemma polynomial_eval_add_div_pow_tendsto (Q : Polynomial ℂ) {δ : ℝ → ℂ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ Q.eval ((x : ℂ) + δ x) / (x : ℂ) ^ Q.natDegree) atTop
      (𝓝 Q.leadingCoeff) := by
  let d := Q.natDegree
  have h1d : Tendsto (fun x : ℝ ↦ 1 + δ x * (x : ℂ)⁻¹) atTop (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add (hδ.mul tendsto_ofReal_inv_atTop)
  have hsum : Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range d,
      Q.coeff i * (1 + δ x * (x : ℂ)⁻¹) ^ i * (x : ℂ)⁻¹ ^ (d - i)) atTop (𝓝 0) :=
    (show (0 : ℂ) = ∑ _ ∈ Finset.range d, 0 by simp) ▸ tendsto_finsetSum _ fun i hi ↦ by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))] using ((tendsto_const_nhds
        (x := Q.coeff i)).mul (h1d.pow i)).mul (tendsto_ofReal_inv_atTop.pow (d - i))
  have hlead : Tendsto (fun x : ℝ ↦ Q.coeff d * (1 + δ x * (x : ℂ)⁻¹) ^ d) atTop
      (𝓝 Q.leadingCoeff) := by
    change Tendsto _ atTop (𝓝 (Q.coeff d))
    simpa using (tendsto_const_nhds (x := Q.coeff d)).mul (h1d.pow d)
  simpa only [zero_add] using (hsum.add hlead).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
    by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_div, Finset.sum_range_succ]
      have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
      have hterm : ∀ i ≤ d, Q.coeff i * ((x : ℂ) + δ x) ^ i / (x : ℂ) ^ d =
          Q.coeff i * (1 + δ x * (x : ℂ)⁻¹) ^ i * (x : ℂ)⁻¹ ^ (d - i) := fun i hid ↦ by
        rw [show (x : ℂ) + δ x = (x : ℂ) * (1 + δ x * (x : ℂ)⁻¹) by field_simp, mul_pow, inv_pow,
          show (x : ℂ) ^ d = (x : ℂ) ^ i * (x : ℂ) ^ (d - i) by
            rw [← pow_add, Nat.add_sub_cancel' hid]]; field_simp
      rw [Finset.sum_congr rfl fun i hi ↦ hterm i (Finset.mem_range.mp hi).le, hterm d le_rfl,
        Nat.sub_self, pow_zero, mul_one])

/-- Parabolicity for nontrivial hyperbolic Dulac germs: if `f` is not `ζ ↦ ζ + s.constCoeff` on
`stdQuadDomain C`, then `IsParabolicGermOn (koenigsLimit f s.constCoeff) (stdQuadDomain C')`. -/
theorem theorem_B_parabolic_of_nontrivial {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hs : s.IsHyperbolicPos) (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    (hnontriv : ¬ EqOn f (fun ζ ↦ ζ + s.constCoeff) (stdQuadDomain C))
    {C' : ℝ} (hC' : 0 < C')
    (hφ_exp : HasDulacExpansionOn (koenigsLimit f s.constCoeff)
      (formalDulacLinearization s hs) (stdQuadDomain C')) :
    IsParabolicGermOn (koenigsLimit f s.constCoeff) (stdQuadDomain C') := by
  let φ := koenigsLimit f s.constCoeff; let φhat := formalDulacLinearization s hs
  have haff : (fun ζ ↦ φhat.evalTrunc 1 ζ - ζ) =o[domainFilter (stdQuadDomain C')]
      fun _ : ℂ ↦ (1 : ℝ) := (evalTrunc_sub_affine_isLittleO_one hC' φhat 1).congr'
    (.of_forall fun _ ↦ by dsimp only [φhat]; rw [formalDulacLinearization_linCoeff,
      formalDulacLinearization_constCoeff]; simp) .rfl
  have htan : IsTangentToIdOn φ (stdQuadDomain C') := isTangentToIdOn_iff.mpr
    ((((hasDulacExpansionOn_iff.mp hφ_exp 1 one_pos).trans (by
      simpa only [neg_one_mul, one_mul, Polynomial.eval_one, ofReal_one] using
        (stdQuad_poly_mul_exp_isLittleO_exp hC' one_pos (1 : Polynomial ℂ) (ν := 0)).trans_isBigO
          (Asymptotics.isBigO_of_le _ fun _ ↦ by simp))).add haff).congr'
      (.of_forall fun _ ↦ by dsimp only [φ, φhat]; ring) .rfl)
  refine (isParabolicGermOn_iff).mpr ⟨htan, fun q hq hper ↦ ?_⟩
  rcases formalDulacLinearization_nontrivial hC hs hf_ana hfs hnontriv with ⟨γ₀, hγ₀⟩
  let S := φhat.supportLE γ₀
  have hSne : S.Nonempty := ⟨γ₀, ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hγ₀, le_rfl⟩⟩
  let γ₁ := S.min' hSne; have hγ₁_mem := ComplexDulacSeries.mem_supportLE_iff.mp (S.min'_mem hSne)
  have hγ₁_pos : 0 < γ₁ := φhat.pos_of_polyCoeff_ne_zero hγ₁_mem.1; let Q := φhat.polyCoeff γ₁
  have hsupp_min : φhat.supportLE γ₁ = {γ₁} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hγ₁_mem.1, le_rfl⟩, fun γ hγ ↦
      let hm := ComplexDulacSeries.mem_supportLE_iff.mp hγ
      le_antisymm hm.2 ((le_or_gt γ γ₀).elim (fun hle ↦ S.min'_le γ
        (ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hm.1, hle⟩)) (hγ₁_mem.2.trans ·.le))⟩
  have htrunc_min : ∀ ζ : ℂ, φhat.evalTrunc γ₁ ζ = ζ + Q.eval ζ * Complex.exp (-(γ₁ : ℂ) * ζ) :=
    fun ζ ↦ by rw [ComplexDulacSeries.evalTrunc_def, formalDulacLinearization_linCoeff,
      formalDulacLinearization_constCoeff, hsupp_min, Finset.sum_singleton]; simp [Q]
  rcases eventually_domainFilter_iff.mp ((isTangentToIdOn_iff.mp htan).bound one_pos)
    with ⟨R₁, hR₁⟩
  let M : ℝ := max (max R₁ 1) (2 * C' + 2 * ((q : ℝ) + 1))
  have hM_C' : 2 * C' + 2 * ((q : ℝ) + 1) ≤ M := le_max_right _ _
  have hM_R₁ : R₁ ≤ M := (le_max_left R₁ 1).trans (le_max_left _ _)
  have horb (x : ℝ) (hx : M + (q : ℝ) ≤ x) : ∀ k ≤ q,
      φ^[k] (x : ℂ) ∈ stdQuadDomain C' ∧ ‖φ^[k] (x : ℂ) - (x : ℂ)‖ ≤ (k : ℝ) :=
    Nat.rec (fun _ ↦ by
        simpa using ofReal_mem_stdQuadDomain hC' (by linarith only [hx, hC', hM_C']))
      fun k ih hk ↦ by
        rcases ih (Nat.le_of_succ_le hk) with ⟨hk_mem, hk_bd⟩
        have hkq : (k : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_succ_le hk)
        have hkq1 : ((k + 1 : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr hk
        have hstep : ‖φ (φ^[k] (x : ℂ)) - φ^[k] (x : ℂ)‖ ≤ 1 := by
          simpa only [norm_one, mul_one] using hR₁ _ hk_mem
            (by linarith only [(re_im_bounds_of_norm_sub_le hk_bd).1, hx, hkq, hM_R₁])
        have hk1_bd : ‖φ^[k + 1] (x : ℂ) - (x : ℂ)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
          rw [Function.iterate_succ_apply']; exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            ((add_le_add hstep hk_bd).trans_eq (by push_cast; ring))
        obtain ⟨h1, h2⟩ := re_im_bounds_of_norm_sub_le hk1_bd
        exact ⟨mem_stdQuadDomain_of_abs_im_lt_half_re hC'
          (by linarith only [h1, hx, hkq1, hM_C', hC'])
          (by linarith only [h2, h1, hx, hkq1, hM_C', hC']), hk1_bd⟩
  let ζ_seq : ℕ → ℝ → ℂ := fun k x ↦ φ^[k] (x : ℂ)
  let δ : ℕ → ℝ → ℂ := fun k x ↦ ζ_seq k x - (x : ℂ)
  have hζ_tend : ∀ k ≤ q, Tendsto (ζ_seq k) atTop (domainFilter (stdQuadDomain C')) := fun k hk ↦
    domainFilter_def _ ▸ tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atTop_mono' _
      ((eventually_ge_atTop (M + (q : ℝ))).mono fun x hx ↦ by
        simpa [ζ_seq] using (re_im_bounds_of_norm_sub_le (horb x hx k hk).2).1)
      (tendsto_atTop_add_const_right _ (-(k : ℝ)) tendsto_id)), tendsto_principal.mpr
      ((eventually_ge_atTop (M + (q : ℝ))).mono fun x hx ↦ (horb x hx k hk).1)⟩
  have hδ_tend : ∀ k ≤ q, Tendsto (δ k) atTop (𝓝 0) := Nat.rec (fun _ ↦ by simp [δ, ζ_seq])
    fun k ih hk ↦ by simpa [δ, ζ_seq, Function.iterate_succ_apply'] using
      (((Asymptotics.isLittleO_one_iff ℝ).mp (isTangentToIdOn_iff.mp htan)).comp
        (hζ_tend k (Nat.le_of_succ_le hk))).add (ih (Nat.le_of_succ_le hk))
  have hterm_tend : ∀ k ∈ Finset.range q, Tendsto (fun x : ℝ ↦ (Real.exp (γ₁ * x) : ℂ) *
      (φ (ζ_seq k x) - ζ_seq k x) / (x : ℂ) ^ Q.natDegree) atTop (𝓝 Q.leadingCoeff) := fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk; have hδk := hδ_tend k (Nat.le_of_lt hk')
    have hexp_t : Tendsto (fun x : ℝ ↦ Complex.exp (-(γ₁ : ℂ) * δ k x)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp
        (mul_zero (-(γ₁ : ℂ)) ▸ (tendsto_const_nhds (x := -(γ₁ : ℂ))).mul hδk)
    have hexp_mul (x : ℝ) : (Real.exp (γ₁ * x) : ℂ) * Complex.exp (-(γ₁ : ℂ) * ζ_seq k x) =
        Complex.exp (-(γ₁ : ℂ) * δ k x) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp only [δ]; push_cast; ring
    have hr_div : Tendsto (fun x : ℝ ↦ (Real.exp (γ₁ * x) : ℂ) * (φ (ζ_seq k x) -
        φhat.evalTrunc γ₁ (ζ_seq k x)) / (x : ℂ) ^ Q.natDegree) atTop (𝓝 0) := by
      have hr_t := ((Asymptotics.isBigO_refl (fun x : ℝ ↦ (Real.exp (γ₁ * x) : ℂ))
        atTop).mul_isLittleO ((hasDulacExpansionOn_iff.mp hφ_exp γ₁ hγ₁_pos).comp_tendsto
          (hζ_tend k (Nat.le_of_lt hk')))).tendsto_zero_of_tendsto
        (hexp_t.congr fun x ↦ (hexp_mul x).symm)
      simpa [div_eq_mul_inv, inv_pow] using hr_t.mul (tendsto_ofReal_inv_atTop.pow Q.natDegree)
    rw [show Q.leadingCoeff = Q.leadingCoeff * 1 + 0 by ring]
    refine (((polynomial_eval_add_div_pow_tendsto Q hδk).mul hexp_t).add hr_div).congr fun x ↦ ?_
    rw [htrunc_min, show (x : ℂ) + δ k x = ζ_seq k x by dsimp [δ]; ring]
    linear_combination -(Q.eval (ζ_seq k x) / (x : ℂ) ^ Q.natDegree) * hexp_mul x
  have hsum_tend := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      tendsto_finsetSum (Finset.range q) hterm_tend
  have hsum_zero : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range q, (Real.exp (γ₁ * x) : ℂ) *
      (φ (ζ_seq k x) - ζ_seq k x) / (x : ℂ) ^ Q.natDegree) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop C').mono fun x hx ↦ by
      have htele : ∑ k ∈ Finset.range q, (φ (ζ_seq k x) - ζ_seq k x) = ζ_seq q x - ζ_seq 0 x := by
        simpa [ζ_seq, Function.iterate_succ_apply'] using Finset.sum_range_sub (fun k ↦ ζ_seq k x) q
      dsimp only; rw [← Finset.sum_div, ← Finset.mul_sum, htele, show ζ_seq q x - ζ_seq 0 x = 0 by
        dsimp only [ζ_seq]; rw [hper (ofReal_mem_stdQuadDomain hC' hx)]; simp, mul_zero, zero_div])
  exact Polynomial.leadingCoeff_ne_zero.mpr hγ₁_mem.1 ((mul_eq_zero.mp
    (tendsto_nhds_unique hsum_tend hsum_zero)).resolve_left (Nat.cast_ne_zero.mpr (by omega)))

/-! ### 4. Schröder $z$-Chart Corollary (`eq:lineralog`) -/

/-- Schröder $z$-chart corollary (`eq:lineralog`): on $V = \mathrm{e}^{-\mathcal{R}_{C'}}$,
$\widetilde{\varphi}$ is analytic, satisfies $\widetilde{\varphi}(\widetilde{f}(z)) =
\mathrm{e}^{-\beta} \widetilde{\varphi}(z)$, and admits `hasLogDulacExpansionOn_zChart`. -/
theorem theorem_B_zChart {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hs : s.IsHyperbolicPos) (hf_ana : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) :
    let φ := koenigsLimit f s.constCoeff; let φhat := formalDulacLinearization s hs
    let ftilde := logChartLift f; let φtilde := logChartLift φ
    let lam := Complex.exp (-s.constCoeff)
    ∃ C' > C, let V := expNegChart '' stdQuadDomain C'
      IsSpiralingNeighborhood V ∧ V ⊆ expNegChart '' stdQuadDomain C ∧
      AnalyticOnLogSurface φtilde V ∧
      (∀ z ∈ V, φtilde (ftilde z) = (expNegChart s.constCoeff).mul (φtilde z) ∧
        (φtilde (ftilde z)).toComplex = lam * (φtilde z).toComplex) ∧
      (∀ ν : ℝ, φhat.linCoeff < ν →
        (fun z ↦ (φtilde z).toComplex - φhat.evalLogChartTrunc ν z)
          =o[Filter.map expNegChart (domainFilter (stdQuadDomain C'))]
          fun z ↦ Complex.exp (-(ν : ℂ) * logChart z)) := by
  intro φ φhat ftilde φtilde lam
  rcases theorem_B hC hs hf_ana hfs with ⟨_, R₀, _, C', hC'_gt, hC'_sub, hB⟩
  have hCC' : C < C' := lt_of_le_of_lt (le_max_left C R₀) hC'_gt
  rcases hB R₀ le_rfl with ⟨_, _, hφ_ana, _, habel, hφ_exp, _⟩
  refine ⟨C', hCC', isSpiralingNeighborhood_stdQuadDomain (hC.trans hCC'),
    Set.image_mono (stdQuadDomain_mono hC hCC'.le),
    (analyticOnLogSurface_logChartLift φ (stdQuadDomain C')).mpr hφ_ana, fun z hz ↦ ?_,
    fun ν hν ↦ hasLogDulacExpansionOn_zChart (hC.trans hCC') hφ_exp hν⟩
  have hsch := schroeder_of_abel_logChart (fun ζ hζ ↦ habel ζ (interior_subset (hC'_sub hζ))) z hz
  exact ⟨hsch, by dsimp only [φtilde, ftilde, lam]; rw [hsch, toComplex_mul, toComplex_expNegChart]⟩

/-! ### 5. Real-Dulac Counterexample and Joint Non-Vacuity Witness -/

private lemma hasDulacExpansionOn_single_exp_one {C : ℝ} (hC : 0 < C) {s : ComplexDulacSeries}
    (hs1 : s.linCoeff = 1) (β c : ℂ) (hc : c ≠ 0)
    (hsp : ∀ α : ℝ, s.polyCoeff α = if α = 1 then Polynomial.C c else 0)
    (hsβ : s.constCoeff = β) :
    HasDulacExpansionOn (fun ζ ↦ ζ + β + c * Complex.exp (-ζ)) s (stdQuadDomain C) := by
  have h1 : ∀ α, s.polyCoeff α ≠ 0 → α = 1 := fun α hα ↦ by_contra fun hne ↦
    hα (by rw [hsp α, ite_eq_right_iff.mpr fun h ↦ absurd h hne])
  rw [hasDulacExpansionOn_iff]; intro ν _
  by_cases hν1 : ν < 1
  · have hemp : s.supportLE ν = ∅ := Finset.eq_empty_of_forall_notMem fun α hα ↦ by
      have hm := ComplexDulacSeries.mem_supportLE_iff.mp hα; linarith only [h1 α hm.1, hm.2, hν1]
    exact (stdQuad_poly_mul_exp_isLittleO_exp hC hν1 (Polynomial.C c)).congr' (.of_forall fun _ ↦
      by dsimp only; rw [ComplexDulacSeries.evalTrunc_def, hemp, Finset.sum_empty, add_zero,
        hs1, hsβ, ofReal_one, one_mul, Polynomial.eval_C, neg_one_mul]; ring) .rfl
  · have hs1_supp : s.supportLE ν = {1} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ComplexDulacSeries.mem_supportLE_iff.mpr ⟨by simp [hsp 1, hc], not_lt.mp hν1⟩,
        fun α hα ↦ h1 α (ComplexDulacSeries.mem_supportLE_iff.mp hα).1⟩
    rw [show (fun ζ ↦ ζ + β + c * Complex.exp (-ζ) - s.evalTrunc ν ζ) = fun _ ↦ 0 from funext
      fun _ ↦ by rw [ComplexDulacSeries.evalTrunc_def, hs1_supp]; simp [hsp, hs1, hsβ]]
    exact Asymptotics.isLittleO_zero _ _

private lemma koenigsLimit_re_lt_of_step {f : ℂ → ℂ} {x R : ℝ}
    (hsum : Summable fun n ↦
      f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1))
    (hstep : ∀ n, (f^[n + 1] (x : ℂ)).re ≤ (f^[n] (x : ℂ)).re + 1)
    (h1 : (f (x : ℂ)).re - 1 < R) : (koenigsLimit f 1 (x : ℂ)).re < R := by
  have hmono : ∀ n, 1 ≤ n → (f^[n] (x : ℂ) - (n : ℂ) * 1).re ≤ (f (x : ℂ) - 1).re :=
    Nat.le_induction (by simp) fun m _ ih ↦ (by
      simp only [mul_one, sub_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
      linarith only [hstep m] : (f^[m + 1] (x : ℂ) - ((m + 1 : ℕ) : ℂ) * 1).re ≤
        (f^[m] (x : ℂ) - (m : ℂ) * 1).re).trans ih
  exact (le_of_tendsto ((Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_koenigsSeq_of_summable hsum)) ((eventually_ge_atTop 1).mono hmono)).trans_lt
    (by simpa using h1)

/-- Counterexample for Theorem B real-Dulac invariance (`f ζ = ζ + 1 - exp (-ζ)`):
for every `C' > 0` there is `x > C'` with `(koenigsLimit f 1 x).re < C'`. -/
theorem theorem_B_real_counterexample :
    let f : ℂ → ℂ := fun ζ ↦ ζ + 1 - Complex.exp (-ζ)
    let s : ComplexDulacSeries :=
      { linCoeff := 1, linCoeff_pos := one_pos, constCoeff := 1
        polyCoeff := fun α ↦ if α = 1 then -1 else 0
        exists_finset_gens := ⟨{1}, by simp, fun α hα ↦ (eq_or_ne α 1).elim
          (· ▸ AddSubsemigroup.subset_closure (by simp)) (fun h ↦ absurd (by simp [h]) hα)⟩ }
    (∀ C : ℝ, 0 < C → s.IsHyperbolicPos ∧ s.IsReal ∧ AnalyticOnNhd ℂ f (stdQuadDomain C) ∧
      HasDulacExpansionOn f s (stdQuadDomain C) ∧ IsRealDulacGerm f C) ∧
    (∀ C' : ℝ, 0 < C' →
      (∃ x : ℝ, C' < x ∧ (x : ℂ) ∈ stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0} ∧
        (koenigsLimit f 1 (x : ℂ)).re < C') ∧ ¬ IsRealDulacGerm (koenigsLimit f 1) C') := by
  intro f s
  have hhyp : s.IsHyperbolicPos := ComplexDulacSeries.isHyperbolicPos_iff.mpr ⟨rfl, by norm_num⟩
  have hreal : s.IsReal := ComplexDulacSeries.isReal_iff.mpr ⟨by simp [s], by norm_num [s],
    fun α n ↦ by dsimp [s]; split_ifs <;> rcases n with _ | n <;> simp [Polynomial.coeff_one]⟩
  have hf_val (y : ℝ) : f (y : ℂ) = ((y + 1 - Real.exp (-y) : ℝ) : ℂ) := by
    simp [f, Complex.ofReal_exp]
  refine ⟨fun C hC ↦ ?_, fun C' hC' ↦ ?_⟩
  · have hana : AnalyticOnNhd ℂ f (stdQuadDomain C) :=
      fun _ _ ↦ (analyticAt_id.add analyticAt_const).sub analyticAt_id.neg.cexp
    have hfs : HasDulacExpansionOn f s (stdQuadDomain C) := by
      simpa [f, sub_eq_add_neg, neg_mul] using hasDulacExpansionOn_single_exp_one hC (s := s) rfl 1
        (-1) (by norm_num) (fun α ↦ by simp [s, Polynomial.C_neg, Polynomial.C_1]) rfl
    exact ⟨hhyp, hreal, hana, hfs, isRealDulacGerm_iff.mpr ⟨isComplexDulacGerm_iff.mpr
      ⟨hC, hana, ⟨s, hfs⟩⟩, fun ζ ⟨hζ, hζim⟩ ↦ by
        have hC_re := ((mem_stdQuadDomain_iff hC).mp hζ).1
        have hexp := Real.exp_lt_one_iff.mpr (by linarith only [hC, hC_re] : -ζ.re < 0)
        rw [show ζ = (ζ.re : ℂ) from Complex.ext rfl hζim, hf_val]
        exact ⟨ofReal_mem_stdQuadDomain hC (by linarith only [hC_re, hexp]), ofReal_im _⟩⟩⟩
  · let x := C' + Real.exp (-(C' + 1)) / 2; let d := 1 - Real.exp (-x)
    have hx_gt : C' < x := by dsimp [x]; linarith only [Real.exp_pos (-(C' + 1))]
    have hx_mem : (x : ℂ) ∈ stdQuadDomain C' ∩ {ζ : ℂ | ζ.im = 0} :=
      ⟨ofReal_mem_stdQuadDomain hC' hx_gt, ofReal_im x⟩
    have hd : 0 < d := by
      dsimp [d]; linarith only [Real.exp_lt_one_iff.mpr (by linarith only [hC', hx_gt] : -x < 0)]
    have hiter : ∀ n : ℕ, (f^[n] (x : ℂ)).im = 0 ∧ x + (n : ℝ) * d ≤ (f^[n] (x : ℂ)).re :=
      Nat.rec (by simp) fun n ih ↦ by
        rw [Function.iterate_succ_apply',
          show f^[n] (x : ℂ) = ((f^[n] (x : ℂ)).re : ℂ) from Complex.ext rfl ih.1, hf_val]
        have hnn := mul_nonneg (Nat.cast_nonneg n) hd.le
        have hexp := Real.exp_le_exp.mpr (by linarith only [ih.2, hnn] : -(f^[n] (x : ℂ)).re ≤ -x)
        exact ⟨ofReal_im _, by
          rw [ofReal_re]; dsimp [d] at ih ⊢; push_cast; linarith only [ih.2, hexp]⟩
    have hsum_x : Summable fun n ↦
        f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith only [hd] : -d < 0))).mul_left (Real.exp (-x)))
        fun n ↦ by
          rw [show f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1) =
              -Complex.exp (-(f^[n] (x : ℂ))) by
                rw [Function.iterate_succ_apply']; dsimp only [f]; push_cast; ring,
            norm_neg, Complex.norm_exp, neg_re, ← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [(hiter n).2])
    have hlt_C' : (koenigsLimit f 1 (x : ℂ)).re < C' := koenigsLimit_re_lt_of_step hsum_x
      (fun n ↦ by
        rw [Function.iterate_succ_apply']; nth_rw 1 [show f^[n] (x : ℂ) =
          ((f^[n] (x : ℂ)).re : ℂ) from Complex.ext rfl (hiter n).1]
        rw [hf_val, ofReal_re]; linarith only [Real.exp_pos (-(f^[n] (x : ℂ)).re)]) (by
        have hexp_lt := Real.exp_lt_one_iff.mpr (by linarith only [hC'] : -(C' + 1) < 0)
        have hx_lt : x < C' + 1 := by dsimp [x]; linarith only [hexp_lt]
        have hexp_x := Real.exp_lt_exp.mpr (by linarith only [hx_lt] : -(C' + 1) < -x)
        rw [hf_val, ofReal_re]; dsimp [x]; linarith only [hexp_x, Real.exp_pos (-(C' + 1))])
    exact ⟨⟨x, hx_gt, hx_mem, hlt_C'⟩, fun hreal_φ ↦ lt_irrefl C' (((mem_stdQuadDomain_iff
      hC').mp ((isRealDulacGerm_iff.mp hreal_φ).2 hx_mem).1).1.trans hlt_C')⟩

/-- Literal refutation of real-Dulac invariance: some real hyperbolic Dulac germ has no `C' ≥ C`
making `koenigsLimit f s.constCoeff` an `IsRealDulacGerm` on `stdQuadDomain C'`. -/
theorem not_theorem_B_real_literal :
    ¬ (∀ (C : ℝ) (f : ℂ → ℂ) (s : ComplexDulacSeries),
      0 < C → s.IsHyperbolicPos → AnalyticOnNhd ℂ f (stdQuadDomain C) →
      HasDulacExpansionOn f s (stdQuadDomain C) → IsRealDulacGerm f C →
      ∃ C' ≥ C, IsRealDulacGerm (koenigsLimit f s.constCoeff) C') := fun h ↦ by
  rcases theorem_B_real_counterexample with ⟨hf, hce⟩
  rcases hf 1 one_pos with ⟨hs, _, ha, hs', hr⟩
  rcases h 1 _ _ one_pos hs ha hs' hr with ⟨C', hC'1, hφ⟩
  exact (hce C' (one_pos.trans_le hC'1)).2 hφ

/-- Joint non-vacuity witness inhabiting all hypotheses of `theorem_B` and
`theorem_B_parabolic_of_nontrivial` on a concrete nontrivial complex hyperbolic Dulac germ. -/
theorem theorem_B_nonvacuity_witness :
    let C : ℝ := 1; let f : ℂ → ℂ := fun ζ ↦ ζ + (2 + 3 * Complex.I) + Complex.exp (-ζ)
    let s : ComplexDulacSeries :=
      { linCoeff := 1, linCoeff_pos := one_pos, constCoeff := 2 + 3 * Complex.I
        polyCoeff := fun α ↦ if α = 1 then 1 else 0
        exists_finset_gens := ⟨{1}, by simp, fun α hα ↦ (eq_or_ne α 1).elim
          (· ▸ AddSubsemigroup.subset_closure (by simp)) (fun h ↦ absurd (by simp [h]) hα)⟩ }
    0 < C ∧ s.constCoeff.im ≠ 0 ∧ AnalyticOnNhd ℂ f (stdQuadDomain C) ∧
      HasDulacExpansionOn f s (stdQuadDomain C) ∧
      ¬ EqOn f (fun ζ ↦ ζ + s.constCoeff) (stdQuadDomain C) ∧
      ∃ (hs : s.IsHyperbolicPos) (C' : ℝ), C < C' ∧
        HasDulacExpansionOn (koenigsLimit f s.constCoeff)
          (formalDulacLinearization s hs) (stdQuadDomain C') ∧
        IsParabolicGermOn (koenigsLimit f s.constCoeff) (stdQuadDomain C') := by
  intro C f s
  have hs : s.IsHyperbolicPos := ComplexDulacSeries.isHyperbolicPos_iff.mpr ⟨rfl, by simp [s]⟩
  have hana : AnalyticOnNhd ℂ f (stdQuadDomain C) :=
    fun _ _ ↦ (analyticAt_id.add analyticAt_const).add analyticAt_id.neg.cexp
  have hfs : HasDulacExpansionOn f s (stdQuadDomain C) := by
    simpa [f] using hasDulacExpansionOn_single_exp_one one_pos (s := s) rfl (2 + 3 * Complex.I) 1
      one_ne_zero (fun α ↦ by simp [s, Polynomial.C_1]) rfl
  have hnontriv : ¬ EqOn f (fun ζ ↦ ζ + s.constCoeff) (stdQuadDomain C) := fun heq ↦ by
    have h2 := heq (ofReal_mem_stdQuadDomain one_pos (x := 2) (by norm_num [C]))
    dsimp only [f, s] at h2; exact Complex.exp_ne_zero _ (by linear_combination h2)
  rcases theorem_B one_pos hs hana hfs with ⟨_, R₀, _, C', hC'_gt, _, hB⟩
  have h1C' : (1 : ℝ) < C' := lt_of_le_of_lt (le_max_left C R₀) hC'_gt
  have hφ_exp := (hB R₀ le_rfl).2.2.2.2.2.1
  exact ⟨one_pos, by simp [s], hana, hfs, hnontriv, hs, C', h1C', hφ_exp,
    theorem_B_parabolic_of_nontrivial one_pos hs hana hfs hnontriv (one_pos.trans h1C') hφ_exp⟩

end Papers.arxiv_2109_00284
