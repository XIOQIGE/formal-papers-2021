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

public import Papers.arxiv_2109_00284.Defs
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Standard Quadratic Domains, Quasianalyticity, and Chart Equivalence

Geometry of standard quadratic domains $\mathcal{R}_C$, spiraling neighborhoods of the origin in
$\widetilde{\mathbb{C}}$, exponential-growth domains $\mathcal{E}_{C,M}$, complex
quasianalyticity on $\mathcal{R}_C$ via Phragmén–Lindelöf, reality of Dulac expansions of real
Dulac germs, logarithmic $z$-chart expansions, and the Abel–Schröder chart equivalence on
$\widetilde{\mathbb{C}}$, proved under standard Lean axioms.

## Source correspondence

* Section 2.1 (`main.tex`, lines 246–388).
* Section 2.2 (`main.tex`, lines 391–423).
* Section 3.1 (`main.tex`, lines 647–672, boundary of
  $\mathcal{R}_C$).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Standard Quadratic Domain Geometry -/

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma cpow_half_eq_exp {z : ℂ} (hz0 : z ≠ 0) : z ^ (1 / 2 : ℂ) =
    ((Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) : ℝ) : ℂ) +
      ((Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.log, add_mul,
    show (Real.log ‖z‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖z‖ / 2 : ℝ) : ℂ) by push_cast; ring,
    show (z.arg : ℂ) * Complex.I * (1 / 2 : ℂ) = ((z.arg / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; push_cast; ring

private lemma cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  rw [cpow_half_eq_exp fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
    add_zero]; have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz))
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [h.1, Real.pi_pos], by linarith only [h.2, Real.pi_pos]⟩)

private lemma two_mul_sq_re_cpow_half (z : ℂ) : 2 * (z ^ (1 / 2 : ℂ)).re ^ 2 = z.re + ‖z‖ := by
  set s := z ^ (1 / 2 : ℂ); have hs2 : s ^ 2 = z := cpow_half_sq z
  have hre : s.re ^ 2 - s.im ^ 2 = z.re := by simpa [sq, Complex.mul_re] using congrArg re hs2
  have hnorm : s.re ^ 2 + s.im ^ 2 = ‖z‖ := by
    have hns : ‖s‖ ^ 2 = ‖z‖ := by rw [← Complex.norm_pow, hs2]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hns
  linarith only [hre, hnorm]

/-- If $\Re(z) > 1$, then $\Re(z^{1/2}) > 1$. -/
theorem one_lt_re_cpow_half {z : ℂ} (hz : 1 < z.re) : 1 < (z ^ (1 / 2 : ℂ)).re := by
  nlinarith only [cpow_half_re_pos (by linarith only [hz]),
    show 1 < (z ^ (1 / 2 : ℂ)).re ^ 2 by
      nlinarith only [hz, two_mul_sq_re_cpow_half z, Complex.re_le_norm z]]

/-- On $\mathbb{C}^+$, $\Re(\kappa_C(\zeta)) > \Re(\zeta) + C$. -/
theorem stdQuadMap_re_gt_add {C : ℝ} (hC : 0 < C) {ζ : ℂ} (hζ : ζ ∈ rightHalfPlane) :
    ζ.re + C < (stdQuadMap C ζ).re := by
  rw [mem_rightHalfPlane_iff] at hζ; rw [stdQuadMap_def]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith only [hC, one_lt_re_cpow_half (by simp [hζ] : 1 < (ζ + 1).re)]

/-- For $C > 0$ and $\zeta \in \mathbb{C}^+$, $\Re(\kappa_C(\zeta)) > C$. -/
theorem stdQuadMap_re_gt {C : ℝ} (hC : 0 < C) {ζ : ℂ} (hζ : ζ ∈ rightHalfPlane) :
    C < (stdQuadMap C ζ).re := by
  linarith only [mem_rightHalfPlane_iff.mp hζ, stdQuadMap_re_gt_add hC hζ]

/-- For $C > 0$, $\mathcal{R}_C \subseteq \mathbb{C}^+$. -/
theorem stdQuadDomain_subset_rightHalfPlane {C : ℝ} (hC : 0 < C) :
    stdQuadDomain C ⊆ rightHalfPlane := fun w hw ↦ by
  rw [stdQuadDomain_def] at hw; rcases hw with ⟨ζ, hζ, rfl⟩
  exact mem_rightHalfPlane_iff.mpr (hC.trans (stdQuadMap_re_gt hC hζ))

/-- Every standard quadratic domain is nonempty. -/
theorem nonempty_stdQuadDomain (C : ℝ) : (stdQuadDomain C).Nonempty := by
  rw [stdQuadDomain_def]; exact ⟨stdQuadMap C 1, 1, mem_rightHalfPlane_iff.mpr (by simp), rfl⟩

/-- $\kappa_C$ is complex analytic on $\mathbb{C}^+$. -/
theorem analyticOnNhd_stdQuadMap (C : ℝ) : AnalyticOnNhd ℂ (stdQuadMap C) rightHalfPlane := by
  rw [show stdQuadMap C = fun ζ ↦ ζ + (C : ℂ) * (ζ + 1) ^ (1 / 2 : ℂ) from
    funext (stdQuadMap_def C)]
  refine analyticOnNhd_id.add (analyticOnNhd_const.mul
    ((analyticOnNhd_id.add analyticOnNhd_const).cpow analyticOnNhd_const fun ζ hζ ↦
      Complex.mem_slitPlane_iff.mpr (.inl (by simp; linarith only [mem_rightHalfPlane_iff.mp hζ]))))

/-- Every standard quadratic domain $\mathcal{R}_C$ is preconnected. -/
theorem isPreconnected_stdQuadDomain (C : ℝ) : IsPreconnected (stdQuadDomain C) := by
  rw [stdQuadDomain_def]
  exact isPreconnected_rightHalfPlane.image _ (analyticOnNhd_stdQuadMap C).continuousOn

/-- Every standard quadratic domain $\mathcal{R}_C$ is open in $\mathbb{C}$. -/
theorem isOpen_stdQuadDomain (C : ℝ) : IsOpen (stdQuadDomain C) := by
  rw [stdQuadDomain_def]
  rcases (analyticOnNhd_stdQuadMap C).is_constant_or_isOpen isPreconnected_rightHalfPlane with
    ⟨w, hw⟩ | hopen
  · exfalso; have hpt : ∀ (k n : ℕ), (k : ℂ) + 1 = (n : ℂ) ^ (2 : ℕ) → 0 < n → 0 < k →
        (k : ℂ) + (C : ℂ) * (n : ℂ) = w := fun k n hk hn hkp ↦ by
      have h := hw k (mem_rightHalfPlane_iff.mpr (by simpa using hkp))
      rwa [stdQuadMap_def, hk, show (1 / 2 : ℂ) = 2⁻¹ by norm_num,
        Complex.sq_cpow_two_inv (by simpa using hn)] at h
    have h3 := congrArg Complex.re (hpt 3 2 (by norm_num) (by omega) (by omega))
    have h8 := congrArg Complex.re (hpt 8 3 (by norm_num) (by omega) (by omega))
    have h15 := congrArg Complex.re (hpt 15 4 (by norm_num) (by omega) (by omega))
    simp only [add_re, mul_re, ofReal_re, ofReal_im] at h3 h8 h15
    norm_num at h3 h8 h15; linarith only [h3, h8, h15]
  · exact hopen rightHalfPlane (Subset.refl _) isOpen_rightHalfPlane

private lemma stdQuad_halfWidth_sq {C x : ℝ} (hC : 0 < C) (hx : C < x) :
    ((2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2)) ^ 2 =
      4 * (x / C + C / 2) ^ 2 * ((x / C + C / 2) ^ 2 - (x + 1 + C ^ 2 / 4)) := by
  have hTA : (x / C + C / 2) ^ 2 - (x + 1 + C ^ 2 / 4) = (x ^ 2 - C ^ 2) / C ^ 2 := by
    field_simp; ring
  rw [mul_pow, Real.sq_sqrt (by nlinarith only [hC, hx]), hTA]; field_simp; ring

private lemma mem_stdQuadDomain_mp {C : ℝ} (hC : 0 < C) {w : ℂ} (hw : w ∈ stdQuadDomain C) :
    C < w.re ∧ |w.im| < stdQuadHalfWidth C w.re := by
  rw [stdQuadDomain_def] at hw; rw [stdQuadHalfWidth_def]; rcases hw with ⟨ζ, hζ, rfl⟩
  have hre_gt := stdQuadMap_re_gt hC hζ; refine ⟨hre_gt, ?_⟩
  set x := (stdQuadMap C ζ).re; set s := (ζ + 1) ^ (1 / 2 : ℂ)
  have hs_sq : s ^ 2 = ζ + 1 := cpow_half_sq _
  have hζpos : 0 < ζ.re := mem_rightHalfPlane_iff.mp hζ
  have hw_eq : stdQuadMap C ζ = s ^ 2 - 1 + (C : ℂ) * s := by rw [stdQuadMap_def, hs_sq]; ring
  have hw_re : x = s.re ^ 2 - s.im ^ 2 - 1 + C * s.re :=
    (congrArg Complex.re hw_eq).trans (by simp [sq, Complex.mul_re])
  have hw_im : (stdQuadMap C ζ).im = (2 * s.re + C) * s.im :=
    (congrArg Complex.im hw_eq).trans (by simp [sq, Complex.mul_im]; ring)
  have hs_re_lt : s.re < x / C := by
    rw [lt_div_iff₀ hC]; linarith only [hw_re, hζpos, show ζ.re + 1 = s.re ^ 2 - s.im ^ 2 by
      simpa [sq, Complex.mul_re] using (congrArg Complex.re hs_sq).symm]
  set A := x + 1 + C ^ 2 / 4; set T := (x / C + C / 2) ^ 2; set u := s.re + C / 2
  have hu_pos : 0 < u :=
    by dsimp [u]; linarith only [one_lt_re_cpow_half (by simp [hζpos] : 1 < (ζ + 1).re), hC]
  have hu_sub : u ^ 2 - A = s.im ^ 2 := by dsimp [u, A]; linarith only [hw_re]
  have hhw_sq : ((2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2)) ^ 2 = 4 * T * (T - A) :=
    stdQuad_halfWidth_sq hC hre_gt
  rw [← Real.sqrt_sq_eq_abs (stdQuadMap C ζ).im,
    ← Real.sqrt_sq (show 0 ≤ (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) by
      have := hC.trans hre_gt; positivity)]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) (by
    rw [show (stdQuadMap C ζ).im ^ 2 = 4 * u ^ 2 * (u ^ 2 - A) by
      rw [hw_im, hu_sub]; dsimp [u]; ring, hhw_sq]
    nlinarith only [mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hu_pos),
      show 0 ≤ u ^ 2 - A from hu_sub ▸ sq_nonneg s.im, show u ^ 2 < T by
        dsimp [u] at hu_pos; dsimp [u, T]; nlinarith only [hu_pos,
          show s.re + C / 2 < x / C + C / 2 by linarith only [hs_re_lt],
          show 0 ≤ x / C + C / 2 by have := hC.trans hre_gt; positivity]])

private lemma mem_stdQuadDomain_mpr {C : ℝ} (hC : 0 < C) {w : ℂ}
    (hx : C < w.re) (hy : |w.im| < stdQuadHalfWidth C w.re) : w ∈ stdQuadDomain C := by
  rw [stdQuadDomain_def]; rw [stdQuadHalfWidth_def] at hy
  set x := w.re; set y := w.im; set A := x + 1 + C ^ 2 / 4; set T := (x / C + C / 2) ^ 2
  have hA_gt : (C / 2 + 1) ^ 2 < A := by dsimp [A]; nlinarith only [hC, hx]
  have hx_pos := hC.trans hx; have hA_pos : 0 < A := lt_trans (by positivity) hA_gt
  have hT_gt_A : A < T := by
    have hTA : T - A = (x ^ 2 - C ^ 2) / C ^ 2 := by dsimp [T, A]; field_simp; ring
    linarith only [hTA, div_pos (by nlinarith only [hC, hx] : 0 < x ^ 2 - C ^ 2) (sq_pos_of_pos hC)]
  have hhw_sq : ((2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2)) ^ 2 = 4 * T * (T - A) :=
    stdQuad_halfWidth_sq hC hx
  have hy_sq_lt : y ^ 2 < 4 * T * (T - A) := by
    rw [← hhw_sq, ← sq_abs y]; nlinarith only [abs_nonneg y,
      show 0 ≤ (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) by positivity, hy]
  set u2 := (A + Real.sqrt (A ^ 2 + y ^ 2)) / 2
  have hu2_ge : A ≤ u2 := by
    dsimp [u2]; linarith only [Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg y] :
      A ^ 2 ≤ A ^ 2 + y ^ 2)]
  have hu2_eq : 4 * u2 * (u2 - A) = y ^ 2 :=
    by dsimp [u2]; nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + y ^ 2)]
  have hu2_lt_T : u2 < T := by
    by_contra hle; rw [not_lt] at hle
    nlinarith only [lt_trans hA_pos hT_gt_A, sub_pos.mpr hT_gt_A, hle, hy_sq_lt, hu2_eq]
  set u := Real.sqrt u2; have hu_sq : u ^ 2 = u2 := Real.sq_sqrt (lt_of_lt_of_le hA_pos hu2_ge).le
  have hu_gt : C / 2 + 1 < u := by
    nlinarith only [hu_sq.symm ▸ lt_of_lt_of_le hA_gt hu2_ge, Real.sqrt_nonneg u2,
      show 0 ≤ C / 2 + 1 by positivity]
  have hu_lt : u < x / C + C / 2 := by
    dsimp [T] at hu2_lt_T
    nlinarith only [hu_sq.symm ▸ hu2_lt_T, Real.sqrt_nonneg u2,
      show 0 < x / C + C / 2 by positivity]
  set α := u - C / 2; set β := y / (2 * u)
  have hβ_sq : β ^ 2 = u2 - A := by
    have hu2_pos : 0 < u2 := lt_of_lt_of_le hA_pos hu2_ge
    dsimp [β]; rw [div_pow, mul_pow, hu_sq]; field_simp [hu2_pos.ne']; linarith only [hu2_eq]
  set s : ℂ := (α : ℂ) + (β : ℂ) * Complex.I; set ζ : ℂ := s ^ 2 - 1
  have hζ_re : ζ.re = x - C * α := by
    have h1 : ζ.re = α ^ 2 - β ^ 2 - 1 := by dsimp [ζ, s]; simp [sq, Complex.mul_re]
    linarith only [h1, hβ_sq,
      show α ^ 2 - u2 + A = x + 1 - C * α by rw [← hu_sq]; dsimp [α, A]; ring]
  refine ⟨ζ, mem_rightHalfPlane_iff.mpr (by
    rw [hζ_re]; have h1 : α < x / C := by dsimp [α]; linarith only [hu_lt]
    rw [lt_div_iff₀ hC] at h1; linarith only [h1]), ?_⟩
  rw [stdQuadMap_def, show (ζ + 1) ^ (1 / 2 : ℂ) = s by
    rw [show ζ + 1 = s ^ (2 : ℕ) by dsimp [ζ]; ring, show (1 / 2 : ℂ) = (2⁻¹ : ℂ) by norm_num]
    exact Complex.sq_cpow_two_inv (by simp [s, show 0 < α by dsimp [α]; linarith only [hu_gt]])]
  refine Complex.ext (by rw [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hζ_re,
    show s.re = α by simp [s]]; ring) ?_
  rw [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, show ζ.im = 2 * α * β by
      dsimp [ζ, s]; simp [sq, Complex.mul_im]; ring, show s.im = β by simp [s],
    show 2 * α * β + C * β = (2 * u) * (y / (2 * u)) by dsimp [α, β]; ring,
    mul_div_cancel₀ y (by linarith only [hu_gt, hC])]

/-- Exact boundary characterization of the standard quadratic domain $\mathcal{R}_C$. -/
theorem mem_stdQuadDomain_iff {C : ℝ} (hC : 0 < C) {w : ℂ} :
    w ∈ stdQuadDomain C ↔ C < w.re ∧ |w.im| < stdQuadHalfWidth C w.re :=
  ⟨mem_stdQuadDomain_mp hC, fun h ↦ mem_stdQuadDomain_mpr hC h.1 h.2⟩

/-- Standard quadratic domains are antitone in $C > 0$. -/
theorem stdQuadDomain_mono {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') :
    stdQuadDomain C' ⊆ stdQuadDomain C := by
  have hC' := lt_of_lt_of_le hC hCC'
  intro w hw; rw [mem_stdQuadDomain_iff hC'] at hw; rw [mem_stdQuadDomain_iff hC]
  refine ⟨lt_of_le_of_lt hCC' hw.1, hw.2.trans_le ?_⟩
  rw [stdQuadHalfWidth_def, stdQuadHalfWidth_def]; have hwpos : 0 < w.re := hC'.trans hw.1
  exact mul_le_mul (by gcongr) (Real.sqrt_le_sqrt (by nlinarith only [hC, hCC']))
    (Real.sqrt_nonneg _) (by positivity)

/-- Every germ $(\mathcal{R}_C)_R$ contains $\mathcal{R}_{C'}$ for sufficiently large $C'$,
with every point satisfying $\Re(\zeta) > C'$. -/
theorem exists_stdQuadDomain_subset_stdQuadGerm {C R : ℝ} (hC : 0 < C) (_hR : 0 < R) :
    ∃ C₀ > R, ∀ C' > C₀, stdQuadDomain C' ⊆ stdQuadGerm C R ∧
      ∀ ζ ∈ stdQuadDomain C', C' < ζ.re := by
  refine ⟨max C R + 1, by linarith only [le_max_right C R], fun C' hC' ↦ ?_⟩
  have hC'_gt_C : C < C' := by linarith only [le_max_left C R, hC']
  have hre : ∀ ζ ∈ stdQuadDomain C', C' < ζ.re :=
    fun ζ hζ ↦ ((mem_stdQuadDomain_iff (hC.trans hC'_gt_C)).mp hζ).1
  refine ⟨fun ζ hζ ↦ mem_stdQuadGerm_iff.mpr
    ⟨stdQuadDomain_mono hC hC'_gt_C.le hζ,
      (by linarith only [le_max_right C R, hC'] : R < C').trans (hre ζ hζ) |>.le⟩, hre⟩

private lemma cpow_half_one_add_mul_I (r : ℝ) : ((r : ℂ) * Complex.I + 1) ^ (1 / 2 : ℂ) =
    (((r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) : ℝ) : ℂ) +
      (((r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) : ℝ) : ℂ) * Complex.I := by
  set z : ℂ := (r : ℂ) * Complex.I + 1
  have hz_norm : ‖z‖ = Real.sqrt (1 + r ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [z]
  have hsqrt : Real.exp (Real.log ‖z‖ / 2) = (r ^ 2 + 1) ^ (1 / 4 : ℝ) := by
    have hpos1 : 0 < r ^ 2 + 1 := by positivity
    rw [hz_norm, add_comm 1 (r ^ 2), Real.sqrt_eq_rpow, Real.log_rpow hpos1,
      show (1 / 2 : ℝ) * Real.log (r ^ 2 + 1) / 2 = Real.log (r ^ 2 + 1) * (1 / 4 : ℝ) by ring,
      ← Real.rpow_def_of_pos hpos1]
  rw [cpow_half_eq_exp fun h ↦ by have := congrArg Complex.re h; simp [z] at this, hsqrt,
    show z.arg = Real.arctan r by
      rw [Complex.arg_of_re_nonneg (by simp [z]), hz_norm, Real.arctan_eq_arcsin]; simp [z]]

/-- Explicit parametrization of $\kappa_C(i r)$ for $r \in \mathbb{R}$. -/
theorem stdQuadMap_I_mul (C r : ℝ) : stdQuadMap C ((r : ℂ) * Complex.I) =
    ((C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) : ℝ) : ℂ) +
      ((r + C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) : ℝ) : ℂ) *
        Complex.I := by
  rw [stdQuadMap_def, cpow_half_one_add_mul_I]; apply Complex.ext <;>
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> ring

/-- Real part of $\kappa_C(i r)$ for $r \in \mathbb{R}$. -/
theorem stdQuadMap_I_mul_re (C r : ℝ) : (stdQuadMap C ((r : ℂ) * Complex.I)).re =
    C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) := by
  rw [stdQuadMap_I_mul]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
    add_zero]

/-- Imaginary part of $\kappa_C(i r)$ for $r \in \mathbb{R}$. -/
theorem stdQuadMap_I_mul_im (C r : ℝ) : (stdQuadMap C ((r : ℂ) * Complex.I)).im =
    r + C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) := by
  rw [stdQuadMap_I_mul]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero, mul_one,
    zero_add]

/-- On the upper boundary $\kappa_C(i r)$ ($r \ge 0$), `stdQuadHalfWidth` reproduces $y(r)$. -/
theorem stdQuadHalfWidth_eq_boundary {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    stdQuadHalfWidth C (C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2)) =
      r + C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) := by
  set z : ℂ := (r : ℂ) * Complex.I + 1; set s : ℂ := z ^ (1 / 2 : ℂ)
  have hs_re : s.re = (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) := by
    have h := congrArg Complex.re (cpow_half_one_add_mul_I r)
    simpa only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
      add_zero] using h
  have hs_im : s.im = (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) := by
    have h := congrArg Complex.im (cpow_half_one_add_mul_I r)
    simpa only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero, mul_one,
      zero_add] using h
  have hs2 : s ^ 2 = z := cpow_half_sq z
  have hre2 : s.re ^ 2 - s.im ^ 2 = 1 := by simpa [z, sq, Complex.mul_re] using congrArg re hs2
  have him2 : 2 * s.re * s.im = r := by
    have h2 := congrArg Complex.im hs2
    simp only [z, sq, Complex.mul_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      one_im, mul_one, mul_zero, add_zero] at h2
    linarith only [h2]
  have hs_im_nn : 0 ≤ s.im := by
    rw [hs_im]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [Real.arctan_nonneg.mpr hr])
        (by linarith only [Real.arctan_lt_pi_div_two r, Real.pi_pos]))
  rw [stdQuadHalfWidth_def, mul_assoc C, mul_assoc C, ← hs_re, ← hs_im,
    show (C * s.re) ^ 2 - C ^ 2 = (C * s.im) ^ 2 by nlinarith only [hre2],
    Real.sqrt_sq (mul_nonneg hC.le hs_im_nn),
    show (2 * (C * s.re) / C ^ 2 + 1) * (C * s.im) =
      2 * s.re * s.im * (C * C / C ^ 2) + C * s.im by ring,
    show C * C / C ^ 2 = 1 by field_simp, mul_one, him2]

/-! ### 2. Complex Quasianalyticity on Standard Quadratic Domains -/

private lemma polynomial_mul_exp_isLittleO_exp_on_stdQuadDomain {C ν α : ℝ} (hC : 0 < C)
    (hνα : ν < α) (P : Polynomial ℂ) :
    (fun ζ ↦ P.eval ζ * Complex.exp (-(α : ℂ) * ζ)) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  set K : ℝ := 2 / C ^ 2 + 2; set M : ℝ := ∑ i ∈ P.support, ‖P.coeff i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have htend : Tendsto (fun x : ℝ ↦ M * (K * x ^ 2) ^ P.natDegree * Real.exp (-(α - ν) * x))
      atTop (𝓝 0) := by
    rw [← mul_zero (M * K ^ P.natDegree)]
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * P.natDegree : ℝ)
      (α - ν) (sub_pos.mpr hνα)).const_mul (M * K ^ P.natDegree)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast x (2 * P.natDegree)]
    push_cast; ring
  rw [Asymptotics.isLittleO_iff]; intro c hc
  rw [eventually_domainFilter_iff]; rcases Metric.tendsto_atTop.mp htend c hc with ⟨R₀, hR₀⟩
  refine ⟨max (max C 1) R₀, fun ζ hζ hζR ↦ ?_⟩
  have hre1 : 1 ≤ ζ.re := (le_trans (le_max_right C 1) (le_max_left _ _)).trans hζR
  have hre_pos : 0 < ζ.re := by linarith only [hre1]
  have him_bd : |ζ.im| ≤ (2 / C ^ 2 + 1) * ζ.re ^ 2 := by
    have h1 := ((mem_stdQuadDomain_iff hC).mp hζ).2; rw [stdQuadHalfWidth_def] at h1
    have hsq : Real.sqrt (ζ.re ^ 2 - C ^ 2) ≤ Real.sqrt (ζ.re ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [sq_nonneg C])
    rw [Real.sqrt_sq hre_pos.le] at hsq
    have hcoeff : 2 * ζ.re / C ^ 2 + 1 ≤ (2 / C ^ 2 + 1) * ζ.re := by
      have hnonneg : 0 ≤ 2 / C ^ 2 := by positivity
      calc 2 * ζ.re / C ^ 2 + 1 = (2 / C ^ 2) * ζ.re + 1 := by ring
        _ ≤ (2 / C ^ 2) * ζ.re + ζ.re := by linarith only [hre1]
        _ = (2 / C ^ 2 + 1) * ζ.re := by ring
    exact h1.le.trans ((mul_le_mul hcoeff hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hnorm_bd : ‖ζ‖ ≤ K * ζ.re ^ 2 := (Complex.norm_le_abs_re_add_abs_im ζ).trans (by
    rw [abs_of_pos hre_pos]; dsimp [K]; linarith only [show ζ.re ≤ ζ.re ^ 2 by nlinarith, him_bd])
  have hP_bd : ‖P.eval ζ‖ ≤ M * (K * ζ.re ^ 2) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (Finset.sum_mul ..).symm)
    have hK2 : 2 ≤ K := by dsimp [K]; linarith only [show (0 : ℝ) ≤ 2 / C ^ 2 by positivity]
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      hnorm_bd i).trans (pow_le_pow_right₀ (by nlinarith only [hre1, hK2])
        (Polynomial.le_natDegree_of_mem_supp _ hi))) (norm_nonneg _)
  have hdist := hR₀ ζ.re ((le_max_right _ _).trans hζR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    at hdist
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show (-(α : ℂ) * ζ).re = -α * ζ.re by simp [Complex.mul_re],
    show (-(ν : ℂ) * ζ).re = -ν * ζ.re by simp [Complex.mul_re],
    show Real.exp (-α * ζ.re) = Real.exp (-(α - ν) * ζ.re) * Real.exp (-ν * ζ.re) by
      rw [← Real.exp_add]; ring_nf, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hP_bd
    (Real.exp_pos _).le).trans hdist.le) (Real.exp_pos _).le

private lemma stdQuadMap_shift_bdd {C : ℝ} {g : ℂ → ℂ} (hC : 0 < C)
    (hg_cont : ContinuousOn (fun w ↦ g (stdQuadMap C (w + 1))) {w : ℂ | 0 ≤ w.re})
    (hdec1 : g =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(1 : ℂ) * ζ)) :
    ∃ B : ℝ, ∀ w : ℂ, 0 ≤ w.re → ‖g (stdQuadMap C (w + 1))‖ ≤ B := by
  have h1 := (Asymptotics.isLittleO_iff.mp hdec1) zero_lt_one
  rw [eventually_domainFilter_iff] at h1; rcases h1 with ⟨R, hR⟩
  let M : ℝ := 2 * (max R 0 / C + 1) ^ 2
  rcases (((isCompact_closedBall (0 : ℂ) M).inter_right
    (isClosed_le continuous_const continuous_re)).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hg_cont.mono fun _ hw ↦ hw.2))).bddAbove with ⟨B₁, hB₁⟩
  refine ⟨max B₁ (Real.exp (-R)), fun w hw ↦ ?_⟩
  by_cases hwM : ‖w‖ ≤ M
  · exact (hB₁ ⟨w, ⟨Metric.mem_closedBall.mpr (by simpa), hw⟩, rfl⟩).trans (le_max_left _ _)
  · rw [not_le] at hwM; let z : ℂ := w + 2
    have hz_re_ge : 2 ≤ z.re := by simp [z]; linarith only [show 0 ≤ w.re from hw]
    have hz_norm : ‖w‖ ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
        Complex.sq_norm, Complex.normSq_apply, show z.re = w.re + 2 by simp [z],
        show z.im = w.im by simp [z]]; nlinarith only [show 0 ≤ w.re from hw]
    have hre_half_ge : max R 0 / C + 1 ≤ (z ^ (1 / 2 : ℂ)).re := by
      have hsum : M ≤ z.re + ‖z‖ := by linarith only [hwM, hz_norm, hz_re_ge]
      dsimp [M] at hsum; have hsq_half : (max R 0 / C + 1) ^ 2 ≤ (z ^ (1 / 2 : ℂ)).re ^ 2 := by
        linarith only [two_mul_sq_re_cpow_half z, hsum]
      nlinarith only [hsq_half, cpow_half_re_pos (by linarith only [hz_re_ge]),
        show 0 ≤ max R 0 / C + 1 by positivity]
    have hζ_mem : stdQuadMap C (w + 1) ∈ stdQuadDomain C := by rw [stdQuadDomain_def]; exact
      ⟨w + 1, mem_rightHalfPlane_iff.mpr (by simp; linarith only [show 0 ≤ w.re from hw]), rfl⟩
    have hζ_re : R ≤ (stdQuadMap C (w + 1)).re := by
      rw [stdQuadMap_def, show w + 1 + 1 = z by dsimp [z]; ring]
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      have hC_mul : R ≤ C * (z ^ (1 / 2 : ℂ)).re := (le_max_left R 0).trans (by
        rw [← mul_div_cancel₀ (max R 0) hC.ne']; exact mul_le_mul_of_nonneg_left
          (by linarith only [hre_half_ge]) hC.le)
      linarith only [show 0 ≤ w.re from hw, hC_mul]
    have hnorm := hR (stdQuadMap C (w + 1)) hζ_mem hζ_re
    rw [Complex.norm_exp, one_mul,
      show (-1 * stdQuadMap C (w + 1)).re = -(stdQuadMap C (w + 1)).re by simp] at hnorm
    exact (hnorm.trans (Real.exp_le_exp.mpr (by linarith only [hζ_re]))).trans (le_max_right _ _)

/-- Il'yashenko's complex quasianalyticity on $\mathcal{R}_C$: if $g$ is holomorphic on
$\mathcal{R}_C$ and decays faster than $\exp(-\nu \zeta)$ uniformly on $\mathcal{R}_C$ for
every $\nu > 0$, then $g \equiv 0$ on $\mathcal{R}_C$. -/
theorem eq_zero_on_stdQuadDomain_of_isLittleO_exp {C : ℝ} {g : ℂ → ℂ} (hC : 0 < C)
    (hg : AnalyticOnNhd ℂ g (stdQuadDomain C))
    (hdec : ∀ ν : ℝ, 0 < ν →
      g =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ)) :
    EqOn g 0 (stdQuadDomain C) := by
  let h : ℂ → ℂ := fun w ↦ g (stdQuadMap C (w + 1)); let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU_mem : ∀ w ∈ U, w + 1 ∈ rightHalfPlane := fun w hw ↦ by
    rw [mem_rightHalfPlane_iff]; simp only [add_re, one_re]; linarith only [show -1 < w.re from hw]
  have hh_ana : AnalyticOnNhd ℂ h U :=
    hg.comp ((analyticOnNhd_stdQuadMap C).comp (analyticOnNhd_id.add analyticOnNhd_const) hU_mem)
      fun w hw ↦ by rw [stdQuadDomain_def]; exact ⟨w + 1, hU_mem w hw, rfl⟩
  have hcl_sub : closure {w : ℂ | 0 < w.re} ⊆ U :=
    ((isClosed_le continuous_const continuous_re).closure_subset_iff.mpr fun _ hw ↦
      le_of_lt hw).trans fun w hw ↦ by change -1 < w.re; linarith only [show 0 ≤ w.re from hw]
  rcases stdQuadMap_shift_bdd hC (hh_ana.continuousOn.mono fun w hw ↦ by
      change -1 < w.re; linarith only [show 0 ≤ w.re from hw]) (hdec 1 zero_lt_one) with ⟨B, hB⟩
  have hh_exp : ∃ c < (2 : ℝ), ∃ B',
      h =O[Bornology.cobounded ℂ ⊓ 𝓟 {w | 0 < w.re}] fun w ↦ Real.exp (B' * ‖w‖ ^ c) :=
    ⟨0, by norm_num, 0, Asymptotics.isBigO_iff.mpr ⟨max B 0,
      eventually_inf_principal.mpr (Filter.Eventually.of_forall fun w hw ↦ by
        simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
        exact (hB w hw.le).trans (le_max_left _ _))⟩⟩
  have hh_super : SuperpolynomialDecay atTop Real.exp fun x : ℝ ↦ ‖h x‖ := by
    intro n; rw [Metric.tendsto_atTop]; intro ε hε
    have hdec_n := Asymptotics.isLittleO_iff.mp (hdec (n + 1 : ℝ) (by positivity)) (half_pos hε)
    rw [eventually_domainFilter_iff] at hdec_n; rcases hdec_n with ⟨R, hR⟩
    refine ⟨max R 0, fun x hx ↦ ?_⟩; have hx0 : 0 ≤ x := (le_max_right R 0).trans hx
    have hx1 : (x : ℂ) + 1 ∈ rightHalfPlane :=
      mem_rightHalfPlane_iff.mpr (by simp; linarith only [hx0])
    have hre_gt : x < (stdQuadMap C ((x : ℂ) + 1)).re := by
      have := stdQuadMap_re_gt_add hC hx1
      simp only [add_re, ofReal_re, one_re] at this; linarith only [this, hC]
    have hbd := hR (stdQuadMap C ((x : ℂ) + 1))
      (by rw [stdQuadDomain_def]; exact ⟨(x : ℂ) + 1, hx1, rfl⟩)
      (by linarith only [(le_max_left R 0).trans hx, hre_gt])
    rw [Complex.norm_exp, show (-(n + 1 : ℝ) * (stdQuadMap C ((x : ℂ) + 1) : ℂ)).re =
      -(n + 1 : ℝ) * (stdQuadMap C ((x : ℂ) + 1)).re by simp] at hbd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-(n + 1 : ℝ) * (stdQuadMap C ((x : ℂ) + 1)).re) ≤
        Real.exp (-(n + 1 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by nlinarith only [hre_gt, show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity])
    have hbd' : ‖h x‖ ≤ ε / 2 * Real.exp (-(n + 1 : ℝ) * x) :=
      hbd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    calc Real.exp x ^ n * ‖h x‖
        ≤ Real.exp x ^ n * (ε / 2 * Real.exp (-(n + 1 : ℝ) * x)) :=
          mul_le_mul_of_nonneg_left hbd' (by positivity)
      _ = ε / 2 * Real.exp (-x) := by
          rw [← mul_assoc, mul_comm (Real.exp x ^ n), mul_assoc, ← Real.exp_nat_mul,
            ← Real.exp_add, show (n : ℝ) * x + -(n + 1 : ℝ) * x = -x by ring]
      _ < ε := by nlinarith only [hε, Real.exp_le_one_iff.mpr (by linarith only [hx0] : -x ≤ 0)]
  have hh_zero : EqOn h 0 {w : ℂ | 0 ≤ w.re} :=
    PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
      ⟨(hh_ana.mono fun _ hw ↦ hcl_sub (subset_closure hw)).differentiableOn,
        hh_ana.continuousOn.mono hcl_sub⟩ hh_exp hh_super ⟨B, fun x ↦ hB (x * Complex.I) (by simp)⟩
  have hderiv : HasStrictDerivAt (stdQuadMap C)
      (1 + (C : ℂ) * ((1 / 2 : ℂ) * (3 : ℂ) ^ ((1 / 2 : ℂ) - 1))) 2 := by
    rw [show stdQuadMap C = fun ζ ↦ ζ + (C : ℂ) * (ζ + 1) ^ (1 / 2 : ℂ) from
      funext (stdQuadMap_def C)]
    have hc : HasStrictDerivAt (fun ζ : ℂ ↦ (ζ + 1) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (2 + 1 : ℂ) ^ ((1 / 2 : ℂ) - 1) * 1) 2 :=
      ((hasStrictDerivAt_id 2).add_const 1).cpow_const
        (Complex.mem_slitPlane_iff.mpr (.inl (by norm_num)))
    simpa [Pi.add_def, show (2 : ℂ) + 1 = 3 by norm_num] using
      (hasStrictDerivAt_id 2).add (hc.const_mul (C : ℂ))
  have hderiv_ne : 1 + (C : ℂ) * ((1 / 2 : ℂ) * (3 : ℂ) ^ ((1 / 2 : ℂ) - 1)) ≠ 0 := by
    intro h0; have hre0 := congrArg Complex.re h0
    rw [show (3 : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((3 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        show ((1 / 2 : ℂ) - 1) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by norm_num)]] at hre0
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_mul,
      zero_re] at hre0; norm_num at hre0
    nlinarith only [hC, hre0, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-1 / 2)]
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_stdQuadDomain C)
    (by rw [stdQuadDomain_def]; exact ⟨2, mem_rightHalfPlane_iff.mpr (by norm_num), rfl⟩) ?_
  change ∀ᶠ ζ in 𝓝 (stdQuadMap C 2), g ζ = 0
  rw [← hderiv.map_nhds_eq hderiv_ne, Filter.eventually_map]
  exact Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num))
    fun ζ (hζ : 1 < ζ.re) ↦ by
      have hz := hh_zero (show (0 : ℝ) ≤ (ζ - 1).re by simp; linarith only [hζ])
      dsimp [h] at hz; rwa [sub_add_cancel] at hz

/-- Two functions holomorphic on $\mathcal{R}_C$ with the same Dulac asymptotic expansion agree
identically on $\mathcal{R}_C$. -/
theorem eq_of_hasDulacExpansionOn_same {C : ℝ} {f g : ℂ → ℂ} {s : ComplexDulacSeries}
    (hC : 0 < C) (hf : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hg : AnalyticOnNhd ℂ g (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    (hgs : HasDulacExpansionOn g s (stdQuadDomain C)) : EqOn f g (stdQuadDomain C) := by
  rw [hasDulacExpansionOn_iff] at hfs hgs
  intro ζ hζ; refine sub_eq_zero.mp (eq_zero_on_stdQuadDomain_of_isLittleO_exp hC (hf.sub hg)
    (fun ν hν ↦ ((hfs ν hν).sub (hgs ν hν)).congr' (Filter.Eventually.of_forall fun w ↦ by
      change f w - s.evalTrunc ν w - (g w - s.evalTrunc ν w) = (f - g) w; simp [Pi.sub_apply])
      EventuallyEq.rfl) hζ)

/-- A holomorphic function on $\mathcal{R}_C$ whose Dulac expansion has zero exponential terms
equals its affine leading part $\alpha \zeta + \beta$ on $\mathcal{R}_C$. -/
theorem eq_affine_of_hasDulacExpansionOn_trivial {C : ℝ} {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hC : 0 < C) (hf : AnalyticOnNhd ℂ f (stdQuadDomain C))
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) (htriv : ∀ α : ℝ, s.polyCoeff α = 0) :
    ∀ ζ ∈ stdQuadDomain C, f ζ = (s.linCoeff : ℂ) * ζ + s.constCoeff := by
  refine eq_of_hasDulacExpansionOn_same hC hf
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const) hfs ?_
  rw [hasDulacExpansionOn_iff]; intro ν _
  rw [show (fun ζ ↦ ((s.linCoeff : ℂ) * ζ + s.constCoeff) - s.evalTrunc ν ζ) = 0 from by
    ext ζ; have h0 : s.supportLE ν = ∅ := by ext α; simp [htriv α]
    rw [ComplexDulacSeries.evalTrunc_def, h0, Finset.sum_empty, add_zero]; simp]
  exact Asymptotics.isLittleO_zero _ _

private lemma real_axis_tendsto_domainFilter {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (domainFilter (stdQuadDomain C)) := by
  rw [domainFilter_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  refine ⟨tendsto_id, (eventually_gt_atTop C).mono fun x hx ↦ ?_⟩
  have hx0 : 0 < x := hC.trans hx
  rw [mem_stdQuadDomain_iff hC, stdQuadHalfWidth_def]
  exact ⟨by simpa using hx, by
    simpa using mul_pos (by positivity : (0 : ℝ) < 2 * x / C ^ 2 + 1)
      (Real.sqrt_pos.mpr (by nlinarith only [hC, hx]))⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, g i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hg i (mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (mem_insert_of_mem hj))

private lemma isLittleO_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    {l : Filter ℂ} {h : ℂ → ℂ} (hg : ∀ i ∈ s, g i =o[l] h) : (fun ζ ↦ ∑ i ∈ s, g i ζ) =o[l] h := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hg i (mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (mem_insert_of_mem hj))

private lemma polynomial_eval_tendsto_zero_imp_eq_zero {P : Polynomial ℂ}
    (htend : Tendsto (fun x : ℝ ↦ P.eval (x : ℂ)) atTop (𝓝 0)) : P = 0 := by
  by_contra hP; set d := P.natDegree
  have hdiv : Tendsto (fun x : ℝ ↦ P.eval (x : ℂ) / (x : ℂ) ^ d) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε; rcases htend ε hε with ⟨R, hR⟩
    refine ⟨max R 1, fun x hx ↦ ?_⟩; have hx1 : 1 ≤ x := (le_max_right R 1).trans hx
    have h1 := hR x ((le_max_left R 1).trans hx)
    rw [dist_zero_right] at h1 ⊢
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (by rw [Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hx1])]; exact one_le_pow₀ hx1)).trans_lt h1
  have hsum : Tendsto
      (fun x : ℝ ↦ ∑ i ∈ Finset.range d, P.coeff i * (x : ℂ) ^ i / (x : ℂ) ^ d) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range d) _ fun i hi ↦ by
      have hid : i < d := Finset.mem_range.mp hi
      have hpow : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ i / (x : ℂ) ^ d) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hid))).congr'
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
            rw [Function.comp_apply]; dsimp only
            rw [norm_div, Complex.norm_pow, Complex.norm_pow,
              Complex.norm_real, Real.norm_of_nonneg hx.le,
              show x ^ d = x ^ i * x ^ (d - i) by rw [← pow_add, Nat.add_sub_cancel' hid.le]]
            field_simp [hx.ne'])
      simpa using ((tendsto_const_nhds (x := P.coeff i)).mul hpow).congr'
        (Filter.Eventually.of_forall fun x ↦ by ring)
  have hsub := hdiv.sub hsum; rw [sub_zero] at hsub
  exact (Polynomial.leadingCoeff_ne_zero.mpr hP) (tendsto_nhds_unique tendsto_const_nhds
    (hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, Finset.sum_div,
        show P.coeff d = P.leadingCoeff from rfl,
        mul_div_cancel_right₀ _ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hx.ne'))]; ring)))

private lemma polynomial_mul_exp_neg_tendsto_zero (P : Polynomial ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-(δ : ℂ) * x)) atTop (𝓝 0) := by
  have hlo := (polynomial_mul_exp_isLittleO_exp_on_stdQuadDomain
    one_pos (half_lt_self hδ) P).comp_tendsto (real_axis_tendsto_domainFilter one_pos)
  have hexp : Tendsto (fun x : ℝ ↦ Complex.exp (-((δ / 2 : ℝ) : ℂ) * (x : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun x : ℝ ↦ Real.exp (-(δ / 2) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith only [hδ] : -(δ / 2) < 0))
    exact hre.congr fun x ↦ by
      rw [Complex.norm_exp, show (-((δ / 2 : ℝ) : ℂ) * (x : ℂ)).re = -(δ / 2) * x by
        simp [Complex.mul_re]]
  exact hlo.tendsto_zero_of_tendsto hexp

private lemma support_sum_tendsto_zero (s : ComplexDulacSeries) (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ ∑ α ∈ s.supportLE ν,
      (s.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x)) atTop (𝓝 0) :=
  tendsto_finset_sum_zero (s.supportLE ν) _ fun α hα ↦ polynomial_mul_exp_neg_tendsto_zero
    (s.polyCoeff α) (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1)

private lemma eq_of_dulacExpansion_atTop {f : ℂ → ℂ} {s₁ s₂ : ComplexDulacSeries}
    (h₁ : ∀ ν : ℝ, 0 < ν →
      (fun x : ℝ ↦ f (x : ℂ) - s₁.evalTrunc ν (x : ℂ)) =o[atTop] fun x : ℝ ↦ Real.exp (-ν * x))
    (h₂ : ∀ ν : ℝ, 0 < ν →
      (fun x : ℝ ↦ f (x : ℂ) - s₂.evalTrunc ν (x : ℂ)) =o[atTop] fun x : ℝ ↦ Real.exp (-ν * x)) :
    s₁ = s₂ := by
  have hdiff : ∀ ν : ℝ, 0 < ν →
      (fun x : ℝ ↦ s₁.evalTrunc ν (x : ℂ) - s₂.evalTrunc ν (x : ℂ)) =o[atTop]
        fun x : ℝ ↦ Real.exp (-ν * x) := fun ν hν ↦
    ((h₂ ν hν).sub (h₁ ν hν)).congr' (Filter.Eventually.of_forall fun x ↦ by
      change f (x : ℂ) - s₂.evalTrunc ν (x : ℂ) - (f (x : ℂ) - s₁.evalTrunc ν (x : ℂ)) = _; ring)
      EventuallyEq.rfl
  have hdiff0 := (hdiff 1 zero_lt_one).tendsto_zero_of_tendsto
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp)
  have hinv : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_inv_atTop_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le])
  have hsum_diff : Tendsto (fun x : ℝ ↦ (s₁.constCoeff - s₂.constCoeff) +
      (∑ α ∈ s₁.supportLE 1, (s₁.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x) -
        ∑ α ∈ s₂.supportLE 1, (s₂.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x)))
      atTop (𝓝 (s₁.constCoeff - s₂.constCoeff)) := by
    simpa using tendsto_const_nhds.add
      ((support_sum_tendsto_zero s₁ 1).sub (support_sum_tendsto_zero s₂ 1))
  have hlin : s₁.linCoeff = s₂.linCoeff := by
    have hc : Tendsto (fun _ : ℝ ↦ ((s₁.linCoeff - s₂.linCoeff : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hsub := (hdiff0.mul hinv).sub (hsum_diff.mul hinv)
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def]
      field_simp [Complex.ofReal_ne_zero.mpr hx.ne']; push_cast; ring
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc))
  have hconst : s₁.constCoeff = s₂.constCoeff := by
    have h2 : Tendsto (fun x : ℝ ↦ (s₁.constCoeff - s₂.constCoeff) +
        (∑ α ∈ s₁.supportLE 1, (s₁.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x) -
          ∑ α ∈ s₂.supportLE 1, (s₂.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x)))
        atTop (𝓝 0) := hdiff0.congr fun x ↦ by
      rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def, hlin]; ring
    exact sub_eq_zero.mp (tendsto_nhds_unique hsum_diff h2)
  have hpoly : ∀ α : ℝ, s₁.polyCoeff α = s₂.polyCoeff α := by
    intro α₀; set ν : ℝ := max α₀ 1; set F : Finset ℝ := s₁.supportLE ν ∪ s₂.supportLE ν
    set D : Finset ℝ := F.filter fun α ↦ s₁.polyCoeff α ≠ s₂.polyCoeff α
    have hF_le : ∀ α ∈ F, α ≤ ν := fun α hα ↦ by
      rcases Finset.mem_union.mp hα with h | h <;>
        exact (ComplexDulacSeries.mem_supportLE_iff.mp h).2
    by_cases hD : D.Nonempty
    · exfalso; set αm : ℝ := D.min' hD; have hαm := Finset.mem_filter.mp (Finset.min'_mem D hD)
      have hlt_eq : ∀ α ∈ F, α < αm → s₁.polyCoeff α = s₂.polyCoeff α := fun α hα hlt ↦ by
        by_contra hne; exact (Finset.min'_le D α (Finset.mem_filter.mpr ⟨hα, hne⟩)).not_gt hlt
      let term : ℝ → ℝ → ℂ := fun α x ↦
        (s₁.polyCoeff α - s₂.polyCoeff α).eval (x : ℂ) * Complex.exp (-((α - αm : ℝ) : ℂ) * x)
      have hFsub (t : ComplexDulacSeries) (ht : t.supportLE ν ⊆ F) (x : ℝ) :
          ∑ α ∈ t.supportLE ν, (t.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x) =
            ∑ α ∈ F, (t.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x) :=
        Finset.sum_subset ht fun α hα hn ↦ by
          rw [show t.polyCoeff α = 0 from by
            by_contra hne
            exact hn (ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hne, hF_le α hα⟩)]
          simp
      have hαm_mem : αm ∈ F := hαm.1
      have hdiff_eq (x : ℝ) : (Real.exp (αm * x) : ℂ) *
          (s₁.evalTrunc ν (x : ℂ) - s₂.evalTrunc ν (x : ℂ)) =
          (s₁.polyCoeff αm - s₂.polyCoeff αm).eval (x : ℂ) +
            ∑ α ∈ F.erase αm, term α x := by
        rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def, hlin, hconst,
          add_sub_add_left_eq_sub, hFsub s₁ Finset.subset_union_left x,
          hFsub s₂ Finset.subset_union_right x, ← Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_congr rfl fun α _ ↦ show (Real.exp (αm * x) : ℂ) *
              ((s₁.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x) -
                (s₂.polyCoeff α).eval (x : ℂ) * Complex.exp (-(α : ℂ) * x)) = term α x from by
            dsimp only [term]
            rw [Polynomial.eval_sub, Complex.ofReal_exp, mul_sub, mul_left_comm,
              mul_left_comm _ ((s₂.polyCoeff α).eval _), ← Complex.exp_add,
              show ((αm * x : ℝ) : ℂ) + -(α : ℂ) * x = -((α - αm : ℝ) : ℂ) * x by
                push_cast; ring,
              sub_mul],
          ← Finset.add_sum_erase F (fun α ↦ term α x) hαm_mem]
        simp [term]
      have hbigO : (fun x : ℝ ↦ (Real.exp (αm * x) : ℂ)) =O[atTop]
          fun x : ℝ ↦ Real.exp (ν * x) :=
        Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
          rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by nlinarith only [hF_le αm hαm.1, hx])⟩
      have hlhs : Tendsto (fun x : ℝ ↦ (Real.exp (αm * x) : ℂ) *
          (s₁.evalTrunc ν (x : ℂ) - s₂.evalTrunc ν (x : ℂ))) atTop (𝓝 0) :=
        (hbigO.mul_isLittleO (hdiff ν (by positivity))).tendsto_zero_of_tendsto
          ((tendsto_const_nhds (x := (1 : ℝ))).congr fun x ↦ by
            rw [← Real.exp_add, show ν * x + -ν * x = 0 by ring, Real.exp_zero])
      have htail : Tendsto (fun x : ℝ ↦ ∑ α ∈ F.erase αm, term α x) atTop (𝓝 0) :=
        tendsto_finset_sum_zero (F.erase αm) term fun α hα ↦ by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hα) with hlt | hgt
          · rw [show term α = fun _ ↦ 0 from funext fun x ↦ by
              simp [term, hlt_eq α (Finset.mem_of_mem_erase hα) hlt]]; exact tendsto_const_nhds
          · exact polynomial_mul_exp_neg_tendsto_zero _ (sub_pos.mpr hgt)
      have hsub := hlhs.sub htail; rw [sub_zero] at hsub
      exact (sub_ne_zero.mpr hαm.2) (polynomial_eval_tendsto_zero_imp_eq_zero
        (hsub.congr fun x ↦ by rw [hdiff_eq x]; ring))
    · by_contra hne; exact hD ⟨α₀, Finset.mem_filter.mpr ⟨if h1 : s₁.polyCoeff α₀ = 0 then
        Finset.mem_union_right _ (ComplexDulacSeries.mem_supportLE_iff.mpr
          ⟨by rw [← h1]; exact Ne.symm hne, le_max_left _ _⟩)
        else Finset.mem_union_left _
          (ComplexDulacSeries.mem_supportLE_iff.mpr ⟨h1, le_max_left _ _⟩), hne⟩⟩
  exact ComplexDulacSeries.ext hlin hconst (funext hpoly)

private lemma hasDulacExpansionOn_atTop {C : ℝ} {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hC : 0 < C) (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) :
    ∀ ν : ℝ, 0 < ν → (fun x : ℝ ↦ f (x : ℂ) - s.evalTrunc ν (x : ℂ)) =o[atTop]
      fun x : ℝ ↦ Real.exp (-ν * x) := by
  rw [hasDulacExpansionOn_iff] at hfs; intro ν hν
  refine ((hfs ν hν).comp_tendsto (real_axis_tendsto_domainFilter hC)).trans_isBigO
    (Asymptotics.isBigO_of_le _ fun x ↦ ?_)
  rw [Function.comp_apply, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le,
    show (-(ν : ℂ) * (x : ℂ)).re = -ν * x by simp [Complex.mul_re]]

/-- Uniqueness of the Dulac asymptotic expansion of a function on $\mathcal{R}_C$. -/
theorem dulacSeries_unique_on_stdQuadDomain {C : ℝ} {f : ℂ → ℂ} {s₁ s₂ : ComplexDulacSeries}
    (hC : 0 < C) (h₁ : HasDulacExpansionOn f s₁ (stdQuadDomain C))
    (h₂ : HasDulacExpansionOn f s₂ (stdQuadDomain C)) : s₁ = s₂ :=
  eq_of_dulacExpansion_atTop (hasDulacExpansionOn_atTop hC h₁) (hasDulacExpansionOn_atTop hC h₂)

/-- Equivalence between `HasDulacExpansionOn` via `evalTrunc` and the indexed finite-sum
formulation along any strictly increasing unbounded sequence covering the support of `s`. -/
theorem hasDulacExpansionOn_iff_exists_nat {C : ℝ} {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hC : 0 < C) {a : ℕ → ℝ} (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop)
    (ha_cov : ∀ α : ℝ, s.polyCoeff α ≠ 0 → α ∈ Set.range a) :
    HasDulacExpansionOn f s (stdQuadDomain C) ↔
      ∀ ν : ℝ, 0 < ν → ∃ N : ℕ, ν < a N ∧
        (fun ζ ↦ f ζ - ((s.linCoeff : ℂ) * ζ + s.constCoeff +
          ∑ i ∈ Finset.range N, (s.polyCoeff (a i)).eval ζ * Complex.exp (-(a i : ℂ) * ζ)))
          =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  have hdiff_o : ∀ (ν : ℝ) (N : ℕ), ν < a N →
      (fun ζ ↦ ((s.linCoeff : ℂ) * ζ + s.constCoeff +
          ∑ i ∈ Finset.range N, (s.polyCoeff (a i)).eval ζ * Complex.exp (-(a i : ℂ) * ζ)) -
        s.evalTrunc ν ζ) =o[domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
    intro ν N hN; let T := (Finset.range N).filter fun i ↦ ν < a i
    let L := ((Finset.range N).filter fun i ↦ ¬ ν < a i).filter fun i ↦ s.polyCoeff (a i) ≠ 0
    rw [show (fun ζ ↦ ((s.linCoeff : ℂ) * ζ + s.constCoeff +
          ∑ i ∈ Finset.range N, (s.polyCoeff (a i)).eval ζ * Complex.exp (-(a i : ℂ) * ζ)) -
        s.evalTrunc ν ζ) =
        fun ζ ↦ ∑ i ∈ T, (s.polyCoeff (a i)).eval ζ * Complex.exp (-(a i : ℂ) * ζ) from
      funext fun ζ ↦ by
        rw [ComplexDulacSeries.evalTrunc_def]
        let g : ℕ → ℂ := fun i ↦ (s.polyCoeff (a i)).eval ζ * Complex.exp (-(a i : ℂ) * ζ)
        have hsp1 := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i ↦ ν < a i) g
        have hsp2 := Finset.sum_filter_add_sum_filter_not
          ((Finset.range N).filter fun i ↦ ¬ ν < a i) (fun i ↦ s.polyCoeff (a i) ≠ 0) g
        have hZ0 : ∑ i ∈ ((Finset.range N).filter fun i ↦ ¬ ν < a i).filter
            (fun i ↦ ¬ s.polyCoeff (a i) ≠ 0), g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          simp [g, not_not.mp (Finset.mem_filter.mp hi).2]
        have hL_eq : ∑ i ∈ L, g i =
            ∑ α ∈ s.supportLE ν, (s.polyCoeff α).eval ζ * Complex.exp (-(α : ℂ) * ζ) :=
          Finset.sum_bij (fun i _ ↦ a i) (fun i hi ↦ ComplexDulacSeries.mem_supportLE_iff.mpr
              ⟨(Finset.mem_filter.mp hi).2,
                not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
            (fun _ _ _ _ he ↦ ha_mono.injective he) (fun α hα ↦ by
              have hα' := ComplexDulacSeries.mem_supportLE_iff.mp hα
              rcases ha_cov α hα'.1 with ⟨i, rfl⟩
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (by by_contra hge; rw [not_lt] at hge
                    exact (hN.trans_le (ha_mono.monotone hge)).not_ge hα'.2),
                not_lt.mpr hα'.2⟩, hα'.1⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [← hsp2, hZ0, add_zero] at hsp1; rw [← hsp1, hL_eq]; ring]
    exact isLittleO_finset_sum T _ fun i hi ↦
      polynomial_mul_exp_isLittleO_exp_on_stdQuadDomain hC (Finset.mem_filter.mp hi).2 _
  rw [hasDulacExpansionOn_iff]; refine ⟨fun hs ν hν ↦ ?_, fun hex ν hν ↦ ?_⟩
  · rcases (ha_top.eventually_gt_atTop ν).exists with ⟨N, hN⟩
    exact ⟨N, hN, ((hs ν hν).sub (hdiff_o ν N hN)).congr' (Filter.Eventually.of_forall fun ζ ↦ by
      change f ζ - s.evalTrunc ν ζ - (_ - s.evalTrunc ν ζ) = _; ring) EventuallyEq.rfl⟩
  · rcases hex ν hν with ⟨N, hN, hlo⟩
    exact (hlo.add (hdiff_o ν N hN)).congr' (Filter.Eventually.of_forall fun ζ ↦ by
      change _ + (_ - s.evalTrunc ν ζ) = _; ring) EventuallyEq.rfl

/-! ### 3. Real Dulac Germs and Real Dulac Series -/

/-- If a function admits a complex Dulac expansion on $\mathcal{R}_C$ and maps
$\mathcal{R}_C \cap \{\Im(\zeta) = 0\}$ into $\{\Im(\zeta) = 0\}$, then $\beta$ and all
coefficients of $P_\alpha$ are real. -/
theorem isReal_coeffs_of_hasDulacExpansionOn_realAxis {C : ℝ} {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hC : 0 < C)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    (hreal : MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0}) :
    s.constCoeff.im = 0 ∧ ∀ α : ℝ, ∀ n : ℕ, ((s.polyCoeff α).coeff n).im = 0 := by
  let sConj : ComplexDulacSeries :=
    { linCoeff := s.linCoeff, linCoeff_pos := s.linCoeff_pos
      constCoeff := starRingEnd ℂ s.constCoeff
      polyCoeff := fun α ↦ (s.polyCoeff α).map (starRingEnd ℂ)
      exists_finset_gens := by rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩; exact
        ⟨S, hSpos, fun α hα ↦ hSmem α fun h0 ↦ hα (by rw [h0, Polynomial.map_zero])⟩ }
  have hs_real := hasDulacExpansionOn_atTop hC hfs
  have hsConj_real : ∀ ν : ℝ, 0 < ν →
      (fun x : ℝ ↦ f (x : ℂ) - sConj.evalTrunc ν (x : ℂ)) =o[atTop]
        fun x : ℝ ↦ Real.exp (-ν * x) := by
    intro ν hν; rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [(Asymptotics.isLittleO_iff.mp (hs_real ν hν)) hc,
      eventually_gt_atTop C] with x hx hCx
    have hx_pos : 0 < x := hC.trans hCx
    have hx_mem : (x : ℂ) ∈ stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0} :=
      ⟨(mem_stdQuadDomain_iff hC).mpr ⟨by simpa using hCx, by
        rw [stdQuadHalfWidth_def]; simp only [ofReal_im, abs_zero, ofReal_re]
        exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith only [hC, hCx]))⟩, by simp⟩
    have heval_star : starRingEnd ℂ (s.evalTrunc ν (x : ℂ)) = sConj.evalTrunc ν (x : ℂ) := by
      rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def,
        show sConj.supportLE ν = s.supportLE ν from by
          ext α; simp only [ComplexDulacSeries.mem_supportLE_iff, sConj]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h0 ↦ h1 (by rw [h0, Polynomial.map_zero]), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun h0 ↦ h1 ?_, h2⟩⟩
          ext n
          have hn := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
          exact (map_eq_zero (starRingEnd ℂ)).mp hn,
        map_add, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sum]
      change ((s.linCoeff : ℂ) * (x : ℂ) + starRingEnd ℂ s.constCoeff +
          ∑ α ∈ s.supportLE ν, starRingEnd ℂ ((s.polyCoeff α).eval (x : ℂ) *
            Complex.exp (-(α : ℂ) * (x : ℂ)))) =
        ((s.linCoeff : ℂ) * (x : ℂ) + starRingEnd ℂ s.constCoeff +
          ∑ α ∈ s.supportLE ν, ((s.polyCoeff α).map (starRingEnd ℂ)).eval (x : ℂ) *
            Complex.exp (-(α : ℂ) * (x : ℂ)))
      congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
        Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, map_pow, Complex.conj_ofReal]
    rw [show f (x : ℂ) - sConj.evalTrunc ν (x : ℂ) =
      starRingEnd ℂ (f (x : ℂ) - s.evalTrunc ν (x : ℂ)) by
        rw [map_sub, Complex.conj_eq_iff_im.mpr (hreal hx_mem), heval_star],
      Complex.norm_conj]; exact hx
  have heq : s = sConj := eq_of_dulacExpansion_atTop hs_real hsConj_real
  refine ⟨Complex.conj_eq_iff_im.mp (congrArg ComplexDulacSeries.constCoeff heq).symm,
    fun α n ↦ Complex.conj_eq_iff_im.mp ?_⟩
  simpa [sConj, Polynomial.coeff_map] using
    (congrArg (fun t : ComplexDulacSeries ↦ (t.polyCoeff α).coeff n) heq).symm

/-- If in addition $0 \le \Re(\beta)$, then the Dulac series is a real Dulac series. -/
theorem isReal_of_hasDulacExpansionOn_realAxis {C : ℝ} {f : ℂ → ℂ} {s : ComplexDulacSeries}
    (hC : 0 < C) (hfs : HasDulacExpansionOn f s (stdQuadDomain C))
    (hreal : MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0})
    (hβ : 0 ≤ s.constCoeff.re) : s.IsReal := by
  have h := isReal_coeffs_of_hasDulacExpansionOn_realAxis hC hfs hreal
  rw [ComplexDulacSeries.isReal_iff]; exact ⟨h.1, hβ, h.2⟩

/-! ### 4. Logarithmic and $z$-Chart Bridge -/

/-- Multiplication on $\widetilde{\mathbb{C}}$, corresponding to addition in the $\zeta$-chart. -/
def RiemannLogSurface.mul (w z : RiemannLogSurface) : RiemannLogSurface :=
  { radius := w.radius * z.radius, radius_pos := mul_pos w.radius_pos z.radius_pos
    arg := w.arg + z.arg }

/-- Radius coordinate of `RiemannLogSurface.mul`. -/
@[simp] theorem RiemannLogSurface.mul_radius (w z : RiemannLogSurface) :
    (w.mul z).radius = w.radius * z.radius := by unfold RiemannLogSurface.mul; rfl

/-- Argument coordinate of `RiemannLogSurface.mul`. -/
@[simp] theorem RiemannLogSurface.mul_arg (w z : RiemannLogSurface) :
    (w.mul z).arg = w.arg + z.arg := by unfold RiemannLogSurface.mul; rfl

/-- `logChart` sends `RiemannLogSurface.mul` to addition in $\mathbb{C}$. -/
@[simp] theorem logChart_mul (w z : RiemannLogSurface) :
    logChart (w.mul z) = logChart w + logChart z := by
  rw [logChart_def, logChart_def, logChart_def, RiemannLogSurface.mul_radius,
    RiemannLogSurface.mul_arg, Real.log_mul w.radius_pos.ne' z.radius_pos.ne']; push_cast; ring

/-- `expNegChart` sends addition in $\mathbb{C}$ to `RiemannLogSurface.mul`. -/
@[simp] theorem expNegChart_add (ζ₁ ζ₂ : ℂ) :
    expNegChart (ζ₁ + ζ₂) = (expNegChart ζ₁).mul (expNegChart ζ₂) := by
  apply RiemannLogSurface.ext
  · rw [expNegChart_radius, RiemannLogSurface.mul_radius, expNegChart_radius, expNegChart_radius,
      add_re, neg_add, Real.exp_add]
  · rw [expNegChart_arg, RiemannLogSurface.mul_arg, expNegChart_arg, expNegChart_arg, add_im]
    ring

/-- The lift $\widetilde{f}(z) = \exp(-f(-\log z))$ of $f : \mathbb{C} \to \mathbb{C}$ to
$\widetilde{\mathbb{C}}$. -/
def logChartLift (f : ℂ → ℂ) (z : RiemannLogSurface) : RiemannLogSurface :=
  expNegChart (f (logChart z))

/-- Definitional formula for `logChartLift`. -/
theorem logChartLift_def (f : ℂ → ℂ) :
    logChartLift f = fun z ↦ expNegChart (f (logChart z)) := by unfold logChartLift; rfl

/-- Application formula for `logChartLift`. -/
@[simp] theorem logChartLift_apply (f : ℂ → ℂ) (z : RiemannLogSurface) :
    logChartLift f z = expNegChart (f (logChart z)) := by unfold logChartLift; rfl

/-- Conjugating `logChartLift f` by `expNegChart` recovers `f`. -/
theorem logChart_logChartLift_expNegChart (f : ℂ → ℂ) (ζ : ℂ) :
    logChart (logChartLift f (expNegChart ζ)) = f ζ := by
  rw [logChartLift_apply, logChart_expNegChart, logChart_expNegChart]

/-- Analyticity on $\widetilde{\mathbb{C}}$ of `logChartLift f` on `expNegChart '' D` is
equivalent to analyticity of `f` on `D`. -/
theorem analyticOnLogSurface_logChartLift (f : ℂ → ℂ) (D : Set ℂ) :
    AnalyticOnLogSurface (logChartLift f) (expNegChart '' D) ↔ AnalyticOnNhd ℂ f D := by
  rw [analyticOnLogSurface_def,
    show logChart '' (expNegChart '' D) = D by ext ζ; simp [logChart_expNegChart],
    show (fun ζ ↦ logChart (logChartLift f (expNegChart ζ))) = f from
      funext (logChart_logChartLift_expNegChart f)]

/-- Conjugating Abel's equation $\varphi \circ f = \varphi + \beta$ in the $\zeta$-chart to
Schröder's equation $\widetilde{\varphi} \circ \widetilde{f} = \lambda \widetilde{\varphi}$ in
the $z$-chart with $\lambda = \mathrm{e}^{-\beta} \in \widetilde{\mathbb{C}}$. -/
theorem schroeder_of_abel_logChart {f φ : ℂ → ℂ} {β : ℂ} {D : Set ℂ}
    (habel : ∀ ζ ∈ D, φ (f ζ) = φ ζ + β) : ∀ z ∈ expNegChart '' D,
      logChartLift φ (logChartLift f z) = (expNegChart β).mul (logChartLift φ z) := by
  rintro z ⟨ζ, hζ, rfl⟩; rw [logChartLift_apply, logChartLift_apply, logChart_expNegChart,
    logChart_expNegChart, logChartLift_apply, logChart_expNegChart, habel ζ hζ, add_comm,
    expNegChart_add]

/-- Conversely, Schröder's equation in the $z$-chart conjugates to Abel's equation in the
$\zeta$-chart. -/
theorem abel_of_schroeder_logChart {f φ : RiemannLogSurface → RiemannLogSurface} {β : ℂ}
    {A : Set RiemannLogSurface} (hsch : ∀ z ∈ A, φ (f z) = (expNegChart β).mul (φ z)) :
    ∀ ζ ∈ logChart '' A, (fun w ↦ logChart (φ (expNegChart w))) (logChart (f (expNegChart ζ))) =
      logChart (φ (expNegChart ζ)) + β := by
  rintro ζ ⟨z, hz, rfl⟩; dsimp only; rw [expNegChart_logChart, expNegChart_logChart, hsch z hz,
    logChart_mul, logChart_expNegChart, add_comm]

/-! ### 5. Spiraling Neighborhoods and Exponential-Growth Domains -/

/-- A spiraling neighborhood of the origin in $\widetilde{\mathbb{C}}$,
$\mathcal{V} = \{r \mathrm{e}^{\mathrm{i}\theta} : 0 < r < h(\theta)\}$. -/
def spiralingNeighborhood (h : ℝ → ℝ) : Set RiemannLogSurface :=
  {z : RiemannLogSurface | z.radius < h z.arg}

/-- Definitional formula for `spiralingNeighborhood`. -/
theorem spiralingNeighborhood_def (h : ℝ → ℝ) :
    spiralingNeighborhood h = {z : RiemannLogSurface | z.radius < h z.arg} := by
  unfold spiralingNeighborhood; rfl

/-- Membership characterization for `spiralingNeighborhood`. -/
@[simp]
theorem mem_spiralingNeighborhood_iff {h : ℝ → ℝ} {z : RiemannLogSurface} :
    z ∈ spiralingNeighborhood h ↔ z.radius < h z.arg := by
  rw [spiralingNeighborhood_def]; rfl

/-- A subset of $\widetilde{\mathbb{C}}$ is a *spiraling neighborhood of the origin* if it has the
form $\{r \mathrm{e}^{\mathrm{i}\theta} : 0 < r < h(\theta)\}$ for a continuous positive function
$h : \mathbb{R} \to (0, +\infty)$. -/
def IsSpiralingNeighborhood (V : Set RiemannLogSurface) : Prop :=
  ∃ h : ℝ → ℝ, Continuous h ∧ (∀ θ : ℝ, 0 < h θ) ∧ V = spiralingNeighborhood h

/-- Definitional characterization of `IsSpiralingNeighborhood`. -/
theorem isSpiralingNeighborhood_iff {V : Set RiemannLogSurface} :
    IsSpiralingNeighborhood V ↔
      ∃ h : ℝ → ℝ, Continuous h ∧ (∀ θ : ℝ, 0 < h θ) ∧ V = spiralingNeighborhood h := by
  unfold IsSpiralingNeighborhood; rfl

/-- Two maps on $\widetilde{\mathbb{C}}$ define the same germ at the origin if they agree on some
spiraling neighborhood of the origin. -/
def SameLogGermAtOrigin (f g : RiemannLogSurface → RiemannLogSurface) : Prop :=
  ∃ V : Set RiemannLogSurface, IsSpiralingNeighborhood V ∧ EqOn f g V

/-- Definitional characterization of `SameLogGermAtOrigin`. -/
theorem sameLogGermAtOrigin_iff {f g : RiemannLogSurface → RiemannLogSurface} :
    SameLogGermAtOrigin f g ↔
      ∃ V : Set RiemannLogSurface, IsSpiralingNeighborhood V ∧ EqOn f g V := by
  unfold SameLogGermAtOrigin; rfl

private lemma stdQuadHalfWidth_self (C : ℝ) : stdQuadHalfWidth C C = 0 := by
  rw [stdQuadHalfWidth_def, sub_self, Real.sqrt_zero, mul_zero]

private lemma stdQuadHalfWidth_nonneg {C x : ℝ} (hC : 0 < C) (hx : C ≤ x) :
    0 ≤ stdQuadHalfWidth C x := by
  rw [stdQuadHalfWidth_def]
  have hx0 : 0 ≤ x := hC.le.trans hx
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

private lemma stdQuadHalfWidth_strictMonoOn {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (stdQuadHalfWidth C) (Set.Ici C) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [stdQuadHalfWidth_def, stdQuadHalfWidth_def]
  have hx0 : 0 ≤ x := hC.le.trans hx
  have h1 : 2 * x / C ^ 2 + 1 < 2 * y / C ^ 2 + 1 := by
    linarith only [div_lt_div_of_pos_right (by linarith only [hxy] : 2 * x < 2 * y)
      (sq_pos_of_pos hC)]
  have h2 : Real.sqrt (x ^ 2 - C ^ 2) < Real.sqrt (y ^ 2 - C ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith only [hC, hx]) (by nlinarith only [hC, hx, hxy])
  have hsq_pos : 0 < Real.sqrt (y ^ 2 - C ^ 2) := (Real.sqrt_nonneg _).trans_lt h2
  exact (mul_le_mul_of_nonneg_left h2.le (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right h1 hsq_pos)

private lemma continuous_stdQuadHalfWidth (C : ℝ) : Continuous (stdQuadHalfWidth C) := by
  rw [show stdQuadHalfWidth C = fun x ↦ (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) from
    funext (stdQuadHalfWidth_def C)]
  exact (((continuous_const.mul continuous_id).div_const (C ^ 2)).add continuous_const).mul
    ((continuous_id.pow 2).sub continuous_const).sqrt

private lemma half_le_stdQuadHalfWidth {C x : ℝ} (hC : 0 < C) (hx : 2 * C ≤ x) :
    x / 2 ≤ stdQuadHalfWidth C x := by
  rw [stdQuadHalfWidth_def]
  have hx0 : 0 ≤ x := (by linarith only [hC] : 0 ≤ 2 * C).trans hx
  have hsq : x / 2 ≤ Real.sqrt (x ^ 2 - C ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hC, hx])
  calc x / 2 = 1 * (x / 2) := (one_mul _).symm
    _ ≤ (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) :=
        mul_le_mul (by linarith only [show 0 ≤ 2 * x / C ^ 2 by positivity]) hsq
          (by positivity) (by positivity)

private lemma exists_stdQuadHalfWidth_eq {C y : ℝ} (hC : 0 < C) (hy : 0 ≤ y) :
    ∃ x : ℝ, C ≤ x ∧ stdQuadHalfWidth C x = y := by
  let M : ℝ := max (2 * C) (2 * y)
  have hCM : C ≤ M := le_trans (by linarith only [hC]) (le_max_left _ _)
  have h0 : stdQuadHalfWidth C C = 0 := stdQuadHalfWidth_self C
  have hyM : y ≤ stdQuadHalfWidth C M :=
    le_trans (by linarith only [le_max_right (2 * C) (2 * y)])
      (half_le_stdQuadHalfWidth hC (le_max_left _ _))
  rcases intermediate_value_Icc hCM (continuous_stdQuadHalfWidth C).continuousOn
    ⟨h0.symm ▸ hy, hyM⟩ with ⟨x, hx, hxeq⟩
  exact ⟨x, hx.1, hxeq⟩

private noncomputable def stdQuadInvHalfWidth {C : ℝ} (hC : 0 < C) (y : ℝ) : ℝ :=
  (exists_stdQuadHalfWidth_eq hC (le_max_right y 0)).choose

private lemma stdQuadInvHalfWidth_ge {C : ℝ} (hC : 0 < C) (y : ℝ) :
    C ≤ stdQuadInvHalfWidth hC y :=
  (exists_stdQuadHalfWidth_eq hC (le_max_right y 0)).choose_spec.1

private lemma stdQuadHalfWidth_inv_eq {C : ℝ} (hC : 0 < C) (y : ℝ) :
    stdQuadHalfWidth C (stdQuadInvHalfWidth hC y) = max y 0 :=
  (exists_stdQuadHalfWidth_eq hC (le_max_right y 0)).choose_spec.2

private lemma continuous_stdQuadInvHalfWidth {C : ℝ} (hC : 0 < C) :
    Continuous (stdQuadInvHalfWidth hC) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  set x₀ := stdQuadInvHalfWidth hC y₀
  have hx₀ : C ≤ x₀ := stdQuadInvHalfWidth_ge hC y₀
  have heq₀ : stdQuadHalfWidth C x₀ = max y₀ 0 := stdQuadHalfWidth_inv_eq hC y₀
  have hmono := stdQuadHalfWidth_strictMonoOn hC
  set hi := stdQuadHalfWidth C (x₀ + ε)
  have hhi_gt : max y₀ 0 < hi :=
    heq₀ ▸ hmono (Set.mem_Ici.mpr hx₀) (Set.mem_Ici.mpr (by linarith only [hx₀, hε]))
      (by linarith only [hε])
  by_cases hy₀ : y₀ ≤ 0
  · refine ⟨hi, by linarith only [le_max_right y₀ 0, hhi_gt], fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hhi_pos : 0 < hi := by rwa [max_eq_right hy₀] at hhi_gt
    have hx₀_eq : x₀ = C := by
      by_contra hne
      have hlt : C < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hne)
      have h0' := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx₀) hlt
      rw [stdQuadHalfWidth_self, heq₀, max_eq_right hy₀] at h0'
      exact lt_irrefl 0 h0'
    have hymax : max y 0 < hi :=
      max_lt (by linarith only [(abs_lt.mp hy).2, hy₀]) hhi_pos
    have hx_ge : x₀ ≤ stdQuadInvHalfWidth hC y := by
      rw [hx₀_eq]
      exact stdQuadInvHalfWidth_ge hC y
    have hx_lt : stdQuadInvHalfWidth hC y < x₀ + ε := by
      by_contra hle; rw [not_lt] at hle
      have hle' := hmono.monotoneOn (Set.mem_Ici.mpr (by linarith only [hx₀, hε]))
        (Set.mem_Ici.mpr (stdQuadInvHalfWidth_ge hC y)) hle
      rw [stdQuadHalfWidth_inv_eq hC y] at hle'
      exact not_lt_of_ge hle' hymax
    exact abs_lt.mpr ⟨by linarith only [hx_ge, hε], by linarith only [hx_lt]⟩
  · rw [not_le] at hy₀
    have hmax₀ : max y₀ 0 = y₀ := max_eq_left hy₀.le
    have hCx₀ : C < x₀ := by
      by_contra hle; rw [not_lt] at hle; have heq := le_antisymm hle hx₀
      have := heq₀; rw [← heq, stdQuadHalfWidth_self, hmax₀] at this
      linarith only [hy₀, this]
    set xlo := max C (x₀ - ε)
    have hxlo_lt : xlo < x₀ := max_lt hCx₀ (by linarith only [hε])
    set lo := stdQuadHalfWidth C xlo
    have hlo_nn : 0 ≤ lo := stdQuadHalfWidth_nonneg hC (le_max_left _ _)
    have hlo_lt : lo < y₀ := by
      have := hmono (Set.mem_Ici.mpr (le_max_left _ _)) (Set.mem_Ici.mpr hx₀) hxlo_lt
      rwa [heq₀, hmax₀] at this
    refine ⟨min (y₀ - lo) (hi - y₀), lt_min (by linarith only [hlo_lt])
      (by linarith only [hhi_gt, hmax₀]), fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hylt : lo < y ∧ y < hi := by
      rcases abs_lt.mp hy with ⟨h1, h2⟩
      exact ⟨by linarith only [h1, min_le_left (y₀ - lo) (hi - y₀)],
        by linarith only [h2, min_le_right (y₀ - lo) (hi - y₀), hmax₀]⟩
    have hy0 : 0 < y := hlo_nn.trans_lt hylt.1
    have hmax_y : max y 0 = y := max_eq_left hy0.le
    have hx_gt : xlo < stdQuadInvHalfWidth hC y := by
      by_contra hle; rw [not_lt] at hle
      have hle' := hmono.monotoneOn (Set.mem_Ici.mpr (stdQuadInvHalfWidth_ge hC y))
        (Set.mem_Ici.mpr (le_max_left _ _)) hle
      rw [stdQuadHalfWidth_inv_eq hC y, hmax_y] at hle'
      exact not_lt_of_ge hle' hylt.1
    have hx_lt : stdQuadInvHalfWidth hC y < x₀ + ε := by
      by_contra hle; rw [not_lt] at hle
      have hle' := hmono.monotoneOn (Set.mem_Ici.mpr (by linarith only [hx₀, hε]))
        (Set.mem_Ici.mpr (stdQuadInvHalfWidth_ge hC y)) hle
      rw [stdQuadHalfWidth_inv_eq hC y, hmax_y] at hle'
      exact not_lt_of_ge hle' hylt.2
    exact abs_lt.mpr ⟨by linarith only [le_max_right C (x₀ - ε), hx_gt],
      by linarith only [hx_lt]⟩

/-- The $z$-chart lift $\widetilde{\mathcal{R}}_C \subseteq \widetilde{\mathbb{C}}$ of any
standard quadratic domain $\mathcal{R}_C$ ($C > 0$) is a spiraling neighborhood of the origin. -/
theorem isSpiralingNeighborhood_stdQuadDomain {C : ℝ} (hC : 0 < C) :
    IsSpiralingNeighborhood (expNegChart '' stdQuadDomain C) := by
  let h : ℝ → ℝ := fun θ ↦ Real.exp (-stdQuadInvHalfWidth hC |θ|)
  refine ⟨h, Real.continuous_exp.comp ((continuous_stdQuadInvHalfWidth hC).comp
    continuous_abs).neg, fun _ ↦ Real.exp_pos _, ?_⟩
  ext z
  rw [mem_spiralingNeighborhood_iff]
  have hzmem : z ∈ expNegChart '' stdQuadDomain C ↔ logChart z ∈ stdQuadDomain C := by
    constructor
    · rintro ⟨ζ, hζ, rfl⟩; rwa [logChart_expNegChart]
    · intro hlog; exact ⟨logChart z, hlog, expNegChart_logChart z⟩
  rw [hzmem, mem_stdQuadDomain_iff hC, logChart_def]
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    sub_im, mul_im, add_zero, neg_re, neg_im, neg_zero, zero_sub, abs_neg]
  have hmono := stdQuadHalfWidth_strictMonoOn hC
  constructor
  · rintro ⟨hCr, him⟩
    have hxbd : stdQuadInvHalfWidth hC |z.arg| < -Real.log z.radius := by
      by_contra hle; rw [not_lt] at hle
      have hle' := hmono.monotoneOn (Set.mem_Ici.mpr hCr.le)
        (Set.mem_Ici.mpr (stdQuadInvHalfWidth_ge hC |z.arg|)) hle
      rw [stdQuadHalfWidth_inv_eq hC |z.arg|, max_eq_left (abs_nonneg _)] at hle'
      exact not_lt_of_ge hle' him
    have hlog_lt : Real.log z.radius < -stdQuadInvHalfWidth hC |z.arg| := by linarith only [hxbd]
    simpa [h, Real.exp_log z.radius_pos] using Real.exp_lt_exp.mpr hlog_lt
  · intro hlt
    have hlog_lt : Real.log z.radius < -stdQuadInvHalfWidth hC |z.arg| := by
      rw [← Real.exp_lt_exp, Real.exp_log z.radius_pos]; exact hlt
    have hxbd : stdQuadInvHalfWidth hC |z.arg| < -Real.log z.radius := by linarith only [hlog_lt]
    have hCr : C < -Real.log z.radius := (stdQuadInvHalfWidth_ge hC |z.arg|).trans_lt hxbd
    refine ⟨hCr, ?_⟩
    have him := hmono (Set.mem_Ici.mpr (stdQuadInvHalfWidth_ge hC |z.arg|))
      (Set.mem_Ici.mpr hCr.le) hxbd
    rwa [stdQuadHalfWidth_inv_eq hC |z.arg|, max_eq_left (abs_nonneg _)] at him

/-- The exponential-growth domain
$\mathcal{E}_{C, M} = \{\zeta \in \mathbb{C} : |\Im(\zeta)| \le C \mathrm{e}^{M \Re(\zeta)}\}$
for $C, M > 0$. -/
def expGrowthDomain (C M : ℝ) : Set ℂ :=
  {ζ : ℂ | |ζ.im| ≤ C * Real.exp (M * ζ.re)}

/-- Definitional formula for `expGrowthDomain`. -/
theorem expGrowthDomain_def (C M : ℝ) :
    expGrowthDomain C M = {ζ : ℂ | |ζ.im| ≤ C * Real.exp (M * ζ.re)} := by
  unfold expGrowthDomain; rfl

/-- Membership characterization for `expGrowthDomain`. -/
@[simp]
theorem mem_expGrowthDomain_iff {C M : ℝ} {ζ : ℂ} :
    ζ ∈ expGrowthDomain C M ↔ |ζ.im| ≤ C * Real.exp (M * ζ.re) := by
  rw [expGrowthDomain_def]; rfl

/-- Any exponential-growth domain $\mathcal{E}_{C,M}$ ($C, M > 0$) contains $\mathcal{R}_{C'}$
for all sufficiently large $C' > 0$. -/
theorem exists_stdQuadDomain_subset_expGrowthDomain {C M : ℝ} (hC : 0 < C) (hM : 0 < M) :
    ∃ C₀ > 0, ∀ C' > C₀, stdQuadDomain C' ⊆ expGrowthDomain C M := by
  have htend : Tendsto (fun x : ℝ ↦ (3 : ℝ) * x ^ 2 * Real.exp (-M * x)) atTop (𝓝 0) := by
    rw [← mul_zero (3 : ℝ)]
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 M hM).const_mul 3).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [← Real.rpow_natCast x 2]; push_cast; ring
  rcases (Metric.tendsto_atTop.mp htend C hC) with ⟨R₀, hR₀⟩
  refine ⟨max 1 R₀, by positivity, fun C' hC' ζ hζ ↦ ?_⟩
  have h1C' : 1 < C' := (le_max_left 1 R₀).trans_lt hC'
  have hC'_pos : 0 < C' := zero_lt_one.trans h1C'
  rcases (mem_stdQuadDomain_iff hC'_pos).mp hζ with ⟨hre, him⟩
  have hre1 : 1 ≤ ζ.re := (h1C'.trans hre).le
  have hreR : R₀ ≤ ζ.re := ((le_max_right 1 R₀).trans_lt hC').le.trans hre.le
  have hsq : Real.sqrt (ζ.re ^ 2 - C' ^ 2) ≤ ζ.re :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hre1], by linarith only [sq_nonneg C']⟩
  have hcoeff : 2 * ζ.re / C' ^ 2 + 1 ≤ 3 * ζ.re := by
    have hdiv : 2 * ζ.re / C' ^ 2 ≤ 2 * ζ.re :=
      div_le_self (by linarith only [hre1]) (by nlinarith only [h1C'])
    linarith only [hdiv, hre1]
  have him3 : |ζ.im| ≤ 3 * ζ.re ^ 2 := by
    rw [stdQuadHalfWidth_def] at him
    exact him.le.trans ((mul_le_mul hcoeff hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hdist := hR₀ ζ.re hreR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  rw [mem_expGrowthDomain_iff]
  have hexp_pos : 0 < Real.exp (M * ζ.re) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hdist.le hexp_pos.le
  rw [mul_assoc, ← Real.exp_add, show -M * ζ.re + M * ζ.re = 0 by ring, Real.exp_zero, mul_one]
    at hmul
  exact him3.trans hmul

/-- Every standard quadratic domain $\mathcal{R}_{C'}$ ($C' > 0$) is contained in some
exponential-growth domain $\mathcal{E}_{C,M}$ for any $M > 0$. -/
theorem exists_expGrowthDomain_superset_stdQuadDomain {C' M : ℝ} (hC' : 0 < C') (hM : 0 < M) :
    ∃ C > 0, stdQuadDomain C' ⊆ expGrowthDomain C M := by
  have htend : Tendsto (fun x : ℝ ↦ (2 / C' ^ 2 + 1) * x ^ 2 * Real.exp (-M * x))
      atTop (𝓝 0) := by
    rw [← mul_zero ((2 / C' ^ 2 + 1 : ℝ))]
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 M hM).const_mul _).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [← Real.rpow_natCast x 2]; push_cast; ring
  rcases Metric.tendsto_atTop.mp htend 1 zero_lt_one with ⟨R₀, hR₀⟩
  let R₁ := max C' (max R₀ 1)
  let g : ℝ → ℝ := fun x ↦ stdQuadHalfWidth C' x * Real.exp (-M * x)
  have hg_cont : Continuous g :=
    (continuous_stdQuadHalfWidth C').mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id))
  rcases ((isCompact_Icc (a := C') (b := R₁)).image_of_continuousOn hg_cont.continuousOn).bddAbove
    with ⟨B, hB⟩
  refine ⟨max B 1, by positivity, fun ζ hζ ↦ ?_⟩
  rcases (mem_stdQuadDomain_iff hC').mp hζ with ⟨hre, him⟩
  rw [mem_expGrowthDomain_iff]
  have hbd_prod : stdQuadHalfWidth C' ζ.re * Real.exp (-M * ζ.re) ≤ max B 1 := by
    by_cases hle : ζ.re ≤ R₁
    · exact (hB ⟨ζ.re, ⟨hre.le, hle⟩, rfl⟩).trans (le_max_left _ _)
    · rw [not_le] at hle
      have hre1 : 1 ≤ ζ.re := (le_trans (le_max_right R₀ 1) (le_max_right C' _)).trans hle.le
      have hreR : R₀ ≤ ζ.re := (le_trans (le_max_left R₀ 1) (le_max_right C' _)).trans hle.le
      have hsq : Real.sqrt (ζ.re ^ 2 - C' ^ 2) ≤ ζ.re :=
        Real.sqrt_le_iff.mpr ⟨by linarith only [hre1], by linarith only [sq_nonneg C']⟩
      have hcoeff : 2 * ζ.re / C' ^ 2 + 1 ≤ (2 / C' ^ 2 + 1) * ζ.re := by
        have : 0 ≤ 2 / C' ^ 2 := by positivity
        calc 2 * ζ.re / C' ^ 2 + 1 = (2 / C' ^ 2) * ζ.re + 1 := by ring
          _ ≤ (2 / C' ^ 2) * ζ.re + ζ.re := by linarith only [hre1]
          _ = (2 / C' ^ 2 + 1) * ζ.re := by ring
      have hhw_le : stdQuadHalfWidth C' ζ.re ≤ (2 / C' ^ 2 + 1) * ζ.re ^ 2 := by
        rw [stdQuadHalfWidth_def]
        exact (mul_le_mul hcoeff hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
      have hdist := hR₀ ζ.re hreR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact ((mul_le_mul_of_nonneg_right hhw_le (Real.exp_pos _).le).trans hdist.le).trans
        (le_max_right _ _)
  have hexp_pos : 0 < Real.exp (M * ζ.re) := Real.exp_pos _
  calc |ζ.im|
      ≤ stdQuadHalfWidth C' ζ.re := him.le
    _ = (stdQuadHalfWidth C' ζ.re * Real.exp (-M * ζ.re)) * Real.exp (M * ζ.re) := by
          rw [mul_assoc, ← Real.exp_add, show -M * ζ.re + M * ζ.re = 0 by ring,
            Real.exp_zero, mul_one]
    _ ≤ max B 1 * Real.exp (M * ζ.re) := mul_le_mul_of_nonneg_right hbd_prod hexp_pos.le

end Papers.arxiv_2109_00284
