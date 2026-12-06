module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Mellin–Barnes Bessel Kernel, Vertical Integrability, and Residue Shift

Establishes vertical-line $L^1$ integrability, contour shifting, and the Mellin–Barnes residue
shift identity for the Gamma-ratio Bessel kernel
$$K_w(u, s) = \frac{\Gamma(1 - s)}{\Gamma(s + w)} u^s$$
from Section 2 (`` and ``) of `arXiv:2110.10796v1`, proved for
general order $w > 1$ and abscissa $\sigma \in (1 - w / 2, 1)$ (covering both $w = 3/2$ and
$w \ge 5/2$).

## Main declarations

* `Papers.arxiv_2110_10796.besselMellinKernel`, `besselMellinKernel_def`,
  `besselMellinKernel_conj`: the Mellin–Barnes kernel $\Gamma(1 - s) / \Gamma(s + w) \cdot u^s$
  and its conjugation symmetry.
* `Papers.arxiv_2110_10796.besselMellinKernel_verticalIntegrable`,
  `besselMellinKernel_verticalIntegrable_of_lt_one`: vertical-line $L^1$ integrability on
  $\mathrm{Re}(s) = \sigma$ for $w > 1$, $u > 0$, $\sigma > 1 - w / 2$ avoiding
  $\{1, 2, \dots\}$.
* `Papers.arxiv_2110_10796.besselMellin_residue_shift`: residue-shift evaluation of the
  vertical Mellin–Barnes integral in terms of $u^{1 - w/2} J_w(2\sqrt{u})$ (``).
* `Papers.arxiv_2110_10796.besselContourIntegral`, `besselContourIntegral_def`,
  `besselContourIntegral_sub_eq`: truncated vertical contour integral and Cauchy contour-shift
  identity across pole-free strips.

## Source correspondence

Formalizes ``, the vertical contour-shift identity, and `` (for
general $w > 1$) from `main.tex` (`arXiv:2110.10796v1`, lines
430–552).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2110_10796

/-! ### Mellin–Barnes Bessel kernel and elementary properties -/

/-- The Mellin–Barnes Bessel kernel $\frac{\Gamma(1 - s)}{\Gamma(s + w)} u^s$. -/
noncomputable def besselMellinKernel (w u : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma (1 - s) / Complex.Gamma (s + (w : ℂ)) * (u : ℂ) ^ s

/-- Definitional unfolding of `besselMellinKernel`. -/
theorem besselMellinKernel_def (w u : ℝ) (s : ℂ) :
    besselMellinKernel w u s =
      Complex.Gamma (1 - s) / Complex.Gamma (s + (w : ℂ)) * (u : ℂ) ^ s := by rfl

private lemma ofReal_cpow_eq_cexp {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ s = Complex.exp ((Real.log u : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]

/-- Complex conjugation symmetry of `besselMellinKernel w u` for real `w` and `u > 0`. -/
theorem besselMellinKernel_conj (w : ℝ) {u : ℝ} (hu : 0 < u) (s : ℂ) :
    besselMellinKernel w u (conj s) = conj (besselMellinKernel w u s) := by
  have h1 : Complex.Gamma (1 - conj s) = conj (Complex.Gamma (1 - s)) := by
    rw [show (1 : ℂ) - conj s = conj (1 - s) by simp, Complex.Gamma_conj]
  have h2 : Complex.Gamma (conj s + (w : ℂ)) = conj (Complex.Gamma (s + (w : ℂ))) := by
    rw [show conj s + (w : ℂ) = conj (s + (w : ℂ)) by simp, Complex.Gamma_conj]
  have h3 : (u : ℂ) ^ (conj s) = conj ((u : ℂ) ^ s) := by
    rw [ofReal_cpow_eq_cexp hu, ofReal_cpow_eq_cexp hu, ← Complex.exp_conj]
    simp
  rw [besselMellinKernel_def, besselMellinKernel_def, h1, h2, h3, map_mul, map_div₀]

private lemma differentiableAt_besselMellinKernel {w u : ℝ} (hu : 0 < u) {s : ℂ}
    (hs_num : ∀ m : ℕ, s ≠ (m : ℂ) + 1) (hs_den : 0 < s.re + w) :
    DifferentiableAt ℂ (besselMellinKernel w u) s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) s := by
    refine (Complex.differentiableAt_Gamma (1 - s) fun m hm ↦ ?_).comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    exact hs_num m (by linear_combination -hm)
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + (w : ℂ))) s :=
    (Complex.differentiableAt_Gamma (s + (w : ℂ)) fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      (differentiableAt_id.add (differentiableAt_const (w : ℂ)))
  have h2ne : Complex.Gamma (s + (w : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hs_den)
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (u : ℂ) ^ z) s := by
    have heq : (fun z : ℂ ↦ (u : ℂ) ^ z) = fun z : ℂ ↦ Complex.exp ((Real.log u : ℂ) * z) :=
      funext (ofReal_cpow_eq_cexp hu)
    rw [heq]
    exact ((differentiableAt_const _).mul differentiableAt_id).cexp
  exact (h1.div h2 h2ne).mul h3

/-! ### Vertical-line integrability -/

private lemma integrableOn_abs_rpow_Iic_neg_one {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ p) (Iic (-1)) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hIio : IntegrableOn (fun t : ℝ ↦ (-t) ^ p) (Iio (-1)) := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ t ^ p) (s := Ioi 1)
    have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by ext t; simp [lt_neg]
    rw [hpre] at hcomp
    exact hcomp.mpr hIoi
  refine (hIio.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
  rw [abs_of_nonpos (ht.trans (by norm_num))]

private lemma integrableOn_abs_rpow_Ioi_one {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ p) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).congr_fun
    (fun t (ht : 1 < t) ↦ by rw [abs_of_pos (zero_lt_one.trans ht)]) measurableSet_Ioi

/-- Vertical-line $L^1$ integrability of `besselMellinKernel w u` on $\mathrm{Re}(s) = \sigma$
for $w > 1$, $u > 0$, $\sigma > 1 - w / 2$, and $\sigma \notin \{1, 2, \dots\}$. -/
theorem besselMellinKernel_verticalIntegrable {w u σ : ℝ}
    (hw : 1 < w) (hu : 0 < u) (hσ_lo : 1 - w / 2 < σ)
    (hσ_ne : ∀ k : ℕ, σ ≠ (k : ℝ) + 1) :
    Integrable
      (fun t : ℝ ↦ besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) := by
  have hσw_pos : 0 < σ + w := by linarith
  let f : ℝ → ℂ := fun t ↦ besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I
  have hcont : Continuous f := by
    refine Continuous.mul ?_ continuous_const
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff := differentiableAt_besselMellinKernel (w := w) (u := u) hu
      (s := (σ : ℂ) + (t : ℂ) * Complex.I)
      (fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.natCast_re,
          Complex.one_re] at hre
        exact hσ_ne m hre)
      (by simpa using hσw_pos)
    exact ContinuousAt.comp (g := besselMellinKernel w u)
      (f := fun x : ℝ ↦ (σ : ℂ) + (x : ℂ) * Complex.I) hdiff.continuousAt (by fun_prop)
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Complex.exists_vertical_Gamma_div_bounds (1 - σ) (σ + w)
  have hp : 1 - w - 2 * σ < -1 := by linarith
  have hnorm_le : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ c₂ * u ^ σ * |t| ^ (1 - w - 2 * σ) := by
    intro t ht
    have hgam : ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ))‖ ≤
        c₂ * |t| ^ (1 - w - 2 * σ) := by
      have h1 : ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
          ‖Complex.Gamma (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [show (1 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) =
            ((1 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_Gamma_sub_mul_I]
      have h2 : ((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) =
          ((σ + w : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
      rw [norm_div, h1, h2, ← norm_div, show 1 - w - 2 * σ = (1 - σ) - (σ + w) by ring]
      exact (hbd t ht).2
    have hpow : ‖(u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = u ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
    dsimp only [f]
    rw [besselMellinKernel_def, norm_mul, Complex.norm_I, mul_one, norm_mul, hpow]
    calc ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          Complex.Gamma (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ))‖ * u ^ σ
        ≤ (c₂ * |t| ^ (1 - w - 2 * σ)) * u ^ σ :=
          mul_le_mul_of_nonneg_right hgam (Real.rpow_nonneg hu.le _)
      _ = c₂ * u ^ σ * |t| ^ (1 - w - 2 * σ) := by ring
  have hIic : IntegrableOn f (Iic (-1)) := by
    refine ((integrableOn_abs_rpow_Iic_neg_one hp).const_mul (c₂ * u ^ σ)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ≤ -1)
    exact hnorm_le t (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hIcc : IntegrableOn f (Icc (-1) 1) := hcont.continuousOn.integrableOn_Icc
  have hIoi : IntegrableOn f (Ioi 1) := by
    refine ((integrableOn_abs_rpow_Ioi_one hp).const_mul (c₂ * u ^ σ)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    exact hnorm_le t (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = (Iic (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
    ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    rcases le_or_gt t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
      · exact Or.inr h2
  rw [huniv]
  exact (hIic.union hIcc).union hIoi

/-- Vertical-line $L^1$ integrability on $\mathrm{Re}(s) = \sigma$ for $w > 1$, $u > 0$,
and $\sigma \in (1 - w / 2, 1)$. -/
theorem besselMellinKernel_verticalIntegrable_of_lt_one {w u σ : ℝ}
    (hw : 1 < w) (hu : 0 < u) (hσ_lo : 1 - w / 2 < σ) (hσ_hi : σ < 1) :
    Integrable (fun t : ℝ ↦ besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) :=
  besselMellinKernel_verticalIntegrable hw hu hσ_lo fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-! ### Residue calculation on a finite rectangle -/

private noncomputable def besselMellinResidue (w u : ℝ) (k : ℕ) : ℂ :=
  -((-1 : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + 1 + (w : ℂ))) *
    (u : ℂ) ^ (k + 1))

private noncomputable def besselMellinFactor (w u : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  -(Complex.Gamma ((k + 2 : ℕ) - s) /
    ((∏ j ∈ Finset.range k, ((j : ℂ) + 1 - s)) * Complex.Gamma (s + (w : ℂ))) *
    (u : ℂ) ^ s)

private lemma Gamma_one_sub_mul_prod (m : ℕ) {z : ℂ} (hz : ∀ j < m, z ≠ (j : ℂ) + 1) :
    Complex.Gamma (1 - z) * ∏ j ∈ Finset.range m, ((j : ℂ) + 1 - z) =
      Complex.Gamma ((m + 1 : ℕ) - z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ j < m, z ≠ (j : ℂ) + 1 := fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    have hne : (m : ℂ) + 1 - z ≠ 0 := fun h0 ↦ hz m (Nat.lt_succ_self m) (by linear_combination -h0)
    rw [Finset.prod_range_succ, ← mul_assoc, ih hm,
      show ((m + 1 + 1 : ℕ) : ℂ) - z = (((m + 1 : ℕ) : ℂ) - z) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (by push_cast; exact hne)]
    push_cast; ring

private lemma prod_range_sub_nat_add_one (k : ℕ) :
    ∏ j ∈ Finset.range k, ((j : ℂ) + 1 - ((k : ℂ) + 1)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  have h1 : ∀ j ∈ Finset.range k, ((j : ℂ) + 1 - ((k : ℂ) + 1)) =
      (-1 : ℂ) * ((k : ℂ) - (j : ℂ)) := fun j _ ↦ by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  clear h1
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    rw [ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma besselMellinFactor_at_pole {w u : ℝ} (hw : 1 < w) (k : ℕ) :
    besselMellinFactor w u k ((k : ℂ) + 1) = besselMellinResidue w u k := by
  dsimp only [besselMellinFactor, besselMellinResidue]
  have hsub1 : ((k + 2 : ℕ) : ℂ) - ((k : ℂ) + 1) = 1 := by push_cast; ring
  have hpow : (u : ℂ) ^ ((k : ℂ) + 1) = (u : ℂ) ^ (k + 1) := by
    rw [← Complex.cpow_natCast]; congr 1; push_cast; ring
  rw [hsub1, Complex.Gamma_one, prod_range_sub_nat_add_one, hpow]
  have hneg1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hgam : Complex.Gamma ((k : ℂ) + 1 + (w : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hneg_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [hneg1, hfac, hgam]
  rw [hneg_sq, one_mul]

private lemma besselMellinKernel_eq_factor_mul_inv (w u : ℝ) (k : ℕ) {s : ℂ}
    (hs : ∀ j ≤ k, s ≠ (j : ℂ) + 1) :
    besselMellinKernel w u s = besselMellinFactor w u k s * (s - ((k : ℂ) + 1))⁻¹ := by
  have hgam := Gamma_one_sub_mul_prod (k + 1) fun j hj ↦ hs j (Nat.lt_succ_iff.mp hj)
  rw [Finset.prod_range_succ] at hgam
  have hP_ne : (∏ j ∈ Finset.range k, ((j : ℂ) + 1 - s)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    exact hs j (Finset.mem_range.mp hj).le (by linear_combination -h0)
  have hsk_ne : s - ((k : ℂ) + 1) ≠ 0 := sub_ne_zero.mpr (hs k le_rfl)
  have hfac_eq : ((k : ℂ) + 1 - s) = -(s - ((k : ℂ) + 1)) := by ring
  rw [hfac_eq] at hgam
  have hgam_1 : Complex.Gamma (1 - s) =
      -(Complex.Gamma ((k + 2 : ℕ) - s) /
        (∏ j ∈ Finset.range k, ((j : ℂ) + 1 - s))) * (s - ((k : ℂ) + 1))⁻¹ := by
    have hgam' : Complex.Gamma (1 - s) *
        ((∏ j ∈ Finset.range k, ((j : ℂ) + 1 - s)) * (-(s - ((k : ℂ) + 1)))) =
        Complex.Gamma ((k + 2 : ℕ) - s) := by
      convert hgam using 2
    field_simp [hP_ne, hsk_ne]
    linear_combination -hgam'
  dsimp only [besselMellinKernel, besselMellinFactor]
  rw [hgam_1]
  ring

private lemma differentiableAt_besselMellinFactor {w u : ℝ} (hu : 0 < u) (k : ℕ) {z : ℂ}
    (hz_num : ∀ m : ℕ, z ≠ (k + 1 + m + 1 : ℂ))
    (hz_prod : ∀ j < k, z ≠ (j : ℂ) + 1)
    (hz_den : 0 < z.re + w) :
    DifferentiableAt ℂ (besselMellinFactor w u k) z := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((k + 2 : ℕ) - s)) z := by
    refine (Complex.differentiableAt_Gamma ((k + 2 : ℕ) - z) fun m hm ↦ ?_).comp z
      ((differentiableAt_const _).sub differentiableAt_id)
    exact hz_num m (by
      have hcast : ((k + 2 : ℕ) : ℂ) = (k : ℂ) + 2 := by push_cast; ring
      linear_combination -hm + hcast)
  have hprod_ne : (∏ j ∈ Finset.range k, ((j : ℂ) + 1 - z)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    exact hz_prod j (Finset.mem_range.mp hj) (by linear_combination -h0)
  have hgam_ne : Complex.Gamma (z + (w : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hz_den)
  have hprod_diff : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∏ j ∈ Finset.range k, ((j : ℂ) + 1 - s)) z :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ (differentiableAt_const _).sub differentiableAt_id
  have hgam_diff : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s + (w : ℂ))) z :=
    (Complex.differentiableAt_Gamma (z + (w : ℂ)) fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
      (differentiableAt_id.add (differentiableAt_const (w : ℂ)))
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ (u : ℂ) ^ s) z := by
    have heq : (fun s : ℂ ↦ (u : ℂ) ^ s) = fun s : ℂ ↦ Complex.exp ((Real.log u : ℂ) * s) :=
      funext (ofReal_cpow_eq_cexp hu)
    rw [heq]
    exact ((differentiableAt_const _).mul differentiableAt_id).cexp
  exact ((h1.div (hprod_diff.mul hgam_diff) (mul_ne_zero hprod_ne hgam_ne)).mul hpow).neg

private lemma dist_nat_add_one_ge {s : ℂ} {k₀ : ℕ} (hs : ‖s - ((k₀ : ℂ) + 1)‖ < 1 / 2)
    (hs_ne : s ≠ (k₀ : ℂ) + 1) (m : ℕ) : s ≠ (m : ℂ) + 1 := by
  intro hm
  by_cases hm0 : m = k₀
  · exact hs_ne (by rw [hm, hm0])
  · have hge : (1 : ℝ) ≤ ‖((m : ℂ) + 1) - ((k₀ : ℂ) + 1)‖ := by
      have hre := Complex.abs_re_le_norm (((m : ℂ) + 1) - ((k₀ : ℂ) + 1))
      have hcast : (((m : ℂ) + 1) - ((k₀ : ℂ) + 1)).re = (m : ℝ) - (k₀ : ℝ) := by simp
      rw [hcast] at hre
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - (k₀ : ℝ)| := by
        rcases lt_or_gt_of_ne hm0 with h | h
        · have hlt : (m : ℝ) + 1 ≤ k₀ := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hgt : (k₀ : ℝ) + 1 ≤ m := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact h1.trans hre
    rw [← hm] at hge
    linarith

private lemma rectInt_besselMellinKernel_eq {w u σ T : ℝ} {N : ℕ}
    (hw : 1 < w) (hu : 0 < u) (hσ_lo : 1 - w / 2 < σ) (hσ_hi : σ < 1)
    (hN : 1 ≤ N) (hT : 1 ≤ T) :
    RiemannZeta.rectInt (besselMellinKernel w u) σ ((N : ℝ) + 1 / 2) (-T) T =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range N, besselMellinResidue w u k := by
  set b : ℝ := (N : ℝ) + 1 / 2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hσb : σ ≤ b := by dsimp only [b]; linarith
  have hTT : -T ≤ T := by linarith
  let c : ℕ → ℂ := besselMellinResidue w u
  let F : ℂ → ℂ := fun z ↦
    besselMellinKernel w u z - ∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹
  let F_reg : ℂ → ℂ := fun z ↦
    if h : ∃ k ∈ Finset.range N, z = (k : ℂ) + 1 then
      let k₀ := Classical.choose h
      deriv (besselMellinFactor w u k₀) ((k₀ : ℂ) + 1) -
        ∑ k ∈ (Finset.range N).erase k₀, c k * (((k₀ : ℂ) + 1) - ((k : ℂ) + 1))⁻¹
    else F z
  have hF_reg_diff : DifferentiableOn ℂ F_reg (Set.Icc σ b ×ℂ Set.Icc (-T) T) := by
    intro z hz
    have hz_re : σ ≤ z.re ∧ z.re ≤ b := by simpa using hz.1
    by_cases h_pole : ∃ k ∈ Finset.range N, z = (k : ℂ) + 1
    · set k₀ := Classical.choose h_pole
      have hk₀_mem : k₀ ∈ Finset.range N := (Classical.choose_spec h_pole).1
      have hz_eq : z = (k₀ : ℂ) + 1 := (Classical.choose_spec h_pole).2
      have hk₀_diff : DifferentiableAt ℂ (besselMellinFactor w u k₀) z := by
        rw [hz_eq]
        refine differentiableAt_besselMellinFactor hu k₀ (fun m hm ↦ ?_) (fun j hj h0 ↦ ?_) ?_
        · have hre := congrArg Complex.re hm
          simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
          linarith
        · have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
          have hj' : (j : ℝ) < k₀ := Nat.cast_lt.mpr hj
          linarith
        · simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
          linarith [Nat.cast_nonneg (α := ℝ) k₀]
      have hFz_val : F_reg z = deriv (besselMellinFactor w u k₀) z -
          ∑ k ∈ (Finset.range N).erase k₀, c k * (z - ((k : ℂ) + 1))⁻¹ := by
        have hFreg_pole : F_reg z = deriv (besselMellinFactor w u k₀) ((k₀ : ℂ) + 1) -
            ∑ k ∈ (Finset.range N).erase k₀, c k * (((k₀ : ℂ) + 1) - ((k : ℂ) + 1))⁻¹ := by
          dsimp only [F_reg]; exact dite_eq_left_of_eq_true (eq_true h_pole)
        rw [hFreg_pole, ← hz_eq]
      let H : ℂ → ℂ := fun s ↦
        (if s = z then deriv (besselMellinFactor w u k₀) z
          else (besselMellinFactor w u k₀ s - besselMellinFactor w u k₀ z) * (s - z)⁻¹) -
          ∑ k ∈ (Finset.range N).erase k₀, c k * (s - ((k : ℂ) + 1))⁻¹
      have hH_eq_nhds : F_reg =ᶠ[𝓝 z] H := by
        filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
        by_cases hsz : s = z
        · subst hsz; simp [H, hFz_val]
        · have hs_ball : ‖s - ((k₀ : ℂ) + 1)‖ < 1 / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm, hz_eq] using hs
          have hs_no_all : ∀ m : ℕ, s ≠ (m : ℂ) + 1 :=
            dist_nat_add_one_ge hs_ball (by rwa [← hz_eq])
          have hs_no : ¬ ∃ k ∈ Finset.range N, s = (k : ℂ) + 1 :=
            fun ⟨k, _, hk⟩ ↦ hs_no_all k hk
          have hf_eq : besselMellinKernel w u s = besselMellinFactor w u k₀ s * (s - z)⁻¹ := by
            rw [hz_eq]
            exact besselMellinKernel_eq_factor_mul_inv w u k₀ fun j _ ↦ hs_no_all j
          have hsum_split : ∑ k ∈ Finset.range N, c k * (s - ((k : ℂ) + 1))⁻¹ =
              c k₀ * (s - z)⁻¹ +
                ∑ k ∈ (Finset.range N).erase k₀, c k * (s - ((k : ℂ) + 1))⁻¹ := by
            rw [← Finset.add_sum_erase _ _ hk₀_mem, hz_eq]
          have hc_eq : c k₀ = besselMellinFactor w u k₀ z := by
            dsimp only [c]; rw [hz_eq]; exact (besselMellinFactor_at_pole hw k₀).symm
          dsimp only [F_reg, H]
          simp only [hs_no, ↓reduceDIte, hsz, ↓reduceIte]
          dsimp only [F]
          rw [hf_eq, hsum_split, hc_eq]
          ring
      have hH_diff_punct : ∀ᶠ s in 𝓝[≠] z, DifferentiableAt ℂ H s := by
        have hball : Metric.ball z (1 / 2) \ {z} ∈ 𝓝[≠] z :=
          inter_mem (mem_nhdsWithin_of_mem_nhds
            (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin
        filter_upwards [hball] with s ⟨hs_ball, hs_ne⟩
        have hs_ball' : ‖s - ((k₀ : ℂ) + 1)‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, hz_eq] using hs_ball
        have hs_no : ∀ m : ℕ, s ≠ (m : ℂ) + 1 :=
          dist_nat_add_one_ge hs_ball' (by rwa [← hz_eq])
        have hF_diff : DifferentiableAt ℂ F s := by
          have hs_re : 0 < s.re + w := by
            have hdist := Complex.abs_re_le_norm (s - z)
            have hball_z : ‖s - z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
            have hz_ge1 : (1 : ℝ) ≤ z.re := by rw [hz_eq]; simp
            linarith [neg_abs_le (s - z).re, show (s - z).re = s.re - z.re by rfl]
          refine (differentiableAt_besselMellinKernel hu hs_no hs_re).sub ?_
          refine DifferentiableAt.fun_sum (𝕜 := ℂ) (u := Finset.range N)
            (A := fun k q ↦ c k * (q - ((k : ℂ) + 1))⁻¹) (x := s) fun k _ ↦ ?_
          have hsub : DifferentiableAt ℂ (fun q : ℂ ↦ q - ((k : ℂ) + 1)) s :=
            differentiableAt_id.sub (differentiableAt_const _)
          exact (hsub.inv (sub_ne_zero.mpr (hs_no k))).const_mul (c k)
        have hH_ev : H =ᶠ[𝓝 s] F := by
          have hne_ball : Metric.ball z (1 / 2) \ {z} ∈ 𝓝 s :=
            (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hs_ball, hs_ne⟩
          filter_upwards [hne_ball] with q ⟨hq_ball, hq_ne⟩
          have hq_ball' : ‖q - ((k₀ : ℂ) + 1)‖ < 1 / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm, hz_eq] using hq_ball
          have hq_no : ∀ m : ℕ, q ≠ (m : ℂ) + 1 :=
            dist_nat_add_one_ge hq_ball' (by rwa [← hz_eq])
          have hf_eq : besselMellinKernel w u q = besselMellinFactor w u k₀ q * (q - z)⁻¹ := by
            rw [hz_eq]
            exact besselMellinKernel_eq_factor_mul_inv w u k₀ fun j _ ↦ hq_no j
          have hsum_split : ∑ k ∈ Finset.range N, c k * (q - ((k : ℂ) + 1))⁻¹ =
              c k₀ * (q - z)⁻¹ +
                ∑ k ∈ (Finset.range N).erase k₀, c k * (q - ((k : ℂ) + 1))⁻¹ := by
            rw [← Finset.add_sum_erase _ _ hk₀_mem, hz_eq]
          have hc_eq : c k₀ = besselMellinFactor w u k₀ z := by
            dsimp only [c]; rw [hz_eq]; exact (besselMellinFactor_at_pole hw k₀).symm
          dsimp only [H, F]
          split_ifs with hqz
          · exact (hq_ne hqz).elim
          · rw [hf_eq, hsum_split, hc_eq]
            ring
        exact hF_diff.congr_of_eventuallyEq hH_ev
      have hH_cont : ContinuousAt H z := by
        have hslope : Tendsto (fun s : ℂ ↦
            (besselMellinFactor w u k₀ s - besselMellinFactor w u k₀ z) * (s - z)⁻¹)
            (𝓝[≠] z) (𝓝 (deriv (besselMellinFactor w u k₀) z)) := by
          have ht := hasDerivAt_iff_tendsto_slope.mp hk₀_diff.hasDerivAt
          refine ht.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
          simp only [slope_def_field, div_eq_mul_inv]
        have hsum_cont : ContinuousAt
            (fun s : ℂ ↦ ∑ k ∈ (Finset.range N).erase k₀, c k * (s - ((k : ℂ) + 1))⁻¹) z := by
          refine tendsto_finsetSum _ fun k hk ↦ ?_
          have hne : z - ((k : ℂ) + 1) ≠ 0 := by
            intro h0
            have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
            have h1 : (k₀ : ℝ) + 1 = (k : ℝ) + 1 := by
              have hre := congrArg Complex.re h0
              rw [hz_eq] at hre; simp at hre; linarith
            exact hk_ne (by exact_mod_cast (by linarith : (k : ℝ) = k₀))
          exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)).tendsto
        have hlim : Tendsto H (𝓝[≠] z) (𝓝 (H z)) := by
          have heq : H z = deriv (besselMellinFactor w u k₀) z -
              ∑ k ∈ (Finset.range N).erase k₀, c k * (z - ((k : ℂ) + 1))⁻¹ := by simp [H]
          rw [heq]
          have h1 : Tendsto (fun s : ℂ ↦ if s = z then deriv (besselMellinFactor w u k₀) z
              else (besselMellinFactor w u k₀ s - besselMellinFactor w u k₀ z) * (s - z)⁻¹)
              (𝓝[≠] z) (𝓝 (deriv (besselMellinFactor w u k₀) z)) := by
            refine hslope.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
            have hne : s ≠ z := hs
            simp only [hne, ↓reduceIte]
          exact h1.sub (hsum_cont.tendsto.mono_left nhdsWithin_le_nhds)
        exact continuousWithinAt_compl_self.mp hlim
      have hH_ana := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        hH_diff_punct hH_cont
      exact (hH_ana.differentiableAt.congr_of_eventuallyEq hH_eq_nhds).differentiableWithinAt
    · have hz_all : ∀ m : ℕ, z ≠ (m : ℂ) + 1 := fun m hm ↦ by
        by_cases hmN : m < N
        · exact h_pole ⟨m, Finset.mem_range.mpr hmN, hm⟩
        · have hre := congrArg Complex.re hm
          simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
          have h1 : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
            have : N ≤ m := Nat.le_of_not_lt hmN
            exact_mod_cast Nat.add_le_add_right this 1
          dsimp only [b] at hz_re
          linarith
      have hF_diff : DifferentiableAt ℂ F z := by
        refine (differentiableAt_besselMellinKernel hu hz_all (by linarith)).sub ?_
        refine DifferentiableAt.fun_sum (𝕜 := ℂ) (u := Finset.range N)
          (A := fun k q ↦ c k * (q - ((k : ℂ) + 1))⁻¹) (x := z) fun k _ ↦ ?_
        have hsub : DifferentiableAt ℂ (fun q : ℂ ↦ q - ((k : ℂ) + 1)) z :=
          differentiableAt_id.sub (differentiableAt_const _)
        exact (hsub.inv (sub_ne_zero.mpr (hz_all k))).const_mul (c k)
      have hopen : IsOpen ({s : ℂ | ¬ ∃ k ∈ Finset.range N, s = (k : ℂ) + 1}) := by
        have heq : {s : ℂ | ¬ ∃ k ∈ Finset.range N, s = (k : ℂ) + 1} =
            ((Finset.range N).image (fun k : ℕ ↦ (k : ℂ) + 1) : Set ℂ)ᶜ := by
          ext s; simp [eq_comm]
        rw [heq]
        exact (Finset.finite_toSet _).isClosed.isOpen_compl
      have hev : F_reg =ᶠ[𝓝 z] F := by
        filter_upwards [hopen.mem_nhds h_pole] with s hs
        dsimp only [F_reg]; simp only [hs, ↓reduceDIte]
      exact (hF_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  have hrect_zero : RiemannZeta.rectInt F_reg σ b (-T) T = 0 :=
    RiemannZeta.rectInt_eq_zero_of_diff hσb hTT hF_reg_diff
  have hbd_no_pole : ∀ z ∈ uIcc σ b ×ℂ {-T, T} ∪ {σ, b} ×ℂ uIcc (-T) T,
      ∀ m : ℕ, z ≠ (m : ℂ) + 1 := by
    intro z hz m hm
    simp only [mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
    · have him := congrArg Complex.im hm; rw [h] at him
      have h2 : ((m : ℂ) + 1).im = 0 := by simp
      rw [h2] at him; linarith
    · have him := congrArg Complex.im hm; rw [h] at him
      have h2 : ((m : ℂ) + 1).im = 0 := by simp
      rw [h2] at him; linarith
    · have hre := congrArg Complex.re hm; rw [h] at hre
      have h2 : ((m : ℂ) + 1).re = (m : ℝ) + 1 := by simp
      rw [h2] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · have hre := congrArg Complex.re hm; rw [h] at hre
      have h2 : ((m : ℂ) + 1).re = (m : ℝ) + 1 := by simp
      rw [h2] at hre
      dsimp only [b] at hre
      have h2' : ((2 * N + 1 : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hm2 := Nat.cast_injective h2'
      omega
  have hrect_F : RiemannZeta.rectInt F σ b (-T) T = 0 := by
    rw [← hrect_zero]
    refine RiemannZeta.rectInt_congr ?_ ?_ ?_ ?_
    · intro x hx
      have hno : ¬ ∃ k ∈ Finset.range N, (x : ℂ) + (-T : ℝ) * Complex.I = (k : ℂ) + 1 :=
        fun ⟨k, _, hk⟩ ↦ hbd_no_pole _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩) k hk
      dsimp only [F_reg]; simp only [hno, ↓reduceDIte]
    · intro x hx
      have hno : ¬ ∃ k ∈ Finset.range N, (x : ℂ) + (T : ℝ) * Complex.I = (k : ℂ) + 1 :=
        fun ⟨k, _, hk⟩ ↦ hbd_no_pole _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩) k hk
      dsimp only [F_reg]; simp only [hno, ↓reduceDIte]
    · intro y hy
      have hno : ¬ ∃ k ∈ Finset.range N, (b : ℂ) + (y : ℝ) * Complex.I = (k : ℂ) + 1 :=
        fun ⟨k, _, hk⟩ ↦ hbd_no_pole _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩) k hk
      dsimp only [F_reg]; simp only [hno, ↓reduceDIte]
    · intro y hy
      have hno : ¬ ∃ k ∈ Finset.range N, (σ : ℂ) + (y : ℝ) * Complex.I = (k : ℂ) + 1 :=
        fun ⟨k, _, hk⟩ ↦ hbd_no_pole _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩) k hk
      dsimp only [F_reg]; simp only [hno, ↓reduceDIte]
  let S : Set ℂ := uIcc σ b ×ℂ {-T, T} ∪ {σ, b} ×ℂ uIcc (-T) T
  have hkern_cont : ContinuousOn (besselMellinKernel w u) S := fun z hz ↦ by
    have hz_re : σ ≤ z.re := by
      simp only [S, mem_union, Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff,
        uIcc_of_le hσb, mem_Icc] at hz
      rcases hz with ⟨h, _⟩ | ⟨h | h, _⟩
      · exact h.1
      · linarith
      · linarith
    exact (differentiableAt_besselMellinKernel hu (hbd_no_pole z hz)
      (by linarith)).continuousAt.continuousWithinAt
  have hpole_cont : ∀ k ∈ Finset.range N,
      ContinuousOn (fun z : ℂ ↦ -(c k * (z - ((k : ℂ) + 1))⁻¹)) S := fun k _ ↦ by
    refine ContinuousOn.neg (ContinuousOn.const_mul ?_ _)
    refine RiemannZeta.continuousOn_rectEdges_inv_sub ?_ ?_ ?_ ?_
    · simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    · simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, ne_eq]
      intro h; dsimp only [b] at h
      have h2 : ((2 * k + 2 : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hk2 := Nat.cast_injective h2
      omega
    · simp; linarith
    · simp; linarith
  have hsum_cont : ContinuousOn
      (fun z : ℂ ↦ -∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹) S := by
    have heq : (fun z : ℂ ↦ -∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹) =
        fun z : ℂ ↦ ∑ k ∈ Finset.range N, -(c k * (z - ((k : ℂ) + 1))⁻¹) := by
      ext z; simp [Finset.sum_neg_distrib]
    rw [heq]
    exact continuousOn_finsetSum _ hpole_cont
  have hrect_split : RiemannZeta.rectInt F σ b (-T) T =
      RiemannZeta.rectInt (besselMellinKernel w u) σ b (-T) T +
        RiemannZeta.rectInt (fun z ↦ -∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹)
          σ b (-T) T := by
    have heq : F = fun z ↦ besselMellinKernel w u z +
        (-∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹) := by
      ext z; dsimp only [F]; ring
    rw [heq]
    exact RiemannZeta.rectInt_add_continuous hkern_cont hsum_cont
  have hrect_poles :
      RiemannZeta.rectInt (fun z ↦ -∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹)
          σ b (-T) T =
        -(2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range N, c k) := by
    rw [show (fun z : ℂ ↦ -∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹) =
        fun z : ℂ ↦ (-1 : ℂ) * ∑ k ∈ Finset.range N, c k * (z - ((k : ℂ) + 1))⁻¹ by
          ext z; ring,
      RiemannZeta.rectInt_const_mul, neg_one_mul]
    congr 1
    have hsum_rect : ∀ M : ℕ, M ≤ N →
        RiemannZeta.rectInt (fun z : ℂ ↦ ∑ k ∈ Finset.range M, c k * (z - ((k : ℂ) + 1))⁻¹)
          σ b (-T) T = 2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range M, c k := by
      intro M hMN
      induction M with
      | zero => simp [RiemannZeta.rectInt_def]
      | succ M ih =>
        have hM_le : M ≤ N := by omega
        have hcM : ContinuousOn (fun z : ℂ ↦ c M * (z - ((M : ℂ) + 1))⁻¹) S := by
          refine ContinuousOn.const_mul ?_ _
          refine RiemannZeta.continuousOn_rectEdges_inv_sub ?_ ?_ ?_ ?_
          · simp; linarith [Nat.cast_nonneg (α := ℝ) M]
          · simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, ne_eq]
            intro h; dsimp only [b] at h
            have h2 : ((2 * M + 2 : ℕ) : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hM2 := Nat.cast_injective h2
            omega
          · simp; linarith
          · simp; linarith
        have hsM : ContinuousOn (fun z : ℂ ↦ ∑ k ∈ Finset.range M, c k * (z - ((k : ℂ) + 1))⁻¹)
            S := by
          refine continuousOn_finsetSum _ fun k hk ↦ ?_
          have hkN : k ∈ Finset.range N :=
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
          simpa using (hpole_cont k hkN).neg
        have hadd := RiemannZeta.rectInt_add_continuous hsM hcM
        simp only [Finset.sum_range_succ]
        rw [hadd, ih hM_le, RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_inv_sub
          (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
              exact hσ_hi.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) M]))
          (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; dsimp only [b]
              have : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ N)
              linarith)
          (by simp; linarith) (by simp; linarith)]
        ring
    exact hsum_rect N le_rfl
  rw [hrect_split, hrect_poles] at hrect_F
  linear_combination hrect_F

/-! ### Horizontal vanishing and right-edge factorial bound -/

private lemma tendsto_horiz_besselMellinKernel_zero {w u σ : ℝ} (_hw : 1 < w) (hu : 0 < u)
    (hσ_lo : 1 - w / 2 < σ) (hσ_hi : σ < 1) {N : ℕ} (hN : 1 ≤ N)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦
      ∫ x in σ..((N : ℝ) + 1 / 2), besselMellinKernel w u ((x : ℂ) + (sgn * T : ℝ) * Complex.I))
      atTop (𝓝 0) := by
  set b : ℝ := (N : ℝ) + 1 / 2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hσb : σ ≤ b := by dsimp only [b]; linarith
  obtain ⟨_, c₂, _, hc₂, hup⟩ := Complex.exists_vertical_strip_Gamma_bounds (1 - b) (1 - σ)
  obtain ⟨c₁, _, hc₁, _, hlo⟩ := Complex.exists_vertical_strip_Gamma_bounds (σ + w) (b + w)
  set C : ℝ := (b - σ) * ((c₂ / c₁) * (u ^ σ + u ^ b))
  have hC : 0 ≤ C := by positivity
  have hdecay : Tendsto (fun T : ℝ ↦ C * T ^ (1 - w - 2 * σ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - w - 2 * σ))).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T (hT : 1 ≤ T)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hT_abs : 1 ≤ |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]; exact hT
  have hbound : ∀ x ∈ uIoc σ b,
      ‖besselMellinKernel w u ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ ≤
        (c₂ / c₁) * (u ^ σ + u ^ b) * T ^ (1 - w - 2 * σ) := fun x hx ↦ by
    rw [uIoc_of_le hσb] at hx
    have hx_Icc : x ∈ Icc σ b := Set.Ioc_subset_Icc_self hx
    have hx1 : 1 - x ∈ Icc (1 - b) (1 - σ) := ⟨by linarith [hx_Icc.2], by linarith [hx_Icc.1]⟩
    have hx2 : x + w ∈ Icc (σ + w) (b + w) := ⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩
    have hnum : ‖Complex.Gamma (1 - ((x : ℂ) + (sgn * T : ℝ) * Complex.I))‖ ≤
        c₂ * T ^ ((1 - x) - 1 / 2) * Real.exp (-Real.pi * T / 2) := by
      have heq : ‖Complex.Gamma (1 - ((x : ℂ) + (sgn * T : ℝ) * Complex.I))‖ =
          ‖Complex.Gamma (((1 - x : ℝ) : ℂ) + (sgn * T : ℝ) * Complex.I)‖ := by
        rw [show (1 : ℂ) - ((x : ℂ) + (sgn * T : ℝ) * Complex.I) =
            ((1 - x : ℝ) : ℂ) - (sgn * T : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_Gamma_sub_mul_I]
      rw [heq]
      have h := (hup (1 - x) hx1 (sgn * T) hT_abs).2
      rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at h
    have hden : c₁ * T ^ ((x + w) - 1 / 2) * Real.exp (-Real.pi * T / 2) ≤
        ‖Complex.Gamma (((x : ℂ) + (sgn * T : ℝ) * Complex.I) + (w : ℂ))‖ := by
      rw [show ((x : ℂ) + (sgn * T : ℝ) * Complex.I) + (w : ℂ) =
          ((x + w : ℝ) : ℂ) + (sgn * T : ℝ) * Complex.I by push_cast; ring]
      have h := (hlo (x + w) hx2 (sgn * T) hT_abs).1
      rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at h
    have hden_pos : 0 < c₁ * T ^ ((x + w) - 1 / 2) * Real.exp (-Real.pi * T / 2) := by positivity
    have hquo : ‖Complex.Gamma (1 - ((x : ℂ) + (sgn * T : ℝ) * Complex.I)) /
        Complex.Gamma (((x : ℂ) + (sgn * T : ℝ) * Complex.I) + (w : ℂ))‖ ≤
        (c₂ / c₁) * T ^ (1 - w - 2 * x) := by
      rw [norm_div]
      refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
      have hexp : Real.exp (-Real.pi * T / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hr : T ^ ((1 - x) - 1 / 2) / T ^ ((x + w) - 1 / 2) = T ^ (1 - w - 2 * x) := by
        rw [← Real.rpow_sub (by linarith)]; congr 1; ring
      rw [← hr]; field_simp
    have hu_le : u ^ x ≤ u ^ σ + u ^ b := by
      rcases le_or_gt 1 u with hu1 | hu1
      · exact (Real.rpow_le_rpow_of_exponent_le hu1 hx_Icc.2).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hu.le _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hu hu1.le hx_Icc.1).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
    have hT_le : T ^ (1 - w - 2 * x) ≤ T ^ (1 - w - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hT (by linarith [hx_Icc.1])
    have hpow : ‖(u : ℂ) ^ ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ = u ^ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp
    rw [besselMellinKernel_def, norm_mul, hpow]
    calc ‖Complex.Gamma (1 - ((x : ℂ) + (sgn * T : ℝ) * Complex.I)) /
          Complex.Gamma (((x : ℂ) + (sgn * T : ℝ) * Complex.I) + (w : ℂ))‖ * u ^ x
        ≤ ((c₂ / c₁) * T ^ (1 - w - 2 * x)) * u ^ x :=
          mul_le_mul_of_nonneg_right hquo (Real.rpow_nonneg hu.le _)
      _ ≤ ((c₂ / c₁) * T ^ (1 - w - 2 * σ)) * (u ^ σ + u ^ b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by positivity)) hu_le
            (Real.rpow_nonneg hu.le _) (by positivity)
      _ = (c₂ / c₁) * (u ^ σ + u ^ b) * T ^ (1 - w - 2 * σ) := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hσb)] at hle
  exact hle.trans_eq (by dsimp only [C]; ring)

private lemma sin_pi_mul_nat_add_half (N : ℕ) (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((N : ℂ) + 1 / 2 + (t : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ N * (Real.cosh (Real.pi * t) : ℂ) := by
  have heq : (Real.pi : ℂ) * ((N : ℂ) + 1 / 2 + (t : ℂ) * Complex.I) =
      ((Real.pi / 2 + (N : ℤ) * Real.pi : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
    mul_one, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.cos_mul_I,
    Complex.ofReal_cosh, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one, zpow_natCast]

private lemma Gamma_natCast_add_mul_I (a : ℝ) (ha : 0 < a) (k : ℕ) (t : ℝ) :
    Complex.Gamma ((k : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I) =
      (∏ j ∈ Finset.range k, ((j : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (k : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Finset.prod_range_succ, mul_right_comm, ← ih,
      show ((k + 1 : ℕ) : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I =
        ((k : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne]
    ring

private lemma natCast_factorial_eq_prod (n : ℕ) :
    (n.factorial : ℝ) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ← ih]
    push_cast; ring

private lemma exists_norm_besselMellinKernel_half_add_le {w : ℝ} (hw : 1 < w) :
    ∃ C > 0, ∀ {u : ℝ}, 0 < u → ∀ {N : ℕ}, 1 ≤ N → ∀ t : ℝ,
      ‖besselMellinKernel w u (((N : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) *
          (if |t| ≤ 1 then 1 else |t| ^ (-w)) := by
  obtain ⟨c₁, _, hc₁, _, hgam_w_lo⟩ := Complex.exists_vertical_Gamma_bounds (1 / 2 + w)
  have hcont_w : ContinuousOn
      (fun t : ℝ ↦ ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      (Icc (-1) 1) := by
    refine Continuous.continuousOn ?_
    refine Continuous.norm ?_
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff := Complex.differentiableAt_Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_re,
          Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ContinuousAt.comp (g := Complex.Gamma)
      (f := fun x : ℝ ↦ ((1 / 2 + w : ℝ) : ℂ) + (x : ℂ) * Complex.I)
      hdiff.continuousAt (by fun_prop)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont_w
  set m₀ : ℝ := ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I)‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr <| Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  set C₁ : ℝ := 2 * Real.pi / (Real.sqrt Real.pi * m₀)
  set C₂ : ℝ := 2 * Real.sqrt (2 * Real.pi) / c₁
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {u} hu {N} hN t ↦ ?_⟩
  set s : ℂ := ((N : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_gam : Complex.Gamma s * Complex.Gamma (1 - s) =
      (Real.pi : ℂ) / ((-1 : ℂ) ^ N * (Real.cosh (Real.pi * t) : ℂ)) := by
    rw [Complex.Gamma_mul_Gamma_one_sub s]
    congr 1
    exact sin_pi_mul_nat_add_half N t
  have hcosh_ge_one : 1 ≤ Real.cosh (Real.pi * t) := Real.one_le_cosh _
  have hcosh_pos : 0 < Real.cosh (Real.pi * t) := by linarith
  have hnorm_refl : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ =
      Real.pi / Real.cosh (Real.pi * t) := by
    rw [← norm_mul, hs_gam, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hcosh_pos.le]
  have hhalf_sq : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
    have h0 := Complex.Gamma_mul_Gamma_one_sub ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    have hconj : 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        conj ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp; norm_num
    have hsin0 := sin_pi_mul_nat_add_half 0 t
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at hsin0
    rw [hconj, Complex.Gamma_conj, hsin0] at h0
    have hn := congrArg norm h0
    rw [norm_mul, Complex.norm_conj, ← sq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le] at hn
    exact hn
  have hhalf_eq : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by
    rw [← hhalf_sq, Real.sqrt_sq (norm_nonneg _)]
  have hs_lo : (1 / 2 : ℝ) * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖Complex.Gamma s‖ := by
    have heq := Gamma_natCast_add_mul_I (1 / 2) (by norm_num) N t
    have hs_eq : s = (N : ℂ) + ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    have hhalf_cast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have heq' : ‖Complex.Gamma s‖ =
        (∏ j ∈ Finset.range N, ‖(j : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I‖) *
          ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hs_eq, heq, hhalf_cast, norm_mul, Complex.norm_prod]
    rw [heq']
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsplit : Finset.range N = insert 0 ((Finset.range N).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hN)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase 0 _)]
    have h0_ge : (1 / 2 : ℝ) ≤ ‖((0 : ℕ) : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
      have h0 := Complex.abs_re_le_norm (((0 : ℕ) : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      have h0re : (((0 : ℕ) : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by
        simp
      rw [h0re] at h0
      exact (le_abs_self (1 / 2 : ℝ)).trans h0
    have hrest_ge : (1 : ℝ) ≤ ∏ j ∈ (Finset.range N).erase 0,
        ‖(j : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
      refine Finset.one_le_prod₀ fun j hj ↦ ?_
      have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      have hre := Complex.abs_re_le_norm ((j : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      have hjre : ((j : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = (j : ℝ) + 1 / 2 := by
        simp
      rw [hjre] at hre
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
      exact ((by linarith : (1 : ℝ) ≤ (j : ℝ) + 1 / 2).trans (le_abs_self _)).trans hre
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
      _ ≤ ‖((0 : ℕ) : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ *
            ∏ j ∈ (Finset.range N).erase 0, ‖(j : ℂ) + (1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ :=
          mul_le_mul h0_ge hrest_ge zero_le_one (norm_nonneg _)
  have hsw_lo : (N.factorial : ℝ) * ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖Complex.Gamma (s + (w : ℂ))‖ := by
    have heq := Gamma_natCast_add_mul_I (1 / 2 + w) (by linarith) N t
    have hsw_eq : s + (w : ℂ) = (N : ℂ) + ((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    have heq' : ‖Complex.Gamma (s + (w : ℂ))‖ =
        (∏ j ∈ Finset.range N, ‖(j : ℂ) + ((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I‖) *
          ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hsw_eq, heq, norm_mul, Complex.norm_prod]
    rw [heq']
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [natCast_factorial_eq_prod]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    have hre := Complex.abs_re_le_norm ((j : ℂ) + ((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hre_val : ((j : ℂ) + ((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I).re =
        (j : ℝ) + (1 / 2 + w) := by simp
    rw [hre_val] at hre
    calc (j : ℝ) + 1 ≤ (j : ℝ) + (1 / 2 + w) := by linarith
      _ ≤ |(j : ℝ) + (1 / 2 + w)| := le_abs_self _
      _ ≤ ‖(j : ℂ) + ((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := hre
  have h1s_le : ‖Complex.Gamma (1 - s)‖ ≤
      2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by
    have hden_pos : 0 < ‖Complex.Gamma s‖ := by
      rw [hhalf_eq] at hs_lo
      have : 0 < Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) :=
        Real.sqrt_pos.mpr (div_pos Real.pi_pos hcosh_pos)
      linarith
    have hhalf_pos : 0 < ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hhalf_eq]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hcosh_pos)
    calc ‖Complex.Gamma (1 - s)‖ = (Real.pi / Real.cosh (Real.pi * t)) / ‖Complex.Gamma s‖ :=
          eq_div_of_mul_eq hden_pos.ne' (by linarith [hnorm_refl])
      _ ≤ (Real.pi / Real.cosh (Real.pi * t)) /
            ((1 / 2 : ℝ) * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) :=
          div_le_div_of_nonneg_left (div_nonneg Real.pi_pos.le hcosh_pos.le)
            (mul_pos (by norm_num) hhalf_pos) hs_lo
      _ = 2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by
          rw [← hhalf_eq, ← hhalf_sq]
          field_simp [hhalf_pos.ne']
  have hpow : ‖(u : ℂ) ^ s‖ = u ^ ((N : ℝ) + 1 / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp [s]
  have hsw_pos : 0 < ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr <| Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hkern_le : ‖besselMellinKernel w u s‖ ≤
      (2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
        ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
        (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) := by
    rw [besselMellinKernel_def, norm_mul, norm_div, hpow]
    have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hgam_div : ‖Complex.Gamma (1 - s)‖ / ‖Complex.Gamma (s + (w : ℂ))‖ ≤
        2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
          ((N.factorial : ℝ) * ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :=
      div_le_div₀ (by positivity) h1s_le (mul_pos hfac_pos hsw_pos) hsw_lo
    calc (‖Complex.Gamma (1 - s)‖ / ‖Complex.Gamma (s + (w : ℂ))‖) * u ^ ((N : ℝ) + 1 / 2)
        ≤ (2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
            ((N.factorial : ℝ) * ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) *
            u ^ ((N : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right hgam_div (Real.rpow_nonneg hu.le _)
      _ = (2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
            ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
            (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) := by ring
  refine hkern_le.trans ?_
  have hufac_nn : 0 ≤ u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ) := by positivity
  by_cases ht1 : |t| ≤ 1
  · simp only [ht1, ↓reduceIte, mul_one]
    have hsqrt_le : Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) ≤ Real.sqrt Real.pi :=
      Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le hcosh_ge_one)
    have hm_le : m₀ ≤ ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      ht₀_min (abs_le.mp ht1)
    have hcoef : 2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
        ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max C₁ C₂ := by
      refine le_trans ?_ (le_max_left C₁ C₂)
      rw [show C₁ = 2 * Real.pi / (Real.sqrt Real.pi * m₀) by rfl,
        show 2 * Real.pi / (Real.sqrt Real.pi * m₀) = 2 * Real.sqrt Real.pi / m₀ by
          field_simp [hm₀.ne']; rw [Real.sq_sqrt Real.pi_pos.le]]
      exact div_le_div₀ (by positivity) (by gcongr) hm₀ hm_le
    exact (mul_le_mul_of_nonneg_right hcoef hufac_nn).trans_eq (by ring)
  · simp only [ht1, ↓reduceIte]
    have ht1' : 1 ≤ |t| := le_of_not_ge ht1
    have hcosh_exp : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
      rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_of_pos Real.pi_pos]
      linarith [Real.exp_pos (-(Real.pi * |t|))]
    have hsqrt_exp : Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) ≤
        Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2) := by
      have h1 : Real.pi / Real.cosh (Real.pi * t) ≤
          (2 * Real.pi) * Real.exp (-(Real.pi * |t|)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        calc Real.pi / Real.cosh (Real.pi * t) ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
              div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_exp
          _ = 2 * Real.pi / Real.exp (Real.pi * |t|) := by ring
      calc Real.sqrt (Real.pi / Real.cosh (Real.pi * t))
          ≤ Real.sqrt ((2 * Real.pi) * Real.exp (-(Real.pi * |t|))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp (-(Real.pi * |t|))) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2) := by
            congr 1
            rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
            congr 1; ring
    have hgam_lo : c₁ * |t| ^ w * Real.exp (-Real.pi * |t| / 2) ≤
        ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have h := (hgam_w_lo t ht1').1
      simpa [show (1 / 2 + w : ℝ) - 1 / 2 = w by ring] using h
    have hcoef : 2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
        ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        max C₁ C₂ * |t| ^ (-w) := by
      have hdiv : 2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
          ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2 * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) /
            (c₁ * |t| ^ w * Real.exp (-Real.pi * |t| / 2)) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hgam_lo
      have hexp : Real.exp (-Real.pi * |t| / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hrw : 2 * (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi * |t| / 2)) /
          (c₁ * |t| ^ w * Real.exp (-Real.pi * |t| / 2)) = C₂ * |t| ^ (-w) := by
        rw [Real.rpow_neg (abs_nonneg t)]
        dsimp only [C₂]
        field_simp [hexp]
      rw [hrw] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
        (Real.rpow_nonneg (abs_nonneg t) _))
    calc (2 * Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) /
          ‖Complex.Gamma (((1 / 2 + w : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
          (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ))
        ≤ (max C₁ C₂ * |t| ^ (-w)) * (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef hufac_nn
      _ = max C₁ C₂ * (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ)) * |t| ^ (-w) := by ring

private lemma hasSum_neg_besselMellinResidue {w u : ℝ} (_hw : 1 < w) (hu : 0 < u) :
    HasSum (fun k : ℕ ↦ -besselMellinResidue w u k)
      ((u ^ (1 - w / 2) * Real.besselJ w (2 * Real.sqrt u) : ℝ) : ℂ) := by
  have hbes := (Complex.hasSum_besselJ (w : ℂ) ((2 * Real.sqrt u : ℝ) : ℂ)).mul_left
    ((u ^ (1 - w / 2) : ℝ) : ℂ)
  rw [← Real.ofReal_besselJ_of_pos w (by positivity), ← Complex.ofReal_mul] at hbes
  refine hbes.congr_fun fun k ↦ ?_
  dsimp only [besselMellinResidue]
  rw [neg_neg]
  have hsqrt : ((2 * Real.sqrt u : ℝ) : ℂ) / 2 = ((Real.sqrt u : ℝ) : ℂ) := by
    push_cast; ring
  have hcpow : ((Real.sqrt u : ℝ) : ℂ) ^ (2 * (k : ℂ) + (w : ℂ)) =
      ((Real.sqrt u ^ (2 * (k : ℝ) + w) : ℝ) : ℂ) := by
    rw [show 2 * (k : ℂ) + (w : ℂ) = ((2 * (k : ℝ) + w : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (Real.sqrt_nonneg u)]
  have hpow_real : u ^ (1 - w / 2) * Real.sqrt u ^ (2 * (k : ℝ) + w) = u ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu,
      show 1 - w / 2 + 1 / 2 * (2 * (k : ℝ) + w) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hsqrt, hcpow, show (k : ℂ) + (w : ℂ) + 1 = (k : ℂ) + 1 + (w : ℂ) by ring]
  calc (-1 : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + 1 + (w : ℂ))) *
        (u : ℂ) ^ (k + 1)
      = (-1 : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + 1 + (w : ℂ))) *
          (((u ^ (1 - w / 2) : ℝ) : ℂ) * ((Real.sqrt u ^ (2 * (k : ℝ) + w) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul, hpow_real, Complex.ofReal_pow]
    _ = ((u ^ (1 - w / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ k * ((Real.sqrt u ^ (2 * (k : ℝ) + w) : ℝ) : ℂ) /
            ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + 1 + (w : ℂ)))) := by ring

/-! ### Main Mellin–Barnes residue-shift theorem -/

/-- **Mellin–Barnes residue-shift identity** (`` generalized to $w > 1$ and
$\sigma \in (1 - w / 2, 1)$):
$$\frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty}
  \frac{\Gamma(1 - s)}{\Gamma(s + w)} u^s\,\mathrm{d}s
  = u^{1 - w/2} J_w(2\sqrt{u}).$$ -/
theorem besselMellin_residue_shift {w u σ : ℝ}
    (hw : 1 < w) (hu : 0 < u) (hσ_lo : 1 - w / 2 < σ) (hσ_hi : σ < 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I =
      ((u ^ (1 - w / 2) * Real.besselJ w (2 * Real.sqrt u) : ℝ) : ℂ) := by
  have hint_σ : Integrable
      (fun t : ℝ ↦ besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) :=
    besselMellinKernel_verticalIntegrable_of_lt_one hw hu hσ_lo hσ_hi
  have hstep : ∀ N : ℕ, 1 ≤ N →
      (2 * Real.pi * Complex.I)⁻¹ *
          (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
        ∑ k ∈ Finset.range N, (-besselMellinResidue w u k) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, besselMellinKernel w u (((N : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.I := by
    intro N hN
    set b : ℝ := (N : ℝ) + 1 / 2
    have hb_lo : 1 - w / 2 < b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hb_ne : ∀ k : ℕ, b ≠ (k : ℝ) + 1 := fun k hk ↦ by
      dsimp only [b] at hk
      have h2 : ((2 * N + 1 : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hk2 := Nat.cast_injective h2
      omega
    have hint_b : Integrable
        (fun t : ℝ ↦ besselMellinKernel w u ((b : ℂ) + (t : ℂ) * Complex.I) * Complex.I) :=
      besselMellinKernel_verticalIntegrable hw hu hb_lo hb_ne
    have hrect_lim : Tendsto (fun T : ℝ ↦
        RiemannZeta.rectInt (besselMellinKernel w u) σ b (-T) T) atTop
        (𝓝 (0 - 0 +
          (∫ t : ℝ, besselMellinKernel w u ((b : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
          (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I))) := by
      have hbot := tendsto_horiz_besselMellinKernel_zero hw hu hσ_lo hσ_hi hN (-1) (by simp)
      have htop := tendsto_horiz_besselMellinKernel_zero hw hu hσ_lo hσ_hi hN 1 (by simp)
      have hbot' : Tendsto (fun T : ℝ ↦
          ∫ x in σ..b, besselMellinKernel w u ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := hbot.congr fun T ↦ by dsimp only [b]; simp
      have htop' : Tendsto (fun T : ℝ ↦
          ∫ x in σ..b, besselMellinKernel w u ((x : ℂ) + (T : ℂ) * Complex.I))
          atTop (𝓝 0) := htop.congr fun T ↦ by dsimp only [b]; simp [one_mul]
      have hright : Tendsto (fun T : ℝ ↦
          Complex.I * ∫ t in (-T)..T, besselMellinKernel w u ((b : ℂ) + (t : ℂ) * Complex.I))
          atTop
          (𝓝 (∫ t : ℝ, besselMellinKernel w u ((b : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) := by
        have ht := intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
        refine ht.congr fun T ↦ ?_
        simp only [id_eq]
        rw [intervalIntegral.integral_mul_const, mul_comm]
      have hleft : Tendsto (fun T : ℝ ↦
          Complex.I * ∫ t in (-T)..T, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I))
          atTop
          (𝓝 (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) := by
        have ht := intervalIntegral_tendsto_integral hint_σ tendsto_neg_atTop_atBot tendsto_id
        refine ht.congr fun T ↦ ?_
        simp only [id_eq]
        rw [intervalIntegral.integral_mul_const, mul_comm]
      exact ((hbot'.sub htop').add hright).sub hleft
    have hrect_const : Tendsto (fun T : ℝ ↦
        RiemannZeta.rectInt (besselMellinKernel w u) σ b (-T) T) atTop
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range N, besselMellinResidue w u k)) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT ↦
        (rectInt_besselMellinKernel_eq hw hu hσ_lo hσ_hi hN hT).symm)
    have hident := tendsto_nhds_unique hrect_lim hrect_const
    rw [sub_zero, zero_add] at hident
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) hident
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul, mul_sub] at hmul
    have hb_cast : (b : ℂ) = ((N : ℝ) + 1 / 2 : ℂ) := by dsimp only [b]; push_cast; ring
    rw [hb_cast] at hmul
    rw [Finset.sum_neg_distrib]
    linear_combination -hmul
  obtain ⟨C, hC_pos, hbd⟩ := exists_norm_besselMellinKernel_half_add_le hw
  let g : ℝ → ℝ := fun t ↦ if |t| ≤ 1 then 1 else |t| ^ (-w)
  have hg_int : Integrable g := by
    have hIic : IntegrableOn g (Iic (-1)) := by
      refine (integrableOn_abs_rpow_Iic_neg_one (by linarith : -w < -1)).congr_fun
        (fun t (ht : t ≤ -1) ↦ ?_) measurableSet_Iic
      dsimp only [g]
      split_ifs with h
      · have : |t| = -t := abs_of_nonpos (by linarith)
        have : t = -1 := by linarith
        subst this; norm_num
      · rfl
    have hIcc : IntegrableOn g (Icc (-1) 1) := by
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).congr_fun
        (fun t ht ↦ ?_) measurableSet_Icc
      dsimp only [g]
      have hle : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
      simp only [hle, ↓reduceIte]
    have hIoi : IntegrableOn g (Ioi 1) := by
      refine (integrableOn_abs_rpow_Ioi_one (by linarith : -w < -1)).congr_fun
        (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [g]
      have hnot : ¬ |t| ≤ 1 := not_le.mpr (by rw [abs_of_pos (by linarith)]; exact ht)
      simp only [hnot, ↓reduceIte]
    rw [← integrableOn_univ]
    have huniv : (univ : Set ℝ) = (Iic (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
      rcases le_or_gt t (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr h2
    rw [huniv]
    exact (hIic.union hIcc).union hIoi
  have htail_zero : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t : ℝ, besselMellinKernel w u (((N : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.I) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := (2 * Real.pi)⁻¹ * (C * u ^ (1 / 2 : ℝ) * ∫ t : ℝ, g t)
    have hM_nn : 0 ≤ M := by
      have hg_nn : 0 ≤ ∫ t : ℝ, g t := integral_nonneg fun t ↦ by
        dsimp only [g]; split_ifs <;> positivity
      positivity
    have hpow_fac : Tendsto (fun N : ℕ ↦ M * (u ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.summable_pow_div_factorial u).tendsto_atTop_zero.const_mul M
    refine squeeze_zero_norm' ?_ hpow_fac
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_inv, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one]
    have hint_le : ‖∫ t : ℝ, besselMellinKernel w u
        (((N : ℝ) + 1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ ≤
        ∫ t : ℝ, (C * (u ^ ((N : ℝ) + 1 / 2) / (N.factorial : ℝ))) * g t := by
      refine norm_integral_le_of_norm_le (hg_int.const_mul _) (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hbd hu hN t
    rw [integral_const_mul, show u ^ ((N : ℝ) + 1 / 2) = u ^ (1 / 2 : ℝ) * u ^ N by
      rw [Real.rpow_add hu, Real.rpow_natCast, mul_comm]] at hint_le
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    dsimp only [M]; ring
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-besselMellinResidue w u k))
      atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) := by
    have hdiff : Tendsto (fun N : ℕ ↦
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
            ∑ k ∈ Finset.range N, (-besselMellinResidue w u k)))
        atTop
        (𝓝 (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)) - 0)) :=
      (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ t : ℝ, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I))).sub
        (htail_zero.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ (hstep N hN).symm))
    rw [sub_zero] at hdiff
    exact hdiff.congr fun N ↦ by ring
  exact tendsto_nhds_unique hsum_lim (hasSum_neg_besselMellinResidue hw hu).tendsto_sum_nat

/-! ### Truncated Bessel contour integral and pole-free contour shift -/

/-- Truncated vertical Mellin–Barnes contour integral
$$\frac{1}{2\pi i} \int_{\sigma - iT}^{\sigma + iT}
  \frac{\Gamma(1 - s)}{\Gamma(s + w)} u^s\,\mathrm{d}s.$$ -/
noncomputable def besselContourIntegral (w u σ T : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∫ t in (-T)..T, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I

/-- Definitional unfolding of `besselContourIntegral`. -/
theorem besselContourIntegral_def (w u σ T : ℝ) :
    besselContourIntegral w u σ T =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-T)..T, besselMellinKernel w u ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by
  rfl

/-- Cauchy contour shift for `besselContourIntegral` across a pole-free vertical strip
$[\sigma_1, \sigma_2] \subset (-w, 1)$ for $T \ge 0$ and $u > 0$. -/
theorem besselContourIntegral_sub_eq {w u σ₁ σ₂ T : ℝ}
    (hu : 0 < u) (hσ₁ : -w < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < 1) (hT : 0 ≤ T) :
    besselContourIntegral w u σ₁ T - besselContourIntegral w u σ₂ T =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ x in σ₁..σ₂, besselMellinKernel w u ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ x in σ₁..σ₂, besselMellinKernel w u ((x : ℂ) + (T : ℂ) * Complex.I))) := by
  have hdiff : DifferentiableOn ℂ (besselMellinKernel w u) (Set.Icc σ₁ σ₂ ×ℂ Set.Icc (-T) T) := by
    intro z hz
    have hz_re : σ₁ ≤ z.re ∧ z.re ≤ σ₂ := by simpa using hz.1
    refine (differentiableAt_besselMellinKernel hu (fun m hm ↦ ?_) ?_).differentiableWithinAt
    · have hre := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · linarith
  have hrect := RiemannZeta.rectInt_eq_zero_of_diff hσ₁₂ (by linarith : -T ≤ T) hdiff
  rw [RiemannZeta.rectInt_def] at hrect
  have hsub : (∫ t in (-T)..T, besselMellinKernel w u ((σ₁ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.I) -
      (∫ t in (-T)..T, besselMellinKernel w u ((σ₂ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) =
      (∫ x in σ₁..σ₂, besselMellinKernel w u ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, besselMellinKernel w u ((x : ℂ) + (T : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    linear_combination -hrect
  rw [besselContourIntegral_def, besselContourIntegral_def, ← mul_sub, hsub]

end Papers.arxiv_2110_10796
