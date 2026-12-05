module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Elin, Fiana Jacobzon, Nikola Tuneski,
   "The Fekete--Szeg\"{o} problem and filtration of generators", arXiv:2111.04176,
   https://arxiv.org/abs/2111.04176. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.BriotBouquet
public import PaperLib.Dynamics.HolomorphicSemigroup.Filtration
public import Papers.arxiv_2111_04176.PreliminariesAndStratification

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Filtration of Mocanu's Type ($M_{0, \beta}$) and Sharp Fekete–Szegö Bounds

This module formalizes Section 3 (`\label{sect-Mocanu_class}`, `main.tex` lines 498–689) of
Mark Elin, Fiana Jacobzon, and Nikola Tuneski, *The Fekete–Szegö problem and filtration of
generators* (`arXiv:2111.04176v1`, public domain `CC0 1.0`), inside
`namespace Papers.arxiv_2111_04176`:

1. **Starlike class $S^* = S^*(0)$, univalence, and normalized holomorphic logarithms**:
   `IsStarlikeAnalytic`, `IsStarlikeAnalytic.isSchlicht` (via `Complex.starlikeLinearizer`), and
   the normalized holomorphic logarithm branch `holomorphicLogZero`.
2. **Lemma 3.1 (`\label{g-gef}`, `main.tex` lines 510–541)**:
   `mocanuStarlikeTransform` ($g(z) = z (f'(z))^{(2-2\beta)/(2-\beta)}
   (f(z)/z)^{2\beta/(2-\beta)}$), the logarithmic derivative identity
   `logDerivNormalized_mocanuStarlikeTransform` (eq. (3.4)), the starlikeness equivalence
   `isInFiltrationClass_zero_left_iff_isStarlikeAnalytic`, the differential inversion
   `mocanuStarlikeTransform_deriv_inversion`, and the radial integral inversion formulas
   `mocanuStarlikeTransform_integral_exp_eq` and `mocanuStarlikeTransform_integral_inversion`
   (eq. (3.2)).
3. **Lemma 3.2 (`\label{lemm-star}`, `main.tex` lines 547–581) and Remark 3.1 (`main.tex` line
   583)**:
   `dslope_ne_zero_of_re_filtrationDiffOp_zero_left_gt`,
   `IsInFiltrationClass.isStarlikeOfOrder_half_of_zero_left` ($M_{0,\beta} \subseteq S^*(1/2)$ for
   $\beta \le 1$), `IsInFiltrationClass.isStarlikeAnalytic_of_zero_left`, and
   `IsInFiltrationClass.isSchlicht_of_zero_left` ($M_{0,\beta} \subseteq S^* \subseteq \mathcal{S}$
   for $0 \le \beta < 2$).
4. **Theorem 3.1 (`\label{thm-filtr-beta}`, `main.tex` lines 585–652)**:
   `filtrationClass_zero_left_mono` ($M_{0,\beta} \subseteq M_{0,\beta_1}$ for
   $\beta < \beta_1 \le 1$).
5. **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` lines 656–688)**:
   `isGeneratorFiltration_mocanu`, `filtrationClass_zero_one_ssubset_generator`, the
   Briot–Bouquet extremal `briotBouquetMocanuExtremal` ($f^{(2)}$), attainment
   `exists_isInFiltrationClass_zero_left_norm_feketeSzego_eq`, and the sharp Fekete–Szegö
   supremum `sSup_norm_feketeSzego_filtrationClass_zero_left`
   ($\sup_{f \in M_{0,\beta}} |\Phi_\lambda(f)| = \max\left(\frac{2-\beta}{6-4\beta},
   |1 - \lambda|\right)$ for $0 \le \beta \le 1$).

## Main declarations

- `IsStarlikeAnalytic`, `IsStarlikeAnalytic.isSchlicht`, `holomorphicLogZero`,
  `holomorphicLogZero_spec`
- `mocanuStarlikeTransform`, `logDerivNormalized_mocanuStarlikeTransform`,
  `isInFiltrationClass_zero_left_iff_isStarlikeAnalytic`,
  `mocanuStarlikeTransform_deriv_inversion`, `mocanuStarlikeTransform_integral_exp_eq`,
  `mocanuStarlikeTransform_integral_inversion`
- `dslope_ne_zero_of_re_filtrationDiffOp_zero_left_gt`,
  `IsInFiltrationClass.isStarlikeOfOrder_half_of_zero_left`,
  `IsInFiltrationClass.isStarlikeAnalytic_of_zero_left`,
  `IsInFiltrationClass.isSchlicht_of_zero_left`
- `filtrationClass_zero_left_mono`
- `isGeneratorFiltration_mocanu`, `filtrationClass_zero_one_ssubset_generator`,
  `briotBouquetMocanuExtremal`, `briotBouquetMocanuExtremal_spec`,
  `exists_isInFiltrationClass_zero_left_norm_feketeSzego_eq`,
  `bddAbove_norm_feketeSzego_filtrationClass_zero_left`,
  `sSup_norm_feketeSzego_filtrationClass_zero_left`

## Source correspondence

In `main.tex` (`arXiv:2111.04176v1`):

- Section 3, Lemma 3.1 (`\label{g-gef}`, `main.tex` lines 510–541):
  `IsStarlikeAnalytic`, `holomorphicLogZero`, `holomorphicLogZero_spec`,
  `holomorphicLogZero_eq_of_exp_eq`, `mocanuStarlikeTransform`,
  `mocanuStarlikeTransform_isNormalizedAnalytic`, `logDerivNormalized_mocanuStarlikeTransform`,
  `isInFiltrationClass_zero_left_iff_isStarlikeAnalytic`,
  `mocanuStarlikeTransform_deriv_inversion`, `mocanuStarlikeTransform_integral_exp_eq`,
  `mocanuStarlikeTransform_integral_inversion`.
- Section 3, Lemma 3.2 (`\label{lemm-star}`, `main.tex` lines 547–581):
  `dslope_ne_zero_of_re_filtrationDiffOp_zero_left_gt`,
  `IsInFiltrationClass.isStarlikeOfOrder_half_of_zero_left`.
- Section 3, Remark 3.1 (`main.tex` line 583):
  `IsInFiltrationClass.isStarlikeAnalytic_of_zero_left`,
  `IsInFiltrationClass.isSchlicht_of_zero_left`, `IsStarlikeAnalytic.isSchlicht`.
- Section 3, Theorem 3.1 (`\label{thm-filtr-beta}`, `main.tex` lines 585–652):
  `filtrationClass_zero_left_mono`.
- Section 3, Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` lines 656–688):
  `isGeneratorFiltration_mocanu`, `filtrationClass_zero_one_ssubset_generator`,
  `briotBouquetMocanuExtremal`, `briotBouquetMocanuExtremal_spec`,
  `exists_isInFiltrationClass_zero_left_norm_feketeSzego_eq`,
  `bddAbove_norm_feketeSzego_filtrationClass_zero_left`,
  `sSup_norm_feketeSzego_filtrationClass_zero_left`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04176

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

private lemma taylorCoeffZero_two (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

/-! ### 1. Starlike class $S^*$, univalence, and normalized holomorphic logarithms -/

section StarlikeAndLogarithm

/-- The normalized starlike class $S^* = S^*(0)$ on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def IsStarlikeAnalytic (f : ℂ → ℂ) : Prop := IsStarlikeOfOrder 0 f
theorem isStarlikeAnalytic_def (f : ℂ → ℂ) : IsStarlikeAnalytic f = IsStarlikeOfOrder 0 f := rfl
@[simp, grind =] theorem isStarlikeAnalytic_iff {f : ℂ → ℂ} :
    IsStarlikeAnalytic f ↔ IsStarlikeOfOrder 0 f := Iff.rfl

/-- Every function in `IsStarlikeAnalytic` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsStarlikeAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsStarlikeAnalytic f) :
    IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1

/-- Nonvanishing of `dslope f 0` on `Metric.ball 0 1` for `f ∈ IsStarlikeAnalytic`. -/
theorem IsStarlikeAnalytic.dslope_ne_zero {f : ℂ → ℂ} (hf : IsStarlikeAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Positivity `0 < (logDerivNormalized f z).re` on `Metric.ball 0 1` for `f ∈ IsStarlikeAnalytic`.
-/
theorem IsStarlikeAnalytic.re_logDerivNormalized_pos {f : ℂ → ℂ} (hf : IsStarlikeAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (logDerivNormalized f z).re := hf.2.2 z hz

/-- Every starlike function of order `α ≥ 0` belongs to `IsStarlikeAnalytic`. -/
theorem IsStarlikeOfOrder.isStarlikeAnalytic_of_nonneg {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsStarlikeAnalytic f :=
  ⟨hf.1, hf.2.1, fun z hz ↦ hα.trans_lt (hf.2.2 z hz)⟩

/-- For `f ∈ IsStarlikeAnalytic`, `logDerivNormalized f` is normalized Carathéodory. -/
theorem IsStarlikeAnalytic.isNormalizedCaratheodory_logDerivNormalized {f : ℂ → ℂ}
    (hf : IsStarlikeAnalytic f) : IsNormalizedCaratheodory (logDerivNormalized f) := by
  have h := hf.isNormalizedCaratheodory
  simpa using h

/-- Every starlike function in `IsStarlikeAnalytic` is univalent (`Complex.IsSchlicht`) on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeAnalytic.isSchlicht {f : ℂ → ℂ} (hf : IsStarlikeAnalytic f) : IsSchlicht f := by
  have hfA := hf.isNormalizedAnalytic
  have hq := hf.isNormalizedCaratheodory_logDerivNormalized
  let p : ℂ → ℂ := fun z ↦ (logDerivNormalized f z)⁻¹
  have hp : IsNormalizedCaratheodory p := hq.inv
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hu_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ hf.dslope_ne_zero hz
  have hdslope_p : Set.EqOn (dslope (fun w ↦ (p w)⁻¹) 0)
      (fun w ↦ deriv (dslope f 0) w / dslope f 0 w) (Metric.ball 0 1) := fun w hw ↦ by
    have hinv : (fun u ↦ (p u)⁻¹) = logDerivNormalized f := funext fun u ↦ inv_inv _
    rw [hinv]
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same]
      have hL_diff := differentiableOn_logDerivNormalized isOpen_ball h0 hfA.differentiableOn hu_ne
      have hrel : (fun u ↦ (logDerivNormalized f u - 1) * dslope f 0 u) =ᶠ[𝓝 (0 : ℂ)]
          fun u ↦ u * deriv (dslope f 0) u :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun v hv ↦ by
          dsimp only
          rw [logDerivNormalized_def, add_sub_cancel_left, div_mul_cancel₀ _ (hu_ne v hv)]
      have hdL := (hL_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      have hdu := (hu_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      have hdu2 := ((hu_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
      have heq := ((hdL.sub_const 1).fun_mul hdu).deriv.symm.trans
        (hrel.deriv_eq.trans ((hasDerivAt_id' (0 : ℂ)).fun_mul hdu2).deriv)
      simp only [logDerivNormalized_zero, hfA.dslope_zero, sub_self, mul_one, zero_mul,
        add_zero, one_mul, div_one] at heq ⊢
      exact heq
    · rw [dslope_of_ne _ hw0, slope_def_field, logDerivNormalized_zero, sub_zero,
        logDerivNormalized_def, add_sub_cancel_left, mul_div_assoc, mul_div_cancel_left₀ _ hw0]
  let g : ℂ → ℂ := fun w ↦ deriv (dslope f 0) w / dslope f 0 w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hu_diff.deriv isOpen_ball).div hu_diff hu_ne
  let k : ℂ → ℂ := fun z ↦ dslope f 0 z * Complex.exp (-Complex.wedgeIntegral 0 z g)
  have hk_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    (((hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral
        hg_diff.continuousOn hz).neg.cexp).congr_deriv
      (by dsimp only [g]; have := hu_ne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by simp [k, hfA.deriv_zero, Complex.wedgeIntegral]
  have heq_lin : Set.EqOn (starlikeLinearizer p) f (Metric.ball 0 1) := fun z hz ↦ by
    have hkz : k z = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk_d w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk_d w hw).deriv) hz h0).trans hk0
    have hexp_eq : Complex.exp (Complex.wedgeIntegral 0 z g) = dslope f 0 z := by
      have hmul : k z * Complex.exp (Complex.wedgeIntegral 0 z g) = dslope f 0 z := by
        dsimp only [k]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      rwa [hkz, one_mul] at hmul
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hwedge_eq : Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p w)⁻¹) 0) =
        Complex.wedgeIntegral 0 z g := by
      simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_zero, zero_mul, add_zero]
      congr 1
      · refine intervalIntegral.integral_congr fun x hx ↦ hdslope_p ?_
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
        have hx_le : |x| ≤ |z.re| := by
          rcases le_total 0 z.re with h0z | hz0
          · rw [uIcc_of_le h0z] at hx
            rw [abs_of_nonneg hx.1, abs_of_nonneg h0z]; exact hx.2
          · rw [uIcc_of_ge hz0] at hx
            rw [abs_of_nonpos hx.2, abs_of_nonpos hz0]; linarith [hx.1]
        exact hx_le.trans_lt ((abs_re_le_norm z).trans_lt hz_lt)
      · congr 1
        refine intervalIntegral.integral_congr fun y hy ↦ hdslope_p ?_
        rw [mem_ball_zero_iff]
        have hy_le : y ^ 2 ≤ z.im ^ 2 := by
          rcases le_total 0 z.im with h0z | hz0
          · rw [uIcc_of_le h0z] at hy; nlinarith [hy.1, hy.2]
          · rw [uIcc_of_ge hz0] at hy; nlinarith [hy.1, hy.2]
        have hsq : ‖(z.re : ℂ) + (y : ℂ) * I‖ ^ 2 < 1 ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_add_mul_I]
          have hzn := normSq_eq_norm_sq z
          rw [normSq_apply] at hzn
          nlinarith [norm_nonneg z]
        exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
    rw [starlikeLinearizer_def, hwedge_eq, hexp_eq, ← hfA.eq_mul_dslope]
  exact isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hfA, (injOn_starlikeLinearizer hp).congr heq_lin⟩

private lemma exists_holomorphic_log_zero_ball {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1)) (hu0 : u 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv u z / u z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = u z := by
  obtain ⟨H, hH⟩ := ((hu.deriv isOpen_ball).div hu hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv u z / u z) z :=
    fun z hz ↦ (hH z hz).sub_const (H 0)
  have hL0 : L 0 = 0 := sub_self (H 0)
  let k : ℂ → ℂ := fun z ↦ u z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    (((hu.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by simp [k, hL0, hu0]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hkz : u z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-- Canonical holomorphic logarithm branch `L` of a nowhere-vanishing holomorphic map `u` on
`Metric.ball (0 : ℂ) 1` with `u 0 = 1` and `L 0 = 0` (defaulting to `0` outside this domain). -/
noncomputable def holomorphicLogZero (u : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hex : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv u z / u z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = u z
    then Classical.choose hex else 0

/-- Specification of `holomorphicLogZero`: whenever `u` is holomorphic and nonvanishing on
`Metric.ball 0 1` with `u 0 = 1`, `L := holomorphicLogZero u` is holomorphic on `Metric.ball 0 1`
with `L 0 = 0`, `HasDerivAt L (deriv u z / u z) z`, and `Complex.exp (L z) = u z`. -/
theorem holomorphicLogZero_spec {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hu0 : u 0 = 1) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ 0) :
    DifferentiableOn ℂ (holomorphicLogZero u) (Metric.ball 0 1) ∧
      holomorphicLogZero u 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (holomorphicLogZero u) (deriv u z / u z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (holomorphicLogZero u z) = u z := by
  classical
  have hex := exists_holomorphic_log_zero_ball hu hu0 hne
  simp only [holomorphicLogZero, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness of normalized holomorphic logarithms on `Metric.ball (0 : ℂ) 1`: any holomorphic
`L` on `Metric.ball 0 1` with `L 0 = 0` and `Complex.exp (L z) = u z` agrees with
`holomorphicLogZero u` throughout `Metric.ball 0 1`. -/
theorem holomorphicLogZero_eq_of_exp_eq {u L : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1)) (hu0 : u 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ 0)
    (hL : DifferentiableOn ℂ L (Metric.ball 0 1)) (hL0 : L 0 = 0)
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = u z) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    L z = holomorphicLogZero u z := by
  obtain ⟨hL₀, hL₀0, hL₀d, _⟩ := holomorphicLogZero_spec hu hu0 hne
  have hLd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv u w / u w) w := fun w hw ↦ by
    have hev : (fun x ↦ Complex.exp (L x)) =ᶠ[𝓝 w] u :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hexp
    have hd1 := ((hL.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.cexp).deriv
    rw [hev.deriv_eq, hexp w hw] at hd1
    have hder : deriv L w = deriv u w / u w := by
      rw [hd1, mul_div_cancel_left₀ _ (hne w hw)]
    rw [← hder]; exact (hL.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hdiff_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun x ↦ L x - holomorphicLogZero u x) w = 0 := fun w hw ↦ by
    have hdsub := ((hLd w hw).sub (hL₀d w hw)).deriv
    exact hdsub.trans (sub_self _)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (hL.sub hL₀) hdiff_zero hz (mem_ball_self one_pos)
  change L z - holomorphicLogZero u z = L 0 - holomorphicLogZero u 0 at hconst
  simp only [hL0, hL₀0, sub_self] at hconst
  exact sub_eq_zero.mp hconst

end StarlikeAndLogarithm

/-! ### 2. Lemma 3.1: Mocanu–Starlike transform and inversion formulas -/

section MocanuStarlikeTransform

/-- The Mocanu–Starlike transform (`\label{g-gef}`, eq. (3.1)):
$$g(z) = z (f'(z))^{\frac{2 - 2\beta}{2 - \beta}}
  \left(\frac{f(z)}{z}\right)^{\frac{2\beta}{2 - \beta}},$$
realized via the normalized holomorphic logarithm branches `holomorphicLogZero (deriv f)` and
`holomorphicLogZero (dslope f 0)`. -/
@[expose] noncomputable def mocanuStarlikeTransform (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp
    (((2 - 2 * β) / (2 - β) : ℝ) * holomorphicLogZero (deriv f) z +
      ((2 * β) / (2 - β) : ℝ) * holomorphicLogZero (dslope f 0) z)

/-- The logarithmic exponent
$\frac{2 - 2\beta}{2 - \beta}\log f'(z) + \frac{2\beta}{2 - \beta}\log(f(z)/z)$
entering `mocanuStarlikeTransform β f`. -/
@[expose] noncomputable def mocanuExponent (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((2 - 2 * β) / (2 - β) : ℝ) * holomorphicLogZero (deriv f) z +
    ((2 * β) / (2 - β) : ℝ) * holomorphicLogZero (dslope f 0) z

private lemma mocanuExponent_spec {β : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    DifferentiableOn ℂ (mocanuExponent β f) (Metric.ball 0 1) ∧
      mocanuExponent β f 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (mocanuExponent β f)
          (((2 - 2 * β) / (2 - β) : ℝ) * (deriv (deriv f) z / deriv f z) +
            ((2 * β) / (2 - β) : ℝ) * (deriv (dslope f 0) z / dslope f 0 z)) z := by
  obtain ⟨hL₁_diff, hL₁0, hL₁d, _⟩ :=
    holomorphicLogZero_spec (hf.differentiableOn.deriv isOpen_ball) hf.deriv_zero hd1
  obtain ⟨hL₀_diff, hL₀0, hL₀d, _⟩ :=
    holomorphicLogZero_spec hf.differentiableOn_dslope hf.dslope_zero hd0
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (mocanuExponent β f)
        (((2 - 2 * β) / (2 - β) : ℝ) * (deriv (deriv f) z / deriv f z) +
          ((2 * β) / (2 - β) : ℝ) * (deriv (dslope f 0) z / dslope f 0 z)) z :=
    fun z hz ↦ ((hL₁d z hz).const_mul _).add ((hL₀d z hz).const_mul _)
  exact ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
    by simp [mocanuExponent, hL₁0, hL₀0], hd⟩

/-- For `β ≠ 2` and `f ∈ IsNormalizedAnalytic` with nonvanishing `dslope f 0` and `deriv f` on
`Metric.ball 0 1`, `g := mocanuStarlikeTransform β f` belongs to `IsNormalizedAnalytic`,
`dslope g 0 z = exp (mocanuExponent β f z)`, and `dslope g 0 z ≠ 0` on `Metric.ball 0 1`. -/
theorem mocanuStarlikeTransform_isNormalizedAnalytic {β : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    IsNormalizedAnalytic (mocanuStarlikeTransform β f) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope (mocanuStarlikeTransform β f) 0 z =
          Complex.exp (mocanuExponent β f z)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (mocanuStarlikeTransform β f) 0 z ≠ 0 := by
  obtain ⟨hE_diff, hE0, _⟩ := mocanuExponent_spec hf hd0 hd1
  let g := mocanuStarlikeTransform β f
  have hg_eq : g = fun z ↦ z * Complex.exp (mocanuExponent β f z) := rfl
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_id.mul hE_diff.cexp
  have hg0 : g 0 = 0 := by simp [g, mocanuStarlikeTransform]
  have hdg0 : deriv g 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hd := (hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hE_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.cexp)
    simpa [hg_eq, hE0] using hd.deriv
  have hgA : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr ⟨hg_diff, hg0, hdg0⟩
  have hdslope_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope g 0 z = Complex.exp (mocanuExponent β f z) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hgA.dslope_zero, hE0, Complex.exp_zero]
    · rw [hgA.dslope_eq_div hz0]; dsimp only [g, mocanuStarlikeTransform, mocanuExponent]
      exact mul_div_cancel_left₀ _ hz0
  exact ⟨hgA, hdslope_eq, fun z hz ↦ by rw [hdslope_eq z hz]; exact Complex.exp_ne_zero _⟩

/-- **Logarithmic derivative identity (`\label{g-star-f}`, eq. (3.4)):** for `β ≠ 2`,
`((2 - β) / 2) * logDerivNormalized (mocanuStarlikeTransform β f) z =`
`filtrationDiffOp 0 β f z - β / 2`. -/
theorem logDerivNormalized_mocanuStarlikeTransform {β : ℝ} (hβ : β ≠ 2) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((2 - β) / 2 : ℝ) * logDerivNormalized (mocanuStarlikeTransform β f) z =
      filtrationDiffOp 0 β f z - (β / 2 : ℝ) := by
  obtain ⟨_, hEd0, hEd⟩ := mocanuExponent_spec hf hd0 hd1
  obtain ⟨_, hdslope_eq, _⟩ := mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1
  have h2β_c : 2 - (β : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hβ.symm)
  have hderiv_dslope : deriv (dslope (mocanuStarlikeTransform β f) 0) z =
      Complex.exp (mocanuExponent β f z) *
        (((2 - 2 * β) / (2 - β) : ℝ) * (deriv (deriv f) z / deriv f z) +
          ((2 * β) / (2 - β) : ℝ) * (deriv (dslope f 0) z / dslope f 0 z)) := by
    rw [(Set.EqOn.eventuallyEq_of_mem hdslope_eq (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact (hEd z hz).cexp.deriv
  have hlog_g : logDerivNormalized (mocanuStarlikeTransform β f) z =
      1 + z * (((2 - 2 * β) / (2 - β) : ℝ) * (deriv (deriv f) z / deriv f z) +
        ((2 * β) / (2 - β) : ℝ) * (deriv (dslope f 0) z / dslope f 0 z)) := by
    rw [logDerivNormalized_def, hdslope_eq z hz, hderiv_dslope]
    have hexp_ne := Complex.exp_ne_zero (mocanuExponent β f z)
    field_simp [hexp_ne]
  rw [hlog_g, filtrationDiffOp_zero_left, logDerivNormalized_def]
  have hd0z := hd0 z hz
  have hd1z := hd1 z hz
  push_cast
  field_simp [h2β_c, hd0z, hd1z]
  ring

/-- **Lemma 3.1 (equivalence, `main.tex` line 511):** for `β < 2` with `β ≠ 1` and
`f ∈ IsNormalizedAnalytic` having nonvanishing `dslope f 0` and `deriv f` on `Metric.ball 0 1`,
`IsInFiltrationClass 0 β f ↔ IsStarlikeAnalytic (mocanuStarlikeTransform β f)`. -/
theorem isInFiltrationClass_zero_left_iff_isStarlikeAnalytic {β : ℝ} (hβ2 : β < 2) (_hβ1 : β ≠ 1)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    IsInFiltrationClass 0 β f ↔ IsStarlikeAnalytic (mocanuStarlikeTransform β f) := by
  obtain ⟨hgA, _, hgd0⟩ := mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1
  have hpos : 0 < (2 - β) / 2 := by linarith
  rw [isInFiltrationClass_iff, isStarlikeAnalytic_iff, isStarlikeOfOrder_iff,
    isNormalizedHolomorphicOn_ball_iff]
  refine ⟨fun ⟨_, _, _, hre⟩ ↦ ⟨hgA, hgd0, fun z hz ↦ ?_⟩,
    fun ⟨_, _, hre_g⟩ ↦ ⟨hf, fun _ ↦ hd0, fun _ ↦ hd1, fun z hz ↦ ?_⟩⟩
  · have hid :=
      congrArg re (logDerivNormalized_mocanuStarlikeTransform (ne_of_lt hβ2) hf hd0 hd1 hz)
    simp only [re_ofReal_mul, sub_re, ofReal_re] at hid
    have hgt := hre z hz
    rw [zero_add] at hgt
    nlinarith
  · have hid :=
      congrArg re (logDerivNormalized_mocanuStarlikeTransform (ne_of_lt hβ2) hf hd0 hd1 hz)
    simp only [re_ofReal_mul, sub_re, ofReal_re] at hid
    rw [zero_add]
    nlinarith [hre_g z hz]

/-- **Differential inversion identity in Lemma 3.1 (`\label{f-from-g}`, differential form):**
for all `β < 2` with `β ≠ 1`, `L_g := holomorphicLogZero (dslope (mocanuStarlikeTransform β f) 0)`
equals `mocanuExponent β f`, so `f` and `deriv f` are recovered algebraically from `L_g` and
`L₀ := holomorphicLogZero (dslope f 0)`. -/
theorem mocanuStarlikeTransform_deriv_inversion {β : ℝ} (hβ2 : β < 2) (hβ1 : β ≠ 1) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let g := mocanuStarlikeTransform β f
    let L_g := holomorphicLogZero (dslope g 0)
    let L₀ := holomorphicLogZero (dslope f 0)
    ((2 - β) / (2 - 2 * β) : ℝ) * L_g z - ((β / (1 - β) : ℝ) : ℂ) * L₀ z =
        holomorphicLogZero (deriv f) z ∧
      deriv f z = Complex.exp
        (((2 - β) / (2 - 2 * β) : ℝ) * L_g z - ((β / (1 - β) : ℝ) : ℂ) * L₀ z) ∧
      f z = z * Complex.exp (L₀ z) := by
  intro g L_g L₀
  obtain ⟨hgA, hdslope_eq, hgd0⟩ := mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1
  obtain ⟨hE_diff, hE0, _⟩ := mocanuExponent_spec hf hd0 hd1
  obtain ⟨_, _, _, hL₁_exp⟩ :=
    holomorphicLogZero_spec (hf.differentiableOn.deriv isOpen_ball) hf.deriv_zero hd1
  obtain ⟨_, _, _, hL₀_exp⟩ :=
    holomorphicLogZero_spec hf.differentiableOn_dslope hf.dslope_zero hd0
  have hLg_eq_E : L_g z = mocanuExponent β f z :=
    (holomorphicLogZero_eq_of_exp_eq hgA.differentiableOn_dslope hgA.dslope_zero hgd0
      hE_diff hE0 (fun w hw ↦ (hdslope_eq w hw).symm) hz).symm
  have h1β_c : 1 - (β : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hβ1.symm)
  have h2β_c : 2 - (β : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (ne_of_lt hβ2).symm)
  have h22β_c : 2 - 2 * (β : ℂ) ≠ 0 := by
    exact_mod_cast (fun h0 : 2 - 2 * β = 0 ↦ hβ1 (by linarith))
  have hexp_alg : ((2 - β) / (2 - 2 * β) : ℝ) * mocanuExponent β f z -
      ((β / (1 - β) : ℝ) : ℂ) * L₀ z = holomorphicLogZero (deriv f) z := by
    dsimp only [mocanuExponent, L₀]
    push_cast
    field_simp [h1β_c, h2β_c, h22β_c]
    ring
  rw [hLg_eq_E]
  exact ⟨hexp_alg, by rw [hexp_alg, hL₁_exp z hz], by rw [hL₀_exp z hz, ← hf.eq_mul_dslope z]⟩

/-- **Radial integral identity in Lemma 3.1 (`\label{f-from-g}`, exponential form):** for `β < 1`
(so `β / (1 - β) > -1`), `g := mocanuStarlikeTransform β f`,
`L_g := holomorphicLogZero (dslope g 0)`, and `L₀ := holomorphicLogZero (dslope f 0)`,
$$\frac{1}{1 - \beta} \int_0^1 t^{\frac{\beta}{1 - \beta}}
  \exp\left(\frac{2 - \beta}{2 - 2\beta} L_g(t z)\right)\, dt =
  \exp\left(\frac{1}{1 - \beta} L_0(z)\right)$$
holds throughout `Metric.ball (0 : ℂ) 1`. -/
theorem mocanuStarlikeTransform_integral_exp_eq {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let g := mocanuStarlikeTransform β f
    let L_g := holomorphicLogZero (dslope g 0)
    let L₀ := holomorphicLogZero (dslope f 0)
    ((1 / (1 - β) : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((β / (1 - β) : ℝ) : ℂ) *
          Complex.exp (((2 - β) / (2 - 2 * β) : ℝ) * L_g ((t : ℂ) * z)) =
      Complex.exp (((1 / (1 - β) : ℝ) : ℂ) * L₀ z) := by
  intro g L_g L₀
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ
  have h1β_ne : 1 - β ≠ 0 := h1β_pos.ne'
  have h1β_c_ne : ((1 / (1 - β) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (one_div_ne_zero h1β_ne)
  obtain ⟨hL₀_diff, hL₀0, hL₀d, hL₀_exp⟩ :=
    holomorphicLogZero_spec hf.differentiableOn_dslope hf.dslope_zero hd0
  have htz_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hmul_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc 0 1) :=
    (continuous_ofReal.mul continuous_const).continuousOn
  let Φ : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ ((1 / (1 - β) : ℝ) : ℂ) * Complex.exp (((1 / (1 - β) : ℝ) : ℂ) * L₀ ((t : ℂ) * z))
  let Φ' : ℝ → ℂ := fun t ↦
    ((1 / (1 - β) : ℝ) : ℂ) * ((t : ℂ) ^ ((β / (1 - β) : ℝ) : ℂ) *
      Complex.exp (((2 - β) / (2 - 2 * β) : ℝ) * L_g ((t : ℂ) * z)))
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (continuous_ofReal_cpow_const (one_div_pos.mpr h1β_pos)).continuousOn.mul
      ((continuousOn_const.mul (hL₀_diff.continuousOn.comp hmul_cont htz_mem)).cexp)
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
    have htz := htz_mem t (Ioo_subset_Icc_self ht)
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hd_pow := hasDerivAt_ofReal_cpow_const ht.1.ne' h1β_c_ne
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    have hd_L₀ : HasDerivAt (fun s : ℝ ↦ L₀ ((s : ℂ) * z))
        (z * (deriv (dslope f 0) ((t : ℂ) * z) / dslope f 0 ((t : ℂ) * z))) t :=
      ((hL₀d _ htz).scomp t hd_lin).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hd_exp := (hd_L₀.const_mul ((1 / (1 - β) : ℝ) : ℂ)).cexp
    refine (hd_pow.fun_mul hd_exp).congr_deriv ?_
    have h1β_c : 1 - (β : ℂ) ≠ 0 := by exact_mod_cast h1β_ne
    have hpow_sub : ((1 / (1 - β) : ℝ) : ℂ) - 1 = ((β / (1 - β) : ℝ) : ℂ) := by
      push_cast; field_simp [h1β_c]; ring
    have hexp_split : Complex.exp (((1 / (1 - β) : ℝ) : ℂ) * L₀ ((t : ℂ) * z)) =
        dslope f 0 ((t : ℂ) * z) *
          Complex.exp (((β / (1 - β) : ℝ) : ℂ) * L₀ ((t : ℂ) * z)) := by
      rw [← hL₀_exp _ htz, ← Complex.exp_add]; dsimp only [L₀]; congr 1
      push_cast; field_simp [h1β_c]; ring
    have h_inv :=
      (mocanuStarlikeTransform_deriv_inversion (by linarith) (ne_of_lt hβ) hf hd0 hd1 htz).2.1
    have h_df_dslope : deriv f ((t : ℂ) * z) =
        dslope f 0 ((t : ℂ) * z) + ((t : ℂ) * z) * deriv (dslope f 0) ((t : ℂ) * z) := by
      have hmul : f = fun w ↦ w * dslope f 0 w := funext hf.eq_mul_dslope
      nth_rw 1 [hmul]
      exact (((hasDerivAt_id' ((t : ℂ) * z)).fun_mul
        (hf.differentiableOn_dslope.differentiableAt
          (isOpen_ball.mem_nhds htz)).hasDerivAt).congr_deriv (by ring)).deriv
    have h_ker_eq : Complex.exp (((2 - β) / (2 - 2 * β) : ℝ) * L_g ((t : ℂ) * z)) =
        Complex.exp (((β / (1 - β) : ℝ) : ℂ) * L₀ ((t : ℂ) * z)) * deriv f ((t : ℂ) * z) := by
      rw [h_inv, ← Complex.exp_add]; congr 1; ring
    have h_t_pow : (t : ℂ) ^ ((1 / (1 - β) : ℝ) : ℂ) =
        (t : ℂ) ^ ((β / (1 - β) : ℝ) : ℂ) * (t : ℂ) := by
      rw [← hpow_sub, cpow_sub _ _ ht_ne, cpow_one, div_mul_cancel₀ _ ht_ne]
    dsimp only [Φ']
    rw [hpow_sub, h_ker_eq, hexp_split, h_df_dslope, h_t_pow]
    have hd0_ne := hd0 _ htz
    field_simp [hd0_ne, h1β_c]
  have h_int_Φ' : IntervalIntegrable Φ' volume 0 1 := by
    obtain ⟨hLg_diff, _, _, _⟩ :=
      holomorphicLogZero_spec
        (mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1).1.differentiableOn_dslope
        (mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1).1.dslope_zero
        (mocanuStarlikeTransform_isNormalizedAnalytic hf hd0 hd1).2.2
    have h_cpow_int : IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ ((β / (1 - β) : ℝ) : ℂ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by
        rw [ofReal_re]; exact (lt_div_iff₀ h1β_pos).mpr (by linarith))
    have h_exp_cont : ContinuousOn
        (fun t : ℝ ↦ Complex.exp (((2 - β) / (2 - 2 * β) : ℝ) * L_g ((t : ℂ) * z)))
        [[0, 1]] := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul (hLg_diff.continuousOn.comp hmul_cont htz_mem)).cexp
    exact (h_cpow_int.mul_continuousOn h_exp_cont).const_mul _
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv h_int_Φ'
  dsimp only [Φ'] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  have hΦ0 : Φ 0 = 0 := by
    have h1β_c : 1 - (β : ℂ) ≠ 0 := by exact_mod_cast h1β_ne
    simp [Φ, h1β_c]
  have hΦ1 : Φ 1 = Complex.exp (((1 / (1 - β) : ℝ) : ℂ) * L₀ z) := by simp [Φ]
  rw [hΦ1, hΦ0, sub_zero] at hftc
  exact hftc

/-- **Lemma 3.1 (explicit radial integral inversion formula, eq. (3.2)):**
for `β < 1` and any `z ∈ Metric.ball (0 : ℂ) 1` where `(1 / (1 - β)) * (L₀ z).im` lies in the
principal-argument strip `(-π, π]`,
$$f(z) = z \exp\left((1 - \beta) \log\left(\frac{1}{1 - \beta} \int_0^1
  t^{\frac{\beta}{1 - \beta}} \exp\left(\frac{2 - \beta}{2 - 2\beta} L_g(t z)\right)\, dt
  \right)\right).$$ -/
theorem mocanuStarlikeTransform_integral_inversion {β : ℝ} (hβ : β < 1) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hstrip : -Real.pi < (((1 / (1 - β) : ℝ) : ℂ) * holomorphicLogZero (dslope f 0) z).im ∧
      (((1 / (1 - β) : ℝ) : ℂ) * holomorphicLogZero (dslope f 0) z).im ≤ Real.pi) :
    let g := mocanuStarlikeTransform β f
    let L_g := holomorphicLogZero (dslope g 0)
    f z = z * Complex.exp ((1 - β : ℝ) * Complex.log
      (((1 / (1 - β) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((β / (1 - β) : ℝ) : ℂ) *
          Complex.exp (((2 - β) / (2 - 2 * β) : ℝ) * L_g ((t : ℂ) * z)))) := by
  intro g L_g
  have h1β_ne : 1 - β ≠ 0 := (sub_pos.mpr hβ).ne'
  obtain ⟨_, _, _, hL₀_exp⟩ :=
    holomorphicLogZero_spec hf.differentiableOn_dslope hf.dslope_zero hd0
  rw [mocanuStarlikeTransform_integral_exp_eq hβ hf hd0 hd1 hz,
    Complex.log_exp hstrip.1 hstrip.2]
  have hmul_cancel : ((1 - β : ℝ) : ℂ) *
      (((1 / (1 - β) : ℝ) : ℂ) * holomorphicLogZero (dslope f 0) z) =
      holomorphicLogZero (dslope f 0) z := by
    have h1β_c : 1 - (β : ℂ) ≠ 0 := by exact_mod_cast h1β_ne
    push_cast; field_simp [h1β_c]
  rw [hmul_cancel, hL₀_exp z hz, ← hf.eq_mul_dslope z]

end MocanuStarlikeTransform

/-! ### 3. Lemma 3.2 and Remark 3.1: Order-$1/2$ starlikeness and univalence -/

section LemmaThreeTwoAndRemark

/-- Pole-asymptotic nonvanishing criterion: for `β < 1` with `β ≠ 0`, if
`f ∈ IsNormalizedAnalytic` has nowhere-vanishing derivative on `Metric.ball 0 1` and satisfies
`β / 2 < (filtrationDiffOp 0 β f z).re` wherever `z ≠ 0` and `f z ≠ 0`, then `dslope f 0 z ≠ 0`
throughout `Metric.ball 0 1`. -/
theorem dslope_ne_zero_of_re_filtrationDiffOp_zero_left_gt {β : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      β / 2 < (filtrationDiffOp 0 β f z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
  have _ := hβ
  intro z₁ hz₁ hdslope_z₁
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    subst h0; rw [hf.dslope_zero] at hdslope_z₁; exact one_ne_zero hdslope_z₁
  have heq_d : deriv f z₁ = dslope f 0 z₁ + z₁ * deriv (dslope f 0) z₁ := by
    have hmul : f = fun w ↦ w * dslope f 0 w := funext hf.eq_mul_dslope
    nth_rw 1 [hmul]
    exact (((hasDerivAt_id' z₁).fun_mul
      (hf.differentiableOn_dslope.differentiableAt
        (isOpen_ball.mem_nhds hz₁)).hasDerivAt).congr_deriv
      (by ring)).deriv
  rw [hdslope_z₁, zero_add] at heq_d
  have hdu_ne : deriv (dslope f 0) z₁ ≠ 0 := fun h0 ↦ hd1 z₁ hz₁ (by rw [heq_d, h0, mul_zero])
  let v : ℂ → ℂ := dslope (dslope f 0) z₁
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds hz₁)).mpr
      hf.differentiableOn_dslope
  have hvz₁ : v z₁ ≠ 0 := by dsimp [v]; rwa [dslope_same]
  let R : ℂ → ℂ := fun w ↦ (β : ℂ) * (1 + w * deriv v w / v w) +
    ((1 - β : ℝ) : ℂ) * (1 + w * deriv (deriv f) w / deriv f w)
  have hv_open : IsOpen (Metric.ball (0 : ℂ) 1 \ {w | v w = 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hw_ne : v w ≠ 0 := hw.2
    have hcont_v : ContinuousAt v w :=
      (hv_diff.differentiableAt (isOpen_ball.mem_nhds hw.1)).continuousAt
    filter_upwards [isOpen_ball.mem_nhds hw.1, hcont_v.eventually_ne hw_ne] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 1 \ {w | v w = 0}) := by
    have hv_on : DifferentiableOn ℂ v (Metric.ball 0 1 \ {w | v w = 0}) :=
      hv_diff.mono Set.sdiff_subset
    have hdf_on : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1 \ {w | v w = 0}) :=
      (hf.differentiableOn.deriv isOpen_ball).mono Set.sdiff_subset
    exact ((((differentiableOn_const 1).add
      ((differentiableOn_id.mul (hv_on.deriv hv_open)).div
        hv_on fun _ hw ↦ hw.2))).const_mul (β : ℂ)).add
      (((differentiableOn_const 1).add ((differentiableOn_id.mul (hdf_on.deriv hv_open)).div
        hdf_on fun w hw ↦ hd1 w hw.1)).const_mul _)
  have hz₁_in : z₁ ∈ Metric.ball (0 : ℂ) 1 \ {w | v w = 0} := ⟨hz₁, hvz₁⟩
  have hR_cont : ContinuousAt R z₁ :=
    (hR_diff.differentiableAt (hv_open.mem_nhds hz₁_in)).continuousAt
  have hcont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * z₁) 1 :=
    (continuous_ofReal.mul continuous_const).continuousAt
  have hR_t_cont : ContinuousAt (fun t : ℝ ↦ (R ((t : ℂ) * z₁)).re) 1 := by
    have hc1 : ContinuousAt (fun w : ℂ ↦ (R w).re) (((1 : ℝ) : ℂ) * z₁) := by
      rw [ofReal_one, one_mul]
      exact Complex.continuous_re.continuousAt.comp hR_cont
    exact ContinuousAt.comp (g := fun w : ℂ ↦ (R w).re) hc1 hcont
  let M : ℝ := |(R z₁).re| + 1
  have hev_M : ∀ᶠ t : ℝ in 𝓝 1, |(R ((t : ℂ) * z₁)).re| ≤ M := by
    filter_upwards [hR_t_cont.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
    rw [Real.dist_eq, ofReal_one, one_mul] at ht
    have htri := abs_sub_abs_le_abs_sub (R ((t : ℂ) * z₁)).re (R z₁).re
    linarith
  have hev_t : ∀ᶠ t : ℝ in 𝓝[≠] 1,
      (t : ℂ) * z₁ ∈ Metric.ball (0 : ℂ) 1 ∧ (t : ℂ) * z₁ ≠ 0 ∧
        f ((t : ℂ) * z₁) ≠ 0 ∧ v ((t : ℂ) * z₁) ≠ 0 := by
    have hev1 : ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ) * z₁ ∈ Metric.ball (0 : ℂ) 1 :=
      hcont.eventually (isOpen_ball.mem_nhds (by simpa using hz₁))
    have hv_t_cont : ContinuousAt (fun t : ℝ ↦ v ((t : ℂ) * z₁)) 1 := by
      have hc1 : ContinuousAt v (((1 : ℝ) : ℂ) * z₁) := by
        rw [ofReal_one, one_mul]
        exact (hv_diff.differentiableAt (isOpen_ball.mem_nhds hz₁)).continuousAt
      exact ContinuousAt.comp (g := v) hc1 hcont
    have hev2 : ∀ᶠ t : ℝ in 𝓝 1, v ((t : ℂ) * z₁) ≠ 0 :=
      hv_t_cont.eventually_ne (by simpa [v] using hvz₁)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hev1, hev2, isOpen_ne.mem_nhds (one_ne_zero' ℝ)] with t ht1 ht2 ht0 ht_ne1
    have htz0 : (t : ℂ) * z₁ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht0) hz₁_ne
    have hsub0 : (t : ℂ) * z₁ - z₁ ≠ 0 := by
      rw [show (t : ℂ) * z₁ - z₁ = (((t - 1 : ℝ) : ℂ)) * z₁ by push_cast; ring]
      exact mul_ne_zero (ofReal_ne_zero.mpr (sub_ne_zero.mpr ht_ne1)) hz₁_ne
    have hu_eq : dslope f 0 ((t : ℂ) * z₁) = ((t : ℂ) * z₁ - z₁) * v ((t : ℂ) * z₁) := by
      have hs := sub_smul_dslope (dslope f 0) z₁ ((t : ℂ) * z₁)
      rw [smul_eq_mul, hdslope_z₁, sub_zero] at hs; exact hs.symm
    refine ⟨ht1, htz0, ?_, ht2⟩
    rw [hf.eq_mul_dslope, hu_eq]
    exact mul_ne_zero htz0 (mul_ne_zero hsub0 ht2)
  have hformula : ∀ t : ℝ, (t : ℂ) * z₁ ∈ Metric.ball (0 : ℂ) 1 → t ≠ 1 →
      v ((t : ℂ) * z₁) ≠ 0 →
      (filtrationDiffOp 0 β f ((t : ℂ) * z₁)).re =
        β * (t / (t - 1)) + (R ((t : ℂ) * z₁)).re := fun t ht_ball ht1 hvt ↦ by
    set w : ℂ := (t : ℂ) * z₁
    have hw_sub : w - z₁ = (((t - 1 : ℝ) : ℂ)) * z₁ := by dsimp [w]; push_cast; ring
    have hw_sub_ne : w - z₁ ≠ 0 := by
      rw [hw_sub]; exact mul_ne_zero (ofReal_ne_zero.mpr (sub_ne_zero.mpr ht1)) hz₁_ne
    have hu_eq_on : Set.EqOn (dslope f 0) (fun x ↦ (x - z₁) * v x) (Metric.ball 0 1) :=
      fun x _ ↦ by
        have hs := sub_smul_dslope (dslope f 0) z₁ x
        rw [smul_eq_mul, hdslope_z₁, sub_zero] at hs; exact hs.symm
    have hdu_w : deriv (dslope f 0) w = v w + (w - z₁) * deriv v w := by
      rw [(hu_eq_on.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht_ball)).deriv_eq]
      exact ((((hasDerivAt_id' w).sub_const z₁).fun_mul
        (hv_diff.differentiableAt (isOpen_ball.mem_nhds ht_ball)).hasDerivAt).congr_deriv
        (by ring)).deriv
    have hlog_w : logDerivNormalized f w = w / (w - z₁) + (1 + w * deriv v w / v w) := by
      rw [logDerivNormalized_def, hu_eq_on ht_ball, hdu_w]
      field_simp [hw_sub_ne, hvt]; ring
    have hw_div_sub : w / (w - z₁) = ((t / (t - 1) : ℝ) : ℂ) := by
      rw [hw_sub]; dsimp [w]; push_cast
      rw [mul_div_mul_right _ _ hz₁_ne]
    have h_op : filtrationDiffOp 0 β f w =
        ((β * (t / (t - 1)) : ℝ) : ℂ) + R w := by
      rw [filtrationDiffOp_zero_left, hlog_w, hw_div_sub]
      dsimp only [R]; push_cast; ring
    rw [h_op, add_re, ofReal_re]
  rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
  · have h_tend : Tendsto (fun t : ℝ ↦ β * (t / (t - 1))) (𝓝[>] 1) atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 1) (𝓝[>] 0) := by
        have := (tendsto_id.sub (tendsto_const_nhds (x := (1 : ℝ)))).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1)
        rw [sub_self] at this
        exact tendsto_nhdsWithin_iff.mpr ⟨this, eventually_nhdsWithin_of_forall fun t ht ↦
          sub_pos.mpr ht⟩
      have hinv : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹) (𝓝[>] 1) atTop :=
        tendsto_inv_nhdsGT_zero.comp h1
      have hquot : Tendsto (fun t : ℝ ↦ t / (t - 1)) (𝓝[>] 1) atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop zero_lt_one
          (tendsto_id.mono_left nhdsWithin_le_nhds) hinv
      exact Filter.Tendsto.const_mul_atTop_of_neg hβ_neg hquot
    have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] 1,
        β / 2 < (filtrationDiffOp 0 β f ((t : ℂ) * z₁)).re := by
      filter_upwards [nhdsWithin_mono (1 : ℝ) (s := Ioi 1) (t := {1}ᶜ) (fun _ ht ↦ ne_of_gt ht)
        hev_t, self_mem_nhdsWithin] with t ⟨ht_ball, ht0, hft, hvt⟩ ht_gt1
      exact hre _ ht_ball ht0 hft
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 1,
        (filtrationDiffOp 0 β f ((t : ℂ) * z₁)).re ≤ β / 2 := by
      filter_upwards [nhdsWithin_mono (1 : ℝ) (s := Ioi 1) (t := {1}ᶜ) (fun _ ht ↦ ne_of_gt ht)
        hev_t, nhdsWithin_le_nhds hev_M, self_mem_nhdsWithin,
        h_tend.eventually (Filter.eventually_le_atBot (β / 2 - M))]
        with t ⟨ht_ball, _, _, hvt⟩ hM_t ht_gt1 h_small
      rw [hformula t ht_ball (ne_of_gt ht_gt1) hvt]
      linarith [(abs_le.mp hM_t).2]
    obtain ⟨t, h1, h2⟩ := (hev_gt.and hev_lt).exists
    exact not_lt_of_ge h2 h1
  · have h_tend : Tendsto (fun t : ℝ ↦ β * (t / (t - 1))) (𝓝[<] 1) atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[<] 1) (𝓝[<] 0) := by
        have := (tendsto_id.sub (tendsto_const_nhds (x := (1 : ℝ)))).mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
        rw [sub_self] at this
        exact tendsto_nhdsWithin_iff.mpr ⟨this, eventually_nhdsWithin_of_forall fun t ht ↦
          sub_neg.mpr ht⟩
      have hinv : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹) (𝓝[<] 1) atBot :=
        tendsto_inv_nhdsLT_zero.comp h1
      have hquot : Tendsto (fun t : ℝ ↦ t / (t - 1)) (𝓝[<] 1) atBot := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atBot zero_lt_one
          (tendsto_id.mono_left nhdsWithin_le_nhds) hinv
      exact Filter.Tendsto.const_mul_atBot hβ_pos hquot
    have hev_gt : ∀ᶠ t : ℝ in 𝓝[<] 1,
        β / 2 < (filtrationDiffOp 0 β f ((t : ℂ) * z₁)).re := by
      filter_upwards [nhdsWithin_mono (1 : ℝ) (s := Iio 1) (t := {1}ᶜ) (fun _ ht ↦ ne_of_lt ht)
        hev_t, self_mem_nhdsWithin] with t ⟨ht_ball, ht0, hft, hvt⟩ ht_lt1
      exact hre _ ht_ball ht0 hft
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[<] 1,
        (filtrationDiffOp 0 β f ((t : ℂ) * z₁)).re ≤ β / 2 := by
      filter_upwards [nhdsWithin_mono (1 : ℝ) (s := Iio 1) (t := {1}ᶜ) (fun _ ht ↦ ne_of_lt ht)
        hev_t, nhdsWithin_le_nhds hev_M, self_mem_nhdsWithin,
        h_tend.eventually (Filter.eventually_le_atBot (β / 2 - M))]
        with t ⟨ht_ball, _, _, hvt⟩ hM_t ht_lt1 h_small
      rw [hformula t ht_ball (ne_of_lt ht_lt1) hvt]
      linarith [(abs_le.mp hM_t).2]
    obtain ⟨t, h1, h2⟩ := (hev_gt.and hev_lt).exists
    exact not_lt_of_ge h2 h1

private lemma one_add_mul_deriv2_div_eq_logDerivNormalized_add {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv f) z / deriv f z =
      logDerivNormalized f z + z * deriv (logDerivNormalized f) z / logDerivNormalized f z := by
  let d : ℂ → ℂ := dslope f 0
  let L : ℂ → ℂ := logDerivNormalized f
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hf.differentiableOn hd
  have hdf_eq : Set.EqOn (deriv f) (fun w ↦ d w * L w) (Metric.ball 0 1) := fun w hw ↦ by
    have hmul : f = fun u ↦ u * d u := funext hf.eq_mul_dslope
    have hd1 : deriv f w = d w + w * deriv d w := by
      rw [hmul]
      exact (((hasDerivAt_id' w).fun_mul
        (hd_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_deriv
        (by ring)).deriv
    rw [hd1]; dsimp only [d, L]; rw [logDerivNormalized_def]; field_simp [hd w hw]
  have hLz_ne : L z ≠ 0 := fun hL0 ↦ hdf z hz (by rw [hdf_eq hz]; dsimp only; rw [hL0, mul_zero])
  have hd_at := (hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hL_at := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd2f : deriv (deriv f) z = deriv d z * L z + d z * deriv L z :=
    (hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq.trans
      (hd_at.fun_mul hL_at).deriv
  rw [hd2f, hdf_eq hz]; dsimp only [d]
  have hdz := hd z hz
  have hL_def : z * deriv d z / d z = L z - 1 := by
    dsimp only [d, L]; rw [logDerivNormalized_def]; ring
  have h1 : 1 + z * (deriv d z * L z + d z * deriv L z) / (d z * L z) =
      (1 + z * deriv d z / d z) + z * deriv L z / L z := by
    dsimp only [d]; field_simp [hdz, hLz_ne]; ring
  rw [h1, hL_def]; ring

/-- **Lemma 3.2 (`\label{lemm-star}`, `main.tex` lines 547–581):**
for every $\beta \le 1$, every function $f \in M_{0, \beta}$ is starlike of order $1/2$. -/
theorem IsInFiltrationClass.isStarlikeOfOrder_half_of_zero_left {β : ℝ} (hβ : β ≤ 1)
    {f : ℂ → ℂ} (hf : IsInFiltrationClass 0 β f) : IsStarlikeOfOrder (1 / 2) f := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_lt
  · exact isInFiltrationClass_zero_one_iff.mp hf
  · rcases eq_or_ne β 0 with rfl | hβ_ne
    · exact IsConvexAnalytic.isStarlikeOfOrder_half (isInFiltrationClass_zero_zero_iff.mp hf)
    · have hfA := hf.isNormalizedAnalytic
      have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
      have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
        fun z hz ↦ hf.dslope_ne_zero hβ_ne hz
      have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
        fun z hz ↦ hf.deriv_ne_zero (by linarith : 1 - (0 : ℝ) - β ≠ 0) hz
      let L : ℂ → ℂ := logDerivNormalized f
      have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
        differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
          hfA.differentiableOn hd_ne
      let p : ℂ → ℂ := fun w ↦ 2 * L w - 1
      have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
        (hL_diff.const_mul 2).sub (differentiableOn_const 1)
      have hp0 : p 0 = 1 := by simp [p, L, logDerivNormalized_zero]; norm_num
      have hp_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (p w).re := by
        refine re_pos_of_millerMocanu_firstOrder hp_diff hp0 (Ω := {w : ℂ | 0 < w.re})
          (ψ := fun u v _ ↦ (1 / 2 : ℂ) * u + (((1 - β) / 2 : ℝ) : ℂ) +
            ((1 - β : ℝ) : ℂ) * (v / (u + 1))) ?_ ?_
        · intro ρ σ hσ _ _ hmem
          have hden_ne : (ρ : ℂ) * I + 1 ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp at this
          have h1ρ_pos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
          have h1ρ_ne : ((1 + ρ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1ρ_pos.ne'
          have hdiv : (σ : ℂ) / ((ρ : ℂ) * I + 1) =
              ((σ / (1 + ρ ^ 2) : ℝ) : ℂ) * (1 - (ρ : ℂ) * I) := by
            rw [div_eq_iff hden_ne, ofReal_div]
            apply mul_left_cancel₀ h1ρ_ne
            calc ((1 + ρ ^ 2 : ℝ) : ℂ) * (σ : ℂ)
                = (σ : ℂ) * ((1 - (ρ : ℂ) * I) * ((ρ : ℂ) * I + 1)) := by
                    push_cast; linear_combination (σ : ℂ) * (ρ : ℂ) ^ 2 * I_sq
              _ = ((1 + ρ ^ 2 : ℝ) : ℂ) * ((σ : ℂ) / ((1 + ρ ^ 2 : ℝ) : ℂ) *
                    (1 - (ρ : ℂ) * I) * ((ρ : ℂ) * I + 1)) := by field_simp [h1ρ_ne]
          simp only [Set.mem_ofPred_eq, hdiv, add_re, mul_re, div_ofNat_re, one_re, div_ofNat_im,
            one_im, zero_div, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, zero_mul, mul_zero,
            sub_zero, mul_one, zero_add] at hmem
          have hle : σ / (1 + ρ ^ 2) ≤ -(1 / 2) := (div_le_iff₀ h1ρ_pos).mpr (by linarith)
          nlinarith
        · intro w hw
          have hL_at := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
          have hdp : deriv p w = 2 * deriv L w := ((hL_at.const_mul 2).sub_const 1).deriv
          have hp1 : p w + 1 = 2 * L w := by dsimp only [p]; ring
          have hLw : L w ≠ 0 := fun hL0 ↦ hdf_ne w hw (by
            have hmul : f = fun u ↦ u * dslope f 0 u := funext hfA.eq_mul_dslope
            have hd1 : deriv f w = dslope f 0 w + w * deriv (dslope f 0) w := by
              nth_rw 1 [hmul]
              exact (((hasDerivAt_id' w).fun_mul (hfA.differentiableOn_dslope.differentiableAt
                (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_deriv (by ring)).deriv
            have hL0' : 1 + w * deriv (dslope f 0) w / dslope f 0 w = 0 := hL0
            have hdz := hd_ne w hw
            field_simp [hdz] at hL0'; rw [hd1]; linear_combination hL0')
          have hψ_eq : (1 / 2 : ℂ) * p w + (((1 - β) / 2 : ℝ) : ℂ) +
              ((1 - β : ℝ) : ℂ) * (w * deriv p w / (p w + 1)) =
              filtrationDiffOp 0 β f w - ((0 + β) / 2 : ℝ) := by
            rw [hp1, hdp, filtrationDiffOp_zero_left,
              one_add_mul_deriv2_div_eq_logDerivNormalized_add hfA hd_ne hdf_ne hw]
            have hq : w * (2 * deriv L w) / (2 * L w) = w * deriv L w / L w := by field_simp [hLw]
            rw [hq]; dsimp only [L, p]; push_cast; ring
          simp only [Set.mem_ofPred_eq, hψ_eq, sub_re, ofReal_re]
          linarith [hf.re_filtrationDiffOp_gt hw]
      rw [isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
      refine ⟨hfA, hd_ne, fun z hz ↦ ?_⟩
      have hpz := hp_pos z hz
      simp only [p, L, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hpz
      linarith

/-- **Remark 3.1 (`main.tex` line 583, starlikeness):**
for $0 \le \beta < 2$, every function $f \in M_{0, \beta}$ is starlike (`IsStarlikeAnalytic f`). -/
theorem IsInFiltrationClass.isStarlikeAnalytic_of_zero_left {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2)
    {f : ℂ → ℂ} (hf : IsInFiltrationClass 0 β f) : IsStarlikeAnalytic f := by
  rcases eq_or_ne β 1 with rfl | hβ1
  · exact IsStarlikeOfOrder.isStarlikeAnalytic_of_nonneg (by norm_num)
      (isInFiltrationClass_zero_one_iff.mp hf)
  · have hfA := hf.isNormalizedAnalytic
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
      · exact (IsConvexAnalytic.isStarlikeOfOrder_half
          (isInFiltrationClass_zero_zero_iff.mp hf)).2.1
      · exact fun z hz ↦ hf.dslope_ne_zero hβ_pos.ne' hz
    have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
      fun z hz ↦ hf.deriv_ne_zero (fun h0 : 1 - (0 : ℝ) - β = 0 ↦ hβ1 (by linarith)) hz
    let L : ℂ → ℂ := logDerivNormalized f
    have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
      differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hfA.differentiableOn hd_ne
    have hL_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (L w).re := by
      refine re_pos_of_millerMocanu_firstOrder hL_diff (logDerivNormalized_zero f)
        (Ω := {w : ℂ | (0 + β) / 2 < w.re})
        (ψ := fun u v _ ↦ u + ((1 - β : ℝ) : ℂ) * (v / u)) ?_ ?_
      · intro ρ σ hσ _ _ hmem
        by_cases hρ0 : ρ = 0
        · simp only [hρ0, ofReal_zero, zero_mul, div_zero, mul_zero, add_zero, zero_re,
            Set.mem_ofPred_eq] at hmem
          linarith
        · have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ0
          have hdiv : (σ : ℂ) / ((ρ : ℂ) * I) = ((-(σ / ρ) : ℝ) : ℂ) * I := by
            rw [div_eq_iff (mul_ne_zero hρc I_ne_zero)]
            push_cast; field_simp [hρc]; linear_combination (σ : ℂ) * I_sq
          simp only [Set.mem_ofPred_eq, hdiv, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
            mul_zero, mul_one, sub_self, zero_add] at hmem
          linarith
      · intro w hw
        have hrel : w * deriv L w / L w =
            (1 + w * deriv (deriv f) w / deriv f w) - L w := by
          rw [one_add_mul_deriv2_div_eq_logDerivNormalized_add hfA hd_ne hdf_ne hw]; ring
        have hψ_eq : L w + ((1 - β : ℝ) : ℂ) * (w * deriv L w / L w) =
            filtrationDiffOp 0 β f w := by
          rw [hrel, filtrationDiffOp_zero_left]; dsimp only [L]; push_cast; ring
        simp only [Set.mem_ofPred_eq, hψ_eq]
        exact hf.re_filtrationDiffOp_gt hw
    rw [isStarlikeAnalytic_iff, isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
    exact ⟨hfA, hd_ne, hL_pos⟩

/-- **Remark 3.1 (`main.tex` line 583, univalence):**
for $0 \le \beta < 2$, every function $f \in M_{0, \beta}$ is univalent (`Complex.IsSchlicht`). -/
theorem IsInFiltrationClass.isSchlicht_of_zero_left {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2)
    {f : ℂ → ℂ} (hf : IsInFiltrationClass 0 β f) : IsSchlicht f :=
  (hf.isStarlikeAnalytic_of_zero_left hβ0 hβ2).isSchlicht

end LemmaThreeTwoAndRemark

/-! ### 4. Theorem 3.1: Monotonicity of $M_{0, \beta}$ for $\beta \le 1$ -/

section TheoremThreeOne

/-- **Theorem 3.1 (`\label{thm-filtr-beta}`, `main.tex` lines 585–652):**
for $\beta < \beta_1 \le 1$, we have $M_{0, \beta} \subseteq M_{0, \beta_1}$. -/
theorem filtrationClass_zero_left_mono {β β₁ : ℝ} (hβ : β < β₁) (hβ₁ : β₁ ≤ 1) :
    filtrationClass 0 β ⊆ filtrationClass 0 β₁ := by
  intro f hf
  rw [mem_filtrationClass_iff] at hf ⊢
  have hfS := hf.isStarlikeOfOrder_half_of_zero_left (by linarith)
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_lt
  · exact isInFiltrationClass_zero_one_iff.mpr hfS
  · have hfA := hf.isNormalizedAnalytic
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := hfS.2.1
    have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
      fun z hz ↦ hf.deriv_ne_zero (by linarith : 1 - (0 : ℝ) - β ≠ 0) hz
    let G : ℂ → ℂ := filtrationDiffOp 0 β f
    let G₁ : ℂ → ℂ := filtrationDiffOp 0 β₁ f
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := hf.differentiableOn_filtrationDiffOp
    have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1) :=
      differentiableOn_filtrationDiffOp hfA (fun _ ↦ hd_ne) (fun _ ↦ hdf_ne)
    have hG0 : G 0 = 1 := filtrationDiffOp_zero 0 β hfA
    have hG₁0 : G₁ 0 = 1 := filtrationDiffOp_zero 0 β₁ hfA
    have hG_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, β / 2 < (G z).re := fun z hz ↦ by
      dsimp only [G]; simpa using hf.re_filtrationDiffOp_gt hz
    let ω : ℂ → ℂ := fun z ↦ (G z - 1) / (G z + 1 - (β : ℂ))
    have hω_schwarz : IsSchwarzMap ω := by
      have hcay := (re_gt_iff_isSchwarzMap_cayley_of_im_zero hG_diff
        (by rw [hG0, one_re]; linarith) (by rw [hG0, one_im])).mp hG_re
      refine hcay.congr fun z _ ↦ ?_
      dsimp only [ω]; rw [hG0]; congr 1; push_cast; ring
    rw [isInFiltrationClass_iff]
    refine ⟨hfA, fun _ ↦ hd_ne, fun _ ↦ hdf_ne, fun z hz ↦ ?_⟩
    rw [zero_add]
    by_contra hnot
    push Not at hnot
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let K : Set ℂ := {w ∈ closedBall (0 : ℂ) ‖z‖ | (G₁ w).re ≤ β₁ / 2}
    have hK_cont : ContinuousOn (fun w ↦ (G₁ w).re) (closedBall 0 ‖z‖) :=
      continuous_re.comp_continuousOn (hG₁_diff.mono (closedBall_subset_ball hz_lt)).continuousOn
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖z‖).of_isClosed_subset
      (hK_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hw ↦ hw.1
    obtain ⟨z₀, hz₀_K, hz₀_min⟩ := hK_compact.exists_isMinOn
      ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hnot⟩ continuous_norm.continuousOn
    set r₀ : ℝ := ‖z₀‖
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      have h := hz₀_K.2; rw [h0, hG₁0, one_re] at h; linarith
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀_ne
    have hr₀_lt : r₀ < 1 := (mem_closedBall_zero_iff.mp hz₀_K.1).trans_lt hz_lt
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr₀_lt
    have hG₁_gt_ball : ∀ w ∈ ball (0 : ℂ) r₀, β₁ / 2 < (G₁ w).re := fun w hw ↦ by
      by_contra hle; push Not at hle
      have hw_lt : ‖w‖ < r₀ := mem_ball_zero_iff.mp hw
      linarith [show r₀ ≤ ‖w‖ from hz₀_min
        ⟨mem_closedBall_zero_iff.mpr (hw_lt.le.trans (mem_closedBall_zero_iff.mp hz₀_K.1)), hle⟩]
    have hG₁_ge_cb : ∀ w ∈ closedBall (0 : ℂ) r₀, β₁ / 2 ≤ (G₁ w).re := fun w hw ↦ by
      have hcont : ContinuousOn (fun u ↦ (G₁ u).re) (closedBall 0 r₀) :=
        continuous_re.comp_continuousOn (hG₁_diff.mono (closedBall_subset_ball hr₀_lt)).continuousOn
      obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
        ((closure_ball (0 : ℂ) hr₀_pos.ne').symm ▸ hw)
      exact ge_of_tendsto
        ((hcont w hw).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun n ↦ ball_subset_closedBall (hu_mem n))))
        (Eventually.of_forall fun n ↦ (hG₁_gt_ball (u n) (hu_mem n)).le)
    have hz₀_re : (G₁ z₀).re = β₁ / 2 :=
      le_antisymm hz₀_K.2 (hG₁_ge_cb z₀ (mem_closedBall_zero_iff.mpr le_rfl))
    let ω₁ : ℂ → ℂ := fun w ↦ (G₁ w - 1) / (G₁ w + 1 - (β₁ : ℂ))
    have hden_ne : G z₀ + 1 - (β : ℂ) ≠ 0 := fun h0 ↦ by
      have hr := congrArg re h0
      simp only [add_re, sub_re, one_re, ofReal_re, zero_re] at hr
      linarith [hG_re z₀ hz₀_ball]
    have hden₁_ne : G₁ z₀ + 1 - (β₁ : ℂ) ≠ 0 := fun h0 ↦ by
      have hr := congrArg re h0
      simp only [add_re, sub_re, one_re, ofReal_re, zero_re] at hr
      linarith
    have h1_sub_ω : 1 - ω z₀ = ((2 - β : ℝ) : ℂ) / (G z₀ + 1 - (β : ℂ)) := by
      dsimp only [ω]; field_simp [hden_ne]; push_cast; ring
    have h1_sub_ω₁ : 1 - ω₁ z₀ = ((2 - β₁ : ℝ) : ℂ) / (G₁ z₀ + 1 - (β₁ : ℂ)) := by
      dsimp only [ω₁]; field_simp [hden₁_ne]; push_cast; ring
    have h2β_c : 2 - (β : ℂ) ≠ 0 := by exact_mod_cast (show 2 - β ≠ 0 by linarith)
    have h2β₁_c : 2 - (β₁ : ℂ) ≠ 0 := by exact_mod_cast (show 2 - β₁ ≠ 0 by linarith)
    have h1β_c : 1 - (β : ℂ) ≠ 0 := by exact_mod_cast (show 1 - β ≠ 0 by linarith)
    have h1β₁_c : 1 - (β₁ : ℂ) ≠ 0 := by exact_mod_cast (show 1 - β₁ ≠ 0 by linarith)
    have h_inv_ω : (1 - ω z₀)⁻¹ = (G z₀ + 1 - (β : ℂ)) / ((2 - β : ℝ) : ℂ) := by
      rw [h1_sub_ω, inv_div]
    have h_inv_ω₁ : (1 - ω₁ z₀)⁻¹ = (G₁ z₀ + 1 - (β₁ : ℂ)) / ((2 - β₁ : ℝ) : ℂ) := by
      rw [h1_sub_ω₁, inv_div]
    have h_eq_314 :
        (((1 / (1 - β₁) - 1 / (1 - β) : ℝ) : ℂ)) * logDerivNormalized f z₀ +
          (((2 - β) / (1 - β) : ℝ) : ℂ) * (1 - ω z₀)⁻¹ =
        (((2 - β₁) / (1 - β₁) : ℝ) : ℂ) * (1 - ω₁ z₀)⁻¹ := by
      rw [h_inv_ω, h_inv_ω₁]
      dsimp only [G, G₁]
      rw [filtrationDiffOp_zero_left, filtrationDiffOp_zero_left]
      push_cast
      field_simp [h1β_c, h1β₁_c, h2β_c, h2β₁_c]
      ring
    have h_re_ω : 1 / 2 < ((1 - ω z₀)⁻¹).re := by
      have hw_lt : ‖ω z₀‖ < 1 := mem_ball_zero_iff.mp (hω_schwarz.mapsTo hz₀_ball)
      have h1ω_ne : 1 - ω z₀ ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        rw [← h1, norm_one] at hw_lt; exact lt_irrefl 1 hw_lt
      rw [inv_re, lt_div_iff₀ (normSq_pos.mpr h1ω_ne)]
      have hnsq : normSq (1 - ω z₀) = 1 - 2 * (ω z₀).re + normSq (ω z₀) := by
        simp only [normSq_apply, sub_re, one_re, sub_im, one_im]; ring
      have hw_nsq : normSq (ω z₀) < 1 := by
        rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (ω z₀)]
      simp only [sub_re, one_re]; linarith
    have h_re_ω₁ : ((1 - ω₁ z₀)⁻¹).re = 1 / 2 := by
      rw [h_inv_ω₁, div_ofReal_re, sub_re, add_re, one_re, ofReal_re, hz₀_re]
      have h2β₁_pos : 0 < 2 - β₁ := by linarith
      field_simp [h2β₁_pos.ne']; ring
    have h_re_eq := congrArg re h_eq_314
    simp only [add_re, re_ofReal_mul, h_re_ω₁] at h_re_eq
    have hc1 : 0 < 1 / (1 - β₁) - 1 / (1 - β) := by
      rw [sub_pos, one_div_lt_one_div (by linarith) (by linarith)]; linarith
    have hc2 : 0 < (2 - β) / (1 - β) := div_pos (by linarith) (by linarith)
    have hL_gt : 1 / 2 < (logDerivNormalized f z₀).re := hfS.2.2 z₀ hz₀_ball
    have h_comb : (1 / (1 - β₁) - 1 / (1 - β)) * (1 / 2) + ((2 - β) / (1 - β)) * (1 / 2) =
        ((2 - β₁) / (1 - β₁)) * (1 / 2) := by
      have ha : 1 - β ≠ 0 := by linarith
      have hb : 1 - β₁ ≠ 0 := by linarith
      field_simp [ha, hb]; ring
    nlinarith

end TheoremThreeOne

/-! ### 5. Theorem 3.2: Generator filtration and sharp Fekete–Szegö supremum -/

section TheoremThreeTwo

/-- **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` line 657, filtration property):**
the family $\{M_{0, \beta}\}_{\beta \in [0, 1]}$ is a generator filtration of $\mathcal{G}$. -/
theorem isGeneratorFiltration_mocanu :
    IsGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun β ↦ filtrationClass 0 β) := by
  refine isGeneratorFiltration_iff.mpr ⟨isConnected_Icc zero_le_one,
    fun β hβ _ hf ↦ IsHalfRealPartAnalytic.isNormalizedGenerator
      ((mem_filtrationClass_iff.mp hf).isStarlikeOfOrder_half_of_zero_left
        hβ.2).isHalfRealPartAnalytic,
    fun β₁ β₂ _ hβ₂ hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Subset.rfl
  · exact filtrationClass_zero_left_mono hlt hβ₂.2

/-- **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` line 657, proper inclusion):**
$M_{0, 1} = S^*(1/2) \subsetneq \mathcal{G}$. -/
theorem filtrationClass_zero_one_ssubset_generator :
    filtrationClass 0 1 ⊂ {f | IsNormalizedGenerator f} := by
  rw [filtrationClass_zero_one]
  exact isStarlikeOfOrder_half_ssubset_isHalfRealPartAnalytic.trans
    isHalfRealPartAnalytic_ssubset_isNormalizedGenerator

/-- The even-weight Briot–Bouquet extremal function $f^{(2)} \in M_{0, \beta}$
(`main.tex` lines 676–685) constructed from the Briot–Bouquet solution $q^{(2)}$ of
$q(z) + (1 - \beta) \frac{z q'(z)}{q(z)} = \frac{\beta}{2} +
  \left(1 - \frac{\beta}{2}\right)\frac{1 + z^2}{1 - z^2}$
via $f^{(2)}(z) = z \exp\int_0^z \frac{q^{(2)}(w) - 1}{w}\, dw$. -/
@[expose] noncomputable def briotBouquetMocanuExtremal (β : ℝ) (z : ℂ) : ℂ :=
  let h : ℂ → ℂ := fun w ↦
    ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * cayleyCaratheodoryKernel (w ^ 2)
  let q := briotBouquetDiscSol (((1 - β)⁻¹ : ℝ) : ℂ) 0 h
  z * Complex.exp (Complex.wedgeIntegral 0 z (dslope q 0))

/-- Specification of `briotBouquetMocanuExtremal`: for $0 < \beta < 1$, the Briot–Bouquet
solution $q^{(2)}$ satisfies $q^{(2)}(0) = 1$, $(q^{(2)})'(0) = 0$, and second Taylor
coefficient $(2 - \beta) / (3 - 2\beta)$, while
$f^{(2)} := \mathrm{briotBouquetMocanuExtremal}\ \beta$ belongs to `IsInFiltrationClass 0 β`
and satisfies `feketeSzego f^{(2)} lam = (2 - β) / (6 - 4 * β)` for every `lam : ℂ`. -/
theorem briotBouquetMocanuExtremal_spec {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let h : ℂ → ℂ := fun w ↦
      ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * cayleyCaratheodoryKernel (w ^ 2)
    let q := briotBouquetDiscSol (((1 - β)⁻¹ : ℝ) : ℂ) 0 h
    q 0 = 1 ∧ deriv q 0 = 0 ∧
      taylorCoeffZero q 2 = (((2 - β) / (3 - 2 * β) : ℝ) : ℂ) ∧
      IsInFiltrationClass 0 β (briotBouquetMocanuExtremal β) ∧
      ∀ lam : ℂ, feketeSzego (briotBouquetMocanuExtremal β) lam =
        (((2 - β) / (6 - 4 * β) : ℝ) : ℂ) := by
  intro h q
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β_ne : ((1 - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1β_pos.ne'
  have h6_4β : 0 < 6 - 4 * β := by linarith
  let β_bb : ℂ := (((1 - β)⁻¹ : ℝ) : ℂ)
  have hβ_bb_ne : β_bb ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr h1β_pos).ne'
  have h1z2_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ^ 2 ≠ 0 := fun w hw ↦ by
    have hw_lt := mem_ball_zero_iff.mp hw
    have hsq_lt : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
  have hcar_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul
      (hcar_diff.comp (differentiableOn_id.pow 2) fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]))
  have hP_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (β_bb * h w + 0).re := fun w hw ↦ by
    have hw2_mem : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    rw [add_zero, re_ofReal_mul]
    refine mul_pos (inv_pos.mpr h1β_pos) ?_
    dsimp only [h]; rw [add_re, ofReal_re, re_ofReal_mul]
    nlinarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem]
  obtain ⟨hq_sol, _⟩ := briotBouquetDiscSol_spec hβ_bb_ne hh_diff hP_pos
  have hq0 : q 0 = 1 := by
    have h0 : h 0 = 1 := by
      dsimp only [h]; rw [sq, mul_zero, cayleyCaratheodoryKernel_zero]; push_cast; ring
    dsimp only [q]
    exact hq_sol.map_zero.trans h0
  have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := fun w hw hq0' ↦ by
    have hden := hq_sol.denom_ne_zero hw
    dsimp only [q] at hq0'
    rw [hq0', mul_zero, add_zero] at hden; exact hden rfl
  let u : ℂ → ℂ := dslope q 0
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hq_sol.differentiableOn
  let f : ℂ → ℂ := briotBouquetMocanuExtremal β
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (Complex.exp (Complex.wedgeIntegral 0 z u) * q z) z := fun z hz ↦ by
    have hd := (hasDerivAt_id' z).mul
      (hu_diff.isConservativeOn.hasDerivAt_wedgeIntegral hu_diff.continuousOn hz).cexp
    dsimp only [f, briotBouquetMocanuExtremal]
    refine hd.congr_deriv ?_
    have hslope := sub_smul_dslope q 0 z
    rw [sub_zero, smul_eq_mul, hq0] at hslope
    have h1zu : 1 + z * u z = q z := by dsimp only [u]; linear_combination hslope
    calc 1 * Complex.exp (Complex.wedgeIntegral 0 z u) +
          z * (Complex.exp (Complex.wedgeIntegral 0 z u) * u z)
        = Complex.exp (Complex.wedgeIntegral 0 z u) * (1 + z * u z) := by ring
      _ = Complex.exp (Complex.wedgeIntegral 0 z u) * q z := by rw [h1zu]
  have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt,
      by simp [f, briotBouquetMocanuExtremal],
      by simpa [f, briotBouquetMocanuExtremal, hq0, Complex.wedgeIntegral] using
        (hf_d 0 (mem_ball_self one_pos)).deriv⟩
  have hd_eq : Set.EqOn (dslope f 0) (fun z : ℂ ↦ Complex.exp (Complex.wedgeIntegral 0 z u))
      (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; simp [Complex.wedgeIntegral]
    · rw [hfA.dslope_eq_div hz0]; dsimp only [f, briotBouquetMocanuExtremal, u]
      exact mul_div_cancel_left₀ _ hz0
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    rw [hd_eq hz]; exact Complex.exp_ne_zero _
  have hL_eq : Set.EqOn (logDerivNormalized f) q (Metric.ball 0 1) := fun z hz ↦ by
    have hderiv : deriv (dslope f 0) z = Complex.exp (Complex.wedgeIntegral 0 z u) * u z := by
      rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      exact (hu_diff.isConservativeOn.hasDerivAt_wedgeIntegral
        hu_diff.continuousOn hz).cexp.deriv
    rw [logDerivNormalized_def, hd_eq hz, hderiv]
    have hexp_ne := Complex.exp_ne_zero (Complex.wedgeIntegral 0 z u)
    have hslope := sub_smul_dslope q 0 z
    rw [sub_zero, smul_eq_mul, hq0] at hslope
    field_simp [hexp_ne]; dsimp only [u]; linear_combination hslope
  have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦ by
    rw [(hf_d z hz).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hq_ne z hz)
  have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, filtrationDiffOp 0 β f z = h z := fun z hz ↦ by
    have hode : q z + z * deriv q z / (β_bb * q z) = h z := by
      simpa [add_zero] using hq_sol.ode_eq hz
    rw [filtrationDiffOp_zero_left,
      one_add_mul_deriv2_div_eq_logDerivNormalized_add hfA hd_ne hdf_ne hz,
      hL_eq hz, (hL_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hqw := hq_ne z hz
    dsimp only [β_bb] at hode
    push_cast at hode ⊢
    field_simp [hqw, h1β_ne] at hode ⊢
    linear_combination hode
  have hf_mem : IsInFiltrationClass 0 β f := by
    rw [isInFiltrationClass_iff]
    refine ⟨hfA, fun _ ↦ hd_ne, fun _ ↦ hdf_ne, fun z hz ↦ ?_⟩
    rw [hg_eq z hz]
    have hw2_mem : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    dsimp only [h]; rw [zero_add, add_re, ofReal_re, re_ofReal_mul]
    nlinarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev_g : filtrationDiffOp 0 β f =ᶠ[𝓝 (0 : ℂ)] h :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hg_eq
  have hinv_d : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun x : ℂ ↦ (1 - x ^ 2)⁻¹) (2 * w * ((1 - w ^ 2) ^ 2)⁻¹) w := fun w hw ↦ by
    have hp := ((hasDerivAt_id' w).fun_mul (hasDerivAt_id' w)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)
    have hsub : HasDerivAt (fun x : ℂ ↦ 1 - x ^ 2) (-2 * w) w :=
      (hp.const_sub 1).congr_deriv (by ring)
    exact (hsub.fun_inv (h1z2_ne w hw)).congr_deriv (by ring)
  have hh_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, h w =
      ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * (2 * (1 - w ^ 2)⁻¹ - 1) := fun w hw ↦ by
    dsimp only [h]; rw [cayleyCaratheodoryKernel_apply]
    have hne := h1z2_ne w hw
    field_simp [hne]; ring
  have hev_h : h =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
      ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * (2 * (1 - w ^ 2)⁻¹ - 1) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hh_eq
  have ht1 : taylorCoeffZero (filtrationDiffOp 0 β f) 1 = 0 := by
    have hdh0 : deriv h 0 = 0 := by
      rw [hev_h.deriv_eq]
      have hd := ((hinv_d 0 h0).const_mul 2).sub_const 1
      have hd' := (hd.const_mul ((1 - β / 2 : ℝ) : ℂ)).const_add ((β / 2 : ℝ) : ℂ)
      rw [hd'.deriv]; ring
    rw [taylorCoeffZero_one, hev_g.deriv_eq, hdh0]
  have ht2 : taylorCoeffZero (filtrationDiffOp 0 β f) 2 = ((2 - β : ℝ) : ℂ) := by
    have hsq_d0 : HasDerivAt (fun x : ℂ ↦ ((1 - x ^ 2) ^ 2)⁻¹) 0 0 :=
      (((hinv_d 0 h0).fun_mul (hinv_d 0 h0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [← inv_pow, sq])).congr_deriv (by norm_num)
    have hev_dh : deriv h =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
        ((1 - β / 2 : ℝ) : ℂ) * (2 * (2 * w * ((1 - w ^ 2) ^ 2)⁻¹)) := by
      filter_upwards [isOpen_ball.mem_nhds h0, hev_h.eventuallyEq_nhds] with w hw hew_w
      rw [hew_w.deriv_eq]
      have hd := (((hinv_d w hw).const_mul 2).sub_const 1).const_mul ((1 - β / 2 : ℝ) : ℂ)
      exact (hd.const_add ((β / 2 : ℝ) : ℂ)).deriv
    have hddh : deriv (deriv h) 0 = ((1 - β / 2 : ℝ) : ℂ) * 4 := by
      rw [hev_dh.deriv_eq]
      have hd2 := (((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_mul hsq_d0).const_mul 2
      rw [(hd2.const_mul ((1 - β / 2 : ℝ) : ℂ)).deriv]
      norm_num
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hev_g.deriv.deriv_eq,
      hddh]; push_cast; ring
  have ha2 : taylorCoeffZero f 2 = 0 := by
    have hc1 := taylorCoeffZero_filtrationDiffOp_one 0 β hfA
    rw [ht1] at hc1
    simp only [sub_zero] at hc1
    have h2β_ne : ((2 - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    exact mul_left_cancel₀ h2β_ne (by linear_combination -hc1)
  have ha3 : taylorCoeffZero f 3 = (((2 - β) / (6 - 4 * β) : ℝ) : ℂ) := by
    have hc2 := taylorCoeffZero_filtrationDiffOp_two 0 β hfA
    rw [ht2, ha2] at hc2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hc2
    have h64_ne : ((6 - 4 * β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h6_4β.ne'
    rw [ofReal_div]; exact eq_div_of_mul_eq h64_ne (by linear_combination -hc2)
  have hdq0 : deriv q 0 = 0 := by
    have hev_L := hL_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
    have hdL0 : deriv (logDerivNormalized f) 0 = taylorCoeffZero f 2 := by
      have hrel : (fun w ↦ (logDerivNormalized f w - 1) * dslope f 0 w) =ᶠ[𝓝 (0 : ℂ)]
          fun w ↦ w * deriv (dslope f 0) w :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun x hx ↦ by
          dsimp only
          rw [logDerivNormalized_def, add_sub_cancel_left, div_mul_cancel₀ _ (hd_ne x hx)]
      have hL_diff' := differentiableOn_logDerivNormalized isOpen_ball h0 hfA.differentiableOn hd_ne
      have hdL := (hL_diff'.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      have hdu := (hfA.differentiableOn_dslope.differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
      have hdu2 := ((hfA.differentiableOn_dslope.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0)).hasDerivAt
      have heq := ((hdL.sub_const 1).fun_mul hdu).deriv.symm.trans
        (hrel.deriv_eq.trans ((hasDerivAt_id' (0 : ℂ)).fun_mul hdu2).deriv)
      simp only [logDerivNormalized_zero, hfA.dslope_zero, sub_self, mul_one, zero_mul,
        add_zero, one_mul] at heq
      rw [heq, ← hfA.taylorCoeffZero_dslope 1, taylorCoeffZero_one]
    rw [← hev_L.deriv_eq, hdL0, ha2]
  have hq2 : taylorCoeffZero q 2 = (((2 - β) / (3 - 2 * β) : ℝ) : ℂ) := by
    have hev_L := hL_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
    have hrel : (fun w ↦ (logDerivNormalized f w - 1) * dslope f 0 w) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ w * deriv (dslope f 0) w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun x hx ↦ by
        dsimp only
        rw [logDerivNormalized_def, add_sub_cancel_left, div_mul_cancel₀ _ (hd_ne x hx)]
    have hL_diff' := differentiableOn_logDerivNormalized isOpen_ball h0 hfA.differentiableOn hd_ne
    have hL1 := hL_diff'.deriv isOpen_ball
    have hd1 := hfA.differentiableOn_dslope.deriv isOpen_ball
    have hd2 := hd1.deriv isOpen_ball
    have hLHS_eq : ∀ x ∈ Metric.ball (0 : ℂ) 1,
        deriv (fun w ↦ (logDerivNormalized f w - 1) * dslope f 0 w) x =
          deriv (logDerivNormalized f) x * dslope f 0 x +
            (logDerivNormalized f x - 1) * deriv (dslope f 0) x := fun x hx ↦
      (((hL_diff'.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.sub_const 1).fun_mul
        (hfA.differentiableOn_dslope.differentiableAt
          (isOpen_ball.mem_nhds hx)).hasDerivAt).deriv
    have hRHS_eq : ∀ x ∈ Metric.ball (0 : ℂ) 1,
        deriv (fun w ↦ w * deriv (dslope f 0) w) x =
          1 * deriv (dslope f 0) x + x * deriv (deriv (dslope f 0)) x := fun x hx ↦
      ((hasDerivAt_id' x).fun_mul
        (hd1.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt).deriv
    have hev_deriv :
        (fun x ↦ deriv (logDerivNormalized f) x * dslope f 0 x +
          (logDerivNormalized f x - 1) * deriv (dslope f 0) x) =ᶠ[𝓝 (0 : ℂ)]
        (fun x ↦ 1 * deriv (dslope f 0) x + x * deriv (deriv (dslope f 0)) x) := by
      filter_upwards [isOpen_ball.mem_nhds h0, hrel.deriv] with x hx hdx
      rw [← hLHS_eq x hx, hdx, hRHS_eq x hx]
    have hd_lhs0 : HasDerivAt
        (fun x ↦ deriv (logDerivNormalized f) x * dslope f 0 x +
          (logDerivNormalized f x - 1) * deriv (dslope f 0) x)
        (deriv (deriv (logDerivNormalized f)) 0 * dslope f 0 0 +
          deriv (logDerivNormalized f) 0 * deriv (dslope f 0) 0 +
          (deriv (logDerivNormalized f) 0 * deriv (dslope f 0) 0 +
            (logDerivNormalized f 0 - 1) * deriv (deriv (dslope f 0)) 0)) 0 :=
      ((hL1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.fun_mul
        (hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt).add
        (((hL_diff'.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const 1).fun_mul
          (hd1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)
    have hd_rhs0 : HasDerivAt
        (fun x ↦ 1 * deriv (dslope f 0) x + x * deriv (deriv (dslope f 0)) x)
        (1 * deriv (deriv (dslope f 0)) 0 +
          (1 * deriv (deriv (dslope f 0)) 0 + 0 * deriv (deriv (deriv (dslope f 0))) 0)) 0 :=
      ((hd1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.const_mul 1).add
        ((hasDerivAt_id' (0 : ℂ)).fun_mul
          (hd2.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)
    have hdL0' : deriv (logDerivNormalized f) 0 = 0 := by rwa [hev_L.deriv_eq]
    have hdd0 : deriv (dslope f 0) 0 = 0 := by
      rw [← taylorCoeffZero_one, hfA.taylorCoeffZero_dslope 1, ha2]
    have hEq : deriv (deriv (logDerivNormalized f)) 0 = 2 * deriv (deriv (dslope f 0)) 0 := by
      have h0_eq := hd_lhs0.deriv.symm.trans (hev_deriv.deriv_eq.trans hd_rhs0.deriv)
      simp only [logDerivNormalized_zero, hfA.dslope_zero, hdL0', hdd0, sub_self, one_mul, mul_one,
        zero_mul, add_zero] at h0_eq
      linear_combination h0_eq
    have hddd0 : deriv (deriv (dslope f 0)) 0 = 2 * taylorCoeffZero f 3 := by
      have h2 := hfA.taylorCoeffZero_dslope 2
      rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one] at h2
      linear_combination 2 * h2
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, ← hev_L.deriv.deriv_eq, hEq,
      hddd0, ha3]
    have hreal : 2 * (2 * ((2 - β) / (6 - 4 * β))) / 2 = (2 - β) / (3 - 2 * β) := by
      rw [show 6 - 4 * β = 2 * (3 - 2 * β) by ring,
        mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), ← mul_div_assoc,
        mul_div_mul_left (2 - β) (3 - 2 * β) (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact_mod_cast hreal
  exact ⟨hq0, hdq0, hq2, hf_mem, fun lam ↦ by
    rw [feketeSzego_apply, ha2, ha3, zero_pow two_ne_zero, mul_zero, sub_zero]⟩

/-- **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` line 659, sharpness attainment):**
for every $0 \le \beta \le 1$ and $\lambda \in \mathbb{C}$, the upper bound
$\max\left(\frac{2 - \beta}{6 - 4\beta}, |1 - \lambda|\right)$ is attained inside $M_{0, \beta}$.
-/
theorem exists_isInFiltrationClass_zero_left_norm_feketeSzego_eq {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (lam : ℂ) :
    ∃ f : ℂ → ℂ, IsInFiltrationClass 0 β f ∧
      ‖feketeSzego f lam‖ = max ((2 - β) / (6 - 4 * β)) ‖1 - lam‖ := by
  have h6_4β : 0 < 6 - 4 * β := by linarith
  by_cases hcase : ‖1 - lam‖ ≤ (2 - β) / (6 - 4 * β)
  · rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · refine ⟨fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)),
        isInFiltrationClass_zero_zero_iff.mpr isConvexAnalytic_half_log_add_div_sub, ?_⟩
      rw [feketeSzego_half_log_add_div_sub, max_eq_left (by norm_num at hcase ⊢; linarith)]
      norm_num
    · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt
      · refine ⟨fun z : ℂ ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ)),
          isInFiltrationClass_zero_one_iff.mpr isStarlikeOfOrder_half_mul_one_sub_sq_cpow, ?_⟩
        rw [feketeSzego_mul_one_sub_sq_cpow, max_eq_left (by norm_num at hcase ⊢; linarith)]
        norm_num
      · obtain ⟨_, _, _, hf_mem, hfs⟩ := briotBouquetMocanuExtremal_spec hβ_pos hβ_lt
        refine ⟨briotBouquetMocanuExtremal β, hf_mem, ?_⟩
        rw [hfs lam, norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) h6_4β.le),
          max_eq_left hcase]
  · push Not at hcase
    refine ⟨fun z : ℂ ↦ z / (1 - z), ?_, ?_⟩
    · have hf00 : (fun z : ℂ ↦ z / (1 - z)) ∈ filtrationClass 0 0 :=
        mem_filtrationClass_iff.mpr (isInFiltrationClass_zero_zero_iff.mpr
          isConvexAnalytic_div_one_sub)
      rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
      · exact mem_filtrationClass_iff.mp hf00
      · exact mem_filtrationClass_iff.mp (filtrationClass_zero_left_mono hβ_pos hβ1 hf00)
    · rw [feketeSzego_div_one_sub, max_eq_right hcase.le]

/-- Boundedness above of `{‖feketeSzego f lam‖ | f ∈ filtrationClass 0 β}` for $\beta \le 1$.
-/
theorem bddAbove_norm_feketeSzego_filtrationClass_zero_left {β : ℝ} (hβ1 : β ≤ 1)
    (lam : ℂ) :
    BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' filtrationClass 0 β) := by
  refine ⟨max ((2 - β) / (6 - 4 * β)) ‖1 - lam‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hle := (mem_filtrationClass_iff.mp hf).norm_feketeSzego_le (by linarith) (by linarith) lam
  rwa [filtrationFeketeBound_zero_left] at hle

/-- **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` line 659, sharp Fekete–Szegö supremum):**
for every $0 \le \beta \le 1$ and $\lambda \in \mathbb{C}$,
$$\sup_{f \in M_{0, \beta}} |\Phi_\lambda(f)| =
  \max\left(\frac{2 - \beta}{6 - 4\beta}, |1 - \lambda|\right).$$ -/
theorem sSup_norm_feketeSzego_filtrationClass_zero_left {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (lam : ℂ) :
    sSup ((fun f ↦ ‖feketeSzego f lam‖) '' filtrationClass 0 β) =
      max ((2 - β) / (6 - 4 * β)) ‖1 - lam‖ := by
  obtain ⟨f₀, hf₀, heq₀⟩ := exists_isInFiltrationClass_zero_left_norm_feketeSzego_eq hβ0 hβ1 lam
  refine le_antisymm
    (csSup_le ⟨‖feketeSzego f₀ lam‖, f₀, mem_filtrationClass_iff.mpr hf₀, rfl⟩ ?_)
    (heq₀ ▸ le_csSup (bddAbove_norm_feketeSzego_filtrationClass_zero_left hβ1 lam)
      ⟨f₀, mem_filtrationClass_iff.mpr hf₀, rfl⟩)
  rintro _ ⟨f, hf, rfl⟩
  have hle := (mem_filtrationClass_iff.mp hf).norm_feketeSzego_le (by linarith) (by linarith) lam
  rwa [filtrationFeketeBound_zero_left] at hle

end TheoremThreeTwo

end Papers.arxiv_2111_04176
