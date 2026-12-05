module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.Defs
public import Papers.arxiv_2103_10053.PhaseTheta
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conjugation $T(\lambda)$, Symmetry (`Proposition 4.1(2)`), and Admissibility

This module defines the Section 4 conjugation quantities from Lin Deng and Zhenyun Qin,
*"Soliton resolution for the Harry Dym equation with weighted Sobolev initial data"*
(`arXiv:2103.10053v1`), proves the sound unit-conjugate symmetry
$T(\lambda)\overline{T(\bar{\lambda})} = 1$ on $\mathbb{C} \setminus [-\lambda_0, \lambda_0]$
(`Proposition 4.1(2)`), and provides the standing admissibility predicate and joint non-vacuity
witness `reflectionExample`.

## Main declarations

- `Papers.«arxiv-2103.10053».nuParam`, `etaFunc`, `deltaConjugation`, `blaschkeFactor`,
  `conjugationT`: Section 4 conjugation function $T(\lambda, \lambda_0)$ (4.7)–(4.9).
- `Papers.«arxiv-2103.10053».prop4_1_item2_unit_conj_symm`: sound symmetry
  $T(\lambda)\overline{T(\bar{\lambda})} = 1$ on $\mathbb{C} \setminus [-\lambda_0, \lambda_0]$.
- `Papers.«arxiv-2103.10053».IsAdmissibleReflection`, `reflectionExample`,
  `nonvacuity_prop4_1_hypotheses`: standing Section 4 hypotheses and non-vacuity witness.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Filter MeasureTheory Set

/-! ### Conjugation function $T(\lambda, \lambda_0)$ and sound symmetry (`Proposition 4.1(2)`) -/

/-- Winding exponent $\nu = -\frac{1}{2\pi} \log(1 - \|r(\lambda_0)\|^2)$ from (4.9)
(`HDE.tex:560`). -/
@[expose] noncomputable def nuParam (r : ℝ → ℂ) (lam0 : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.log (1 - ‖r lam0‖ ^ 2)

/-- Log-density
$\eta(s) = -\frac{1}{2\pi} \log\left(\frac{1 - \|r(s)\|^2}{1 - \|r(\lambda_0)\|^2}\right)$ from
(4.9) (`HDE.tex:560`). -/
@[expose] noncomputable def etaFunc (r : ℝ → ℂ) (lam0 s : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2))

/-- Scalar RH conjugation factor $\delta(\lambda)$ from (4.8) (`HDE.tex:557`). -/
@[expose] noncomputable def deltaConjugation (r : ℝ → ℂ) (lam0 : ℝ) (lam : ℂ) : ℂ :=
  ((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (nuParam r lam0 : ℂ)) *
    Complex.exp (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam))

/-- Single Blaschke factor $\frac{\lambda - \bar{z}}{\lambda - z}$ in (4.7) (`HDE.tex:553`). -/
@[expose] noncomputable def blaschkeFactor (z lam : ℂ) : ℂ :=
  (lam - starRingEnd ℂ z) / (lam - z)

/-- Full conjugation function $T(\lambda, \lambda_0)$ from (4.7) (`HDE.tex:553`). -/
@[expose] noncomputable def conjugationT (poles : Finset ℂ) (r : ℝ → ℂ)
    (lam0 : ℝ) (lam : ℂ) : ℂ :=
  (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
    deltaConjugation r lam0 lam

theorem nuParam_apply (r : ℝ → ℂ) (lam0 : ℝ) :
    nuParam r lam0 = -(1 / (2 * Real.pi)) * Real.log (1 - ‖r lam0‖ ^ 2) := by
  rfl

theorem etaFunc_apply (r : ℝ → ℂ) (lam0 s : ℝ) :
    etaFunc r lam0 s = -(1 / (2 * Real.pi)) * Real.log ((1 - ‖r s‖ ^ 2) / (1 - ‖r lam0‖ ^ 2)) := by
  rfl

theorem deltaConjugation_apply (r : ℝ → ℂ) (lam0 : ℝ) (lam : ℂ) :
    deltaConjugation r lam0 lam =
      ((lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))) ^ (I * (nuParam r lam0 : ℂ)) *
        Complex.exp (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)) := by
  rfl

theorem blaschkeFactor_apply (z lam : ℂ) :
    blaschkeFactor z lam = (lam - starRingEnd ℂ z) / (lam - z) := by
  rfl

theorem conjugationT_apply (poles : Finset ℂ) (r : ℝ → ℂ) (lam0 : ℝ) (lam : ℂ) :
    conjugationT poles r lam0 lam =
      (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
        deltaConjugation r lam0 lam := by
  rfl

/-- Strict positivity $\nu > 0$ when $0 < \|r(\lambda_0)\| < 1$ (`HDE.tex:560`). -/
theorem nuParam_pos {r : ℝ → ℂ} {lam0 : ℝ} (hpos : 0 < ‖r lam0‖) (hlt : ‖r lam0‖ < 1) :
    0 < nuParam r lam0 := by
  unfold nuParam
  have hsq_pos : 0 < ‖r lam0‖ ^ 2 := sq_pos_of_pos hpos
  have hsq_lt : ‖r lam0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (r lam0)]
  have hlog_neg : Real.log (1 - ‖r lam0‖ ^ 2) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  have hpi_pos : 0 < 1 / (2 * Real.pi) := by positivity
  nlinarith

@[simp]
theorem etaFunc_eval_lam0 {r : ℝ → ℂ} {lam0 : ℝ} (hlt : ‖r lam0‖ < 1) :
    etaFunc r lam0 lam0 = 0 := by
  unfold etaFunc
  have hne : 1 - ‖r lam0‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (r lam0)]
  rw [div_self hne, Real.log_one, mul_zero]

theorem etaFunc_eval_neg_lam0 {r : ℝ → ℂ} {lam0 : ℝ}
    (hsymm : r (-lam0) = starRingEnd ℂ (r lam0)) (hlt : ‖r lam0‖ < 1) :
    etaFunc r lam0 (-lam0) = 0 := by
  unfold etaFunc
  have hnorm : ‖r (-lam0)‖ = ‖r lam0‖ := by rw [hsymm, Complex.norm_conj]
  have hne : 1 - ‖r lam0‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (r lam0)]
  rw [hnorm, div_self hne, Real.log_one, mul_zero]

theorem etaFunc_eval_zero {r : ℝ → ℂ} {lam0 : ℝ} (hr0 : r 0 = 0) :
    etaFunc r lam0 0 = -nuParam r lam0 := by
  unfold etaFunc nuParam
  rw [hr0, norm_zero, sq, mul_zero, sub_zero, one_div (1 - ‖r lam0‖ ^ 2), Real.log_inv]
  ring

theorem blaschkeFactor_mul_conj_symm {z lam : ℂ} (hz1 : lam ≠ z)
    (hz2 : lam ≠ starRingEnd ℂ z) :
    blaschkeFactor z lam * starRingEnd ℂ (blaschkeFactor z (starRingEnd ℂ lam)) = 1 := by
  unfold blaschkeFactor
  simp only [map_div₀, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h1 : lam - z ≠ 0 := sub_ne_zero.mpr hz1
  have h2 : lam - starRingEnd ℂ z ≠ 0 := sub_ne_zero.mpr hz2
  field_simp [h1, h2]

/-- Sound symmetry `Proposition 4.1(2)` (`HDE.tex:566`): for $\lambda \in \mathbb{C} \setminus
[-\lambda_0, \lambda_0]$ (including the outer real axis $I_+ = (-\infty, -\lambda_0) \cup
(\lambda_0, +\infty)$) and $\lambda_0 > 0$, avoiding $\Delta_{\lambda_0}^- = \{z \in
\mathrm{poles} : \|z\| < \lambda_0\}$ and its conjugates,
$T(\lambda, \lambda_0) \overline{T(\bar{\lambda}, \lambda_0)} = 1$. -/
theorem prop4_1_item2_unit_conj_symm {poles : Finset ℂ} {r : ℝ → ℂ}
    {lam0 : ℝ} (hlam0 : 0 < lam0) {lam : ℂ}
    (hlam : lam ∉ ((↑) '' Icc (-lam0) lam0 : Set ℂ))
    (hpole1 : ∀ z ∈ poles, ‖z‖ < lam0 → lam ≠ z)
    (hpole2 : ∀ z ∈ poles, ‖z‖ < lam0 → lam ≠ starRingEnd ℂ z) :
    conjugationT poles r lam0 lam *
      starRingEnd ℂ (conjugationT poles r lam0 (starRingEnd ℂ lam)) = 1 := by
  unfold conjugationT
  rw [map_mul]
  have hprod : (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
      starRingEnd ℂ (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0),
        blaschkeFactor z (starRingEnd ℂ lam)) = 1 := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun z hz ↦ ?_
    have hz_mem : z ∈ poles ∧ ‖z‖ < lam0 := Finset.mem_filter.mp hz
    exact blaschkeFactor_mul_conj_symm
      (hpole1 z hz_mem.1 hz_mem.2) (hpole2 z hz_mem.1 hz_mem.2)
  have hdelta : deltaConjugation r lam0 lam *
      starRingEnd ℂ (deltaConjugation r lam0 (starRingEnd ℂ lam)) = 1 := by
    unfold deltaConjugation
    rw [map_mul]
    let w : ℂ := (lam - (lam0 : ℂ)) / (lam + (lam0 : ℂ))
    have hden_ne : lam + (lam0 : ℂ) ≠ 0 := by
      intro h0
      apply hlam
      refine ⟨-lam0, ⟨le_rfl, by linarith⟩, ?_⟩
      push_cast
      linear_combination -h0
    have hnum_ne : lam - (lam0 : ℂ) ≠ 0 := by
      intro h0
      apply hlam
      refine ⟨lam0, ⟨by linarith, le_rfl⟩, ?_⟩
      linear_combination -h0
    have hw_ne : w ≠ 0 := div_ne_zero hnum_ne hden_ne
    have hw_arg : w.arg ≠ Real.pi := by
      intro hpi
      rcases Complex.arg_eq_pi_iff.mp hpi with ⟨hw_re, hw_im⟩
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_im)
      have hmul : lam - (lam0 : ℂ) = (w.re : ℂ) * (lam + (lam0 : ℂ)) := by
        dsimp [w] at hw_real
        exact (div_eq_iff hden_ne).mp hw_real
      have h1mt_ne : ((1 - w.re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith)
      have hlam_eq : lam = (((1 + w.re) / (1 - w.re) * lam0 : ℝ) : ℂ) := by
        have hlin : ((1 - w.re : ℝ) : ℂ) * lam = ((1 + w.re : ℝ) : ℂ) * (lam0 : ℂ) := by
          push_cast
          linear_combination hmul
        apply mul_left_cancel₀ h1mt_ne
        rw [hlin]
        have h1mt_C : (1 : ℂ) - (w.re : ℂ) ≠ 0 := by exact_mod_cast (show 1 - w.re ≠ 0 by linarith)
        push_cast
        field_simp [h1mt_C]
      have hfrac_le : (1 + w.re) / (1 - w.re) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hfrac_ge : -1 ≤ (1 + w.re) / (1 - w.re) :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      apply hlam
      refine ⟨(1 + w.re) / (1 - w.re) * lam0,
        ⟨by nlinarith [hfrac_ge, hlam0], by nlinarith [hfrac_le, hlam0]⟩, hlam_eq.symm⟩
    have hwc : (starRingEnd ℂ lam - (lam0 : ℂ)) / (starRingEnd ℂ lam + (lam0 : ℂ)) =
        starRingEnd ℂ w := by
      dsimp [w]
      simp [map_div₀]
    have hcpow : w ^ (I * (nuParam r lam0 : ℂ)) *
        starRingEnd ℂ ((starRingEnd ℂ w) ^ (I * (nuParam r lam0 : ℂ))) = 1 := by
      have hwc_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw_ne
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.cpow_def_of_ne_zero hwc_ne,
        Complex.log_conj w hw_arg, ← Complex.exp_conj, ← Complex.exp_add]
      have hsum : Complex.log w * (I * (nuParam r lam0 : ℂ)) +
          starRingEnd ℂ (starRingEnd ℂ (Complex.log w) * (I * (nuParam r lam0 : ℂ))) = 0 := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_I,
          Complex.conj_ofReal]
        ring
      rw [hsum, Complex.exp_zero]
    have hint_conj : starRingEnd ℂ
        (∫ s in (-lam0)..lam0,
          ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - starRingEnd ℂ lam)) =
        ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam) := by
      let f₁ : ℝ → ℂ := fun s ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - starRingEnd ℂ lam)
      let f₂ : ℝ → ℂ := fun s ↦ ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)
      have hf₁₂ : ∀ s : ℝ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f₁ s) = f₂ s := fun s ↦ by
        simp [f₁, f₂, map_div₀]
      by_cases hi₁ : IntervalIntegrable f₁ volume (-lam0) lam0
      · have hclm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hi₁
        simpa [f₁, f₂, hf₁₂] using hclm.symm
      · have hi₂ : ¬ IntervalIntegrable f₂ volume (-lam0) lam0 := fun h₂ ↦ hi₁ <| by
          have hf₂₁ : f₁ = fun s : ℝ ↦ Complex.conjCLE (f₂ s) := by
            ext s
            simp [f₁, f₂, map_div₀]
          have h2a : Integrable f₂ (volume.restrict (Ioc (-lam0) lam0)) := h₂.1
          have h2b : Integrable f₂ (volume.restrict (Ioc lam0 (-lam0))) := h₂.2
          have hma : AEStronglyMeasurable f₁ (volume.restrict (Ioc (-lam0) lam0)) :=
            hf₂₁ ▸ Complex.conjCLE.continuous.comp_aestronglyMeasurable h2a.aestronglyMeasurable
          have hmb : AEStronglyMeasurable f₁ (volume.restrict (Ioc lam0 (-lam0))) :=
            hf₂₁ ▸ Complex.conjCLE.continuous.comp_aestronglyMeasurable h2b.aestronglyMeasurable
          have hnorm_eq : ∀ s : ℝ, ‖f₁ s‖ ≤ ‖f₂ s‖ := fun s ↦ by
            rw [hf₂₁]
            simp
          exact ⟨h2a.mono hma (Filter.Eventually.of_forall hnorm_eq),
            h2b.mono hmb (Filter.Eventually.of_forall hnorm_eq)⟩
        change starRingEnd ℂ (∫ s in (-lam0)..lam0, f₁ s) = ∫ s in (-lam0)..lam0, f₂ s
        rw [intervalIntegral.integral_undef hi₁, intervalIntegral.integral_undef hi₂, map_zero]
    have hexp : Complex.exp
        (I * ∫ s in (-lam0)..lam0, ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - lam)) *
      starRingEnd ℂ (Complex.exp
        (I * ∫ s in (-lam0)..lam0,
          ((etaFunc r lam0 s : ℝ) : ℂ) / ((s : ℂ) - starRingEnd ℂ lam))) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, hint_conj, ← Complex.exp_add]
      simp only [neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [hwc]
    calc
      (w ^ (I * ↑(nuParam r lam0)) *
          Complex.exp (I * ∫ s in (-lam0)..lam0, ↑(etaFunc r lam0 s) / (↑s - lam))) *
        ((starRingEnd ℂ) ((starRingEnd ℂ) w ^ (I * ↑(nuParam r lam0))) *
          (starRingEnd ℂ) (Complex.exp (I * ∫ s in (-lam0)..lam0,
            ↑(etaFunc r lam0 s) / (↑s - (starRingEnd ℂ) lam))))
        = (w ^ (I * ↑(nuParam r lam0)) *
            (starRingEnd ℂ) ((starRingEnd ℂ) w ^ (I * ↑(nuParam r lam0)))) *
          (Complex.exp (I * ∫ s in (-lam0)..lam0, ↑(etaFunc r lam0 s) / (↑s - lam)) *
            (starRingEnd ℂ) (Complex.exp (I * ∫ s in (-lam0)..lam0,
              ↑(etaFunc r lam0 s) / (↑s - (starRingEnd ℂ) lam)))) := by ring
      _ = 1 * 1 := by rw [hcpow, hexp]
      _ = 1 := mul_one 1
  calc
    ((∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
        deltaConjugation r lam0 lam) *
      (starRingEnd ℂ (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0),
          blaschkeFactor z (starRingEnd ℂ lam)) *
        starRingEnd ℂ (deltaConjugation r lam0 (starRingEnd ℂ lam)))
      = ((∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0), blaschkeFactor z lam) *
          starRingEnd ℂ (∏ z ∈ poles.filter (fun z ↦ ‖z‖ < lam0),
            blaschkeFactor z (starRingEnd ℂ lam))) *
        (deltaConjugation r lam0 lam *
          starRingEnd ℂ (deltaConjugation r lam0 (starRingEnd ℂ lam))) := by ring
    _ = 1 * 1 := by rw [hprod, hdelta]
    _ = 1 := mul_one 1

/-! ### Standing Section 4 Admissibility and Non-Vacuity Witness -/

/-- Standing Section 4 admissibility conditions on the reflection coefficient
$r : \mathbb{R} \to \mathbb{C}$ and stationary phase point $\lambda_0 > 0$
(`HDE.tex:306–316, 492, 560`): $r \in H^{1,1}(\mathbb{R})$, $r$ is continuous on $\mathbb{R}$,
$r(-s) = \overline{r(s)}$, $r(0) = 0$, $\|r(s)\| < 1$ everywhere on $\mathbb{R}$, and
$\nu = -\frac{1}{2\pi}\log(1 - \|r(\lambda_0)\|^2) > 0$. -/
def IsAdmissibleReflection (r : ℝ → ℂ) (lam0 : ℝ) : Prop :=
  0 < lam0 ∧
    MemWeightedH11 r ∧
    Continuous r ∧
    (∀ s : ℝ, r (-s) = starRingEnd ℂ (r s)) ∧
    r 0 = 0 ∧
    (∀ s : ℝ, ‖r s‖ < 1) ∧
    0 < nuParam r lam0

theorem isAdmissibleReflection_iff (r : ℝ → ℂ) (lam0 : ℝ) :
    IsAdmissibleReflection r lam0 ↔
      0 < lam0 ∧
        MemWeightedH11 r ∧
        Continuous r ∧
        (∀ s : ℝ, r (-s) = starRingEnd ℂ (r s)) ∧
        r 0 = 0 ∧
        (∀ s : ℝ, ‖r s‖ < 1) ∧
        0 < nuParam r lam0 :=
  Iff.rfl

theorem IsAdmissibleReflection.lam0_pos {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) : 0 < lam0 :=
  hr.1

theorem IsAdmissibleReflection.memWeightedH11 {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) : MemWeightedH11 r :=
  hr.2.1

theorem IsAdmissibleReflection.continuous {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) : Continuous r :=
  hr.2.2.1

theorem IsAdmissibleReflection.symm {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) (s : ℝ) : r (-s) = starRingEnd ℂ (r s) :=
  hr.2.2.2.1 s

theorem IsAdmissibleReflection.zero {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) : r 0 = 0 :=
  hr.2.2.2.2.1

theorem IsAdmissibleReflection.norm_lt_one {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) (s : ℝ) : ‖r s‖ < 1 :=
  hr.2.2.2.2.2.1 s

theorem IsAdmissibleReflection.nu_pos {r : ℝ → ℂ} {lam0 : ℝ}
    (hr : IsAdmissibleReflection r lam0) : 0 < nuParam r lam0 :=
  hr.2.2.2.2.2.2

/-- Explicit compactly supported purely imaginary odd reflection coefficient
$r(s) = i (s / 2) \left(1 - (s / 2)^2\right)^2 \mathbf{1}_{[-2, 2]}(s)$ witnessing joint
satisfiability of `IsAdmissibleReflection` at $\lambda_0 = 1$. -/
noncomputable def reflectionExample (s : ℝ) : ℂ :=
  I * ((unitIntervalCutoff (fun u : ℝ ↦ u * (1 - u ^ 2) ^ 2) (s / 2) : ℝ) : ℂ)

theorem reflectionExample_neg_one_ne_zero : reflectionExample (-1) ≠ 0 := by
  intro h0
  have hnorm0 : ‖reflectionExample (-1)‖ = 0 := by rw [h0, norm_zero]
  have hmem : (-1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hpos : 0 < ‖reflectionExample (-1)‖ := by
    rw [reflectionExample, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdiv : (-1 : ℝ) / 2 = -1 / 2 := by ring
    rw [hdiv, unitIntervalCutoff_of_mem hmem]
    norm_num
  linarith

/-- Public non-vacuity witness for `Proposition 4.1`: `reflectionExample` at $\lambda_0 = 1$
jointly satisfies all standing Section 4 hypotheses
(`IsAdmissibleReflection reflectionExample 1`). -/
theorem nonvacuity_prop4_1_hypotheses :
    IsAdmissibleReflection reflectionExample 1 := by
  let P : ℝ → ℝ := fun u ↦ u * (1 - u ^ 2) ^ 2
  let P' : ℝ → ℝ := fun u ↦ (1 - u ^ 2) * (1 - 5 * u ^ 2)
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (P' u) u := fun u ↦ by
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by ring)
    have h1mu : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-(2 * u)) u := by
      simpa using hsq.const_sub (1 : ℝ)
    have hd := (hasDerivAt_id' u).mul (h1mu.pow 2)
    exact hd.congr_deriv (by simp only [P', Pi.pow_apply]; ring)
  have hcut_deriv : ∀ u : ℝ, HasDerivAt (unitIntervalCutoff P) (unitIntervalCutoff P' u) u :=
    hasDerivAt_unitIntervalCutoff hP_deriv (by norm_num [P]) (by norm_num [P])
      (by norm_num [P']) (by norm_num [P'])
  have hcut_cont' : Continuous (unitIntervalCutoff P') :=
    continuous_unitIntervalCutoff (by fun_prop) (by norm_num [P']) (by norm_num [P'])
  have hcut_cd1 : ContDiff ℝ 1 (unitIntervalCutoff P) :=
    contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hcut_deriv u).differentiableAt, by
      have heq : deriv (unitIntervalCutoff P) = unitIntervalCutoff P' :=
        funext fun u ↦ (hcut_deriv u).deriv
      rwa [heq]⟩
  let realPart : ℝ → ℝ := fun s ↦ unitIntervalCutoff P (s / 2)
  have hreal_cd1 : ContDiff ℝ 1 realPart :=
    hcut_cd1.comp (contDiff_id.div_const 2)
  have hr_cd1 : ContDiff ℝ 1 reflectionExample := by
    have heq : reflectionExample = fun s ↦ I * Complex.ofRealCLM (realPart s) := rfl
    rw [heq]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hreal_cd1)
  have hr_supp : HasCompactSupport reflectionExample := by
    refine HasCompactSupport.intro (K := Icc (-2 : ℝ) 2) isCompact_Icc fun s hs ↦ ?_
    have hs2 : s / 2 ∉ Icc (-1 : ℝ) 1 := by
      intro hmem
      exact hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    simp [reflectionExample, unitIntervalCutoff_of_not_mem hs2]
  have hr_H11 : MemWeightedH11 reflectionExample :=
    memWeightedH11_of_contDiff_hasCompactSupport hr_cd1 hr_supp
  have hr_symm : ∀ s : ℝ, reflectionExample (-s) = starRingEnd ℂ (reflectionExample s) := by
    intro s
    have hneg_div : -s / 2 = -(s / 2) := by ring
    by_cases hs : s / 2 ∈ Icc (-1 : ℝ) 1
    · have hns : -(s / 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [reflectionExample, hneg_div, unitIntervalCutoff_of_mem hs,
        unitIntervalCutoff_of_mem hns, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    · have hns : -(s / 2) ∉ Icc (-1 : ℝ) 1 := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [reflectionExample, hneg_div, unitIntervalCutoff_of_not_mem hs,
        unitIntervalCutoff_of_not_mem hns]
  have hr0 : reflectionExample 0 = 0 := by
    have h0_mem : (0 : ℝ) / 2 ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    rw [reflectionExample, unitIntervalCutoff_of_mem h0_mem]
    norm_num [P]
  have hr_lt1 : ∀ s : ℝ, ‖reflectionExample s‖ < 1 := by
    intro s
    rw [reflectionExample, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hs : s / 2 ∈ Icc (-1 : ℝ) 1
    · rw [unitIntervalCutoff_of_mem hs, abs_mul]
      have hu2 : (s / 2) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h1mu_nn : 0 ≤ 1 - (s / 2) ^ 2 := by linarith
      have habs_u : |s / 2| ≤ 1 := abs_le.mpr hs
      by_cases h1 : |s / 2| = 1
      · have hu_sq1 : (s / 2) ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
        rw [hu_sq1]
        norm_num
      · have habs_lt : |s / 2| < 1 := lt_of_le_of_ne habs_u h1
        have hsq_le : |(1 - (s / 2) ^ 2) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ h1mu_nn (by linarith [sq_nonneg (s / 2)])
        nlinarith [abs_nonneg (s / 2), abs_nonneg ((1 - (s / 2) ^ 2) ^ 2)]
    · rw [unitIntervalCutoff_of_not_mem hs, abs_zero]
      exact one_pos
  have hnorm_at_1 : 0 < ‖reflectionExample 1‖ := by
    have hmem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    rw [reflectionExample, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      unitIntervalCutoff_of_mem hmem]
    norm_num
  exact ⟨one_pos, hr_H11, hr_cd1.continuous, hr_symm, hr0, hr_lt1,
    nuParam_pos hnorm_at_1 (hr_lt1 1)⟩

end Papers.arxiv_2103_10053
