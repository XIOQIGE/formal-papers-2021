module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.MeasureTheory.Function.LorentzMultiplierDuality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Univariate Lorentz–Zygmund Space on the Circle

This file formalizes the univariate Lorentz–Zygmund weight, profile functional, and space
$L_{p,\alpha,\tau}(\mathbb{T})$ on `UnitAddCircle` equipped with its Haar probability measure
`volume`, together with scaling, quasi-triangle, Lorentz specialization, fundamental-function
asymptotic bounds, and 1D Hölder pairing on `(0, 1]`, under standard Lean axioms.

## Main declarations

* `lzWeight1D`, `eLZProfileNorm1D`, `eLZNorm1D`, `lzNorm1D`, `MemLZ1D`:
  weight, profile functional, extended/real norms, and space membership on `UnitAddCircle`.
* `eLZProfileNorm1D_add_le`, `eLZProfileNorm1D_comp_div_const_le`, `eLZNorm1D_add_le`:
  1D quasi-triangle and dilation bounds.
* `eLZNorm1D_zero_alpha_eq_eLorentzNorm`, `lzNorm1D_indicator_asymp`,
  `lintegral_Ioc_mul_le_eLZProfileNorm1D`, `eLZNorm1D_const_one_lt_top`:
  Lorentz specialization, fundamental function order, 1D Hölder pairing, and `L^1` test constant.

## Source correspondence

Corresponds to the univariate Lorentz–Zygmund definitions and properties in the Introduction of
G. Akishev, `arXiv:2106.07188v2` (lines 88–185 of `main.tex`).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_07188

section PrivateHelpers

private lemma one_add_logb_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    1 + |Real.logb 2 t| = 1 - Real.logb 2 t := by
  rw [abs_of_nonpos (Real.logb_nonpos one_lt_two ht.1.le ht.2), sub_eq_add_neg]

private lemma one_le_one_add_logb (t : ℝ) : 1 ≤ 1 + |Real.logb 2 t| :=
  le_add_of_nonneg_right (abs_nonneg _)

private lemma one_add_logb_mul_le {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    1 + |Real.logb 2 (t * u)| ≤ (1 + |Real.logb 2 t|) * (1 + |Real.logb 2 u|) := by
  have htu : t * u ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ht.1 hu.1,
    (mul_le_of_le_one_left hu.1.le ht.2).trans hu.2⟩
  rw [one_add_logb_Ioc htu, one_add_logb_Ioc ht, one_add_logb_Ioc hu,
    Real.logb_mul ht.1.ne' hu.1.ne']
  nlinarith [Real.logb_nonpos one_lt_two ht.1.le ht.2, Real.logb_nonpos one_lt_two hu.1.le hu.2]

private lemma one_add_logb_le_mul {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    1 + |Real.logb 2 t| ≤ 1 + |Real.logb 2 (t * u)| := by
  have htu : t * u ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ht.1 hu.1,
    (mul_le_of_le_one_left hu.1.le ht.2).trans hu.2⟩
  rw [one_add_logb_Ioc htu, one_add_logb_Ioc ht, Real.logb_mul ht.1.ne' hu.1.ne']
  linarith [Real.logb_nonpos one_lt_two hu.1.le hu.2]

private lemma lintegral_logb_rpow_lt_top {r δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ r * u ^ (δ - 1)) < ∞ := by
  by_cases hr : r ≤ 0
  · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun u hu ↦
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.rpow_nonneg hu.1.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_logb u) hr))) ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one]; exact ENNReal.ofReal_lt_top
  · push Not at hr; set ε := δ / (2 * r); have hε : 0 < ε := by positivity
    set C := (2 * (1 + (ε * Real.log 2)⁻¹)) ^ r
    have hint_le : ∫⁻ u in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ r * u ^ (δ - 1)) ≤
        ENNReal.ofReal C * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (δ / 2 - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : ε * (-Real.log u) ≤ u ^ (-ε) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.2 (Real.rpow_pos_of_pos hu.1 ε))
        rw [Real.log_inv, Real.log_rpow hu.1, ← Real.rpow_neg hu.1.le] at h; linarith
      have hu_ge : 1 ≤ u ^ (-ε) := by
        rw [Real.rpow_neg hu.1.le, ← Real.inv_rpow hu.1.le]
        exact Real.one_le_rpow ((one_le_inv₀ hu.1).2 hu.2) hε.le
      have hbd : 1 + |Real.logb 2 u| ≤ 2 * (1 + (ε * Real.log 2)⁻¹) * u ^ (-ε) := by
        rw [Real.logb, abs_div, abs_of_pos hlog2, abs_of_nonpos (Real.log_nonpos hu.1.le hu.2)]
        have h2 : -Real.log u / Real.log 2 ≤ (ε * Real.log 2)⁻¹ * u ^ (-ε) := by
          rw [div_eq_mul_inv, mul_comm, mul_inv, mul_assoc]
          exact (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hε).2 h1)
            (inv_nonneg.2 hlog2.le)).trans_eq (mul_left_comm _ _ _)
        nlinarith [Real.rpow_nonneg hu.1.le (-ε), inv_nonneg.2 (mul_pos hε hlog2).le]
      calc _ ≤ C * u ^ (-ε * r) * u ^ (δ - 1) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow (by positivity) hbd hr.le).trans_eq
              (by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu.1.le _),
                Real.rpow_mul hu.1.le])) (Real.rpow_nonneg hu.1.le _)
        _ = C * u ^ (δ / 2 - 1) := by
            rw [show -ε * r = -δ / 2 by dsimp [ε]; field_simp, mul_assoc, ← Real.rpow_add hu.1,
              show -δ / 2 + (δ - 1) = δ / 2 - 1 by ring]
    refine lt_of_le_of_lt hint_le ?_
    rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma lintegral_logb_rpow_pos {r δ : ℝ} (hδ : 0 < δ) :
    0 < ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ r * u ^ (δ - 1)) := by
  have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 := fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
  set c : ℝ := min 1 ((2 : ℝ) ^ r) * min 1 ((1 / 2 : ℝ) ^ (δ - 1)); have hc : 0 < c := by positivity
  have hmeas : ENNReal.ofReal c * volume (Ioc (1 / 2 : ℝ) 1) ≤
      ∫⁻ u in Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ r * u ^ (δ - 1)) := by
    rw [← setLIntegral_const (Ioc (1 / 2 : ℝ) 1) (ENNReal.ofReal c)]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hlog : 1 + |Real.logb 2 u| ≤ 2 := by
      rw [one_add_logb_Ioc (hsub hu)]
      have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num) hu.1.le
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two] at h1; linarith
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · by_cases hr : 0 ≤ r
      · exact (min_le_left _ _).trans (Real.one_le_rpow (one_le_one_add_logb u) hr)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
          (zero_lt_one.trans_le (one_le_one_add_logb u)) hlog (le_of_not_ge hr))
    · by_cases hδ1 : 0 ≤ δ - 1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1.le hδ1)
      · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (by linarith [hu.1]) hu.2 (le_of_not_ge hδ1))
  refine lt_of_lt_of_le ?_ hmeas
  rw [Real.volume_Ioc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' (ENNReal.ofReal_pos.2 (by norm_num)).ne'

theorem setLIntegral_Ioc_eq_Ioi_of_vanish (F : ℝ → ℝ≥0∞) (hvan : ∀ t : ℝ, 1 ≤ t → F t = 0) :
    ∫⁻ t in Ioc (0 : ℝ) 1, F t = ∫⁻ t in Ioi (0 : ℝ), F t := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hs ↦ (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) id,
      fun h ↦ h.elim And.left (zero_lt_one.trans)⟩
  rw [hsplit, lintegral_union measurableSet_Ioi
    (Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2),
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hvan t ht.le, lintegral_zero, add_zero]

end PrivateHelpers

section UnivariateLZ

/-- The univariate Lorentz–Zygmund weight `(1 + |log₂ t|)^(α * τ) * t^(τ / p - 1)`. -/
@[expose] def lzWeight1D (p α τ t : ℝ) : ℝ := (1 + |Real.logb 2 t|) ^ (α * τ) * t ^ (τ / p - 1)
theorem lzWeight1D_def (p α τ t : ℝ) :
    lzWeight1D p α τ t = (1 + |Real.logb 2 t|) ^ (α * τ) * t ^ (τ / p - 1) := rfl
theorem lzWeight1D_nonneg (p α τ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lzWeight1D p α τ t :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht _)
theorem lzWeight1D_pos (p α τ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < lzWeight1D p α τ t :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ht _)
@[fun_prop] theorem measurable_lzWeight1D (p α τ : ℝ) : Measurable (lzWeight1D p α τ) :=
  ((measurable_const.add
    (continuous_abs.measurable.comp (Real.measurable_log.div_const _))).pow_const _).mul
    (measurable_id.pow_const _)

/-- Profile norm `(∫⁻ t in Ioc 0 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t)) ^ (1 / τ)`. -/
@[expose] def eLZProfileNorm1D (p α τ : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t)) ^ (1 / τ)
theorem eLZProfileNorm1D_def (p α τ : ℝ) (g : ℝ → ℝ≥0∞) : eLZProfileNorm1D p α τ g =
    (∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t)) ^ (1 / τ) := rfl

/-- Univariate Lorentz–Zygmund extended functional on `UnitAddCircle`. -/
@[expose] def eLZNorm1D (f : UnitAddCircle → ℂ) (p α τ : ℝ) : ℝ≥0∞ :=
  eLZProfileNorm1D p α τ ((volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ))
theorem eLZNorm1D_def (f : UnitAddCircle → ℂ) (p α τ : ℝ) : eLZNorm1D f p α τ =
    eLZProfileNorm1D p α τ
      ((volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ)) := rfl

/-- Real-valued univariate Lorentz–Zygmund functional on `UnitAddCircle`. -/
@[expose] def lzNorm1D (f : UnitAddCircle → ℂ) (p α τ : ℝ) : ℝ := (eLZNorm1D f p α τ).toReal
theorem lzNorm1D_def (f : UnitAddCircle → ℂ) (p α τ : ℝ) :
    lzNorm1D f p α τ = (eLZNorm1D f p α τ).toReal := rfl

/-- Membership in the univariate Lorentz–Zygmund space `L_{p, α, τ}(𝕋)`. -/
@[expose] def MemLZ1D (f : UnitAddCircle → ℂ) (p α τ : ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ eLZNorm1D f p α τ < ∞
@[simp, grind =] theorem memLZ1D_iff (f : UnitAddCircle → ℂ) (p α τ : ℝ) :
    MemLZ1D f p α τ ↔ AEStronglyMeasurable f volume ∧ eLZNorm1D f p α τ < ∞ := Iff.rfl

theorem eLZProfileNorm1D_mono {p α τ : ℝ} (hτ : 0 ≤ τ) {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg : ∀ t ∈ Ioc (0 : ℝ) 1, g₁ t ≤ g₂ t) :
    eLZProfileNorm1D p α τ g₁ ≤ eLZProfileNorm1D p α τ g₂ := by
  refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_)
    (div_nonneg zero_le_one hτ); gcongr; exact hg t ht

@[simp] theorem eLZProfileNorm1D_zero (p α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    eLZProfileNorm1D p α τ (fun _ ↦ 0) = 0 := by
  unfold eLZProfileNorm1D
  simp only [ENNReal.zero_rpow_of_pos hτ, zero_mul, lintegral_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.2 hτ)]

theorem eLZProfileNorm1D_const_mul {p α τ : ℝ} (hτ : 0 < τ) (a : ℝ≥0∞) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    eLZProfileNorm1D p α τ (fun t ↦ a * g t) = a * eLZProfileNorm1D p α τ g := by
  unfold eLZProfileNorm1D
  have hmeas : Measurable fun t ↦ g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) :=
    (hg.pow_const τ).mul (ENNReal.measurable_ofReal.comp (measurable_lzWeight1D p α τ))
  rw [show (∫⁻ t in Ioc (0 : ℝ) 1, (a * g t) ^ τ * ENNReal.ofReal (lzWeight1D p α τ t)) =
      a ^ τ * ∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) by
    rw [← lintegral_const_mul _ hmeas]; exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le, mul_assoc],
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hτ.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hτ.ne', ENNReal.rpow_one]

theorem eLZProfileNorm1D_const_mul_ne_top {p α τ : ℝ} (hτ : 0 < τ) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (g : ℝ → ℝ≥0∞) : eLZProfileNorm1D p α τ (fun t ↦ a * g t) = a * eLZProfileNorm1D p α τ g := by
  unfold eLZProfileNorm1D
  rw [show (∫⁻ t in Ioc (0 : ℝ) 1, (a * g t) ^ τ * ENNReal.ofReal (lzWeight1D p α τ t)) =
      a ^ τ * ∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hτ.le ha)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le, mul_assoc],
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hτ.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hτ.ne', ENNReal.rpow_one]

theorem eLZProfileNorm1D_add_le {p α τ : ℝ} (hτ : 0 < τ) {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    eLZProfileNorm1D p α τ (g₁ + g₂) ≤ ENNReal.ofReal (2 ^ max (1 / τ - 1) 0) *
        (eLZProfileNorm1D p α τ g₁ + eLZProfileNorm1D p α τ g₂) := by
  set μ : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    fun t ↦ ENNReal.ofReal (lzWeight1D p α τ t)
  have hw : Measurable fun t ↦ ENNReal.ofReal (lzWeight1D p α τ t) :=
    ENNReal.measurable_ofReal.comp (measurable_lzWeight1D p α τ)
  have hμ (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ t, g t ^ τ ∂μ = ∫⁻ t in Ioc (0 : ℝ) 1, g t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (hg.pow_const τ)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_comm _ _
  rw [eLZProfileNorm1D, eLZProfileNorm1D, eLZProfileNorm1D, ← hμ _ (hg₁.add hg₂), ← hμ _ hg₁,
    ← hμ _ hg₂]
  rcases le_or_gt 1 τ with hτ1 | hτ1
  · rw [max_eq_right (sub_nonpos.2 ((div_le_one hτ).2 hτ1)), Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]; exact ENNReal.lintegral_Lp_add_le hg₁.aemeasurable hg₂.aemeasurable hτ1
  · rw [max_eq_left (sub_nonneg.2 ((one_le_div hτ).2 hτ1.le)),
      show ENNReal.ofReal (2 ^ (1 / τ - 1)) = (2 : ℝ≥0∞) ^ (1 / τ - 1) by
        rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]]
    exact ENNReal.lintegral_Lp_add_le_of_le_one hg₁.aemeasurable hτ.le hτ1.le

theorem eLZProfileNorm1D_comp_div_const_le (p α : ℝ) {τ c : ℝ} (hτ : 0 < τ) (hc : 1 ≤ c)
    (g : ℝ → ℝ≥0∞) :
    eLZProfileNorm1D p α τ (fun t ↦ g (t / c)) ≤
      ENNReal.ofReal (c ^ (1 / p) * (1 + |Real.logb 2 c|) ^ max (-α) 0) *
        eLZProfileNorm1D p α τ g := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hci : 0 < c⁻¹ := inv_pos.2 hc0; have hci_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  set H : ℝ → ℝ≥0∞ := fun x ↦ g x ^ τ * ENNReal.ofReal ((1 + |Real.logb 2 (c * x)|) ^ (α * τ))
  have hcomp := TauCeti.setLIntegral_comp_mul_left_mul_rpow H hci measurableSet_Ioc
    (S := Ioc (0 : ℝ) c⁻¹) (T := Ioc (0 : ℝ) 1)
    (fun s ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos hci h1, mul_le_of_le_one_right hci.le h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 hci.le,
        le_of_mul_le_mul_left (h2.trans_eq (mul_one c⁻¹).symm) hci⟩⟩)
    (fun _ hs ↦ hs.1.le) (τ / p - 1)
  have hLHS : ∫⁻ t in Ioc (0 : ℝ) 1, g (t / c) ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) =
      ENNReal.ofReal (c ^ (τ / p)) *
        ∫⁻ x in Ioc (0 : ℝ) c⁻¹, H x * ENNReal.ofReal (x ^ (τ / p - 1)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun t ↦
          H (c⁻¹ * t) * ENNReal.ofReal (t ^ (τ / p - 1))) fun t _ ↦ by
        dsimp [H, lzWeight1D]; rw [inv_mul_eq_div, mul_comm c (t / c), div_mul_cancel₀ _ hc0.ne',
          mul_assoc, ← ENNReal.ofReal_mul (by positivity)],
      hcomp, show ENNReal.ofReal ((c⁻¹) ^ (-((τ / p - 1) + 1))) = ENNReal.ofReal (c ^ (τ / p)) by
        congr 1; rw [sub_add_cancel, Real.inv_rpow hc0.le, Real.rpow_neg hc0.le, inv_inv]]
  have hint_le : ∫⁻ x in Ioc (0 : ℝ) c⁻¹, H x * ENNReal.ofReal (x ^ (τ / p - 1)) ≤
      ENNReal.ofReal ((1 + |Real.logb 2 c|) ^ (max (-α) 0 * τ)) *
        ∫⁻ x in Ioc (0 : ℝ) 1, g x ^ τ * ENNReal.ofReal (lzWeight1D p α τ x) := by
    calc _ ≤ ∫⁻ x in Ioc (0 : ℝ) c⁻¹,
            ENNReal.ofReal ((1 + |Real.logb 2 c|) ^ (max (-α) 0 * τ)) *
              (g x ^ τ * ENNReal.ofReal (lzWeight1D p α τ x)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
          have hcx : c * x ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hc0 hx.1,
            (mul_le_mul_of_nonneg_left hx.2 hc0.le).trans_eq (mul_inv_cancel₀ hc0.ne')⟩
          have hcx_inv : c * x * c⁻¹ = x := by field_simp
          have hlog : (1 + |Real.logb 2 (c * x)|) ^ (α * τ) ≤
              (1 + |Real.logb 2 c|) ^ (max (-α) 0 * τ) * (1 + |Real.logb 2 x|) ^ (α * τ) := by
            by_cases hα : 0 ≤ α
            · rw [max_eq_right (neg_nonpos.2 hα), zero_mul, Real.rpow_zero, one_mul]
              have h0 := one_add_logb_le_mul hcx ⟨hci, hci_le⟩; rw [hcx_inv] at h0
              exact Real.rpow_le_rpow (by positivity) h0 (mul_nonneg hα hτ.le)
            · push Not at hα
              rw [show max (-α) 0 * τ = -(α * τ) by rw [max_eq_left (neg_nonneg.2 hα.le)]; ring]
              have h0 := one_add_logb_mul_le hcx ⟨hci, hci_le⟩
              rw [hcx_inv, Real.logb_inv, abs_neg] at h0
              have hp0 := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_one_add_logb x))
                h0 (mul_nonpos_of_nonpos_of_nonneg hα.le hτ.le)
              rw [Real.mul_rpow (by positivity) (by positivity)] at hp0
              have hinv : (1 + |Real.logb 2 c|) ^ (-(α * τ)) *
                  (1 + |Real.logb 2 c|) ^ (α * τ) = 1 := by
                rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
              calc _ = (1 + |Real.logb 2 c|) ^ (-(α * τ)) *
                      ((1 + |Real.logb 2 (c * x)|) ^ (α * τ) *
                        (1 + |Real.logb 2 c|) ^ (α * τ)) := by
                    rw [mul_left_comm _ _ ((1 + |Real.logb 2 c|) ^ (α * τ)), hinv, mul_one]
                _ ≤ _ := mul_le_mul_of_nonneg_left hp0 (by positivity)
          dsimp [H, lzWeight1D]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_left_comm (ENNReal.ofReal ((1 + |Real.logb 2 c|) ^ _)) (g x ^ τ),
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          exact (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx.1.le _)).trans_eq
            (mul_assoc _ _ _)
      _ = ENNReal.ofReal ((1 + |Real.logb 2 c|) ^ (max (-α) 0 * τ)) *
            ∫⁻ x in Ioc (0 : ℝ) c⁻¹, g x ^ τ * ENNReal.ofReal (lzWeight1D p α τ x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_right hci_le)) _
  have hprod : ∫⁻ t in Ioc (0 : ℝ) 1, g (t / c) ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) ≤
      ENNReal.ofReal ((c ^ (1 / p) * (1 + |Real.logb 2 c|) ^ max (-α) 0) ^ τ) *
        ∫⁻ x in Ioc (0 : ℝ) 1, g x ^ τ * ENNReal.ofReal (lzWeight1D p α τ x) := by
    rw [hLHS]; refine (mul_le_mul_right hint_le _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0.le,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  unfold eLZProfileNorm1D
  refine (ENNReal.rpow_le_rpow hprod (one_div_nonneg.2 hτ.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hτ.le),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hτ.le),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hτ.ne', Real.rpow_one]

theorem eLZNorm1D_congr_ae {f₁ f₂ : UnitAddCircle → ℂ} (h : f₁ =ᵐ[volume] f₂) (p α τ : ℝ) :
    eLZNorm1D f₁ p α τ = eLZNorm1D f₂ p α τ := by
  unfold eLZNorm1D
  rw [(volume : Measure UnitAddCircle).decreasingRearrangement_congr_ae
    (h.mono fun _ hx ↦ congr_arg ENorm.eNorm hx)]

theorem eLZNorm1D_mono_ae {f₁ f₂ : UnitAddCircle → ℂ} (h : ∀ᵐ x, ‖f₁ x‖ₑ ≤ ‖f₂ x‖ₑ)
    {p α τ : ℝ} (hτ : 0 ≤ τ) : eLZNorm1D f₁ p α τ ≤ eLZNorm1D f₂ p α τ :=
  eLZProfileNorm1D_mono hτ fun t _ ↦
    (volume : Measure UnitAddCircle).decreasingRearrangement_mono_ae h t

theorem eLZNorm1D_const_smul (c : ℂ) (f : UnitAddCircle → ℂ) {p α τ : ℝ} (hτ : 0 < τ) :
    eLZNorm1D (c • f) p α τ = ‖c‖ₑ * eLZNorm1D f p α τ := by
  unfold eLZNorm1D
  rw [show (volume : Measure UnitAddCircle).decreasingRearrangement (‖(c • f) ·‖ₑ) =
      fun t ↦ ‖c‖ₑ * (volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t by
    ext t; simpa [eNorm_smul] using
      (volume : Measure UnitAddCircle).decreasingRearrangement_const_mul (‖f ·‖ₑ) ‖c‖ₑ t,
    eLZProfileNorm1D_const_mul hτ ‖c‖ₑ (Measure.measurable_decreasingRearrangement _ _)]

@[simp] theorem eLZNorm1D_zero (p α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    eLZNorm1D (0 : UnitAddCircle → ℂ) p α τ = 0 := by
  simpa using eLZNorm1D_const_smul 0 (0 : UnitAddCircle → ℂ) hτ

theorem eLZNorm1D_add_le (f₁ f₂ : UnitAddCircle → ℂ) {p α τ : ℝ} (hτ : 0 < τ) :
    eLZNorm1D (f₁ + f₂) p α τ ≤
      ENNReal.ofReal (2 ^ (1 / p + max (-α) 0 + max (1 / τ - 1) 0)) *
        (eLZNorm1D f₁ p α τ + eLZNorm1D f₂ p α τ) := by
  set r₁ := (volume : Measure UnitAddCircle).decreasingRearrangement (‖f₁ ·‖ₑ)
  set r₂ := (volume : Measure UnitAddCircle).decreasingRearrangement (‖f₂ ·‖ₑ)
  have hshift : ∀ t ∈ Ioc (0 : ℝ) 1,
      (volume : Measure UnitAddCircle).decreasingRearrangement (‖(f₁ + f₂) ·‖ₑ) t ≤
        r₁ (t / 2) + r₂ (t / 2) := fun t ht ↦ by
    have h2 := (volume : Measure UnitAddCircle).decreasingRearrangement_add_le (‖f₁ ·‖ₑ) (‖f₂ ·‖ₑ)
      (by linarith [ht.1] : 0 ≤ t / 2) (by linarith [ht.1] : 0 ≤ t / 2)
    rw [show t / 2 + t / 2 = t by ring] at h2
    exact ((volume : Measure UnitAddCircle).decreasingRearrangement_mono
      (fun x ↦ eNorm_add_le (f₁ x) (f₂ x)) t).trans h2
  have h1 := (eLZProfileNorm1D_mono hτ.le hshift).trans
    (eLZProfileNorm1D_add_le (p := p) (α := α) hτ
      ((Measure.measurable_decreasingRearrangement _ _).comp (measurable_id.div_const 2))
      ((Measure.measurable_decreasingRearrangement _ _).comp (measurable_id.div_const 2)))
  have hd₁ := eLZProfileNorm1D_comp_div_const_le p α hτ one_le_two r₁
  have hd₂ := eLZProfileNorm1D_comp_div_const_le p α hτ one_le_two r₂
  have hlog2 : 1 + |Real.logb 2 2| = 2 := by
    rw [Real.logb_self_eq_one one_lt_two, abs_one]; norm_num
  rw [hlog2, ← Real.rpow_add two_pos] at hd₁ hd₂
  set C₁ := ENNReal.ofReal (2 ^ max (1 / τ - 1) 0)
  set C₂ := ENNReal.ofReal (2 ^ (1 / p + max (-α) 0))
  calc eLZNorm1D (f₁ + f₂) p α τ
      ≤ C₁ * ((eLZProfileNorm1D p α τ fun t ↦ r₁ (t / 2)) +
          eLZProfileNorm1D p α τ fun t ↦ r₂ (t / 2)) := h1
    _ ≤ C₁ * (C₂ * eLZNorm1D f₁ p α τ + C₂ * eLZNorm1D f₂ p α τ) := by
        dsimp [eLZNorm1D, r₁, r₂] at hd₁ hd₂ ⊢; gcongr
    _ = (C₁ * C₂) * (eLZNorm1D f₁ p α τ + eLZNorm1D f₂ p α τ) := by rw [← mul_add, ← mul_assoc]
    _ = _ := by
        congr 1; dsimp [C₁, C₂]
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          add_comm (max (1 / τ - 1) 0)]

theorem decreasingRearrangement_eq_zero_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ≥0∞) {t : ℝ} (ht : 1 ≤ t) :
    μ.decreasingRearrangement g t = 0 := by
  refine le_antisymm ?_ bot_le; rw [μ.decreasingRearrangement_le_iff]
  exact (measure_mono (subset_univ _)).trans (by simp [measure_univ, ht])

theorem eLZNorm1D_zero_alpha_eq_eLorentzNorm (f : UnitAddCircle → ℂ) {p τ : ℝ} (hp : 0 < p)
    (hτ : 0 < τ) :
    eLZNorm1D f p 0 τ =
      MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal τ) volume := by
  rw [MeasureTheory.eLorentzNorm_eq_lintegral_rpow f (ENNReal.ofReal_pos.2 hp).ne'
    (ENNReal.ofReal_pos.2 hτ).ne' ENNReal.ofReal_ne_top volume,
    ← setLIntegral_Ioc_eq_Ioi_of_vanish _ fun t ht ↦ by
      rw [decreasingRearrangement_eq_zero_of_one_le volume (‖f ·‖ₑ) ht, mul_zero,
        ENNReal.zero_rpow_of_pos (by simp [ENNReal.toReal_ofReal hτ.le, hτ]), zero_mul]]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hτ.le, ENNReal.toReal_ofReal hp.le]
  unfold eLZNorm1D eLZProfileNorm1D; congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le, mul_assoc,
      mul_left_comm _ ((volume : Measure UnitAddCircle).decreasingRearrangement (‖f ·‖ₑ) t ^ τ)]
    congr 1; unfold lzWeight1D
    rw [zero_mul, Real.rpow_zero, one_mul, ← ENNReal.rpow_mul, inv_mul_eq_div,
      ENNReal.ofReal_rpow_of_pos ht.1, ← ENNReal.ofReal_inv_of_pos ht.1,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← Real.rpow_neg_one,
      ← Real.rpow_add ht.1, sub_eq_add_neg]
  · simp [one_div]

private lemma lintegral_Ioc_lzWeight1D (p α τ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (lzWeight1D p α τ s) =
      ENNReal.ofReal (t ^ (τ / p)) * ∫⁻ u in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 + |Real.logb 2 (t * u)|) ^ (α * τ) * u ^ (τ / p - 1)) := by
  let H : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ (α * τ))
  have hcomp := TauCeti.setLIntegral_comp_mul_left_mul_rpow H ht measurableSet_Ioc
    (S := Ioc (0 : ℝ) t) (T := Ioc (0 : ℝ) 1)
    (fun u ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos ht h1, (mul_le_mul_of_nonneg_left h2 ht.le).trans_eq
        (mul_one t)⟩, fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 ht.le,
        le_of_mul_le_mul_left (h2.trans_eq (mul_one t).symm) ht⟩⟩) (fun _ hu ↦ hu.1.le) (τ / p - 1)
  have hstep : ∫⁻ s in Ioc (0 : ℝ) t, H s * ENNReal.ofReal (s ^ (τ / p - 1)) =
      ENNReal.ofReal (t ^ (τ / p)) *
        ∫⁻ u in Ioc (0 : ℝ) 1, H (t * u) * ENNReal.ofReal (u ^ (τ / p - 1)) := by
    rw [hcomp, ← mul_assoc, show ENNReal.ofReal (t ^ (-((τ / p - 1) + 1))) =
        ENNReal.ofReal (t ^ (-τ / p)) by congr 1; ring_nf,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
      show τ / p + -τ / p = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioc
      (g := fun s ↦ H s * ENNReal.ofReal (s ^ (τ / p - 1))) fun s _ ↦ by
        dsimp [H, lzWeight1D]; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)],
    hstep]
  congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

private lemma eLZNorm1D_indicator_uniform_bounds {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) (α : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ E : Set UnitAddCircle,
      let t := (volume E).toReal
      ENNReal.ofReal (c₁ * (t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α)) ≤
        eLZNorm1D (E.indicator 1) p α τ ∧
      eLZNorm1D (E.indicator 1) p α τ ≤
        ENNReal.ofReal (c₂ * (t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α)) := by
  have hδ : 0 < τ / p := div_pos hτ hp
  set I := ∫⁻ u in Ioc (0 : ℝ) 1,
    ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ (max α 0 * τ) * u ^ (τ / p - 1))
  set J := ∫⁻ u in Ioc (0 : ℝ) 1,
    ENNReal.ofReal ((1 + |Real.logb 2 u|) ^ (min α 0 * τ) * u ^ (τ / p - 1))
  have hI_lt : I < ∞ := lintegral_logb_rpow_lt_top hδ
  have hJ_lt : J < ∞ := lintegral_logb_rpow_lt_top hδ
  set c₁ := J.toReal ^ (1 / τ); set c₂ := I.toReal ^ (1 / τ)
  refine ⟨c₁, c₂, Real.rpow_pos_of_pos (ENNReal.toReal_pos
      (lintegral_logb_rpow_pos hδ).ne' hJ_lt.ne) _, Real.rpow_pos_of_pos (ENNReal.toReal_pos
      (lintegral_logb_rpow_pos hδ).ne' hI_lt.ne) _, fun E ↦ ?_⟩
  set t := (volume E).toReal
  have ht_le : t ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (measure_mono (subset_univ E)).trans (by simp [measure_univ]))
  have hrearr (s : ℝ) :
      (volume : Measure UnitAddCircle).decreasingRearrangement
          (‖E.indicator (1 : UnitAddCircle → ℂ) ·‖ₑ) s =
        if ENNReal.ofReal s < volume E then 1 else 0 := by
    rw [show (‖E.indicator (1 : UnitAddCircle → ℂ) ·‖ₑ) = E.indicator fun _ ↦ 1 by
      ext x; by_cases hx : x ∈ E <;> simp [hx],
      (volume : Measure UnitAddCircle).decreasingRearrangement_indicator]
  rcases eq_or_lt_of_le ENNReal.toReal_nonneg with ht0 | ht_pos
  · have hE0 : volume E = 0 := (ENNReal.toReal_eq_zero_iff _).1 ht0.symm |>.resolve_right
      (measure_ne_top volume E)
    have hint0 : ∫⁻ s in Ioc (0 : ℝ) 1,
        (volume : Measure UnitAddCircle).decreasingRearrangement
          (‖E.indicator (1 : UnitAddCircle → ℂ) ·‖ₑ) s ^ τ *
          ENNReal.ofReal (lzWeight1D p α τ s) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 0) fun s _ ↦ by
        rw [hrearr s, hE0]; simp [ENNReal.zero_rpow_of_pos hτ]]; simp
    have h0 : eLZNorm1D (E.indicator 1) p α τ = 0 := by
      rw [eLZNorm1D, eLZProfileNorm1D, hint0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hτ)]
    have ht0' : (volume E).toReal = 0 := ht0.symm
    simp only [t, ht0', Real.zero_rpow (one_div_ne_zero hp.ne'), zero_mul, mul_zero,
      ENNReal.ofReal_zero, h0, le_refl, and_self]
  · have ht_ioc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht_pos, ht_le⟩
    have hE : volume E = ENNReal.ofReal t := (ENNReal.ofReal_toReal (measure_ne_top volume E)).symm
    have hint_eq : ∫⁻ s in Ioc (0 : ℝ) 1,
        (volume : Measure UnitAddCircle).decreasingRearrangement
          (‖E.indicator (1 : UnitAddCircle → ℂ) ·‖ₑ) s ^ τ *
          ENNReal.ofReal (lzWeight1D p α τ s) =
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (lzWeight1D p α τ s) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t)).symm,
        ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s; simp only [indicator_apply, mem_Ioc, mem_Ioo]
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [hs0.not_gt]
      · rw [hrearr s, hE]; by_cases h1 : s < t
        · rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨hs0, h1.le.trans ht_le⟩ h,
            ite_eq_left_iff.2 fun h ↦ absurd ((ENNReal.ofReal_lt_ofReal_iff ht_pos).2 h1) h,
            ENNReal.one_rpow, one_mul, ite_eq_left_iff.2 fun h ↦ absurd ⟨hs0, h1⟩ h]
        · rw [ite_eq_right_iff.2 fun h ↦ absurd ((ENNReal.ofReal_lt_ofReal_iff ht_pos).1 h) h1,
            ENNReal.zero_rpow_of_pos hτ, zero_mul, ite_self,
            ite_eq_right_iff.2 fun h ↦ absurd h.2 h1]
    have hbd_upp : ∫⁻ u in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 + |Real.logb 2 (t * u)|) ^ (α * τ) * u ^ (τ / p - 1)) ≤
        ENNReal.ofReal ((1 + |Real.logb 2 t|) ^ (α * τ)) * I := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
      have hpow : (1 + |Real.logb 2 (t * u)|) ^ (α * τ) ≤
          (1 + |Real.logb 2 t|) ^ (α * τ) * (1 + |Real.logb 2 u|) ^ (max α 0 * τ) := by
        by_cases hα : 0 ≤ α
        · rw [max_eq_left hα, ← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) (one_add_logb_mul_le ht_ioc hu)
            (mul_nonneg hα hτ.le)
        · rw [max_eq_right (le_of_not_ge hα), zero_mul, Real.rpow_zero, mul_one]
          exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_one_add_logb t))
            (one_add_logb_le_mul ht_ioc hu) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) hτ.le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg hu.1.le _)).trans_eq (by ring))
    have hbd_low : ENNReal.ofReal ((1 + |Real.logb 2 t|) ^ (α * τ)) * J ≤
        ∫⁻ u in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((1 + |Real.logb 2 (t * u)|) ^ (α * τ) * u ^ (τ / p - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
      have hpow : (1 + |Real.logb 2 t|) ^ (α * τ) * (1 + |Real.logb 2 u|) ^ (min α 0 * τ) ≤
          (1 + |Real.logb 2 (t * u)|) ^ (α * τ) := by
        by_cases hα : 0 ≤ α
        · rw [min_eq_right hα, zero_mul, Real.rpow_zero, mul_one]
          exact Real.rpow_le_rpow (by positivity) (one_add_logb_le_mul ht_ioc hu)
            (mul_nonneg hα hτ.le)
        · rw [min_eq_left (le_of_not_ge hα), ← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_logb_mul_le ht_ioc hu)
            (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) hτ.le)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg hu.1.le _)).trans_eq' (by ring))
    have hrew (c : ℝ) (hc : 0 < c) (K : ℝ≥0∞) (hKc : K = ENNReal.ofReal (c ^ τ)) :
        (ENNReal.ofReal (t ^ (τ / p)) *
          (ENNReal.ofReal ((1 + |Real.logb 2 t|) ^ (α * τ)) * K)) ^ (1 / τ) =
          ENNReal.ofReal (c * (t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α)) := by
      rw [hKc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hτ.le)]
      congr 1; rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hc.le,
        show τ / p * (1 / τ) = 1 / p by field_simp, show α * τ * (1 / τ) = α by field_simp,
        show τ * (1 / τ) = 1 by field_simp, Real.rpow_one]; ring
    unfold eLZNorm1D eLZProfileNorm1D; rw [hint_eq, lintegral_Ioc_lzWeight1D p α τ ht_pos]
    constructor
    · rw [← hrew c₁ (Real.rpow_pos_of_pos (ENNReal.toReal_pos
          (lintegral_logb_rpow_pos hδ).ne' hJ_lt.ne) _) J
          (by dsimp [c₁]; rw [← Real.rpow_mul ENNReal.toReal_nonneg,
            one_div_mul_cancel hτ.ne', Real.rpow_one, ENNReal.ofReal_toReal hJ_lt.ne])]
      exact ENNReal.rpow_le_rpow (mul_le_mul_right hbd_low _) (one_div_nonneg.2 hτ.le)
    · rw [← hrew c₂ (Real.rpow_pos_of_pos (ENNReal.toReal_pos
          (lintegral_logb_rpow_pos hδ).ne' hI_lt.ne) _) I
          (by dsimp [c₂]; rw [← Real.rpow_mul ENNReal.toReal_nonneg,
            one_div_mul_cancel hτ.ne', Real.rpow_one, ENNReal.ofReal_toReal hI_lt.ne])]
      exact ENNReal.rpow_le_rpow (mul_le_mul_right hbd_upp _) (one_div_nonneg.2 hτ.le)

theorem memLZ1D_indicator {E : Set UnitAddCircle} (hE : MeasurableSet E) {p τ : ℝ}
    (hp : 0 < p) (hτ : 0 < τ) (α : ℝ) : MemLZ1D (E.indicator 1) p α τ := by
  refine ⟨aestronglyMeasurable_const.indicator hE, ?_⟩
  obtain ⟨_, c₂, _, _, hbd⟩ := eLZNorm1D_indicator_uniform_bounds hp hτ α
  exact (hbd E).2.trans_lt ENNReal.ofReal_lt_top

/-- **Fundamental function asymptotic order** of `L_{p, α, τ}(𝕋)`. -/
theorem lzNorm1D_indicator_asymp {p τ : ℝ} (hp : 1 < p) (hτ : 1 < τ) (α : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ E : Set UnitAddCircle, MeasurableSet E → 0 < (volume E).toReal →
        let t := (volume E).toReal
        c₁ * (t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α) ≤ lzNorm1D (E.indicator 1) p α τ ∧
          lzNorm1D (E.indicator 1) p α τ ≤ c₂ * (t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hτ0 : 0 < τ := zero_lt_one.trans hτ
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := eLZNorm1D_indicator_uniform_bounds hp0 hτ0 α
  refine ⟨c₁, c₂, hc₁, hc₂, fun E hE _ ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := hbd E
  have hne_top : eLZNorm1D (E.indicator 1) p α τ ≠ ∞ := (memLZ1D_indicator hE hp0 hτ0 α).2.ne
  set t := (volume E).toReal
  have hnn : 0 ≤ t ^ (1 / p) * (1 + |Real.logb 2 t|) ^ α := by positivity
  exact ⟨by have := ENNReal.toReal_mono hne_top hlow
            rwa [ENNReal.toReal_ofReal (mul_nonneg hc₁.le hnn)] at this,
         by have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupp
            rwa [ENNReal.toReal_ofReal (mul_nonneg hc₂.le hnn)] at this⟩

/-- **1D Hölder pairing on `(0, 1]`**. -/
theorem lintegral_Ioc_mul_le_eLZProfileNorm1D {q τ : ℝ} (hq : 1 < q) (hτ : 1 < τ) (β : ℝ)
    {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    let q' := q / (q - 1); let τ' := τ / (τ - 1)
    ∫⁻ t in Ioc (0 : ℝ) 1, g₁ t * g₂ t ≤
      eLZProfileNorm1D q β τ g₁ * eLZProfileNorm1D q' (-β) τ' g₂ := by
  intro q' τ'; have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hq_conj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]; refine ⟨hq, ?_⟩
    dsimp [q']; have : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'; field_simp; ring
  have hτ_conj : τ.HolderConjugate τ' := by
    rw [Real.holderConjugate_iff]; refine ⟨hτ, ?_⟩
    dsimp [τ']; have : τ - 1 ≠ 0 := sub_ne_zero.2 hτ.ne'; field_simp; ring
  have hτ'0 : 0 < τ' := hτ_conj.symm.pos
  set w₁ : ℝ → ℝ := fun t ↦ (1 + |Real.logb 2 t|) ^ β * t ^ (1 / q - 1 / τ)
  set w₂ : ℝ → ℝ := fun t ↦ (1 + |Real.logb 2 t|) ^ (-β) * t ^ (1 / q' - 1 / τ')
  have hw_m (a b c : ℝ) : Measurable fun t : ℝ ↦
      (1 + |Real.logb 2 t|) ^ a * t ^ (1 / b - 1 / c) :=
    ((measurable_const.add
      (continuous_abs.measurable.comp (Real.measurable_log.div_const _))).pow_const _).mul
      (measurable_id.pow_const _)
  have hmul_eq : ∫⁻ t in Ioc (0 : ℝ) 1, g₁ t * g₂ t =
      ∫⁻ t in Ioc (0 : ℝ) 1, (g₁ t * ENNReal.ofReal (w₁ t)) * (g₂ t * ENNReal.ofReal (w₂ t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hwp : w₁ t * w₂ t = 1 := by
      dsimp [w₁, w₂]
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
        one_mul, ← Real.rpow_add ht.1, show (1 / q - 1 / τ) + (1 / q' - 1 / τ') =
          (q⁻¹ + q'⁻¹) - (τ⁻¹ + τ'⁻¹) by simp only [one_div]; ring,
        hq_conj.inv_add_inv_eq_one, hτ_conj.inv_add_inv_eq_one, sub_self, Real.rpow_zero]
    have hofReal : ENNReal.ofReal (w₁ t) * ENNReal.ofReal (w₂ t) = 1 := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg ht.1.le _)), hwp, ENNReal.ofReal_one]
    calc g₁ t * g₂ t = (g₁ t * g₂ t) * 1 := (mul_one _).symm
      _ = (g₁ t * g₂ t) * (ENNReal.ofReal (w₁ t) * ENNReal.ofReal (w₂ t)) := by rw [hofReal]
      _ = _ := by ring
  have hw_pow (a b c : ℝ) (hc : 0 < c) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
      ENNReal.ofReal ((1 + |Real.logb 2 t|) ^ a * t ^ (1 / b - 1 / c)) ^ c =
        ENNReal.ofReal (lzWeight1D b a c t) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg ht.1.le _)) hc.le]
    congr 1; dsimp [lzWeight1D]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul ht.1.le,
      show (1 / b - 1 / c) * c = c / b - 1 by field_simp]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
    hτ_conj (hg₁.mul (ENNReal.measurable_ofReal.comp (hw_m β q τ))).aemeasurable
    (hg₂.mul (ENNReal.measurable_ofReal.comp (hw_m (-β) q' τ'))).aemeasurable
  rw [hmul_eq]; refine hholder.trans_eq ?_; congr 1
  · unfold eLZProfileNorm1D; congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hτ0.le,
        hw_pow β q τ hτ0 ht]
  · unfold eLZProfileNorm1D; congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hτ'0.le,
        hw_pow (-β) q' τ' hτ'0 ht]

theorem eLZNorm1D_const_one_lt_top {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) (α : ℝ) :
    eLZNorm1D (fun _ ↦ (1 : ℂ)) p α τ < ∞ := by
  unfold eLZNorm1D eLZProfileNorm1D
  have hle : ∫⁻ t in Ioc (0 : ℝ) 1,
      (volume : Measure UnitAddCircle).decreasingRearrangement
        (‖(fun _ : UnitAddCircle ↦ (1 : ℂ)) ·‖ₑ) t ^ τ * ENNReal.ofReal (lzWeight1D p α τ t) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((1 + |Real.logb 2 t|) ^ (α * τ) * t ^ (τ / p - 1)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
    have hrearr : (volume : Measure UnitAddCircle).decreasingRearrangement
        (‖(fun _ : UnitAddCircle ↦ (1 : ℂ)) ·‖ₑ) t ≤ 1 :=
      ((volume : Measure UnitAddCircle).decreasingRearrangement_le_essSup _ t).trans
        (essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ by simp))
    have hpow : (volume : Measure UnitAddCircle).decreasingRearrangement
        (‖(fun _ : UnitAddCircle ↦ (1 : ℂ)) ·‖ₑ) t ^ τ ≤ 1 :=
      (ENNReal.rpow_le_rpow hrearr hτ.le).trans_eq (ENNReal.one_rpow τ)
    exact (mul_le_mul_left hpow _).trans_eq (one_mul _)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hle (lintegral_logb_rpow_lt_top (div_pos hτ hp))).ne

end UnivariateLZ

end Papers.arxiv_2106_07188
