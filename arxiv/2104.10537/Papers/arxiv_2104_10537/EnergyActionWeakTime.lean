module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2104_10537.EnergyActionFubini

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2104_10537.GeneralizedCharacteristics

/-!
# Weak Temporal Derivative `H_t = 2E` via Characteristic Integration by Parts

This module proves the weak temporal derivative identity $\partial_t H = 2 E$ on $(0, \infty)^2$
for the unified Fubini representation `actionFubini` (`arXiv:2104.10537v1`,
Lemma ``) under standard Lean axioms.

Differentiating the truncated-characteristic integrals
$t \mapsto \int_{a_1}^{b_1} \min(X(\eta, t) - x, 0)\,\varphi(x, t)\,dx$ and
$t \mapsto \int_{a_1}^{b_1} \max(Y(\xi, t) - x, 0)\,\varphi(x, t)\,dx$ via
`AbsolutelyContinuousOnInterval` along generalized characteristic curves (for a.e. $\eta > 0$ and
$\xi > 0$ outside the countable `exceptionalSet`) and swapping integrals via Fubini's theorem
yields $\iint (\partial_t \varphi) H = -\iint \varphi \cdot (2 E)$ for every $C^1_c((0, \infty)^2)$
test function $\varphi$.

## Main declarations

- `integral_fderiv_time_actionFubini_eq_two_energy`: weak temporal derivative identity
  $\iint (\partial_t \varphi)\, H = -\iint \varphi \cdot (2E)$ on any box containing `tsupport φ`.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma ``, $H_t = 2 E$ (lines 1130--1193).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Absolutely Continuous Parametric Integration by Parts Helpers -/

section ACHelpers

private lemma ae_notMem_exceptional_init (ρ₀ u₀ ρ_b u_b : ℝ → ℝ)
    (hcount : (exceptionalSet ρ₀ u₀ ρ_b u_b).Countable) :
    ∀ᵐ η ∂volume, (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b := by
  have hinj : Function.Injective (fun η : ℝ ↦ (η, (0 : ℝ))) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  exact MeasureTheory.ae_iff.mpr
    (by simpa [Set.preimage] using (hcount.preimage hinj).measure_zero volume)

private lemma ae_notMem_exceptional_bdry (ρ₀ u₀ ρ_b u_b : ℝ → ℝ)
    (hcount : (exceptionalSet ρ₀ u₀ ρ_b u_b).Countable) :
    ∀ᵐ ξ ∂volume, ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b := by
  have hinj : Function.Injective (fun ξ : ℝ ↦ ((0 : ℝ), ξ)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  exact MeasureTheory.ae_iff.mpr
    (by simpa [Set.preimage] using (hcount.preimage hinj).measure_zero volume)

private lemma abs_min_zero_sub_le (r s : ℝ) : |min r 0 - min s 0| ≤ |r - s| := by
  rw [abs_le]
  constructor <;>
    (simp only [min_def]; split_ifs <;> linarith [le_abs_self (r - s), neg_abs_le (r - s)])

private lemma abs_max_zero_sub_le (r s : ℝ) : |max r 0 - max s 0| ≤ |r - s| := by
  rw [abs_le]
  constructor <;>
    (simp only [max_def]; split_ifs <;> linarith [le_abs_self (r - s), neg_abs_le (r - s)])

private lemma abs_min_zero_le_abs (r : ℝ) : |min r 0| ≤ |r| := by
  rcases le_total r 0 with h0 | h0
  · rw [min_eq_left h0]
  · rw [min_eq_right h0, abs_zero]; exact abs_nonneg _

private lemma abs_max_zero_le_abs (r : ℝ) : |max r 0| ≤ |r| := by
  rcases le_total r 0 with h0 | h0
  · rw [max_eq_right h0, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left h0]

private lemma φ_eq_zero_of_notMem_box {φ : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hsupp : tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) {x t : ℝ}
    (hnot : (x, t) ∉ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) :
    φ (x, t) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (hsupp h))

private lemma absolutelyContinuousOnInterval_integral_trunc_mul
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    {X g : ℝ → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hX_lip : ∀ t₁ ∈ Set.Icc a₂ b₂, ∀ t₂ ∈ Set.Icc a₂ b₂, |X t₁ - X t₂| ≤ K * |t₁ - t₂|)
    (hX_bd : ∀ t ∈ Set.Icc a₂ b₂, |X t| ≤ B)
    (hg_lip : ∀ r s : ℝ, |g r - g s| ≤ |r - s|)
    (hg_bd : ∀ r : ℝ, |g r| ≤ |r|) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ ∫ x in Set.Ioc a₁ b₁, g (X t - x) * φ (x, t)) a₂ b₂ := by
  let gt : ℝ → ℝ → ℝ := fun x t ↦ fderiv ℝ φ (x, t) (0, 1)
  have hgt_cont : Continuous fun p : ℝ × ℝ ↦ gt p.1 p.2 :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂).Nonempty :=
    (Set.nonempty_Icc.mpr hab₁).prod (Set.nonempty_Icc.mpr hab₂)
  obtain ⟨pφ, _, hpφ⟩ := hK_box.exists_isMaxOn hne hφ.continuous.norm.continuousOn
  obtain ⟨pgt, _, hpgt⟩ := hK_box.exists_isMaxOn hne hgt_cont.norm.continuousOn
  let Mφ : ℝ := max 0 ‖φ pφ‖
  let Mgt : ℝ := max 0 ‖gt pgt.1 pgt.2‖
  let Mtrunc : ℝ := B + max |a₁| |b₁|
  have hMtrunc : 0 ≤ Mtrunc := by positivity
  let L₀ : ℝ := (b₁ - a₁) * (K * Mφ + Mtrunc * Mgt)
  have hL₀ : 0 ≤ L₀ := by have := sub_nonneg.mpr hab₁; positivity
  refine LipschitzOnWith.absolutelyContinuousOnInterval
    (K := L₀.toNNReal) (LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_)
  rw [Set.uIcc_of_le hab₂] at ht₁ ht₂
  rw [Real.coe_toNNReal _ hL₀, Real.dist_eq, Real.dist_eq]
  have hint : ∀ t : ℝ, IntegrableOn (fun x ↦ g (X t - x) * φ (x, t)) (Set.Ioc a₁ b₁) volume := by
    intro t
    have hg_cont : Continuous g := Metric.continuous_iff.mpr fun r ε hε ↦
      ⟨ε, hε, fun s hs ↦ by
        rw [Real.dist_eq] at hs ⊢
        exact (hg_lip s r).trans_lt hs⟩
    have hc : Continuous (fun x ↦ g (X t - x) * φ (x, t)) :=
      (hg_cont.comp (continuous_const.sub continuous_id)).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← MeasureTheory.integral_sub (hint t₁) (hint t₂), ← Real.norm_eq_abs]
  have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (f := fun x ↦ g (X t₁ - x) * φ (x, t₁) - g (X t₂ - x) * φ (x, t₂))
    (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤))
    (C := K * Mφ * |t₁ - t₂| + Mtrunc * Mgt * |t₁ - t₂|) fun x hx ↦ ?_
  · rw [Real.volume_real_Ioc_of_le hab₁] at hb
    calc
      ‖∫ x in Set.Ioc a₁ b₁, (g (X t₁ - x) * φ (x, t₁) - g (X t₂ - x) * φ (x, t₂))‖
        ≤ (K * Mφ * |t₁ - t₂| + Mtrunc * Mgt * |t₁ - t₂|) * (b₁ - a₁) := hb
      _ = L₀ * |t₁ - t₂| := by dsimp only [L₀]; ring
  · rw [Real.norm_eq_abs, show g (X t₁ - x) * φ (x, t₁) - g (X t₂ - x) * φ (x, t₂) =
      (g (X t₁ - x) - g (X t₂ - x)) * φ (x, t₁) + g (X t₂ - x) * (φ (x, t₁) - φ (x, t₂)) by ring]
    have hφ_bd : |φ (x, t₁)| ≤ Mφ :=
      ((Real.norm_eq_abs _).symm.trans_le (hpφ ⟨⟨hx.1.le, hx.2⟩, ht₁⟩)).trans (le_max_right _ _)
    have hφ_diff : |φ (x, t₁) - φ (x, t₂)| ≤ Mgt * |t₁ - t₂| := by
      have hgt_int : IntervalIntegrable (fun u ↦ gt x u) volume t₂ t₁ :=
        (hgt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hftc : φ (x, t₁) - φ (x, t₂) = ∫ u in t₂..t₁, gt x u := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ φ (x, u))
          (fun u _ ↦ ?_) hgt_int).symm
        have hf := ((hφ.differentiable one_ne_zero).differentiableAt (x := (x, u))).hasFDerivAt
        simpa [gt, Function.comp_def] using
          (hf.comp u ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))).hasDerivAt
      rw [hftc, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq rfl
      have hu_Icc : u ∈ Set.Icc a₂ b₂ := by
        have hsub := Set.uIoc_subset_uIcc hu
        rw [Set.mem_uIcc] at hsub
        rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ht₂.1.trans h1, h2.trans ht₁.2⟩
        · exact ⟨ht₁.1.trans h1, h2.trans ht₂.2⟩
      have hmem : (x, u) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := ⟨⟨hx.1.le, hx.2⟩, hu_Icc⟩
      exact ((Real.norm_eq_abs _).symm.trans_le (hpgt hmem)).trans (le_max_right _ _)
    have hx_bd : |x| ≤ max |a₁| |b₁| := abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le a₁, le_max_left |a₁| |b₁|],
        by linarith [hx.2, le_abs_self b₁, le_max_right |a₁| |b₁|]⟩
    have hg_bd' : |g (X t₂ - x)| ≤ Mtrunc :=
      (hg_bd _).trans ((abs_sub _ _).trans (add_le_add (hX_bd t₂ ht₂) hx_bd))
    have hg_lip' : |g (X t₁ - x) - g (X t₂ - x)| ≤ K * |t₁ - t₂| :=
      (hg_lip _ _).trans (by
        simpa [show (X t₁ - x) - (X t₂ - x) = X t₁ - X t₂ by ring] using hX_lip t₁ ht₁ t₂ ht₂)
    calc
      |(g (X t₁ - x) - g (X t₂ - x)) * φ (x, t₁) + g (X t₂ - x) * (φ (x, t₁) - φ (x, t₂))|
        ≤ |(g (X t₁ - x) - g (X t₂ - x)) * φ (x, t₁)| + |g (X t₂ - x) * (φ (x, t₁) - φ (x, t₂))| :=
          abs_add_le _ _
      _ = |g (X t₁ - x) - g (X t₂ - x)| * |φ (x, t₁)| +
            |g (X t₂ - x)| * |φ (x, t₁) - φ (x, t₂)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (K * |t₁ - t₂|) * Mφ + Mtrunc * (Mgt * |t₁ - t₂|) :=
          add_le_add (mul_le_mul hg_lip' hφ_bd (abs_nonneg _) (by positivity))
            (mul_le_mul hg_bd' hφ_diff (abs_nonneg _) hMtrunc)
      _ = K * Mφ * |t₁ - t₂| + Mtrunc * Mgt * |t₁ - t₂| := by ring

private lemma integral_time_trunc_mul_eq_neg
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {a₁ b₁ t₀ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (ht₀b₂ : t₀ ≤ b₂)
    {X g F_v : ℝ → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hX_lip : ∀ t₁ ∈ Set.Icc t₀ b₂, ∀ t₂ ∈ Set.Icc t₀ b₂, |X t₁ - X t₂| ≤ K * |t₁ - t₂|)
    (hX_bd : ∀ t ∈ Set.Icc t₀ b₂, |X t| ≤ B)
    (hg_lip : ∀ r s : ℝ, |g r - g s| ≤ |r - s|) (hg_bd : ∀ r : ℝ, |g r| ≤ |r|)
    (hγ_t₀ : ∫ x in Set.Ioc a₁ b₁, g (X t₀ - x) * φ (x, t₀) = 0)
    (hγ_b₂ : ∫ x in Set.Ioc a₁ b₁, g (X b₂ - x) * φ (x, b₂) = 0)
    (hderiv : ∀ᵐ t, t ∈ Set.uIoc t₀ b₂ →
      HasDerivAt (fun s ↦ ∫ x in Set.Ioc a₁ b₁, g (X s - x) * φ (x, s))
        (F_v t + ∫ x in Set.Ioc a₁ b₁, g (X t - x) * fderiv ℝ φ (x, t) (0, 1)) t)
    (hi_v : IntegrableOn F_v (Set.Ioc t₀ b₂) volume) :
    (∫ t in Set.Ioc t₀ b₂,
        ∫ x in Set.Ioc a₁ b₁, g (X t - x) * fderiv ℝ φ (x, t) (0, 1)) =
      -∫ t in Set.Ioc t₀ b₂, F_v t := by
  let γ : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioc a₁ b₁, g (X t - x) * φ (x, t)
  have hγ_ac : AbsolutelyContinuousOnInterval γ t₀ b₂ :=
    absolutelyContinuousOnInterval_integral_trunc_mul hφ hab₁ ht₀b₂ hK hB hX_lip hX_bd
      hg_lip hg_bd
  have hftc := hγ_ac.integral_eq_sub_of_ae_hasDerivAt hderiv
  change ∫ t in t₀..b₂, (F_v t + ∫ x in Set.Ioc a₁ b₁, g (X t - x) * fderiv ℝ φ (x, t) (0, 1)) =
    γ b₂ - γ t₀ at hftc
  have hγ0 : γ t₀ = 0 := hγ_t₀
  have hγ1 : γ b₂ = 0 := hγ_b₂
  rw [hγ0, hγ1, sub_self] at hftc
  have hi_deriv := hγ_ac.intervalIntegrable_of_ae_hasDerivAt hderiv
  have hi_trunc : IntegrableOn
      (fun t ↦ ∫ x in Set.Ioc a₁ b₁, g (X t - x) * fderiv ℝ φ (x, t) (0, 1))
      (Set.Ioc t₀ b₂) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀b₂).mp hi_deriv).sub hi_v).congr_fun
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  rw [intervalIntegral.integral_of_le ht₀b₂, MeasureTheory.integral_add hi_v hi_trunc] at hftc
  linarith

end ACHelpers

/-! ### 2. Weak Temporal Derivative `H_t = 2E` -/

section FubiniTemporalWeak

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

private lemma integral_time_min_initCharCurve_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    (hsupp : tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) {η : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    (∫ t in Set.Ioc a₂ b₂,
        ∫ x in Set.Ioc a₁ b₁,
          min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0 * fderiv ℝ φ (x, t) (0, 1)) =
      -∫ t in Set.Ioc a₂ b₂,
        velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
          ∫ x in Set.Ioc a₁ b₁, if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0 := by
  let V := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hX_lip := lipschitzWith_initCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η
  let B := |initCharCurve ρ₀ u₀ ρ_b u_b η a₂| + V * (b₂ - a₂)
  have hB : 0 ≤ B := by have := sub_nonneg.mpr hab₂.le; positivity
  refine integral_time_trunc_mul_eq_neg hφ hab₁.le hab₂.le hV_nn hB
    (fun t₁ _ t₂ _ ↦ by
      simpa [V, Real.dist_eq, max_eq_left hV_nn] using hX_lip.dist_le_mul t₁ t₂)
    (fun t ht ↦ by
      have h1 : |initCharCurve ρ₀ u₀ ρ_b u_b η t - initCharCurve ρ₀ u₀ ρ_b u_b η a₂| ≤
          V * |t - a₂| := by
        simpa [V, Real.dist_eq, max_eq_left hV_nn] using hX_lip.dist_le_mul t a₂
      have h2 : |t - a₂| ≤ b₂ - a₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
      have h3 := abs_sub_abs_le_abs_sub (initCharCurve ρ₀ u₀ ρ_b u_b η t)
        (initCharCurve ρ₀ u₀ ρ_b u_b η a₂)
      dsimp only [B]
      linarith [mul_le_mul_of_nonneg_left h2 hV_nn])
    abs_min_zero_sub_le abs_min_zero_le_abs ?_ ?_ ?_ ?_
  · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [φ_eq_zero_of_notMem_box hsupp (fun h ↦ lt_irrefl a₂ h.2.1), mul_zero]
  · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [φ_eq_zero_of_notMem_box hsupp (fun h ↦ lt_irrefl b₂ h.2.2), mul_zero]
  · have hode := initCharCurve_ae_hasDerivAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη hnot
    have hIoc_sub : Set.uIoc a₂ b₂ ⊆ Set.Ioi 0 := by
      rw [Set.uIoc_of_le hab₂.le]; exact fun t ht ↦ ha₂.trans ht.1
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hode] with t ht ht_mem
    exact hasDerivAt_integral_min_mul hab₁.le (ht (hIoc_sub ht_mem)) hφ
  · have hm_v : Measurable (fun t ↦
        if 0 < t then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t else 0) :=
      (measurable_ite_velocity_comp_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (measurable_const.prodMk measurable_id)
    have hm_X := measurable_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    let g_if : ℝ × ℝ → ℝ := fun q ↦
      if initCharCurve ρ₀ u₀ ρ_b u_b η q.2 < q.1 then φ (q.1, q.2) else 0
    have hm_if : Measurable fun t ↦ ∫ x in Set.Ioc a₁ b₁, g_if (x, t) := by
      have hg : Measurable g_if := Measurable.ite
        (measurableSet_lt (hm_X.comp (measurable_const.prodMk measurable_snd)) measurable_fst)
        hφ.continuous.measurable measurable_const
      exact hg.stronglyMeasurable.integral_prod_left'.measurable
    have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨pφ, _, hpφ⟩ := hK_box.exists_isMaxOn
      ((Set.nonempty_Icc.mpr hab₁.le).prod (Set.nonempty_Icc.mpr hab₂.le))
      hφ.continuous.norm.continuousOn
    let Mφ := max 0 ‖φ pφ‖
    have hMφ : 0 ≤ Mφ := le_max_left _ _
    refine (integrableOn_const (C := V * (Mφ * (b₁ - a₁)))
      (hs := measure_Ioc_lt_top.ne)).mono' ((hm_v.mul hm_if).aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [g_if, ha₂.trans ht.1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
      have hv : |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t| ≤ V :=
        (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
          hub_pos hρb_bdd hub_bdd hV_nn
          (zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1) hu₀_le hub_le
          (initCharCurve_nonneg η t) (ha₂.trans ht.1)).trans_eq (max_self _)
      have hif := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (f := fun x ↦ if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0)
        (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤)) (C := Mφ) fun x hx ↦ by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact ((Real.norm_eq_abs _).symm.trans_le
            (hpφ ⟨⟨hx.1.le, hx.2⟩, ⟨ht.1.le, ht.2⟩⟩)).trans (le_max_right _ _)
        · simpa using hMφ
      rw [Real.volume_real_Ioc_of_le hab₁.le, Real.norm_eq_abs] at hif
      exact mul_le_mul hv hif (abs_nonneg _) hV_nn

private lemma integral_time_max_bdryCharCurve_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    (hsupp : tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) {ξ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    (∫ t in Set.Ioc a₂ b₂,
        ∫ x in Set.Ioc a₁ b₁,
          max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * fderiv ℝ φ (x, t) (0, 1)) =
      -∫ t in Set.Ioc a₂ b₂,
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          ∫ x in Set.Ioc a₁ b₁, if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0 := by
  by_cases hb₂ξ : b₂ ≤ ξ
  · have hzero1 : (∫ t in Set.Ioc a₂ b₂, ∫ x in Set.Ioc a₁ b₁,
        max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * fderiv ℝ φ (x, t) (0, 1)) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [bdryCharCurve_of_le ξ (ht.2.trans hb₂ξ),
        max_eq_right (by linarith [ha₁.trans hx.1]), zero_mul]
    have hzero2 : (∫ t in Set.Ioc a₂ b₂,
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          ∫ x in Set.Ioc a₁ b₁,
            if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hi0 : (∫ x in Set.Ioc a₁ b₁,
          if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0) = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          simp [bdryCharCurve_of_le ξ (ht.2.trans hb₂ξ), not_lt.mpr (ha₁.trans hx.1).le]
      rw [hi0, mul_zero]
    rw [hzero1, hzero2, neg_zero]
  have hξb₂ : ξ < b₂ := lt_of_not_ge hb₂ξ
  let t₀ := max a₂ ξ
  have ht₀b₂ : t₀ ≤ b₂ := max_le hab₂.le hξb₂.le
  have ht₀_gt_a₂ : a₂ ≤ t₀ := le_max_left a₂ ξ
  let V := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hY_lip := lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le
  let B := |bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₀| + V * (b₂ - t₀)
  have hB : 0 ≤ B := by have := sub_nonneg.mpr ht₀b₂; positivity
  have hftc_sub : (∫ t in Set.Ioc t₀ b₂,
      ∫ x in Set.Ioc a₁ b₁,
        max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * fderiv ℝ φ (x, t) (0, 1)) =
      -∫ t in Set.Ioc t₀ b₂,
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          ∫ x in Set.Ioc a₁ b₁, if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0 := by
    refine integral_time_trunc_mul_eq_neg hφ hab₁.le ht₀b₂ hV_nn hB
      (fun t₁ _ t₂ _ ↦ by
        simpa [V, Real.dist_eq, max_eq_left hV_nn] using hY_lip.dist_le_mul t₁ t₂)
      (fun t ht ↦ by
        have h1 : |bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₀| ≤
            V * |t - t₀| := by
          simpa [V, Real.dist_eq, max_eq_left hV_nn] using hY_lip.dist_le_mul t t₀
        have h2 : |t - t₀| ≤ b₂ - t₀ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
        have h3 := abs_sub_abs_le_abs_sub (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t)
          (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₀)
        dsimp only [B]
        linarith [mul_le_mul_of_nonneg_left h2 hV_nn])
      abs_max_zero_sub_le abs_max_zero_le_abs ?_ ?_ ?_ ?_
    · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rcases le_total ξ a₂ with hξa | haξ
      · rw [show t₀ = a₂ from max_eq_left hξa,
          φ_eq_zero_of_notMem_box hsupp (fun h ↦ lt_irrefl a₂ h.2.1), mul_zero]
      · rw [show t₀ = ξ from max_eq_right haξ, bdryCharCurve_self,
          max_eq_right (by linarith [ha₁.trans hx.1]), zero_mul]
    · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      rw [φ_eq_zero_of_notMem_box hsupp (fun h ↦ lt_irrefl b₂ h.2.2), mul_zero]
    · have hode := bdryCharCurve_ae_hasDerivAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hnot
      have hIoc_sub : Set.uIoc t₀ b₂ ⊆ Set.Ioi ξ := by
        rw [Set.uIoc_of_le ht₀b₂]
        exact fun t ht ↦ (le_max_right a₂ ξ).trans_lt ht.1
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hode] with t ht ht_mem
      exact hasDerivAt_integral_max_mul hab₁.le (ht (hIoc_sub ht_mem)) hφ
    · have hm_v : Measurable (fun t ↦
          if 0 ≤ ξ ∧ ξ < t then
            velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t
          else 0) :=
        (measurable_ite_velocity_comp_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
          (measurable_const.prodMk measurable_id)
      have hm_Y := measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      let g_if : ℝ × ℝ → ℝ := fun q ↦
        if q.1 < (if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ q.2 else 0) then φ (q.1, q.2) else 0
      have hm_if : Measurable fun t ↦ ∫ x in Set.Ioc a₁ b₁, g_if (x, t) := by
        have hg : Measurable g_if := Measurable.ite
          (measurableSet_lt measurable_fst (hm_Y.comp (measurable_const.prodMk measurable_snd)))
          hφ.continuous.measurable measurable_const
        exact hg.stronglyMeasurable.integral_prod_left'.measurable
      have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨pφ, _, hpφ⟩ := hK_box.exists_isMaxOn
        ((Set.nonempty_Icc.mpr hab₁.le).prod (Set.nonempty_Icc.mpr hab₂.le))
        hφ.continuous.norm.continuousOn
      let Mφ := max 0 ‖φ pφ‖
      have hMφ : 0 ≤ Mφ := le_max_left _ _
      refine (integrableOn_const (C := V * (Mφ * (b₁ - a₁)))
        (hs := measure_Ioc_lt_top.ne)).mono' ((hm_v.mul hm_if).aestronglyMeasurable.congr ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hξt : ξ < t := (le_max_right a₂ ξ).trans_lt ht.1
        simp [g_if, hξ.le, hξt]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
        have ht_pos : 0 < t := (ha₂.trans_le ht₀_gt_a₂).trans ht.1
        have hv : |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| ≤ V :=
          (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
            hub_pos hρb_bdd hub_bdd hV_nn
            (zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1) hu₀_le hub_le
            (bdryCharCurve_nonneg ξ t) ht_pos).trans_eq (max_self _)
        have hif := MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (f := fun x ↦ if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0)
          (hs := (measure_Ioc_lt_top : volume (Set.Ioc a₁ b₁) < ⊤)) (C := Mφ) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          split_ifs
          · exact ((Real.norm_eq_abs _).symm.trans_le
              (hpφ ⟨⟨hx.1.le, hx.2⟩, ⟨(ht₀_gt_a₂.trans_lt ht.1).le, ht.2⟩⟩)).trans
              (le_max_right _ _)
          · simpa using hMφ
        rw [Real.volume_real_Ioc_of_le hab₁.le, Real.norm_eq_abs] at hif
        exact mul_le_mul hv hif (abs_nonneg _) hV_nn
  have hbox_eq1 : (∫ t in Set.Ioc a₂ b₂, ∫ x in Set.Ioc a₁ b₁,
      max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * fderiv ℝ φ (x, t) (0, 1)) =
      ∫ t in Set.Ioc t₀ b₂, ∫ x in Set.Ioc a₁ b₁,
        max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * fderiv ℝ φ (x, t) (0, 1) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ht_a : t ∈ Set.Ioc a₂ b₂
    · by_cases ht_mem : t ∈ Set.Ioc t₀ b₂
      · simp [ht_a, ht_mem]
      · have ht_le_t₀ : t ≤ t₀ := by
          by_contra! hgt
          exact ht_mem ⟨hgt, ht_a.2⟩
        have ht_le_ξ : t ≤ ξ := by
          rcases le_or_gt ξ a₂ with hξa | haξ
          · exfalso; rw [show t₀ = a₂ from max_eq_left hξa] at ht_le_t₀
            exact absurd ht_a.1 (not_lt.mpr ht_le_t₀)
          · rw [show t₀ = ξ from max_eq_right haξ.le] at ht_le_t₀; exact ht_le_t₀
        rw [Set.indicator_of_mem ht_a, Set.indicator_of_notMem ht_mem]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [bdryCharCurve_of_le ξ ht_le_ξ, max_eq_right (by linarith [ha₁.trans hx.1]), zero_mul]
    · have ht_not : t ∉ Set.Ioc t₀ b₂ := fun h ↦ ht_a (Set.Ioc_subset_Ioc_left ht₀_gt_a₂ h)
      simp [ht_a, ht_not]
  have hbox_eq2 : (∫ t in Set.Ioc a₂ b₂,
      velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
        ∫ x in Set.Ioc a₁ b₁, if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0) =
      ∫ t in Set.Ioc t₀ b₂,
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          ∫ x in Set.Ioc a₁ b₁, if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ht_a : t ∈ Set.Ioc a₂ b₂
    · by_cases ht_mem : t ∈ Set.Ioc t₀ b₂
      · simp [ht_a, ht_mem]
      · have ht_le_t₀ : t ≤ t₀ := by
          by_contra! hgt
          exact ht_mem ⟨hgt, ht_a.2⟩
        have ht_le_ξ : t ≤ ξ := by
          rcases le_or_gt ξ a₂ with hξa | haξ
          · exfalso; rw [show t₀ = a₂ from max_eq_left hξa] at ht_le_t₀
            exact absurd ht_a.1 (not_lt.mpr ht_le_t₀)
          · rw [show t₀ = ξ from max_eq_right haξ.le] at ht_le_t₀; exact ht_le_t₀
        rw [Set.indicator_of_mem ht_a, Set.indicator_of_notMem ht_mem]
        have hi0 : (∫ x in Set.Ioc a₁ b₁,
            if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0) = 0 :=
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            simp [bdryCharCurve_of_le ξ ht_le_ξ, not_lt.mpr (ha₁.trans hx.1).le]
        rw [hi0, mul_zero]
    · have ht_not : t ∉ Set.Ioc t₀ b₂ := fun h ↦ ht_a (Set.Ioc_subset_Ioc_left ht₀_gt_a₂ h)
      simp [ht_a, ht_not]
  rw [hbox_eq1, hbox_eq2, hftc_sub]

/-- Weak time derivative `H_t = 2E` on any box `(a₁, b₁) × (a₂, b₂) ⊆ (0, ∞)^2` containing
`tsupport φ` for a `C¹` compactly supported test function `φ`. -/
theorem integral_fderiv_time_actionFubini_eq_two_energy {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) {a₁ b₁ a₂ b₂ R₀ T₀ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    (hsupp : tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)
    (hR₀ : b₁ + velocitySupBound u₀ u_b * b₂ ≤ R₀) (hT₀ : b₂ ≤ T₀) :
    (∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        fderiv ℝ φ p (0, 1) * actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2) =
      -∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) := by
  let V := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hV_pos : 0 < V := zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  have hR₀_nn : 0 ≤ R₀ := le_trans (by positivity) hR₀
  have hT₀_nn : 0 ≤ T₀ := (ha₂.le.trans hab₂.le).trans hT₀
  let gt : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hgt_cont : Continuous gt := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hne_box : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂).Nonempty :=
    (Set.nonempty_Icc.mpr hab₁.le).prod (Set.nonempty_Icc.mpr hab₂.le)
  obtain ⟨pφ, _, hpφ⟩ := hK_box.exists_isMaxOn hne_box hφ.continuous.norm.continuousOn
  obtain ⟨pgt, _, hpgt⟩ := hK_box.exists_isMaxOn hne_box hgt_cont.norm.continuousOn
  let Mφ := max 0 ‖φ pφ‖
  let Mgt := max 0 ‖gt pgt‖
  have hMφ : 0 ≤ Mφ := le_max_left _ _
  let μ₁ := volume.restrict (Set.Ioc a₁ b₁)
  let μ₂ := volume.restrict (Set.Ioc a₂ b₂)
  let μ := volume.restrict (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂)
  let ν₁ := volume.restrict (Set.Ioc (0 : ℝ) R₀)
  let ν₂ := volume.restrict (Set.Ioc (0 : ℝ) T₀)
  have hμ_eq : μ = μ₁.prod μ₂ := by
    dsimp only [μ, μ₁, μ₂]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure μ := by rw [hμ_eq]; infer_instance
  have : IsFiniteMeasure ν₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hY0_bd : ∀ t ∈ Set.Icc a₂ b₂, bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t ≤ V * b₂ := fun t ht ↦ by
    have hY := lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl
    have hd : |bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t - 0| ≤ V * |t - 0| := by
      simpa [V, Real.dist_eq, max_eq_left hV_nn, bdryCharCurve_self] using hY.dist_le_mul t 0
    rw [sub_zero, sub_zero, abs_of_nonneg (bdryCharCurve_nonneg 0 t),
      abs_of_nonneg (ha₂.le.trans ht.1)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left ht.2 hV_nn)
  have hm_X := measurable_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_Y := measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_vX := measurable_ite_velocity_comp_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_vY := measurable_ite_velocity_comp_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hw₁_int : Integrable (fun η ↦ ρ₀ η * u₀ η) ν₁ :=
    (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hR₀_nn).1.congr_fun
      (fun η _ ↦ mul_comm _ _) measurableSet_Ioc
  have hw₂_int : Integrable (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2) ν₂ :=
    (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hT₀_nn).1
  have hae_prod₁ : ∀ᵐ q ∂(μ.prod ν₁),
      q.1 ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ∧ q.2 ∈ Set.Ioc (0 : ℝ) R₀ := by
    have heq_m : μ.prod ν₁ =
        ((volume.prod volume).prod volume).restrict
          ((Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) ×ˢ Set.Ioc (0 : ℝ) R₀) := by
      dsimp only [μ, ν₁]
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [heq_m]
    exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
  have hae_prod₂ : ∀ᵐ q ∂(μ.prod ν₂),
      q.1 ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ ∧ q.2 ∈ Set.Ioc (0 : ℝ) T₀ := by
    have heq_m : μ.prod ν₂ =
        ((volume.prod volume).prod volume).restrict
          ((Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) ×ˢ Set.Ioc (0 : ℝ) T₀) := by
      dsimp only [μ, ν₂]
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [heq_m]
    exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
  let A₁ : (ℝ × ℝ) → ℝ → ℝ := fun p η ↦
    ρ₀ η * u₀ η * (min (initCharCurve ρ₀ u₀ ρ_b u_b η p.2 - p.1) 0 * gt p)
  let A₂ : (ℝ × ℝ) → ℝ → ℝ := fun p ξ ↦
    ρ_b ξ * u_b ξ ^ 2 * (max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2 - p.1) 0 * gt p)
  let B₁ : (ℝ × ℝ) → ℝ → ℝ := fun p η ↦
    ρ₀ η * u₀ η * (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η p.2) p.2 *
      (if initCharCurve ρ₀ u₀ ρ_b u_b η p.2 < p.1 then φ p else 0))
  let B₂ : (ℝ × ℝ) → ℝ → ℝ := fun p ξ ↦
    ρ_b ξ * u_b ξ ^ 2 * (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2) p.2 *
      (if p.1 < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2 then φ p else 0))
  have hA₁_int : Integrable (Function.uncurry A₁) (μ.prod ν₁) := by
    have hm : Measurable (Function.uncurry A₁) :=
      ((hρ₀_meas.mul hu₀_meas).comp measurable_snd).mul
        ((((hm_X.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).sub
          (measurable_fst.comp measurable_fst)).min measurable_const).mul
          (hgt_cont.measurable.comp measurable_fst))
    refine integrable_uncurry_of_bound hm.aestronglyMeasurable hw₁_int (C := b₁ * Mgt) ?_
    filter_upwards [hae_prod₁] with ⟨⟨x, t⟩, η⟩ ⟨hxt, _⟩
    have hx1 : a₁ < x := hxt.1.1
    have hx2 : x ≤ b₁ := hxt.1.2
    have ht1 : a₂ < t := hxt.2.1
    have ht2 : t ≤ b₂ := hxt.2.2
    dsimp only [A₁]
    have hmin : |min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| ≤ b₁ := by
      have hX0 : 0 ≤ initCharCurve ρ₀ u₀ ρ_b u_b η t := initCharCurve_nonneg η t
      have h1 : -b₁ ≤ min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0 :=
        le_min (by linarith [hX0, hx2]) (by linarith [ha₁, hab₁])
      exact abs_le.mpr ⟨h1, (min_le_right _ _).trans hb₁.le⟩
    have hgt' : |gt (x, t)| ≤ Mgt :=
      ((Real.norm_eq_abs _).symm.trans_le
        (hpgt ⟨⟨hx1.le, hx2⟩, ⟨ht1.le, ht2⟩⟩)).trans (le_max_right _ _)
    calc
      |ρ₀ η * u₀ η * (min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0 * gt (x, t))|
        = |ρ₀ η * u₀ η| * |min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0 * gt (x, t)| :=
          abs_mul _ _
      _ = |ρ₀ η * u₀ η| * (|min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| * |gt (x, t)|) := by
          rw [abs_mul (min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) (gt (x, t))]
      _ ≤ |ρ₀ η * u₀ η| * (b₁ * Mgt) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmin hgt' (abs_nonneg _) hb₁.le) (abs_nonneg _)
      _ = b₁ * Mgt * |ρ₀ η * u₀ η| := by ring
  have hA₂_int : Integrable (Function.uncurry A₂) (μ.prod ν₂) := by
    let g₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      ρ_b q.2 * u_b q.2 ^ 2 *
        (max ((if 0 ≤ q.2 then bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 q.1.2 else 0) - q.1.1) 0 * gt q.1)
    have hm : Measurable g₂ :=
      ((hρb_meas.mul (hub_meas.pow_const 2)).comp measurable_snd).mul
        ((((hm_Y.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).sub
          (measurable_fst.comp measurable_fst)).max measurable_const).mul
          (hgt_cont.measurable.comp measurable_fst))
    have hae_meas : AEStronglyMeasurable (Function.uncurry A₂) (μ.prod ν₂) := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_prod₂] with ⟨p, ξ⟩ ⟨_, hξ⟩
      dsimp only [Function.uncurry, g₂, A₂]
      have h0 : (if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2 else 0) =
          bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2 := by simp [hξ.1.le]
      rw [h0]
    refine integrable_uncurry_of_bound hae_meas hw₂_int (C := (V * b₂) * Mgt) ?_
    filter_upwards [hae_prod₂] with ⟨⟨x, t⟩, ξ⟩ ⟨hxt, hξ⟩
    have hx1 : a₁ < x := hxt.1.1
    have hx2 : x ≤ b₁ := hxt.1.2
    have ht1 : a₂ < t := hxt.2.1
    have ht2 : t ≤ b₂ := hxt.2.2
    dsimp only [A₂]
    have hY_le : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ≤ V * b₂ :=
      (antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd (ha₂.le.trans ht1.le) hξ.1.le).trans
        (hY0_bd t ⟨ht1.le, ht2⟩)
    have hmax : |max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| ≤ V * b₂ := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [ha₁, hx1]) (by positivity)
    have hgt' : |gt (x, t)| ≤ Mgt :=
      ((Real.norm_eq_abs _).symm.trans_le
        (hpgt ⟨⟨hx1.le, hx2⟩, ⟨ht1.le, ht2⟩⟩)).trans (le_max_right _ _)
    calc
      |ρ_b ξ * u_b ξ ^ 2 * (max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * gt (x, t))|
        = |ρ_b ξ * u_b ξ ^ 2| * |max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 * gt (x, t)| :=
          abs_mul _ _
      _ = |ρ_b ξ * u_b ξ ^ 2| *
            (|max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| * |gt (x, t)|) := by
          rw [abs_mul (max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0) (gt (x, t))]
      _ ≤ |ρ_b ξ * u_b ξ ^ 2| * ((V * b₂) * Mgt) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmax hgt' (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = V * b₂ * Mgt * |ρ_b ξ * u_b ξ ^ 2| := by ring
  have hB₁_int : Integrable (Function.uncurry B₁) (μ.prod ν₁) := by
    let g₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      ρ₀ q.2 * u₀ q.2 *
        ((if 0 < q.1.2 then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b q.2 q.1.2) q.1.2
          else 0) *
          (if initCharCurve ρ₀ u₀ ρ_b u_b q.2 q.1.2 < q.1.1 then φ q.1 else 0))
    have hm : Measurable g₁ :=
      ((hρ₀_meas.mul hu₀_meas).comp measurable_snd).mul
        ((hm_vX.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
          (Measurable.ite (measurableSet_lt
            (hm_X.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
            (measurable_fst.comp measurable_fst))
            (hφ.continuous.measurable.comp measurable_fst) measurable_const))
    have hae_meas : AEStronglyMeasurable (Function.uncurry B₁) (μ.prod ν₁) := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_prod₁] with ⟨⟨x, t⟩, η⟩ ⟨hxt, _⟩
      dsimp only [Function.uncurry, g₁, B₁]
      have h0 : (if 0 < t then
          velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t else 0) =
          velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t := by
        simp [ha₂.trans hxt.2.1]
      rw [h0]
    refine integrable_uncurry_of_bound hae_meas hw₁_int (C := V * Mφ) ?_
    filter_upwards [hae_prod₁] with ⟨⟨x, t⟩, η⟩ ⟨hxt, _⟩
    have hx1 : a₁ < x := hxt.1.1
    have hx2 : x ≤ b₁ := hxt.1.2
    have ht1 : a₂ < t := hxt.2.1
    have ht2 : t ≤ b₂ := hxt.2.2
    dsimp only [B₁]
    have hv : |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t| ≤ V :=
      (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
        hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le (initCharCurve_nonneg η t)
        (ha₂.trans ht1)).trans_eq (max_self _)
    have hif : |if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0| ≤ Mφ := by
      split_ifs
      · exact ((Real.norm_eq_abs _).symm.trans_le
          (hpφ ⟨⟨hx1.le, hx2⟩, ⟨ht1.le, ht2⟩⟩)).trans (le_max_right _ _)
      · simpa using hMφ
    calc
      |ρ₀ η * u₀ η *
          (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
            if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0)|
        = |ρ₀ η * u₀ η| *
            |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
              if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0| :=
          abs_mul _ _
      _ = |ρ₀ η * u₀ η| *
            (|velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t| *
              |if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0|) := by
          rw [abs_mul (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
            (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then φ (x, t) else 0)]
      _ ≤ |ρ₀ η * u₀ η| * (V * Mφ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hv hif (abs_nonneg _) hV_nn) (abs_nonneg _)
      _ = V * Mφ * |ρ₀ η * u₀ η| := by ring
  have hB₂_int : Integrable (Function.uncurry B₂) (μ.prod ν₂) := by
    let g₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      ρ_b q.2 * u_b q.2 ^ 2 *
        ((if 0 ≤ q.2 ∧ q.2 < q.1.2 then
            velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 q.1.2) q.1.2 else 0) *
          (if q.1.1 < (if 0 ≤ q.2 then bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 q.1.2 else 0) then φ q.1
           else 0))
    have hm : Measurable g₂ :=
      ((hρb_meas.mul (hub_meas.pow_const 2)).comp measurable_snd).mul
        ((hm_vY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
          (Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
            (hm_Y.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
            (hφ.continuous.measurable.comp measurable_fst) measurable_const))
    have hae_meas : AEStronglyMeasurable (Function.uncurry B₂) (μ.prod ν₂) := by
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hae_prod₂] with ⟨⟨x, t⟩, ξ⟩ ⟨hxt, hξ⟩
      dsimp only [Function.uncurry, g₂, B₂]
      have h0 : (if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0) =
          bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by simp [hξ.1.le]
      rw [h0]
      by_cases hξt : ξ < t
      · have hcond : (if 0 ≤ ξ ∧ ξ < t then
            velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0) =
            velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by
          simp [hξ.1.le, hξt]
        rw [hcond]
      · have htξ : t ≤ ξ := not_lt.mp hξt
        have hcond1 : (if 0 ≤ ξ ∧ ξ < t then
            velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0) = 0 := by
          simp [hξt]
        have hcond2 : ¬ x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
          rw [bdryCharCurve_of_le ξ htξ]
          exact not_lt.mpr (ha₁.trans hxt.1.1).le
        simp [hcond1, hcond2]
    refine integrable_uncurry_of_bound hae_meas hw₂_int (C := V * Mφ) ?_
    filter_upwards [hae_prod₂] with ⟨⟨x, t⟩, ξ⟩ ⟨hxt, _⟩
    have hx1 : a₁ < x := hxt.1.1
    have hx2 : x ≤ b₁ := hxt.1.2
    have ht1 : a₂ < t := hxt.2.1
    have ht2 : t ≤ b₂ := hxt.2.2
    dsimp only [B₂]
    have hv : |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| ≤ V :=
      (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
        hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le (bdryCharCurve_nonneg ξ t)
        (ha₂.trans ht1)).trans_eq (max_self _)
    have hif : |if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0| ≤ Mφ := by
      split_ifs
      · exact ((Real.norm_eq_abs _).symm.trans_le
          (hpφ ⟨⟨hx1.le, hx2⟩, ⟨ht1.le, ht2⟩⟩)).trans (le_max_right _ _)
      · simpa using hMφ
    calc
      |ρ_b ξ * u_b ξ ^ 2 *
          (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
            if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0)|
        = |ρ_b ξ * u_b ξ ^ 2| *
            |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
              if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0| :=
          abs_mul _ _
      _ = |ρ_b ξ * u_b ξ ^ 2| *
            (|velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t| *
              |if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0|) := by
          rw [abs_mul (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
            (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then φ (x, t) else 0)]
      _ ≤ |ρ_b ξ * u_b ξ ^ 2| * (V * Mφ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hv hif (abs_nonneg _) hV_nn) (abs_nonneg _)
      _ = V * Mφ * |ρ_b ξ * u_b ξ ^ 2| := by ring
  have hlhs_eq : (∫ p, gt p * actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2 ∂μ) =
      (∫ η, (∫ p, A₁ p η ∂μ) ∂ν₁) - ∫ ξ, (∫ p, A₂ p ξ ∂μ) ∂ν₂ := by
    have hA₁_left : Integrable (fun p ↦ ∫ η, A₁ p η ∂ν₁) μ := hA₁_int.integral_prod_left
    have hA₂_left : Integrable (fun p ↦ ∫ ξ, A₂ p ξ ∂ν₂) μ := hA₂_int.integral_prod_left
    have hswap_A₁ : (∫ p, (∫ η, A₁ p η ∂ν₁) ∂μ) = ∫ η, (∫ p, A₁ p η ∂μ) ∂ν₁ :=
      MeasureTheory.integral_integral_swap hA₁_int
    have hswap_A₂ : (∫ p, (∫ ξ, A₂ p ξ ∂ν₂) ∂μ) = ∫ ξ, (∫ p, A₂ p ξ ∂μ) ∂ν₂ :=
      MeasureTheory.integral_integral_swap hA₂_int
    have hsub : (∫ p, gt p * actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2 ∂μ) =
        (∫ p, (∫ η, A₁ p η ∂ν₁) ∂μ) - ∫ p, (∫ ξ, A₂ p ξ ∂ν₂) ∂μ := by
      rw [← MeasureTheory.integral_sub hA₁_left hA₂_left]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [actionFubini_def, intervalIntegral.integral_of_le hR₀_nn,
        intervalIntegral.integral_of_le hT₀_nn]
      dsimp only [ν₁, ν₂, A₁, A₂]
      rw [mul_sub, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      congr 1 <;> refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hsub, hswap_A₁, hswap_A₂]
  have h1_ibp : (∫ η, (∫ p, A₁ p η ∂μ) ∂ν₁) = -∫ η, (∫ p, B₁ p η ∂μ) ∂ν₁ := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    have hcount := countable_exceptionalSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    have hae_ex : ∀ᵐ η ∂ν₁, (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b :=
      ae_restrict_of_ae (ae_notMem_exceptional_init ρ₀ u₀ ρ_b u_b hcount)
    have hae_swap_A := (MeasureTheory.integrable_prod_iff
      (hA₁_int.swap.1)).mp hA₁_int.swap |>.1
    have hae_swap_B := (MeasureTheory.integrable_prod_iff
      (hB₁_int.swap.1)).mp hB₁_int.swap |>.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ex, hae_swap_A, hae_swap_B] with
      η hη hnot hIA hIB
    have hIA' : Integrable (fun q : ℝ × ℝ ↦ A₁ q η) (μ₁.prod μ₂) := by rwa [← hμ_eq]
    have hIB' : Integrable (fun q : ℝ × ℝ ↦ B₁ q η) (μ₁.prod μ₂) := by rwa [← hμ_eq]
    rw [hμ_eq, MeasureTheory.integral_prod_symm _ hIA',
      MeasureTheory.integral_prod_symm _ hIB']
    dsimp only [A₁, B₁]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [← mul_neg]
    congr 1
    exact integral_time_min_initCharCurve_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφ hab₁ ha₂ hab₂ hsupp hη.1 hnot
  have h2_ibp : (∫ ξ, (∫ p, A₂ p ξ ∂μ) ∂ν₂) = -∫ ξ, (∫ p, B₂ p ξ ∂μ) ∂ν₂ := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    have hcount := countable_exceptionalSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    have hae_ex : ∀ᵐ ξ ∂ν₂, ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b :=
      ae_restrict_of_ae (ae_notMem_exceptional_bdry ρ₀ u₀ ρ_b u_b hcount)
    have hae_swap_A := (MeasureTheory.integrable_prod_iff
      (hA₂_int.swap.1)).mp hA₂_int.swap |>.1
    have hae_swap_B := (MeasureTheory.integrable_prod_iff
      (hB₂_int.swap.1)).mp hB₂_int.swap |>.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ex, hae_swap_A, hae_swap_B] with
      ξ hξ hnot hIA hIB
    have hIA' : Integrable (fun q : ℝ × ℝ ↦ A₂ q ξ) (μ₁.prod μ₂) := by rwa [← hμ_eq]
    have hIB' : Integrable (fun q : ℝ × ℝ ↦ B₂ q ξ) (μ₁.prod μ₂) := by rwa [← hμ_eq]
    rw [hμ_eq, MeasureTheory.integral_prod_symm _ hIA',
      MeasureTheory.integral_prod_symm _ hIB']
    dsimp only [A₂, B₂]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [← mul_neg]
    congr 1
    exact integral_time_max_bdryCharCurve_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφ ha₁ hab₁ ha₂ hab₂ hsupp hξ.1 hnot
  have hrhs_eq : (∫ η, (∫ p, B₁ p η ∂μ) ∂ν₁) - ∫ ξ, (∫ p, B₂ p ξ ∂μ) ∂ν₂ =
      ∫ p, φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) ∂μ := by
    have hB₁_left : Integrable (fun p ↦ ∫ η, B₁ p η ∂ν₁) μ := hB₁_int.integral_prod_left
    have hB₂_left : Integrable (fun p ↦ ∫ ξ, B₂ p ξ ∂ν₂) μ := hB₂_int.integral_prod_left
    have hswap_B₁ : (∫ p, (∫ η, B₁ p η ∂ν₁) ∂μ) = ∫ η, (∫ p, B₁ p η ∂μ) ∂ν₁ :=
      MeasureTheory.integral_integral_swap hB₁_int
    have hswap_B₂ : (∫ p, (∫ ξ, B₂ p ξ ∂ν₂) ∂μ) = ∫ ξ, (∫ p, B₂ p ξ ∂μ) ∂ν₂ :=
      MeasureTheory.integral_integral_swap hB₂_int
    rw [← hswap_B₁, ← hswap_B₂, ← MeasureTheory.integral_sub hB₁_left hB₂_left]
    have hE_int : Integrable (fun p : ℝ × ℝ ↦
        φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2)) μ := by
      have hm_E := measurable_energyPotential_prod_Ioi hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      have hae_m : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2)) μ := by
        refine ((hφ.continuous.measurable.mul (hm_E.const_mul 2)).aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        simp [ha₂.trans hp.2.1]
      let I₁ := ∫ η in Set.Ioc (0 : ℝ) R₀, |ρ₀ η * u₀ η|
      let I₂ := ∫ ξ in Set.Ioc (0 : ℝ) T₀, |ρ_b ξ * u_b ξ ^ 2|
      have hI₁ : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
      have hI₂ : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
      refine (integrable_const (Mφ * (V * (I₁ + I₂))) : Integrable _ μ).mono' hae_m ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      have hp1 : 0 < p.1 := ha₁.trans hp.1.1
      have hp2 : 0 < p.2 := ha₂.trans hp.2.1
      have hE_bd : |2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ V * (I₁ + I₂) := by
        rcases le_or_gt (initPotential ρ₀ u₀ p.1 p.2) (bdryPotential ρ_b u_b p.1 p.2) with
          hle | hlt
        · rw [energyPotential_of_pos_of_le hp1 hle, show (2 : ℝ) * ((1 / 2) * _) = _ by ring]
          have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
          have hy_ub : yMin ρ₀ u₀ p.1 p.2 ≤ R₀ :=
            (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2).trans
              ((yMax_le_cutoff_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hub_bdd
                hp1.le hp.1.2 hp2.le hp.2.2).trans hR₀)
          rw [intervalIntegral.integral_of_le hy0, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          have hint_abs : IntegrableOn (fun η ↦ |ρ₀ η * u₀ η|) (Set.Ioc (0 : ℝ) R₀) volume :=
            hw₁_int.abs
          have hmono1 : (∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2),
              ‖ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η p.2) p.2‖) ≤
              ∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2), V * |ρ₀ η * u₀ η| := by
            refine MeasureTheory.integral_mono_ae
              ((intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp2 hy0).1.norm)
              ((hint_abs.mono_set (Set.Ioc_subset_Ioc_right hy_ub)).const_mul V) ?_
            filter_upwards with η
            rw [Real.norm_eq_abs, abs_mul]
            have hv : |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η p.2) p.2| ≤ V :=
              (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
                hρb_pos hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le
                (initCharCurve_nonneg η p.2) hp2).trans_eq (max_self _)
            exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_comm _ _)
          have hmono2 : (∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2), V * |ρ₀ η * u₀ η|) ≤
              V * I₁ := by
            rw [MeasureTheory.integral_const_mul]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set
              hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hy_ub h)) hV_nn
          exact (hmono1.trans hmono2).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI₂)
            hV_nn)
        · rw [energyPotential_of_bdry_lt hp1.le hlt,
            show (2 : ℝ) * (-(1 / 2) * _) = -_ by ring, abs_neg]
          have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le p.2
          have hτ_ub : tauMin ρ_b u_b p.1 p.2 ≤ T₀ :=
            ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le p.2).trans
              (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le
                hp2.le)).trans (hp.2.2.trans hT₀)
          rw [intervalIntegral.integral_of_le hτ0, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          have hint_abs : IntegrableOn (fun ξ ↦ |ρ_b ξ * u_b ξ ^ 2|) (Set.Ioc (0 : ℝ) T₀) volume :=
            hw₂_int.abs
          have hmono1 : (∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2),
              ‖ρ_b ξ * u_b ξ ^ 2 *
                velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2) p.2‖) ≤
              ∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2), V * |ρ_b ξ * u_b ξ ^ 2| := by
            refine MeasureTheory.integral_mono_ae
              ((intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp2 hτ0).1.norm)
              ((hint_abs.mono_set (Set.Ioc_subset_Ioc_right hτ_ub)).const_mul V) ?_
            filter_upwards with ξ
            rw [Real.norm_eq_abs, abs_mul]
            have hv : |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2) p.2| ≤ V :=
              (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
                hρb_pos hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le
                (bdryCharCurve_nonneg ξ p.2) hp2).trans_eq (max_self _)
            exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_comm _ _)
          have hmono2 : (∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2),
              V * |ρ_b ξ * u_b ξ ^ 2|) ≤ V * I₂ := by
            rw [MeasureTheory.integral_const_mul]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set
              hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hτ_ub h)) hV_nn
          exact (hmono1.trans hmono2).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hI₁)
            hV_nn)
      have hφ_bd : |φ p| ≤ Mφ :=
        ((Real.norm_eq_abs _).symm.trans_le
          (hpφ ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩)).trans (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hφ_bd hE_bd (abs_nonneg _) hMφ
    have hL_int : Integrable (fun p : ℝ × ℝ ↦ (∫ η, B₁ p η ∂ν₁) - ∫ ξ, B₂ p ξ ∂ν₂)
        (μ₁.prod μ₂) := by
      rw [← hμ_eq]; exact hB₁_left.sub hB₂_left
    have hR_int : Integrable (fun p : ℝ × ℝ ↦ φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2))
        (μ₁.prod μ₂) := by
      rw [← hμ_eq]; exact hE_int
    rw [hμ_eq, MeasureTheory.integral_prod_symm _ hL_int,
      MeasureTheory.integral_prod_symm _ hR_int]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hne_ae : ∀ᵐ x ∂μ₁, x ≠ equalLeft ρ₀ u₀ ρ_b u_b t :=
      ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp [ne_eq]))
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_ae] with x hx hne
    have htwo := two_mul_energyPotential_eq_fubini_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (ha₁.trans hx.1) hx.2 (ha₂.trans ht.1) hne
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hV_nn, hR₀] :
        b₁ + velocitySupBound u₀ u_b * t ≤ R₀)
      (ht.2.trans hT₀)
    rw [htwo, intervalIntegral.integral_of_le hR₀_nn, intervalIntegral.integral_of_le hT₀_nn]
    dsimp only [ν₁, ν₂, B₁, B₂]
    rw [mul_sub, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1 <;> refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; split_ifs <;> ring)
  rw [hlhs_eq, h1_ibp, h2_ibp]
  have : -∫ η, (∫ p, B₁ p η ∂μ) ∂ν₁ - -∫ ξ, (∫ p, B₂ p ξ ∂μ) ∂ν₂ =
      -((∫ η, (∫ p, B₁ p η ∂μ) ∂ν₁) - ∫ ξ, (∫ p, B₂ p ξ ∂μ) ∂ν₂) := by ring
  rw [this, hrhs_eq]

end FubiniTemporalWeak

end Papers.arxiv_2104_10537
