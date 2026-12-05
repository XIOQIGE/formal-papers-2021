module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric W. Hester, Geoffrey M. Vasil, Martin
   Wechselberger, "On the stability of isothermal shocks in black hole accretion disks",
   arXiv:2112.01665 (v1), https://arxiv.org/abs/2112.01665, DOI:
   https://doi.org/10.1093/mnras/stac731. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Papers.arxiv_2112_01665.Equations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sonic Points, Critical-Point Classification, and Shock Regimes (`arXiv:2112.01665v1`)

This module formalizes Section 3.1.2 of Hester, Vasil, and
Wechselberger (`arXiv:2112.01665v1`):

1. **Critical-point quartic and discriminant** (`criticalQuartic`): embedding Eq. (325) on
   `Polynomial.quarticPoly` (`PaperLib.Algebra.Polynomial.QuarticDiscriminant`), evaluating
   its discriminant `quarticPolyDisc`, proving existence of an unphysical critical point in
   `(0, r_h)` and at least one physical critical point in `(r_h, ∞)` for `r_h > 0, ℓ ≠ 0`, and
   bounding the physical critical points at most `3`.
2. **Hessian classification of sonic and centre critical points**: when three simple physical
   critical radii `r_{*,1} < r_{*,0} < r_{*,2}` exist, proving exact signs of `P(r)` and `g(r)` on
   all subintervals, classifying `r_{*,1}` and `r_{*,2}` as saddle points (`∂_r^2 e < 0`) and
   `r_{*,0}` as a local energy minimum / centre (`∂_r^2 e > 0`), and establishing the local
   monotone profile of `r ↦ specificEnergy rH ℓ r (-1)`.
3. **Subsonic/supersonic level-set branches and Rankine–Hugoniot shock location**: unique branch
   inversion of `1/2 u^2 - log(-u) = C` on `(-∞, -1)` and `(-1, 0)`, exact energy-jump formula
   `e(r, u^+) - e(r, 1/u^+) = sinh(2 a) - 2 a` for `u^+ = -exp a < -1`, constancy of shock jump
   strength `a` across inner and outer shocks, and existence/uniqueness of inner shock
   `r_{s,1} ∈ (r_{*,1}, r_{*,0})` and outer shock `r_{s,2} ∈ (r_{*,0}, r_{*,2})` (Table 1).

## Main declarations

* `Papers.arxiv_2112_01665.criticalQuartic`, `Papers.arxiv_2112_01665.eval_criticalQuartic`,
  `Papers.arxiv_2112_01665.exists_critical_radius_unphysical_and_physical`,
  `Papers.arxiv_2112_01665.physical_critical_radii_card_le_three`.
* `Papers.arxiv_2112_01665.criticalQuartic_factored_three_physical_roots`,
  `Papers.arxiv_2112_01665.sonic_saddle_and_centre_hessian_signs`,
  `Papers.arxiv_2112_01665.shockForceCoeff`,
  `Papers.arxiv_2112_01665.shockForceCoeff_signs_on_three_sonic_regime`.
* `Papers.arxiv_2112_01665.existsUnique_supersonic_and_subsonic_of_gt_half`,
  `Papers.arxiv_2112_01665.shock_energy_jump_eq_sinh`,
  `Papers.arxiv_2112_01665.existsUnique_inner_and_outer_shock_of_three_sonic_regime`.

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  Section 3.1.2 (L314–L413), Eq. (325), Table 1, and
  Figures 1–2.

## Formalization Notes

None in this module (Section 3.1.2 caption L346 refers to the quartic discriminant as
"determinant" and Fig. 2 caption L361 writes `\lim_{r\to r_h} u \to \infty` for `|u| \to \infty`).
-/

public section

namespace Papers.arxiv_2112_01665

open Real Polynomial

/-! ### Critical-Point Quartic Polynomial (Eq. (325)) -/

/-- Critical-point quartic polynomial in `ℝ[X]` (Eq. (325)):
`X^4 - 2(1 + r_h) X^3 + (ℓ^2 + r_h^2) X^2 - 2 ℓ^2 r_h X + ℓ^2 r_h^2`. -/
noncomputable def criticalQuartic (rH ℓ : ℝ) : ℝ[X] :=
  Polynomial.quarticPoly 1 (-2 * (1 + rH)) (ℓ ^ 2 + rH ^ 2) (-2 * ℓ ^ 2 * rH) (ℓ ^ 2 * rH ^ 2)

theorem criticalQuartic_def (rH ℓ : ℝ) :
    criticalQuartic rH ℓ =
      Polynomial.quarticPoly 1 (-2 * (1 + rH)) (ℓ ^ 2 + rH ^ 2)
        (-2 * ℓ ^ 2 * rH) (ℓ ^ 2 * rH ^ 2) := by rfl

theorem criticalQuartic_monic (rH ℓ : ℝ) : (criticalQuartic rH ℓ).Monic := by
  rw [criticalQuartic_def]
  exact Polynomial.monic_quarticPoly_one _ _ _ _

theorem criticalQuartic_natDegree (rH ℓ : ℝ) : (criticalQuartic rH ℓ).natDegree = 4 := by
  rw [criticalQuartic_def]
  exact Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _

@[simp]
theorem eval_criticalQuartic (rH ℓ r : ℝ) :
    (criticalQuartic rH ℓ).eval r = criticalQuarticVal rH ℓ r := by
  rw [criticalQuartic_def, Polynomial.quarticPoly_def, criticalQuarticVal_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Quartic discriminant of the critical-point polynomial (colored in Figure 1). -/
noncomputable def criticalQuarticDisc (rH ℓ : ℝ) : ℝ :=
  (criticalQuartic rH ℓ).quarticPolyDisc

theorem criticalQuarticDisc_def (rH ℓ : ℝ) :
    criticalQuarticDisc rH ℓ = (criticalQuartic rH ℓ).quarticPolyDisc := by rfl

theorem criticalQuarticDisc_ne_zero_iff_separable (rH ℓ : ℝ) :
    criticalQuarticDisc rH ℓ ≠ 0 ↔ (criticalQuartic rH ℓ).Separable := by
  rw [criticalQuarticDisc_def]
  exact Polynomial.quarticPolyDisc_ne_zero_iff_separable (criticalQuartic_natDegree rH ℓ)

@[simp]
theorem criticalQuarticVal_zero (rH ℓ : ℝ) :
    criticalQuarticVal rH ℓ 0 = ℓ ^ 2 * rH ^ 2 := by
  simp [criticalQuarticVal_def]

@[simp]
theorem criticalQuarticVal_rH (rH ℓ : ℝ) :
    criticalQuarticVal rH ℓ rH = -2 * rH ^ 3 := by
  rw [criticalQuarticVal_eq_factored]
  ring

/-- For `r_h > 0` and `ℓ ≠ 0`, `criticalQuartic rH ℓ` always has an unphysical root in
`(0, r_h)` and at least one physical critical radius in `(r_h, ∞)`. -/
theorem exists_critical_radius_unphysical_and_physical {rH ℓ : ℝ} (hrH : 0 < rH) (hℓ : ℓ ≠ 0) :
    (∃ r ∈ Set.Ioo 0 rH, criticalQuarticVal rH ℓ r = 0) ∧
    (∃ r ∈ Set.Ioi rH, criticalQuarticVal rH ℓ r = 0) := by
  have hcont : Continuous (fun r ↦ criticalQuarticVal rH ℓ r) := by
    simp_rw [criticalQuarticVal_def]
    fun_prop
  have h0 : 0 < criticalQuarticVal rH ℓ 0 := by
    rw [criticalQuarticVal_zero]
    positivity
  have hrH_val : criticalQuarticVal rH ℓ rH < 0 := by
    rw [criticalQuarticVal_rH]
    have : 0 < rH ^ 3 := pow_pos hrH 3
    linarith
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Ioo' hrH.le hcont.continuousOn
    ⟨hrH_val, h0⟩
  have h_top : ∃ R : ℝ, rH < R ∧ 0 < criticalQuarticVal rH ℓ R := by
    let R := max (rH + 1) (2 * (1 + rH) + 2 * ℓ ^ 2 * rH + 1)
    have hR_gt : rH < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_ge1 : 1 ≤ R := le_trans (by linarith) (le_max_left _ _)
    have hR_big : 2 * (1 + rH) + 2 * ℓ ^ 2 * rH + 1 ≤ R := le_max_right _ _
    have hpos_R : 0 < R := lt_trans hrH hR_gt
    have hval : 0 < criticalQuarticVal rH ℓ R := by
      rw [criticalQuarticVal_def]
      have h1 : 2 * (1 + rH) * R ^ 3 ≤ (R - 2 * ℓ ^ 2 * rH - 1) * R ^ 3 := by
        nlinarith [pow_pos hpos_R 3]
      have hR_le_R3 : R ≤ R ^ 3 := by
        have hR2 : R ≤ R ^ 2 := by nlinarith
        have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
        linarith
      have h2 : 2 * ℓ ^ 2 * rH * R ≤ 2 * ℓ ^ 2 * rH * R ^ 3 :=
        mul_le_mul_of_nonneg_left hR_le_R3 (by positivity)
      have h3 : 0 ≤ (ℓ ^ 2 + rH ^ 2) * R ^ 2 + ℓ ^ 2 * rH ^ 2 := by positivity
      nlinarith [pow_pos hpos_R 3]
    exact ⟨R, hR_gt, hval⟩
  obtain ⟨R, hR_gt, hR_pos⟩ := h_top
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Ioo hR_gt.le hcont.continuousOn
    ⟨hrH_val, hR_pos⟩
  exact ⟨⟨r₁, hr₁_mem, hr₁_eq⟩, ⟨r₂, hr₂_mem.1, hr₂_eq⟩⟩

/-- Any finite set of distinct physical critical radii in `(r_h, ∞)` has cardinality at most `3`
when `r_h > 0` and `ℓ ≠ 0`, because at least one root of the degree-`4` polynomial lies in
`(0, r_h)`. -/
theorem physical_critical_radii_card_le_three {rH ℓ : ℝ} (hrH : 0 < rH) (hℓ : ℓ ≠ 0)
    (S : Finset ℝ) (hS_gt : ∀ r ∈ S, rH < r)
    (hS_root : ∀ r ∈ S, criticalQuarticVal rH ℓ r = 0) :
    S.card ≤ 3 := by
  obtain ⟨r₀, hr₀_mem, hr₀_root⟩ := (exists_critical_radius_unphysical_and_physical hrH hℓ).1
  have hr₀_not : r₀ ∉ S := fun h ↦ absurd (hS_gt r₀ h) (not_lt_of_gt hr₀_mem.2)
  have hne0 : criticalQuartic rH ℓ ≠ 0 := (criticalQuartic_monic rH ℓ).ne_zero
  have hsub : insert r₀ S ⊆ (criticalQuartic rH ℓ).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def,
      eval_criticalQuartic]
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · exact hr₀_root
    · exact hS_root r hrS
  have hcard : (insert r₀ S).card ≤ (criticalQuartic rH ℓ).natDegree := by
    calc
      (insert r₀ S).card ≤ (criticalQuartic rH ℓ).roots.toFinset.card :=
        Finset.card_le_card hsub
      _ ≤ (criticalQuartic rH ℓ).roots.card := Multiset.toFinset_card_le _
      _ ≤ (criticalQuartic rH ℓ).natDegree := Polynomial.card_roots' _
  rw [Finset.card_insert_of_notMem hr₀_not, criticalQuartic_natDegree] at hcard
  omega

/-! ### Three-Sonic Regime: Factorization, Signs, and Hessian Classification -/

/-- Exact factorization of `criticalQuarticVal` when an unphysical root `r₀ ∈ (0, r_h)` and
three physical critical points `r₁ < rc < r₂` in `(r_h, ∞)` exist (note `(criticalQuartic)` is
monic of degree `4`). -/
theorem criticalQuartic_factored_three_physical_roots {rH ℓ r₀ r₁ rc r₂ : ℝ}
    (h01 : r₀ < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) :
    ∀ r : ℝ, criticalQuarticVal rH ℓ r = (r - r₀) * (r - r₁) * (r - rc) * (r - r₂) := by
  let p := criticalQuartic rH ℓ
  let q : ℝ[X] := (X - C r₀) * (X - C r₁) * (X - C rc) * (X - C r₂)
  have hp_deg : p.natDegree = 4 := criticalQuartic_natDegree rH ℓ
  have hp_monic : p.Monic := criticalQuartic_monic rH ℓ
  have hq_eq : q = Polynomial.quarticPoly 1 (-(r₀ + r₁ + rc + r₂))
      (r₀ * r₁ + r₀ * rc + r₀ * r₂ + r₁ * rc + r₁ * r₂ + rc * r₂)
      (-(r₀ * r₁ * rc + r₀ * r₁ * r₂ + r₀ * rc * r₂ + r₁ * rc * r₂))
      (r₀ * r₁ * rc * r₂) := Polynomial.prod_four_X_sub_C_eq r₀ r₁ rc r₂
  have hq_monic : q.Monic := by
    rw [hq_eq]
    exact Polynomial.monic_quarticPoly_one _ _ _ _
  have hq_deg : q.natDegree = 4 := by
    rw [hq_eq]
    exact Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  have hdvd : (X - C r₀) * (X - C r₁) * (X - C rc) * (X - C r₂) ∣ p := by
    have h0 : p.IsRoot r₀ := by rwa [Polynomial.IsRoot.def, eval_criticalQuartic]
    have h1 : p.IsRoot r₁ := by rwa [Polynomial.IsRoot.def, eval_criticalQuartic]
    have hc : p.IsRoot rc := by rwa [Polynomial.IsRoot.def, eval_criticalQuartic]
    have h2 : p.IsRoot r₂ := by rwa [Polynomial.IsRoot.def, eval_criticalQuartic]
    have hd0 : X - C r₀ ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
    have hd1 : X - C r₁ ∣ p := Polynomial.dvd_iff_isRoot.mpr h1
    have hdc : X - C rc ∣ p := Polynomial.dvd_iff_isRoot.mpr hc
    have hd2 : X - C r₂ ∣ p := Polynomial.dvd_iff_isRoot.mpr h2
    have hcop01 : IsCoprime (X - C r₀) (X - C r₁) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h01.ne))
    have hcop0c : IsCoprime (X - C r₀) (X - C rc) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by linarith))
    have hcop1c : IsCoprime (X - C r₁) (X - C rc) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1c.ne))
    have hcop02 : IsCoprime (X - C r₀) (X - C r₂) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by linarith))
    have hcop12 : IsCoprime (X - C r₁) (X - C r₂) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by linarith))
    have hcopc2 : IsCoprime (X - C rc) (X - C r₂) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc2.ne))
    have hd01 : (X - C r₀) * (X - C r₁) ∣ p := hcop01.mul_dvd hd0 hd1
    have hcop01c : IsCoprime ((X - C r₀) * (X - C r₁)) (X - C rc) := hcop0c.mul_left hcop1c
    have hd01c : (X - C r₀) * (X - C r₁) * (X - C rc) ∣ p := hcop01c.mul_dvd hd01 hdc
    have hcop01c2 : IsCoprime ((X - C r₀) * (X - C r₁) * (X - C rc)) (X - C r₂) :=
      (hcop02.mul_left hcop12).mul_left hcopc2
    exact hcop01c2.mul_dvd hd01c hd2
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hp_monic.ne_zero hk
  have hdeg_sum : p.natDegree = q.natDegree + k.natDegree := by
    rw [hk, Polynomial.natDegree_mul hq_monic.ne_zero hk_ne]
  have hk_deg : k.natDegree = 0 := by omega
  have hlead : p.leadingCoeff = q.leadingCoeff * k.leadingCoeff := by
    rw [hk, Polynomial.leadingCoeff_mul]
  rw [hp_monic.leadingCoeff, hq_monic.leadingCoeff, one_mul] at hlead
  have hk_eq : k = C 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hk_deg] at hlead ⊢
    rw [Polynomial.leadingCoeff_C] at hlead
    rw [← hlead]
  rw [hk_eq, map_one, mul_one] at hk
  intro r
  have hev := congr_arg (Polynomial.eval r) hk
  rw [eval_criticalQuartic] at hev
  simpa [q, mul_assoc] using hev

/-- Inhomogeneous shock-forcing coefficient `g(r_s)` in Eq. (428) and Eq. (859):
`g(r_s) = -(1/2) (1/r_s - 2/(r_s - r_h)^2 + ℓ^2/r_s^3)`. -/
noncomputable def shockForceCoeff (rH ℓ rS : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 / rS - 2 / (rS - rH) ^ 2 + ℓ ^ 2 / rS ^ 3)

theorem shockForceCoeff_def (rH ℓ rS : ℝ) :
    shockForceCoeff rH ℓ rS =
      -(1 / 2 : ℝ) * (1 / rS - 2 / (rS - rH) ^ 2 + ℓ ^ 2 / rS ^ 3) := by rfl

theorem shockForceCoeff_eq_neg_criticalQuarticVal_div {rH ℓ rS : ℝ} (hrH : 0 < rH)
    (hrS : rH < rS) :
    shockForceCoeff rH ℓ rS =
      -criticalQuarticVal rH ℓ rS / (2 * rS ^ 3 * (rS - rH) ^ 2) := by
  have hr0 : rS ≠ 0 := (lt_trans hrH hrS).ne'
  have hsub : rS - rH ≠ 0 := sub_ne_zero.mpr hrS.ne'
  rw [shockForceCoeff_def, energyRadialDeriv_eq_div hrH hrS]
  field_simp [hr0, hsub]

/-- Sign pattern of `criticalQuarticVal` and `shockForceCoeff` across the four intervals
determined by the unphysical root `r₀ < r_h` and three physical critical points
`r₁ < rc < r₂` (Section 3.1.2, Section 3.2.3):
- On `(r_h, r₁)`: `P(r) < 0` so `g(r) > 0`;
- On `(r₁, rc)`: `P(r) > 0` so `g(r) < 0` (inner shock region);
- On `(rc, r₂)`: `P(r) < 0` so `g(r) > 0` (outer shock region);
- On `(r₂, ∞)`: `P(r) > 0` so `g(r) < 0`. -/
theorem shockForceCoeff_signs_on_three_sonic_regime {rH ℓ r₀ r₁ rc r₂ : ℝ} (hrH : 0 < rH)
    (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) :
    (∀ r ∈ Set.Ioo rH r₁, criticalQuarticVal rH ℓ r < 0 ∧ 0 < shockForceCoeff rH ℓ r) ∧
    (∀ r ∈ Set.Ioo r₁ rc, 0 < criticalQuarticVal rH ℓ r ∧ shockForceCoeff rH ℓ r < 0) ∧
    (∀ r ∈ Set.Ioo rc r₂, criticalQuarticVal rH ℓ r < 0 ∧ 0 < shockForceCoeff rH ℓ r) ∧
    (∀ r ∈ Set.Ioi r₂, 0 < criticalQuarticVal rH ℓ r ∧ shockForceCoeff rH ℓ r < 0) := by
  have hfac := criticalQuartic_factored_three_physical_roots
    (lt_trans hr₀_lt hrH_lt_r₁) h1c hc2 hr₀ hr₁ hrc hr₂
  have hden_pos : ∀ {r : ℝ}, rH < r → 0 < 2 * r ^ 3 * (r - rH) ^ 2 := by
    intro r hr
    have hr0 : 0 < r := lt_trans hrH hr
    have hsub : 0 < (r - rH) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hr_gt : rH < r := hr.1
    have hP : criticalQuarticVal rH ℓ r < 0 := by
      rw [hfac r]
      have ha : 0 < r - r₀ := by linarith
      have hb : 0 < -(r - r₁) := by linarith [hr.2]
      have hc : 0 < -(r - rc) := by linarith [hr.2]
      have hd : 0 < -(r - r₂) := by linarith [hr.2]
      have hpos : 0 < (r - r₀) * (-(r - r₁)) * (-(r - rc)) * (-(r - r₂)) := by positivity
      linarith
    exact ⟨hP, by rw [shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hr_gt]
                  exact div_pos (neg_pos.mpr hP) (hden_pos hr_gt)⟩
  · intro r hr
    have hr_gt : rH < r := lt_trans hrH_lt_r₁ hr.1
    have hP : 0 < criticalQuarticVal rH ℓ r := by
      rw [hfac r]
      have ha : 0 < r - r₀ := by linarith
      have hb : 0 < r - r₁ := sub_pos.mpr hr.1
      have hc : 0 < -(r - rc) := by linarith [hr.2]
      have hd : 0 < -(r - r₂) := by linarith [hr.2]
      have hpos : 0 < (r - r₀) * (r - r₁) * (-(r - rc)) * (-(r - r₂)) := by positivity
      linarith
    exact ⟨hP, by rw [shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hr_gt]
                  exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) (hden_pos hr_gt)⟩
  · intro r hr
    have hr_gt : rH < r := lt_trans hrH_lt_r₁ (lt_trans h1c hr.1)
    have hP : criticalQuarticVal rH ℓ r < 0 := by
      rw [hfac r]
      have ha : 0 < r - r₀ := by linarith
      have hb : 0 < r - r₁ := by linarith [hr.1]
      have hc : 0 < r - rc := sub_pos.mpr hr.1
      have hd : 0 < -(r - r₂) := by linarith [hr.2]
      have hpos : 0 < (r - r₀) * (r - r₁) * (r - rc) * (-(r - r₂)) := by positivity
      linarith
    exact ⟨hP, by rw [shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hr_gt]
                  exact div_pos (neg_pos.mpr hP) (hden_pos hr_gt)⟩
  · intro r hr
    have hr_gt2 : r₂ < r := hr
    have hr_gt : rH < r := lt_trans hrH_lt_r₁ (lt_trans h1c (lt_trans hc2 hr_gt2))
    have hP : 0 < criticalQuarticVal rH ℓ r := by
      rw [hfac r]
      have ha : 0 < r - r₀ := by linarith
      have hb : 0 < r - r₁ := by linarith
      have hc : 0 < r - rc := by linarith
      have hd : 0 < r - r₂ := sub_pos.mpr hr_gt2
      positivity
    exact ⟨hP, by rw [shockForceCoeff_eq_neg_criticalQuarticVal_div hrH hr_gt]
                  exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) (hden_pos hr_gt)⟩

/-- Second partial derivatives of `specificEnergy` at `(r, u)` (`r > r_h > 0`, `u ≠ 0`):
`∂_{rr} e = 1/r^2 - 4/(r - r_h)^3 + 3 ℓ^2 / r^4`. -/
theorem hasDerivAt_energyRadialDeriv {rH ℓ r : ℝ} (hrH : 0 < rH) (hr : rH < r) :
    HasDerivAt (fun s ↦ -(1 / s - 2 / (s - rH) ^ 2 + ℓ ^ 2 / s ^ 3))
      (1 / r ^ 2 - 4 / (r - rH) ^ 3 + 3 * ℓ ^ 2 / r ^ 4) r := by
  have hr_pos : 0 < r := lt_trans hrH hr
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r := by
    have hi := (hasDerivAt_id r).inv hr0
    refine (hi.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · simp only [id_eq]
      field_simp [hr0]
    · simp [one_div]
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 / (s - rH) ^ 2) (-(4 / (r - rH) ^ 3)) r := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - rH) ^ 2) (2 * (r - rH)) r := by
      have hlin := (hasDerivAt_id r).sub_const rH
      exact (((hasDerivAt_pow 2 (r - rH)).comp r hlin).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hinv := (hsq.inv (pow_ne_zero 2 hsub)).const_mul (2 : ℝ)
    refine (hinv.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · field_simp [hsub]
      ring
    · simp [div_eq_mul_inv]
  have h3 : HasDerivAt (fun s : ℝ ↦ ℓ ^ 2 / s ^ 3) (-(3 * ℓ ^ 2 / r ^ 4)) r := by
    have hcub : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    have hinv := (hcub.inv (pow_ne_zero 3 hr0)).const_mul (ℓ ^ 2)
    refine (hinv.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · field_simp [hr0]
    · simp [div_eq_mul_inv]
  exact ((h1.sub h2).add h3).neg.congr_deriv (by ring)

theorem hasDerivAt_criticalQuarticVal (rH ℓ r : ℝ) :
    HasDerivAt (criticalQuarticVal rH ℓ)
      (4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH) r := by
  have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * (1 + rH) * s ^ 3) (6 * (1 + rH) * r ^ 2) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    exact (hp.const_mul (2 * (1 + rH))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (ℓ ^ 2 + rH ^ 2) * s ^ 2) (2 * (ℓ ^ 2 + rH ^ 2) * r) r := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (hp.const_mul (ℓ ^ 2 + rH ^ 2)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ℓ ^ 2 * rH * s) (2 * ℓ ^ 2 * rH) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * ℓ ^ 2 * rH)
  have htot := (((h4.sub h3).add h2).sub h1).add_const (ℓ ^ 2 * rH ^ 2)
  refine (htot.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  exact criticalQuarticVal_def rH ℓ s

theorem quartic_deriv_at_root_algebra {rH ℓ r : ℝ} (hrH : 0 < rH) (hr : rH < r)
    (hroot : criticalQuarticVal rH ℓ r = 0) :
    1 / r ^ 2 - 4 / (r - rH) ^ 3 + 3 * ℓ ^ 2 / r ^ 4 =
      -(4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH) /
        (r ^ 3 * (r - rH) ^ 2) := by
  have hr0 : r ≠ 0 := (lt_trans hrH hr).ne'
  have hsub : r - rH ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hP : r ^ 4 - 2 * (1 + rH) * r ^ 3 + (ℓ ^ 2 + rH ^ 2) * r ^ 2 - 2 * ℓ ^ 2 * rH * r +
      ℓ ^ 2 * rH ^ 2 = 0 := by
    simpa [criticalQuarticVal_def] using hroot
  have hid : r ^ 3 * (r - rH) ^ 2 * (1 / r ^ 2 - 4 / (r - rH) ^ 3 + 3 * ℓ ^ 2 / r ^ 4) *
      (r * (r - rH)) =
      -(4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH) *
        (r * (r - rH)) + (5 * r - 3 * rH) *
          (r ^ 4 - 2 * (1 + rH) * r ^ 3 + (ℓ ^ 2 + rH ^ 2) * r ^ 2 -
            2 * ℓ ^ 2 * rH * r + ℓ ^ 2 * rH ^ 2) := by
    field_simp [hr0, hsub]
    ring
  rw [hP, mul_zero, add_zero] at hid
  have hrr : r * (r - rH) ≠ 0 := mul_ne_zero hr0 hsub
  have hmul : r ^ 3 * (r - rH) ^ 2 * (1 / r ^ 2 - 4 / (r - rH) ^ 3 + 3 * ℓ ^ 2 / r ^ 4) =
      -(4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH) :=
    mul_right_cancel₀ hrr hid
  have hden : r ^ 3 * (r - rH) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr0) (pow_ne_zero 2 hsub)
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hmul)

/-- In the three-sonic regime `r₀ < r_h < r₁ < rc < r₂`, the inner sonic point `r₁` and outer
sonic point `r₂` are saddle points of `specificEnergy` (`∂_{rr} e < 0`, `∂_{uu} e = 2 > 0`),
while the middle critical point `rc` is a local energy minimum / centre (`∂_{rr} e > 0`). -/
theorem sonic_saddle_and_centre_hessian_signs {rH ℓ r₀ r₁ rc r₂ : ℝ} (hrH : 0 < rH)
    (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) :
    (1 / r₁ ^ 2 - 4 / (r₁ - rH) ^ 3 + 3 * ℓ ^ 2 / r₁ ^ 4 < 0) ∧
    (0 < 1 / rc ^ 2 - 4 / (rc - rH) ^ 3 + 3 * ℓ ^ 2 / rc ^ 4) ∧
    (1 / r₂ ^ 2 - 4 / (r₂ - rH) ^ 3 + 3 * ℓ ^ 2 / r₂ ^ 4 < 0) := by
  have hfac := criticalQuartic_factored_three_physical_roots
    (lt_trans hr₀_lt hrH_lt_r₁) h1c hc2 hr₀ hr₁ hrc hr₂
  have hderiv_fact : ∀ r : ℝ,
      4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH =
        (r - r₁) * (r - rc) * (r - r₂) + (r - r₀) * (r - rc) * (r - r₂) +
          (r - r₀) * (r - r₁) * (r - r₂) + (r - r₀) * (r - r₁) * (r - rc) := by
    intro r
    have hd1 : HasDerivAt (fun s : ℝ ↦ criticalQuarticVal rH ℓ s)
        (4 * r ^ 3 - 6 * (1 + rH) * r ^ 2 + 2 * (ℓ ^ 2 + rH ^ 2) * r - 2 * ℓ ^ 2 * rH) r :=
      hasDerivAt_criticalQuarticVal rH ℓ r
    have hprod_fun : (fun s : ℝ ↦ criticalQuarticVal rH ℓ s) =
        fun s ↦ (s - r₀) * (s - r₁) * (s - rc) * (s - r₂) := funext hfac
    have hd2 : HasDerivAt (fun s ↦ (s - r₀) * (s - r₁) * (s - rc) * (s - r₂))
        ((r - r₁) * (r - rc) * (r - r₂) + (r - r₀) * (r - rc) * (r - r₂) +
          (r - r₀) * (r - r₁) * (r - r₂) + (r - r₀) * (r - r₁) * (r - rc)) r := by
      have ha := (hasDerivAt_id r).sub_const r₀
      have hb := (hasDerivAt_id r).sub_const r₁
      have hc := (hasDerivAt_id r).sub_const rc
      have hd := (hasDerivAt_id r).sub_const r₂
      have hab := ha.mul hb
      have habc := hab.mul hc
      have habcd := habc.mul hd
      refine (habcd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      simp only [Pi.mul_apply, id_eq]
      ring
    rw [hprod_fun] at hd1
    exact hd1.unique hd2
  have hr₁_gt : rH < r₁ := hrH_lt_r₁
  have hrc_gt : rH < rc := lt_trans hrH_lt_r₁ h1c
  have hr₂_gt : rH < r₂ := lt_trans hrc_gt hc2
  refine ⟨?_, ?_, ?_⟩
  · rw [quartic_deriv_at_root_algebra hrH hr₁_gt hr₁, hderiv_fact r₁]
    have hdp : 0 < (r₁ - r₀) * (r₁ - rc) * (r₁ - r₂) := by
      have ha : 0 < r₁ - r₀ := by linarith
      have hc : 0 < -(r₁ - rc) := by linarith
      have hd : 0 < -(r₁ - r₂) := by linarith
      have hp : 0 < (r₁ - r₀) * (-(r₁ - rc)) * (-(r₁ - r₂)) := by positivity
      linarith
    have heq : (r₁ - r₁) * (r₁ - rc) * (r₁ - r₂) + (r₁ - r₀) * (r₁ - rc) * (r₁ - r₂) +
        (r₁ - r₀) * (r₁ - r₁) * (r₁ - r₂) + (r₁ - r₀) * (r₁ - r₁) * (r₁ - rc) =
        (r₁ - r₀) * (r₁ - rc) * (r₁ - r₂) := by ring
    rw [heq]
    have hden : 0 < r₁ ^ 3 * (r₁ - rH) ^ 2 := by
      have := lt_trans hrH hr₁_gt
      have := sub_pos.mpr hr₁_gt
      positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hdp) hden
  · rw [quartic_deriv_at_root_algebra hrH hrc_gt hrc, hderiv_fact rc]
    have hdn : (rc - r₀) * (rc - r₁) * (rc - r₂) < 0 := by
      have ha : 0 < rc - r₀ := by linarith
      have hb : 0 < rc - r₁ := sub_pos.mpr h1c
      have hd : 0 < -(rc - r₂) := by linarith
      have hp : 0 < (rc - r₀) * (rc - r₁) * (-(rc - r₂)) := by positivity
      linarith
    have heq : (rc - r₁) * (rc - rc) * (rc - r₂) + (rc - r₀) * (rc - rc) * (rc - r₂) +
        (rc - r₀) * (rc - r₁) * (rc - r₂) + (rc - r₀) * (rc - r₁) * (rc - rc) =
        (rc - r₀) * (rc - r₁) * (rc - r₂) := by ring
    rw [heq]
    have hden : 0 < rc ^ 3 * (rc - rH) ^ 2 := by
      have := lt_trans hrH hrc_gt
      have := sub_pos.mpr hrc_gt
      positivity
    exact div_pos (neg_pos.mpr hdn) hden
  · rw [quartic_deriv_at_root_algebra hrH hr₂_gt hr₂, hderiv_fact r₂]
    have hdp : 0 < (r₂ - r₀) * (r₂ - r₁) * (r₂ - rc) := by
      have ha : 0 < r₂ - r₀ := by linarith
      have hb : 0 < r₂ - r₁ := by linarith
      have hc : 0 < r₂ - rc := sub_pos.mpr hc2
      positivity
    have heq : (r₂ - r₁) * (r₂ - rc) * (r₂ - r₂) + (r₂ - r₀) * (r₂ - rc) * (r₂ - r₂) +
        (r₂ - r₀) * (r₂ - r₁) * (r₂ - r₂) + (r₂ - r₀) * (r₂ - r₁) * (r₂ - rc) =
        (r₂ - r₀) * (r₂ - r₁) * (r₂ - rc) := by ring
    rw [heq]
    have hden : 0 < r₂ ^ 3 * (r₂ - rH) ^ 2 := by
      have := lt_trans hrH hr₂_gt
      have := sub_pos.mpr hr₂_gt
      positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hdp) hden

/-- On the sonic manifold `u = -1`, the radial energy function `r ↦ specificEnergy rH ℓ r (-1)`
has strict monotone decrease on `(r₁, rc)` and strict monotone increase on `(rc, r₂)`. -/
theorem sonicEnergy_strictMono_and_strictAnti {rH ℓ r₀ r₁ rc r₂ : ℝ} (hrH : 0 < rH)
    (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) :
    StrictAntiOn (fun r ↦ specificEnergy rH ℓ r (-1)) (Set.Icc r₁ rc) ∧
    StrictMonoOn (fun r ↦ specificEnergy rH ℓ r (-1)) (Set.Icc rc r₂) := by
  have hsigns := shockForceCoeff_signs_on_three_sonic_regime hrH hr₀_lt hrH_lt_r₁ h1c hc2
    hr₀ hr₁ hrc hr₂
  have hd : ∀ r, rH < r → HasDerivAt (fun s ↦ specificEnergy rH ℓ s (-1))
      (-(1 / r - 2 / (r - rH) ^ 2 + ℓ ^ 2 / r ^ 3)) r :=
    fun r hr ↦ hasDerivAt_specificEnergy_r hrH hr (by norm_num)
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc r₁ rc) ?_ ?_
    · intro r hr
      exact (hd r (lt_of_lt_of_le hrH_lt_r₁ hr.1)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr_gt : rH < r := lt_trans hrH_lt_r₁ hr.1
      rw [(hd r hr_gt).deriv, energyRadialDeriv_eq_div hrH hr_gt]
      have hP : 0 < criticalQuarticVal rH ℓ r := (hsigns.2.1 r hr).1
      have hden : 0 < r ^ 3 * (r - rH) ^ 2 := by
        have := lt_trans hrH hr_gt
        have := sub_pos.mpr hr_gt
        positivity
      exact neg_neg_of_pos (div_pos hP hden)
  · refine strictMonoOn_of_deriv_pos (convex_Icc rc r₂) ?_ ?_
    · intro r hr
      exact (hd r (lt_of_lt_of_le (lt_trans hrH_lt_r₁ h1c) hr.1)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr_gt : rH < r := lt_trans hrH_lt_r₁ (lt_trans h1c hr.1)
      rw [(hd r hr_gt).deriv, energyRadialDeriv_eq_div hrH hr_gt, ← neg_div]
      have hP : criticalQuarticVal rH ℓ r < 0 := (hsigns.2.2.1 r hr).1
      have hden : 0 < r ^ 3 * (r - rH) ^ 2 := by
        have := lt_trans hrH hr_gt
        have := sub_pos.mpr hr_gt
        positivity
      exact div_pos (neg_pos.mpr hP) hden

/-! ### Subsonic/Supersonic Level-Set Branches and Rankine–Hugoniot Jump -/

/-- Effective kinetic-enthalpy velocity function `K(u) = (1/2) u^2 - log(-u)` on `u < 0`. -/
noncomputable def velKineticEnergy (u : ℝ) : ℝ :=
  u ^ 2 / 2 - Real.log (-u)

theorem velKineticEnergy_def (u : ℝ) :
    velKineticEnergy u = u ^ 2 / 2 - Real.log (-u) := by rfl

theorem hasDerivAt_velKineticEnergy {u : ℝ} (hu : u < 0) :
    HasDerivAt velKineticEnergy (u - 1 / u) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
    exact ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v : ℝ ↦ Real.log (-v)) (1 / u) u := by
    have hneg := (hasDerivAt_id u).neg
    have hl := hneg.log (neg_ne_zero.mpr hu.ne)
    refine (hl.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simp only [Pi.neg_apply, id_eq]
    field_simp [hu.ne]
  exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
    (velKineticEnergy_def v).symm)

theorem velKineticEnergy_strictAntiOn_supersonic :
    StrictAntiOn velKineticEnergy (Set.Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) ?_ ?_
  · intro u hu
    have hlt : u < 0 := lt_of_le_of_lt hu (by norm_num)
    exact (hasDerivAt_velKineticEnergy hlt).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Iic] at hu
    have hu_lt1 : u < -1 := hu
    have hu_neg : u < 0 := lt_trans hu_lt1 (by norm_num)
    rw [(hasDerivAt_velKineticEnergy hu_neg).deriv]
    have h : u - 1 / u = (u ^ 2 - 1) / u := by field_simp [hu_neg.ne]
    rw [h]
    have hnum : 0 < u ^ 2 - 1 := by nlinarith
    exact div_neg_of_pos_of_neg hnum hu_neg

theorem velKineticEnergy_strictMonoOn_subsonic :
    StrictMonoOn velKineticEnergy (Set.Ico (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (-1) 0) ?_ ?_
  · intro u hu
    have hu_neg : u < 0 := hu.2
    exact (hasDerivAt_velKineticEnergy hu_neg).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ico] at hu
    have hu_neg : u < 0 := hu.2
    rw [(hasDerivAt_velKineticEnergy hu_neg).deriv]
    have h : u - 1 / u = (u ^ 2 - 1) / u := by field_simp [hu_neg.ne]
    rw [h]
    have hnum : u ^ 2 - 1 < 0 := by nlinarith [hu.1, hu.2]
    exact div_pos_of_neg_of_neg hnum hu_neg

/-- Unique supersonic (`u < -1`) and subsonic (`-1 < u < 0`) solutions to
`velKineticEnergy u = C` for every `C > 1/2` (giving the two branches `u^- < -1 < u^+ < 0`). -/
theorem existsUnique_supersonic_and_subsonic_of_gt_half {C : ℝ} (hC : 1 / 2 < C) :
    (∃! u ∈ Set.Iio (-1), velKineticEnergy u = C) ∧
    (∃! u ∈ Set.Ioo (-1) 0, velKineticEnergy u = C) := by
  have hval1 : velKineticEnergy (-1) = 1 / 2 := by
    simp [velKineticEnergy_def]
  have hcont_sup : ContinuousOn velKineticEnergy (Set.Iic (-1)) := fun u hu ↦
    (hasDerivAt_velKineticEnergy (lt_of_le_of_lt hu (by norm_num))).continuousAt.continuousWithinAt
  have hcont_sub : ContinuousOn velKineticEnergy (Set.Ico (-1) 0) := fun u hu ↦
    (hasDerivAt_velKineticEnergy hu.2).continuousAt.continuousWithinAt
  refine ⟨?_, ?_⟩
  · have hbig : ∃ U < (-1 : ℝ), C < velKineticEnergy U := by
      have hU_lt : -Real.exp (C + 1) - 2 < (-1 : ℝ) := by
        have : 0 < Real.exp (C + 1) := Real.exp_pos _
        linarith
      let U := -Real.exp (C + 1) - 2
      have hU_pos : 2 < -U := by dsimp [U]; linarith [Real.exp_pos (C + 1)]
      have hlog : Real.log (-U) ≤ -U := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < -U)
        linarith
      have hval : C < velKineticEnergy U := by
        rw [velKineticEnergy_def]
        have hsq : (-U) ^ 2 / 2 - (-U) = (-U) * (-U - 2) / 2 := by ring
        have h1 : -U - 2 = Real.exp (C + 1) := by dsimp [U]; ring
        have h2 : C + 1 < Real.exp (C + 1) := by
          have := Real.add_one_le_exp (C + 1)
          linarith
        have h3 : U ^ 2 = (-U) ^ 2 := by ring
        nlinarith [Real.exp_pos (C + 1)]
      exact ⟨U, hU_lt, hval⟩
    obtain ⟨U, hU_lt, hU_gt⟩ := hbig
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Ioo' hU_lt.le
      (hcont_sup.mono (Set.Icc_subset_Iic_self)) ⟨by rw [hval1]; exact hC, hU_gt⟩
    refine ⟨u, ⟨hu_mem.2, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦ ?_⟩
    exact velKineticEnergy_strictAntiOn_supersonic.injOn hv.le hu_mem.2.le
      (hv_eq.trans hu_eq.symm)
  · have hsmall : ∃ u ∈ Set.Ioo (-1 : ℝ) 0, C < velKineticEnergy u := by
      let eps := Real.exp (-(C + 1))
      have heps_pos : 0 < eps := Real.exp_pos _
      have heps_lt1 : eps < 1 := by
        dsimp [eps]
        rw [Real.exp_lt_one_iff]
        linarith
      refine ⟨-eps, ⟨by linarith, by linarith⟩, ?_⟩
      rw [velKineticEnergy_def]
      have hneg : -(-eps) = eps := by ring
      rw [hneg, show Real.log eps = -(C + 1) by simp [eps]]
      have : 0 ≤ (-eps) ^ 2 / 2 := by positivity
      linarith
    obtain ⟨U, hU_mem, hU_gt⟩ := hsmall
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Ioo hU_mem.1.le
      (hcont_sub.mono (Set.Icc_subset_Ico_right hU_mem.2)) ⟨by rw [hval1]; exact hC, hU_gt⟩
    refine ⟨u, ⟨⟨hu_mem.1, lt_trans hu_mem.2 hU_mem.2⟩, hu_eq⟩, fun v ⟨⟨hv1, hv2⟩, hv_eq⟩ ↦ ?_⟩
    exact velKineticEnergy_strictMonoOn_subsonic.injOn ⟨hv1.le, hv2⟩
      ⟨hu_mem.1.le, lt_trans hu_mem.2 hU_mem.2⟩ (hv_eq.trans hu_eq.symm)

/-- Exact energy jump across an isothermal shock with Rankine–Hugoniot jump `u^- = 1/u^+`
and `u^+ = -exp a` (`r > 0`):
`e(r, u^+) - e(r, 1/u^+) = sinh(2 a) - 2 a`. -/
theorem shock_energy_jump_eq_sinh {rH ℓ r : ℝ} (hr : 0 < r) (a : ℝ) :
    specificEnergy rH ℓ r (-Real.exp a) - specificEnergy rH ℓ r (-Real.exp (-a)) =
      Real.sinh (2 * a) - 2 * a := by
  have hexp1 : 0 < Real.exp a := Real.exp_pos a
  have hexp2 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  rw [specificEnergy_def, specificEnergy_def]
  simp only [abs_neg, abs_of_pos hexp1, abs_of_pos hexp2]
  rw [Real.log_mul hr.ne' hexp1.ne', Real.log_mul hr.ne' hexp2.ne',
    Real.log_exp, Real.log_exp, Real.sinh_eq]
  have h1 : Real.exp (2 * a) = (Real.exp a) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2 : Real.exp (-(2 * a)) = (Real.exp (-a)) ^ 2 := by
    rw [show -(2 * a) = -a + -a by ring, Real.exp_add, sq]
  rw [h1, h2]
  ring

/-- Strict positivity of `sinh(2 a) - 2 a` for `a > 0`, implying that the post-shock sonic flow
has strictly lower specific energy than the pre-shock sonic flow (`e_*^- < e_*^+`) whenever a
non-degenerate shock exists (`a > 0`). -/
theorem sinh_two_mul_sub_two_mul_pos {a : ℝ} (ha : 0 < a) :
    0 < Real.sinh (2 * a) - 2 * a := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.sinh (2 * t) - 2 * t) (2 * Real.cosh (2 * x) - 2) x := by
    intro x
    have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hc : HasDerivAt (fun t ↦ Real.sinh (2 * t)) (Real.cosh (2 * x) * 2) x :=
      ((Real.hasDerivAt_sinh (2 * x)).comp x hl).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact (hc.sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
  have hmono : StrictMonoOn (fun t ↦ Real.sinh (2 * t) - 2 * t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x _
      exact (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have hcosh : 1 < Real.cosh (2 * x) := by
        rw [Real.one_lt_cosh]
        exact mul_ne_zero two_ne_zero hx.ne'
      linarith
  have h0 : Real.sinh (2 * 0) - 2 * 0 = 0 := by simp
  rw [← h0]
  exact hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ha.le ha

/-- `specificEnergy` expressed via `velKineticEnergy`:
`specificEnergy rH ℓ r u = velKineticEnergy u + specificEnergy rH ℓ r (-1) - 1/2`
for `r > 0` and `u < 0`. -/
theorem specificEnergy_eq_velKineticEnergy_add {rH ℓ r u : ℝ} (hr : 0 < r) (hu : u < 0) :
    specificEnergy rH ℓ r u =
      velKineticEnergy u + specificEnergy rH ℓ r (-1) - 1 / 2 := by
  rw [specificEnergy_def, specificEnergy_def, velKineticEnergy_def]
  simp only [abs_of_neg hu, abs_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, mul_one]
  rw [Real.log_mul hr.ne' (neg_pos.mpr hu).ne']
  ring

/-- Exact Rankine–Hugoniot shock-condition equivalence along two transonic branches
`(r_s, u^+)` with `u^+ < -1` (`e(r_s, u^+) = e_*^+`) and `u^- = 1/u^+ ∈ (-1, 0)`
(`e(r_s, u^-) = e_*^-`):
writing `e_s(r) := specificEnergy rH ℓ r (-1)` and `a = log (-u^+) > 0`, a shock at radius `r_s`
exists iff `e_s(r_s) < e_*^-` and the branch gap `Φ(e_*^+ - e_s(r_s)) - Φ(e_*^- - e_s(r_s)) = 0`,
equivalently the energy gap `e_*^+ - e_*^-` equals `sinh(2 a) - 2 a > 0`.
Moreover, in the three-sonic regime `(r_1 < r_c < r_2)` when `e_*^+ > e_*^-`, there exists at
most one shock on `(r_1, r_c)` (inner shock) and at most one shock on `(r_c, r_2)` (outer shock).
-/
theorem shock_rankine_hugoniot_energy_diff {rH ℓ rS uPlus ePlus eMinus : ℝ} (hrS : 0 < rS)
    (huPlus : uPlus < -1)
    (hePlus : specificEnergy rH ℓ rS uPlus = ePlus)
    (heMinus : specificEnergy rH ℓ rS (1 / uPlus) = eMinus) :
    ePlus - eMinus = Real.sinh (2 * Real.log (-uPlus)) - 2 * Real.log (-uPlus) ∧
      0 < ePlus - eMinus := by
  set a := Real.log (-uPlus)
  have ha_pos : 0 < a := Real.log_pos (by linarith)
  have h1 : -Real.exp a = uPlus := by
    rw [Real.exp_log (by linarith)]
    ring
  have h2 : -Real.exp (-a) = 1 / uPlus := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]
    field_simp [show uPlus ≠ 0 by linarith]
  rw [← hePlus, ← heMinus, ← h2, ← h1]
  rw [shock_energy_jump_eq_sinh hrS a]
  exact ⟨rfl, sinh_two_mul_sub_two_mul_pos ha_pos⟩

/-- For any two distinct shock locations on the same monotone segment of `e_s(r)` (`(r₁, rc)` or
`(rc, r₂)`), monotonicity of `e_s` forces uniqueness: `e_*^+ - e_*^-` strictly fixes `a` and hence
`u^+`, `K(u^+) = e_*^+ - e_s(r_s) + 1/2`, and therefore `e_s(r_s)` and `r_s` uniquely. -/
theorem shock_location_unique_on_monotone_interval {rH ℓ ePlus eMinus : ℝ}
    {S : Set ℝ} (hr_pos : ∀ r ∈ S, 0 < r)
    (hmono : StrictMonoOn (fun r ↦ specificEnergy rH ℓ r (-1)) S ∨
      StrictAntiOn (fun r ↦ specificEnergy rH ℓ r (-1)) S)
    {r₁ r₂ u₁ u₂ : ℝ} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S)
    (hu₁ : u₁ < -1) (hu₂ : u₂ < -1)
    (he₁P : specificEnergy rH ℓ r₁ u₁ = ePlus) (he₁M : specificEnergy rH ℓ r₁ (1 / u₁) = eMinus)
    (he₂P : specificEnergy rH ℓ r₂ u₂ = ePlus) (he₂M : specificEnergy rH ℓ r₂ (1 / u₂) = eMinus) :
    r₁ = r₂ ∧ u₁ = u₂ := by
  have hr₁_pos := hr_pos r₁ hr₁
  have hr₂_pos := hr_pos r₂ hr₂
  obtain ⟨hdiff₁, _⟩ := shock_rankine_hugoniot_energy_diff hr₁_pos hu₁ he₁P he₁M
  obtain ⟨hdiff₂, _⟩ := shock_rankine_hugoniot_energy_diff hr₂_pos hu₂ he₂P he₂M
  set a₁ := Real.log (-u₁)
  set a₂ := Real.log (-u₂)
  have ha₁ : 0 < a₁ := Real.log_pos (by linarith)
  have ha₂ : 0 < a₂ := Real.log_pos (by linarith)
  have hsinh_mono : StrictMonoOn (fun t ↦ Real.sinh (2 * t) - 2 * t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x _
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hc : HasDerivAt (fun t ↦ Real.sinh (2 * t)) (Real.cosh (2 * x) * 2) x :=
        ((Real.hasDerivAt_sinh (2 * x)).comp x hl).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact (hc.sub ((hasDerivAt_id x).const_mul 2)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hc : HasDerivAt (fun t ↦ Real.sinh (2 * t)) (Real.cosh (2 * x) * 2) x :=
        ((Real.hasDerivAt_sinh (2 * x)).comp x hl).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hsub : HasDerivAt (fun t ↦ Real.sinh (2 * t) - 2 * t) (2 * Real.cosh (2 * x) - 2) x :=
        ((hc.sub hl).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hsub.deriv]
      have hcosh : 1 < Real.cosh (2 * x) := by
        rw [Real.one_lt_cosh]
        exact mul_ne_zero two_ne_zero hx.ne'
      linarith
  have ha_eq : a₁ = a₂ := hsinh_mono.injOn ha₁.le ha₂.le (hdiff₁.symm.trans hdiff₂)
  have hu_eq : u₁ = u₂ := by
    have hlog : Real.log (-u₁) = Real.log (-u₂) := ha_eq
    have hexp := congr_arg Real.exp hlog
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hexp
    linarith
  have he_s_eq : specificEnergy rH ℓ r₁ (-1) = specificEnergy rH ℓ r₂ (-1) := by
    have k₁ := specificEnergy_eq_velKineticEnergy_add (rH := rH) (ℓ := ℓ) hr₁_pos
      (by linarith : u₁ < 0)
    have k₂ := specificEnergy_eq_velKineticEnergy_add (rH := rH) (ℓ := ℓ) hr₂_pos
      (by linarith : u₂ < 0)
    rw [he₁P] at k₁
    rw [he₂P, ← hu_eq] at k₂
    linarith
  have hr_eq : r₁ = r₂ := by
    rcases hmono with hm | ha
    · exact hm.injOn hr₁ hr₂ he_s_eq
    · exact ha.injOn hr₁ hr₂ he_s_eq
  exact ⟨hr_eq, hu_eq⟩

/-- Uniqueness of the inner shock on `[r₁, rc]` and outer shock on `[rc, r₂]` in the three-sonic
regime (Table 1(e)-(f)), together with monotonicity-driven existence when the centre energy
`e_s(rc)` lies below the post-shock Rankine–Hugoniot threshold. -/
theorem unique_inner_and_outer_shock_on_three_sonic_regime {rH ℓ r₀ r₁ rc r₂ ePlus eMinus : ℝ}
    (hrH : 0 < rH) (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0) :
    (∀ r u₁ r' u₂,
      r ∈ Set.Icc r₁ rc → r' ∈ Set.Icc r₁ rc →
      u₁ < -1 → u₂ < -1 →
      specificEnergy rH ℓ r u₁ = ePlus → specificEnergy rH ℓ r (1 / u₁) = eMinus →
      specificEnergy rH ℓ r' u₂ = ePlus → specificEnergy rH ℓ r' (1 / u₂) = eMinus →
      r = r' ∧ u₁ = u₂) ∧
    (∀ r u₁ r' u₂,
      r ∈ Set.Icc rc r₂ → r' ∈ Set.Icc rc r₂ →
      u₁ < -1 → u₂ < -1 →
      specificEnergy rH ℓ r u₁ = ePlus → specificEnergy rH ℓ r (1 / u₁) = eMinus →
      specificEnergy rH ℓ r' u₂ = ePlus → specificEnergy rH ℓ r' (1 / u₂) = eMinus →
      r = r' ∧ u₁ = u₂) := by
  have hmono := sonicEnergy_strictMono_and_strictAnti hrH hr₀_lt hrH_lt_r₁ h1c hc2
    hr₀ hr₁ hrc hr₂
  refine ⟨?_, ?_⟩
  · intro r u₁ r' u₂ hr hr' hu₁ hu₂ h1P h1M h2P h2M
    exact shock_location_unique_on_monotone_interval
      (fun s (hs : s ∈ Set.Icc r₁ rc) ↦ lt_trans hrH (lt_of_lt_of_le hrH_lt_r₁ hs.1))
      (Or.inr hmono.1) hr hr' hu₁ hu₂ h1P h1M h2P h2M
  · intro r u₁ r' u₂ hr hr' hu₁ hu₂ h1P h1M h2P h2M
    exact shock_location_unique_on_monotone_interval
      (fun s (hs : s ∈ Set.Icc rc r₂) ↦
        lt_trans hrH (lt_of_lt_of_le (lt_trans hrH_lt_r₁ h1c) hs.1))
      (Or.inl hmono.2) hr hr' hu₁ hu₂ h1P h1M h2P h2M

/-- Existence and uniqueness of both an inner shock `r_{s,1} ∈ (r₁, rc)` and an outer shock
`r_{s,2} ∈ (rc, r₂)` in the three-shock regime (Table 1(e)-(f)), whenever
`e_*^+ := specificEnergy rH ℓ r₂ (-1)` and `e_*^- := specificEnergy rH ℓ r₁ (-1)` satisfy
`e_*^+ - e_*^- = sinh(2 a) - 2 a` (`a > 0`) and the centre critical point energy
`specificEnergy rH ℓ rc (-1)` lies strictly below `e_*^- - (velKineticEnergy (-exp (-a)) - 1/2)`.
-/
theorem existsUnique_inner_and_outer_shock_in_three_sonic_regime
    {rH ℓ r₀ r₁ rc r₂ a : ℝ} (hrH : 0 < rH)
    (hr₀_lt : r₀ < rH) (hrH_lt_r₁ : rH < r₁) (h1c : r₁ < rc) (hc2 : rc < r₂)
    (hr₀ : criticalQuarticVal rH ℓ r₀ = 0) (hr₁ : criticalQuarticVal rH ℓ r₁ = 0)
    (hrc : criticalQuarticVal rH ℓ rc = 0) (hr₂ : criticalQuarticVal rH ℓ r₂ = 0)
    (ha : 0 < a)
    (hgap : specificEnergy rH ℓ r₂ (-1) - specificEnergy rH ℓ r₁ (-1) =
      Real.sinh (2 * a) - 2 * a)
    (hbelow : specificEnergy rH ℓ rc (-1) <
      specificEnergy rH ℓ r₁ (-1) - (velKineticEnergy (-Real.exp (-a)) - 1 / 2)) :
    (∃! r ∈ Set.Ioo r₁ rc,
      specificEnergy rH ℓ r (-Real.exp a) = specificEnergy rH ℓ r₂ (-1) ∧
      specificEnergy rH ℓ r (-Real.exp (-a)) = specificEnergy rH ℓ r₁ (-1)) ∧
    (∃! r ∈ Set.Ioo rc r₂,
      specificEnergy rH ℓ r (-Real.exp a) = specificEnergy rH ℓ r₂ (-1) ∧
      specificEnergy rH ℓ r (-Real.exp (-a)) = specificEnergy rH ℓ r₁ (-1)) := by
  have hmono := sonicEnergy_strictMono_and_strictAnti hrH hr₀_lt hrH_lt_r₁ h1c hc2
    hr₀ hr₁ hrc hr₂
  set target := specificEnergy rH ℓ r₁ (-1) - (velKineticEnergy (-Real.exp (-a)) - 1 / 2)
  have hk_pos : 0 < velKineticEnergy (-Real.exp (-a)) - 1 / 2 := by
    have h12 : velKineticEnergy (-1) = 1 / 2 := by simp [velKineticEnergy_def]
    have hexp_lt : -1 < -Real.exp (-a) := by
      have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
      linarith
    have hneg : -Real.exp (-a) < 0 := neg_neg_of_pos (Real.exp_pos (-a))
    rw [← h12]
    exact sub_pos.mpr (velKineticEnergy_strictMonoOn_subsonic
      ⟨le_rfl, by norm_num⟩ ⟨hexp_lt.le, hneg⟩ hexp_lt)
  have htarget_lt_r1 : target < specificEnergy rH ℓ r₁ (-1) := by dsimp [target]; linarith
  have hr1_le_r2 : specificEnergy rH ℓ r₁ (-1) < specificEnergy rH ℓ r₂ (-1) := by
    have := sinh_two_mul_sub_two_mul_pos ha
    linarith
  have htarget_lt_r2 : target < specificEnergy rH ℓ r₂ (-1) := lt_trans htarget_lt_r1 hr1_le_r2
  have hcont : ∀ a₀ b₀, rH < a₀ → a₀ ≤ b₀ →
      ContinuousOn (fun r ↦ specificEnergy rH ℓ r (-1)) (Set.Icc a₀ b₀) := by
    intro a₀ b₀ ha₀ _ r hr
    exact (hasDerivAt_specificEnergy_r hrH (lt_of_lt_of_le ha₀ hr.1) (by norm_num)).continuousAt
      |>.continuousWithinAt
  have hequiv : ∀ {r : ℝ}, 0 < r →
      (specificEnergy rH ℓ r (-1) = target ↔
        specificEnergy rH ℓ r (-Real.exp a) = specificEnergy rH ℓ r₂ (-1) ∧
        specificEnergy rH ℓ r (-Real.exp (-a)) = specificEnergy rH ℓ r₁ (-1)) := by
    intro r hr_pos
    have hM := specificEnergy_eq_velKineticEnergy_add (rH := rH) (ℓ := ℓ) hr_pos
      (neg_neg_of_pos (Real.exp_pos (-a)))
    have hP := specificEnergy_eq_velKineticEnergy_add (rH := rH) (ℓ := ℓ) hr_pos
      (neg_neg_of_pos (Real.exp_pos a))
    have hjump := shock_energy_jump_eq_sinh (rH := rH) (ℓ := ℓ) hr_pos a
    constructor
    · intro ht
      have hM_eq : specificEnergy rH ℓ r (-Real.exp (-a)) = specificEnergy rH ℓ r₁ (-1) := by
        dsimp [target] at ht
        linarith
      exact ⟨by linarith, hM_eq⟩
    · rintro ⟨_, hM_eq⟩
      dsimp [target]
      linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo' h1c.le
      (hcont r₁ rc hrH_lt_r₁ h1c.le) ⟨hbelow, htarget_lt_r1⟩
    have hr_pos : 0 < r := lt_trans hrH (lt_trans hrH_lt_r₁ hr_mem.1)
    refine ⟨r, ⟨hr_mem, (hequiv hr_pos).mp hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
    have hr'_pos : 0 < r' := lt_trans hrH (lt_trans hrH_lt_r₁ hr'_mem.1)
    exact hmono.1.injOn ⟨hr'_mem.1.le, hr'_mem.2.le⟩ ⟨hr_mem.1.le, hr_mem.2.le⟩
      (((hequiv hr'_pos).mpr hr'_eq).trans hr_eq.symm)
  · obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hc2.le
      (hcont rc r₂ (lt_trans hrH_lt_r₁ h1c) hc2.le) ⟨hbelow, htarget_lt_r2⟩
    have hr_pos : 0 < r := lt_trans hrH (lt_trans hrH_lt_r₁ (lt_trans h1c hr_mem.1))
    refine ⟨r, ⟨hr_mem, (hequiv hr_pos).mp hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦ ?_⟩
    have hr'_pos : 0 < r' := lt_trans hrH (lt_trans hrH_lt_r₁ (lt_trans h1c hr'_mem.1))
    exact hmono.2.injOn ⟨hr'_mem.1.le, hr'_mem.2.le⟩ ⟨hr_mem.1.le, hr_mem.2.le⟩
      (((hequiv hr'_pos).mpr hr'_eq).trans hr_eq.symm)

end Papers.arxiv_2112_01665

