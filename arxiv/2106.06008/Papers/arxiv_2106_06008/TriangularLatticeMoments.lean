module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2106_06008.ContactDistancePPP_MHC
public import Papers.arxiv_2106_06008.TriangularLatticeGeometry
public import Papers.arxiv_2106_06008.TriangularLatticeVoronoi

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Triangular Lattice Contact Distance Moments, Eq. (24), and Stochastic Ordering

Formalizes fractional moments `∫ r in Ioi 0, r ^ α * triContactPDF lam r` (`0 < lam`, `-2 < α`)
via the cosine integral over `[0, π / 6]` and the unconditional `₂F₁(1/2, (α+3)/2; 3/2; 1/4)` form,
derives Eq. `(24)` (`Eqn_Expect_CDT`) for non-integer `α`, establishes the integer-pole erratum at
`α = 1`, and proves stochastic dominance and moment ordering (`TRI`, `MHC` vs `PPP`) for `0 < α`.

## Main declarations

- `Papers.arxiv_2106_06008.integrableOn_rpow_mul_triContactPDF`,
  `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_cos_integral`,
  `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_hypergeometric`.
- `Papers.arxiv_2106_06008.triExpectCDTLiteral`,
  `Papers.arxiv_2106_06008.triExpectCDTLiteral_def`,
  `Papers.arxiv_2106_06008.integral_rpow_mul_triContactPDF_eq_paper`,
  `Papers.arxiv_2106_06008.triExpectCDTLiteral_ne_moment_at_one`.
- `Papers.arxiv_2106_06008.pppContactCDF_le_triContactCDF`,
  `Papers.arxiv_2106_06008.mhcContactCDF_le_triContactCDF`,
  `Papers.arxiv_2106_06008.tri_moment_le_mhc_moment`,
  `Papers.arxiv_2106_06008.tri_moment_le_ppp_moment`,
  `Papers.arxiv_2106_06008.mhc_moment_le_ppp_moment`,
  `Papers.arxiv_2106_06008.triContactCDF_mono_lam`,
  `Papers.arxiv_2106_06008.tri_moment_strictAnti_lam`,
  `Papers.arxiv_2106_06008.triLatticeMoments_unit_witness`.

## Source correspondence & errata

- `Energy_Bounds.tex` (`arXiv:2106.06008v1`): Section 5.1.3,
  ``, ``, ``,
  ``.
- **Erratum (`Eqn_Expect_CDT`, `Energy_Bounds.tex:320`)**: Eq. `(24)` hits `Γ(-(α+1)/2)` and
  `₂F₁(1/2, -(α+1)/2; (1-α)/2; 3/4)` poles at integer `α` and disagrees with the true first moment
  at `α = 1` (`triExpectCDTLiteral_ne_moment_at_one`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_06008

/-! ### Integrability and Cosine-Integral Representation of Triangular-Lattice Moments -/

private lemma cos_pos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma sin_le_sin_of_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) (hab : a ≤ b) :
    Real.sin a ≤ Real.sin b :=
  Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos, ha], hab.trans hb⟩ ⟨by linarith [Real.pi_pos, ha, hab], hb⟩ hab

private lemma continuousOn_cos_rpow (p : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ Real.cos θ ^ p) (Set.Icc 0 (Real.pi / 6)) :=
  Real.continuous_cos.continuousOn.rpow_const fun _ hθ ↦ Or.inl (cos_pos_of_mem_Icc hθ).ne'

private lemma arccos_sqrt_one_div_eq {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) = triInradius lam / r := by
  rw [← Real.sqrt_sq (div_nonneg (triInradius_pos hlam).le hr.le), div_pow, sq_triInradius hlam]
  congr 1; field_simp [hlam.ne', hr.ne', (by positivity : Real.sqrt 3 ≠ 0)]

/-- Integrability of `r ↦ r ^ α * triContactPDF lam r` on `(0, ∞)` for `0 < lam` and
`-2 < α`. -/
theorem integrableOn_rpow_mul_triContactPDF {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * triContactPDF lam r) (Set.Ioi 0) := by
  set r₁ := triInradius lam; set r₂ := triCircumradius lam
  have hr₁_pos := triInradius_pos hlam; have hr₁_lt := triInradius_lt_triCircumradius hlam
  have h01 : IntegrableOn (fun r : ℝ ↦ r ^ α * triContactPDF lam r) (Set.Ioc 0 r₁) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α + 1)).1.const_mul
        (2 * Real.pi * lam))
      (fun r hr ↦ by
        rw [triContactPDF_of_nonneg_of_le_triInradius lam hr.1.le hr.2,
          Real.rpow_add_one hr.1.ne']; ring) measurableSet_Ioc
  have h12 : IntegrableOn (fun r : ℝ ↦ r ^ α * triContactPDF lam r) (Set.Ioc r₁ r₂) :=
    ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Icc r₁ r₂) ↦
      Or.inl (hr₁_pos.trans_le hr.1).ne').mul
      (continuous_triContactPDF hlam).continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have h2inf : IntegrableOn (fun r : ℝ ↦ r ^ α * triContactPDF lam r) (Set.Ioi r₂) :=
    MeasureTheory.IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Set.Ioi r₂))
      (fun r hr ↦ by rw [triContactPDF_of_triCircumradius_lt hlam hr, mul_zero]) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (hr₁_pos.trans hr₁_lt).le,
    ← Set.Ioc_union_Ioc_eq_Ioc hr₁_pos.le hr₁_lt.le]
  exact (h01.union h12).union h2inf

/-- Cosine-integral formula for the `α`-th moment of the triangular-lattice contact distance
valid for all `0 < lam` and `-2 < α`. -/
theorem integral_rpow_mul_triContactPDF_eq_cos_integral {lam α : ℝ} (hlam : 0 < lam)
    (hα : -2 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r =
      2 * Real.sqrt 3 * triInradius lam ^ α / (2 + α) *
        ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-(α + 2)) := by
  set r₁ := triInradius lam; set r₂ := triCircumradius lam
  have hr₁_pos := triInradius_pos hlam; have hr₁_lt := triInradius_lt_triCircumradius hlam
  have hr₂_pos := hr₁_pos.trans hr₁_lt; have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hint_full := integrableOn_rpow_mul_triContactPDF hlam hα
  have hint_02 := hint_full.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) r₂ ⊆ Set.Ioi 0)
  have h_ioi_eq : ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r =
      ∫ r in (0 : ℝ)..r₂, r ^ α * triContactPDF lam r := by
    have h2z : ∫ r in Set.Ioi r₂, r ^ α * triContactPDF lam r = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        rw [triContactPDF_of_triCircumradius_lt hlam hr, mul_zero]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr₂_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_02
        (hint_full.mono_set (Set.Ioi_subset_Ioi hr₂_pos.le)),
      h2z, add_zero, intervalIntegral.integral_of_le hr₂_pos.le]
  have hint_pow01 : IntervalIntegrable (fun r : ℝ ↦ 2 * Real.pi * lam * r ^ (α + 1)) volume 0 r₁ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α + 1)).const_mul _
  have hint_pow12 :
      IntervalIntegrable (fun r : ℝ ↦ 2 * Real.pi * lam * r ^ (α + 1)) volume r₁ r₂ :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Icc r₁ r₂) ↦
      Or.inl (hr₁_pos.trans_le hr.1).ne')).intervalIntegrable_of_Icc hr₁_lt.le
  have hint_arc :
      IntervalIntegrable (fun r : ℝ ↦ 12 * lam * (r ^ (α + 1) * Real.arccos (r₁ / r)))
        volume r₁ r₂ :=
    (continuousOn_const.mul ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Icc r₁ r₂) ↦
      Or.inl (hr₁_pos.trans_le hr.1).ne').mul (Real.continuous_arccos.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun r hr ↦
          (hr₁_pos.trans_le hr.1).ne')))).intervalIntegrable_of_Icc hr₁_lt.le
  have h_split_02 : ∫ r in (0 : ℝ)..r₂, r ^ α * triContactPDF lam r =
      2 * Real.pi * lam * r₂ ^ (α + 2) / (α + 2) -
        12 * lam * ∫ r in r₁..r₂, r ^ (α + 1) * Real.arccos (r₁ / r) := by
    have h01' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁_pos.le).mpr
      (hint_02.mono_set (Set.Ioc_subset_Ioc_right hr₁_lt.le))
    have h12' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁_lt.le).mpr
      (hint_02.mono_set (Set.Ioc_subset_Ioc_left hr₁_pos.le))
    have h_01 : ∫ r in (0 : ℝ)..r₁, r ^ α * triContactPDF lam r =
        ∫ r in (0 : ℝ)..r₁, 2 * Real.pi * lam * r ^ (α + 1) := by
      rw [intervalIntegral.integral_of_le hr₁_pos.le, intervalIntegral.integral_of_le hr₁_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [triContactPDF_of_nonneg_of_le_triInradius lam hr.1.le hr.2,
          Real.rpow_add_one hr.1.ne']; ring
    have h_12 : ∫ r in r₁..r₂, r ^ α * triContactPDF lam r =
        (∫ r in r₁..r₂, 2 * Real.pi * lam * r ^ (α + 1)) -
          ∫ r in r₁..r₂, 12 * lam * (r ^ (α + 1) * Real.arccos (r₁ / r)) := by
      rw [← intervalIntegral.integral_sub hint_pow12 hint_arc,
        intervalIntegral.integral_of_le hr₁_lt.le, intervalIntegral.integral_of_le hr₁_lt.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        have hr0 : 0 < r := hr₁_pos.trans hr.1
        rw [triContactPDF_of_triInradius_lt_of_le_triCircumradius hlam hr.1 hr.2,
          arccos_sqrt_one_div_eq hlam hr0, Real.rpow_add_one hr0.ne']; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals h01' h12', h_01, h_12,
      ← add_sub_assoc, intervalIntegral.integral_add_adjacent_intervals hint_pow01 hint_pow12,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), show α + 1 + 1 = α + 2 by ring,
      Real.zero_rpow (by linarith : α + 2 ≠ 0), sub_zero]; ring
  let φ : ℝ → ℝ := fun θ ↦ r₁ / Real.cos θ
  let φ' : ℝ → ℝ := fun θ ↦ r₁ * Real.sin θ / Real.cos θ ^ 2
  have hg_cont : ContinuousOn (fun r : ℝ ↦ r ^ (α + 1) * Real.arccos (r₁ / r))
      (φ '' Set.uIcc 0 (Real.pi / 6)) := by
    refine ContinuousOn.mono ((continuousOn_id.rpow_const fun r (hr : r ∈ Set.Icc r₁ r₂) ↦
      Or.inl (hr₁_pos.trans_le hr.1).ne').mul (Real.continuous_arccos.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun r hr ↦ (hr₁_pos.trans_le hr.1).ne'))) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_le hpi6] at hθ; have hcos := cos_pos_of_mem_Icc hθ
    refine ⟨(le_div_iff₀ hcos).mpr (mul_le_of_le_one_right hr₁_pos.le (Real.cos_le_one θ)), ?_⟩
    dsimp only [r₁, r₂]
    rw [div_le_iff₀ hcos, triCircumradius_eq_two_div_sqrt_three_mul_triInradius]
    calc triInradius lam = (2 / Real.sqrt 3 * triInradius lam) * (Real.sqrt 3 / 2) := by
          field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
      _ ≤ (2 / Real.sqrt 3 * triInradius lam) * Real.cos θ :=
          mul_le_mul_of_nonneg_left (sqrt_three_div_two_le_cos_of_mem_Icc hθ) (by positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := φ') (a := 0)
    (b := Real.pi / 6)
    (fun θ hθ ↦ by
      rw [Set.uIcc_of_le hpi6] at hθ
      exact ((hasDerivAt_const θ r₁).div (Real.hasDerivAt_cos θ)
        (cos_pos_of_mem_Icc hθ).ne').congr_deriv (by dsimp only [φ']; ring))
    (by
      rw [Set.uIcc_of_le hpi6]; dsimp only [φ']
      exact (continuousOn_const.mul Real.continuous_sin.continuousOn).div
        (Real.continuous_cos.continuousOn.pow 2)
        fun θ hθ ↦ pow_ne_zero 2 (cos_pos_of_mem_Icc hθ).ne')
    hg_cont
  rw [show φ 0 = r₁ by simp [φ], show φ (Real.pi / 6) = r₂ by
    dsimp only [φ, r₁, r₂]
    rw [Real.cos_pi_div_six, triCircumradius_eq_two_div_sqrt_three_mul_triInradius]
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)]] at hsub
  have hsub_eq : ∫ r in r₁..r₂, r ^ (α + 1) * Real.arccos (r₁ / r) =
      r₁ ^ (α + 2) * ∫ θ in (0 : ℝ)..(Real.pi / 6),
        θ * ((Real.cos θ) ^ (-(α + 3)) * Real.sin θ) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hpi6] at hθ; have hcos := cos_pos_of_mem_Icc hθ
    have harc : Real.arccos (r₁ / (r₁ / Real.cos θ)) = θ := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr₁_pos.ne']
      exact Real.arccos_cos hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
    have hpow_c : (r₁ / Real.cos θ) ^ (α + 1) = r₁ ^ (α + 1) * Real.cos θ ^ (-(α + 1)) := by
      rw [Real.div_rpow hr₁_pos.le hcos.le, Real.rpow_neg hcos.le, div_eq_mul_inv]
    have hpow_add3 : Real.cos θ ^ (-(α + 1)) * (Real.cos θ ^ 2)⁻¹ = Real.cos θ ^ (-(α + 3)) := by
      rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_neg hcos.le, ← Real.rpow_add hcos]
      congr 1; norm_num; ring
    dsimp only [Function.comp_def, φ, φ']
    rw [harc, hpow_c, show r₁ ^ (α + 2) = r₁ ^ (α + 1) * r₁ by
      rw [← Real.rpow_add_one hr₁_pos.ne']; congr 1; ring]
    calc r₁ ^ (α + 1) * Real.cos θ ^ (-(α + 1)) * θ * (r₁ * Real.sin θ / Real.cos θ ^ 2)
        = (r₁ ^ (α + 1) * r₁) * (θ * (Real.cos θ ^ (-(α + 1)) * (Real.cos θ ^ 2)⁻¹ *
            Real.sin θ)) := by ring
      _ = _ := by rw [hpow_add3]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ ↦ θ) (v := fun θ ↦ (Real.cos θ) ^ (-(α + 2)) / (α + 2))
    (u' := fun _ ↦ 1) (v' := fun θ ↦ (Real.cos θ) ^ (-(α + 3)) * Real.sin θ)
    (fun θ _ ↦ hasDerivAt_id θ)
    (fun θ hθ ↦ by
      rw [Set.uIcc_of_le hpi6] at hθ
      refine (((Real.hasDerivAt_cos θ).rpow_const (Or.inl (cos_pos_of_mem_Icc hθ).ne')).div_const
        (α + 2)).congr_deriv ?_
      rw [show -(α + 2) - 1 = -(α + 3) by ring]; field_simp [(by linarith : α + 2 ≠ 0)])
    intervalIntegrable_const (((continuousOn_cos_rpow (-(α + 3))).mul
      Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hpi6)
  have hibp' : ∫ θ in (0 : ℝ)..(Real.pi / 6), θ * ((Real.cos θ) ^ (-(α + 3)) * Real.sin θ) =
      (Real.pi / 6) * (Real.sqrt 3 / 2) ^ (-(α + 2)) / (α + 2) -
        (1 / (α + 2)) * ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-(α + 2)) := by
    rw [hibp, Real.cos_pi_div_six, zero_mul, sub_zero]
    simp_rw [one_mul, intervalIntegral.integral_div]
    ring
  have hr2_pow : r₁ ^ (α + 2) * (Real.sqrt 3 / 2) ^ (-(α + 2)) = r₂ ^ (α + 2) := by
    have hs3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    rw [Real.rpow_neg hs3.le, ← Real.inv_rpow hs3.le, inv_div, mul_comm,
      ← Real.mul_rpow (by positivity) hr₁_pos.le,
      ← triCircumradius_eq_two_div_sqrt_three_mul_triInradius]
  have h12_r1 : 12 * lam * r₁ ^ (α + 2) = 2 * Real.sqrt 3 * r₁ ^ α := by
    have hpow : r₁ ^ (α + 2) = r₁ ^ α * r₁ ^ 2 := by
      rw [← Real.rpow_natCast r₁ 2, ← Real.rpow_add (x := r₁) hr₁_pos]; norm_num
    rw [hpow, show r₁ ^ 2 = triInradius lam ^ 2 from rfl, sq_triInradius hlam]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
    rw [h3]; ring
  have hcancel : 12 * lam * (r₁ ^ (α + 2) * ((Real.pi / 6) * (Real.sqrt 3 / 2) ^ (-(α + 2)) /
      (α + 2))) = 2 * Real.pi * lam * r₂ ^ (α + 2) / (α + 2) := by rw [← hr2_pow]; ring
  rw [h_ioi_eq, h_split_02, hsub_eq, hibp']
  linear_combination -hcancel +
    (∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos θ ^ (-(α + 2))) / (2 + α) * h12_r1

/-! ### Hypergeometric Formula Valid for All `-2 < α` -/

private lemma cos_integral_eq_euler_integral (α : ℝ) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - 1 / 4 * t) ^ (-((α + 3) / 2)) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-(α + 2)) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * (1 - 1 / 4 * t) ^ (-((α + 3) / 2))
  have hcont_fac : ContinuousOn (fun t : ℝ ↦ (1 - 1 / 4 * t) ^ (-((α + 3) / 2)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
      fun t ht ↦ Or.inl (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [ht.1, ht.2])
  have hF_int : IntegrableOn F (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2))).mul_continuousOn hcont_fac
  have hcont_F_int : ContinuousOn (fun a : ℝ ↦ ∫ t in a..1, F t) (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hF_int
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hcos_int : IntegrableOn (fun θ : ℝ ↦ (Real.cos θ) ^ (-(α + 2)))
      (Set.uIcc 0 (Real.pi / 6)) volume := by
    rw [Set.uIcc_of_le hpi6]; exact (continuousOn_cos_rpow _).integrableOn_Icc
  have hcont_cos_int : ContinuousOn (fun a : ℝ ↦ 4 * ∫ θ in a..(Real.pi / 6),
      (Real.cos θ) ^ (-(α + 2))) (Set.Icc 0 (Real.pi / 6)) :=
    continuousOn_const.mul (by
      simpa only [Set.uIcc_of_le hpi6] using
        intervalIntegral.continuousOn_primitive_interval_left hcos_int)
  let ε : ℕ → ℝ := fun n ↦ (Real.pi / 6) / ((n : ℝ) + 2)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_mem : ∀ n : ℕ, ε n ∈ Set.Icc (0 : ℝ) (Real.pi / 6) := fun n ↦
    ⟨by positivity, div_le_self hpi6 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let ψ : ℝ → ℝ := fun θ ↦ 4 * Real.sin θ ^ 2
  let ψ' : ℝ → ℝ := fun θ ↦ 8 * Real.sin θ * Real.cos θ
  have hψ_mem : ∀ n : ℕ, ψ (ε n) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hle := sin_le_sin_of_Icc (hε_mem n).1 (by linarith [Real.pi_pos]) (hε_mem n).2
    rw [Real.sin_pi_div_six] at hle
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (hε_mem n).1
      ((hε_mem n).2.trans (by linarith [Real.pi_pos]))
    dsimp only [ψ]; exact ⟨by positivity, by nlinarith⟩
  have hψ_lim : Tendsto (fun n : ℕ ↦ ψ (ε n)) atTop (𝓝 0) := by
    have h : Continuous ψ := by fun_prop
    simpa [ψ, Function.comp_def] using h.continuousAt.tendsto.comp hε_lim
  have hstep : ∀ n : ℕ,
      ∫ t in ψ (ε n)..1, F t =
        4 * ∫ θ in ε n..(Real.pi / 6), (Real.cos θ) ^ (-(α + 2)) := fun n ↦ by
    have hεn_pos : 0 < ε n := by dsimp only [ε]; positivity
    have hεn_le : ε n ≤ Real.pi / 6 := (hε_mem n).2
    have hF_cont : ContinuousOn F (ψ '' Set.uIcc (ε n) (Real.pi / 6)) := by
      have hsin_e : 0 < Real.sin (ε n) :=
        Real.sin_pos_of_pos_of_lt_pi hεn_pos (by linarith [hεn_le, Real.pi_pos])
      have hψ_pos : 0 < ψ (ε n) := by dsimp only [ψ]; positivity
      refine ContinuousOn.mono ((continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc (ψ (ε n)) 1) ↦
        Or.inl (hψ_pos.trans_le ht.1).ne').mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun t (ht : t ∈ Set.Icc (ψ (ε n)) 1) ↦
            Or.inl (by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; linarith [ht.2]))) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      rw [Set.uIcc_of_le hεn_le] at hθ
      have hsin_le := sin_le_sin_of_Icc (hεn_pos.le.trans hθ.1) (by linarith [Real.pi_pos]) hθ.2
      rw [Real.sin_pi_div_six] at hsin_le
      have hsin_ge := sin_le_sin_of_Icc hεn_pos.le (hθ.2.trans (by linarith [Real.pi_pos])) hθ.1
      dsimp only [ψ]; exact ⟨by nlinarith, by nlinarith⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (f := ψ) (f' := ψ')
      (fun θ _ ↦ (((Real.hasDerivAt_sin θ).fun_pow 2).const_mul 4).congr_deriv
        (by dsimp only [ψ']; norm_num; ring))
      (by dsimp only [ψ']; fun_prop) hF_cont
    rw [show ψ (Real.pi / 6) = 1 by dsimp only [ψ]; rw [Real.sin_pi_div_six]; norm_num] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hεn_le] at hθ; have hθ_pos := hεn_pos.trans_le hθ.1
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [hθ.2, Real.pi_pos])
    have hcos := cos_pos_of_mem_Icc ⟨hθ_pos.le, hθ.2⟩
    have h1 : (4 * Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ)) = (2 * Real.sin θ)⁻¹ := by
      rw [show 4 * Real.sin θ ^ 2 = (2 * Real.sin θ) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast (2 * Real.sin θ) 2, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    have h2 : (1 - 1 / 4 * (4 * Real.sin θ ^ 2)) ^ (-((α + 3) / 2)) =
        Real.cos θ ^ (-(α + 3)) := by
      rw [show 1 - 1 / 4 * (4 * Real.sin θ ^ 2) = Real.cos θ ^ (2 : ℕ) by
          linarith [Real.sin_sq_add_cos_sq θ],
        ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos.le]
      congr 1; ring
    have hcos1 : Real.cos θ ^ (-(α + 3)) * Real.cos θ = Real.cos θ ^ (-(α + 2)) := by
      rw [← Real.rpow_add_one hcos.ne']; congr 1; ring
    dsimp only [Function.comp_def, F, ψ, ψ']; rw [h1, h2]
    calc (2 * Real.sin θ)⁻¹ * Real.cos θ ^ (-(α + 3)) * (8 * Real.sin θ * Real.cos θ)
        = 4 * (Real.sin θ * (Real.sin θ)⁻¹) * (Real.cos θ ^ (-(α + 3)) * Real.cos θ) := by ring
      _ = 4 * Real.cos θ ^ (-(α + 2)) := by rw [mul_inv_cancel₀ hsin.ne', mul_one, hcos1]
  exact tendsto_nhds_unique
    ((hcont_F_int 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
        (Eventually.of_forall hψ_mem)))
    (((hcont_cos_int 0 ⟨le_rfl, hpi6⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall hε_mem))).congr fun n ↦ (hstep n).symm)

/-- Exact Gauss hypergeometric representation of the `α`-th moment of the triangular-lattice
contact distance valid for all `0 < lam` and `-2 < α`. -/
theorem integral_rpow_mul_triContactPDF_eq_hypergeometric {lam α : ℝ} (hlam : 0 < lam)
    (hα : -2 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r =
      Real.sqrt 3 * triInradius lam ^ α / (2 + α) *
        ordinaryHypergeometric (1 / 2 : ℝ) ((α + 3) / 2) (3 / 2) (1 / 4) := by
  have hgamma : Real.Gamma (3 / 2 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (3 / 2 - 1 / 2)) =
      1 / 2 := by
    have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 / 2)).ne'
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [hGhalf]
  have hint_eq :
      ∫ t in (0 : ℝ)..1,
        t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (3 / 2 - 1 / 2 - 1 : ℝ) *
          (1 - 1 / 4 * t) ^ (-((α + 3) / 2)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 - 1 / 4 * t) ^ (-((α + 3) / 2)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        show (3 / 2 - 1 / 2 - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
  rw [Real.ordinaryHypergeometric_eq_euler_integral ((α + 3) / 2)
      (a := 1 / 2) (c := 3 / 2) (x := 1 / 4) (by norm_num) (by norm_num) (by norm_num),
    hgamma, hint_eq, cos_integral_eq_euler_integral,
    integral_rpow_mul_triContactPDF_eq_cos_integral hlam hα]
  ring

/-! ### Paper's Closed-Form Eq. (24) and Pole Erratum at `α = 1` -/

/-- Transformed Gamma and Gauss hypergeometric `₂F₁(1/2, -(α+1)/2; (1-α)/2; 3/4)` moment
expression for the planar triangular lattice contact distance. -/
def triExpectCDTLiteral (lam α : ℝ) : ℝ :=
  1 / (Real.sqrt 3 * lam) ^ (α / 2) * (2 ^ (α / 2) / (2 + α)) *
    (Real.sqrt (3 * Real.pi) / 2 ^ α *
      (Real.Gamma (-((α + 1) / 2)) / Real.Gamma (-(α / 2))) +
    (1 / Real.sqrt 3) ^ α * (4 / (1 + α)) *
      ordinaryHypergeometric (1 / 2 : ℝ) (-((α + 1) / 2)) ((1 - α) / 2) (3 / 4))

/-- Definitional unfolding of `triExpectCDTLiteral`. -/
theorem triExpectCDTLiteral_def (lam α : ℝ) :
    triExpectCDTLiteral lam α =
      1 / (Real.sqrt 3 * lam) ^ (α / 2) * (2 ^ (α / 2) / (2 + α)) *
        (Real.sqrt (3 * Real.pi) / 2 ^ α *
          (Real.Gamma (-((α + 1) / 2)) / Real.Gamma (-(α / 2))) +
        (1 / Real.sqrt 3) ^ α * (4 / (1 + α)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (-((α + 1) / 2)) ((1 - α) / 2) (3 / 4)) := by
  rfl

private lemma ordinaryHypergeometric_zero_right (a c z : ℝ) :
    ordinaryHypergeometric a (0 : ℝ) c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only; rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have hpoch : (ascPochhammer ℝ n).eval (0 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n 0).mpr ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
    simp [hpoch]

private lemma triInradius_rpow_eq {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    triInradius lam ^ α = 2 ^ (-(α / 2)) * (Real.sqrt 3 * lam) ^ (-(α / 2)) := by
  have hr1_eq : triInradius lam = (2 * (Real.sqrt 3 * lam)) ^ (-(1 / 2 : ℝ)) := by
    rw [triInradius_def, Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), mul_assoc]
  rw [hr1_eq, ← Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; ring

/-- Closed-form Gamma-hypergeometric moment identity for the triangular lattice contact distance,
valid for `0 < lam`, `-2 < α`, and all non-integer exponents `α`. -/
theorem integral_rpow_mul_triContactPDF_eq_paper {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α)
    (hnot_int : ∀ k : ℤ, α ≠ k) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r =
      1 / (Real.sqrt 3 * lam) ^ (α / 2) * (2 ^ (α / 2) / (2 + α)) *
        (Real.sqrt (3 * Real.pi) / 2 ^ α *
          (Real.Gamma (-((α + 1) / 2)) / Real.Gamma (-(α / 2))) +
        (1 / Real.sqrt 3) ^ α * (4 / (1 + α)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (-((α + 1) / 2)) ((1 - α) / 2) (3 / 4)) := by
  have hc0 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : ∀ k : ℤ, (3 / 2 : ℝ) - 1 / 2 - (α + 3) / 2 ≠ k := fun k hk ↦
    hnot_int (-2 * k - 1) (by push_cast; linarith)
  have hc1 : ∀ n : ℕ, (α + 3) / 2 + n ≠ 0 := fun n ↦
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (α + 3) / 2 + (n : ℝ)).ne'
  have hc2 : ∀ n : ℕ, (1 - α) / 2 + n ≠ 0 := fun n h ↦
    hnot_int (2 * n + 1) (by push_cast; linarith)
  have hbranch1_hg :
      ordinaryHypergeometric (1 / 2 : ℝ) ((α + 3) / 2) (1 / 2 + (α + 3) / 2 - 3 / 2 + 1)
        (1 - 1 / 4 : ℝ) = 2 := by
    rw [show (1 / 2 + (α + 3) / 2 - 3 / 2 + 1 : ℝ) = (α + 3) / 2 by ring,
      show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
      Real.ordinaryHypergeometric_euler_transform (1 / 2) ((α + 3) / 2) hc1 (by norm_num),
      show (α + 3) / 2 - 1 / 2 - (α + 3) / 2 = -(1 / 2 : ℝ) by ring,
      sub_self, ordinaryHypergeometric_zero_right, mul_one,
      show (1 - 3 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← Real.rpow_intCast (2 : ℝ) (-2), ← Real.rpow_mul (by positivity)]
    norm_num
  have hbranch2_hg :
      ordinaryHypergeometric (3 / 2 - 1 / 2 : ℝ) (3 / 2 - (α + 3) / 2)
        (3 / 2 - 1 / 2 - (α + 3) / 2 + 1) (1 - 1 / 4 : ℝ) =
      2 * ordinaryHypergeometric (1 / 2 : ℝ) (-((α + 1) / 2)) ((1 - α) / 2) (3 / 4 : ℝ) := by
    rw [show (3 / 2 - 1 / 2 - (α + 3) / 2 + 1 : ℝ) = (1 - α) / 2 by ring,
      show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num,
      show (3 / 2 - (α + 3) / 2 : ℝ) = -(α / 2) by ring,
      show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
      Real.ordinaryHypergeometric_euler_transform 1 (-(α / 2)) hc2 (by norm_num),
      show (1 - α) / 2 - 1 - -(α / 2) = -(1 / 2 : ℝ) by ring,
      show (1 - α) / 2 - 1 = -((α + 1) / 2) by ring,
      show (1 - α) / 2 - -(α / 2) = 1 / 2 by ring, ordinaryHypergeometric_symm,
      show (1 - 3 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← Real.rpow_intCast (2 : ℝ) (-2), ← Real.rpow_mul (by positivity)]
    norm_num
  have hG32_ratio : Real.Gamma (3 / 2 : ℝ) * Real.Gamma ((α + 1) / 2) /
      (Real.Gamma (1 / 2 : ℝ) * Real.Gamma ((α + 3) / 2)) = 1 / (1 + α) := by
    have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 / 2)).ne'
    have hGα1 : Real.Gamma ((α + 1) / 2) ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ hnot_int (-2 * m - 1) (by push_cast; linarith)
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      show (α + 3) / 2 = (α + 1) / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one fun h ↦ hnot_int (-1) (by push_cast; linarith)]
    field_simp [hGhalf, hGα1]; ring
  have hG32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h2pow : (2 : ℝ) ^ (-(α / 2)) = 2 ^ (α / 2) / 2 ^ α := by
    rw [eq_div_iff (Real.rpow_pos_of_pos two_pos α).ne', ← Real.rpow_add two_pos]
    congr 1; ring
  have h34_pow : (3 / 4 : ℝ) ^ (-((α + 1) / 2)) = 2 ^ (α + 1) * (1 / Real.sqrt 3) ^ (α + 1) := by
    have h4 : (4 : ℝ) ^ ((α + 1) / 2) = 2 ^ (α + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by positivity)]; congr 1; ring
    have h3 : ((3 : ℝ) ^ ((α + 1) / 2))⁻¹ = (1 / Real.sqrt 3) ^ (α + 1) := by
      rw [one_div, Real.inv_rpow (by positivity)]
      conv_lhs =>
        rw [show (3 : ℝ) = Real.sqrt 3 ^ (2 : ℕ) from (Real.sq_sqrt (by norm_num)).symm,
          ← Real.rpow_natCast (Real.sqrt 3) 2, ← Real.rpow_mul (by positivity)]
      congr 2; norm_num; ring
    rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.rpow_neg (by norm_num) ((α + 1) / 2), Real.rpow_neg (by positivity) ((α + 1) / 2),
      div_eq_mul_inv, inv_inv, mul_comm, h4, h3]
  have hrpow34 : Real.sqrt 3 * (2 : ℝ) ^ (-(α / 2)) * ((3 / 4 : ℝ) ^ (-((α + 1) / 2)) * 2) =
      2 ^ (α / 2) * ((1 / Real.sqrt 3) ^ α * 4) := by
    rw [h34_pow, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_add (by positivity : 0 < 1 / Real.sqrt 3), Real.rpow_one]
    calc _ = (Real.sqrt 3 * (1 / Real.sqrt 3)) * ((2 : ℝ) ^ (-(α / 2)) * 2 ^ α) *
            ((1 / Real.sqrt 3) ^ α * 4) := by ring
      _ = _ := by
          rw [mul_one_div_cancel (by positivity : Real.sqrt 3 ≠ 0),
            show (2 : ℝ) ^ (-(α / 2)) * 2 ^ α = 2 ^ (α / 2) by
              rw [← Real.rpow_add two_pos]; congr 1; ring, one_mul]
  rw [integral_rpow_mul_triContactPDF_eq_hypergeometric hlam hα,
    Real.ordinaryHypergeometric_connection_one_sub hc0 hcab (x := (1 / 4 : ℝ)) (by norm_num),
    hbranch1_hg, hbranch2_hg,
    show (3 / 2 - 1 / 2 - (α + 3) / 2 : ℝ) = -((α + 1) / 2) by ring,
    show (1 / 2 + (α + 3) / 2 - 3 / 2 : ℝ) = (α + 1) / 2 by ring,
    show (3 / 2 - (α + 3) / 2 : ℝ) = -(α / 2) by ring,
    show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.Gamma_one, one_mul,
    show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, hG32_ratio, hG32, triInradius_rpow_eq hlam α,
    Real.rpow_neg (by positivity : 0 ≤ Real.sqrt 3 * lam), mul_add, mul_add]
  congr 1
  · rw [h2pow, Real.sqrt_mul (by norm_num)]; ring
  · calc _ = ((Real.sqrt 3 * (2 : ℝ) ^ (-(α / 2)) * ((3 / 4 : ℝ) ^ (-((α + 1) / 2)) * 2)) *
            ((Real.sqrt 3 * lam) ^ (α / 2))⁻¹ / (2 + α)) *
            ((1 / (1 + α)) * ordinaryHypergeometric (1 / 2 : ℝ) (-((α + 1) / 2))
              ((1 - α) / 2) (3 / 4 : ℝ)) := by ring
      _ = _ := by rw [hrpow34]; ring

private lemma cos_neg_three_integral_lt :
    ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-3 : ℝ) < 2 / 3 := by
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  let F : ℝ → ℝ := fun θ ↦ Real.sin θ / Real.cos θ ^ 2
  let F' : ℝ → ℝ := fun θ ↦ 2 * (Real.cos θ) ^ (-3 : ℝ) - (Real.cos θ) ^ (-1 : ℝ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 6), HasDerivAt F (F' θ) θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hpi6] at hθ; have hcos := cos_pos_of_mem_Icc hθ
    have hden : HasDerivAt (fun x : ℝ ↦ Real.cos x ^ 2) (-2 * Real.cos θ * Real.sin θ) θ :=
      ((Real.hasDerivAt_cos θ).fun_pow 2).congr_deriv (by norm_num)
    refine ((Real.hasDerivAt_sin θ).div hden (pow_ne_zero 2 hcos.ne')).congr_deriv ?_
    have h1 : Real.cos θ ^ (-3 : ℝ) = (Real.cos θ ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast (Real.cos θ) 3, Real.rpow_neg hcos.le]; norm_num
    dsimp only [F']; rw [h1, Real.rpow_neg_one]
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    field_simp [hcos.ne']; nlinarith [hsc]
  have hint3 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ (-3 : ℝ)) volume 0 (Real.pi / 6) :=
    (continuousOn_cos_rpow (-3)).intervalIntegrable_of_Icc hpi6
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ (-1 : ℝ)) volume 0 (Real.pi / 6) :=
    (continuousOn_cos_rpow (-1)).intervalIntegrable_of_Icc hpi6
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint3.const_mul 2).sub hint1)
  have hF_eval : F (Real.pi / 6) - F 0 = 2 / 3 := by
    dsimp only [F]
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_zero, zero_div, sub_zero, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hid : ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-3 : ℝ) =
      1 / 3 + 1 / 2 * ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-1 : ℝ) := by
    dsimp only [F'] at hftc
    rw [intervalIntegral.integral_sub (hint3.const_mul 2) hint1,
      intervalIntegral.integral_const_mul, hF_eval] at hftc
    linarith
  have hsec_bound : 1 / 2 * ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-1 : ℝ) ≤
      Real.pi / (6 * Real.sqrt 3) := by
    have hle := intervalIntegral.integral_mono_on (f := fun θ : ℝ ↦ (Real.cos θ) ^ (-1 : ℝ))
      (g := fun _ : ℝ ↦ 2 / Real.sqrt 3) hpi6 hint1 intervalIntegrable_const fun θ hθ ↦ by
        rw [Real.rpow_neg_one, ← one_div]
        exact (one_div_le_one_div_of_le (by positivity)
          (sqrt_three_div_two_le_cos_of_mem_Icc hθ)).trans_eq (by ring)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq (by ring)
  have hpi_lt : Real.pi < 2 * Real.sqrt 3 := by
    have hsq : Real.pi ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.pi_pos, (by positivity : 0 ≤ 2 * Real.sqrt 3)]
  have hfrac_lt : Real.pi / (6 * Real.sqrt 3) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- Integer-pole discrepancy for the transformed hypergeometric moment formula: at `α = 1`,
`triExpectCDTLiteral lam 1` hits the `Γ(-1)` and `₂F₁(1/2, -1; 0; 3/4)` poles and disagrees with
the true first moment for every `0 < lam`. -/
theorem triExpectCDTLiteral_ne_moment_at_one {lam : ℝ} (hlam : 0 < lam) :
    triExpectCDTLiteral lam 1 ≠ ∫ r in Set.Ioi (0 : ℝ), r ^ (1 : ℝ) * triContactPDF lam r := by
  have hGneg1 : Real.Gamma (-((1 + 1 : ℝ) / 2)) = 0 := by
    rw [show -((1 + 1 : ℝ) / 2) = -((1 : ℕ) : ℝ) by norm_num, Real.Gamma_neg_nat_eq_zero]
  have hhg_at0 : ordinaryHypergeometric (1 / 2 : ℝ) (-((1 + 1 : ℝ) / 2)) ((1 - 1 : ℝ) / 2)
      (3 / 4 : ℝ) = 1 := by
    rw [show (1 - 1 : ℝ) / 2 = 0 by norm_num, ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpoch : (ascPochhammer ℝ n).eval (0 : ℝ) = 0 :=
        (ascPochhammer_eval_eq_zero_iff n 0).mpr ⟨0, Nat.pos_of_ne_zero hn, by simp⟩
      simp [hpoch]
  have hlit : triExpectCDTLiteral lam 1 = 4 / (3 * Real.sqrt 3) * triInradius lam := by
    rw [triExpectCDTLiteral_def, hGneg1, zero_div, mul_zero, zero_add, hhg_at0,
      Real.rpow_one, mul_one]
    have hr1_eq : triInradius lam = 2 ^ (-(1 / 2 : ℝ)) * (Real.sqrt 3 * lam) ^ (-(1 / 2 : ℝ)) := by
      simpa using triInradius_rpow_eq hlam 1
    have hmatch : 1 / (Real.sqrt 3 * lam) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) =
        2 * triInradius lam := by
      rw [hr1_eq, Real.rpow_neg (by positivity : 0 ≤ Real.sqrt 3 * lam),
        show (2 : ℝ) * (2 ^ (-(1 / 2 : ℝ)) * ((Real.sqrt 3 * lam) ^ (1 / 2 : ℝ))⁻¹) =
          (2 * 2 ^ (-(1 / 2 : ℝ))) * ((Real.sqrt 3 * lam) ^ (1 / 2 : ℝ))⁻¹ by ring,
        show (2 : ℝ) * 2 ^ (-(1 / 2 : ℝ)) = 2 ^ (1 / 2 : ℝ) by
          have h2p : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add two_pos]; norm_num
          simpa only [Real.rpow_one] using h2p]
      ring
    calc _ = (1 / (Real.sqrt 3 * lam) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ)) / 3 *
            (2 / Real.sqrt 3) := by ring
      _ = 2 * triInradius lam / 3 * (2 / Real.sqrt 3) := by rw [hmatch]
      _ = _ := by ring
  have htrue := integral_rpow_mul_triContactPDF_eq_cos_integral hlam (by norm_num : (-2 : ℝ) < 1)
  rw [Real.rpow_one, show -((1 : ℝ) + 2) = (-3 : ℝ) by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num] at htrue
  have hlt : ∫ r in Set.Ioi (0 : ℝ), r ^ (1 : ℝ) * triContactPDF lam r <
      triExpectCDTLiteral lam 1 := by
    rw [htrue, hlit]
    have hstep := mul_lt_mul_of_pos_left cos_neg_three_integral_lt
      (by have := triInradius_pos hlam; positivity : 0 < 2 * Real.sqrt 3 * triInradius lam / 3)
    refine hstep.trans_eq ?_
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc 2 * Real.sqrt 3 * triInradius lam / 3 * (2 / 3)
        = 4 * (Real.sqrt 3 * Real.sqrt 3) / (9 * Real.sqrt 3) * triInradius lam := by
          field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; ring
      _ = _ := by rw [h3]; ring
  exact hlt.ne'

/-! ### Stochastic Dominance and Moment Ordering (`TRI` & `MHC` vs `PPP`) -/

/-- First-order stochastic dominance: `pppContactCDF lam r ≤ triContactCDF lam r` for `0 < lam`
and every `r : ℝ`. -/
theorem pppContactCDF_le_triContactCDF {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    pppContactCDF lam r ≤ triContactCDF lam r := by
  set r₁ := triInradius lam; set r₂ := triCircumradius lam
  rcases lt_or_ge r 0 with hr0 | hr0
  · rw [pppContactCDF_def, ite_eq_right hr0.not_ge, triContactCDF_of_lt_zero lam hr0]
  · rcases le_or_gt r r₁ with hr1 | hr1
    · rw [pppContactCDF_def, ite_eq_left hr0, triContactCDF_of_nonneg_of_le_triInradius lam hr0 hr1]
      linarith [Real.add_one_le_exp (-lam * Real.pi * r ^ 2)]
    · rcases le_or_gt r r₂ with hr2 | hr2
      · have h_arg_lt2 : lam * Real.pi * r₂ ^ 2 < 2 := by
          rw [sq_triCircumradius hlam]
          have hpi_lt_3sq3 : Real.pi < 3 * Real.sqrt 3 := by
            nlinarith [Real.pi_pos, Real.pi_lt_four, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
              (by positivity : 0 ≤ 3 * Real.sqrt 3)]
          rw [show lam * Real.pi * (2 / (3 * Real.sqrt 3 * lam)) =
              2 * (Real.pi / (3 * Real.sqrt 3)) by
            field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]]
          linarith [(div_lt_one (by positivity)).mpr hpi_lt_3sq3]
        have h_exp2 : 1 / 9 < Real.exp (-2 : ℝ) := by
          have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have he2 : Real.exp (2 : ℝ) < 9 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith [Real.exp_pos (1 : ℝ)]
          rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) he2
        have h_r2_lt_89 : pppContactCDF lam r₂ < 8 / 9 := by
          rw [pppContactCDF_def, ite_eq_left (triCircumradius_pos hlam).le]
          linarith [Real.exp_lt_exp.mpr (by linarith : (-2 : ℝ) < -lam * Real.pi * r₂ ^ 2)]
        have h_89_lt_r1 : 8 / 9 ≤ triContactCDF lam r₁ := by
          rw [triContactCDF_of_nonneg_of_le_triInradius lam (triInradius_pos hlam).le le_rfl,
            sq_triInradius hlam, show Real.pi * lam * (1 / (2 * Real.sqrt 3 * lam)) =
              Real.pi / (2 * Real.sqrt 3) by
            field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)], le_div_iff₀ (by positivity)]
          have hsq : (8 / 9 * (2 * Real.sqrt 3)) ^ 2 < Real.pi ^ 2 := by
            nlinarith [Real.pi_pos, Real.pi_gt_d2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          nlinarith [Real.pi_pos, (by positivity : 0 ≤ 8 / 9 * (2 * Real.sqrt 3))]
        linarith [pppContactCDF_mono hlam hr2, triContactCDF_mono hlam hr1.le]
      · rw [triContactCDF_of_triCircumradius_lt hlam hr2, pppContactCDF_def, ite_eq_left hr0]
        linarith [Real.exp_pos (-lam * Real.pi * r ^ 2)]

private lemma moment_eq_tail_integral {F f : ℝ → ℝ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hderiv : ∀ {r : ℝ}, 0 < r → HasDerivAt F (f r) r)
    (hbound : ∀ r : ℝ, 0 ≤ r → pppContactCDF lam r ≤ F r ∧ F r ≤ 1)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ α * f r) (Set.Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * (1 - F r)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ α * f r =
        α * ∫ r in Set.Ioi (0 : ℝ), r ^ (α - 1) * (1 - F r) := by
  have hc_pos : 0 < lam * Real.pi := mul_pos hlam Real.pi_pos
  have hint_exp := integrableOn_rpow_mul_exp_neg_mul_sq hc_pos (by linarith : -1 < α - 1)
  have hF_cont : ContinuousOn F (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun r hr ↦ (hderiv hr).continuousAt
  have h_one_sub_le : ∀ r : ℝ, 0 ≤ r →
      0 ≤ 1 - F r ∧ 1 - F r ≤ Real.exp (-(lam * Real.pi) * r ^ 2) := fun r hr ↦ by
    have hb := hbound r hr
    have hppp : 1 - pppContactCDF lam r = Real.exp (-(lam * Real.pi) * r ^ 2) := by
      rw [pppContactCDF_def, ite_eq_left hr]; ring_nf
    exact ⟨by linarith, by linarith⟩
  have hint_tail : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * (1 - F r)) (Set.Ioi 0) := by
    refine hint_exp.mono' (((continuousOn_id.rpow_const fun r hr ↦
      Or.inl (mem_Ioi.mp hr).ne').mul (continuousOn_const.sub hF_cont)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 := (mem_Ioi.mp hr).le; have hbd := h_one_sub_le r hr0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0 _) hbd.1)]
    exact mul_le_mul_of_nonneg_left hbd.2 (Real.rpow_nonneg hr0 _)
  have hzero : Tendsto ((fun x : ℝ ↦ x ^ α) * fun x : ℝ ↦ F x - 1) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hppp0 : 0 ≤ pppContactCDF lam r := by
      rw [pppContactCDF_def, ite_eq_left hr.le, sub_nonneg, Real.exp_le_one_iff]
      linarith [mul_nonneg (mul_nonneg hlam.le Real.pi_pos.le) (sq_nonneg r)]
    have hb := hbound r hr.le
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le α)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le α)
      (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have hinfty : Tendsto ((fun x : ℝ ↦ x ^ α) * fun x : ℝ ↦ F x - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (lam * Real.pi) hc_pos)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with r (hr1 : 1 ≤ r)
    have hr0 := zero_le_one.trans hr1; have hbd := h_one_sub_le r hr0
    have hexp_le : Real.exp (-(lam * Real.pi) * r ^ 2) ≤ Real.exp (-(lam * Real.pi) * r) := by
      rw [Real.exp_le_exp]; have hr2 : r ≤ r ^ 2 := by nlinarith
      nlinarith
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0 α),
      show |F r - 1| = 1 - F r by rw [abs_of_nonpos (by linarith [hbd.1])]; ring]
    exact mul_le_mul_of_nonneg_left (hbd.2.trans hexp_le) (Real.rpow_nonneg hr0 α)
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hr).ne'))
    (fun r hr ↦ (hderiv hr).sub_const 1) hint
    (MeasureTheory.IntegrableOn.congr_fun (hint_tail.const_mul (-α))
      (fun r _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioi) hzero hinfty
  refine ⟨hint_tail, ?_⟩
  rw [hibp, sub_self, zero_sub, ← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring

private lemma moment_le_ppp_of_cdf_le {F f : ℝ → ℝ} {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hderiv : ∀ {r : ℝ}, 0 < r → HasDerivAt F (f r) r)
    (hbound : ∀ r : ℝ, 0 ≤ r → pppContactCDF lam r ≤ F r ∧ F r ≤ 1)
    (hdom : ∀ r : ℝ, pppContactCDF lam r ≤ F r)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ α * f r) (Set.Ioi 0)) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * f r ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ α * pppContactPDF lam r := by
  obtain ⟨hf_int, hf_eq⟩ := moment_eq_tail_integral hlam hα hderiv hbound hint
  obtain ⟨hppp_int, hppp_eq⟩ := moment_eq_tail_integral (F := pppContactCDF lam)
    (f := pppContactPDF lam) hlam hα (fun {r} hr ↦ hasDerivAt_pppContactCDF lam hr)
    (fun r hr ↦ ⟨le_rfl, by
      rw [pppContactCDF_def, ite_eq_left hr]; linarith [Real.exp_pos (-lam * Real.pi * r ^ 2)]⟩)
    (integrableOn_rpow_mul_pppContactPDF hlam (by linarith))
  rw [hf_eq, hppp_eq]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf_int hppp_int measurableSet_Ioi
    fun r hr ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (hdom r) 1)
      (Real.rpow_nonneg (mem_Ioi.mp hr).le _)) hα.le

/-- Moment ordering `E[r_TRI ^ α] ≤ E[r_PPP ^ α]` for `0 < lam` and `0 < α`. -/
theorem tri_moment_le_ppp_moment {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ α * pppContactPDF lam r :=
  moment_le_ppp_of_cdf_le hlam hα (fun {r} _ ↦ hasDerivAt_triContactCDF hlam r)
    (fun r _ ↦ ⟨pppContactCDF_le_triContactCDF hlam r, triContactCDF_le_one hlam r⟩)
    (pppContactCDF_le_triContactCDF hlam) (integrableOn_rpow_mul_triContactPDF hlam (by linarith))

/-- Moment ordering `E[r_MHC ^ α] ≤ E[r_PPP ^ α]` for `0 < lam` and `0 < α`. -/
theorem mhc_moment_le_ppp_moment {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ α * pppContactPDF lam r :=
  moment_le_ppp_of_cdf_le hlam hα (fun {r} hr ↦ hasDerivAt_mhcContactCDF hlam hr)
    (fun r hr ↦ ⟨pppContactCDF_le_mhcContactCDF hlam r, by
      rw [mhcContactCDF_def, ite_eq_left hr]; linarith [Real.exp_pos (-mhcIntegralHazard lam r)]⟩)
    (pppContactCDF_le_mhcContactCDF hlam) (integrableOn_rpow_mul_mhcContactPDF hlam (by linarith))

private lemma mhcIntegralHazard_le_neg_log {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr1 : r ≤ triInradius lam) :
    lam * Real.pi * r ^ 2 < 1 ∧
      mhcIntegralHazard lam r ≤ -Real.log (1 - lam * Real.pi * r ^ 2) := by
  have hpi_lt : Real.pi < 2 * Real.sqrt 3 := by
    have hsq : Real.pi ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.pi_pos, (by positivity : 0 ≤ 2 * Real.sqrt 3)]
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) r, 0 < 1 - lam * Real.pi * u ^ 2 := fun u hu ↦ by
    have hu_sq : u ^ 2 ≤ triInradius lam ^ 2 :=
      sq_le_sq' (by linarith [hu.1, triInradius_pos hlam]) (hu.2.trans hr1)
    have hle : lam * Real.pi * u ^ 2 ≤ Real.pi / (2 * Real.sqrt 3) := by
      calc lam * Real.pi * u ^ 2 ≤ lam * Real.pi * triInradius lam ^ 2 :=
            mul_le_mul_of_nonneg_left hu_sq (by positivity)
        _ = Real.pi / (2 * Real.sqrt 3) := by
            rw [sq_triInradius hlam]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
    have hlt1 : Real.pi / (2 * Real.sqrt 3) < 1 := (div_lt_one (by positivity)).mpr hpi_lt
    linarith
  refine ⟨by linarith [hbound r ⟨hr0, le_rfl⟩], ?_⟩
  let g : ℝ → ℝ := fun u ↦ 2 * Real.pi * (u * (lam / (1 - lam * Real.pi * u ^ 2)))
  let G : ℝ → ℝ := fun u ↦ -Real.log (1 - lam * Real.pi * u ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G (g u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hr0] at hu
    have hpos := hbound u hu
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - lam * Real.pi * x ^ 2) (-(2 * lam * Real.pi * u)) u :=
      (((hasDerivAt_pow 2 u).const_mul (lam * Real.pi)).const_sub 1).congr_deriv (by ring)
    exact ((hd.log hpos.ne').neg).congr_deriv (by dsimp only [g]; field_simp [hpos.ne'])
  have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
    continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2)))
      fun u hu ↦ (hbound u hu).ne'))
  have hf_cont : ContinuousOn (fun u : ℝ ↦ 2 * Real.pi * (u * mhcThinning lam u)) (Set.Icc 0 r) :=
    continuousOn_const.mul (continuousOn_id.mul ((continuousOn_mhcThinning hlam).mono
      fun u hu ↦ hu.1))
  have hmono := intervalIntegral.integral_mono_on hr0
    (hf_cont.intervalIntegrable_of_Icc (μ := volume) hr0)
    (hg_cont.intervalIntegrable_of_Icc (μ := volume) hr0) fun u hu ↦ by
      have hden_pos := hbound u hu
      have hthin : mhcThinning lam u ≤ lam / (1 - lam * Real.pi * u ^ 2) := by
        rw [mhcThinning_def]
        refine div_le_div_of_nonneg_left hlam.le hden_pos ?_
        rw [mul_assoc]
        exact sub_le_sub_left
          (mul_le_mul_of_nonneg_left (mhcLensArea_le_pi_mul_sq hlam hu.1) hlam.le) 1
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hthin hu.1) (by positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hg_cont.intervalIntegrable_of_Icc (μ := volume) hr0)
  have hG0 : G 0 = 0 := by simp [G]
  rw [mhcIntegralHazard_def, ← intervalIntegral.integral_const_mul]
  linarith

/-- First-order stochastic dominance: `mhcContactCDF lam r ≤ triContactCDF lam r` for `0 < lam`
and every `r : ℝ`. -/
theorem mhcContactCDF_le_triContactCDF {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    mhcContactCDF lam r ≤ triContactCDF lam r := by
  set r₀ := mhcThreshold lam
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  rcases lt_or_ge r 0 with hr0 | hr0
  · rw [mhcContactCDF_def, ite_eq_right hr0.not_ge, triContactCDF_of_lt_zero lam hr0]
  · rcases le_or_gt r r₁ with hr1 | hr1
    · obtain ⟨hlt1, hhaz⟩ := mhcIntegralHazard_le_neg_log hlam hr0 hr1
      have hexp : 1 - lam * Real.pi * r ^ 2 ≤ Real.exp (-mhcIntegralHazard lam r) := by
        rw [← Real.exp_log (by linarith : 0 < 1 - lam * Real.pi * r ^ 2), Real.exp_le_exp]
        linarith
      rw [mhcContactCDF_def, ite_eq_left hr0, triContactCDF_of_nonneg_of_le_triInradius lam hr0 hr1]
      linarith
    · rcases le_or_gt r r₂ with hr2 | hr2
      · have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; rw [mhcThreshold_def]; positivity
        have hr₀_sq : r₀ ^ 2 = 1 / (4 * Real.pi * lam) := by
          dsimp only [r₀]; rw [mhcThreshold_def, div_pow, mul_pow,
            Real.sq_sqrt (mul_pos Real.pi_pos hlam).le]; ring
        have hr₀_lt_r₁ : r₀ < r₁ := by
          have hsq : r₀ ^ 2 < r₁ ^ 2 := by
            rw [hr₀_sq, sq_triInradius hlam]
            refine one_div_lt_one_div_of_lt (by positivity) ?_
            have hs3 : Real.sqrt 3 < 2 := by
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
            nlinarith [Real.pi_gt_three]
          nlinarith [hr₀_pos, triInradius_pos hlam]
        have hhaz0 : mhcIntegralHazard lam r₀ ≤ Real.log (4 / 3) := by
          have h := (mhcIntegralHazard_le_neg_log hlam hr₀_pos.le hr₀_lt_r₁.le).2
          have h1 : 1 - lam * Real.pi * r₀ ^ 2 = 3 / 4 := by
            rw [hr₀_sq]; field_simp [Real.pi_pos.ne', hlam.ne']; norm_num
          rw [h1, ← Real.log_inv, inv_div] at h; exact h
        have hsplit : mhcIntegralHazard lam r₂ = mhcIntegralHazard lam r₀ +
            2 * Real.pi * ∫ u in r₀..r₂, u * mhcThinning lam u := by
          have hc : ContinuousOn (fun u : ℝ ↦ u * mhcThinning lam u) (Set.Ici 0) :=
            continuousOn_id.mul (continuousOn_mhcThinning hlam)
          have h01 := (hc.mono fun _ hu ↦ (Set.mem_Icc.mp hu).1).intervalIntegrable_of_Icc
            (μ := volume) hr₀_pos.le
          have h12 := (hc.mono fun _ hu ↦
            hr₀_pos.le.trans (Set.mem_Icc.mp hu).1).intervalIntegrable_of_Icc (μ := volume)
              (hr₀_lt_r₁.le.trans (triInradius_lt_triCircumradius hlam).le)
          rw [mhcIntegralHazard_def, mhcIntegralHazard_def,
            ← intervalIntegral.integral_add_adjacent_intervals h01 h12]; ring
        have htail : ∫ u in r₀..r₂, u * mhcThinning lam u ≤ lam * (r₂ ^ 2 - r₀ ^ 2) := by
          have hle_r₀2 : r₀ ≤ r₂ := hr₀_lt_r₁.le.trans (triInradius_lt_triCircumradius hlam).le
          have hc : ContinuousOn (fun u : ℝ ↦ u * mhcThinning lam u) (Set.Icc r₀ r₂) :=
            continuousOn_id.mul ((continuousOn_mhcThinning hlam).mono fun _ hu ↦
              hr₀_pos.le.trans hu.1)
          have hmono := intervalIntegral.integral_mono_on hle_r₀2
            (hc.intervalIntegrable_of_Icc (μ := volume) hle_r₀2)
            ((continuous_id.mul continuous_const : Continuous fun u : ℝ ↦ u * (2 * lam))
              |>.intervalIntegrable r₀ r₂)
            fun u hu ↦ mul_le_mul_of_nonneg_left (mhcThinning_lt_two_mul hlam u).le
              (hr₀_pos.le.trans hu.1)
          simp only [Pi.mul_apply, id_eq, intervalIntegral.integral_mul_const, integral_id] at hmono
          linarith
        have h2pi_tail : 2 * Real.pi * (lam * (r₂ ^ 2 - r₀ ^ 2)) =
            4 * Real.pi / (3 * Real.sqrt 3) - 1 / 2 := by
          rw [sq_triCircumradius hlam, hr₀_sq]
          field_simp [hlam.ne', Real.pi_pos.ne', (by positivity : Real.sqrt 3 ≠ 0)]; ring
        have hs3_lb : 1732 / 1000 < Real.sqrt 3 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have hlog43 : Real.log (4 / 3) ≤ 1 / 3 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        have h4pi_ub :
            4 * Real.pi / (3 * Real.sqrt 3) < 4 * (315 / 100) / (3 * (1732 / 1000)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_lt_d2]
        have hhaz2_lt : mhcIntegralHazard lam r₂ < 226 / 100 := by
          have := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * Real.pi)
          linarith
        have hexp_226 : Real.exp (226 / 100 : ℝ) < 10 := by
          have he2 : Real.exp (2 : ℝ) < (27183 / 10000 : ℝ) ^ 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
              (Real.exp_pos 1).le (by norm_num)
          have he26 : Real.exp (26 / 100 : ℝ) ≤ 100 / 74 := by
            have hneg : (74 / 100 : ℝ) ≤ Real.exp (-(26 / 100 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(26 / 100 : ℝ))]
            rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hneg
            linarith
          rw [show (226 / 100 : ℝ) = 2 + 26 / 100 by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (2 : ℝ), Real.exp_pos (26 / 100 : ℝ)]
        have hexp_gt : (1 / 10 : ℝ) < Real.exp (-mhcIntegralHazard lam r₂) := by
          have h1 : (1 / 10 : ℝ) < Real.exp (-(226 / 100 : ℝ)) := by
            rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos _) hexp_226
          exact h1.trans (Real.exp_lt_exp.mpr (by linarith))
        have hs3_ub : Real.sqrt 3 < 1733 / 1000 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have htri_r1 : (9 / 10 : ℝ) < triContactCDF lam r₁ := by
          rw [triContactCDF_of_nonneg_of_le_triInradius lam (triInradius_pos hlam).le le_rfl,
            show Real.pi * lam * r₁ ^ 2 = Real.pi / (2 * Real.sqrt 3) by
              rw [sq_triInradius hlam]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)],
            lt_div_iff₀ (by positivity)]
          linarith [Real.pi_gt_d2]
        have hmhc_r2 : mhcContactCDF lam r₂ < 9 / 10 := by
          rw [mhcContactCDF_def, ite_eq_left (triCircumradius_pos hlam).le]; linarith
        exact ((mhcContactCDF_mono hlam hr2).trans_lt hmhc_r2).le.trans
          (htri_r1.le.trans (triContactCDF_mono hlam hr1.le))
      · rw [triContactCDF_of_triCircumradius_lt hlam hr2, mhcContactCDF_def, ite_eq_left hr0]
        linarith [Real.exp_pos (-mhcIntegralHazard lam r)]

/-- Moment ordering `E[r_TRI ^ α] ≤ E[r_MHC ^ α]` for `0 < lam` and `0 < α`. -/
theorem tri_moment_le_mhc_moment {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam r ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r := by
  obtain ⟨htri_int, htri_eq⟩ := moment_eq_tail_integral hlam hα
    (fun {r} _ ↦ hasDerivAt_triContactCDF hlam r)
    (fun r _ ↦ ⟨pppContactCDF_le_triContactCDF hlam r, triContactCDF_le_one hlam r⟩)
    (integrableOn_rpow_mul_triContactPDF hlam (by linarith))
  obtain ⟨hmhc_int, hmhc_eq⟩ := moment_eq_tail_integral hlam hα
    (fun {r} hr ↦ hasDerivAt_mhcContactCDF hlam hr)
    (fun r hr ↦ ⟨pppContactCDF_le_mhcContactCDF hlam r, by
      rw [mhcContactCDF_def, ite_eq_left hr]; linarith [Real.exp_pos (-mhcIntegralHazard lam r)]⟩)
    (integrableOn_rpow_mul_mhcContactPDF hlam (by linarith))
  rw [htri_eq, hmhc_eq]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on htri_int hmhc_int measurableSet_Ioi
    fun r hr ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mhcContactCDF_le_triContactCDF hlam r) 1)
      (Real.rpow_nonneg (mem_Ioi.mp hr).le _)) hα.le

private lemma triContactCDF_scaling {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    triContactCDF lam r = triContactCDF 1 (Real.sqrt lam * r) := by
  set s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hr1 : triInradius 1 = s * triInradius lam := by
    rw [triInradius_def, triInradius_def, mul_one]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hs2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
  have hr2 : triCircumradius 1 = s * triCircumradius lam := by
    rw [triCircumradius_def, triCircumradius_def, mul_one]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hs2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
  rcases lt_or_ge r 0 with hr0 | hr0
  · have hsr0 : s * r < 0 := mul_neg_of_pos_of_neg hs hr0
    rw [triContactCDF_of_lt_zero lam hr0, triContactCDF_of_lt_zero 1 hsr0]
  · have hsr0 : 0 ≤ s * r := mul_nonneg hs.le hr0
    rcases le_or_gt r (triInradius lam) with h1 | h1
    · have hs1 : s * r ≤ triInradius 1 := by rw [hr1]; exact mul_le_mul_of_nonneg_left h1 hs.le
      rw [triContactCDF_of_nonneg_of_le_triInradius lam hr0 h1,
        triContactCDF_of_nonneg_of_le_triInradius 1 hsr0 hs1, mul_one, mul_pow, hs2]; ring
    · have hs1 : triInradius 1 < s * r := by rw [hr1]; exact mul_lt_mul_of_pos_left h1 hs
      rcases le_or_gt r (triCircumradius lam) with h2 | h2
      · have hs2' : s * r ≤ triCircumradius 1 := by
          rw [hr2]; exact mul_le_mul_of_nonneg_left h2 hs.le
        rw [triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam h1 h2,
          triContactCDF_of_triInradius_lt_of_le_triCircumradius one_pos hs1 hs2']
        have hlam_eq' : lam * r ^ 2 = (s * r) ^ 2 := by rw [mul_pow, hs2]
        rw [show 6 * Real.sqrt 3 * lam * r ^ 2 = 6 * Real.sqrt 3 * 1 * (s * r) ^ 2 by
            rw [mul_assoc, hlam_eq']; ring,
          show 2 * Real.sqrt 3 * lam * r ^ 2 = 2 * Real.sqrt 3 * 1 * (s * r) ^ 2 by
            rw [mul_assoc, hlam_eq']; ring,
          show Real.pi * lam * r ^ 2 = Real.pi * 1 * (s * r) ^ 2 by
            rw [mul_assoc, hlam_eq']; ring,
          show 6 * lam * r ^ 2 = 6 * 1 * (s * r) ^ 2 by
            rw [mul_assoc 6 lam, hlam_eq']; ring]
      · have hs2' : triCircumradius 1 < s * r := by rw [hr2]; exact mul_lt_mul_of_pos_left h2 hs
        rw [triContactCDF_of_triCircumradius_lt hlam h2,
          triContactCDF_of_triCircumradius_lt one_pos hs2']

/-- Intensity monotonicity of the triangular-lattice contact distance CDF: for
`0 < lam₁ ≤ lam₂` and every `r : ℝ`, `triContactCDF lam₁ r ≤ triContactCDF lam₂ r`. -/
theorem triContactCDF_mono_lam {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    triContactCDF lam₁ r ≤ triContactCDF lam₂ r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [triContactCDF_of_lt_zero lam₁ hr, triContactCDF_of_lt_zero lam₂ hr]
  · have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
    rw [triContactCDF_scaling hlam₁ r, triContactCDF_scaling hlam₂ r]
    exact (triContactCDF_mono one_pos)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam) hr)

/-- Strict intensity anti-monotonicity of triangular-lattice fractional moments: for
`0 < lam₁ < lam₂` and `0 < α`,
`∫ r in Ioi 0, r ^ α * triContactPDF lam₂ r < ∫ r in Ioi 0, r ^ α * triContactPDF lam₁ r`. -/
theorem tri_moment_strictAnti_lam {lam₁ lam₂ α : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂)
    (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam₂ r <
      ∫ r in Set.Ioi (0 : ℝ), r ^ α * triContactPDF lam₁ r := by
  have hlam₂ := hlam₁.trans hlam
  rw [integral_rpow_mul_triContactPDF_eq_cos_integral hlam₁ (by linarith),
    integral_rpow_mul_triContactPDF_eq_cos_integral hlam₂ (by linarith)]
  have hcos_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 6), (Real.cos θ) ^ (-(α + 2)) := by
    have hpi6 : (0 : ℝ) < Real.pi / 6 := by positivity
    have hint := (continuousOn_cos_rpow (-(α + 2))).intervalIntegrable_of_Icc (μ := volume) hpi6.le
    have hlow := intervalIntegral.integral_mono_on hpi6.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume
        0 (Real.pi / 6)) hint
      fun θ hθ ↦ by
        have hcos_pos := cos_pos_of_mem_Icc hθ
        have hle1 : Real.cos θ ^ (α + 2) ≤ 1 := Real.rpow_le_one hcos_pos.le (Real.cos_le_one θ)
          (by linarith)
        rw [Real.rpow_neg hcos_pos.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hcos_pos _) |>.mpr hle1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlow
    linarith
  have hr1_lt : triInradius lam₂ < triInradius lam₁ := by
    rw [triInradius_def, triInradius_def]
    exact Real.sqrt_lt_sqrt (by positivity)
      (one_div_lt_one_div_of_lt (by positivity)
        (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]))
  have hpow_lt : triInradius lam₂ ^ α < triInradius lam₁ ^ α :=
    Real.rpow_lt_rpow (triInradius_pos hlam₂).le hr1_lt hα
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hpow_lt (by positivity)) (by linarith)) hcos_pos

/-- Non-vacuity witness at `lam = 1` and `α = 3 / 2`: confirms joint satisfiability of the
closed-form paper identity `integral_rpow_mul_triContactPDF_eq_paper`, the pole disproof at
`α = 1`, and moment ordering across `TRI`, `MHC`, and `PPP`. -/
theorem triLatticeMoments_unit_witness :
    0 < (1 : ℝ) ∧ (-2 : ℝ) < 3 / 2 ∧ (∀ k : ℤ, (3 / 2 : ℝ) ≠ k) ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ (3 / 2 : ℝ) * triContactPDF 1 r =
        triExpectCDTLiteral 1 (3 / 2) ∧
      triExpectCDTLiteral 1 1 ≠
        ∫ r in Set.Ioi (0 : ℝ), r ^ (1 : ℝ) * triContactPDF 1 r ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ (3 / 2 : ℝ) * triContactPDF 1 r ≤
        ∫ r in Set.Ioi (0 : ℝ), r ^ (3 / 2 : ℝ) * mhcContactPDF 1 r ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ (3 / 2 : ℝ) * mhcContactPDF 1 r ≤
        ∫ r in Set.Ioi (0 : ℝ), r ^ (3 / 2 : ℝ) * pppContactPDF 1 r := by
  have hnot_int : ∀ k : ℤ, (3 / 2 : ℝ) ≠ k := fun k hk ↦ by
    have hk2 : (2 * k : ℤ) = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 3)
    omega
  refine ⟨one_pos, by norm_num, hnot_int, ?_,
    triExpectCDTLiteral_ne_moment_at_one one_pos,
    tri_moment_le_mhc_moment one_pos (by norm_num),
    mhc_moment_le_ppp_moment one_pos (by norm_num)⟩
  rw [triExpectCDTLiteral_def]
  exact integral_rpow_mul_triContactPDF_eq_paper one_pos (by norm_num) hnot_int

end Papers.arxiv_2106_06008

end

end
