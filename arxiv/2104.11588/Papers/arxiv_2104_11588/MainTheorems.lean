module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Coefficients of the inverse of functions for the subclass of the class U(\lambda)",
   arXiv:2104.11588 (arXiv:2104.11588v1, 2021-04-22), https://arxiv.org/abs/2104.11588.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Papers.arxiv_2104_11588.ExtremalFunctions
public import Papers.arxiv_2104_11588.SubordinationBounds

/-!
# Main Inverse Coefficient Bounds and Fekete–Szegö Theorems for $\mathcal{U}(\lambda)$

Proves (under standard Lean axioms) the two main theorems of M. Obradović and N. Tuneski,
*Coefficients of the inverse of functions for the subclass of the class $\mathcal{U}(\lambda)$*
(`main.tex`, `arXiv:2104.11588`, `arXiv:2104.11588v1`, dated
`2021-04-22`), together with sharpness witnesses, local/global inverse variants, the Carlson bound
for $t = |(1 + \lambda) c_2 - \lambda c_1^2| \le \lambda$, and joint intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_two_le`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_three_le`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_four_le`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_bounds`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_bounds_of_isLocalInverseAtZero`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_bounds_invFunOn`,
  `Papers.arxiv_2104_11588.uClass_subordNeg_invTaylorCoeff_bounds`: sharp upper bounds for
  $|A_2|, |A_3|, |A_4|$ on the subordinated subclass of $\mathcal{U}(\lambda)$ (`0 < lam ≤ 1`).
- `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_extremalUFun_eq_bounds`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_sharp`,
  `Papers.arxiv_2104_11588.uClass_subord_invTaylorCoeff_sharp_one`: sharpness via
  `extremalUFun lam` and `Complex.koebeFun` in $\mathcal{U} = \mathcal{U}(1)$ at `lam = 1`.
- `Papers.arxiv_2104_11588.uClass_subord_feketeSzego_le`,
  `Papers.arxiv_2104_11588.uClass_subord_feketeSzego_le_of_isLocalInverseAtZero`,
  `Papers.arxiv_2104_11588.uClass_subord_feketeSzego_le_invFunOn`,
  `Papers.arxiv_2104_11588.uClass_subordNeg_feketeSzego_le`,
  `Papers.arxiv_2104_11588.uClass_subord_feketeSzego_extremalUFun_eq`,
  `Papers.arxiv_2104_11588.uClass_subord_feketeSzego_sharp`: Fekete–Szegö inequality
  $|A_3 - \mu A_2^2| \le \lambda + |1 - \mu| (1 + \lambda)^2$ and real sharpness for
  `0 ≤ μ ≤ 1`.
- `Papers.arxiv_2104_11588.uClass_subord_norm_quad_le_lam`,
  `Papers.arxiv_2104_11588.uClass_subord_intended_witness`: Carlson bound for
  $t = |(1 + \lambda) c_2 - \lambda c_1^2| \le \lambda$ and joint intended-domain witnesses at
  `lam = 1 / 2`.

## Source correspondence

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`):

- Lines 138–241 (sharp inverse coefficient bounds and sharpness via `f_λ` and Koebe function):
  `uClass_subord_invTaylorCoeff_two_le`, `uClass_subord_invTaylorCoeff_three_le`,
  `uClass_subord_invTaylorCoeff_four_le`, `uClass_subord_invTaylorCoeff_bounds`,
  `uClass_subord_invTaylorCoeff_bounds_of_isLocalInverseAtZero`,
  `uClass_subord_invTaylorCoeff_bounds_invFunOn`, `uClass_subordNeg_invTaylorCoeff_bounds`,
  `uClass_subord_invTaylorCoeff_extremalUFun_eq_bounds`, `uClass_subord_invTaylorCoeff_sharp`,
  `uClass_subord_invTaylorCoeff_sharp_one`.
- Line 205 (bound $t \le \lambda$ via ``): `uClass_subord_norm_quad_le_lam`.
- Lines 249–267 (Fekete–Szegö inequality and sharpness for `0 ≤ μ ≤ 1`):
  `uClass_subord_feketeSzego_le`, `uClass_subord_feketeSzego_le_of_isLocalInverseAtZero`,
  `uClass_subord_feketeSzego_le_invFunOn`, `uClass_subordNeg_feketeSzego_le`,
  `uClass_subord_feketeSzego_extremalUFun_eq`, `uClass_subord_feketeSzego_sharp`.
- Joint intended-domain witness: `uClass_subord_intended_witness`.

## Formalization Notes

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`), line 205
justifies $t = |(1 + \lambda) c_2 - \lambda c_1^2| \le \lambda$ via the mis-simplified identity
`(1 + \lambda)(1 - |c_1|^2) + \lambda |c_1|^2 = \lambda` (disproved for $|c_1| < 1$ in
`interiorSubordExample_schwarz_quad_ne_lam`). The inequality $t \le \lambda$ itself holds via
`` (`uClass_subord_norm_quad_le_lam`).
-/

public section

namespace Papers.arxiv_2104_11588

open Complex Filter Metric Set Topology

/-! ### Main sharp inverse coefficient bounds and sharpness -/

section MainBounds

private lemma norm_taylorCoeffZero_one_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 := by
  simpa [taylorCoeffZero_one, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)

private lemma norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

/-- Sharp bound on the second inverse Taylor coefficient: `‖invTaylorCoeff f 2‖ ≤ 1 + lam` for
`f ∈ IsUClass lam` (`0 < lam ≤ 1`) with `dslope f 0` subordinate to `uSubordTarget lam`. -/
theorem uClass_subord_invTaylorCoeff_two_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) :
    ‖invTaylorCoeff f 2‖ ≤ 1 + lam := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_uSubordTarget_iff_exists_schwarz.mp hfsub
  have hA2 :=
    (invTaylorCoeff_of_dslope_eq_inv_one_sub_mul hlam0.le hlam1 hfU.isNormalizedAnalytic hω heq).1
  have hc1 := norm_taylorCoeffZero_one_le_one hω
  have h1lam : ‖(1 + (lam : ℂ))‖ = 1 + lam := by
    rw [← ofReal_one, ← ofReal_add, norm_ofReal_nonneg (by linarith)]
  rw [hA2, norm_mul, norm_neg, h1lam]
  simpa [mul_one] using mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ 1 + lam)

/-- Sharp bound on the third inverse Taylor coefficient:
`‖invTaylorCoeff f 3‖ ≤ 1 + 3 * lam + lam ^ 2` for `f ∈ IsUClass lam` (`0 < lam ≤ 1`) with
`dslope f 0` subordinate to `uSubordTarget lam`. -/
theorem uClass_subord_invTaylorCoeff_three_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) :
    ‖invTaylorCoeff f 3‖ ≤ 1 + 3 * lam + lam ^ 2 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_uSubordTarget_iff_exists_schwarz.mp hfsub
  have hA3 :=
    (invTaylorCoeff_of_dslope_eq_inv_one_sub_mul hlam0.le hlam1 hfU.isNormalizedAnalytic hω heq).2.1
  have hc1 := norm_taylorCoeffZero_one_le_one hω
  have hc2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  have h1lam : ‖(1 + (lam : ℂ))‖ = 1 + lam := by
    rw [← ofReal_one, ← ofReal_add, norm_ofReal_nonneg (by linarith)]
  have hpoly : ‖1 + 3 * (lam : ℂ) + (lam : ℂ) ^ 2‖ = 1 + 3 * lam + lam ^ 2 := by
    rw [show (1 + 3 * (lam : ℂ) + (lam : ℂ) ^ 2) = ((1 + 3 * lam + lam ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_ofReal_nonneg (by nlinarith)
  have htri : ‖invTaylorCoeff f 3‖ ≤
      (1 + lam) * ‖taylorCoeffZero ω 2‖ +
        (1 + 3 * lam + lam ^ 2) * ‖taylorCoeffZero ω 1‖ ^ 2 := by
    rw [hA3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, h1lam, norm_mul, norm_pow, hpoly]
  have hc1_sq : ‖taylorCoeffZero ω 1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hstep1 : (1 + lam) * ‖taylorCoeffZero ω 2‖ +
      (1 + 3 * lam + lam ^ 2) * ‖taylorCoeffZero ω 1‖ ^ 2 ≤
      (1 + lam) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) +
        (1 + 3 * lam + lam ^ 2) * ‖taylorCoeffZero ω 1‖ ^ 2 := by
    nlinarith
  have hcoef : 0 ≤ 2 * lam + lam ^ 2 := by nlinarith
  nlinarith

/-- Sharp bound on the fourth inverse Taylor coefficient:
`‖invTaylorCoeff f 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2)` for `f ∈ IsUClass lam`
(`0 < lam ≤ 1`) with `dslope f 0` subordinate to `uSubordTarget lam`. -/
theorem uClass_subord_invTaylorCoeff_four_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) :
    ‖invTaylorCoeff f 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2) := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_uSubordTarget_iff_exists_schwarz.mp hfsub
  have hA4 := invTaylorCoeff_four_decomp_of_dslope_eq hlam0.le hlam1 hfU.isNormalizedAnalytic hω heq
  have hcarl := uClass_subord_carlson_bounds hlam1 hfU hω heq
  let c₁ := taylorCoeffZero ω 1
  let c₂ := taylorCoeffZero ω 2
  let c₃ := taylorCoeffZero ω 3
  let x : ℝ := ‖c₁‖
  let t : ℝ := ‖(1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2‖
  let s : ℝ := ‖2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂‖
  have hx0 : 0 ≤ x := norm_nonneg c₁
  have hx1 : x ≤ 1 := norm_taylorCoeffZero_one_le_one hω
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht_le : t ≤ lam := hcarl.1
  have hs_le : s ≤ lam - t ^ 2 / lam := hcarl.2
  have h6lam : ‖6 * (1 + (lam : ℂ)) * c₁ * ((1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2)‖ =
      6 * (1 + lam) * x * t := by
    have h6c : ‖6 * (1 + (lam : ℂ))‖ = 6 * (1 + lam) := by
      rw [show (6 * (1 + (lam : ℂ))) = ((6 * (1 + lam) : ℝ) : ℂ) by push_cast; ring]
      exact norm_ofReal_nonneg (by linarith)
    rw [norm_mul, norm_mul (6 * (1 + (lam : ℂ))), h6c]
  have h2lam : ‖2 * (1 + (lam : ℂ)) ^ 3 * c₁ ^ 3‖ = 2 * (1 + lam) ^ 3 * x ^ 3 := by
    have h2c : ‖2 * (1 + (lam : ℂ)) ^ 3‖ = 2 * (1 + lam) ^ 3 := by
      rw [show (2 * (1 + (lam : ℂ)) ^ 3) = ((2 * (1 + lam) ^ 3 : ℝ) : ℂ) by push_cast; ring]
      exact norm_ofReal_nonneg (by positivity)
    rw [norm_mul, norm_pow, h2c]
  have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  have hA4_le : ‖invTaylorCoeff f 4‖ ≤
      (1 / 2 : ℝ) * (lam - t ^ 2 / lam + 6 * (1 + lam) * x * t + 2 * (1 + lam) ^ 3 * x ^ 3) := by
    rw [hA4, norm_mul, hhalf]
    have htri : ‖(2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂) -
          6 * (1 + (lam : ℂ)) * c₁ * ((1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2) +
          2 * (1 + (lam : ℂ)) ^ 3 * c₁ ^ 3‖ ≤
        s + 6 * (1 + lam) * x * t + 2 * (1 + lam) ^ 3 * x ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [h2lam]
      have hsub := norm_sub_le (2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂)
        (6 * (1 + (lam : ℂ)) * c₁ * ((1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2))
      rw [h6lam] at hsub
      linarith [hsub]
    have hcomb : s + 6 * (1 + lam) * x * t + 2 * (1 + lam) ^ 3 * x ^ 3 ≤
        lam - t ^ 2 / lam + 6 * (1 + lam) * x * t + 2 * (1 + lam) ^ 3 * x ^ 3 := by
      linarith
    exact mul_le_mul_of_nonneg_left (htri.trans hcomb) (by norm_num)
  by_cases hcase : x ≤ 1 / (3 * (1 + lam))
  · have hpos3 : (0 : ℝ) < 3 * (1 + lam) := by positivity
    have hx3 : 3 * (1 + lam) * x ≤ 1 := by
      have h1 := (le_div_iff₀ hpos3).mp hcase
      linarith
    have hx3_nonneg : 0 ≤ 3 * (1 + lam) * x := by positivity
    have hx3_sq : (3 * (1 + lam) * x) ^ 2 ≤ 1 := by nlinarith
    have hx3_cube : (3 * (1 + lam) * x) ^ 3 ≤ 1 := by
      nlinarith [pow_nonneg hx3_nonneg 2]
    have hid_sq : lam - t ^ 2 / lam + 6 * (1 + lam) * x * t =
        lam + lam * (3 * (1 + lam) * x) ^ 2 - (t - 3 * lam * (1 + lam) * x) ^ 2 / lam := by
      field_simp [hlam0.ne']
      ring
    have hquad_le : lam - t ^ 2 / lam + 6 * (1 + lam) * x * t ≤ 2 * lam := by
      rw [hid_sq]
      have hsq_nonneg : 0 ≤ (t - 3 * lam * (1 + lam) * x) ^ 2 / lam := by positivity
      have hmul : lam * (3 * (1 + lam) * x) ^ 2 ≤ lam := by nlinarith
      linarith
    have hcube_le : 2 * (1 + lam) ^ 3 * x ^ 3 ≤ 2 / 27 := by
      have hid_c : 2 * (1 + lam) ^ 3 * x ^ 3 = (2 / 27 : ℝ) * (3 * (1 + lam) * x) ^ 3 := by ring
      rw [hid_c]
      linarith
    have htarget : lam + 1 / 27 ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2) := by
      nlinarith [sq_nonneg lam]
    linarith
  · have hpos3 : (0 : ℝ) < 3 * (1 + lam) := by positivity
    have hx3 : 1 < 3 * (1 + lam) * x := by
      have h1 := (div_lt_iff₀ hpos3).mp (lt_of_not_ge hcase)
      linarith
    have hid_lin : lam - t ^ 2 / lam + 6 * (1 + lam) * x * t =
        6 * (1 + lam) * lam * x - (lam - t) * (6 * (1 + lam) * x - (lam + t) / lam) := by
      field_simp [hlam0.ne']
      ring
    have hratio_le : (lam + t) / lam ≤ 2 := by
      rw [div_le_iff₀ hlam0]
      linarith
    have hfac1 : 0 ≤ lam - t := sub_nonneg.mpr ht_le
    have hfac2 : 0 ≤ 6 * (1 + lam) * x - (lam + t) / lam := by linarith
    have hprod_nonneg : 0 ≤ (lam - t) * (6 * (1 + lam) * x - (lam + t) / lam) :=
      mul_nonneg hfac1 hfac2
    have hquad_le : lam - t ^ 2 / lam + 6 * (1 + lam) * x * t ≤ 6 * (1 + lam) * lam := by
      rw [hid_lin]
      have h6_nonneg : 0 ≤ 6 * (1 + lam) * lam := by positivity
      have hxm : 6 * (1 + lam) * lam * x ≤ 6 * (1 + lam) * lam := by nlinarith
      linarith
    have hx_cube : x ^ 3 ≤ 1 := by nlinarith [sq_nonneg x]
    have hcube_le : 2 * (1 + lam) ^ 3 * x ^ 3 ≤ 2 * (1 + lam) ^ 3 := by
      have h2_nonneg : 0 ≤ 2 * (1 + lam) ^ 3 := by positivity
      nlinarith
    have hpoly : (1 / 2 : ℝ) * (6 * (1 + lam) * lam + 2 * (1 + lam) ^ 3) =
        (1 + lam) * (1 + 5 * lam + lam ^ 2) := by
      ring
    linarith

/-- **Main inverse coefficient bounds for the subordinated subclass of $\mathcal{U}(\lambda)$:**
for `0 < lam ≤ 1`, `f ∈ IsUClass lam`, and `IsSubordinate (dslope f 0) (uSubordTarget lam)`,
the first three nontrivial inverse Taylor coefficients satisfy
`‖invTaylorCoeff f 2‖ ≤ 1 + lam`, `‖invTaylorCoeff f 3‖ ≤ 1 + 3 * lam + lam ^ 2`, and
`‖invTaylorCoeff f 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2)`. -/
theorem uClass_subord_invTaylorCoeff_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) :
    ‖invTaylorCoeff f 2‖ ≤ 1 + lam ∧
      ‖invTaylorCoeff f 3‖ ≤ 1 + 3 * lam + lam ^ 2 ∧
      ‖invTaylorCoeff f 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2) :=
  ⟨uClass_subord_invTaylorCoeff_two_le hlam0 hlam1 hfU hfsub,
    uClass_subord_invTaylorCoeff_three_le hlam0 hlam1 hfU hfsub,
    uClass_subord_invTaylorCoeff_four_le hlam0 hlam1 hfU hfsub⟩

/-- Local-inverse form of the sharp inverse coefficient bounds for any local holomorphic inverse
`g` of `f` at `0`. -/
theorem uClass_subord_invTaylorCoeff_bounds_of_isLocalInverseAtZero {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {f g : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ)))
    (hg : IsLocalInverseAtZero f g) :
    ‖taylorCoeffZero g 2‖ ≤ 1 + lam ∧
      ‖taylorCoeffZero g 3‖ ≤ 1 + 3 * lam + lam ^ 2 ∧
      ‖taylorCoeffZero g 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2) := by
  have hfA := hfU.isNormalizedAnalytic
  rw [← invTaylorCoeff_eq_taylorCoeffZero hfA hg 2,
    ← invTaylorCoeff_eq_taylorCoeffZero hfA hg 3,
    ← invTaylorCoeff_eq_taylorCoeffZero hfA hg 4]
  exact uClass_subord_invTaylorCoeff_bounds hlam0 hlam1 hfU hfsub

/-- Global-inverse form of the sharp inverse coefficient bounds on `Function.invFunOn f
(Metric.ball 0 1)`. -/
theorem uClass_subord_invTaylorCoeff_bounds_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 1 + lam ∧
      ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 1 + 3 * lam + lam ^ 2 ∧
      ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤
        (1 + lam) * (1 + 5 * lam + lam ^ 2) :=
  uClass_subord_invTaylorCoeff_bounds_of_isLocalInverseAtZero hlam0 hlam1 hfU hfsub
    (hfU.isSchlicht hlam1).isLocalInverseAtZero_invFunOn

/-- Reflected-target form (`uSubordTargetNeg`) of the sharp inverse coefficient bounds. -/
theorem uClass_subordNeg_invTaylorCoeff_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTargetNeg (lam : ℂ))) :
    ‖invTaylorCoeff f 2‖ ≤ 1 + lam ∧
      ‖invTaylorCoeff f 3‖ ≤ 1 + 3 * lam + lam ^ 2 ∧
      ‖invTaylorCoeff f 4‖ ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2) :=
  uClass_subord_invTaylorCoeff_bounds hlam0 hlam1 hfU (isSubordinate_uSubordTarget_iff.mpr hfsub)

/-- Exact attainment of the three inverse coefficient bounds by `extremalUFun lam` for
`0 < lam ≤ 1`. -/
theorem uClass_subord_invTaylorCoeff_extremalUFun_eq_bounds {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    ‖invTaylorCoeff (extremalUFun lam) 2‖ = 1 + lam ∧
      ‖invTaylorCoeff (extremalUFun lam) 3‖ = 1 + 3 * lam + lam ^ 2 ∧
      ‖invTaylorCoeff (extremalUFun lam) 4‖ = (1 + lam) * (1 + 5 * lam + lam ^ 2) := by
  obtain ⟨h2, h3, h4⟩ := invTaylorCoeff_extremalUFun hlam0.le hlam1
  rw [h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_neg, ← ofReal_one, ← ofReal_add, norm_ofReal_nonneg (by linarith)]
  · rw [show (1 + 3 * (lam : ℂ) + (lam : ℂ) ^ 2) = ((1 + 3 * lam + lam ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_ofReal_nonneg (by nlinarith)
  · have h1 : ‖-(1 + (lam : ℂ))‖ = 1 + lam := by
      rw [norm_neg, ← ofReal_one, ← ofReal_add, norm_ofReal_nonneg (by linarith)]
    have h5 : ‖1 + 5 * (lam : ℂ) + (lam : ℂ) ^ 2‖ = 1 + 5 * lam + lam ^ 2 := by
      rw [show (1 + 5 * (lam : ℂ) + (lam : ℂ) ^ 2) = ((1 + 5 * lam + lam ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
      exact norm_ofReal_nonneg (by nlinarith)
    rw [norm_mul, h1, h5]

/-- Sharpness of the inverse coefficient bounds for every `0 < lam ≤ 1`, witnessed by
`extremalUFun lam`. -/
theorem uClass_subord_invTaylorCoeff_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ f : ℂ → ℂ, IsUClass lam f ∧ IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ)) ∧
      ‖invTaylorCoeff f 2‖ = 1 + lam ∧
      ‖invTaylorCoeff f 3‖ = 1 + 3 * lam + lam ^ 2 ∧
      ‖invTaylorCoeff f 4‖ = (1 + lam) * (1 + 5 * lam + lam ^ 2) :=
  ⟨extremalUFun lam, isUClass_extremalUFun hlam0 hlam1,
    isSubordinate_dslope_extremalUFun hlam0.le hlam1,
    uClass_subord_invTaylorCoeff_extremalUFun_eq_bounds hlam0 hlam1⟩

/-- Specialization at `lam = 1`: `Complex.koebeFun` belongs to `IsUClassOne` (`IsUClass 1`), has
`dslope` subordinate to `uSubordTarget 1`, and attains `2, 5, 14` on
`‖invTaylorCoeff koebeFun 2, 3, 4‖`. -/
theorem uClass_subord_invTaylorCoeff_sharp_one :
    IsUClassOne koebeFun ∧ IsSubordinate (dslope koebeFun 0) (uSubordTarget 1) ∧
      ‖invTaylorCoeff koebeFun 2‖ = 2 ∧
      ‖invTaylorCoeff koebeFun 3‖ = 5 ∧
      ‖invTaylorCoeff koebeFun 4‖ = 14 := by
  have hU : IsUClassOne koebeFun := by
    rw [isUClassOne_iff, ← extremalUFun_one_eq_koebeFun]
    exact isUClass_extremalUFun one_pos le_rfl
  have hsub : IsSubordinate (dslope koebeFun 0) (uSubordTarget 1) := by
    rw [← extremalUFun_one_eq_koebeFun]
    simpa using isSubordinate_dslope_extremalUFun zero_le_one le_rfl
  obtain ⟨h2, h3, h4⟩ := invTaylorCoeff_koebeFun
  refine ⟨hU, hsub, ?_, ?_, ?_⟩ <;> simp [h2, h3, h4]

end MainBounds

/-! ### Fekete–Szegö inequality and sharpness for inverse coefficients -/

section FeketeSzego

/-- **Fekete–Szegö inequality for inverse coefficients in the subordinated subclass of
$\mathcal{U}(\lambda)$:** for `0 < lam ≤ 1`, `f ∈ IsUClass lam`, `dslope f 0` subordinate to
`uSubordTarget lam`, and any `μ : ℂ`,
`‖invTaylorCoeff f 3 - μ * invTaylorCoeff f 2 ^ 2‖ ≤ lam + ‖1 - μ‖ * (1 + lam) ^ 2`. -/
theorem uClass_subord_feketeSzego_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) (μ : ℂ) :
    ‖invTaylorCoeff f 3 - μ * invTaylorCoeff f 2 ^ 2‖ ≤ lam + ‖1 - μ‖ * (1 + lam) ^ 2 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_uSubordTarget_iff_exists_schwarz.mp hfsub
  obtain ⟨hA2, hA3, -⟩ :=
    invTaylorCoeff_of_dslope_eq_inv_one_sub_mul hlam0.le hlam1 hfU.isNormalizedAnalytic hω heq
  have hcarl := (uClass_subord_carlson_bounds hlam1 hfU hω heq).1
  have hc1 := norm_taylorCoeffZero_one_le_one hω
  have hid : invTaylorCoeff f 3 - μ * invTaylorCoeff f 2 ^ 2 =
      -((1 + (lam : ℂ)) * taylorCoeffZero ω 2 - (lam : ℂ) * taylorCoeffZero ω 1 ^ 2) +
        (1 - μ) * (1 + (lam : ℂ)) ^ 2 * taylorCoeffZero ω 1 ^ 2 := by
    rw [hA2, hA3]
    ring
  have h1lam : ‖(1 + (lam : ℂ))‖ = 1 + lam := by
    rw [← ofReal_one, ← ofReal_add, norm_ofReal_nonneg (by linarith)]
  have htri : ‖invTaylorCoeff f 3 - μ * invTaylorCoeff f 2 ^ 2‖ ≤
      ‖(1 + (lam : ℂ)) * taylorCoeffZero ω 2 - (lam : ℂ) * taylorCoeffZero ω 1 ^ 2‖ +
        ‖1 - μ‖ * (1 + lam) ^ 2 * ‖taylorCoeffZero ω 1‖ ^ 2 := by
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, h1lam]
  have hc1_sq : ‖taylorCoeffZero ω 1‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  have hmul : ‖1 - μ‖ * (1 + lam) ^ 2 * ‖taylorCoeffZero ω 1‖ ^ 2 ≤
      ‖1 - μ‖ * (1 + lam) ^ 2 :=
    mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hc1_sq
  linarith

/-- Local-inverse form of the Fekete–Szegö inequality for any local holomorphic inverse `g` of
`f` at `0`. -/
theorem uClass_subord_feketeSzego_le_of_isLocalInverseAtZero {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {f g : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ)))
    (hg : IsLocalInverseAtZero f g) (μ : ℂ) :
    ‖taylorCoeffZero g 3 - μ * taylorCoeffZero g 2 ^ 2‖ ≤ lam + ‖1 - μ‖ * (1 + lam) ^ 2 := by
  have hfA := hfU.isNormalizedAnalytic
  rw [← invTaylorCoeff_eq_taylorCoeffZero hfA hg 2,
    ← invTaylorCoeff_eq_taylorCoeffZero hfA hg 3]
  exact uClass_subord_feketeSzego_le hlam0 hlam1 hfU hfsub μ

/-- Global-inverse form of the Fekete–Szegö inequality for `Function.invFunOn f
(Metric.ball 0 1)`. -/
theorem uClass_subord_feketeSzego_le_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ))) (μ : ℂ) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 -
        μ * taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 ^ 2‖ ≤
      lam + ‖1 - μ‖ * (1 + lam) ^ 2 :=
  uClass_subord_feketeSzego_le_of_isLocalInverseAtZero hlam0 hlam1 hfU hfsub
    (hfU.isSchlicht hlam1).isLocalInverseAtZero_invFunOn μ

/-- Reflected-target form (`uSubordTargetNeg`) of the Fekete–Szegö inequality for inverse
coefficients in $\mathcal{U}(\lambda)$. -/
theorem uClass_subordNeg_feketeSzego_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hfU : IsUClass lam f)
    (hfsub : IsSubordinate (dslope f 0) (uSubordTargetNeg (lam : ℂ))) (μ : ℂ) :
    ‖invTaylorCoeff f 3 - μ * invTaylorCoeff f 2 ^ 2‖ ≤ lam + ‖1 - μ‖ * (1 + lam) ^ 2 :=
  uClass_subord_feketeSzego_le hlam0 hlam1 hfU (isSubordinate_uSubordTarget_iff.mpr hfsub) μ

/-- Exact Fekete–Szegö evaluation for `extremalUFun lam` when `0 < lam ≤ 1` and real `μ ≤ 1`. -/
theorem uClass_subord_feketeSzego_extremalUFun_eq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {μ : ℝ} (hμ : μ ≤ 1) :
    ‖invTaylorCoeff (extremalUFun lam) 3 - (μ : ℂ) * invTaylorCoeff (extremalUFun lam) 2 ^ 2‖ =
      lam + ‖1 - (μ : ℂ)‖ * (1 + lam) ^ 2 := by
  obtain ⟨h2, h3, -⟩ := invTaylorCoeff_extremalUFun hlam0.le hlam1
  have hlhs : invTaylorCoeff (extremalUFun lam) 3 -
      (μ : ℂ) * invTaylorCoeff (extremalUFun lam) 2 ^ 2 =
      ((lam + (1 - μ) * (1 + lam) ^ 2 : ℝ) : ℂ) := by
    rw [h2, h3]
    push_cast
    ring
  have hrhs : ‖1 - (μ : ℂ)‖ = 1 - μ := by
    rw [← ofReal_one, ← ofReal_sub]
    exact norm_ofReal_nonneg (sub_nonneg.mpr hμ)
  have hnonneg : 0 ≤ lam + (1 - μ) * (1 + lam) ^ 2 := by
    have h1 : 0 ≤ (1 - μ) * (1 + lam) ^ 2 := mul_nonneg (sub_nonneg.mpr hμ) (sq_nonneg _)
    linarith
  rw [hlhs, norm_ofReal_nonneg hnonneg, hrhs]

private lemma uClass_subord_feketeSzego_extremalUFun_eq_of_mem_Icc {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ‖invTaylorCoeff (extremalUFun lam) 3 - (μ : ℂ) * invTaylorCoeff (extremalUFun lam) 2 ^ 2‖ =
      lam + ‖1 - (μ : ℂ)‖ * (1 + lam) ^ 2 :=
  uClass_subord_feketeSzego_extremalUFun_eq hlam0 hlam1 hμ.2

/-- Sharpness of the Fekete–Szegö inequality for every `0 < lam ≤ 1` and `0 ≤ μ ≤ 1`, witnessed
by `extremalUFun lam`. -/
theorem uClass_subord_feketeSzego_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ f : ℂ → ℂ, IsUClass lam f ∧ IsSubordinate (dslope f 0) (uSubordTarget (lam : ℂ)) ∧
      ‖invTaylorCoeff f 3 - (μ : ℂ) * invTaylorCoeff f 2 ^ 2‖ =
        lam + ‖1 - (μ : ℂ)‖ * (1 + lam) ^ 2 :=
  ⟨extremalUFun lam, isUClass_extremalUFun hlam0 hlam1,
    isSubordinate_dslope_extremalUFun hlam0.le hlam1,
    uClass_subord_feketeSzego_extremalUFun_eq_of_mem_Icc hlam0 hlam1 ⟨hμ0, hμ1⟩⟩

end FeketeSzego

/-! ### Quadratic Schwarz-coefficient bound and joint intended-domain witnesses -/

section QuadBoundAndWitnesses

/-- Upper bound `‖(1 + lam) * c₂ - lam * c₁ ^ 2‖ ≤ lam` for any `f ∈ IsUClass lam` (`lam ≤ 1`,
with `0 < lam` forced by `IsUClass.pos`) whose difference quotient `dslope f 0` has Schwarz
representation `((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem uClass_subord_norm_quad_le_lam {lam : ℝ} (hlam1 : lam ≤ 1) {f ω : ℂ → ℂ}
    (hfU : IsUClass lam f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) :
    ‖(1 + (lam : ℂ)) * taylorCoeffZero ω 2 - (lam : ℂ) * taylorCoeffZero ω 1 ^ 2‖ ≤ lam :=
  (uClass_subord_carlson_bounds hlam1 hfU hω heq).1

/-- Joint non-vacuity and intended-domain witnesses at `lam = 1 / 2`: both the boundary extremal
`extremalUFun (1 / 2)` and the interior witness `interiorSubordExample (1 / 2)` satisfy
`0 < 1 / 2 ≤ 1`, belong to `IsUClass (1 / 2)`, have `dslope` subordinate to
`uSubordTarget (1 / 2 : ℂ)`, and belong to `Complex.IsSchlicht`. -/
theorem uClass_subord_intended_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      IsUClass (1 / 2) (extremalUFun (1 / 2)) ∧
      IsSubordinate (dslope (extremalUFun (1 / 2)) 0) (uSubordTarget (1 / 2 : ℂ)) ∧
      IsSchlicht (extremalUFun (1 / 2)) ∧
      IsUClass (1 / 2) (interiorSubordExample (1 / 2)) ∧
      IsSubordinate (dslope (interiorSubordExample (1 / 2)) 0) (uSubordTarget (1 / 2 : ℂ)) ∧
      IsSchlicht (interiorSubordExample (1 / 2)) := by
  have hU_ext : IsUClass (1 / 2) (extremalUFun (1 / 2)) :=
    isUClass_extremalUFun (by norm_num) (by norm_num)
  have hU_int : IsUClass (1 / 2) (interiorSubordExample (1 / 2)) :=
    isUClass_interiorSubordExample (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, hU_ext, ?_, hU_ext.isSchlicht (by norm_num), hU_int, ?_,
    hU_int.isSchlicht (by norm_num)⟩
  · simpa using isSubordinate_dslope_extremalUFun (lam := 1 / 2) (by norm_num) (by norm_num)
  · simpa using
      isSubordinate_dslope_interiorSubordExample (lam := 1 / 2) (by norm_num) (by norm_num)

end QuadBoundAndWitnesses

end Papers.arxiv_2104_11588
