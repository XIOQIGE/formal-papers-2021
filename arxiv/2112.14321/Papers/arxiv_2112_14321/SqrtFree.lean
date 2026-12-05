module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14321.Halley

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Square-Root-Free Reciprocal Square Root with Halley Compensation (`arXiv:2112.14321v1`)

Formalization of Subsection 2.4 (`\subsection{Developing a fast square-root free variant}`,
`lines 247–292`, Algorithm 4 ) of Carlos F. Borges,
*A Correctly Rounded Newton Step for the Reciprocal Square Root* (`arXiv:2112.14321v1`):

- **General Halley compensation from an arbitrary initial estimate** (`rsqrtHalleyFromApprox`):
  models Algorithm 4's FMA compensation applied to any positive initial estimate $y$,
  proving that $\sigma = \mathrm{rn}_{\mathrm{fma},p}(r, \mathrm{mxhalf}, 0.5) = (1 - x r)/2$
  lies in $\mathbb{F}_p$ and is exact (`rsqrtHalleyFromApprox_sigma_eq`), specializing to
  `rsqrtHalley` when $y = \mathrm{rsqrtNaive}\;p\;x$ (`rsqrtHalleyFromApprox_rsqrtNaive_eq`),
  and establishing relative error $\le \mathbf{u}_p + O(\mathbf{u}_p^2)$
  (`abs_rsqrtHalleyFromApprox_sub_sqrt_inv_rel_le`) and faithful rounding
  (`isFaithfulRound_rsqrtHalleyFromApprox`) whenever $0 < y$ has initial relative
  error $|\nu| \le 2\mathbf{u}_p$.

## Main declarations

- `Papers.arxiv_2112_14321.rsqrtHalleyFromApprox`,
  `Papers.arxiv_2112_14321.rsqrtHalleyFromApprox_rsqrtNaive_eq`,
  `Papers.arxiv_2112_14321.rsqrtHalleyFromApprox_sigma_eq`,
  `Papers.arxiv_2112_14321.rsqrtHalleyFromApprox_mul_four_zpow`,
  `Papers.arxiv_2112_14321.abs_rsqrtHalleyFromApprox_sub_sqrt_inv_rel_le`,
  `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtHalleyFromApprox`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`, Subsection 2.4,
  `lines 247–292`):
  - Algorithm 4 (`lines 274–287`): `rsqrtHalleyFromApprox`.
  - Error & faithfulness analysis for square-root-free initial approximations (`lines 272–291`):
    `rsqrtHalleyFromApprox_sigma_eq`, `abs_rsqrtHalleyFromApprox_sub_sqrt_inv_rel_le`,
    `isFaithfulRound_rsqrtHalleyFromApprox`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2112_14321

open FloatingPoint

/-! ### Generalized Halley compensation from an arbitrary initial approximation -/

section GeneralHalleyCompensation

/-- IEEE-754 precision-$p$ square-root-free Halley compensation applied to an arbitrary initial
approximation `y` of `√(1 / x)`: computes `r = rnDiv p 1 x`,
`σ = fma p r mxhalf 0.5`, `τ = fma p y y (-r)`, `ν̄ = fma p mxhalf τ σ`,
`ν = fma p (rnBinade p (1.5 * ν̄)) ν̄ ν̄`, and `fma p y ν y`. -/
noncomputable def rsqrtHalleyFromApprox (p : ℕ) (x y : ℝ) : ℝ :=
  let r := rnDiv p 1 x
  let mxhalf := rnBinade p (-0.5 * x)
  let sigma := fma p r mxhalf 0.5
  let tau := fma p y y (-r)
  let nubar := fma p mxhalf tau sigma
  let nu := fma p (rnBinade p ((3 / 2 : ℝ) * nubar)) nubar nubar
  fma p y nu y

/-- Definitional expansion of `rsqrtHalleyFromApprox`. -/
theorem rsqrtHalleyFromApprox_def (p : ℕ) (x y : ℝ) :
    rsqrtHalleyFromApprox p x y =
      let r := rnDiv p 1 x
      let mxhalf := rnBinade p (-0.5 * x)
      let sigma := fma p r mxhalf 0.5
      let tau := fma p y y (-r)
      let nubar := fma p mxhalf tau sigma
      let nu := fma p (rnBinade p ((3 / 2 : ℝ) * nubar)) nubar nubar
      fma p y nu y := by rfl

/-- When initialized at `y = rsqrtNaive p x`, `rsqrtHalleyFromApprox p x (rsqrtNaive p x)` agrees
identically with `rsqrtHalley p x`. -/
theorem rsqrtHalleyFromApprox_rsqrtNaive_eq (p : ℕ) (x : ℝ) :
    rsqrtHalleyFromApprox p x (rsqrtNaive p x) = rsqrtHalley p x := by
  rw [rsqrtHalleyFromApprox_def, rsqrtHalley_def, rsqrtNaive_def]
  dsimp only
  simp only [fma_def, mul_comm (rnDiv p 1 x)]

/-- Exactness of `σ` in `rsqrtHalleyFromApprox`: for any `1 ≤ p` and nonzero
`x ∈ IsBinaryFloat p`,
`fma p (rnDiv p 1 x) (rnBinade p (-0.5 * x)) 0.5 = (1 - x * rnDiv p 1 x) / 2` and lies in
`IsBinaryFloat p`. -/
theorem rsqrtHalleyFromApprox_sigma_eq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : x ≠ 0) :
    fma p (rnDiv p 1 x) (rnBinade p (-0.5 * x)) 0.5 = (1 - x * rnDiv p 1 x) / 2 ∧
      IsBinaryFloat p ((1 - x * rnDiv p 1 x) / 2) := by
  rw [fma_def, mul_comm (rnDiv p 1 x), ← fma_def]
  exact rsqrtNewton_sigma_eq hp hx hx0

/-- Scaling equivariance of `rsqrtHalleyFromApprox` under powers of four (`4 ^ k`) when `0 < x`. -/
theorem rsqrtHalleyFromApprox_mul_four_zpow (p : ℕ) {x y : ℝ} (hx : 0 < x) (k : ℤ) :
    rsqrtHalleyFromApprox p (x * (4 : ℝ) ^ k) (y * (2 : ℝ) ^ (-k)) =
      rsqrtHalleyFromApprox p x y * (2 : ℝ) ^ (-k) := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
  have hpow_add : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-2 * k) = 1 := by
    rw [← zpow_add₀ h2ne, show 2 * k + -2 * k = 0 by ring, zpow_zero]
  have hr_eq : rnDiv p 1 (x * (4 : ℝ) ^ k) = rnDiv p 1 x * (2 : ℝ) ^ (-2 * k) := by
    rw [rnDiv_def, rnDiv_def, show 1 / (x * (4 : ℝ) ^ k) = (1 / x) * (4 : ℝ) ^ (-k) by
      rw [zpow_neg]; field_simp [hx.ne', h4pos.ne'], h4neg, rnBinade_mul_zpow_two]
  have hm_eq : rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)) =
      rnBinade p (-0.5 * x) * (2 : ℝ) ^ (2 * k) := by
    rw [h4eq, show -0.5 * (x * (2 : ℝ) ^ (2 * k)) = (-0.5 * x) * (2 : ℝ) ^ (2 * k) by ring,
      rnBinade_mul_zpow_two]
  have hsig_eq : fma p (rnDiv p 1 (x * (4 : ℝ) ^ k))
      (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k))) 0.5 =
      fma p (rnDiv p 1 x) (rnBinade p (-0.5 * x)) 0.5 := by
    rw [fma_def, fma_def, hm_eq, hr_eq]
    congr 1; linear_combination (rnDiv p 1 x * rnBinade p (-0.5 * x)) * hpow_add
  have htau_eq : fma p (y * (2 : ℝ) ^ (-k)) (y * (2 : ℝ) ^ (-k)) (-rnDiv p 1 (x * (4 : ℝ) ^ k)) =
      fma p y y (-rnDiv p 1 x) * (2 : ℝ) ^ (-2 * k) := by
    have h2neg : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [← zpow_add₀ h2ne]; congr 1; ring
    rw [hr_eq, fma_def, fma_def, ← rnBinade_mul_zpow_two]
    congr 1; linear_combination (y ^ 2) * h2neg
  have hnubar_eq : fma p (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k)))
      (fma p (y * (2 : ℝ) ^ (-k)) (y * (2 : ℝ) ^ (-k)) (-rnDiv p 1 (x * (4 : ℝ) ^ k)))
      (fma p (rnDiv p 1 (x * (4 : ℝ) ^ k)) (rnBinade p (-0.5 * (x * (4 : ℝ) ^ k))) 0.5) =
      fma p (rnBinade p (-0.5 * x)) (fma p y y (-rnDiv p 1 x))
        (fma p (rnDiv p 1 x) (rnBinade p (-0.5 * x)) 0.5) := by
    rw [hsig_eq, htau_eq, hm_eq, fma_def]
    conv_rhs => rw [fma_def]
    congr 1
    linear_combination (rnBinade p (-0.5 * x) * fma p y y (-rnDiv p 1 x)) * hpow_add
  rw [rsqrtHalleyFromApprox_def, rsqrtHalleyFromApprox_def]
  dsimp only
  rw [hnubar_eq]
  exact fma_mul_zpow_two p _ _ _ (-k)

private lemma rsqrtHalleyFromApprox_setup {p : ℕ} (hp : 4 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy0 : 0 < y)
    (hν_bound : |invSqrtRelErr x y| ≤ 2 * unitRoundoff p) :
    let u := unitRoundoff p
    let z := Real.sqrt (1 / x)
    let ν := invSqrtRelErr x y
    let nuBar := newtonCorrection x y
    let r := rnDiv p 1 x
    let mxhalf := rnBinade p (-0.5 * x)
    let sigma := fma p r mxhalf 0.5
    let tau := fma p y y (-r)
    let nubar := fma p mxhalf tau sigma
    let t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
    let nu := fma p t32 nubar nubar
    let w := y * nu + y
    0 < u ∧ u ≤ 1 / 16 ∧ 0 < z ∧ z = y * (1 + ν) ∧
      rsqrtHalleyFromApprox p x y = rnBinade p w ∧
      |ν| ≤ 2 * u ∧ 7 / 8 ≤ 1 + ν ∧ |nuBar| ≤ 3 * u ∧
      |nu - halleyCorrection x y| ≤ 26 * u ^ 2 ∧
      |w - z| ≤ 8 / 7 * z * (26 * u ^ 2 + 25 * |ν| ^ 3) := by
  intro u z ν nuBar r mxhalf sigma tau nubar t32 nu w
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 16 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 16 := by norm_num
  have hu_sq : u ^ 2 ≤ 1 / 16 * u := by nlinarith only [hu_pos, hu_le]
  have hz0 : 0 < z := Real.sqrt_pos.mpr (one_div_pos.mpr hx0)
  have hrel : z = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy0.ne'
  have hν_abs : |ν| ≤ 2 * u := hν_bound
  have hν_lo : -1 / 8 ≤ ν := by
    calc (-1 / 8 : ℝ) = -(2 * (1 / 16)) := by norm_num
      _ ≤ -(2 * u) := by linarith only [hu_le]
      _ ≤ ν := (abs_le.mp hν_abs).1
  have h1ν_lo : 7 / 8 ≤ 1 + ν := by linarith only [hν_lo]
  have h1ν_ne : 1 + ν ≠ 0 := by linarith only [h1ν_lo]
  have hrn_w : rsqrtHalleyFromApprox p x y = rnBinade p w := by
    rw [rsqrtHalleyFromApprox_def]; dsimp only; rw [fma_def]
  have hm_eq : mxhalf = -0.5 * x :=
    rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_neg_half_mul (by omega) hx)
  have hsig_eq : sigma = (1 - x * r) / 2 :=
    (rsqrtHalleyFromApprox_sigma_eq (by omega) hx hx0.ne').1
  have hnuBar_le : |nuBar| ≤ 3 * u := by
    have hxy2 := mul_sq_eq_inv_one_add_sq hx0 h1ν_ne hrel
    have hnc_eq : nuBar = ν * ((2 + ν) / (2 * (1 + ν) ^ 2)) := by
      dsimp only [nuBar]; rw [newtonCorrection_def, hxy2]; field_simp [h1ν_ne]; ring
    have hfrac2 : (2 + ν) / (2 * (1 + ν) ^ 2) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hlin : 0 ≤ 6 * ν ^ 2 + 10 * ν + 2 := by nlinarith only [sq_nonneg ν, h1ν_lo]
      linarith only [hlin]
    have h2ν_nn : 0 ≤ 2 + ν := by linarith only [h1ν_lo]
    rw [hnc_eq, abs_mul, abs_div, abs_of_nonneg h2ν_nn,
      abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
    calc |ν| * ((2 + ν) / (2 * (1 + ν) ^ 2)) ≤ |ν| * (3 / 2) :=
          mul_le_mul_of_nonneg_left hfrac2 (abs_nonneg _)
      _ ≤ (2 * u) * (3 / 2) := by linarith only [hν_abs]
      _ = 3 * u := by ring
  have hr_err : |r - 1 / x| ≤ u * (1 / x) := by
    have h := (isFloatRound_rnDiv p 1 x).abs_sub_le
    rwa [abs_of_pos (one_div_pos.mpr hx0)] at h
  have hy_le : y ≤ 8 / 7 * z := by
    nlinarith only [hrel, mul_le_mul_of_nonneg_left h1ν_lo hy0.le]
  have hy2_tight : y ^ 2 ≤ 64 / 49 * (1 / x) := by
    have hz_sq : z ^ 2 = 1 / x := Real.sq_sqrt (one_div_nonneg.mpr hx0.le)
    have hsq : y ^ 2 ≤ (8 / 7 * z) ^ 2 := by nlinarith only [hy0, hy_le, hz0]
    linarith only [hsq, hz_sq, show 0 < 1 / x from one_div_pos.mpr hx0]
  have htau_err : |tau - (y ^ 2 - r)| ≤ u * |y ^ 2 - r| := by
    have h := (isFloatRound_fma p y y (-r)).abs_sub_le
    rwa [← sq, ← sub_eq_add_neg] at h
  have h_in_nubar : mxhalf * (y ^ 2 - r) + sigma = nuBar := by
    rw [hm_eq, hsig_eq]; dsimp only [nuBar]; rw [newtonCorrection_def]; ring
  have hnubar_mid_err : |(mxhalf * tau + sigma) - nuBar| ≤ 5 * u ^ 2 := by
    have hdiff : (mxhalf * tau + sigma) - nuBar = mxhalf * (tau - (y ^ 2 - r)) := by
      rw [← h_in_nubar]; ring
    have hxr : x * |r - 1 / x| ≤ u := by
      calc x * |r - 1 / x| ≤ x * (u * (1 / x)) := mul_le_mul_of_nonneg_left hr_err hx0.le
        _ = u * (x * (1 / x)) := by ring
        _ = u := by rw [mul_one_div_cancel hx0.ne', mul_one]
    have hxy2_tight : x * |y ^ 2 - 1 / x| ≤ 8 * u := by
      have hfac : y ^ 2 - 1 / x = y ^ 2 - z ^ 2 := by
        rw [Real.sq_sqrt (one_div_nonneg.mpr hx0.le)]
      have hdiff2 : y ^ 2 - z ^ 2 = -y ^ 2 * ν * (2 + ν) := by rw [hrel]; ring
      have habs2 : |y ^ 2 - 1 / x| = y ^ 2 * |ν| * |2 + ν| := by
        rw [hfac, hdiff2, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg y)]
      have h2ν_le : |2 + ν| ≤ 3 := by
        rw [abs_of_pos (by linarith only [h1ν_lo] : 0 < 2 + ν)]
        linarith only [(abs_le.mp hν_abs).2, hu_le]
      calc x * |y ^ 2 - 1 / x| = x * (y ^ 2 * |ν| * |2 + ν|) := by rw [habs2]
        _ ≤ x * ((64 / 49 * (1 / x)) * (2 * u) * 3) := by
          refine mul_le_mul_of_nonneg_left ?_ hx0.le
          exact mul_le_mul (mul_le_mul hy2_tight hν_bound (abs_nonneg _) (by positivity))
            h2ν_le (abs_nonneg _) (by positivity)
        _ = (384 / 49 * u) * (x * (1 / x)) := by ring
        _ = 384 / 49 * u := by rw [mul_one_div_cancel hx0.ne', mul_one]
        _ ≤ 8 * u := by linarith only [hu_pos]
    have htri_y2r : |y ^ 2 - r| ≤ |y ^ 2 - 1 / x| + |r - 1 / x| := by
      calc |y ^ 2 - r| = |(y ^ 2 - 1 / x) - (r - 1 / x)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rw [hdiff, abs_mul, hm_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 0.5),
      abs_of_pos hx0]
    calc 0.5 * x * |tau - (y ^ 2 - r)| ≤ 0.5 * x * (u * |y ^ 2 - r|) :=
          mul_le_mul_of_nonneg_left htau_err (by positivity)
      _ = 0.5 * u * (x * |y ^ 2 - r|) := by ring
      _ ≤ 0.5 * u * (x * |y ^ 2 - 1 / x| + x * |r - 1 / x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left htri_y2r hx0.le]
      _ ≤ 0.5 * u * (8 * u + u) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [hxy2_tight, hxr]
      _ = 9 / 2 * u ^ 2 := by ring
      _ ≤ 5 * u ^ 2 := by linarith only [sq_pos_of_pos hu_pos]
  have h_nubar_err : |nubar - nuBar| ≤ 9 * u ^ 2 := by
    have h1 := (isFloatRound_rnBinade p (mxhalf * tau + sigma)).abs_sub_le
    rw [← fma_def] at h1
    have hmid_le : |mxhalf * tau + sigma| ≤ 4 * u := by
      have htri : |mxhalf * tau + sigma| ≤ |nuBar| + |(mxhalf * tau + sigma) - nuBar| := by
        calc |mxhalf * tau + sigma| = |nuBar + ((mxhalf * tau + sigma) - nuBar)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [htri, hnuBar_le, hnubar_mid_err, hu_sq]
    have h2 : |nubar - (mxhalf * tau + sigma)| ≤ 4 * u ^ 2 := by
      calc |nubar - (mxhalf * tau + sigma)| ≤ u * |mxhalf * tau + sigma| := h1
        _ ≤ u * (4 * u) := mul_le_mul_of_nonneg_left hmid_le hu_pos.le
        _ = 4 * u ^ 2 := by ring
    have htri :
        |nubar - nuBar| ≤ |nubar - (mxhalf * tau + sigma)| + |(mxhalf * tau + sigma) - nuBar| := by
      calc |nubar - nuBar| =
            |(nubar - (mxhalf * tau + sigma)) + ((mxhalf * tau + sigma) - nuBar)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [htri, h2, hnubar_mid_err]
  have h_nubar_le : |nubar| ≤ 4 * u := by
    have htri : |nubar| ≤ |nuBar| + |nubar - nuBar| := by
      calc |nubar| = |nuBar + (nubar - nuBar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [htri, hnuBar_le, h_nubar_err, hu_sq]
  have ht32_err : |t32 - (3 / 2 : ℝ) * nubar| ≤ 6 * u ^ 2 := by
    have h := (isFloatRound_rnBinade p ((3 / 2 : ℝ) * nubar)).abs_sub_le
    have h32n : |(3 / 2 : ℝ) * nubar| ≤ 6 * u := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [h_nubar_le]
    calc |t32 - (3 / 2 : ℝ) * nubar| ≤ u * |(3 / 2 : ℝ) * nubar| := h
      _ ≤ u * (6 * u) := mul_le_mul_of_nonneg_left h32n hu_pos.le
      _ = 6 * u ^ 2 := by ring
  have ht32_le : |t32| ≤ 7 * u := by
    have h32n : |(3 / 2 : ℝ) * nubar| ≤ 6 * u := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith only [h_nubar_le]
    have htri : |t32| ≤ |(3 / 2 : ℝ) * nubar| + |t32 - (3 / 2 : ℝ) * nubar| := by
      calc |t32| = |(3 / 2 : ℝ) * nubar + (t32 - (3 / 2 : ℝ) * nubar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [htri, h32n, ht32_err, hu_sq]
  have h_in_le : |t32 * nubar + nubar| ≤ 6 * u := by
    calc |t32 * nubar + nubar| ≤ |t32| * |nubar| + |nubar| := by
          calc _ ≤ |t32 * nubar| + |nubar| := abs_add_le _ _
            _ = _ := by rw [abs_mul]
      _ ≤ (7 * u) * (4 * u) + 4 * u := add_le_add
          (mul_le_mul ht32_le h_nubar_le (abs_nonneg _) (by positivity)) h_nubar_le
      _ = 28 * u ^ 2 + 4 * u := by ring
      _ ≤ 6 * u := by linarith only [hu_sq, hu_pos]
  have h_nu_round : |nu - (t32 * nubar + nubar)| ≤ 6 * u ^ 2 := by
    have h := (isFloatRound_rnBinade p (t32 * nubar + nubar)).abs_sub_le
    rw [← fma_def] at h
    calc |nu - (t32 * nubar + nubar)| ≤ u * |t32 * nubar + nubar| := h
      _ ≤ u * (6 * u) := mul_le_mul_of_nonneg_left h_in_le hu_pos.le
      _ = 6 * u ^ 2 := by ring
  have h_halley_err : |nu - halleyCorrection x y| ≤ 26 * u ^ 2 := by
    have h_alg : t32 * nubar + nubar - halleyCorrection x y =
        (t32 - 3 / 2 * nubar) * nubar +
          (nubar - nuBar) * (1 + 3 / 2 * (nubar + nuBar)) := by
      rw [halleyCorrection_def]; ring
    have hsum_nb : |1 + 3 / 2 * (nubar + nuBar)| ≤ 2 := by
      have hnb1 : |nubar + nuBar| ≤ 7 * u := by
        calc |nubar + nuBar| ≤ |nubar| + |nuBar| := abs_add_le _ _
          _ ≤ 4 * u + 3 * u := add_le_add h_nubar_le hnuBar_le
          _ = 7 * u := by ring
      calc |1 + 3 / 2 * (nubar + nuBar)| ≤ |1| + |3 / 2 * (nubar + nuBar)| := abs_add_le _ _
        _ = 1 + 3 / 2 * |nubar + nuBar| := by
          rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        _ ≤ 1 + 3 / 2 * (7 * u) := by linarith only [hnb1]
        _ ≤ 2 := by linarith only [hu_le]
    have h_diff_t : |t32 * nubar + nubar - halleyCorrection x y| ≤
        (6 * u ^ 2) * (4 * u) + (9 * u ^ 2) * 2 := by
      calc |t32 * nubar + nubar - halleyCorrection x y|
          ≤ |(t32 - 3 / 2 * nubar) * nubar| +
              |(nubar - nuBar) * (1 + 3 / 2 * (nubar + nuBar))| := by
            rw [h_alg]; exact abs_add_le _ _
        _ = |t32 - 3 / 2 * nubar| * |nubar| +
              |nubar - nuBar| * |1 + 3 / 2 * (nubar + nuBar)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (6 * u ^ 2) * (4 * u) + (9 * u ^ 2) * 2 :=
            add_le_add (mul_le_mul ht32_err h_nubar_le (abs_nonneg _) (by positivity))
              (mul_le_mul h_nubar_err hsum_nb (abs_nonneg _) (by positivity))
    have hu3 : u ^ 3 ≤ 1 / 16 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
    have htri : |nu - halleyCorrection x y| ≤
        |nu - (t32 * nubar + nubar)| + |t32 * nubar + nubar - halleyCorrection x y| := by
      have heq : nu - halleyCorrection x y =
          (nu - (t32 * nubar + nubar)) + (t32 * nubar + nubar - halleyCorrection x y) := by ring
      rw [heq]; exact abs_add_le _ _
    calc |nu - halleyCorrection x y|
        ≤ |nu - (t32 * nubar + nubar)| + |t32 * nubar + nubar - halleyCorrection x y| := htri
      _ ≤ 6 * u ^ 2 + ((6 * u ^ 2) * (4 * u) + (9 * u ^ 2) * 2) := add_le_add h_nu_round h_diff_t
      _ = 24 * u ^ 3 + 24 * u ^ 2 := by ring
      _ ≤ 24 * (1 / 16 * u ^ 2) + 24 * u ^ 2 := by gcongr
      _ = 51 / 2 * u ^ 2 := by ring
      _ ≤ 26 * u ^ 2 := by linarith [sq_nonneg u]
  have h_rem_err : |ν - halleyCorrection x y| ≤ 25 * |ν| ^ 3 := by
    rw [nu_eq_halleyCorrection_add hx0 h1ν_ne hrel]
    have hν_le_half : |ν| ≤ 1 / 2 := by linarith only [hν_bound, hu_le]
    have hquad_nn : 0 ≤ 20 + 25 * ν + 8 * ν ^ 2 := by nlinarith only [(abs_le.mp hν_le_half).1]
    have hquad_le : 20 + 25 * ν + 8 * ν ^ 2 ≤ 35 := by
      have h1 : ν ≤ 1 / 2 := (abs_le.mp hν_le_half).2
      have h2 : ν ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hν_le_half]
      linarith
    have hden_ge : 4 ≤ 8 * (1 + ν) ^ 4 := by
      have hsq2 : 7 / 8 * (7 / 8) ≤ (1 + ν) ^ 2 := by nlinarith only [h1ν_lo]
      have h4_2 : (7 / 8 * (7 / 8)) * (7 / 8 * (7 / 8)) ≤ (1 + ν) ^ 4 := by
        calc (7 / 8 * (7 / 8)) * (7 / 8 * (7 / 8)) = (7 / 8 * (7 / 8)) ^ 2 := by ring
          _ ≤ ((1 + ν) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsq2 2
          _ = (1 + ν) ^ 4 := by ring
      linarith only [h4_2]
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hquad_nn,
      abs_of_nonneg (by positivity : 0 ≤ 8 * (1 + ν) ^ 4)]
    calc |ν| ^ 3 * (20 + 25 * ν + 8 * ν ^ 2) / (8 * (1 + ν) ^ 4)
        ≤ (|ν| ^ 3 * 35) / 4 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hquad_le (by positivity))
            (by norm_num) hden_ge
      _ ≤ 25 * |ν| ^ 3 := by linarith only [pow_nonneg (abs_nonneg ν) 3]
  have hw_bound : |w - z| ≤ 8 / 7 * z * (26 * u ^ 2 + 25 * |ν| ^ 3) := by
    have hw_eq : w - z = y * ((nu - halleyCorrection x y) - (ν - halleyCorrection x y)) := by
      dsimp only [w]; rw [hrel]; ring
    have hsub_le : |(nu - halleyCorrection x y) - (ν - halleyCorrection x y)| ≤
        26 * u ^ 2 + 25 * |ν| ^ 3 := by
      calc _ ≤ |nu - halleyCorrection x y| + |ν - halleyCorrection x y| := abs_sub _ _
        _ ≤ _ := add_le_add h_halley_err h_rem_err
    rw [hw_eq, abs_mul, abs_of_pos hy0]
    exact mul_le_mul hy_le hsub_le (abs_nonneg _) (by positivity)
  exact ⟨hu_pos, hu_le, hz0, hrel, hrn_w, hν_bound, h1ν_lo, hnuBar_le, h_halley_err, hw_bound⟩

/-- Relative error bound for `rsqrtHalleyFromApprox` starting from any positive initial estimate `y`
with `|invSqrtRelErr x y| ≤ 2 * unitRoundoff p`: for `p ≥ 4` and positive `x ∈ IsBinaryFloat p`,
`|rsqrtHalleyFromApprox p x y - √(1 / x)| / √(1 / x) ≤
  unitRoundoff p + 48 * (unitRoundoff p) ^ 2`. -/
theorem abs_rsqrtHalleyFromApprox_sub_sqrt_inv_rel_le {p : ℕ} (hp : 4 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy0 : 0 < y)
    (hν_bound : |invSqrtRelErr x y| ≤ 2 * unitRoundoff p) :
    |rsqrtHalleyFromApprox p x y - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
      unitRoundoff p + 48 * (unitRoundoff p) ^ 2 := by
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  set ν := invSqrtRelErr x y
  set r := rnDiv p 1 x
  set mxhalf := rnBinade p (-0.5 * x)
  set sigma := fma p r mxhalf 0.5
  set tau := fma p y y (-r)
  set nubar := fma p mxhalf tau sigma
  set t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
  set nu := fma p t32 nubar nubar
  set w := y * nu + y
  obtain ⟨hu_pos, hu_le, hz0, _, hrn_w, hν_abs, _, _, _, hw_bound⟩ :=
    rsqrtHalleyFromApprox_setup hp hx hx0 hy0 hν_bound
  have hν3 : |ν| ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hν_abs 3
  have hu3 : u ^ 3 ≤ 1 / 16 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
  have hw_le : |w - z| ≤ 45 * u ^ 2 * z := by
    have hν_cu : 25 * |ν| ^ 3 ≤ 13 * u ^ 2 := by nlinarith only [hν3, hu3, hu_pos]
    have hcoeff : 8 / 7 * (26 * u ^ 2 + 25 * |ν| ^ 3) ≤ 45 * u ^ 2 := by
      nlinarith only [hν_cu, hu_pos]
    calc |w - z| ≤ 8 / 7 * z * (26 * u ^ 2 + 25 * |ν| ^ 3) := hw_bound
      _ = z * (8 / 7 * (26 * u ^ 2 + 25 * |ν| ^ 3)) := by ring
      _ ≤ z * (45 * u ^ 2) := mul_le_mul_of_nonneg_left hcoeff hz0.le
      _ = 45 * u ^ 2 * z := by ring
  have hrnd_err : |rnBinade p w - w| ≤ u * |w| := (isFloatRound_rnBinade p w).abs_sub_le
  have hw_abs_le : |w| ≤ (1 + 45 * u ^ 2) * z := by
    have htri : |w| ≤ |z| + |w - z| := by
      calc |w| = |z + (w - z)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos hz0] at htri; linarith only [htri, hw_le]
  have htri : |rsqrtHalleyFromApprox p x y - z| ≤ |rnBinade p w - w| + |w - z| := by
    rw [hrn_w]
    calc |rnBinade p w - z| = |(rnBinade p w - w) + (w - z)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hu3' : u * (45 * u ^ 2) ≤ 3 * u ^ 2 := by nlinarith only [hu_pos, hu_le, sq_nonneg u]
  have htot : |rsqrtHalleyFromApprox p x y - z| ≤ (u + 48 * u ^ 2) * z := by
    have h1 : |rnBinade p w - w| ≤ u * ((1 + 45 * u ^ 2) * z) :=
      le_trans hrnd_err (mul_le_mul_of_nonneg_left hw_abs_le hu_pos.le)
    nlinarith only [htri, h1, hw_le, hu3', hz0]
  exact (div_le_iff₀ hz0).mpr htot

private lemma isFaithfulRound_of_pow_two_dist_lt {p : ℕ} (hp : 1 ≤ p) (e : ℤ) {w : ℝ}
    (hd : |w - (2 : ℝ) ^ e| < 1 / 2 * (2 : ℝ) ^ (e - (p : ℤ))) :
    IsFaithfulRound p ((2 : ℝ) ^ e) (rnBinade p w) := by
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have h2ep_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (p : ℤ)) := by positivity
  have hhalf_lt : (2 : ℝ) ^ (e - (p : ℤ)) ≤ (2 : ℝ) ^ (e - 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2em1 : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
  have hw_pos : 0 < w := by linarith only [(abs_lt.mp hd).1, h2e_pos, h2ep_pos, hhalf_lt, h2em1]
  have hrn_eq : rnBinade p w = (2 : ℝ) ^ e := by
    by_cases hge : (2 : ℝ) ^ e ≤ w
    · have hw_lt : w < (2 : ℝ) ^ (e + 1) := by
        have h1 : (2 : ℝ) ^ (e - (p : ℤ)) ≤ (2 : ℝ) ^ e :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have h2 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
        linarith only [(abs_lt.mp hd).2, h1, h2, h2e_pos, h2ep_pos]
      have hexp : binadeExponent w = e := by
        rw [binadeExponent_eq_iff hw_pos.ne', abs_of_pos hw_pos]; exact ⟨hge, hw_lt⟩
      have hulp : binadeUlp p w = 2 * (2 : ℝ) ^ (e - (p : ℤ)) := by
        rw [binadeUlp_of_ne_zero p hw_pos.ne', hexp,
          show e + 1 - (p : ℤ) = (e - (p : ℤ)) + 1 by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      have hpow_m : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 * (2 : ℝ) ^ (e - (p : ℤ))) = (2 : ℝ) ^ e := by
        push_cast; have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [← zpow_natCast, hp1,
          show 2 * (2 : ℝ) ^ (e - (p : ℤ)) = (2 : ℝ) ^ (e + 1 - (p : ℤ)) by
            rw [show e + 1 - (p : ℤ) = (e - (p : ℤ)) + 1 by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have hdist : |w / (2 * (2 : ℝ) ^ (e - (p : ℤ))) - ((2 ^ (p - 1) : ℤ) : ℝ)| < 1 / 2 := by
        have hdiv : w / (2 * (2 : ℝ) ^ (e - (p : ℤ))) - ((2 ^ (p - 1) : ℤ) : ℝ) =
            (w - (2 : ℝ) ^ e) / (2 * (2 : ℝ) ^ (e - (p : ℤ))) := by
          calc w / (2 * (2 : ℝ) ^ (e - (p : ℤ))) - ((2 ^ (p - 1) : ℤ) : ℝ)
              = (w - ((2 ^ (p - 1) : ℤ) : ℝ) * (2 * (2 : ℝ) ^ (e - (p : ℤ)))) /
                  (2 * (2 : ℝ) ^ (e - (p : ℤ))) := by field_simp [h2ep_pos.ne']
            _ = (w - (2 : ℝ) ^ e) / (2 * (2 : ℝ) ^ (e - (p : ℤ))) := by rw [hpow_m]
        rw [hdiv, abs_div, abs_of_pos (by positivity : 0 < 2 * (2 : ℝ) ^ (e - (p : ℤ))),
          div_lt_iff₀ (by positivity)]
        linarith only [hd, h2ep_pos]
      rw [rnBinade_of_ne_zero p hw_pos.ne', hulp, roundEven_eq_of_abs_sub_lt_half hdist, hpow_m]
    · have hw_lt : w < (2 : ℝ) ^ e := lt_of_not_ge hge
      have hw_ge : (2 : ℝ) ^ (e - 1) ≤ w := by
        linarith only [(abs_lt.mp hd).1, h2ep_pos, hhalf_lt, h2em1]
      have hexp : binadeExponent w = e - 1 := by
        rw [binadeExponent_eq_iff hw_pos.ne', abs_of_pos hw_pos, sub_add_cancel]
        exact ⟨hw_ge, hw_lt⟩
      have hulp : binadeUlp p w = (2 : ℝ) ^ (e - (p : ℤ)) := by
        rw [binadeUlp_of_ne_zero p hw_pos.ne', hexp]; congr 1; ring
      have hpow_m : ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) = (2 : ℝ) ^ e := by
        push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      have hdist : |w / (2 : ℝ) ^ (e - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ)| < 1 / 2 := by
        have hdiv : w / (2 : ℝ) ^ (e - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ) =
            (w - (2 : ℝ) ^ e) / (2 : ℝ) ^ (e - (p : ℤ)) := by
          calc w / (2 : ℝ) ^ (e - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ)
              = (w - ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ (e - (p : ℤ))) / (2 : ℝ) ^ (e - (p : ℤ)) := by
                  field_simp [h2ep_pos.ne']
            _ = (w - (2 : ℝ) ^ e) / (2 : ℝ) ^ (e - (p : ℤ)) := by rw [hpow_m]
        rw [hdiv, abs_div, abs_of_pos h2ep_pos, div_lt_iff₀ h2ep_pos]
        exact hd
      rw [rnBinade_of_ne_zero p hw_pos.ne', hulp, roundEven_eq_of_abs_sub_lt_half hdist, hpow_m]
  rw [hrn_eq]
  have hfix := rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_zpow_two hp e)
  conv_rhs => rw [← hfix]
  exact isFaithfulRound_rnBinade hp _

/-- General faithfulness theorem for `rsqrtHalleyFromApprox`: for every precision `p ≥ 9`,
positive `x ∈ IsBinaryFloat p`, and positive initial approximation `y` with
`|invSqrtRelErr x y| ≤ 2 * unitRoundoff p`, `rsqrtHalleyFromApprox p x y` is a faithful
precision-`p` rounding of `√(1 / x)`. -/
theorem isFaithfulRound_rsqrtHalleyFromApprox {p : ℕ} (hp : 9 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy0 : 0 < y)
    (hν_bound : |invSqrtRelErr x y| ≤ 2 * unitRoundoff p) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtHalleyFromApprox p x y) := by
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  set ν := invSqrtRelErr x y
  set r := rnDiv p 1 x
  set mxhalf := rnBinade p (-0.5 * x)
  set sigma := fma p r mxhalf 0.5
  set tau := fma p y y (-r)
  set nubar := fma p mxhalf tau sigma
  set t32 := rnBinade p ((3 / 2 : ℝ) * nubar)
  set nu := fma p t32 nubar nubar
  set w := y * nu + y
  obtain ⟨hu_pos, _, hz0, _, hrn_w, hν_abs, _, _, _, hw_bound⟩ :=
    rsqrtHalleyFromApprox_setup (by omega) hx hx0 hy0 hν_bound
  have hu_le9 : u ≤ 1 / 512 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-9 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 512 := by norm_num
  have hν3 : |ν| ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hν_abs 3
  have hu3 : u ^ 3 ≤ 1 / 512 * u ^ 2 := by nlinarith only [hu_pos, hu_le9, sq_nonneg u]
  have hw_le : |w - z| ≤ 31 * u ^ 2 * z := by
    have hν_cu : 25 * |ν| ^ 3 ≤ u ^ 2 := by nlinarith only [hν3, hu3, hu_pos]
    have hcoeff : 8 / 7 * (26 * u ^ 2 + 25 * |ν| ^ 3) ≤ 31 * u ^ 2 := by
      nlinarith only [hν_cu, hu_pos]
    calc |w - z| ≤ 8 / 7 * z * (26 * u ^ 2 + 25 * |ν| ^ 3) := hw_bound
      _ = z * (8 / 7 * (26 * u ^ 2 + 25 * |ν| ^ 3)) := by ring
      _ ≤ z * (31 * u ^ 2) := mul_le_mul_of_nonneg_left hcoeff hz0.le
      _ = 31 * u ^ 2 * z := by ring
  set e : ℤ := binadeExponent z
  have hz_ge : (2 : ℝ) ^ e ≤ z := by
    have h := zpow_binadeExponent_le_abs hz0.ne'
    rwa [abs_of_pos hz0] at h
  have hz_lt : z < (2 : ℝ) ^ (e + 1) := by
    have h := abs_lt_zpow_binadeExponent_add_one hz0.ne'
    rwa [abs_of_pos hz0] at h
  have h2ep : (2 : ℝ) ^ (e - (p : ℤ)) = u * (2 : ℝ) ^ e := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm, ← unitRoundoff_def]
  have hw_half_ulp : |w - z| < (1 / 4) * (2 : ℝ) ^ (e - (p : ℤ)) := by
    have h2e1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    have hu_sq9 : u ^ 2 ≤ 1 / 512 * u := by nlinarith only [hu_pos, hu_le9]
    have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hprod_pos : 0 < u * (2 : ℝ) ^ e := mul_pos hu_pos h2e_pos
    calc |w - z| ≤ 31 * u ^ 2 * z := hw_le
      _ ≤ 31 * (1 / 512 * u) * (2 * (2 : ℝ) ^ e) := by nlinarith only [hu_sq9, hz_lt, h2e1, h2e_pos]
      _ = (62 / 512) * (u * (2 : ℝ) ^ e) := by ring
      _ < (1 / 4) * (2 : ℝ) ^ (e - (p : ℤ)) := by rw [h2ep]; linarith only [hprod_pos]
  have h2ep_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (p : ℤ)) := by positivity
  rcases hz_ge.eq_or_lt with hz_eq | hz_gt
  · rw [hrn_w, ← hz_eq]
    refine isFaithfulRound_of_pow_two_dist_lt (by omega) e ?_
    change |w - (2 : ℝ) ^ e| < 1 / 2 * (2 : ℝ) ^ (e - (p : ℤ))
    rw [hz_eq]; linarith [hw_half_ulp, h2ep_pos]
  · by_cases hw_lo : (2 : ℝ) ^ e < w
    · by_cases hw_hi : w < (2 : ℝ) ^ (e + 1)
      · rw [hrn_w]
        exact isFaithfulRound_rnBinade_of_dist_lt_half_ulp (by omega) e hz_gt hz_lt hw_lo hw_hi
          (lt_of_lt_of_le hw_half_ulp (by linarith [h2ep_pos]))
      · have hw_ge_hi : (2 : ℝ) ^ (e + 1) ≤ w := not_lt.mp hw_hi
        have hstep : (2 : ℝ) ^ (e - (p : ℤ)) ≤ 1 / 2 * (2 : ℝ) ^ ((e + 1) - (p : ℤ)) := by
          rw [show (e + 1) - (p : ℤ) = (e - (p : ℤ)) + 1 by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          linarith only [h2ep_pos]
        have hw_dist_hi : |w - (2 : ℝ) ^ (e + 1)| < 1 / 2 * (2 : ℝ) ^ ((e + 1) - (p : ℤ)) := by
          rw [abs_lt]
          constructor <;>
            linarith only [(abs_lt.mp hw_half_ulp).2, hw_ge_hi, hz_lt, hstep, h2ep_pos]
        have hz_dist_hi : |z - (2 : ℝ) ^ (e + 1)| < 1 / 2 * (2 : ℝ) ^ ((e + 1) - (p : ℤ)) := by
          rw [abs_lt]
          constructor <;>
            linarith only [(abs_lt.mp hw_half_ulp).2, hw_ge_hi, hz_lt, hstep, h2ep_pos]
        have hrn_w_hi : rnBinade p w = (2 : ℝ) ^ (e + 1) :=
          (isFaithfulRound_of_pow_two_dist_lt (by omega) (e + 1) hw_dist_hi).eq_of_isBinaryFloat
            (isBinaryFloat_zpow_two (by omega) (e + 1))
        have hrn_z_hi : rnBinade p z = (2 : ℝ) ^ (e + 1) :=
          (isFaithfulRound_of_pow_two_dist_lt (by omega) (e + 1) hz_dist_hi).eq_of_isBinaryFloat
            (isBinaryFloat_zpow_two (by omega) (e + 1))
        rw [hrn_w, hrn_w_hi, ← hrn_z_hi]
        exact isFaithfulRound_rnBinade (by omega) z
    · have hw_le_2e : w ≤ (2 : ℝ) ^ e := not_lt.mp hw_lo
      have hz_close : z - (2 : ℝ) ^ e < (1 / 4) * (2 : ℝ) ^ (e - (p : ℤ)) := by
        linarith only [(abs_lt.mp hw_half_ulp).1, hw_le_2e]
      have hw_dist_2e : |w - (2 : ℝ) ^ e| < 1 / 2 * (2 : ℝ) ^ (e - (p : ℤ)) := by
        rw [abs_lt]
        constructor <;> linarith only [(abs_lt.mp hw_half_ulp).1, hw_le_2e, hz_gt, h2ep_pos]
      have hrn_2e : rnBinade p w = (2 : ℝ) ^ e := by
        have hf := isFaithfulRound_of_pow_two_dist_lt (by omega) e hw_dist_2e
        exact hf.eq_of_isBinaryFloat (isBinaryFloat_zpow_two (by omega) e)
      rw [hrn_w, hrn_2e, isFaithfulRound_iff]
      refine ⟨isBinaryFloat_zpow_two (by omega) e, ?_⟩
      rintro ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · linarith only [hz_gt, h1, h2]
      · have hv_gt : (2 : ℝ) ^ e < v := h1
        have hv_lt : v < (2 : ℝ) ^ (e + 1) := lt_of_le_of_lt h2 hz_lt
        have hv_pos : 0 < v := lt_trans (by positivity) hv_gt
        have hexp_v : binadeExponent v = e := by
          rw [binadeExponent_eq_iff hv_pos.ne', abs_of_pos hv_pos]; exact ⟨hv_gt.le, hv_lt⟩
        have hfix_v := rnBinade_eq_self_of_isBinaryFloat (by omega) hv
        rw [rnBinade_of_ne_zero p hv_pos.ne', binadeUlp_of_ne_zero p hv_pos.ne', hexp_v] at hfix_v
        set m : ℤ := roundEven (v / (2 : ℝ) ^ (e + 1 - (p : ℤ)))
        have hm_eq : v = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := hfix_v.symm
        have hpow_lo : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
          push_cast; have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        have hm_gt : (2 ^ (p - 1) : ℤ) < m := by
          have hmul : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) <
              (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
            rw [hpow_lo, ← hm_eq]; exact hv_gt
          exact_mod_cast lt_of_mul_lt_mul_right hmul
            (by positivity : 0 ≤ (2 : ℝ) ^ (e + 1 - (p : ℤ)))
        have hm_ge : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (show (2 ^ (p - 1) : ℤ) + 1 ≤ m by omega)
        have hmul2 := mul_le_mul_of_nonneg_right hm_ge
          (by positivity : 0 ≤ (2 : ℝ) ^ (e + 1 - (p : ℤ)))
        rw [← hm_eq, add_mul, one_mul, hpow_lo] at hmul2
        have hle_ulp : (2 : ℝ) ^ (e - (p : ℤ)) ≤ (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith only [hmul2, h2, hz_close, hle_ulp, h2ep_pos]

end GeneralHalleyCompensation

end Papers.arxiv_2112_14321
