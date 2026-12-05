module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10489.MainIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotic Remainder Analysis for the Left Half-Integral $K_0$ (`main.tex:165`)

Formalizes the discrepancy in `main.tex:165` (`arXiv:2107.10489`),
which asserts that the two-term Taylor expansion of $K_0(\alpha, m)$ has remainder $O(m^{-2})$.
At $\alpha = 1 / 2$, we prove the exact limit
$$m^{1/2} \bigl(K_0(m) - T_1(m) - T_2(m)\bigr) \longrightarrow \frac{1}{24} \quad (m \to \infty),$$
and deduce that the residual is not $O(m^{-2})$.

## Main declarations

* `Papers.arxiv_2107_10489.DiscreteFractional.leftHalfKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.leftHalfTaylor1`,
  `Papers.arxiv_2107_10489.DiscreteFractional.leftHalfTaylor2`: the left half-integral
  $K_0(\alpha, m)$ and the two printed Taylor terms from `main.tex:165`.
* `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_sqrt_leftHalfKernel_sub_taylor`: exact
  $1 / 24$ limit of $m^{1/2}(K_0(1/2, m) - T_1(1/2, m) - T_2(1/2, m))$.
* `Papers.arxiv_2107_10489.DiscreteFractional.not_leftHalfKernel_sub_taylor_O_inv_sq`: disproof of
  the $O(m^{-2})$ remainder claim at $\alpha = 1 / 2$.

## Source correspondence

* `main.tex:165` (`arXiv:2107.10489`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

/-- Left half-integral
$K_0(\alpha, m) := m^2 \int_{1/m}^{1/2} \mathrm{scaledEMKernel}_\alpha(m, y)\,dy$
(`main.tex:161`). -/
noncomputable def leftHalfKernel (α : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y

/-- Definitional unfolding of `DiscreteFractional.leftHalfKernel`. -/
lemma leftHalfKernel_def (α : ℝ) (m : ℕ) :
    leftHalfKernel α m = (m : ℝ) ^ 2 * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y :=
  rfl

/-- Leading asymptotic term $\alpha(1-\alpha)\int_{1/m}^{1/2} (1 - y)^{\alpha - 1} y^{-\alpha}\,dy$
in `main.tex:165`. -/
noncomputable def leftHalfTaylor1 (α : ℝ) (m : ℕ) : ℝ :=
  α * (1 - α) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)

/-- Definitional unfolding of `DiscreteFractional.leftHalfTaylor1`. -/
lemma leftHalfTaylor1_def (α : ℝ) (m : ℕ) :
    leftHalfTaylor1 α m =
      α * (1 - α) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α) :=
  rfl

/-- Second-order Taylor correction term
$\frac{\alpha(1-\alpha)}{2m}\int_{1/m}^{1/2}(1-y)^{\alpha-2} y^{-\alpha-1}(\alpha-y)\,dy$
in `main.tex:165`. -/
noncomputable def leftHalfTaylor2 (α : ℝ) (m : ℕ) : ℝ :=
  (α * (1 - α) / (2 * (m : ℝ))) *
    ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 - y) ^ (α - 2) * y ^ (-α - 1) * (α - y)

/-- Definitional unfolding of `DiscreteFractional.leftHalfTaylor2`. -/
lemma leftHalfTaylor2_def (α : ℝ) (m : ℕ) :
    leftHalfTaylor2 α m =
      (α * (1 - α) / (2 * (m : ℝ))) *
        ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 - y) ^ (α - 2) * y ^ (-α - 1) * (α - y) :=
  rfl

private lemma sqrt_one_add_taylor_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |√(1 + t) - (1 + t / 2 - t ^ 2 / 8)| ≤ t ^ 3 / 16 := by
  set p : ℝ := 1 + t / 2 - t ^ 2 / 8
  have hp_ge : 1 ≤ p := by dsimp only [p]; nlinarith
  have hsq_pos : 1 ≤ √(1 + t) := Real.le_sqrt_of_sq_le (by linarith)
  have hsum_ge : 2 ≤ p + √(1 + t) := by linarith
  have hdiff_sq : p ^ 2 - (√(1 + t)) ^ 2 = -t ^ 3 / 8 + t ^ 4 / 64 := by
    rw [Real.sq_sqrt (by linarith)]; dsimp only [p]; ring
  have hprod : (√(1 + t) - p) * (p + √(1 + t)) = t ^ 3 / 8 - t ^ 4 / 64 := by
    linarith [show (√(1 + t) - p) * (p + √(1 + t)) = (√(1 + t)) ^ 2 - p ^ 2 by ring, hdiff_sq]
  have hnum_nn : 0 ≤ t ^ 3 / 8 - t ^ 4 / 64 := by
    have : t ^ 3 * (8 - t) ≥ 0 := mul_nonneg (pow_nonneg ht0 3) (by linarith)
    linarith
  have hnum_le : t ^ 3 / 8 - t ^ 4 / 64 ≤ t ^ 3 / 8 := by linarith [pow_nonneg ht0 4]
  have hdiff_eq : √(1 + t) - p = (t ^ 3 / 8 - t ^ 4 / 64) / (p + √(1 + t)) :=
    eq_div_of_mul_eq (by linarith) hprod
  have hdiff_nn : 0 ≤ √(1 + t) - p := by rw [hdiff_eq]; positivity
  rw [abs_of_nonneg hdiff_nn, hdiff_eq]
  calc
    (t ^ 3 / 8 - t ^ 4 / 64) / (p + √(1 + t)) ≤ (t ^ 3 / 8) / 2 := by gcongr
    _ = t ^ 3 / 16 := by ring

private lemma sqrt_one_sub_taylor_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ 1 - t / 2 - t ^ 2 / 8 - √(1 - t) ∧
      1 - t / 2 - t ^ 2 / 8 - √(1 - t) ≤ (3 / 8 : ℝ) * t ^ 3 := by
  set p : ℝ := 1 - t / 2 - t ^ 2 / 8
  have hp_ge : 3 / 8 ≤ p := by dsimp only [p]; nlinarith
  have hsq_nn : 0 ≤ √(1 - t) := Real.sqrt_nonneg _
  have hdiff_sq : p ^ 2 - (√(1 - t)) ^ 2 = t ^ 3 / 8 + t ^ 4 / 64 := by
    rw [Real.sq_sqrt (by linarith)]; dsimp only [p]; ring
  have hprod : (p - √(1 - t)) * (p + √(1 - t)) = t ^ 3 / 8 + t ^ 4 / 64 := by
    linarith [show (p - √(1 - t)) * (p + √(1 - t)) = p ^ 2 - (√(1 - t)) ^ 2 by ring, hdiff_sq]
  have hsum_ge : 3 / 8 ≤ p + √(1 - t) := by linarith
  have hrat : p - √(1 - t) = (t ^ 3 / 8 + t ^ 4 / 64) / (p + √(1 - t)) :=
    eq_div_of_mul_eq (by linarith) hprod
  have hnn : 0 ≤ p - √(1 - t) := by rw [hrat]; positivity
  have hnum_le : t ^ 3 / 8 + t ^ 4 / 64 ≤ (9 / 64 : ℝ) * t ^ 3 := by
    have ht4 : t ^ 4 ≤ t ^ 3 := by
      rw [show t ^ 4 = t ^ 3 * t by ring]
      exact mul_le_of_le_one_right (pow_nonneg ht0.le 3) ht1
    linarith
  refine ⟨hnn, ?_⟩
  calc
    p - √(1 - t) = (t ^ 3 / 8 + t ^ 4 / 64) / (p + √(1 - t)) := hrat
    _ ≤ ((9 / 64 : ℝ) * t ^ 3) / (3 / 8 : ℝ) := by gcongr
    _ = (3 / 8 : ℝ) * t ^ 3 := by ring

private lemma one_sub_three_halves_rpow_err {u : ℝ} (hu : 2 ≤ u) :
    |(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) - (2 / 3 : ℝ) * (u - 1) ^ (3 / 2 : ℝ) -
        u ^ (1 / 2 : ℝ) + (1 / 4 : ℝ) * u ^ (-1 / 2 : ℝ)| ≤
      (1 / 3 : ℝ) * u ^ (-3 / 2 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  set t : ℝ := 1 / u
  have ht0 : 0 < t := by positivity
  have ht12 : t ≤ 1 / 2 := by dsimp only [t]; rw [one_div_le hu_pos (by norm_num)]; linarith
  set q : ℝ := 1 - (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2
  have hq_ge : 1 / 4 ≤ q := by dsimp only [q]; nlinarith
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have hpow32 : (1 - t) ^ (3 / 2 : ℝ) = (1 - t) * √(1 - t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hq_sq : q ^ 2 - (1 - t) ^ 3 = -(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4 := by
    dsimp only [q]; ring
  have hr_sq : (1 - t) ^ (3 / 2 : ℝ) * (1 - t) ^ (3 / 2 : ℝ) = (1 - t) ^ 3 := by
    rw [hpow32]
    calc
      (1 - t) * √(1 - t) * ((1 - t) * √(1 - t)) = (1 - t) ^ 2 * (√(1 - t) * √(1 - t)) := by ring
      _ = (1 - t) ^ 2 * (1 - t) := by rw [Real.mul_self_sqrt h1t_nn]
      _ = (1 - t) ^ 3 := by ring
  have hprod : (q - (1 - t) ^ (3 / 2 : ℝ)) * (q + (1 - t) ^ (3 / 2 : ℝ)) =
      -(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4 := by
    calc
      (q - (1 - t) ^ (3 / 2 : ℝ)) * (q + (1 - t) ^ (3 / 2 : ℝ)) =
        q ^ 2 - (1 - t) ^ (3 / 2 : ℝ) * (1 - t) ^ (3 / 2 : ℝ) := by ring
      _ = q ^ 2 - (1 - t) ^ 3 := by rw [hr_sq]
      _ = -(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4 := hq_sq
  have hsum_pos : 1 / 4 ≤ q + (1 - t) ^ (3 / 2 : ℝ) := by
    have : 0 ≤ (1 - t) ^ (3 / 2 : ℝ) := Real.rpow_nonneg h1t_nn _
    linarith
  have ht4_le : t ^ 4 ≤ (1 / 2 : ℝ) * t ^ 3 := by
    calc
      t ^ 4 = t * t ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * t ^ 3 := mul_le_mul_of_nonneg_right ht12 (pow_nonneg ht0.le 3)
  have habs_num : |-(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4| ≤ (1 / 8 : ℝ) * t ^ 3 := by
    have h1 : -(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4 ≤ 0 := by
      linarith [ht4_le, pow_nonneg ht0.le 3]
    have h2 : 0 ≤ (9 / 64 : ℝ) * t ^ 4 := by positivity
    rw [abs_of_nonpos h1]
    linarith
  have hq_err : |q - (1 - t) ^ (3 / 2 : ℝ)| ≤ (1 / 2 : ℝ) * t ^ 3 := by
    have hdiv := eq_div_of_mul_eq (by linarith : q + (1 - t) ^ (3 / 2 : ℝ) ≠ 0) hprod
    rw [hdiv, abs_div, abs_of_pos (by linarith : 0 < q + (1 - t) ^ (3 / 2 : ℝ))]
    calc
      |-(1 / 8 : ℝ) * t ^ 3 + (9 / 64 : ℝ) * t ^ 4| / (q + (1 - t) ^ (3 / 2 : ℝ))
        ≤ ((1 / 8 : ℝ) * t ^ 3) / (1 / 4 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * t ^ 3 := by ring
  have heval : (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) - (2 / 3 : ℝ) * (u - 1) ^ (3 / 2 : ℝ) -
        u ^ (1 / 2 : ℝ) + (1 / 4 : ℝ) * u ^ (-1 / 2 : ℝ) =
      (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) * (q - (1 - t) ^ (3 / 2 : ℝ)) := by
    have hu1 : u - 1 = u * (1 - t) := by dsimp only [t]; field_simp [hu_pos.ne']
    have hu12 : u ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) * t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hu_pos, Real.rpow_one]
      dsimp only [t]; field_simp [hu_pos.ne']
    have hum12 : u ^ (-1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) * t ^ 2 := by
      rw [show (3 / 2 : ℝ) = 2 + (-1 / 2 : ℝ) by ring, Real.rpow_add hu_pos,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [t]; field_simp [hu_pos.ne']
    rw [hu1, Real.mul_rpow hu_pos.le h1t_nn, hu12, hum12]
    dsimp only [q]; ring
  rw [heval, abs_mul,
    abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hu_pos _))]
  have hpow_eq : u ^ (3 / 2 : ℝ) * t ^ 3 = u ^ (-3 / 2 : ℝ) := by
    have ht3 : t ^ 3 = u ^ (-3 : ℝ) := by
      dsimp only [t]
      rw [one_div, inv_pow, ← Real.rpow_natCast u 3, ← Real.rpow_neg hu_pos.le]
      norm_num
    rw [ht3, ← Real.rpow_add hu_pos]; norm_num
  calc
    (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) * |q - (1 - t) ^ (3 / 2 : ℝ)|
      ≤ (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) * ((1 / 2 : ℝ) * t ^ 3) := by gcongr
    _ = (1 / 3 : ℝ) * (u ^ (3 / 2 : ℝ) * t ^ 3) := by ring
    _ = (1 / 3 : ℝ) * u ^ (-3 / 2 : ℝ) := by rw [hpow_eq]

private lemma leftHalf_res_split {m : ℕ} (hm : 4 ≤ m) :
    leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m =
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        ((m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) *
            ((m : ℝ) * (√y - √(y - 1 / (m : ℝ)))) -
          (1 / 4 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
          (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) * (1 / 2 - y)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have hI0 : IntervalIntegrable (fun y : ℝ ↦
      (m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) *
        ((m : ℝ) * (√y - √(y - 1 / (m : ℝ))))) volume (1 / (m : ℝ)) (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc h1m_le (by fun_prop)
  have hc_pow (c a b : ℝ) :
      ContinuousOn (fun y : ℝ ↦ c * (1 - y) ^ a * y ^ b) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    (continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2]))).mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1, h1m_pos]))
  have hI1 : IntervalIntegrable (fun y : ℝ ↦
      (1 / 4 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ)) volume (1 / (m : ℝ)) (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc h1m_le (hc_pow _ _ _)
  have hI2 : IntervalIntegrable (fun y : ℝ ↦
      (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) * (1 / 2 - y))
      volume (1 / (m : ℝ)) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h1m_le ?_
    exact (hc_pow _ _ _).mul (by fun_prop)
  have hK : leftHalfKernel (1 / 2) m = ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
      (m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) *
        ((m : ℝ) * (√y - √(y - 1 / (m : ℝ)))) := by
    rw [leftHalfKernel_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [scaledEMKernel_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hT1 : leftHalfTaylor1 (1 / 2) m = ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
      (1 / 4 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) := by
    rw [leftHalfTaylor1_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num,
      show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    ring
  have hT2 : leftHalfTaylor2 (1 / 2) m = ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
      (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) * (1 / 2 - y) := by
    rw [leftHalfTaylor2_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * (m : ℝ)) = 1 / (8 * (m : ℝ)) by ring,
      show (1 / 2 : ℝ) - 2 = -3 / 2 by norm_num,
      show -(1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    ring
  rw [hK, hT1, hT2, ← intervalIntegral.integral_sub hI0 hI1,
    ← intervalIntegral.integral_sub (hI0.sub hI1) hI2]

private lemma leftHalf_pieceB_bd {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        ((m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) -
          (1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) +
          (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)) *
          ((m : ℝ) * (√y - √(y - 1 / (m : ℝ))))| ≤ 1 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (√y - √(y - 1 / (m : ℝ)))
  let e₁ : ℝ → ℝ := fun y ↦
    (m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) -
      (1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) +
      (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)
  have he₁_c : ContinuousOn e₁ (Icc (1 / (m : ℝ)) (1 / 2)) := by
    have hu (p : ℝ) : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ p) (Icc (1 / (m : ℝ)) (1 / 2)) :=
      ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2])
    exact ((by fun_prop : ContinuousOn (fun y : ℝ ↦
      (m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y))) _).sub
      (continuousOn_const.mul (hu _))).add (continuousOn_const.mul (hu _))
  have hd₂_c : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := by fun_prop
  have hi_B : IntervalIntegrable (fun y ↦ e₁ y * d₂ y) volume (1 / (m : ℝ)) (1 / 2) :=
    (he₁_c.mul hd₂_c).intervalIntegrable_of_Icc h1m_le
  have he₁_bd : ∀ y ∈ Icc (1 / (m : ℝ)) (1 / 2), |e₁ y| ≤ 1 / (m : ℝ) ^ 2 := fun y hy ↦ by
    set w : ℝ := 1 - y
    have hw_ge : 1 / 2 ≤ w := by dsimp only [w]; linarith [hy.2]
    have hw_pos : 0 < w := by linarith
    set t : ℝ := 1 / ((m : ℝ) * w)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      dsimp only [t]; rw [one_div_le (by positivity) (by norm_num)]; nlinarith
    have hsqw : w ^ (-1 / 2 : ℝ) = (√w)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hw_pos.le, Real.sqrt_eq_rpow]
    have hsqw3 : w ^ (-3 / 2 : ℝ) = (w * √w)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = -1 + (-1 / 2 : ℝ) by ring, Real.rpow_add hw_pos,
        Real.rpow_neg_one, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hw_pos.le,
        Real.sqrt_eq_rpow, mul_inv_rev]
      ring
    have hsqrt1t : √(w + 1 / (m : ℝ)) = √w * √(1 + t) := by
      rw [← Real.sqrt_mul hw_pos.le]
      congr 1; dsimp only [t]; field_simp [hw_pos.ne', hm_pos.ne']
    have he1_eq : e₁ y = (m : ℝ) * √w * (√(1 + t) - (1 + t / 2 - t ^ 2 / 8)) := by
      dsimp only [e₁]
      change (m : ℝ) * (√(w + 1 / (m : ℝ)) - √w) - (1 / 2 : ℝ) * w ^ (-1 / 2 : ℝ) +
        (1 / (8 * (m : ℝ))) * w ^ (-3 / 2 : ℝ) = _
      rw [hsqrt1t, hsqw, hsqw3]
      dsimp only [t]
      field_simp [hm_pos.ne', hw_pos.ne', (Real.sqrt_pos.mpr hw_pos).ne']
      rw [Real.sq_sqrt hw_pos.le]; ring
    rw [he1_eq, abs_mul, abs_of_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg _))]
    have herr := sqrt_one_add_taylor_err ht0 ht1
    have hw2_ge : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith
    have hsqw_ge : (1 / 2 : ℝ) ≤ √w := Real.le_sqrt_of_sq_le (by linarith)
    have hprod_ge : 2 ≤ 16 * w ^ 2 * √w := by nlinarith
    calc
      (m : ℝ) * √w * |√(1 + t) - (1 + t / 2 - t ^ 2 / 8)|
        ≤ (m : ℝ) * √w * (t ^ 3 / 16) := by gcongr
      _ = (m : ℝ) * √w * ((1 / ((m : ℝ) * w)) ^ 3 / 16) := rfl
      _ = 1 / ((m : ℝ) ^ 2 * (16 * w ^ 2 * √w)) := by
          field_simp [hm_pos.ne', hw_pos.ne', (Real.sqrt_pos.mpr hw_pos).ne']
          rw [Real.sq_sqrt hw_pos.le]
      _ ≤ 1 / ((m : ℝ) ^ 2 * 2) := by gcongr
      _ ≤ 1 / (m : ℝ) ^ 2 := by gcongr; nlinarith
  have hd₂_int_le : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y ≤ 1 := by
    have hle := integral_diff2_half_le (α := 1 / 2) (by norm_num) hm
    have heq : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y =
        (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
          (y ^ (1 - (1 / 2 : ℝ)) - (y - 1 / (m : ℝ)) ^ (1 - (1 / 2 : ℝ))) := by
      dsimp only [d₂]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    rw [heq]; exact hle
  have hd₂_nn : ∀ y ∈ Icc (1 / (m : ℝ)) (1 / 2), 0 ≤ d₂ y := fun y hy ↦
    mul_nonneg hm_pos.le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [div_pos one_pos hm_pos])))
  calc
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y|
      ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), |e₁ y * d₂ y| :=
        abs_integral_le_integral_abs h1m_le
    _ ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / (m : ℝ) ^ 2) * d₂ y := by
        refine intervalIntegral.integral_mono_on h1m_le hi_B.abs
          ((continuousOn_const.mul hd₂_c).intervalIntegrable_of_Icc h1m_le) fun y hy ↦ ?_
        rw [abs_mul, abs_of_nonneg (hd₂_nn y hy)]
        exact mul_le_mul_of_nonneg_right (he₁_bd y hy) (hd₂_nn y hy)
    _ = (1 / (m : ℝ) ^ 2) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (m : ℝ) ^ 2) * 1 := by gcongr
    _ = 1 / (m : ℝ) ^ 2 := mul_one _

private lemma leftHalf_pieceC_bd {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        (-(1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)) *
          ((m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ))| ≤
      1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  let ψ₁ : ℝ → ℝ := fun y ↦ -(1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (√y - √(y - 1 / (m : ℝ)))
  let φ₂ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ)
  have hψ₁_c : ContinuousOn ψ₁ (Icc (1 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2]))
  have hd₂_c : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := by fun_prop
  have hφ₂_c : ContinuousOn φ₂ (Icc (1 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1, h1m_pos]))
  have hi_C : IntervalIntegrable (fun y ↦ ψ₁ y * (d₂ y - φ₂ y)) volume (1 / (m : ℝ)) (1 / 2) :=
    (hψ₁_c.mul (hd₂_c.sub hφ₂_c)).intervalIntegrable_of_Icc h1m_le
  have hψ₁_bd : ∀ y ∈ Icc (1 / (m : ℝ)) (1 / 2), |ψ₁ y| ≤ 1 / (2 * (m : ℝ)) := fun y hy ↦ by
    have hpow : (1 - y) ^ (-3 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hy.2]) (by norm_num)
    have hpow4 : (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) ≤ 4 := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
        one_div, Real.inv_rpow (by norm_num), inv_inv]
      calc
        (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        _ ≤ 2 * 2 := by gcongr; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        _ = 4 := by norm_num
    dsimp only [ψ₁]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _)]
    calc
      1 / (8 * (m : ℝ)) * (1 - y) ^ (-3 / 2 : ℝ) ≤ 1 / (8 * (m : ℝ)) * 4 := by gcongr; linarith
      _ = 1 / (2 * (m : ℝ)) := by ring
  have hd₂_ge_φ₂ : ∀ y ∈ Icc (1 / (m : ℝ)) (1 / 2), 0 ≤ d₂ y - φ₂ y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · dsimp only [d₂, φ₂]
      rw [sub_self, Real.sqrt_zero, sub_zero, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, neg_neg, ← Real.sqrt_eq_rpow]
      have hsq : (m : ℝ) * √((m : ℝ)⁻¹) = √(m : ℝ) := by
        rw [Real.sqrt_inv]
        conv_lhs => lhs; rw [← Real.mul_self_sqrt hm_pos.le]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      rw [hsq]; linarith [Real.sqrt_nonneg (m : ℝ)]
    · have hy_sub : 0 < y - 1 / (m : ℝ) := sub_pos.mpr hy_gt
      have hm0 := (mvt_diff_rpow_Ioo (γ := 1 / 2) (by norm_num) (by norm_num)
        hy_sub (by linarith [h1m_pos] : y - 1 / (m : ℝ) < y)).1
      have heq : (y ^ (1 / 2 : ℝ) - (y - 1 / (m : ℝ)) ^ (1 / 2 : ℝ)) /
            (y - (y - 1 / (m : ℝ))) = d₂ y := by
        dsimp only [d₂]; simp only [← Real.sqrt_eq_rpow]; field_simp [hm_pos.ne']; ring_nf
      rw [heq, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring] at hm0
      dsimp only [φ₂]; rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]; linarith
  have hd₂_int_le : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y ≤ 1 := by
    have hle := integral_diff2_half_le (α := 1 / 2) (by norm_num) hm
    rw [show (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y) =
        (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
          (y ^ (1 - (1 / 2 : ℝ)) - (y - 1 / (m : ℝ)) ^ (1 - (1 / 2 : ℝ))) from by
      dsimp only [d₂]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]]
    exact hle
  have hint_diff : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (d₂ y - φ₂ y) ≤ 1 := by
    rw [intervalIntegral.integral_sub (hd₂_c.intervalIntegrable_of_Icc h1m_le)
      (hφ₂_c.intervalIntegrable_of_Icc h1m_le)]
    have hφ_nn : 0 ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), φ₂ y :=
      intervalIntegral.integral_nonneg h1m_le fun y hy ↦ by
        have hy0 : 0 ≤ y := le_trans h1m_pos.le hy.1
        dsimp only [φ₂]; positivity
    linarith
  calc
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y)|
      ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), |ψ₁ y * (d₂ y - φ₂ y)| :=
        abs_integral_le_integral_abs h1m_le
    _ ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / (2 * (m : ℝ))) * (d₂ y - φ₂ y) := by
        refine intervalIntegral.integral_mono_on h1m_le hi_C.abs
          ((continuousOn_const.mul (hd₂_c.sub hφ₂_c)).intervalIntegrable_of_Icc h1m_le)
          fun y hy ↦ ?_
        rw [abs_mul, abs_of_nonneg (hd₂_ge_φ₂ y hy)]
        exact mul_le_mul_of_nonneg_right (hψ₁_bd y hy) (hd₂_ge_φ₂ y hy)
    _ = (1 / (2 * (m : ℝ))) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (d₂ y - φ₂ y) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (2 * (m : ℝ))) * 1 := by gcongr
    _ = 1 / (2 * (m : ℝ)) := mul_one _

private lemma leftHalf_e₂_bounds {m : ℕ} (hm : 4 ≤ m) {y : ℝ}
    (hy : y ∈ Icc (1 / (m : ℝ)) (1 / 2)) :
    let e₂ := (m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
      (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ)
    0 ≤ e₂ ∧ e₂ ≤ (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-5 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have hy_pos : 0 < y := lt_of_lt_of_le h1m_pos hy.1
  set u : ℝ := (m : ℝ) * y
  have hu1 : 1 ≤ u := by
    dsimp only [u]
    calc (1 : ℝ) = (m : ℝ) * (1 / (m : ℝ)) := (mul_one_div_cancel hm_pos.ne').symm
      _ ≤ (m : ℝ) * y := mul_le_mul_of_nonneg_left hy.1 hm_pos.le
  set t : ℝ := 1 / u
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hu1 (by linarith)
  have hbt := sqrt_one_sub_taylor_bounds ht0 ht1
  have hsqy : y ^ (-1 / 2 : ℝ) = (√y)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hy_pos.le, Real.sqrt_eq_rpow]
  have hsqy3 : y ^ (-3 / 2 : ℝ) = (y * √y)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -1 + (-1 / 2 : ℝ) by ring, Real.rpow_add hy_pos,
      Real.rpow_neg_one, hsqy]
    ring
  have hsqrty : √(y - 1 / (m : ℝ)) = √y * √(1 - t) := by
    rw [← Real.sqrt_mul hy_pos.le]
    congr 1; dsimp only [t, u]; field_simp [hm_pos.ne', hy_pos.ne']
  have he2_eq : (m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
        (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ) =
      (m : ℝ) * √y * (1 - t / 2 - t ^ 2 / 8 - √(1 - t)) := by
    rw [hsqrty, hsqy, hsqy3]
    dsimp only [t, u]
    field_simp [hm_pos.ne', hy_pos.ne', (Real.sqrt_pos.mpr hy_pos).ne']
    rw [Real.sq_sqrt hy_pos.le]; ring
  rw [he2_eq]
  refine ⟨mul_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg _)) hbt.1, ?_⟩
  have hstep : (m : ℝ) * √y * (1 - t / 2 - t ^ 2 / 8 - √(1 - t)) ≤
      (m : ℝ) * √y * ((3 / 8 : ℝ) * t ^ 3) :=
    mul_le_mul_of_nonneg_left hbt.2 (mul_nonneg hm_pos.le (Real.sqrt_nonneg _))
  have hrhs : (m : ℝ) * √y * ((3 / 8 : ℝ) * t ^ 3) =
      (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-5 / 2 : ℝ) := by
    have hm2 : (m : ℝ) ^ (-2 : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
    have hy52 : y ^ (-5 / 2 : ℝ) = (y ^ 2 * √y)⁻¹ := by
      rw [show (-5 / 2 : ℝ) = -((2 : ℕ) : ℝ) + (-1 / 2 : ℝ) by norm_num, Real.rpow_add hy_pos,
        Real.rpow_neg hy_pos.le, Real.rpow_natCast, hsqy]
      ring
    rw [hm2, hy52]
    dsimp only [t, u]
    field_simp [hm_pos.ne', hy_pos.ne', (Real.sqrt_pos.mpr hy_pos).ne']
    rw [Real.sq_sqrt hy_pos.le]
  linarith

private lemma leftHalf_pieceA1_bd {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        ((1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) - 1 / 2) *
          ((m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
            (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ))| ≤
      (3 / 4 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  let φ₁ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ)
  let e₂ : ℝ → ℝ := fun y ↦
    (m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
      (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ)
  have hc_y (p : ℝ) : ContinuousOn (fun y : ℝ ↦ y ^ p) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1, h1m_pos])
  have hφ₁_c : ContinuousOn φ₁ (Icc (1 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2]))
  have he₂_c : ContinuousOn e₂ (Icc (1 / (m : ℝ)) (1 / 2)) :=
    ((by fun_prop : ContinuousOn (fun y : ℝ ↦ (m : ℝ) * (√y - √(y - 1 / (m : ℝ)))) _).sub
      (continuousOn_const.mul (hc_y _))).sub (continuousOn_const.mul (hc_y _))
  have hi_A1 : IntervalIntegrable (fun y ↦ (φ₁ y - 1 / 2) * e₂ y) volume (1 / (m : ℝ)) (1 / 2) :=
    ((hφ₁_c.sub continuousOn_const).mul he₂_c).intervalIntegrable_of_Icc h1m_le
  have hmono : ∀ y ∈ Icc (1 / (m : ℝ)) (1 / 2),
      |(φ₁ y - 1 / 2) * e₂ y| ≤ (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-3 / 2 : ℝ) := by
    intro y hy
    have h1y_pos : 0 < 1 - y := by linarith [hy.2]
    have hφ_nn : 0 ≤ φ₁ y - 1 / 2 := by
      dsimp only [φ₁]
      have hle : 1 ≤ (1 - y) ^ (-1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_nonpos h1y_pos (by linarith [hy.1, h1m_pos] : 1 - y ≤ 1)
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      linarith
    have hφ_le : φ₁ y - 1 / 2 ≤ y := by
      have h1 : (1 - y) ^ (-1 / 2 : ℝ) ≤ (1 - y) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h1y_pos (by linarith [hy.1, h1m_pos]) (by norm_num)
      rw [Real.rpow_neg_one] at h1
      have h2 : (1 - y)⁻¹ - 1 ≤ 2 * y := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1y_pos]; nlinarith [hy.1, hy.2, h1m_pos]
      dsimp only [φ₁]; linarith
    have hy_pos : 0 < y := lt_of_lt_of_le h1m_pos hy.1
    have he2 := leftHalf_e₂_bounds hm hy
    rw [abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg he2.1]
    calc
      (φ₁ y - 1 / 2) * e₂ y ≤ y * ((3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-5 / 2 : ℝ)) :=
        mul_le_mul hφ_le he2.2 he2.1 (by linarith)
      _ = (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-3 / 2 : ℝ) := by
        have hy_mul : y * y ^ (-5 / 2 : ℝ) = y ^ (-3 / 2 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one y]
          rw [← Real.rpow_add hy_pos]; norm_num
        calc
          y * ((3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-5 / 2 : ℝ)) =
            (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (y * y ^ (-5 / 2 : ℝ)) := by ring
          _ = (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-3 / 2 : ℝ) := by rw [hy_mul]
  have hint_y32 : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), y ^ (-3 / 2 : ℝ) ≤
      2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le h1m_le]; intro h0; linarith [h0.1, h1m_pos]⟩)]
    have h12_nn : 0 ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hm12 : (1 / (m : ℝ)) ^ (-1 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, one_div, Real.inv_rpow hm_pos.le,
        ← Real.rpow_neg hm_pos.le, neg_neg]
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by ring, hm12]
    linarith
  calc
    |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y|
      ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), |(φ₁ y - 1 / 2) * e₂ y| :=
        abs_integral_le_integral_abs h1m_le
    _ ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * y ^ (-3 / 2 : ℝ) :=
        intervalIntegral.integral_mono_on h1m_le hi_A1.abs
          ((continuousOn_const.mul (hc_y _)).intervalIntegrable_of_Icc h1m_le) hmono
    _ = (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), y ^ (-3 / 2 : ℝ) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (2 * (m : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = (3 / 4 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ) := by
        have hp : (m : ℝ) ^ (-2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        calc
          (3 / 8 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (2 * (m : ℝ) ^ (1 / 2 : ℝ)) =
            (3 / 4 : ℝ) * ((m : ℝ) ^ (-2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = (3 / 4 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ) := by rw [hp]

private lemma leftHalf_pieceA2_bd {m : ℕ} (hm : 4 ≤ m) :
    |(m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        (1 / 2 : ℝ) * ((m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
          (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ))) - (1 / 24 : ℝ)| ≤
      (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have hm2_ge : (2 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  let e₂ : ℝ → ℝ := fun y ↦
    (m : ℝ) * (√y - √(y - 1 / (m : ℝ))) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
      (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ)
  let g : ℝ → ℝ := fun u ↦ √u - √(u - 1) - (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) -
    (1 / 8 : ℝ) * u ^ (-3 / 2 : ℝ)
  let F : ℝ → ℝ := fun u ↦ (2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) -
    (2 / 3 : ℝ) * (u - 1) ^ (3 / 2 : ℝ) - u ^ (1 / 2 : ℝ) + (1 / 4 : ℝ) * u ^ (-1 / 2 : ℝ)
  have hscale : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₂ y =
      (m : ℝ) ^ (-1 / 2 : ℝ) * ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := 1 / (m : ℝ)) (b := 1 / 2)
      (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) - (u - 1) ^ (1 / 2 : ℝ) -
        (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) - (1 / 8 : ℝ) * u ^ (-3 / 2 : ℝ)) hm_pos.ne'
    have hmul1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
    have hmul2 : (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 := by ring
    rw [hmul1, hmul2, smul_eq_mul] at hcomp
    have he₂_pull : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₂ y =
        (m : ℝ) ^ (1 / 2 : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
          (((m : ℝ) * y) ^ (1 / 2 : ℝ) - ((m : ℝ) * y - 1) ^ (1 / 2 : ℝ) -
            (1 / 2 : ℝ) * ((m : ℝ) * y) ^ (-1 / 2 : ℝ) -
            (1 / 8 : ℝ) * ((m : ℝ) * y) ^ (-3 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le h1m_le] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le h1m_pos hy.1
      have hy_sub : 0 ≤ y - 1 / (m : ℝ) := sub_nonneg.mpr hy.1
      have h1 : ((m : ℝ) * y) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * √y := by
        rw [Real.mul_rpow hm_pos.le hy_pos.le, Real.sqrt_eq_rpow]
      have h2 : ((m : ℝ) * y - 1) ^ (1 / 2 : ℝ) =
          (m : ℝ) ^ (1 / 2 : ℝ) * √(y - 1 / (m : ℝ)) := by
        rw [show (m : ℝ) * y - 1 = (m : ℝ) * (y - 1 / (m : ℝ)) by
          field_simp [hm_pos.ne'], Real.mul_rpow hm_pos.le hy_sub, Real.sqrt_eq_rpow]
      have h3 : ((m : ℝ) * y) ^ (-1 / 2 : ℝ) = (m : ℝ) ^ (-1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) :=
        Real.mul_rpow hm_pos.le hy_pos.le
      have h4 : ((m : ℝ) * y) ^ (-3 / 2 : ℝ) = (m : ℝ) ^ (-3 / 2 : ℝ) * y ^ (-3 / 2 : ℝ) :=
        Real.mul_rpow hm_pos.le hy_pos.le
      have hmA : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
      have hmB : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ) = 1 / (m : ℝ) := by
        rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by ring,
          Real.rpow_neg_one, one_div]
      have hmC : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
        rw [← Real.rpow_add hm_pos, add_halves, Real.rpow_one]
      dsimp only [e₂]
      rw [mul_sub, mul_sub, mul_sub, h1, h2, h3, h4]
      calc
        (m : ℝ) * √y - (m : ℝ) * √(y - 1 / (m : ℝ)) - (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) -
            (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ) =
          ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * √y -
            ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) * √(y - 1 / (m : ℝ)) -
            (1 / 2 : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ)) * y ^ (-1 / 2 : ℝ) -
            (1 / 8 : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ)) * y ^ (-3 / 2 : ℝ) := by
          rw [hmA, hmB, hmC]; ring
        _ = _ := by ring
    rw [he₂_pull, hcomp]
    have hg_congr : ∫ u in (1 : ℝ)..((m : ℝ) / 2),
          (u ^ (1 / 2 : ℝ) - (u - 1) ^ (1 / 2 : ℝ) -
            (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) - (1 / 8 : ℝ) * u ^ (-3 / 2 : ℝ)) =
        ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [g]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [hg_congr]
    have hm_pow : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; norm_num
    calc
      (m : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ)⁻¹ * ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u) =
        ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹) * ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u := by ring
      _ = (m : ℝ) ^ (-1 / 2 : ℝ) * ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u := by rw [hm_pow]
  have hF_cont : ContinuousOn F (Icc (1 : ℝ) ((m : ℝ) / 2)) := by
    have hpow (p : ℝ) : ContinuousOn (fun u : ℝ ↦ u ^ p) (Icc 1 ((m : ℝ) / 2)) :=
      ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by linarith [hu.1])
    have h2 : ContinuousOn (fun u : ℝ ↦ (u - 1) ^ (3 / 2 : ℝ)) (Icc 1 ((m : ℝ) / 2)) :=
      Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by norm_num)) |>.continuousOn
    exact (((continuousOn_const.mul (hpow _)).sub (continuousOn_const.mul h2)).sub (hpow _)).add
      (continuousOn_const.mul (hpow _))
  have hF_deriv : ∀ u ∈ Ioo (1 : ℝ) ((m : ℝ) / 2), HasDerivAt F (g u) u := fun u hu ↦ by
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : 0 < u - 1 := sub_pos.mpr hu.1
    have d1 : HasDerivAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) u := by
      have h := Real.hasDerivAt_rpow_const (x := u) (p := 3 / 2) (Or.inl hu0.ne')
      rwa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
    have d2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (u - 1) ^ (1 / 2 : ℝ)) u := by
      have h := (Real.hasDerivAt_rpow_const (x := u - 1) (p := 3 / 2) (Or.inl hu1.ne')).comp u
        ((hasDerivAt_id u).sub_const 1)
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, mul_one] at h
      exact h
    have d3 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) u := by
      have h := Real.hasDerivAt_rpow_const (x := u) (p := 1 / 2) (Or.inl hu0.ne')
      rwa [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h
    have d4 : HasDerivAt (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * u ^ (-3 / 2 : ℝ)) u := by
      have h := Real.hasDerivAt_rpow_const (x := u) (p := -1 / 2) (Or.inl hu0.ne')
      rwa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] at h
    refine (((d1.const_mul (2 / 3 : ℝ)).sub (d2.const_mul (2 / 3 : ℝ))).sub d3).add
      (d4.const_mul (1 / 4 : ℝ)) |>.congr_deriv ?_
    dsimp only [g]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
  have hg_int : IntervalIntegrable g volume (1 : ℝ) ((m : ℝ) / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    have hpow (p : ℝ) : ContinuousOn (fun u : ℝ ↦ u ^ p) (Icc 1 ((m : ℝ) / 2)) :=
      ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (by linarith [hu.1])
    exact (((continuous_id.sqrt.sub (continuous_id.sub continuous_const).sqrt).continuousOn).sub
      (continuousOn_const.mul (hpow _))).sub (continuousOn_const.mul (hpow _))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    hF_cont hF_deriv hg_int
  have hF1 : F 1 = -(1 / 12 : ℝ) := by dsimp only [F]; simp [Real.one_rpow]; norm_num
  have hm_cancel : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
  have hLHS : (m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) -
        (1 / 24 : ℝ) = (1 / 2 : ℝ) * F ((m : ℝ) / 2) := by
    rw [intervalIntegral.integral_const_mul, hscale]
    calc
      (m : ℝ) ^ (1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * ((m : ℝ) ^ (-1 / 2 : ℝ) * ∫ u in (1 : ℝ)..((m : ℝ) / 2), g u)) -
          (1 / 24 : ℝ) =
        (1 / 2 : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ)) *
          (∫ u in (1 : ℝ)..((m : ℝ) / 2), g u) - (1 / 24 : ℝ) := by ring
      _ = (1 / 2 : ℝ) * (F ((m : ℝ) / 2) - F 1) - (1 / 24 : ℝ) := by
          rw [hm_cancel, mul_one, hftc]
      _ = (1 / 2 : ℝ) * F ((m : ℝ) / 2) := by rw [hF1]; ring
  rw [hLHS, abs_mul, abs_of_nonneg (by norm_num)]
  calc
    (1 / 2 : ℝ) * |F ((m : ℝ) / 2)|
      ≤ (1 / 2 : ℝ) * ((1 / 3 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_sub_three_halves_rpow_err hm2_ge) (by norm_num)
    _ = (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ) := by ring

private lemma leftHalf_res_bound {m : ℕ} (hm : 4 ≤ m) :
    |(m : ℝ) ^ (1 / 2 : ℝ) *
        (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m) -
      (1 / 24 : ℝ)| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) + (11 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ) +
        (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  let d₁ : ℝ → ℝ := fun y ↦ (m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y))
  let φ₁ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ)
  let ψ₁ : ℝ → ℝ := fun y ↦ -(1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (√y - √(y - 1 / (m : ℝ)))
  let φ₂ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ)
  let ψ₂ : ℝ → ℝ := fun y ↦ (1 / (8 * (m : ℝ))) * y ^ (-3 / 2 : ℝ)
  let e₁ : ℝ → ℝ := fun y ↦ d₁ y - φ₁ y - ψ₁ y
  let e₂ : ℝ → ℝ := fun y ↦ d₂ y - φ₂ y - ψ₂ y
  have hc_u (p : ℝ) : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ p) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2])
  have hc_y (p : ℝ) : ContinuousOn (fun y : ℝ ↦ y ^ p) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1, h1m_pos])
  have hd₁_c : ContinuousOn d₁ (Icc (1 / (m : ℝ)) (1 / 2)) := by fun_prop
  have hd₂_c : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := by fun_prop
  have hφ₁_c : ContinuousOn φ₁ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_const.mul (hc_u _)
  have hψ₁_c : ContinuousOn ψ₁ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_const.mul (hc_u _)
  have hφ₂_c : ContinuousOn φ₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_const.mul (hc_y _)
  have hψ₂_c : ContinuousOn ψ₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_const.mul (hc_y _)
  have hi_A1 : IntervalIntegrable (fun y ↦ (φ₁ y - 1 / 2) * e₂ y)
      volume (1 / (m : ℝ)) (1 / 2) :=
    ((hφ₁_c.sub continuousOn_const).mul ((hd₂_c.sub hφ₂_c).sub hψ₂_c)).intervalIntegrable_of_Icc
      h1m_le
  have hi_A2 : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * e₂ y)
      volume (1 / (m : ℝ)) (1 / 2) :=
    (continuousOn_const.mul ((hd₂_c.sub hφ₂_c).sub hψ₂_c)).intervalIntegrable_of_Icc h1m_le
  have hi_B : IntervalIntegrable (fun y ↦ e₁ y * d₂ y) volume (1 / (m : ℝ)) (1 / 2) :=
    (((hd₁_c.sub hφ₁_c).sub hψ₁_c).mul hd₂_c).intervalIntegrable_of_Icc h1m_le
  have hi_C : IntervalIntegrable (fun y ↦ ψ₁ y * (d₂ y - φ₂ y))
      volume (1 / (m : ℝ)) (1 / 2) :=
    (hψ₁_c.mul (hd₂_c.sub hφ₂_c)).intervalIntegrable_of_Icc h1m_le
  have hsplit : leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m =
      (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) +
      (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y) +
      (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y) +
      (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y)) := by
    rw [leftHalf_res_split hm, ← intervalIntegral.integral_add hi_A2 hi_A1,
      ← intervalIntegral.integral_add (hi_A2.add hi_A1) hi_B,
      ← intervalIntegral.integral_add ((hi_A2.add hi_A1).add hi_B) hi_C]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le h1m_le] at hy
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hy0 : 0 < y := by linarith [hy.1, h1m_pos]
    have hu1 : (1 - y) ^ (-1 / 2 : ℝ) = (1 - y) * (1 - y) ^ (-3 / 2 : ℝ) := by
      calc
        (1 - y) ^ (-1 / 2 : ℝ) = (1 - y) ^ (1 + (-3 / 2 : ℝ)) := by norm_num
        _ = (1 - y) ^ (1 : ℝ) * (1 - y) ^ (-3 / 2 : ℝ) := Real.rpow_add h1y _ _
        _ = (1 - y) * (1 - y) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
    have hy1 : y ^ (-1 / 2 : ℝ) = y * y ^ (-3 / 2 : ℝ) := by
      calc
        y ^ (-1 / 2 : ℝ) = y ^ (1 + (-3 / 2 : ℝ)) := by norm_num
        _ = y ^ (1 : ℝ) * y ^ (-3 / 2 : ℝ) := Real.rpow_add hy0 _ _
        _ = y * y ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
    dsimp only [d₁, φ₁, ψ₁, d₂, φ₂, ψ₂, e₁, e₂]
    simp only [hu1, hy1]
    ring
  have hm12_pos : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hm_pos.le _
  have hpowA1 : (m : ℝ) ^ (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (m : ℝ) ^ (-3 / 2 : ℝ)) =
      (3 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hm_pos]; norm_num
  have hpowB : (m : ℝ) ^ (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) ≤ (m : ℝ) ^ (-1 : ℝ) := by
    have heq : (m : ℝ) ^ (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) = (m : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [one_div ((m : ℝ) ^ 2), show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpowC :
      (m : ℝ) ^ (1 / 2 : ℝ) * (1 / (2 * (m : ℝ))) = (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    have hm12_eq : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; norm_num
    calc
      (m : ℝ) ^ (1 / 2 : ℝ) * (1 / (2 * (m : ℝ))) =
        (1 / 2 : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)⁻¹) := by ring
      _ = (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) := by rw [hm12_eq]
  have hA2_bd : |(m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) -
        (1 / 24 : ℝ)| ≤ (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ) :=
    leftHalf_pieceA2_bd hm
  have hA1' :
      |(m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y)| ≤
      (3 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hm12_pos]
    exact (mul_le_mul_of_nonneg_left (leftHalf_pieceA1_bd hm) hm12_pos).trans hpowA1.le
  have hB' : |(m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y)| ≤
      (m : ℝ) ^ (-1 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hm12_pos]
    have hB : |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y| ≤ 1 / (m : ℝ) ^ 2 := by
      have heq : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y =
          ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
            ((m : ℝ) * (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) -
              (1 / 2 : ℝ) * (1 - y) ^ (-1 / 2 : ℝ) +
              (1 / (8 * (m : ℝ))) * (1 - y) ^ (-3 / 2 : ℝ)) *
              ((m : ℝ) * (√y - √(y - 1 / (m : ℝ)))) :=
        intervalIntegral.integral_congr fun y _ ↦ by dsimp only [e₁, d₁, φ₁, ψ₁, d₂]; ring
      rw [heq]
      exact leftHalf_pieceB_bd hm
    exact (mul_le_mul_of_nonneg_left hB hm12_pos).trans hpowB
  have hC' : |(m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y))| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hm12_pos]
    have hC : |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y)| ≤ 1 / (2 * (m : ℝ)) :=
      leftHalf_pieceC_bd hm
    exact (mul_le_mul_of_nonneg_left hC hm12_pos).trans hpowC.le
  have hm1_nn : 0 ≤ (m : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hm_pos.le _
  rw [hsplit]
  have hdecomp : (m : ℝ) ^ (1 / 2 : ℝ) *
        ((∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) +
         (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y) +
         (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y) +
         (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y))) - (1 / 24 : ℝ) =
      ((m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) -
        (1 / 24 : ℝ)) +
      (m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y) +
      (m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y) +
      (m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y)) := by
    ring
  rw [hdecomp]
  have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  linarith [htri
    ((m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (1 / 2 : ℝ) * e₂ y) -
      (1 / 24 : ℝ))
    ((m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (φ₁ y - 1 / 2) * e₂ y))
    ((m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y))
    ((m : ℝ) ^ (1 / 2 : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), ψ₁ y * (d₂ y - φ₂ y))),
    hA2_bd, hA1', hB', hC']

/-- **Exact $K_0$ remainder asymptotic at $\alpha = 1/2$ (`main.tex:165`)**:
$m^{1/2}\bigl(K_0(m) - T_1(m) - T_2(m)\bigr) \to \frac{1}{24}$ as $m \to \infty$, showing that
the two-term Taylor residual of $K_0$ is $\Theta(m^{-1/2})$ rather than $O(m^{-2})$. -/
theorem tendsto_sqrt_leftHalfKernel_sub_taylor :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 / 2 : ℝ) *
        (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m))
      atTop (𝓝 (1 / 24 : ℝ)) := by
  have hbound : ∀ᶠ m : ℕ in atTop,
      |(m : ℝ) ^ (1 / 2 : ℝ) *
          (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m) -
        (1 / 24 : ℝ)| ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) + (11 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ) +
          (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ) :=
    eventually_atTop.mpr ⟨4, fun _ hm ↦ leftHalf_res_bound hm⟩
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ) + (11 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ) +
        (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    have h1 : Tendsto (fun m : ℕ ↦ (11 / 4 : ℝ) * (m : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
          tendsto_natCast_atTop_atTop).const_mul (11 / 4 : ℝ)
    have h2 : Tendsto (fun m : ℕ ↦ (1 / 6 : ℝ) * ((m : ℝ) / 2) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
      have hm2 : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hm2).const_mul (1 / 6 : ℝ)
    simpa only [add_zero] using (h0.add h1).add h2
  rw [Metric.tendsto_atTop] at hlim_rhs ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim_rhs ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbound
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hb := hN₂ m (le_trans (le_max_right N₁ N₂) hm)
  have hN := hN₁ m (le_trans (le_max_left N₁ N₂) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) hb)] at hN
  exact hb.trans_lt hN

/-- **Disproof of $O(m^{-2})$ remainder in `main.tex:165`**: at $\alpha = 1 / 2$, there is no
constant $C$ and threshold $N$ such that $|K_0(m) - T_1(m) - T_2(m)| \le C / m^2$ for all
$m \ge N$. -/
theorem not_leftHalfKernel_sub_taylor_O_inv_sq :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      |leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m| ≤
        C / (m : ℝ) ^ 2 := by
  rintro ⟨C, N, hC⟩
  have hlim := tendsto_sqrt_leftHalfKernel_sub_taylor
  have hle : ∀ᶠ m : ℕ in atTop,
      |(m : ℝ) ^ (1 / 2 : ℝ) *
          (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m)| ≤
        C * (m : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [eventually_atTop]
    refine ⟨max N 1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_bd := hC m (le_trans (le_max_left N 1) hm)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
    calc
      (m : ℝ) ^ (1 / 2 : ℝ) *
          |leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m|
        ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (C / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hm_bd (Real.rpow_nonneg hm_pos.le _)
      _ = C * (m : ℝ) ^ (-3 / 2 : ℝ) := by
          have hp : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 = (m : ℝ) ^ (-3 / 2 : ℝ) := by
            rw [← show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (2 : ℕ) by norm_num,
              ← Real.rpow_sub hm_pos]; norm_num
          calc
            (m : ℝ) ^ (1 / 2 : ℝ) * (C / (m : ℝ) ^ 2) =
              C * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2) := by ring
            _ = C * (m : ℝ) ^ (-3 / 2 : ℝ) := by rw [hp]
  have hzero_rhs : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  have hzero_abs : Tendsto (fun m : ℕ ↦
      |(m : ℝ) ^ (1 / 2 : ℝ) *
        (leftHalfKernel (1 / 2) m - leftHalfTaylor1 (1 / 2) m - leftHalfTaylor2 (1 / 2) m)|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_rhs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hle
  have hlim_abs := hlim.abs
  have heq := tendsto_nhds_unique hlim_abs hzero_abs
  norm_num at heq

end Papers.arxiv_2107_10489.DiscreteFractional
