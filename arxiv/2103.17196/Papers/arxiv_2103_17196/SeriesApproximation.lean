module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.ExactPrimitiveDerivatives

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Series Convergence, Error Bounds, and Limiting Cases of Boundary Integral Primitives

Formalizes segment-difference remainder identities, explicit factorial bounds, $p \to \infty$
convergence against `exactPrimitiveH`, `exactDy'H`, `exactDz'H`, `exactDy'2H`, and `exactDz'y'H`,
limiting closed forms, and the difference-level Eq. `(H9)` counterexample for `arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 199–328, 383–387, 401–404).
-/

public section

namespace Papers.arxiv_2103_17196

open Real Finset Filter Topology

/-! ### Difference counterexample for Eq. `(H9)` (`line 310`) -/

/-- Even after subtracting endpoint antiderivatives at $x_1 = 0$ from $x_2 = 1$, the printed
$+k_1$ formula in Eq. `(H9)` (`line 310`) disagrees with `laplaceH 1 1 1 - laplaceH 0 1 1`. -/
theorem erratum_H9_plus_sign_diff_false :
    ((1 * integralK 0 1 1 1 + integralK 1 1 1 1) -
      (1 * integralK 0 0 1 1 + integralK 1 0 1 1)) / (4 * Real.pi) ≠
      laplaceH 1 1 1 - laplaceH 0 1 1 := by
  rw [laplaceH_def, laplaceH_def, ne_eq]
  have hr1 : r3D 1 1 1 = Real.sqrt 3 := by rw [r3D_def]; norm_num
  have hr0 : r3D 0 1 1 = Real.sqrt 2 := by rw [r3D_def]; norm_num
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harc : 0 < Real.arctan (1 / Real.sqrt 3) := Real.arctan_pos.mpr (by positivity)
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog : Real.log (Real.sqrt 2) < Real.log (Real.sqrt 3 + 1) :=
    Real.log_lt_log h2 (by linarith)
  have hdiff : 0 < integralK 1 1 1 1 - integralK 1 0 1 1 := by
    rw [integralK_one 1 1 one_ne_zero, integralK_one 0 1 one_ne_zero, hr1, hr0]
    simp only [sign_pos zero_lt_one, SignType.coe_one, one_mul, mul_zero, zero_div,
      Real.arctan_zero, add_zero, abs_one, mul_one,
      abs_of_pos (by linarith : 0 < Real.sqrt 3 + 1), abs_of_pos h2]
    linarith
  intro heq; have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  have hmul := congrArg (· * (4 * Real.pi)) heq; field_simp at hmul; linarith

/-! ### Taylor phase remainder, distance variation, and exact integral $Q$ -/

/-- Complex exponential Taylor remainder
$E_p(k, r, r_0) = e^{ikr} - e^{ikr_0} \sum_{m=0}^{p-1} \frac{(ik)^m}{m!}(r - r_0)^m$ (Eq. `(6)`). -/
@[expose] noncomputable def phaseTaylorRem (p : ℕ) (k r r₀ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) - Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
    expTaylorSum p (Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ))

theorem phaseTaylorRem_def (p : ℕ) (k r r₀ : ℝ) : phaseTaylorRem p k r r₀ =
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) - Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
      expTaylorSum p (Complex.I * (k : ℂ) * ((r - r₀ : ℝ) : ℂ)) := rfl

/-- Triangle-inequality distance variation $|r(t, y', z') - r(t_0, y', z')| \le |t - t_0|$
along a segment parallel to the $x$-axis (Eq. `(5)`). -/
theorem abs_r3D_sub_r3D_le (t t₀ y' z' : ℝ) : |r3D t y' z' - r3D t₀ y' z'| ≤ |t - t₀| := by
  set r₁ := r3D t y' z'; set r₂ := r3D t₀ y' z'
  rcases eq_or_lt_of_le (add_nonneg (r3D_nonneg t y' z') (r3D_nonneg t₀ y' z')) with h0 | hpos
  · simp [show r₁ = 0 by linarith [r3D_nonneg t y' z', r3D_nonneg t₀ y' z'],
      show r₂ = 0 by linarith [r3D_nonneg t y' z', r3D_nonneg t₀ y' z']]
  · have ht₁ : |t| ≤ r₁ := (Real.sqrt_sq_eq_abs t).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg y', sq_nonneg z']))
    have ht₀ : |t₀| ≤ r₂ := (Real.sqrt_sq_eq_abs t₀).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg y', sq_nonneg z']))
    have hmul : |r₁ - r₂| * (r₁ + r₂) = |t - t₀| * |t + t₀| := by
      rw [← abs_of_pos hpos, ← abs_mul, ← abs_mul]; congr 1
      nlinarith [r3D_sq t y' z', r3D_sq t₀ y' z']
    exact le_of_mul_le_mul_right (hmul.le.trans (mul_le_mul_of_nonneg_left
      ((abs_add_le t t₀).trans (add_le_add ht₁ ht₀)) (abs_nonneg _))) hpos

theorem abs_r3D_sub_le_of_mem_uIcc {x₁ x₂ y' z' t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.uIcc x₁ x₂) (ht : t ∈ Set.uIcc x₁ x₂) :
    |r3D t y' z' - r3D t₀ y' z'| ≤ |x₂ - x₁| := by
  refine (abs_r3D_sub_r3D_le t t₀ y' z').trans ?_
  rw [← Real.dist_eq, ← Real.dist_eq x₂ x₁, dist_comm x₂ x₁]
  exact Real.dist_le_of_mem_uIcc ht ht₀

/-- Exact integral form of $Q(x, y', z')$ for second derivatives of $H$. -/
@[expose] noncomputable def integralFormQ (k x y' z' : ℝ) : ℂ :=
  (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x,
    (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

theorem integralFormQ_def (k x y' z' : ℝ) : integralFormQ k x y' z' =
    (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x,
      (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) := rfl

/-! ### Exact segment-difference integral remainder identities -/

private lemma continuous_range_sum (p : ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ l, Continuous (f l)) :
    Continuous (fun x ↦ ∑ l ∈ Finset.range p, f l x) := by
  induction p with
  | zero => simpa using continuous_const
  | succ p ih => simp only [Finset.sum_range_succ]; exact ih.add (hf p)

private lemma sum_range_intervalIntegral (p : ℕ) (f : ℕ → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ l, Continuous (f l)) :
    (∑ l ∈ Finset.range p, ∫ t in a..b, f l t) = ∫ t in a..b, ∑ l ∈ Finset.range p, f l t := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [Finset.sum_range_succ, ih]
    exact (intervalIntegral.integral_add
      ((continuous_range_sum p f hf).intervalIntegrable a b) ((hf p).intervalIntegrable a b)).symm

private lemma intervalIntegral_sub_zero {g : ℝ → ℂ} (hg : Continuous g) (x₁ x₂ : ℝ) :
    (∫ t in (0 : ℝ)..x₂, g t) - (∫ t in (0 : ℝ)..x₁, g t) = ∫ t in x₁..x₂, g t := by
  rw [sub_eq_neg_add, ← intervalIntegral.integral_symm 0 x₁]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable x₁ 0) (hg.intervalIntegrable 0 x₂)

private lemma continuous_r3D_c (y' z' : ℝ) : Continuous (fun t : ℝ ↦ (r3D t y' z' : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_r3D_x y' z')

private lemma c_r3D_ne_of_hyz (t : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    (r3D t y' z' : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, r3D_def, ne_eq, Real.sqrt_eq_zero (by positivity)]
  intro h0; exact hyz (by linarith [sq_nonneg t, sq_nonneg y', sq_nonneg z'])

private lemma c_integralK_sub (m : ℤ) (x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    (integralK m x₂ y' z' : ℂ) - (integralK m x₁ y' z' : ℂ) =
      ∫ t in x₁..x₂, ((z' * r3D t y' z' ^ m / (t ^ 2 + z' ^ 2) : ℝ) : ℂ) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hasDerivAt_integralK m t y' hz).ofReal_comp)
    ((Complex.continuous_ofReal.comp ((continuous_const.mul ((continuous_r3D_x y' z').zpow₀ m
      (fun t ↦ Or.inl (r3D_ne_zero_of_z_ne_zero t y' hz)))).div (by fun_prop)
      (fun t ↦ by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]))).intervalIntegrable x₁ x₂)).symm

private lemma c_integralI_sub_r3D (m : ℤ) (x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    (integralI m x₂ (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) -
      (integralI m x₁ (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ) =
      ∫ t in x₁..x₂, (r3D t y' z' : ℂ) ^ m := by
  set a := Real.sqrt (y' ^ 2 + z' ^ 2)
  have ha : a ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) hyz.symm)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hasDerivAt_integralI m t ha).ofReal_comp)
    ((Complex.continuous_ofReal.comp ((continuous_rAux a).zpow₀ m
      (fun t ↦ Or.inl (rAux_ne_zero_of_ne_zero ha)))).intervalIntegrable x₁ x₂)]
  exact intervalIntegral.integral_congr (fun t _ ↦ by rw [← r3D_eq_rAux t y' z']; simp)

private lemma c_zpow_sub (r : ℂ) (hr : r ≠ 0) (l : ℕ) :
    r ^ ((l : ℤ) - 1) = r ^ l / r ∧ r ^ ((l : ℤ) - 2) = r ^ l / r ^ 2 ∧
      r ^ ((l : ℤ) - 3) = r ^ l / r ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sub_eq_add_neg, zpow_add₀ hr, div_eq_mul_inv]

private lemma diff_sub_series_eq (p : ℕ) (k x₁ x₂ y' z' r₀ : ℝ) (c B₁ B₂ : ℂ)
    (s : ℕ → ℝ → ℂ) (w g : ℝ → ℂ) (hw : Continuous w)
    (hg : ∀ t, g t = w t * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)))
    (hs : ∀ l, s l x₂ - s l x₁ = ∫ t in x₁..x₂, w t * (r3D t y' z' : ℂ) ^ l) :
    ((B₂ - c * ∫ t in (0 : ℝ)..x₂, g t) - (B₁ - c * ∫ t in (0 : ℝ)..x₁, g t)) -
      ((B₂ - c * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
          ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * s l x₂) -
        (B₁ - c * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
          ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * s l x₁)) =
      -c * ∫ t in x₁..x₂, w t * phaseTaylorRem p k (r3D t y' z') r₀ := by
  have hcr := continuous_r3D_c y' z'
  have hce : Continuous (fun t : ℝ ↦
      w t * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) :=
    hw.mul (continuous_const.mul hcr).cexp
  have hg_eq : g = fun t : ℝ ↦ w t * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) :=
    funext hg
  subst hg_eq
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ w t * (Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
      expTaylorSum p (Complex.I * (k : ℂ) * ((r3D t y' z' - r₀ : ℝ) : ℂ))))
      MeasureTheory.volume x₁ x₂ := by
    refine (hw.mul (continuous_const.mul ?_)).intervalIntegrable x₁ x₂
    simp_rw [expTaylorSum_phase_sub_eq_sum_seriesCoeffA]
    exact continuous_range_sum p _ (fun l ↦ continuous_const.mul (hcr.pow l))
  have hsum : Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
      ((∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * s l x₂) -
        (∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * s l x₁)) =
      ∫ t in x₁..x₂, w t * (Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        expTaylorSum p (Complex.I * (k : ℂ) * ((r3D t y' z' - r₀ : ℝ) : ℂ))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun l _ ↦ by
        rw [← mul_sub, hs l, ← intervalIntegral.integral_const_mul]),
      sum_range_intervalIntegral p (fun l t ↦ seriesCoeffA p l k r₀ * (w t * (r3D t y' z' : ℂ) ^ l))
        x₁ x₂ (fun l ↦ continuous_const.mul (hw.mul (hcr.pow l))),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ ↦ by
      simp_rw [expTaylorSum_phase_sub_eq_sum_seriesCoeffA, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ ↦ by ring))
  have hdiff : (∫ t in x₁..x₂, w t * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) -
      (∫ t in x₁..x₂, w t * (Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        expTaylorSum p (Complex.I * (k : ℂ) * ((r3D t y' z' - r₀ : ℝ) : ℂ)))) =
      ∫ t in x₁..x₂, w t * phaseTaylorRem p k (r3D t y' z') r₀ := by
    rw [← intervalIntegral.integral_sub (hce.intervalIntegrable x₁ x₂) hi2]
    exact intervalIntegral.integral_congr (fun t _ ↦ by rw [phaseTaylorRem_def]; ring)
  linear_combination -c * intervalIntegral_sub_zero hce x₁ x₂ + c * hsum - c * hdiff

/-- Exact segment-difference remainder identity for `seriesH` vs. `exactPrimitiveH`
(Eqs. `(6)`, `(H4.3)`–`(H4.6)`) for all $z' \ne 0$. -/
theorem seriesH_sub_rem_eq (p : ℕ) (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) (r₀ : ℝ) :
    (exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
      (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀) =
      (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ∫ t in x₁..x₂, phaseTaylorRem p k (r3D t y' z') r₀ / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) := by
  have hz_c : (z' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hw : Continuous (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) :=
    continuous_const.div (by fun_prop) (fun t ↦
      mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]))
  have hk0 : (integralK 0 x₂ y' z' : ℂ) - (integralK 0 x₁ y' z' : ℂ) =
      (z' : ℂ) * ((∫ t in (0 : ℝ)..x₂, (1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) -
        (∫ t in (0 : ℝ)..x₁, (1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) := by
    rw [intervalIntegral_sub_zero hw, c_integralK_sub 0 x₁ x₂ y' hz,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ ↦ by push_cast; simp [div_eq_mul_inv])
  have hsum_K : (∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x₂ y' z' : ℂ)) -
      (∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralK (l : ℤ) x₁ y' z' : ℂ)) =
      (z' : ℂ) * ((∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ *
          ((integralK (l : ℤ) x₂ y' z' : ℂ) / (z' : ℂ))) -
        (∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ *
          ((integralK (l : ℤ) x₁ y' z' : ℂ) / (z' : ℂ)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ ↦ by field_simp)
  have hex_split : ∀ x : ℝ,
      (∫ t in (0 : ℝ)..x, (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) =
        (∫ t in (0 : ℝ)..x, ((1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
            Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
            ∫ t in (0 : ℝ)..x, (1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) := fun x ↦ by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) MeasureTheory.volume 0 x :=
      (hw.mul (continuous_const.mul (continuous_r3D_c y' z')).cexp).intervalIntegrable 0 x
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) *
        ((1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) MeasureTheory.volume 0 x :=
      (continuous_const.mul hw).intervalIntegrable 0 x
    rw [(intervalIntegral.integral_const_mul _ _).symm, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr (fun t _ ↦ by ring)
  have hmain := diff_sub_series_eq p k x₁ x₂ y' z' r₀
    ((z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) 0 0
    (fun l x ↦ (integralK (l : ℤ) x y' z' : ℂ) / (z' : ℂ))
    (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))
    (fun t : ℝ ↦ ((1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) hw (fun _ ↦ rfl) (fun l ↦ by
      rw [← sub_div, c_integralK_sub (l : ℤ) x₁ x₂ y' hz, ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr
        (fun t _ ↦ by push_cast; rw [zpow_natCast]; field_simp))
  have hcomb : (exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
      (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀) =
      (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ∫ t in x₁..x₂, ((1 : ℂ) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
          phaseTaylorRem p k (r3D t y' z') r₀ := by
    rw [exactPrimitiveH_def, exactPrimitiveH_def, hex_split x₂, hex_split x₁]
    simp only [seriesH_def, auxR_def, auxS_def]
    linear_combination hmain - (1 / (Complex.I * (k : ℂ)) * (1 / (4 * (Real.pi : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))) * hk0 +
      (1 / (Complex.I * (k : ℂ)) * (1 / (4 * (Real.pi : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)))) * hsum_K
  rw [hcomb]; exact congrArg _ (intervalIntegral.integral_congr (fun t _ ↦ by ring))

/-- Exact segment-difference remainder identity for `seriesDy'H` vs. `exactDy'H`
(Eqs. `(6)`, `(H4.6)`–`(H4.7)`) for all $z' \ne 0$. -/
theorem seriesDy'H_sub_rem_eq (p : ℕ) (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) (r₀ : ℝ) :
    (exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z') -
      (seriesDy'H p k x₂ y' z' r₀ - seriesDy'H p k x₁ y' z' r₀) =
      -((y' : ℂ) / (4 * (Real.pi : ℂ))) *
        ∫ t in x₁..x₂, ((z' : ℂ) * phaseTaylorRem p k (r3D t y' z') r₀) /
          ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) := by
  have hr_ne : ∀ t : ℝ, (r3D t y' z' : ℂ) ≠ 0 :=
    fun t ↦ c_r3D_ne_of_hyz t (by linarith [sq_nonneg y', sq_pos_of_ne_zero hz])
  have hw : Continuous (fun t : ℝ ↦
      (z' : ℂ) / ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) :=
    continuous_const.div ((continuous_r3D_c y' z').mul (by fun_prop)) (fun t ↦ mul_ne_zero
      (hr_ne t) (mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by
        linarith [sq_nonneg t, sq_pos_of_ne_zero hz])))
  have hmain := diff_sub_series_eq p k x₁ x₂ y' z' r₀ ((y' : ℂ) / (4 * (Real.pi : ℂ)))
    (auxR k x₁ y' z') (auxR k x₂ y' z') (fun l x ↦ (integralK ((l : ℤ) - 1) x y' z' : ℂ))
    (fun t : ℝ ↦ (z' : ℂ) / ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)))
    (fun t : ℝ ↦ ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
      ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) hw (fun _ ↦ by ring) (fun l ↦ by
      rw [c_integralK_sub ((l : ℤ) - 1) x₁ x₂ y' hz]
      exact intervalIntegral.integral_congr
        (fun t _ ↦ by push_cast; rw [(c_zpow_sub _ (hr_ne t) l).1]; field_simp))
  rw [exactDy'H_def, exactDy'H_def, seriesDy'H_def, seriesDy'H_def, auxV_def, auxV_def, hmain]
  exact congrArg _ (intervalIntegral.integral_congr (fun t _ ↦ by ring))

/-- Exact segment-difference remainder identity for `seriesDz'H` vs. `exactDz'H`
(Eqs. `(6)`, `(H4.6)`–`(H4.7)`) whenever $y'^2 + z'^2 \ne 0$. -/
theorem seriesDz'H_sub_rem_eq (p : ℕ) (k x₁ x₂ y' z' : ℝ)
    (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    (exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z') -
      (seriesDz'H p k x₂ y' z' r₀ - seriesDz'H p k x₁ y' z' r₀) =
      -(1 / (4 * (Real.pi : ℂ))) *
        ∫ t in x₁..x₂, phaseTaylorRem p k (r3D t y' z') r₀ / (r3D t y' z' : ℂ) := by
  have hr_ne : ∀ t : ℝ, (r3D t y' z' : ℂ) ≠ 0 := fun t ↦ c_r3D_ne_of_hyz t hyz
  have hw : Continuous (fun t : ℝ ↦ (1 : ℂ) / (r3D t y' z' : ℂ)) :=
    continuous_const.div (continuous_r3D_c y' z') hr_ne
  have hmain := diff_sub_series_eq p k x₁ x₂ y' z' r₀ (1 / (4 * (Real.pi : ℂ)))
    ((x₁ : ℂ) * auxT k x₁ y' z') ((x₂ : ℂ) * auxT k x₂ y' z')
    (fun l x ↦ (integralI ((l : ℤ) - 1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℂ))
    (fun t : ℝ ↦ (1 : ℂ) / (r3D t y' z' : ℂ))
    (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ))
    hw (fun _ ↦ by ring) (fun l ↦ by
      rw [c_integralI_sub_r3D ((l : ℤ) - 1) x₁ x₂ y' z' hyz]
      exact intervalIntegral.integral_congr (fun t _ ↦ by rw [(c_zpow_sub _ (hr_ne t) l).1]; ring))
  rw [exactDz'H_def, exactDz'H_def, seriesDz'H_def, seriesDz'H_def, auxU_def, auxU_def, hmain]
  exact congrArg _ (intervalIntegral.integral_congr (fun t _ ↦ by ring))

/-- Exact segment-difference remainder identity for `auxQ` vs. `integralFormQ`
whenever $y'^2 + z'^2 \ne 0$. -/
theorem auxQ_sub_rem_eq (p : ℕ) (k x₁ x₂ y' z' : ℝ)
    (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    (integralFormQ k x₂ y' z' - integralFormQ k x₁ y' z') -
      (auxQ p k x₂ y' z' r₀ - auxQ p k x₁ y' z' r₀) =
      (1 / (4 * (Real.pi : ℂ))) *
        ∫ t in x₁..x₂,
          (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
            phaseTaylorRem p k (r3D t y' z') r₀ := by
  have hr_ne : ∀ t : ℝ, (r3D t y' z' : ℂ) ≠ 0 := fun t ↦ c_r3D_ne_of_hyz t hyz
  have hcr := continuous_r3D_c y' z'
  have hw : Continuous (fun t : ℝ ↦
      Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) :=
    (continuous_const.div (hcr.pow 2) (fun t ↦ pow_ne_zero 2 (hr_ne t))).sub
      (continuous_const.div (hcr.pow 3) (fun t ↦ pow_ne_zero 3 (hr_ne t)))
  set a := Real.sqrt (y' ^ 2 + z' ^ 2)
  have hmain := diff_sub_series_eq p k x₁ x₂ y' z' r₀ (-(1 / (4 * (Real.pi : ℂ)))) 0 0
    (fun l x ↦ Complex.I * (k : ℂ) * (integralI ((l : ℤ) - 2) x a : ℂ) -
      (integralI ((l : ℤ) - 3) x a : ℂ))
    (fun t : ℝ ↦ Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3)
    (fun t : ℝ ↦ (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) hw (fun _ ↦ rfl) (fun l ↦ by
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ Complex.I * (k : ℂ) *
          (r3D t y' z' : ℂ) ^ ((l : ℤ) - 2)) MeasureTheory.volume x₁ x₂ :=
        (continuous_const.mul (hcr.zpow₀ _ (fun t ↦ Or.inl (hr_ne t)))).intervalIntegrable x₁ x₂
      have hi3 : IntervalIntegrable (fun t : ℝ ↦ (r3D t y' z' : ℂ) ^ ((l : ℤ) - 3))
          MeasureTheory.volume x₁ x₂ :=
        (hcr.zpow₀ _ (fun t ↦ Or.inl (hr_ne t))).intervalIntegrable x₁ x₂
      rw [show ∀ u v w z : ℂ, (u - v) - (w - z) = (u - w) - (v - z) from fun _ _ _ _ ↦ by ring,
        ← mul_sub, c_integralI_sub_r3D ((l : ℤ) - 2) x₁ x₂ y' z' hyz,
        c_integralI_sub_r3D ((l : ℤ) - 3) x₁ x₂ y' z' hyz,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi2 hi3]
      exact intervalIntegral.integral_congr (fun t _ ↦ by
        rw [(c_zpow_sub _ (hr_ne t) l).2.1, (c_zpow_sub _ (hr_ne t) l).2.2]; ring))
  rw [integralFormQ_def, integralFormQ_def, auxQ_def, auxQ_def]; linear_combination hmain

/-- Exact segment-difference remainder identity for `seriesDy'2H` vs. `exactDy'2H`
(Eqs. `(6)`, `(H4.6)`–`(H4.7)`). -/
theorem seriesDy'2H_sub_rem_eq (p : ℕ) (k x₁ x₂ y' z' r₀ : ℝ) :
    (exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z') -
      (seriesDy'2H p k x₂ y' z' r₀ - seriesDy'2H p k x₁ y' z' r₀) =
      -(k : ℂ) ^ 2 * ((exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
        (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀)) +
      (z' : ℂ) * ((integralFormQ k x₂ y' z' - integralFormQ k x₁ y' z') -
        (auxQ p k x₂ y' z' r₀ - auxQ p k x₁ y' z' r₀)) := by
  simp only [exactDy'2H_def, seriesDy'2H_def, integralFormQ_def]; ring

/-- Exact segment-difference remainder identity for `seriesDz'y'H` vs. `exactDz'y'H`
(Eqs. `(6)`, `(H4.6)`–`(H4.7)`). -/
theorem seriesDz'y'H_sub_rem_eq (p : ℕ) (k x₁ x₂ y' z' r₀ : ℝ) :
    (exactDz'y'H k x₂ y' z' - exactDz'y'H k x₁ y' z') -
      (seriesDz'y'H p k x₂ y' z' r₀ - seriesDz'y'H p k x₁ y' z' r₀) =
      -(y' : ℂ) * ((integralFormQ k x₂ y' z' - integralFormQ k x₁ y' z') -
        (auxQ p k x₂ y' z' r₀ - auxQ p k x₁ y' z' r₀)) := by
  simp only [exactDz'y'H_def, seriesDz'y'H_def, integralFormQ_def]; ring

/-! ### Explicit factorial remainder bounds and $p \to \infty$ convergence -/

private lemma norm_c_nonneg {a : ℝ} (ha : 0 ≤ a) : ‖(a : ℂ)‖ = a := by simp [ha]

private lemma norm_integral_rem_le (p : ℕ) (k x₁ x₂ y' z' r₀ M A C B : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (a : ℂ) (ha : ‖a‖ ≤ A) (f w : ℝ → ℂ)
    (hf : ∀ t, f t = w t * phaseTaylorRem p k (r3D t y' z') r₀)
    (hw : ∀ t ∈ Set.uIoc x₁ x₂, ‖w t‖ ≤ C)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) (hB : A * (2 * C * |x₂ - x₁|) = B) :
    ‖a * ∫ t in x₁..x₂, f t‖ ≤ B * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  simp_rw [hf]
  have hint : ‖∫ t in x₁..x₂, w t * phaseTaylorRem p k (r3D t y' z') r₀‖ ≤
      (C * (2 * ((|k| * M) ^ p / (p.factorial : ℝ)))) * |x₂ - x₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ ?_)
    have hb := norm_cexp_phase_taylor_sub_le p k (r3D t y' z') r₀ ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM t (Set.uIoc_subset_uIcc ht)) (abs_nonneg k))
      (by positivity)).trans hsmall)
    have hdiv : (|k| * |r3D t y' z' - r₀|) ^ p / (p.factorial : ℝ) ≤
        (|k| * M) ^ p / (p.factorial : ℝ) := by gcongr; exact hM t (Set.uIoc_subset_uIcc ht)
    rw [norm_mul, phaseTaylorRem_def]
    exact mul_le_mul (hw t ht) (by linarith) (norm_nonneg _) hC
  rw [norm_mul, ← hB]; exact (mul_le_mul ha hint (norm_nonneg _) hA).trans_eq (by ring)

/-- Explicit factorial remainder bound for `seriesH` on $[x_1, x_2]$ ($k \ne 0, z' \ne 0$). -/
theorem norm_seriesH_sub_le (p : ℕ) {k : ℝ} (hk : k ≠ 0) (x₁ x₂ y' : ℝ) {z' : ℝ}
    (hz : z' ≠ 0) (r₀ M : ℝ) (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
        (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀)‖ ≤
      (|x₂ - x₁| / (2 * Real.pi * |k| * |z'|)) * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  rw [seriesH_sub_rem_eq p k x₁ x₂ y' hz r₀]
  refine norm_integral_rem_le p k x₁ x₂ y' z' r₀ M (|z'| / (4 * Real.pi * |k|)) (1 / z' ^ 2) _
    (by positivity) (by positivity) _ (by simp [div_eq_mul_inv]) _
    (fun t : ℝ ↦ ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)⁻¹) (fun _ ↦ div_eq_inv_mul _ _) (fun t _ ↦ by
      rw [norm_inv, show (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 = ((t ^ 2 + z' ^ 2 : ℝ) : ℂ) from by
        push_cast; rfl, norm_c_nonneg (by positivity), inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hz)
        (by linarith [sq_nonneg t]))
    hM hsmall ?_
  have hpi := Real.pi_ne_zero; have hk_abs := abs_ne_zero.mpr hk
  have hz_abs := abs_ne_zero.mpr hz; rw [← sq_abs z']; field_simp; norm_num

/-- Explicit factorial remainder bound for `seriesDy'H` on $[x_1, x_2]$ ($z' \ne 0$). -/
theorem norm_seriesDy'H_sub_le (p : ℕ) (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0)
    (r₀ M : ℝ) (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z') -
        (seriesDy'H p k x₂ y' z' r₀ - seriesDy'H p k x₁ y' z' r₀)‖ ≤
      (|y'| * |x₂ - x₁| / (2 * Real.pi * z' ^ 2)) * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  rw [seriesDy'H_sub_rem_eq p k x₁ x₂ y' hz r₀]
  refine norm_integral_rem_le p k x₁ x₂ y' z' r₀ M (|y'| / (4 * Real.pi)) (1 / z' ^ 2) _
    (by positivity) (by positivity) _ (by simp) _
    (fun t : ℝ ↦ (z' : ℂ) / ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)))
    (fun _ ↦ by ring) (fun t _ ↦ by
      have hzr : |z'| ≤ r3D t y' z' := (Real.sqrt_sq_eq_abs z').symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg t, sq_nonneg y']))
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        show (r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) =
          ((r3D t y' z' * (t ^ 2 + z' ^ 2) : ℝ) : ℂ) from by push_cast; rfl,
        norm_c_nonneg (mul_nonneg (r3D_nonneg t y' z') (by positivity))]
      refine (div_le_div_of_nonneg_left (abs_nonneg z')
        (mul_pos (abs_pos.mpr hz) (sq_pos_of_ne_zero hz))
        (mul_le_mul hzr (by linarith [sq_nonneg t]) (sq_nonneg z')
          (r3D_nonneg t y' z'))).trans_eq ?_
      have hz_abs := abs_ne_zero.mpr hz; field_simp)
    hM hsmall ?_
  have hpi := Real.pi_ne_zero; field_simp; norm_num

/-- Explicit factorial remainder bound for `seriesDz'H` on $[x_1, x_2]$ ($y'^2 + z'^2 \ne 0$). -/
theorem norm_seriesDz'H_sub_le (p : ℕ) (k x₁ x₂ y' z' : ℝ)
    (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z') -
        (seriesDz'H p k x₂ y' z' r₀ - seriesDz'H p k x₁ y' z' r₀)‖ ≤
      (|x₂ - x₁| / (2 * Real.pi * Real.sqrt (y' ^ 2 + z' ^ 2))) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  set a := Real.sqrt (y' ^ 2 + z' ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hyz.symm)
  rw [seriesDz'H_sub_rem_eq p k x₁ x₂ y' z' hyz r₀]
  refine norm_integral_rem_le p k x₁ x₂ y' z' r₀ M (1 / (4 * Real.pi)) (1 / a) _
    (by positivity) (by positivity) _ (by simp) _
    (fun t : ℝ ↦ (r3D t y' z' : ℂ)⁻¹) (fun _ ↦ div_eq_inv_mul _ _) (fun t _ ↦ by
      rw [norm_inv, norm_c_nonneg (r3D_nonneg t y' z'), inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one ha_pos
        (by rw [r3D_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])))
    hM hsmall ?_
  have hpi := Real.pi_ne_zero; have ha_ne := ha_pos.ne'; field_simp; norm_num

/-- Explicit factorial remainder bound for `auxQ` on $[x_1, x_2]$ ($y'^2 + z'^2 \ne 0$). -/
theorem norm_auxQ_sub_le (p : ℕ) (k x₁ x₂ y' z' : ℝ)
    (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(integralFormQ k x₂ y' z' - integralFormQ k x₁ y' z') -
        (auxQ p k x₂ y' z' r₀ - auxQ p k x₁ y' z' r₀)‖ ≤
      ((|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 + 1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) *
          |x₂ - x₁| / (2 * Real.pi)) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  set a := Real.sqrt (y' ^ 2 + z' ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hyz.symm)
  rw [auxQ_sub_rem_eq p k x₁ x₂ y' z' hyz r₀]
  refine norm_integral_rem_le p k x₁ x₂ y' z' r₀ M (1 / (4 * Real.pi)) (|k| / a ^ 2 + 1 / a ^ 3) _
    (by positivity) (by positivity) _ (by simp) _
    (fun t : ℝ ↦ Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3)
    (fun _ ↦ rfl) (fun t _ ↦ by
      have ha_le : a ≤ r3D t y' z' := by
        rw [r3D_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_pow,
        Real.norm_eq_abs, norm_one, abs_of_nonneg (r3D_nonneg t y' z')]
      gcongr)
    hM hsmall (by ring)

/-- Explicit factorial remainder bound for `seriesDz'y'H` on $[x_1, x_2]$ ($y'^2 + z'^2 \ne 0$). -/
theorem norm_seriesDz'y'H_sub_le (p : ℕ) (k x₁ x₂ y' z' : ℝ)
    (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDz'y'H k x₂ y' z' - exactDz'y'H k x₁ y' z') -
        (seriesDz'y'H p k x₂ y' z' r₀ - seriesDz'y'H p k x₁ y' z' r₀)‖ ≤
      (|y'| * (|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 + 1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) *
          |x₂ - x₁| / (2 * Real.pi)) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  rw [seriesDz'y'H_sub_rem_eq p k x₁ x₂ y' z' r₀, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left
    (norm_auxQ_sub_le p k x₁ x₂ y' z' hyz r₀ M hM hsmall) (abs_nonneg y')).trans_eq (by ring)

/-- Explicit factorial remainder bound for `seriesDy'2H` on $[x_1, x_2]$ ($z' \ne 0$). -/
theorem norm_seriesDy'2H_sub_le (p : ℕ) (k x₁ x₂ y' : ℝ) {z' : ℝ}
    (hz : z' ≠ 0) (r₀ M : ℝ) (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z') -
        (seriesDy'2H p k x₂ y' z' r₀ - seriesDy'2H p k x₁ y' z' r₀)‖ ≤
      ((|k| / (2 * Real.pi * |z'|) +
          |z'| * (|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 +
            1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) / (2 * Real.pi)) * |x₂ - x₁|) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  have hyz : y' ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg y', sq_pos_of_ne_zero hz]
  rw [seriesDy'2H_sub_rem_eq p k x₁ x₂ y' z' r₀]
  have h1 : ‖-(k : ℂ) ^ 2 * ((exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
      (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀))‖ ≤
      (|k| / (2 * Real.pi * |z'|) * |x₂ - x₁|) * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
    by_cases hk : k = 0; · subst hk; simp
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left
      (norm_seriesH_sub_le p hk x₁ x₂ y' hz r₀ M hM hsmall) (sq_nonneg k)).trans_eq ?_
    have hk_abs := abs_ne_zero.mpr hk; rw [← sq_abs k]; field_simp
  have h2 : ‖(z' : ℂ) * ((integralFormQ k x₂ y' z' - integralFormQ k x₁ y' z') -
      (auxQ p k x₂ y' z' r₀ - auxQ p k x₁ y' z' r₀))‖ ≤
      (|z'| * (|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 + 1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) /
        (2 * Real.pi) * |x₂ - x₁|) * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (norm_auxQ_sub_le p k x₁ x₂ y' z' hyz r₀ M hM hsmall) (abs_nonneg z')).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma tendsto_zero_of_seg_fac (k x₁ x₂ y' z' r₀ C : ℝ) (E : ℂ) (S : ℕ → ℂ)
    (hbound : ∀ p : ℕ, ∀ M : ℝ, (∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M) →
      |k| * M / (p.succ : ℝ) ≤ 1 / 2 → ‖E - S p‖ ≤ C * ((|k| * M) ^ p / (p.factorial : ℝ))) :
    Tendsto (fun p : ℕ ↦ S p - E) atTop (nhds 0) := by
  set M := |x₂ - x₁| + |r3D x₁ y' z' - r₀|
  have hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M := fun t ht ↦
    (abs_sub_le _ (r3D x₁ y' z') _).trans
      (add_le_add (abs_r3D_sub_le_of_mem_uIcc Set.left_mem_uIcc ht) le_rfl)
  have hlim : Tendsto (fun p : ℕ ↦ |k| * M / (p.succ : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (|k| * M)).const_mul C)
    (Eventually.of_forall fun p ↦ norm_nonneg _) (((tendsto_order.1 hlim).2 (1 / 2)
      (by norm_num)).mono (fun p hp ↦ (norm_sub_rev _ _).trans_le (hbound p M hM hp.le)))

/-- Convergence as $p \to \infty$ of `seriesH` to `exactPrimitiveH` on $[x_1, x_2]$ ($z' \ne 0$). -/
theorem tendsto_seriesH_sub_atTop (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀) -
      (exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z')) atTop (nhds 0) := by
  by_cases hk : k = 0; · subst hk; simp [seriesH_def, exactPrimitiveH_def]
  exact tendsto_zero_of_seg_fac k x₁ x₂ y' z' r₀ (|x₂ - x₁| / (2 * Real.pi * |k| * |z'|)) _ _
    (fun p M hM hp ↦ norm_seriesH_sub_le p hk x₁ x₂ y' hz r₀ M hM hp)

/-- Convergence as $p \to \infty$ of `seriesDy'H` to `exactDy'H` on $[x_1, x_2]$ ($z' \ne 0$). -/
theorem tendsto_seriesDy'H_sub_atTop (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ (seriesDy'H p k x₂ y' z' r₀ - seriesDy'H p k x₁ y' z' r₀) -
      (exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z')) atTop (nhds 0) :=
  tendsto_zero_of_seg_fac k x₁ x₂ y' z' r₀ (|y'| * |x₂ - x₁| / (2 * Real.pi * z' ^ 2)) _ _
    (fun p M hM hp ↦ norm_seriesDy'H_sub_le p k x₁ x₂ y' hz r₀ M hM hp)

/-- Convergence as $p \to \infty$ of `seriesDz'H` to `exactDz'H` on $[x_1, x_2]$
($y'^2 + z'^2 \ne 0$). -/
theorem tendsto_seriesDz'H_sub_atTop (k x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ (seriesDz'H p k x₂ y' z' r₀ - seriesDz'H p k x₁ y' z' r₀) -
      (exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z')) atTop (nhds 0) :=
  tendsto_zero_of_seg_fac k x₁ x₂ y' z' r₀ (|x₂ - x₁| / (2 * Real.pi * Real.sqrt (y' ^ 2 + z' ^ 2)))
    _ _ (fun p M hM hp ↦ norm_seriesDz'H_sub_le p k x₁ x₂ y' z' hyz r₀ M hM hp)

/-- Convergence as $p \to \infty$ of `seriesDy'2H` to `exactDy'2H` on $[x_1, x_2]$ ($z' \ne 0$). -/
theorem tendsto_seriesDy'2H_sub_atTop (k x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ (seriesDy'2H p k x₂ y' z' r₀ - seriesDy'2H p k x₁ y' z' r₀) -
      (exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z')) atTop (nhds 0) :=
  tendsto_zero_of_seg_fac k x₁ x₂ y' z' r₀
    ((|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 +
      1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) / (2 * Real.pi)) * |x₂ - x₁|) _ _
    (fun p M hM hp ↦ norm_seriesDy'2H_sub_le p k x₁ x₂ y' hz r₀ M hM hp)

/-- Convergence as $p \to \infty$ of `seriesDz'y'H` to `exactDz'y'H` on $[x_1, x_2]$
($y'^2 + z'^2 \ne 0$). -/
theorem tendsto_seriesDz'y'H_sub_atTop (k x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ (seriesDz'y'H p k x₂ y' z' r₀ - seriesDz'y'H p k x₁ y' z' r₀) -
      (exactDz'y'H k x₂ y' z' - exactDz'y'H k x₁ y' z')) atTop (nhds 0) :=
  tendsto_zero_of_seg_fac k x₁ x₂ y' z' r₀
    (|y'| * (|k| / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 2 + 1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) *
      |x₂ - x₁| / (2 * Real.pi)) _ _
    (fun p M hM hp ↦ norm_seriesDz'y'H_sub_le p k x₁ x₂ y' z' hyz r₀ M hM hp)

/-! ### In-plane regularity ($z' = 0$, Eq. `(H4.9)`) and limiting closed forms -/

/-- In-plane vanishing Eq. `(H4.9)` for series primitives at $z' = 0$. -/
theorem series_vanish_of_z_eq_zero (p : ℕ) (k x y' r₀ : ℝ) :
    seriesH p k x y' 0 r₀ = 0 ∧ seriesDxH k x y' 0 = 0 ∧ seriesDy'H p k x y' 0 r₀ = 0 ∧
      seriesDxy'H k x y' 0 = 0 ∧ seriesDy'2H p k x y' 0 r₀ = 0 := by
  simp [seriesH_def, seriesDxH_def, seriesDy'H_def, seriesDxy'H_def, seriesDy'2H_def]

/-- Regularity at $z' = 0$ (Eq. `(H4.9)`): closed-form series expressions for
$\frac{\partial H}{\partial z'}$ and $\frac{\partial^2 H}{\partial z' \partial y'}$
when $z' = 0$. -/
theorem seriesDz'H_zero_z (p : ℕ) (k x y' r₀ : ℝ) :
    seriesDz'H p k x y' 0 r₀ = (x : ℂ) * auxT k x y' 0 -
      (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralI ((l : ℤ) - 1) x |y'| : ℂ) := by
  simp [seriesDz'H_def, auxU_def, Real.sqrt_sq_eq_abs]

theorem seriesDz'y'H_zero_z (p : ℕ) (k x y' r₀ : ℝ) :
    seriesDz'y'H p k x y' 0 r₀ = (x : ℂ) * auxP k x y' 0 -
      ((y' : ℂ) / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ *
          (Complex.I * (k : ℂ) * (integralI ((l : ℤ) - 2) x |y'| : ℂ) -
            (integralI ((l : ℤ) - 3) x |y'| : ℂ)) := by
  simp only [seriesDz'y'H_def, auxQ_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  field_simp

/-- Regularity at $z' = 0$ (Eqs. `(H4.9)` and `(H9)`): in-plane vanishing of `laplaceH`,
`laplaceDxH`, `laplaceDy'H`, `laplaceDxy'H`, and `laplaceDy'2H`, together with closed-form
Laplace expressions for $\frac{\partial H}{\partial z'}$ and
$\frac{\partial^2 H}{\partial z' \partial y'}$ when $z' = 0$ and $y' \ne 0$. -/
theorem laplace_zero_z (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) :
    laplaceH x y' 0 = 0 ∧ laplaceDxH x y' 0 = 0 ∧ laplaceDy'H x y' 0 = 0 ∧
      laplaceDxy'H x y' 0 = 0 ∧ laplaceDy'2H x y' 0 = 0 ∧
      laplaceDz'H x y' 0 = (x / (4 * Real.pi)) * ((Real.sqrt (x ^ 2 + y' ^ 2) - y') / x ^ 2) -
        Real.log (x + Real.sqrt (x ^ 2 + y' ^ 2)) / (4 * Real.pi) ∧
      (x ≠ 0 → laplaceDz'y'H x y' 0 =
        (Real.sqrt (x ^ 2 + y' ^ 2) - y') / (4 * Real.pi * x * y')) := by
  have ha : |y'| ≠ 0 := abs_ne_zero.mpr hy
  refine ⟨by simp [laplaceH_def], by simp [laplaceDxH_def], by simp [laplaceDy'H_def],
    by simp [laplaceDxy'H_def], by simp [laplaceDy'2H_def],
    by simp [laplaceDz'H_def, r3D_def, rAux_def, Real.sqrt_sq_eq_abs,
      integralI_neg_one x ha, add_comm], fun hx ↦ ?_⟩
  simp only [laplaceDz'y'H_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    integralI_neg_three x ha, r3D_def, rAux_def, sq_abs]
  have hr2 : Real.sqrt (x ^ 2 + y' ^ 2) ^ 2 = x ^ 2 + y' ^ 2 := Real.sq_sqrt (by positivity)
  have hpi := Real.pi_ne_zero; field_simp; nlinarith [hr2]

/-- Limiting case $x = 0$: elementary integrals $k_0(0; y', z') = 0$, $k_{-1}(0; y', z') = 0$,
and $k_1(0; y', z') = z' \ln \sqrt{y'^2 + z'^2}$. -/
theorem integralK_zero_left (y' z' : ℝ) : integralK 0 0 y' z' = 0 := by
  by_cases hz : z' = 0 <;> simp [hz, integralK_zero]

theorem integralK_neg_one_zero_left (y' z' : ℝ) : integralK (-1) 0 y' z' = 0 := by
  by_cases hy : y' = 0
  · subst hy; by_cases hz : z' = 0 <;>
      simp [hz, integralK_zero_y, show (-1 : ℤ) - 2 = -3 by rfl, integralI_neg_three 0]
  · simp [integralK_neg_one 0 hy z']

theorem integralK_one_zero_left (y' z' : ℝ) :
    integralK 1 0 y' z' = z' * Real.log (Real.sqrt (y' ^ 2 + z' ^ 2)) := by
  by_cases hz : z' = 0 <;> simp [hz, integralK_one, r3D_def, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Limiting case $x = 0$: simplified closed forms for $P, T$, exact primitives,
and Laplace limits. -/
theorem auxP_zero_x (k y' z' : ℝ) :
    auxP k 0 y' z' = (1 / (4 * (Real.pi : ℂ) * (z' : ℂ) ^ 2)) *
      (((y' : ℂ) / (Real.sqrt (y' ^ 2 + z' ^ 2) : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + z' ^ 2) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) := by
  simp only [auxP_def, r3D_def, zero_pow two_ne_zero, Complex.ofReal_zero, zero_add]; ring

theorem auxT_zero_x (k y' z' : ℝ) :
    auxT k 0 y' z' = (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + z' ^ 2) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
      (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (z' : ℂ) ^ 2) := by
  simp only [auxT_def, r3D_def, zero_pow two_ne_zero, Complex.ofReal_zero, zero_add]; ring

theorem exactPrimitives_zero_x (k y' z' : ℝ) :
    exactPrimitiveH k 0 y' z' = 0 ∧ exactDy'H k 0 y' z' = 0 ∧
      exactDz'H k 0 y' z' = 0 ∧ exactDy'2H k 0 y' z' = 0 ∧
      exactDz'y'H k 0 y' z' = 0 := by
  simp [exactPrimitiveH_def, exactDy'H_def, exactDz'H_def,
    exactDy'2H_def, exactDz'y'H_def, auxR_def, integralK_zero_left]

theorem laplace_zero_x (y' z' : ℝ) :
    laplaceH 0 y' z' = -(z' * Real.log (Real.sqrt (y' ^ 2 + z' ^ 2))) / (4 * Real.pi) ∧
      laplaceDy'H 0 y' z' = 0 ∧ laplaceDz'y'H 0 y' z' = 0 := by
  refine ⟨by simp [laplaceH_def, integralK_zero_left, integralK_one_zero_left],
    by simp [laplaceDy'H_def, integralK_zero_left, integralK_neg_one_zero_left], ?_⟩
  by_cases ha : Real.sqrt (y' ^ 2 + z' ^ 2) = 0 <;>
    simp [laplaceDz'y'H_def, ha, integralI_neg_three 0,
      integralI_zero_of_ne_neg_one (by omega : (-3 : ℤ) ≠ -1)]

/-- Limiting case $y' = 0$ via Eq. `(B1.0)` ($k_m(x; 0, z') = z' i_{m-2}(x; |z'|)$):
simplified series, exact, and Laplace closed forms (`lines 302, 401–404`). -/
theorem auxP_zero_y (k x z' : ℝ) :
    auxP k x 0 z' = -(1 / (4 * (Real.pi : ℂ) * ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2))) := by
  simp only [auxP_def, Complex.ofReal_zero, zero_div, zero_mul, mul_zero, Complex.exp_zero,
    zero_sub]; field_simp

theorem seriesH_zero_y (p : ℕ) (k x z' r₀ : ℝ) :
    seriesH p k x 0 z' r₀ = ((z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
      ((integralI (-2) x |z'| : ℂ) - Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
        ∑ l ∈ Finset.range p, seriesCoeffA p l k r₀ * (integralI ((l : ℤ) - 2) x |z'| : ℂ)) := by
  simp only [seriesH_def, auxR_def, auxS_def, integralK_zero_y, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, show (0 : ℤ) - 2 = -2 by rfl, Complex.ofReal_mul]
  simp_rw [mul_left_comm (seriesCoeffA p _ k r₀) (z' : ℂ), ← Finset.mul_sum]; ring

theorem seriesDy'H_eq_exactDy'H_zero_y (p : ℕ) (k x z' r₀ : ℝ) :
    seriesDy'H p k x 0 z' r₀ = exactDy'H k x 0 z' := by
  simp [seriesDy'H_def, auxV_def, exactDy'H_def]

theorem seriesDxy'H_zero_y (k x z' : ℝ) :
    seriesDxy'H k x 0 z' = (z' : ℂ) / (4 * (Real.pi : ℂ) * ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) := by
  rw [seriesDxy'H_def, auxP_zero_y]; ring

theorem seriesDz'y'H_eq_exactDz'y'H_zero_y (p : ℕ) (k x z' r₀ : ℝ) :
    seriesDz'y'H p k x 0 z' r₀ = exactDz'y'H k x 0 z' := by
  simp [seriesDz'y'H_def, exactDz'y'H_def]

theorem laplace_zero_y (x z' : ℝ) :
    laplaceH x 0 z' = -(z' * integralI (-1) x |z'|) / (4 * Real.pi) ∧
      laplaceDy'H x 0 z' = (z' * integralI (-2) x |z'|) / (4 * Real.pi) ∧
      laplaceDxy'H x 0 z' = (z' / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) ∧
      laplaceDy'2H x 0 z' = -(z' * integralI (-3) x |z'|) / (4 * Real.pi) ∧
      laplaceDz'y'H x 0 z' = -(x / (4 * Real.pi)) * (1 / (x ^ 2 + z' ^ 2)) := by
  refine ⟨?_, ?_, by simp [laplaceDxy'H_def], by simp [laplaceDy'2H_def, Real.sqrt_sq_eq_abs],
    by simp [laplaceDz'y'H_def]⟩ <;>
    simp [laplaceH_def, laplaceDy'H_def, integralK_zero_y, show (1 : ℤ) - 2 = -1 by rfl,
      show (0 : ℤ) - 2 = -2 by rfl]

/-- Singular in-plane limiting case $z' = 0, y' = 0, x \ne 0$ via Eq. `(A6.1)`:
explicit evaluation of `auxU`, `seriesDz'H`, `seriesDz'y'H`, `laplaceDz'H`, and
`laplaceDz'y'H` (`lines 298–301, 383–387`). -/
theorem auxU_zero_y_zero_z {p : ℕ} (hp : 1 ≤ p) (k x r₀ : ℝ) :
    auxU p k x 0 0 r₀ = (1 / (4 * (Real.pi : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) *
      (seriesCoeffA p 0 k r₀ * (((SignType.sign x : ℝ) * Real.log |x| : ℝ) : ℂ) +
        ∑ m ∈ Finset.range (p - 1),
          seriesCoeffA p (m + 1) k r₀ * ((x * |x| ^ m / ((m : ℝ) + 1) : ℝ) : ℂ)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [auxU_def]; simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_zero, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']; congr 1; rw [add_comm]; congr 1
  · simp [integralI_neg_one_zero]
  · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
      integralI_zero_of_ne_neg_one (by omega : (m : ℤ) ≠ -1)]
    simp [zpow_natCast]

theorem seriesDz'H_zero_y_zero_z (p : ℕ) (k : ℝ) {x : ℝ} (hx : x ≠ 0) (r₀ : ℝ) :
    seriesDz'H p k x 0 0 r₀ = (Complex.exp (Complex.I * (k : ℂ) * ((|x| : ℝ) : ℂ)) - 1) /
      (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) - auxU p k x 0 0 r₀ := by
  rw [seriesDz'H_def]; congr 1
  simp only [auxT_def, r3D_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  by_cases hk : k = 0; · subst hk; simp
  have hx_c := Complex.ofReal_ne_zero.mpr hx; have hk_c := Complex.ofReal_ne_zero.mpr hk; field_simp

theorem seriesDz'y'H_zero_y_zero_z (p : ℕ) (k : ℝ) {x : ℝ} (hx : x ≠ 0) (r₀ : ℝ) :
    seriesDz'y'H p k x 0 0 r₀ = -(1 / (4 * (Real.pi : ℂ) * (x : ℂ))) := by
  rw [seriesDz'y'H_def, auxP_zero_y]; have hx_c := Complex.ofReal_ne_zero.mpr hx
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero]; field_simp

theorem laplace_zero_y_zero_z {x : ℝ} (hx : x ≠ 0) :
    laplaceDz'H x 0 0 = (SignType.sign x : ℝ) * (1 - Real.log |x|) / (4 * Real.pi) ∧
      laplaceDz'y'H x 0 0 = -(1 / (4 * Real.pi * x)) := by
  refine ⟨?_, ?_⟩
  · rw [laplaceDz'H_def]
    simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_zero, integralI_neg_one_zero,
      r3D_def, Real.sqrt_sq_eq_abs, sub_zero]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt, sign_neg hlt]
      simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]; field_simp; ring
    · exact absurd rfl hx
    · rw [abs_of_pos hgt, sign_pos hgt]; simp only [SignType.coe_one, one_mul]; field_simp
  · rw [laplaceDz'y'H_def]
    simp only [zero_div, zero_mul, zero_pow two_ne_zero, add_zero, zero_sub]; field_simp

end Papers.arxiv_2103_17196
