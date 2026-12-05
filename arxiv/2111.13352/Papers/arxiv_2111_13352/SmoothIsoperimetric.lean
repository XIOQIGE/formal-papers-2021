module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13352.Errata
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Papers.arxiv_2111_13352.DiscreteWirtinger
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Smooth Higher-Order Wirtinger and Isoperimetric Inequalities

Formalization of Section 6 (`\label{sec smooth}`) of `arXiv:2111.13352v2` (*A unified approach to
higher order discrete and smooth isoperimetric inequalities*), establishing the smooth higher-order
Wirtinger inequality, the smooth higher-order isoperimetric
inequalities with circle rigidity, the classical `m = 1` (Chakerian) and `m = 2` (Kwong--Lee)
specializations, and joint intended-domain witnesses (both equality at non-unit radius `R = 2`
and strict inequality on a non-circular simple closed curve).

Working directly with planar Jordan curves via `TauCeti.filledHull`,
`TauCeti.Contour.jordanSign`, and `TauCeti.signedArea`, the smooth Wirtinger inequalities are
proved unconditionally under standard Lean axioms via Parseval (`hasSum_sq_fourierCoeffOn`) and
Fourier differentiation (`TauCeti.fourierCoeffOn_iteratedDeriv`), while equality rigidity in the
isoperimetric theorem uses trigonometric autocorrelation rigidity
(`DiscreteFourier.autocorrelation_eq_zero_at_most_one_nonzero`).

## Main declarations

* `Papers.«arxiv-2111.13352».PlaneCurve.smoothWirtingerP`,
  `Papers.«arxiv-2111.13352».PlaneCurve.smoothWirtingerS`,
  `Papers.«arxiv-2111.13352».PlaneCurve.smoothCoeffS`,
  `Papers.«arxiv-2111.13352».PlaneCurve.eval_smoothWirtingerP`,
  `Papers.«arxiv-2111.13352».PlaneCurve.eval_smoothWirtingerP_one`,
  `Papers.«arxiv-2111.13352».PlaneCurve.mul_smoothWirtingerS_add_eval_one`,
  `Papers.«arxiv-2111.13352».PlaneCurve.prod_one_sub_sq_eq`.
* `Papers.«arxiv-2111.13352».PlaneCurve.smooth_higher_wirtinger`,
  `Papers.«arxiv-2111.13352».PlaneCurve.smooth_higher_wirtinger_eq_iff`.
* `Papers.«arxiv-2111.13352».PlaneCurve.enclosedDomain`,
  `Papers.«arxiv-2111.13352».PlaneCurve.enclosedArea`,
  `Papers.«arxiv-2111.13352».PlaneCurve.outwardUnitNormal`,
  `Papers.«arxiv-2111.13352».PlaneCurve.curvatureVec`,
  `Papers.«arxiv-2111.13352».PlaneCurve.enclosedArea_eq_signedArea`.
* `Papers.«arxiv-2111.13352».PlaneCurve.smooth_higher_isoperimetric`,
  `Papers.«arxiv-2111.13352».PlaneCurve.smooth_higher_isoperimetric_eq_iff`,
  `Papers.«arxiv-2111.13352».PlaneCurve.chakerian_isoperimetric`,
  `Papers.«arxiv-2111.13352».PlaneCurve.kwong_lee_isoperimetric`.
* `Papers.«arxiv-2111.13352».PlaneCurve.witnessCircle`,
  `Papers.«arxiv-2111.13352».PlaneCurve.witnessCircle_props`,
  `Papers.«arxiv-2111.13352».PlaneCurve.witnessCircle_enclosedArea`,
  `Papers.«arxiv-2111.13352».PlaneCurve.witnessCircle_isoperimetric_eq`,
  `Papers.«arxiv-2111.13352».PlaneCurve.erratumCurve_jordanSign`,
  `Papers.«arxiv-2111.13352».PlaneCurve.erratumCurve_isoperimetric_one_strict`,
  `Papers.«arxiv-2111.13352».PlaneCurve.erratumCurve_chakerian_strict`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`, Section 1 & Section 6):
  - Proposition 6 (`\label{prop higher}`): `smoothWirtingerP`, `smoothWirtingerS`,
    `smoothCoeffS`, `smooth_higher_wirtinger`, `smooth_higher_wirtinger_eq_iff`.
  - Theorem 1 & Theorem 5 (`\label{smooth thm}`): `enclosedDomain`, `enclosedArea`,
    `outwardUnitNormal`, `curvatureVec`, `enclosedArea_eq_signedArea`,
    `smooth_higher_isoperimetric`, `smooth_higher_isoperimetric_eq_iff`.
  - Chakerian's sharpened isoperimetric inequality: `chakerian_isoperimetric`.
  - Kwong--Lee second-order isoperimetric inequality `(5.4)` (`\eqref{KL}`):
    `kwong_lee_isoperimetric`.
  - Lean makes the positive-integer convention `1 ≤ m` explicit and states circle equality in
    arclength `s` as `z(s) = b e^{2π i s / L}` (corresponding to `z(t) = b e^{it}` in `t = 2π s
    / L`;
    see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral
open scoped Real Interval ContDiff

namespace Papers.arxiv_2111_13352.PlaneCurve

/-! ### Section 1: Smooth Wirtinger Polynomials -/

section Polynomials

/-- Smooth Wirtinger factor polynomial $P_m(t) = \prod_{j=2}^m (t - j^2)$ ($P_1 = 1$). -/
noncomputable def smoothWirtingerP (m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C ((j : ℝ) ^ 2))

/-- Definitional unfolding of `PlaneCurve.smoothWirtingerP`. -/
theorem smoothWirtingerP_def (m : ℕ) :
    smoothWirtingerP m = ∏ j ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)) := rfl

/-- Divided-difference polynomial $S_m(t) = (P_m(t) - P_m(1)) / (t - 1)$. -/
noncomputable def smoothWirtingerS (m : ℕ) : Polynomial ℝ :=
  (smoothWirtingerP m) /ₘ (Polynomial.X - Polynomial.C 1)

/-- Definitional unfolding of `PlaneCurve.smoothWirtingerS`. -/
theorem smoothWirtingerS_def (m : ℕ) :
    smoothWirtingerS m = (smoothWirtingerP m) /ₘ (Polynomial.X - Polynomial.C 1) := rfl

/-- Coefficient $s_{m,l}$ of $t^{l-1}$ in `smoothWirtingerS m` (for $1 \le l \le m - 1$). -/
noncomputable def smoothCoeffS (m l : ℕ) : ℝ := (smoothWirtingerS m).coeff (l - 1)

/-- Definitional unfolding of `PlaneCurve.smoothCoeffS`. -/
theorem smoothCoeffS_def (m : ℕ) :
    smoothCoeffS m = fun l : ℕ ↦ (smoothWirtingerS m).coeff (l - 1) := rfl

@[simp, grind =]
theorem smoothCoeffS_apply (m l : ℕ) : smoothCoeffS m l = (smoothWirtingerS m).coeff (l - 1) := rfl

/-- Evaluation formula for `smoothWirtingerP m`. -/
theorem eval_smoothWirtingerP (m : ℕ) (x : ℝ) :
    (smoothWirtingerP m).eval x = ∏ j ∈ Finset.Icc 2 m, (x - (j : ℝ) ^ 2) := by
  rw [smoothWirtingerP_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Evaluation of `smoothWirtingerP m` at `1`. -/
theorem eval_smoothWirtingerP_one (m : ℕ) :
    (smoothWirtingerP m).eval 1 = ∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2) :=
  eval_smoothWirtingerP m 1

/-- Exact Euclidean relation `(X - C 1) * S_m + C (P_m.eval 1) = P_m`. -/
theorem mul_smoothWirtingerS_add_eval_one (m : ℕ) :
    (Polynomial.X - Polynomial.C 1) * smoothWirtingerS m +
        Polynomial.C ((smoothWirtingerP m).eval 1) = smoothWirtingerP m := by
  rw [smoothWirtingerS_def, add_comm, ← Polynomial.modByMonic_X_sub_C_eq_C_eval,
    Polynomial.modByMonic_add_div]

/-- Natural degree of `smoothWirtingerP m` is `m - 1` for `1 ≤ m`. -/
theorem natDegree_smoothWirtingerP {m : ℕ} (hm : 1 ≤ m) :
    (smoothWirtingerP m).natDegree = m - 1 := by
  rw [smoothWirtingerP_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Icc]; omega

/-- Evaluation of `smoothWirtingerS m` as `∑ l ∈ Icc 1 (m - 1), smoothCoeffS m l * x ^ (l - 1)`. -/
theorem eval_smoothWirtingerS {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (smoothWirtingerS m).eval x =
      ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l * x ^ (l - 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hs0 : smoothWirtingerS 1 = 0 := by
      rw [smoothWirtingerS_def, smoothWirtingerP_def, Finset.Icc_eq_empty (by decide),
        Finset.prod_empty, (Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_sub_C 1)).mpr
          (by rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]
              exact WithBot.coe_lt_coe.mpr zero_lt_one)]
    rw [hs0, Polynomial.eval_zero, show Finset.Icc 1 (1 - 1) = ∅ by decide, Finset.sum_empty]
  · have hdeg : (smoothWirtingerS m).natDegree < m - 1 := by
      rw [smoothWirtingerS_def, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C 1),
        natDegree_smoothWirtingerP hm, Polynomial.natDegree_X_sub_C]; omega
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun l hl ↦ ⟨l - 1, ?_, by simp only [Finset.mem_Icc] at hl; omega⟩) (fun r _ ↦ by simp)
    · simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
    · simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega

/-- Closed-form factorial identity
$\prod_{j=2}^m (1 - j^2) = -\frac{(-1)^m}{2}(m-1)!(m+1)!$ for `1 ≤ m`. -/
theorem prod_one_sub_sq_eq {m : ℕ} (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2) =
      -((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 by rfl, show Finset.Icc 2 1 = ∅ by decide, Finset.prod_empty]
    norm_num [Nat.factorial]
  | succ r ih =>
    have hsplit : Finset.Icc 2 (r + 1 + 1) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih, show r + 1 + 1 - 1 = r + 1 by omega,
      show r + 1 - 1 = r by omega, show r + 1 + 1 + 1 = (r + 2) + 1 by omega,
      show r + 1 + 1 = r + 2 by omega, Nat.factorial_succ r, Nat.factorial_succ (r + 2), pow_succ]
    push_cast; ring

private lemma smoothCoeffS_two_one : smoothCoeffS 2 1 = 1 := by
  have hP2 : smoothWirtingerP 2 = Polynomial.X - Polynomial.C 4 := by
    rw [smoothWirtingerP_def, show Finset.Icc 2 2 = {2} by decide, Finset.prod_singleton]; norm_num
  have hdiv : Polynomial.C (-3) + (Polynomial.X - Polynomial.C 1) * 1 = smoothWirtingerP 2 := by
    ext i; rw [hP2]; cases i with
    | zero => simp; norm_num
    | succ n => cases n <;> simp [Polynomial.coeff_one]
  have huniq := Polynomial.div_modByMonic_unique (f := smoothWirtingerP 2) (1 : Polynomial ℝ)
    (Polynomial.C (-3)) (Polynomial.monic_X_sub_C 1) ⟨hdiv, by
      rw [Polynomial.degree_X_sub_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr zero_lt_one)⟩
  rw [smoothCoeffS_apply, smoothWirtingerS_def, huniq.1]; simp

end Polynomials

/-! ### Section 2: Smooth Higher-Order Wirtinger Inequality (Proposition `\label{prop higher}`) -/

section HigherWirtinger

private lemma exp_I_mul_int_eq_fourier (n : ℤ) (t : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) = fourier n (t : AddCircle (2 * Real.pi - 0)) := by
  rw [fourier_coe_apply]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 1; simp only [sub_zero]; push_cast; field_simp [h2pi]

private lemma memLp_two_of_continuous {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  have hsub : Set.Ioc a b ⊆ [[a, b]] := by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self
  exact (hf.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
    hsub).mono_exponent le_top

private lemma fourierCoeffOn_two_pi_iteratedDeriv {m : ℕ} {z : ℝ → ℂ}
    (hper : Function.Periodic z (2 * Real.pi)) (hcd : ContDiff ℝ m z) (n : ℤ) {j : ℕ}
    (hj : j ≤ m) :
    fourierCoeffOn Real.two_pi_pos (iteratedDeriv j z) n =
      (Complex.I * (n : ℂ)) ^ j * fourierCoeffOn Real.two_pi_pos z n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h := TauCeti.fourierCoeffOn_iteratedDeriv hcd hper 0 n hj
  simp only [zero_add] at h
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [h]; congr 2; push_cast; field_simp [h2pi]

private lemma fourierCoeffOn_finset_sum_exp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → ℤ) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun t : ℝ ↦ ∑ i ∈ s, c i * Complex.exp (Complex.I * (f i : ℂ) * t)) k =
      ∑ i ∈ s, if f i = k then c i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [fourierCoeffOn_eq_integral]; simp
  | @insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, c i * Complex.exp (Complex.I * (f i : ℂ) * t)) =
        fun t : ℝ ↦ c a * Complex.exp (Complex.I * (f a : ℂ) * t) +
          ∑ i ∈ s, c i * Complex.exp (Complex.I * (f i : ℂ) * t) := by
      ext t; exact Finset.sum_insert ha
    have hc1 : Continuous (fun t : ℝ ↦ c a * Complex.exp (Complex.I * (f a : ℂ) * t)) := by
      fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ ∑ i ∈ s, c i * Complex.exp (Complex.I * (f i : ℂ) * t)) :=
      by fun_prop
    rw [hfun, TauCeti.fourierCoeffOn_add Real.two_pi_pos (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), ih, Finset.sum_insert ha]
    congr 1
    have hfour : (fun t : ℝ ↦ c a * Complex.exp (Complex.I * (f a : ℂ) * t)) =
        fun t : ℝ ↦ c a * fourier (f a) (t : AddCircle (2 * Real.pi - 0)) := by
      ext t; rw [exp_I_mul_int_eq_fourier]
    rw [hfour, fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (f a) k,
      Pi.single_apply]
    by_cases hfk : f a = k
    · subst hfk; simp
    · simp [hfk, Ne.symm hfk]

private lemma eq_of_periodic_of_eqOn_Icc {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (heq : Set.EqOn f g (Set.Icc 0 T)) (t : ℝ) : f t = g t := by
  let k : ℤ := ⌊t / T⌋
  let u : ℝ := t - (k : ℝ) * T
  have h1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have h2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  have htu : t = u + (k : ℝ) * T := by dsimp [u]; ring
  rw [htu, hf.int_mul k u, hg.int_mul k u]
  exact heq ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩

private lemma hasSum_smooth_higher_wirtinger {m : ℕ} (hm : 1 ≤ m) {z : ℝ → ℂ}
    (hper : Function.Periodic z (2 * Real.pi)) (hcd : ContDiff ℝ m z) :
    HasSum
      (fun n : ℤ ↦
        (2 * Real.pi) * (∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2)
      ((∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
          (∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2)) +
        ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t‖ ^ 2) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc0 : Continuous z := hcd.continuous
  have hc1 : Continuous (deriv z) := by
    simpa only [iteratedDeriv_one] using hcd.continuous_iteratedDeriv 1 (by exact_mod_cast hm)
  have hparseval_z : HasSum
      (fun n : ℤ ↦ (2 * Real.pi) * ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2)
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t‖ ^ 2) := by
    have h := (hasSum_sq_fourierCoeffOn Real.two_pi_pos
      (memLp_two_of_continuous Real.two_pi_pos.le hc0)).mul_left (2 * Real.pi)
    simpa only [sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] using h
  have hparseval_dz : HasSum
      (fun n : ℤ ↦ (2 * Real.pi) * (n : ℝ) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2)
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv z t‖ ^ 2) := by
    have h := (hasSum_sq_fourierCoeffOn Real.two_pi_pos
      (memLp_two_of_continuous Real.two_pi_pos.le hc1)).mul_left (2 * Real.pi)
    have hnorm : ∀ n : ℤ, ‖fourierCoeffOn Real.two_pi_pos (deriv z) n‖ ^ 2 =
        (n : ℝ) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 := fun n ↦ by
      rw [← iteratedDeriv_one, fourierCoeffOn_two_pi_iteratedDeriv hper hcd n hm, pow_one,
        norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    simp_rw [hnorm, sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h
    exact h
  have hbase : HasSum
      (fun n : ℤ ↦ (2 * Real.pi) * (smoothWirtingerP m).eval 1 * ((n : ℝ) ^ 2 - 1) *
        ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2)
      ((∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2)) := by
    have hsub := (hparseval_dz.sub hparseval_z).mul_left (∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2))
    have hi1 : IntervalIntegrable (fun t ↦ ‖deriv z t‖ ^ 2) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun t ↦ ‖deriv z t‖ ^ 2).intervalIntegrable _ _
    have hi0 : IntervalIntegrable (fun t ↦ ‖z t‖ ^ 2) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun t ↦ ‖z t‖ ^ 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi0] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    rw [eval_smoothWirtingerP_one]; ring
  have hterm : ∀ l ∈ Finset.Icc 1 (m - 1), HasSum
      (fun n : ℤ ↦ (2 * Real.pi) * smoothCoeffS m l * ((n : ℝ) ^ 2) ^ (l - 1) *
        ((n : ℝ) ^ 2 - 1) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2)
      (smoothCoeffS m l * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t‖ ^ 2) := by
    intro l hl; simp only [Finset.mem_Icc] at hl
    have hc_hi : Continuous (iteratedDeriv (l + 1) z) :=
      hcd.continuous_iteratedDeriv (l + 1) (by exact_mod_cast (by omega : l + 1 ≤ m))
    have hc_lo : Continuous (iteratedDeriv (l - 1) z) :=
      hcd.continuous_iteratedDeriv (l - 1) (by exact_mod_cast (by omega : l - 1 ≤ m))
    let g : ℝ → ℂ := fun t ↦ iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t
    have hfc : ∀ n : ℤ, ‖fourierCoeffOn Real.two_pi_pos g n‖ ^ 2 =
        ((n : ℝ) ^ 2) ^ (l - 1) * ((n : ℝ) ^ 2 - 1) ^ 2 *
          ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 := fun n ↦ by
      rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos (hc_hi.intervalIntegrable _ _)
            (hc_lo.intervalIntegrable _ _),
          fourierCoeffOn_two_pi_iteratedDeriv hper hcd n (by omega),
          fourierCoeffOn_two_pi_iteratedDeriv hper hcd n (by omega)]
      have hfac : (Complex.I * (n : ℂ)) ^ (l + 1) * fourierCoeffOn Real.two_pi_pos z n +
            (Complex.I * (n : ℂ)) ^ (l - 1) * fourierCoeffOn Real.two_pi_pos z n =
          (Complex.I * (n : ℂ)) ^ (l - 1) * (((1 - (n : ℝ) ^ 2 : ℝ) : ℂ) *
            fourierCoeffOn Real.two_pi_pos z n) := by
        rw [show l + 1 = (l - 1) + 2 by omega, pow_add]; push_cast
        linear_combination (Complex.I * (n : ℂ)) ^ (l - 1) * (n : ℂ) ^ 2 *
          fourierCoeffOn Real.two_pi_pos z n * Complex.I_sq
      rw [hfac, norm_mul, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, ← pow_mul, mul_comm (l - 1) 2,
        pow_mul, sq_abs, sq_abs]; ring
    have hgL2 : MemLp g 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      memLp_two_of_continuous Real.two_pi_pos.le (by fun_prop)
    have hp := (hasSum_sq_fourierCoeffOn Real.two_pi_pos hgL2).mul_left
      (smoothCoeffS m l * (2 * Real.pi))
    have hval : smoothCoeffS m l * (2 * Real.pi) *
        ((2 * Real.pi - 0)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2) =
        smoothCoeffS m l * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g t‖ ^ 2 := by
      simp only [sub_zero, smul_eq_mul]; field_simp [h2pi_ne]
    rw [hval] at hp
    refine hp.congr_fun fun n ↦ ?_
    rw [hfc n]; ring
  refine (hbase.add (hasSum_sum hterm)).congr_fun fun n ↦ ?_
  have hpoly := congrArg (Polynomial.eval ((n : ℝ) ^ 2)) (mul_smoothWirtingerS_add_eval_one m)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, eval_smoothWirtingerP, eval_smoothWirtingerS hm] at hpoly
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Nat.cast_one, one_pow, ← hpoly,
    eval_smoothWirtingerP_one]
  have hpull : ∑ l ∈ Finset.Icc 1 (m - 1),
      (2 * Real.pi) * smoothCoeffS m l * ((n : ℝ) ^ 2) ^ (l - 1) * ((n : ℝ) ^ 2 - 1) ^ 2 *
        ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 =
      (2 * Real.pi) * ((n : ℝ) ^ 2 - 1) ^ 2 *
        (∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l * ((n : ℝ) ^ 2) ^ (l - 1)) *
        ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpull]; ring

private lemma spectral_prod_pos {m : ℕ} {n : ℤ} (hgt : (m : ℤ) < |n|) :
    0 < ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  refine Finset.prod_pos fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hjlt : (j : ℝ) < |(n : ℝ)| := by exact_mod_cast (by omega : (j : ℤ) < |n|)
  have : (j : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
    rw [← sq_abs (n : ℝ)]; exact sq_lt_sq' (by linarith [abs_nonneg (n : ℝ)]) hjlt
  linarith

private lemma spectral_prod_eq_zero_of_le {m : ℕ} {n : ℤ} (hn : n ≠ 0) (hle : |n| ≤ (m : ℤ)) :
    ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) = 0 := by
  have hmem : n.natAbs ∈ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    exact ⟨Int.natAbs_pos.mpr hn, Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hle)⟩
  have hzero : ((n : ℝ) ^ 2 - (n.natAbs : ℝ) ^ 2) = 0 := by
    rw [← Int.cast_natCast n.natAbs, Int.natCast_natAbs, Int.cast_abs, sq_abs, sub_self]
  exact Finset.prod_eq_zero hmem hzero

private lemma spectral_prod_nonneg {m : ℕ} {n : ℤ} (hn : n ≠ 0) :
    0 ≤ ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  rcases le_or_gt |n| (m : ℤ) with hle | hgt
  · rw [spectral_prod_eq_zero_of_le hn hle]
  · exact (spectral_prod_pos hgt).le

/-- Smooth higher-order Wirtinger inequality: for `1 ≤ m` and any
`2π`-periodic `C^m` function `z : ℝ → ℂ` with zero mean on `[0, 2π]`,
$$0 \le \prod_{j=2}^m (1 - j^2) \int_0^{2\pi} (|z'|^2 - |z|^2)\,dt +
  \sum_{l=1}^{m-1} s_{m,l} \int_0^{2\pi} |z^{(l+1)} + z^{(l-1)}|^2\,dt.$$ -/
theorem smooth_higher_wirtinger {m : ℕ} (hm : 1 ≤ m) {z : ℝ → ℂ}
    (hper : Function.Periodic z (2 * Real.pi)) (hcd : ContDiff ℝ m z)
    (hmean : ∫ t in (0 : ℝ)..(2 * Real.pi), z t = 0) :
    0 ≤ (∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
          (∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2)) +
        ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t‖ ^ 2 := by
  have hc0 : fourierCoeffOn Real.two_pi_pos z 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]; simp [hmean]
  refine (hasSum_smooth_higher_wirtinger hm hper hcd).nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (spectral_prod_nonneg hn)) (sq_nonneg _)

/-- Equality characterization for `smooth_higher_wirtinger`: equality holds if and only if `z` is
a zero-mean trigonometric polynomial of degree at most `m`. -/
theorem smooth_higher_wirtinger_eq_iff {m : ℕ} (hm : 1 ≤ m) {z : ℝ → ℂ}
    (hper : Function.Periodic z (2 * Real.pi)) (hcd : ContDiff ℝ m z)
    (hmean : ∫ t in (0 : ℝ)..(2 * Real.pi), z t = 0) :
    (∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
          (∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2)) +
        ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t‖ ^ 2 = 0 ↔
      ∃ a : ℤ → ℂ, ∀ t : ℝ,
        z t = ∑ n ∈ (Finset.Icc (-(m : ℤ)) m).erase 0, a n * Complex.exp (Complex.I * n * t) := by
  have hc0 : fourierCoeffOn Real.two_pi_pos z 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]; simp [hmean]
  have hsum := hasSum_smooth_higher_wirtinger hm hper hcd
  have hnn : ∀ n : ℤ, 0 ≤ (2 * Real.pi) * (∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
      ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc0]
    · exact mul_nonneg (mul_nonneg Real.two_pi_pos.le (spectral_prod_nonneg hn)) (sq_nonneg _)
  have hzero_iff :
      (∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
            (∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2)) +
          ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖iteratedDeriv (l + 1) z t + iteratedDeriv (l - 1) z t‖ ^ 2 = 0 ↔
        ∀ n : ℤ, (m : ℤ) < |n| → fourierCoeffOn Real.two_pi_pos z n = 0 := by
    calc _ ↔ HasSum (fun n : ℤ ↦ (2 * Real.pi) *
            (∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
              ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2) 0 :=
          ⟨fun h ↦ by convert hsum; exact h.symm, hsum.unique⟩
      _ ↔ ∀ n : ℤ, (2 * Real.pi) * (∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
            ‖fourierCoeffOn Real.two_pi_pos z n‖ ^ 2 = 0 := by
          rw [hasSum_zero_iff_of_nonneg hnn, funext_iff]; rfl
      _ ↔ ∀ n : ℤ, (m : ℤ) < |n| → fourierCoeffOn Real.two_pi_pos z n = 0 := by
          constructor
          · intro hall n hgt
            have hpos : 0 < (2 * Real.pi) *
                ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
              mul_pos Real.two_pi_pos (spectral_prod_pos hgt)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((mul_eq_zero.mp (hall n)).resolve_left hpos.ne'))
          · intro hvan n
            rcases eq_or_ne n 0 with rfl | hn
            · simp [hc0]
            · rcases le_or_gt |n| (m : ℤ) with hle | hgt
              · rw [spectral_prod_eq_zero_of_le hn hle]; ring
              · simp [hvan n hgt]
  rw [hzero_iff]
  constructor
  · intro hvan
    refine ⟨fourierCoeffOn Real.two_pi_pos z, fun t ↦ ?_⟩
    let g : ℝ → ℂ := fun u ↦ ∑ n ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      fourierCoeffOn Real.two_pi_pos z n * Complex.exp (Complex.I * (n : ℂ) * (u : ℂ))
    have hg_cont : Continuous g := by fun_prop
    have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
      dsimp only [g]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hfc_eq : ∀ k : ℤ, fourierCoeffOn Real.two_pi_pos z k =
        fourierCoeffOn Real.two_pi_pos g k := fun k ↦ by
      rw [show g = fun u : ℝ ↦ ∑ n ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
          fourierCoeffOn Real.two_pi_pos z n * Complex.exp (Complex.I * (n : ℂ) * (u : ℂ)) from rfl,
        fourierCoeffOn_finset_sum_exp, Finset.sum_ite_eq']
      by_cases hk : k ∈ (Finset.Icc (-(m : ℤ)) m).erase 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        simp only [Finset.mem_erase, Finset.mem_Icc, not_and_or, not_ne_iff, not_le] at hk
        rcases hk with rfl | hlt | hgt
        · exact hc0
        · exact hvan k (by rw [abs_of_neg (by omega)]; omega)
        · exact hvan k (by rw [abs_of_pos (by omega)]; omega)
    exact eq_of_periodic_of_eqOn_Icc Real.two_pi_pos hper hg_per
      (TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos hcd.continuous.continuousOn
        hg_cont.continuousOn hfc_eq) t
  · rintro ⟨a, ha⟩ n hgt
    rw [show z = fun t : ℝ ↦ ∑ k ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
        a k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) from funext ha,
      fourierCoeffOn_finset_sum_exp, Finset.sum_ite_eq']
    have hnot : n ∉ (Finset.Icc (-(m : ℤ)) m).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc, not_and]
      intro _ h1 h2; have : |n| ≤ (m : ℤ) := abs_le.mpr ⟨h1, h2⟩; omega
    simp [hnot]

end HigherWirtinger

/-! ### Section 3: Geometric Curve Carriers and Area Identity -/

section CurveGeometry

/-- Bounded interior domain `filledHull (z '' [0, L]) \ (z '' [0, L])` enclosed by a closed
plane curve `z` on `[0, L]`. -/
noncomputable def enclosedDomain (z : ℝ → ℂ) (L : ℝ) : Set ℂ :=
  TauCeti.filledHull (z '' Set.Icc 0 L) \ (z '' Set.Icc 0 L)

/-- Definitional unfolding of `PlaneCurve.enclosedDomain`. -/
theorem enclosedDomain_def (z : ℝ → ℂ) (L : ℝ) :
    enclosedDomain z L = TauCeti.filledHull (z '' Set.Icc 0 L) \ (z '' Set.Icc 0 L) := rfl

@[simp, grind =]
theorem mem_enclosedDomain_iff (z : ℝ → ℂ) (L : ℝ) (w : ℂ) :
    w ∈ enclosedDomain z L ↔
      w ∈ TauCeti.filledHull (z '' Set.Icc 0 L) ∧ w ∉ z '' Set.Icc 0 L := Iff.rfl

/-- Lebesgue area of the domain `enclosedDomain z L` enclosed by `z` on `[0, L]`. -/
noncomputable def enclosedArea (z : ℝ → ℂ) (L : ℝ) : ℝ :=
  MeasureTheory.volume.real (enclosedDomain z L)

/-- Definitional unfolding of `PlaneCurve.enclosedArea`. -/
theorem enclosedArea_def (z : ℝ → ℂ) (L : ℝ) :
    enclosedArea z L = MeasureTheory.volume.real (enclosedDomain z L) := rfl

/-- Nonnegativity of `PlaneCurve.enclosedArea`. -/
theorem enclosedArea_nonneg (z : ℝ → ℂ) (L : ℝ) : 0 ≤ enclosedArea z L :=
  MeasureTheory.measureReal_nonneg

/-- Outward-pointing unit normal `-i z'(s)` along a counter-clockwise unit-speed plane curve. -/
noncomputable def outwardUnitNormal (z : ℝ → ℂ) (s : ℝ) : ℂ := -Complex.I * deriv z s

/-- Definitional unfolding of `PlaneCurve.outwardUnitNormal`. -/
theorem outwardUnitNormal_def (z : ℝ → ℂ) :
    outwardUnitNormal z = fun s : ℝ ↦ -Complex.I * deriv z s := rfl

@[simp, grind =]
theorem outwardUnitNormal_apply (z : ℝ → ℂ) (s : ℝ) :
    outwardUnitNormal z s = -Complex.I * deriv z s := rfl

/-- The outward normal has the same norm as the velocity vector `deriv z s`. -/
theorem norm_outwardUnitNormal (z : ℝ → ℂ) (s : ℝ) :
    ‖outwardUnitNormal z s‖ = ‖deriv z s‖ := by
  simp [outwardUnitNormal_apply]

/-- Curvature vector `z''(s)` of an arclength-parametrized plane curve. -/
noncomputable def curvatureVec (z : ℝ → ℂ) (s : ℝ) : ℂ := iteratedDeriv 2 z s

/-- Definitional unfolding of `PlaneCurve.curvatureVec`. -/
theorem curvatureVec_def (z : ℝ → ℂ) : curvatureVec z = fun s : ℝ ↦ iteratedDeriv 2 z s := rfl

@[simp, grind =]
theorem curvatureVec_apply (z : ℝ → ℂ) (s : ℝ) : curvatureVec z s = iteratedDeriv 2 z s := rfl

/-- For a simple closed `C¹` counter-clockwise curve of period `L > 0`, the enclosed Lebesgue area
equals the Green signed area `TauCeti.signedArea z 0 L`. -/
theorem enclosedArea_eq_signedArea {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hper : Function.Periodic z L) (hcd : ContDiff ℝ 1 z) (hinj : Set.InjOn z (Set.Ico 0 L))
    (hccw : TauCeti.Contour.jordanSign z 0 L = 1) :
    enclosedArea z L = TauCeti.signedArea z 0 L := by
  have hAC : AbsolutelyContinuousOnInterval z 0 L := hcd.contDiffOn.absolutelyContinuousOnInterval
  have hclosed : z 0 = z L := by simpa using (hper 0).symm
  have h := hAC.signedArea_eq_jordanSign_mul_volume_real hL hclosed hinj
  rw [hccw, Int.cast_one, one_mul, Set.uIcc_of_le hL.le] at h
  rw [enclosedArea_def, enclosedDomain_def]
  exact h.symm

end CurveGeometry

/-! ### Section 4: Smooth Higher-Order Isoperimetric Inequality (Theorem `\label{smooth thm}`) -/

section HigherIsoperimetric

private lemma iteratedDeriv_comp_mul_left {m : ℕ} {z : ℝ → ℂ} (hcd : ContDiff ℝ m z)
    (α : ℝ) {j : ℕ} (hj : j ≤ m) (t : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ z (α * u)) t = (α : ℂ) ^ j * iteratedDeriv j z (α * t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j (fun u : ℝ ↦ z (α * u)) =
        fun u : ℝ ↦ (α : ℂ) ^ j * iteratedDeriv j z (α * u) := funext fun u ↦ ih (by omega) u
    have hdz : HasDerivAt (iteratedDeriv j z) (iteratedDeriv (j + 1) z (α * t)) (α * t) := by
      simpa only [iteratedDeriv_succ] using
        (hcd.differentiable_iteratedDeriv j (by exact_mod_cast hj) (α * t)).hasDerivAt
    have hmul : HasDerivAt (fun u : ℝ ↦ α * u) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hcomp : HasDerivAt (fun u : ℝ ↦ (α : ℂ) ^ j * iteratedDeriv j z (α * u))
        ((α : ℂ) ^ j * (α • iteratedDeriv (j + 1) z (α * t))) t :=
      (hdz.scomp t hmul).const_mul ((α : ℂ) ^ j)
    rw [iteratedDeriv_succ, hfun, hcomp.deriv, real_smul, pow_succ]; ring

private lemma iteratedDeriv_add_const_mul_iteratedDeriv_two {m : ℕ} {z : ℝ → ℂ}
    (hcd : ContDiff ℝ m z) (c : ℂ) {k : ℕ} (hk : k + 2 ≤ m) (s : ℝ) :
    iteratedDeriv k (fun u ↦ z u + c * iteratedDeriv 2 z u) s =
      iteratedDeriv k z s + c * iteratedDeriv (k + 2) z s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun u ↦ z u + c * iteratedDeriv 2 z u) =
        fun u ↦ iteratedDeriv k z u + c * iteratedDeriv (k + 2) z u :=
      funext fun u ↦ ih (by omega) u
    have hd1 : HasDerivAt (iteratedDeriv k z) (iteratedDeriv (k + 1) z s) s := by
      simpa only [iteratedDeriv_succ] using
        (hcd.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k + 1 ≤ m)) s).hasDerivAt
    have hd2 : HasDerivAt (iteratedDeriv (k + 2) z) (iteratedDeriv (k + 3) z s) s := by
      simpa only [iteratedDeriv_succ] using
        (hcd.differentiable_iteratedDeriv (k + 2)
          (by exact_mod_cast (by omega : k + 3 ≤ m)) s).hasDerivAt
    have hd : HasDerivAt (fun u ↦ iteratedDeriv k z u + c * iteratedDeriv (k + 2) z u)
        (iteratedDeriv (k + 1) z s + c * iteratedDeriv (k + 3) z s) s :=
      hd1.add (hd2.const_mul c)
    rw [iteratedDeriv_succ, hfun, hd.deriv]

private lemma rescale_periodic {L : ℝ} {z : ℝ → ℂ} (hper : Function.Periodic z L) :
    Function.Periodic (fun t : ℝ ↦ z ((L / (2 * Real.pi)) * t)) (2 * Real.pi) := fun t ↦ by
  dsimp only; rw [mul_add, div_mul_cancel₀ L Real.two_pi_pos.ne', hper]

private lemma rescale_mean_zero {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hmean : ∫ s in (0 : ℝ)..L, z s = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), z ((L / (2 * Real.pi)) * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := z) (c := L / (2 * Real.pi))
      (div_pos hL Real.two_pi_pos).ne',
    mul_zero, div_mul_cancel₀ L Real.two_pi_pos.ne', hmean, smul_zero]

private lemma signedArea_rescale {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ} (hcd : ContDiff ℝ 1 z) :
    TauCeti.signedArea (fun t : ℝ ↦ z ((L / (2 * Real.pi)) * t)) 0 (2 * Real.pi) =
      TauCeti.signedArea z 0 L := by
  set α : ℝ := L / (2 * Real.pi)
  have hα : 0 < α := div_pos hL Real.two_pi_pos
  have hdw : ∀ t : ℝ, deriv (fun u : ℝ ↦ z (α * u)) t = (α : ℂ) * deriv z (α * t) := fun t ↦ by
    simpa only [iteratedDeriv_one, pow_one] using
      iteratedDeriv_comp_mul_left hcd α (j := 1) le_rfl t
  rw [TauCeti.signedArea_def, TauCeti.signedArea_def]; congr 1
  have hcongr : ∀ t : ℝ, (z (α * t)).re * (deriv (fun u ↦ z (α * u)) t).im -
        (z (α * t)).im * (deriv (fun u ↦ z (α * u)) t).re =
      α * ((z (α * t)).re * (deriv z (α * t)).im - (z (α * t)).im * (deriv z (α * t)).re) :=
    fun t ↦ by
      rw [hdw t, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (f := fun s ↦ (z s).re * (deriv z s).im - (z s).im * (deriv z s).re) (c := α) hα.ne',
    mul_zero, show α * (2 * Real.pi) = L by dsimp [α]; field_simp [Real.pi_ne_zero],
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

private lemma smooth_higher_isoperimetric_eq_wirtinger {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L)
    {z : ℝ → ℂ} (hper : Function.Periodic z L) (hcd : ContDiff ℝ m z)
    (hunit : ∀ s, ‖deriv z s‖ = 1) (hinj : Set.InjOn z (Set.Ico 0 L))
    (hccw : TauCeti.Contour.jordanSign z 0 L = 1) :
    let w : ℝ → ℂ := fun t ↦ z ((L / (2 * Real.pi)) * t)
    (∏ j ∈ Finset.Icc 2 m, (1 - (j : ℝ) ^ 2)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv w t‖ ^ 2 - ‖w t‖ ^ 2)) +
      ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖iteratedDeriv (l + 1) w t + iteratedDeriv (l - 1) w t‖ ^ 2 =
    (∑ l ∈ Finset.Icc 1 (m - 1),
        smoothCoeffS m l * (L / (2 * Real.pi)) ^ ((2 * (l : ℤ) - 3) : ℤ) *
          ∫ s in (0 : ℝ)..L,
            ‖iteratedDeriv (l - 1)
              (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) s‖ ^ 2) -
      ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
        ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) -
          (2 * Real.pi / L) *
            ∫ s in (0 : ℝ)..L,
              ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2) := by
  intro w
  set α : ℝ := L / (2 * Real.pi)
  have hα : 0 < α := div_pos hL Real.two_pi_pos
  have hcd1 : ContDiff ℝ 1 z := hcd.of_le (by exact_mod_cast hm)
  have hdw : ∀ t : ℝ, deriv w t = (α : ℂ) * deriv z (α * t) := fun t ↦ by
    simpa only [iteratedDeriv_one, pow_one] using
      iteratedDeriv_comp_mul_left hcd α (j := 1) hm t
  have hnw : ∀ t : ℝ, ‖deriv w t‖ = α := fun t ↦ by
    rw [hdw t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, hunit, mul_one]
  have hw_cont : Continuous w := hcd.continuous.comp (continuous_const.mul continuous_id)
  have hdw_cont : Continuous (deriv w) := by
    have hdz_cont : Continuous (deriv z) := by
      simpa only [iteratedDeriv_one] using hcd1.continuous_iteratedDeriv 1 le_rfl
    rw [show deriv w = fun t ↦ (α : ℂ) * deriv z (α * t) from funext hdw]; fun_prop
  have hpt : ∀ t : ℝ, ‖deriv w t‖ ^ 2 - ‖w t‖ ^ 2 =
      2 * ‖deriv w t‖ ^ 2 - 2 * ((w t).re * (deriv w t).im - (w t).im * (deriv w t).re) -
        ‖w t + Complex.I * deriv w t‖ ^ 2 := fun t ↦ by
    have hre : (w t + Complex.I * deriv w t).re = (w t).re - (deriv w t).im := by
      simp [sub_eq_add_neg]
    have him : (w t + Complex.I * deriv w t).im = (w t).im + (deriv w t).re := by simp
    simp only [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hint_dw : ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * ‖deriv w t‖ ^ 2) = L ^ 2 / Real.pi := by
    simp_rw [hnw]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [α]; field_simp [Real.pi_ne_zero]
  have hint_area : ∫ t in (0 : ℝ)..(2 * Real.pi),
      2 * ((w t).re * (deriv w t).im - (w t).im * (deriv w t).re) = 4 * enclosedArea z L := by
    rw [intervalIntegral.integral_const_mul, enclosedArea_eq_signedArea hL hper hcd1 hinj hccw,
      ← signedArea_rescale hL hcd1, TauCeti.signedArea_def]; ring
  have hint_n : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖w t + Complex.I * deriv w t‖ ^ 2 =
      (2 * Real.pi / L) * ∫ s in (0 : ℝ)..L,
        ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2 := by
    have hcongr : ∀ t : ℝ, ‖w t + Complex.I * deriv w t‖ ^ 2 =
        ‖z (α * t) - (α : ℂ) * outwardUnitNormal z (α * t)‖ ^ 2 := fun t ↦ by
      rw [hdw t, outwardUnitNormal_apply]; congr 2; dsimp [w]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_mul_left
        (f := fun s ↦ ‖z s - (α : ℂ) * outwardUnitNormal z s‖ ^ 2) (c := α) hα.ne',
      mul_zero, show α * (2 * Real.pi) = L by dsimp [α]; field_simp [Real.pi_ne_zero], smul_eq_mul]
    congr 1; dsimp [α]; field_simp [hL.ne', Real.pi_ne_zero]
  have hbase_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv w t‖ ^ 2 - ‖w t‖ ^ 2) =
      (1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) -
        (2 * Real.pi / L) * ∫ s in (0 : ℝ)..L,
          ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2 := by
    have hi1 : IntervalIntegrable (fun t ↦ 2 * ‖deriv w t‖ ^ 2) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ 2 * ((w t).re * (deriv w t).im -
        (w t).im * (deriv w t).re)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t ↦ ‖w t + Complex.I * deriv w t‖ ^ 2) volume 0
        (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv w t‖ ^ 2 - ‖w t‖ ^ 2)
        = ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * ‖deriv w t‖ ^ 2 - 2 * ((w t).re * (deriv w t).im -
            (w t).im * (deriv w t).re) - ‖w t + Complex.I * deriv w t‖ ^ 2) :=
          intervalIntegral.integral_congr fun t _ ↦ hpt t
      _ = (∫ t in (0 : ℝ)..(2 * Real.pi), 2 * ‖deriv w t‖ ^ 2) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), 2 * ((w t).re * (deriv w t).im -
              (w t).im * (deriv w t).re)) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), ‖w t + Complex.I * deriv w t‖ ^ 2) := by
          rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3,
            intervalIntegral.integral_sub hi1 hi2]
      _ = L ^ 2 / Real.pi - 4 * enclosedArea z L -
            (2 * Real.pi / L) * ∫ s in (0 : ℝ)..L,
              ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2 := by
          rw [hint_dw, hint_area, hint_n]
      _ = _ := by field_simp [Real.pi_ne_zero]
  have hsum_eq : ∑ l ∈ Finset.Icc 1 (m - 1), smoothCoeffS m l *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖iteratedDeriv (l + 1) w t + iteratedDeriv (l - 1) w t‖ ^ 2 =
      ∑ l ∈ Finset.Icc 1 (m - 1),
        smoothCoeffS m l * α ^ ((2 * (l : ℤ) - 3) : ℤ) *
          ∫ s in (0 : ℝ)..L,
            ‖iteratedDeriv (l - 1)
              (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) s‖ ^ 2 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Icc] at hl
    have hpt_l : ∀ t : ℝ, ‖iteratedDeriv (l + 1) w t + iteratedDeriv (l - 1) w t‖ ^ 2 =
        α ^ (2 * (l - 1)) * ‖iteratedDeriv (l - 1)
          (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) (α * t)‖ ^ 2 := by
      intro t
      have h1 := iteratedDeriv_comp_mul_left hcd α (j := l + 1) (by omega) t
      have h2 := iteratedDeriv_comp_mul_left hcd α (j := l - 1) (by omega) t
      have hlin := iteratedDeriv_add_const_mul_iteratedDeriv_two hcd
        ((L / (2 * Real.pi)) ^ 2 : ℂ) (k := l - 1) (by omega) (α * t)
      have hcurv : (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) =
          fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * iteratedDeriv 2 z u := rfl
      rw [hcurv, hlin, show l - 1 + 2 = l + 1 by omega]
      have hcomb : iteratedDeriv (l + 1) w t + iteratedDeriv (l - 1) w t =
          (α : ℂ) ^ (l - 1) * (iteratedDeriv (l - 1) z (α * t) +
            ((L / (2 * Real.pi)) ^ 2 : ℂ) * iteratedDeriv (l + 1) z (α * t)) := by
        rw [h1, h2, show l + 1 = (l - 1) + 2 by omega, pow_add,
          show ((L / (2 * Real.pi)) ^ 2 : ℂ) = (α : ℂ) ^ 2 by dsimp [α]; push_cast; rfl]; ring
      rw [hcomb, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le, mul_pow,
        ← pow_mul, mul_comm (l - 1) 2]
    simp_rw [hpt_l]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left
        (f := fun s ↦ ‖iteratedDeriv (l - 1)
          (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) s‖ ^ 2) (c := α) hα.ne',
      mul_zero, show α * (2 * Real.pi) = L by dsimp [α]; field_simp [Real.pi_ne_zero], smul_eq_mul]
    have hpow : α ^ (2 * (l - 1)) * α⁻¹ = α ^ ((2 * (l : ℤ) - 3) : ℤ) := by
      rw [show (2 * (l : ℤ) - 3 : ℤ) = ((2 * (l - 1) : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ hα.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (smoothCoeffS m l), hpow]
  rw [prod_one_sub_sq_eq hm, hbase_eq, hsum_eq]; ring

/-- Smooth higher-order isoperimetric inequality (with dimensional scaling exponent `2l - 3`):
for `1 ≤ m` and a simple closed `C^m` counter-clockwise
unit-speed curve `z` of length `L > 0` and centroid `0`,
$$0 \le \sum_{l=1}^{m-1} s_{m,l} \left(\frac{L}{2\pi}\right)^{2l-3}
  \int_0^L \left|\left(\frac{d}{ds}\right)^{l-1}\left(z + \left(\frac{L}{2\pi}\right)^2
  \boldsymbol{\kappa}\right)\right|^2 ds - \frac{(-1)^m}{2}(m-1)!(m+1)!
  \left(\frac{1}{\pi}(L^2 - 4\pi F) - \frac{2\pi}{L}\int_0^L
  \left|z - \frac{L}{2\pi}\boldsymbol{n}\right|^2 ds\right).$$ -/
theorem smooth_higher_isoperimetric {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hper : Function.Periodic z L) (hcd : ContDiff ℝ m z) (hunit : ∀ s, ‖deriv z s‖ = 1)
    (hinj : Set.InjOn z (Set.Ico 0 L)) (hccw : TauCeti.Contour.jordanSign z 0 L = 1)
    (hmean : ∫ s in (0 : ℝ)..L, z s = 0) :
    0 ≤ (∑ l ∈ Finset.Icc 1 (m - 1),
          smoothCoeffS m l * (L / (2 * Real.pi)) ^ ((2 * (l : ℤ) - 3) : ℤ) *
            ∫ s in (0 : ℝ)..L,
              ‖iteratedDeriv (l - 1)
                (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) s‖ ^ 2) -
        ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
          ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) -
            (2 * Real.pi / L) *
              ∫ s in (0 : ℝ)..L,
                ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2) := by
  rw [← smooth_higher_isoperimetric_eq_wirtinger hm hL hper hcd hunit hinj hccw]
  exact smooth_higher_wirtinger hm (rescale_periodic hper)
    (hcd.comp (contDiff_const.mul contDiff_id)) (rescale_mean_zero hL hmean)

private lemma hasDerivAt_finset_sum_exp (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ n ∈ s, c n * Complex.exp (Complex.I * (n : ℂ) * u))
      (∑ n ∈ s, (Complex.I * (n : ℂ) * c n) * Complex.exp (Complex.I * (n : ℂ) * t)) t := by
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (n : ℂ) * (u : ℂ)) (Complex.I * (n : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (n : ℂ))
  exact ((h1.cexp).const_mul (c n)).congr_deriv (by ring)

private lemma trig_poly_single_mode_of_const_speed {m : ℕ} {α : ℝ} (hα : 0 < α) {w : ℝ → ℂ}
    (c : ℤ → ℂ)
    (hc : ∀ t : ℝ, w t = ∑ n ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      c n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
    (hdw_norm : ∀ t : ℝ, ‖deriv w t‖ = α) :
    ∃ n₀ ∈ (Finset.Icc (-(m : ℤ)) m).erase 0, c n₀ ≠ 0 ∧
      ∀ t : ℝ, w t = c n₀ * Complex.exp (Complex.I * (n₀ : ℂ) * (t : ℂ)) := by
  set S : Finset ℤ := (Finset.Icc (-(m : ℤ)) m).erase 0
  let a : ℤ → ℂ := fun n ↦ Complex.I * (n : ℂ) * c n
  have hdw_eq : ∀ t : ℝ,
      deriv w t = ∑ n ∈ S, a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [show w = fun u : ℝ ↦ ∑ n ∈ S, c n * Complex.exp (Complex.I * (n : ℂ) * (u : ℂ)) from
      funext hc]
    exact (hasDerivAt_finset_sum_exp S c t).deriv
  have hconst_eq : (fun _ : ℝ ↦ ((α ^ 2 : ℝ) : ℂ)) = fun t : ℝ ↦ ∑ pq ∈ S ×ˢ S,
      (a pq.1 * star (a pq.2)) * Complex.exp (Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ) * (t : ℂ)) := by
    ext t
    have h1 : ((α ^ 2 : ℝ) : ℂ) = deriv w t * star (deriv w t) := by
      rw [Complex.star_def, Complex.mul_conj', hdw_norm t, Complex.ofReal_pow]
    rw [h1, hdw_eq t, star_sum, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hstar_exp : star (Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))) =
        Complex.exp (-(Complex.I * (q : ℂ) * (t : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    rw [star_mul, hstar_exp]
    calc a p * Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) *
          (Complex.exp (-(Complex.I * (q : ℂ) * (t : ℂ))) * star (a q))
        = (a p * star (a q)) * (Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * (q : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hautocorr : ∀ n : ℤ, n ≠ 0 → ∑ p ∈ S,
      (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) = 0 := by
    intro n hn
    have hfc : fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ ((α ^ 2 : ℝ) : ℂ)) n = 0 := by
      simpa only [Pi.single_apply, hn, ↓reduceIte, zero_mul, add_zero] using
        TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos ((α ^ 2 : ℝ) : ℂ) 0 0 n
    rw [hconst_eq, fourierCoeffOn_finset_sum_exp (S ×ˢ S) (fun pq ↦ a pq.1 * star (a pq.2))
      (fun pq ↦ pq.1 - pq.2) n, Finset.sum_product] at hfc
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hfc
    have hmem : p - n ∈ S ↔ p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) := by
      simp only [S, Finset.mem_erase, Finset.mem_Icc, abs_le]
    have hcongr : ∀ q ∈ S, (if p - q = n then a p * star (a q) else 0) =
        if q = p - n then a p * star (a q) else 0 := fun q _ ↦
      if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    exact if_congr hmem.symm rfl rfl
  have hsub := DiscreteFourier.autocorrelation_eq_zero_at_most_one_nonzero m a hautocorr
  have hexists : ∃ n₀ ∈ S, a n₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : deriv w 0 = 0 := by
      rw [hdw_eq 0]; exact Finset.sum_eq_zero fun n hn ↦ by simp [hnone n hn]
    have := hdw_norm 0; rw [h0, norm_zero] at this; linarith
  obtain ⟨n₀, hn₀S, ha_n₀⟩ := hexists
  have hn₀_mem : n₀ ∈ {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ a p ≠ 0} := by
    simp only [S, Finset.mem_erase, Finset.mem_Icc] at hn₀S
    exact ⟨hn₀S.1, abs_le.mpr hn₀S.2, ha_n₀⟩
  have hc_other : ∀ p ∈ S, p ≠ n₀ → c p = 0 := by
    intro p hpS hne; by_contra hcp
    simp only [S, Finset.mem_erase, Finset.mem_Icc] at hpS
    have hap : a p ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hpS.1)) hcp
    exact hne (hsub ⟨hpS.1, abs_le.mpr hpS.2, hap⟩ hn₀_mem)
  refine ⟨n₀, hn₀S, fun h0 ↦ ha_n₀ (by simp [a, h0]), fun t ↦ ?_⟩
  rw [hc t, Finset.sum_eq_single n₀ (fun p hp hne ↦ by simp [hc_other p hp hne])
    (fun h ↦ absurd hn₀S h)]

/-- Equality characterization for `smooth_higher_isoperimetric`: equality holds if and only if
`z` is a counter-clockwise circle `z(s) = b * exp (2π i s / L)` centered at the origin. -/
theorem smooth_higher_isoperimetric_eq_iff {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hper : Function.Periodic z L) (hcd : ContDiff ℝ m z) (hunit : ∀ s, ‖deriv z s‖ = 1)
    (hinj : Set.InjOn z (Set.Ico 0 L)) (hccw : TauCeti.Contour.jordanSign z 0 L = 1)
    (hmean : ∫ s in (0 : ℝ)..L, z s = 0) :
    (∑ l ∈ Finset.Icc 1 (m - 1),
          smoothCoeffS m l * (L / (2 * Real.pi)) ^ ((2 * (l : ℤ) - 3) : ℤ) *
            ∫ s in (0 : ℝ)..L,
              ‖iteratedDeriv (l - 1)
                (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z u) s‖ ^ 2) -
        ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
          ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) -
            (2 * Real.pi / L) *
              ∫ s in (0 : ℝ)..L,
                ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2) = 0 ↔
      ∃ b : ℂ, ∀ s : ℝ, z s = b * Complex.exp (2 * Real.pi * Complex.I * s / L) := by
  set α : ℝ := L / (2 * Real.pi)
  have hα : 0 < α := div_pos hL Real.two_pi_pos
  set w : ℝ → ℂ := fun t ↦ z (α * t)
  rw [← smooth_higher_isoperimetric_eq_wirtinger hm hL hper hcd hunit hinj hccw,
    smooth_higher_wirtinger_eq_iff hm (rescale_periodic hper)
      (hcd.comp (contDiff_const.mul contDiff_id)) (rescale_mean_zero hL hmean)]
  constructor
  · rintro ⟨c, hc⟩
    change ∀ t : ℝ, w t = _ at hc
    have hdw_norm : ∀ t : ℝ, ‖deriv w t‖ = α := fun t ↦ by
      have hd1 : deriv w t = (α : ℂ) * deriv z (α * t) := by
        simpa only [iteratedDeriv_one, pow_one] using
          iteratedDeriv_comp_mul_left hcd α (j := 1) hm t
      rw [hd1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, hunit, mul_one]
    obtain ⟨n₀, hn₀S, hc_n₀_ne, hw_single⟩ :=
      trig_poly_single_mode_of_const_speed hα c hc hdw_norm
    have hn₀_ne : n₀ ≠ 0 := (Finset.mem_erase.mp hn₀S).1
    have hnat_one : n₀.natAbs = 1 := by
      have hpos : 1 ≤ n₀.natAbs := Int.natAbs_pos.mpr hn₀_ne
      by_contra hne1; have hge2 : 2 ≤ n₀.natAbs := by omega
      set s₁ : ℝ := L / (n₀.natAbs : ℝ)
      have hs₁_pos : 0 < s₁ := div_pos hL (Nat.cast_pos.mpr (by omega))
      have hs₁_lt : s₁ < L := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
        have h2 : (2 : ℝ) ≤ (n₀.natAbs : ℝ) := by exact_mod_cast hge2
        nlinarith
      have hz_eq : z s₁ = z 0 := by
        have hws : z s₁ = w (s₁ / α) := by dsimp [w]; rw [mul_div_cancel₀ _ hα.ne']
        have hw0 : z 0 = w 0 := by dsimp [w]; rw [mul_zero]
        rw [hws, hw0, hw_single, hw_single, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one]
        have hs_div : s₁ / α = 2 * Real.pi / (n₀.natAbs : ℝ) := by
          dsimp [s₁, α]; field_simp [hL.ne', Real.pi_ne_zero]
        have hna : (n₀.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rcases lt_or_gt_of_ne hn₀_ne with hlt | hgt
        · have hsign : (n₀ : ℂ) = -(n₀.natAbs : ℂ) := by
            have h1 : (n₀.natAbs : ℤ) = -n₀ := Int.ofNat_natAbs_of_nonpos hlt.le
            exact_mod_cast (by omega : n₀ = -(n₀.natAbs : ℤ))
          have harg : Complex.I * (n₀ : ℂ) * ((s₁ / α : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) := by
            rw [hs_div, hsign]; push_cast; field_simp [hna]
          rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
        · have hsign : (n₀ : ℂ) = (n₀.natAbs : ℂ) := by
            rw [← Int.cast_natCast n₀.natAbs, Int.natAbs_of_nonneg hgt.le]
          have harg : Complex.I * (n₀ : ℂ) * ((s₁ / α : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
            rw [hs_div, hsign]; push_cast; field_simp [hna]
          rw [harg, Complex.exp_two_pi_mul_I, mul_one]
      linarith [hinj ⟨le_rfl, hL⟩ ⟨hs₁_pos.le, hs₁_lt⟩ hz_eq.symm]
    have hn₀_one : n₀ = 1 := by
      rcases Int.natAbs_eq_iff.mp hnat_one with h1 | hm1
      · exact h1
      · exfalso
        have hA_nonneg : 0 ≤ TauCeti.signedArea w 0 (2 * Real.pi) := by
          rw [signedArea_rescale hL (hcd.of_le (by exact_mod_cast hm)),
            ← enclosedArea_eq_signedArea hL hper (hcd.of_le (by exact_mod_cast hm)) hinj hccw]
          exact enclosedArea_nonneg z L
        have hwm1 : ∀ t : ℝ, w t = c n₀ * Complex.exp (-Complex.I * (t : ℂ)) := fun t ↦ by
          rw [hw_single t, hm1]; congr 2; push_cast; ring
        have hdwm1 : ∀ t : ℝ, deriv w t = -Complex.I * w t := fun t ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
          rw [show w = fun u : ℝ ↦ c n₀ * Complex.exp (-Complex.I * (u : ℂ)) from funext hwm1,
            ((h1.cexp).const_mul (c n₀)).deriv]; ring
        have hA_val : TauCeti.signedArea w 0 (2 * Real.pi) = -Real.pi * ‖c n₀‖ ^ 2 := by
          rw [TauCeti.signedArea_def]
          have hpt : ∀ t : ℝ, (w t).re * (deriv w t).im - (w t).im * (deriv w t).re =
              -‖c n₀‖ ^ 2 := fun t ↦ by
            rw [hdwm1 t, show (-Complex.I * w t).re = (w t).im by simp,
              show (-Complex.I * w t).im = -(w t).re by simp]
            have hnw : ‖w t‖ ^ 2 = ‖c n₀‖ ^ 2 := by
              rw [hwm1 t, norm_mul,
                show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [← hnw, Complex.sq_norm, Complex.normSq_apply]; ring
          simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
        have hpos : 0 < Real.pi * ‖c n₀‖ ^ 2 :=
          mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hc_n₀_ne) 2)
        linarith
    refine ⟨c 1, fun s ↦ ?_⟩
    have hzs : z s = w (s / α) := by dsimp [w]; rw [mul_div_cancel₀ _ hα.ne']
    rw [hzs, hw_single, hn₀_one, Int.cast_one, mul_one]
    congr 2; dsimp [α]; push_cast; field_simp [hL.ne', Real.pi_ne_zero]
  · rintro ⟨b, hb⟩
    refine ⟨fun n ↦ if n = 1 then b else 0, fun t ↦ ?_⟩
    have h1 : (1 : ℤ) ∈ (Finset.Icc (-(m : ℤ)) m).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (1 : ℤ) (fun n _ hne ↦ by simp [hne]) (fun h ↦ absurd h1 h)]
    simp only [↓reduceIte, Int.cast_one, mul_one]
    rw [hb (L / (2 * Real.pi) * t)]
    congr 2; push_cast; field_simp [hL.ne', Real.pi_ne_zero]

/-- Chakerian's sharpened isoperimetric inequality (`m = 1` specialization of
`smooth_higher_isoperimetric`):
$$\frac{2\pi^2}{L}\int_0^L \left|z(s) - \frac{L}{2\pi}\boldsymbol{n}(s)\right|^2 ds
  \le L^2 - 4\pi F.$$ -/
theorem chakerian_isoperimetric {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hper : Function.Periodic z L) (hcd : ContDiff ℝ 1 z) (hunit : ∀ s, ‖deriv z s‖ = 1)
    (hinj : Set.InjOn z (Set.Ico 0 L)) (hccw : TauCeti.Contour.jordanSign z 0 L = 1)
    (hmean : ∫ s in (0 : ℝ)..L, z s = 0) :
    (2 * Real.pi ^ 2 / L) *
        ∫ s in (0 : ℝ)..L, ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2 ≤
      L ^ 2 - 4 * Real.pi * enclosedArea z L := by
  have h := smooth_higher_isoperimetric (m := 1) le_rfl hL hper hcd hunit hinj hccw hmean
  have hfac : ((-1 : ℝ) ^ (1 : ℕ) / 2) * (Nat.factorial (1 - 1) : ℝ) *
      (Nat.factorial (1 + 1) : ℝ) = -1 := by norm_num [Nat.factorial]
  rw [show Finset.Icc 1 (1 - 1) = ∅ by decide, Finset.sum_empty, zero_sub, hfac] at h
  have h1 : (2 * Real.pi / L) * ∫ s in (0 : ℝ)..L,
        ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2 ≤
      (1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) := by linarith
  calc (2 * Real.pi ^ 2 / L) * ∫ s in (0 : ℝ)..L,
          ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2
      = Real.pi * ((2 * Real.pi / L) * ∫ s in (0 : ℝ)..L,
          ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2) := by ring
    _ ≤ Real.pi * ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L)) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    _ = L ^ 2 - 4 * Real.pi * enclosedArea z L := by field_simp [Real.pi_ne_zero]

/-- Kwong--Lee second-order isoperimetric upper bound (`m = 2` specialization of
`smooth_higher_isoperimetric`):
$$\frac{L}{2\pi^2}(L^2 - 4\pi F) \le
  \int_0^L \left|z(s) - \frac{L}{2\pi}\boldsymbol{n}(s)\right|^2 ds +
  \frac{1}{3}\int_0^L \left|z(s) + \left(\frac{L}{2\pi}\right)^2\boldsymbol{\kappa}(s)\right|^2
  ds.$$ -/
theorem kwong_lee_isoperimetric {L : ℝ} (hL : 0 < L) {z : ℝ → ℂ}
    (hper : Function.Periodic z L) (hcd : ContDiff ℝ 2 z) (hunit : ∀ s, ‖deriv z s‖ = 1)
    (hinj : Set.InjOn z (Set.Ico 0 L)) (hccw : TauCeti.Contour.jordanSign z 0 L = 1)
    (hmean : ∫ s in (0 : ℝ)..L, z s = 0) :
    (L / (2 * Real.pi ^ 2)) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) ≤
      (∫ s in (0 : ℝ)..L,
          ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2) +
        (1 / 3 : ℝ) * ∫ s in (0 : ℝ)..L,
          ‖z s + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z s‖ ^ 2 := by
  have h := smooth_higher_isoperimetric (m := 2) (by decide) hL hper hcd hunit hinj hccw hmean
  rw [show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton, smoothCoeffS_two_one,
    one_mul] at h
  simp only [Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, show (2 * (1 : ℤ) - 3 : ℤ) = -1 by
    decide, zpow_neg_one, inv_div] at h
  have hfac : ((-1 : ℝ) ^ (2 : ℕ) / 2) * (Nat.factorial (2 - 1) : ℝ) *
      (Nat.factorial (2 + 1) : ℝ) = 3 := by norm_num [Nat.factorial]
  rw [hfac] at h
  set I₁ : ℝ := ∫ s in (0 : ℝ)..L,
    ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * outwardUnitNormal z s‖ ^ 2
  set I₂ : ℝ := ∫ s in (0 : ℝ)..L,
    ‖z s + ((L / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec z s‖ ^ 2
  have hscaled := mul_nonneg (div_pos hL (by positivity : (0 : ℝ) < 6 * Real.pi)).le h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hLne : L ≠ 0 := hL.ne'
  have hlhs : L / (6 * Real.pi) *
      ((2 * Real.pi / L) * I₂ - 3 * ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) -
        (2 * Real.pi / L) * I₁)) =
      I₁ + (1 / 3 : ℝ) * I₂ - (L / (2 * Real.pi ^ 2)) * (L ^ 2 - 4 * Real.pi * enclosedArea z L) :=
    by field_simp [hpi, hLne]; ring
  linarith

end HigherIsoperimetric

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Counter-clockwise unit-speed circle of radius `2` (length `L = 4π ≠ 2π`) centered at `0`. -/
noncomputable def witnessCircle (s : ℝ) : ℂ := 2 * Complex.exp (Complex.I * s / 2)

/-- Definitional unfolding of `PlaneCurve.witnessCircle`. -/
theorem witnessCircle_def :
    witnessCircle = fun s : ℝ ↦ 2 * Complex.exp (Complex.I * s / 2) := rfl

@[simp, grind =]
theorem witnessCircle_apply (s : ℝ) : witnessCircle s = 2 * Complex.exp (Complex.I * s / 2) := rfl

private lemma witnessCircle_eq_circleMap :
    witnessCircle = circleMap 0 2 ∘ (fun s : ℝ ↦ s / 2) := by
  ext s; simp only [witnessCircle_apply, Function.comp_apply, circleMap, zero_add]
  congr 2; push_cast; ring

/-- `witnessCircle` satisfies all joint hypotheses of `smooth_higher_isoperimetric` at
`L = 4 * Real.pi` (`R = 2 ≠ 1`) for every smoothness order `m : ℕ`. -/
theorem witnessCircle_props (m : ℕ) :
    Function.Periodic witnessCircle (4 * Real.pi) ∧
      ContDiff ℝ m witnessCircle ∧
      (∀ s, ‖deriv witnessCircle s‖ = 1) ∧
      Set.InjOn witnessCircle (Set.Ico 0 (4 * Real.pi)) ∧
      TauCeti.Contour.jordanSign witnessCircle 0 (4 * Real.pi) = 1 ∧
      ∫ s in (0 : ℝ)..(4 * Real.pi), witnessCircle s = 0 := by
  have hper : Function.Periodic witnessCircle (4 * Real.pi) := fun s ↦ by
    simp only [witnessCircle_apply, Complex.ofReal_add]
    rw [show Complex.I * ((s : ℂ) + (4 * Real.pi : ℝ)) / 2 =
        Complex.I * (s : ℂ) / 2 + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcd : ContDiff ℝ m witnessCircle := by
    have hinf : ContDiff ℝ ⊤ witnessCircle := by
      rw [witnessCircle_def]
      exact contDiff_const.mul (Complex.contDiff_exp.comp
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const 2))
    exact hinf.of_le le_top
  have hunit : ∀ s : ℝ, ‖deriv witnessCircle s‖ = 1 := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ) / 2) (Complex.I / 2) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).div_const 2
    have hd : HasDerivAt witnessCircle (Complex.I * Complex.exp (Complex.I * s / 2)) s :=
      ((h1.cexp).const_mul 2).congr_deriv (by ring)
    rw [hd.deriv, norm_mul, norm_I, one_mul,
      show Complex.I * (s : ℂ) / 2 = ((s / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hinj : Set.InjOn witnessCircle (Set.Ico 0 (4 * Real.pi)) := by
    intro a ha b hb heq
    rw [witnessCircle_eq_circleMap] at heq
    have hcm := injOn_circleMap_of_abs_sub_le' (c := 0) (R := 2) (a := 0) (b := 2 * Real.pi)
      (by norm_num) (by linarith)
    have hEq := hcm (by simp only [Set.mem_Ico] at ha; exact ⟨by linarith, by linarith⟩)
      (by simp only [Set.mem_Ico] at hb; exact ⟨by linarith, by linarith⟩) heq
    linarith
  have hccw : TauCeti.Contour.jordanSign witnessCircle 0 (4 * Real.pi) = 1 := by
    rw [witnessCircle_eq_circleMap]
    have hcm1 : ContDiff ℝ 1 (circleMap 0 2) :=
      contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    have hAC_cm : AbsolutelyContinuousOnInterval (circleMap 0 2) 0 (2 * Real.pi) :=
      hcm1.contDiffOn.absolutelyContinuousOnInterval
    have hAC_half : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s / 2) 0 (4 * Real.pi) :=
      (contDiff_id.div_const 2 : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    rw [hAC_cm.jordanSign_comp_of_monotoneOn hAC_half (by positivity)
        (fun _ _ _ _ hst ↦ by linarith) (by norm_num) (by ring)]
    exact TauCeti.Contour.jordanSign_circleMap 0 (by norm_num)
  have hmean : ∫ s in (0 : ℝ)..(4 * Real.pi), witnessCircle s = 0 := by
    have hfun : witnessCircle = fun s : ℝ ↦ 2 * Complex.exp ((Complex.I / 2) * s) := by
      ext s; rw [witnessCircle_apply]; congr 2; ring
    have hc : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I / 2 * ((4 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, sub_self, zero_div, mul_zero]
  exact ⟨hper, hcd, hunit, hinj, hccw, hmean⟩

/-- Exact enclosed area `4π` of `witnessCircle` on `[0, 4π]`. -/
theorem witnessCircle_enclosedArea : enclosedArea witnessCircle (4 * Real.pi) = 4 * Real.pi := by
  have hp := witnessCircle_props 1
  rw [enclosedArea_eq_signedArea (by positivity) hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.1,
    ← signedArea_rescale (by positivity) hp.2.1]
  have hres : (fun t : ℝ ↦ witnessCircle ((4 * Real.pi / (2 * Real.pi)) * t)) =
      circleMap 0 2 := by
    ext t; simp only [witnessCircle_apply, circleMap, zero_add]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hres, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, TauCeti.signedArea_circleMap]; ring

/-- `witnessCircle` attains exact equality in `smooth_higher_isoperimetric` for every `1 ≤ m`
at non-unit length `L = 4π`. -/
theorem witnessCircle_isoperimetric_eq {m : ℕ} (hm : 1 ≤ m) :
    (∑ l ∈ Finset.Icc 1 (m - 1),
          smoothCoeffS m l * (4 * Real.pi / (2 * Real.pi)) ^ ((2 * (l : ℤ) - 3) : ℤ) *
            ∫ s in (0 : ℝ)..(4 * Real.pi),
              ‖iteratedDeriv (l - 1)
                (fun u ↦ witnessCircle u +
                  ((4 * Real.pi / (2 * Real.pi)) ^ 2 : ℂ) * curvatureVec witnessCircle u)
                s‖ ^ 2) -
        ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
          ((1 / Real.pi) * ((4 * Real.pi) ^ 2 - 4 * Real.pi *
              enclosedArea witnessCircle (4 * Real.pi)) -
            (2 * Real.pi / (4 * Real.pi)) *
              ∫ s in (0 : ℝ)..(4 * Real.pi),
                ‖witnessCircle s -
                  ((4 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
                    outwardUnitNormal witnessCircle s‖ ^ 2) = 0 := by
  have hp := witnessCircle_props m
  have hiff := smooth_higher_isoperimetric_eq_iff hm (L := 4 * Real.pi) (by positivity)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hiff
  rw [hiff]
  refine ⟨2, fun s ↦ ?_⟩
  rw [witnessCircle_apply]; congr 2; field_simp [Real.pi_ne_zero]; ring

/-- `IsoperimetricErrata.erratumCurve` is counter-clockwise oriented (`jordanSign = 1`) on
`[0, 2π]`, completing all joint hypotheses of `smooth_higher_isoperimetric`. -/
theorem erratumCurve_jordanSign :
    TauCeti.Contour.jordanSign IsoperimetricErrata.erratumCurve 0 (2 * Real.pi) = 1 := by
  have hp := IsoperimetricErrata.erratumCurve_props
  have hAC : AbsolutelyContinuousOnInterval IsoperimetricErrata.erratumCurve 0 (2 * Real.pi) :=
    (hp.1.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hclosed : IsoperimetricErrata.erratumCurve 0 =
      IsoperimetricErrata.erratumCurve (2 * Real.pi) := by simpa using (hp.2.1 0).symm
  rcases hAC.jordanSign_eq_one_or_neg_one Real.two_pi_pos hclosed hp.2.2.1 with h1 | hm1
  · exact h1
  · exfalso
    have hA := hAC.signedArea_eq_jordanSign_mul_volume_real Real.two_pi_pos hclosed hp.2.2.1
    rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hA
    linarith [IsoperimetricErrata.erratumCurve_signedArea_pos,
      MeasureTheory.measureReal_nonneg (μ := volume)
        (s := TauCeti.filledHull (IsoperimetricErrata.erratumCurve '' Set.uIcc 0 (2 * Real.pi)) \
          (IsoperimetricErrata.erratumCurve '' Set.uIcc 0 (2 * Real.pi)))]

/-- Strict non-circular witness for `smooth_higher_isoperimetric` at `m = 1`:
`IsoperimetricErrata.erratumCurve` satisfies all joint hypotheses and attains strict inequality. -/
theorem erratumCurve_isoperimetric_one_strict :
    0 < (∑ l ∈ Finset.Icc 1 (1 - 1),
          smoothCoeffS 1 l * (2 * Real.pi / (2 * Real.pi)) ^ ((2 * (l : ℤ) - 3) : ℤ) *
            ∫ s in (0 : ℝ)..(2 * Real.pi),
              ‖iteratedDeriv (l - 1)
                (fun u ↦ IsoperimetricErrata.erratumCurve u +
                  ((2 * Real.pi / (2 * Real.pi)) ^ 2 : ℂ) *
                    curvatureVec IsoperimetricErrata.erratumCurve u) s‖ ^ 2) -
        ((-1 : ℝ) ^ (1 : ℕ) / 2) * (Nat.factorial (1 - 1) : ℝ) * (Nat.factorial (1 + 1) : ℝ) *
          ((1 / Real.pi) * ((2 * Real.pi) ^ 2 - 4 * Real.pi *
              enclosedArea IsoperimetricErrata.erratumCurve (2 * Real.pi)) -
            (2 * Real.pi / (2 * Real.pi)) *
              ∫ s in (0 : ℝ)..(2 * Real.pi),
                ‖IsoperimetricErrata.erratumCurve s -
                  ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
                    outwardUnitNormal IsoperimetricErrata.erratumCurve s‖ ^ 2) := by
  have hp := IsoperimetricErrata.erratumCurve_props
  have heq := smooth_higher_isoperimetric_eq_wirtinger (m := 1) le_rfl (L := 2 * Real.pi)
    Real.two_pi_pos hp.2.1 (hp.1.of_le (by simp)) hp.2.2.2.1 hp.2.2.1 erratumCurve_jordanSign
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at heq
  rw [← heq, show Finset.Icc 2 1 = ∅ by decide, show Finset.Icc 1 (1 - 1) = ∅ by decide,
    Finset.prod_empty, one_mul, Finset.sum_empty, add_zero]
  simp_rw [div_self Real.two_pi_pos.ne', one_mul]
  exact IsoperimetricErrata.erratumCurve_wirtinger_pos

/-- Strict non-circular witness for `chakerian_isoperimetric` on
`IsoperimetricErrata.erratumCurve`. -/
theorem erratumCurve_chakerian_strict :
    (2 * Real.pi ^ 2 / (2 * Real.pi)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          ‖IsoperimetricErrata.erratumCurve s -
            ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
              outwardUnitNormal IsoperimetricErrata.erratumCurve s‖ ^ 2 <
      (2 * Real.pi) ^ 2 - 4 * Real.pi *
        enclosedArea IsoperimetricErrata.erratumCurve (2 * Real.pi) := by
  have h := erratumCurve_isoperimetric_one_strict
  have hfac : ((-1 : ℝ) ^ (1 : ℕ) / 2) * (Nat.factorial (1 - 1) : ℝ) *
      (Nat.factorial (1 + 1) : ℝ) = -1 := by norm_num [Nat.factorial]
  rw [show Finset.Icc 1 (1 - 1) = ∅ by decide, Finset.sum_empty, zero_sub, hfac] at h
  have h1 : (2 * Real.pi / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
        ‖IsoperimetricErrata.erratumCurve s -
          ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
            outwardUnitNormal IsoperimetricErrata.erratumCurve s‖ ^ 2 <
      (1 / Real.pi) * ((2 * Real.pi) ^ 2 - 4 * Real.pi *
        enclosedArea IsoperimetricErrata.erratumCurve (2 * Real.pi)) := by linarith
  calc (2 * Real.pi ^ 2 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
          ‖IsoperimetricErrata.erratumCurve s -
            ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
              outwardUnitNormal IsoperimetricErrata.erratumCurve s‖ ^ 2
      = Real.pi * ((2 * Real.pi / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
          ‖IsoperimetricErrata.erratumCurve s -
            ((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
              outwardUnitNormal IsoperimetricErrata.erratumCurve s‖ ^ 2) := by ring
    _ < Real.pi * ((1 / Real.pi) * ((2 * Real.pi) ^ 2 - 4 * Real.pi *
          enclosedArea IsoperimetricErrata.erratumCurve (2 * Real.pi))) :=
          mul_lt_mul_of_pos_left h1 Real.pi_pos
    _ = _ := by field_simp [Real.pi_ne_zero]

end Witnesses

end Papers.arxiv_2111_13352.PlaneCurve
