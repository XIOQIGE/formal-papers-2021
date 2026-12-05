module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_12473.Duality

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-Term Exponential Polynomial Solutions, Theorem A, and Fragility Equations

This module formalizes all remaining Section 3 results and Theorem A from `arXiv:2101.12473`
under standard Lean axioms:

* Frei's `A * f'` explicit formula and order equality
  `exactExpOrder (A * f') = exactExpOrder f = 1` for `m ≥ 2`.
* Theorem 3.2 (`one-term`), repaired by adding the omitted transcendence hypothesis
  `1 ≤ exactExpOrder A` on the coefficient `A`, together with explicit counterexamples when `A`
  is a polynomial (`f(z) = exp (z ^ 2)` with `A(z) = -2 z, B(z) = -2`, and `f(z) = 1 + exp (2 z)`
  with `A(z) = -2, B(z) = 0`).
* Theorem A (`second.theorem`) parts (a) and (b) under `nevanlinnaOrder B < nevanlinnaOrder A`
  and `nevanlinnaOrder (A * f') < exactExpOrder f`, plus the `m = 1` Frei specialization.
* Proposition 3.3 (`polynomials-lemma`) equivalence between `A₀` being a polynomial and `B` being
  a polynomial, and the constant-multiplier reduction to `q = 1` and constant `B`.
* Remark 3.4(a): simplicity of all zeros of the maximal-modulus multiplier `F_m`.
* Open Problem 1 fragility equations and removable-singularity entire coefficients
  `fragilityCoeffOne` and `fragilityCoeffTwo` satisfied by `exp (z ^ 2) + 1`.
* Joint non-vacuity check on `f(z) = 1 + exp z, A(z) = exp (-z), B(z) = -1`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:255-276` (`\label{second.theorem}`, `\eqref{q=1}`, Frei `m = 1` specialization):
  `dual_of_secondOrderODE_nevanlinnaOrder_lt`,
  `order_one_of_secondOrderODE_nevanlinnaOrder_mul_deriv_lt`,
  `freiSolution_one_eq_theoremA_specialization`.
* `main.tex:604-609` (Frei `A * f'` order remark):
  `cexp_neg_mul_deriv_freiSolution`, `exactExpOrder_cexp_neg_mul_deriv_freiSolution`,
  `nevanlinnaOrder_cexp_neg_mul_deriv_freiSolution`.
* `main.tex:615-667` (`\label{one-term}`, `\eqref{m=1}`, `\eqref{G-has-no-zeros}`, `\eqref{F1}`):
  `oneTerm_erratum_counterexample_order_two`, `oneTerm_erratum_counterexample_zero_coeff`,
  `order_one_and_forms_of_singleTerm_secondOrderODE`.
* `main.tex:676-718` (`\label{polynomials-lemma}`, `\eqref{Fm-equation}`):
  `expMultiplier_zero_isPolynomial_iff_isPolynomial_of_secondOrderODE`,
  `order_one_and_const_of_const_expMultipliers_of_secondOrderODE`.
* `main.tex:722-723` (Remark 3.4(a)):
  `simple_zeros_maximal_expMultiplier_of_secondOrderODE`.
* `main.tex:743-755` (Open Problem 1 fragility and `\eqref{two-equations}`):
  `fragility_meromorphic_ode_solution`, `fragilityCoeffOne`, `differentiable_fragilityCoeffOne`,
  `fragilityCoeffTwo`, `differentiable_fragilityCoeffTwo`,
  `isSecondOrderLinearODESolution_fragility_one`,
  `isSecondOrderLinearODESolution_fragility_two`.

## Formalization notes

In `main.tex:615-622`, Theorem 3.2 (`\label{one-term}`) states only that $A(z)$ is an exponential
polynomial without explicitly assuming $A$ is transcendental (`1 ≤ exactExpOrder A`). Without that
hypothesis, `T(r, B) = o(T(r, A))` still holds for polynomial `A` and constant `B` when
`deg A ≥ 1` or `B = 0`, giving counterexamples both to `q = 1` and to the nonzero polynomial `P`
representation; see `oneTerm_erratum_counterexample_order_two` and
`oneTerm_erratum_counterexample_zero_coeff`.
-/

public section

namespace Papers.arxiv_2101_12473

open Asymptotics Complex Filter Function MeromorphicOn Metric Polynomial Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Private Analytic, Order, Asymptotic, and ODE Helpers -/

private lemma order_one_sum_nat_props {F₀ : ℂ} {s : Finset ℕ} (hs0 : 0 ∉ s) (hs_ne : s.Nonempty)
    (c : ℕ → ℂ) (hc : ∀ j ∈ s, c j ≠ 0) {f : ℂ → ℂ}
    (hf_eq : ∀ z : ℂ, f z = F₀ + ∑ j ∈ s, c j * Complex.exp ((j : ℂ) * z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧
      expFreqSet 1 f = s.image (Nat.cast : ℕ → ℂ) ∧ expMultiplier 1 f 0 = fun _ ↦ F₀ := by
  classical
  let W : Finset ℂ := s.image (Nat.cast : ℕ → ℂ)
  have hW_ne : W.Nonempty := hs_ne.image _
  have hW0 : (0 : ℂ) ∉ W := by
    simp only [W, Finset.mem_image, Nat.cast_eq_zero]
    rintro ⟨j, hj, rfl⟩
    exact hs0 hj
  let F : ℂ → ℂ → ℂ := fun w _ ↦ ∑ j ∈ s.filter (fun j : ℕ ↦ (j : ℂ) = w), c j
  have hF_val : ∀ j ∈ s, F (j : ℂ) = fun _ ↦ c j := fun j hj ↦ by
    ext z
    have hfilt : s.filter (fun k : ℕ ↦ (k : ℂ) = (j : ℂ)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.cast_inj]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun hk ↦ ⟨hk ▸ hj, hk⟩⟩
    dsimp only [F]
    rw [hfilt, Finset.sum_singleton]
  have hd := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (F := F) hW0
    (isExpPolyOfOrderLe_const 0 F₀) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 _)
    (fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      rw [hF_val j hj]
      exact fun h0 ↦ hc j hj (congr_fun h0 0))
    fun z ↦ by
      rw [hf_eq z, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ by rw [hF_val j hj, pow_one]
  exact ⟨hd.1, (exactExpOrder_eq_iff hd.1).mpr (Or.inr (hd.2.1 ▸ hW_ne)), hd.2.1, hd.2.2.1⟩

private lemma eq_zero_of_all_iteratedDeriv_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G) {z₀ : ℂ}
    (hiter : ∀ k : ℕ, iteratedDeriv k G z₀ = 0) : G = 0 := by
  ext z
  exact (Complex.hasSum_taylorSeries_of_entire hG z₀ z).unique (by simp [hiter])

private lemma eq_zero_of_deriv_eq_mul_of_exists_zero {G h : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hh : Differentiable ℂ h) (hode : ∀ z : ℂ, deriv G z = h z * G z) {z₀ : ℂ}
    (hz₀ : G z₀ = 0) : G = 0 := by
  refine eq_zero_of_all_iteratedDeriv_zero hG (z₀ := z₀) fun k ↦ ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | n
    · simpa using hz₀
    · have hderiv_eq : deriv G = h * G := funext hode
      rw [iteratedDeriv_succ', hderiv_eq,
        iteratedDeriv_mul (hh.contDiff.contDiffAt.of_le le_top)
          (hG.contDiff.contDiffAt.of_le le_top)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [ih (n - i) (by omega), mul_zero]

private lemma eq_zero_of_second_order_ode_of_vanish {F P Q : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hode : ∀ z : ℂ, deriv (deriv F) z + P z * deriv F z + Q z * F z = 0) {z₀ : ℂ}
    (h0 : F z₀ = 0) (h1 : deriv F z₀ = 0) : F = 0 := by
  have hF1 : Differentiable ℂ (deriv F) := ContDiff.differentiable_deriv_two hF.contDiff
  refine eq_zero_of_all_iteratedDeriv_zero hF (z₀ := z₀) fun k ↦ ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | n
    · simpa using h0
    · simpa using h1
    · have hdd_eq : deriv (deriv F) = -(P * deriv F + Q * F) := funext fun z ↦ by
        have hz := hode z
        dsimp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
        linear_combination hz
      have hPcd : ContDiffAt ℂ n P z₀ := hP.contDiff.contDiffAt.of_le le_top
      have hF1cd : ContDiffAt ℂ n (deriv F) z₀ := hF1.contDiff.contDiffAt.of_le le_top
      have hQcd : ContDiffAt ℂ n Q z₀ := hQ.contDiff.contDiffAt.of_le le_top
      have hFcd : ContDiffAt ℂ n F z₀ := hF.contDiff.contDiffAt.of_le le_top
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hdd_eq, iteratedDeriv_neg,
        iteratedDeriv_add (f := P * deriv F) (g := Q * F) (hPcd.mul hF1cd) (hQcd.mul hFcd),
        iteratedDeriv_mul hPcd hF1cd, iteratedDeriv_mul hQcd hFcd]
      have hsum1 : ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i P z₀ * iteratedDeriv (n - i) (deriv F) z₀ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← iteratedDeriv_succ', ih (n - i + 1) (by omega), mul_zero]
      have hsum2 : ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i Q z₀ * iteratedDeriv (n - i) F z₀ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [ih (n - i) (by omega), mul_zero]
      simp [hsum1, hsum2]

private lemma pow_isBigO_characteristic_of_one_le {g : ℂ → ℂ} (hg : IsExpPoly g)
    (hq : 1 ≤ exactExpOrder g) :
    (fun r : ℝ ↦ r ^ exactExpOrder g) =O[atTop] ValueDistribution.characteristic g ⊤ := by
  let q := exactExpOrder g
  have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hq
  obtain ⟨w, hw⟩ := expFreqSet_nonempty_of_exactExpOrder hg hq
  let C := convexHullCircumference (conjExpFreqSetZero q g) / (2 * Real.pi)
  have hC_pos : 0 < C :=
    div_pos (convexHullCircumference_insert_zero_pos
      ((mem_conjExpFreqSet_iff _ _ _).mpr (Or.inr (by simpa using hw)))
      (star_ne_zero.mpr (Finset.ne_of_mem_erase hw))) Real.two_pi_pos
  have hst := isLittleO_characteristic_sub_convexHullCircumference_mul_pow hq
    (isExpPolyOfOrderLe_exactExpOrder hg) hg_ne
  refine IsBigO.of_bound (2 / C) ?_
  filter_upwards [hst.bound (half_pos hC_pos), eventually_ge_atTop (1 : ℝ)] with r hb hr1
  have hrq : 0 ≤ r ^ q := pow_nonneg (zero_le_one.trans hr1) q
  rw [show exactExpOrder g = q from rfl, Real.norm_eq_abs, Real.norm_of_nonneg hrq] at hb
  rw [Real.norm_of_nonneg hrq, Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1)]
  calc r ^ q = (2 / C) * ((C / 2) * r ^ q) := by field_simp [hC_pos.ne']
    _ ≤ (2 / C) * ValueDistribution.characteristic g ⊤ r :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb).1]) (by positivity)

private lemma characteristic_isLittleO_of_exactExpOrder_lt {A B : ℂ → ℂ} (hB : IsExpPoly B)
    (hA : IsExpPoly A) (hlt : exactExpOrder B < exactExpOrder A) :
    ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤ := by
  have hA_tr : 1 ≤ exactExpOrder A := by omega
  let σ' : ℝ := (exactExpOrder B : ℝ) + 1 / 2
  have hB_O : ValueDistribution.characteristic B ⊤ =O[atTop] fun r : ℝ ↦ r ^ σ' :=
    (ValueDistribution.hasOrderLE_iff.mp (isExpPolyOfOrderLe_exactExpOrder hB).hasOrderLE) σ'
      (by dsimp only [σ']; linarith)
  have hrpow_o : (fun r : ℝ ↦ r ^ σ') =o[atTop] fun r : ℝ ↦ r ^ exactExpOrder A := by
    have hσ_lt : σ' < (exactExpOrder A : ℝ) := by
      have : (exactExpOrder B : ℝ) + 1 ≤ (exactExpOrder A : ℝ) := by exact_mod_cast hlt
      dsimp only [σ']
      linarith
    refine isLittleO_of_tendsto'
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
        exact absurd h0 (pow_pos hr _).ne')
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hσ_lt)).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_natCast r (exactExpOrder A), ← Real.rpow_sub hr, neg_sub]
  exact (hB_O.trans_isLittleO hrpow_o).trans_isBigO (pow_isBigO_characteristic_of_one_le hA hA_tr)

private lemma exists_poly_norm_bound (P : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ C * r ^ P.natDegree := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨C, hC_pos, fun r hr1 z hzr ↦ ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * r ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow, hzr]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * r ^ P.natDegree :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) * r ^ P.natDegree :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * r ^ P.natDegree :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hr0 _)

private lemma not_exp_le_const_mul_pow {a δ K R₀ : ℝ} {M : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (hK : 0 < K) (h : ∀ r : ℝ, R₀ ≤ r → a * Real.exp (δ * r) ≤ K * r ^ M) : False := by
  obtain ⟨r, hr_bd, hr_R₀, hr1⟩ :=
    (((isLittleO_pow_exp_pos_mul_atTop M hδ).bound (by positivity : 0 < a / (2 * K))).and
      ((eventually_ge_atTop R₀).and (eventually_ge_atTop (1 : ℝ)))).exists
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  rw [Real.norm_of_nonneg (pow_nonneg hr_pos.le M),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hr_bd
  have hKr : K * r ^ M ≤ (a / 2) * Real.exp (δ * r) := by
    calc K * r ^ M ≤ K * ((a / (2 * K)) * Real.exp (δ * r)) :=
          mul_le_mul_of_nonneg_left hr_bd hK.le
      _ = (a / 2) * Real.exp (δ * r) := by field_simp [hK.ne']
  have hlt : (a / 2) * Real.exp (δ * r) < a * Real.exp (δ * r) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  exact absurd ((h r hr_R₀).trans hKr) hlt.not_ge

private lemma maximal_expMultiplier_secondOrderODE {A B f : ℂ → ℂ} (hf : IsExpPoly f)
    (hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop] ValueDistribution.characteristic A ⊤)
    {w_max : ℂ} (hw_max : w_max ∈ expFreqSet (exactExpOrder f) f)
    (hmax : ∀ w ∈ expFreqSet (exactExpOrder f) f, ‖w‖ ≤ ‖w_max‖) :
    IsSecondOrderLinearODESolution
      (fun z ↦ 2 * (exactExpOrder f : ℂ) * w_max * z ^ (exactExpOrder f - 1) +
        expMultiplier (exactExpOrder f) A 0 z)
      (fun z ↦ (exactExpOrder f : ℂ) * w_max * z ^ (exactExpOrder f - 1) *
          expMultiplier (exactExpOrder f) A 0 z +
        (exactExpOrder f : ℂ) * ((exactExpOrder f - 1 : ℕ) : ℂ) * w_max *
          z ^ (exactExpOrder f - 2) +
        ((exactExpOrder f : ℂ) * w_max * z ^ (exactExpOrder f - 1)) ^ 2 + B z)
      (expMultiplier (exactExpOrder f) f w_max) := by
  rw [isSecondOrderLinearODESolution_iff]
  intro z
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨-, hdual, -, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  obtain ⟨_, _, _, _, θ, hw_ray, -⟩ := (areDualExpPoly_def f A).mp hdual
  obtain ⟨_, _, w_max', hw_max', hmax', -, -, -, hmax_id⟩ :=
    exists_extremal_expFreq_equations_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hw_eq : w_max = w_max' := by
    obtain ⟨r₁, hr₁, hweq₁⟩ := hw_ray w_max hw_max
    obtain ⟨r₂, hr₂, hweq₂⟩ := hw_ray w_max' hw_max'
    have hr_norm₁ : ‖w_max‖ = r₁ := by
      rw [hweq₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr_norm₂ : ‖w_max'‖ = r₂ := by
      rw [hweq₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_eq : ‖w_max‖ = ‖w_max'‖ :=
      le_antisymm (hmax' w_max hw_max).2 (hmax w_max' hw_max')
    rw [hweq₁, hweq₂, ← hr_norm₁, ← hr_norm₂, hnorm_eq]
  rw [← hw_eq] at hmax_id
  have hf_ep : IsExpPolyOfOrderLe q f := isExpPolyOfOrderLe_exactExpOrder hf
  have hFm_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q f w_max) :=
    isExpPolyOfOrderLe_expMultiplier hq hf_ep w_max
  have hFm_diff : Differentiable ℂ (expMultiplier q f w_max) := hFm_ep.differentiable
  have hGm_eq : expMultiplier q (deriv f) w_max = fun z ↦
      deriv (expMultiplier q f w_max) z +
        (q : ℂ) * w_max * z ^ (q - 1) * expMultiplier q f w_max z :=
    expMultiplier_deriv_of_mem hq hf_ep hw_max
  have hHm_eq : expMultiplier q (deriv (deriv f)) w_max = fun z ↦
      deriv (expMultiplier q (deriv f) w_max) z +
        (q : ℂ) * w_max * z ^ (q - 1) * expMultiplier q (deriv f) w_max z :=
    expMultiplier_deriv_of_mem hq hf_ep.deriv (by rwa [expFreqSet_deriv hq hf_ep])
  have hpow_d : HasDerivAt (fun x : ℂ ↦ (q : ℂ) * w_max * x ^ (q - 1))
      ((q : ℂ) * w_max * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2))) z := by
    simpa only [show q - 1 - 1 = q - 2 by omega] using
      (hasDerivAt_pow (q - 1) z).const_mul ((q : ℂ) * w_max)
  have hGm_d : HasDerivAt (fun x ↦ deriv (expMultiplier q f w_max) x +
      (q : ℂ) * w_max * x ^ (q - 1) * expMultiplier q f w_max x)
      (deriv (deriv (expMultiplier q f w_max)) z +
        ((q : ℂ) * w_max * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2)) * expMultiplier q f w_max z +
          (q : ℂ) * w_max * z ^ (q - 1) * deriv (expMultiplier q f w_max) z)) z :=
    ((ContDiff.differentiable_deriv_two hFm_diff.contDiff z).hasDerivAt).add
      (hpow_d.mul (hFm_diff z).hasDerivAt)
  have hdGm : deriv (expMultiplier q (deriv f) w_max) z =
      deriv (deriv (expMultiplier q f w_max)) z +
        ((q : ℂ) * w_max * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) * expMultiplier q f w_max z +
          (q : ℂ) * w_max * z ^ (q - 1) * deriv (expMultiplier q f w_max) z) := by
    rw [hGm_eq]
    simpa only [mul_assoc] using hGm_d.deriv
  have hz := hmax_id z
  rw [congr_fun hHm_eq z, hdGm, congr_fun hGm_eq z] at hz
  dsimp only [q] at hz
  linear_combination hz

/-! ### 2. Frei's `A * f'` Order Remark -/

/-- Explicit exponential-sum representation of `A(z) f'(z) = exp(-z) * deriv (freiSolution m) z`
from `main.tex:606-607`. -/
theorem cexp_neg_mul_deriv_freiSolution (m : ℕ) (z : ℂ) :
    Complex.exp (-z) * deriv (freiSolution m) z =
      ∑ j ∈ Finset.range m,
        ((j + 1 : ℂ) * freiCoeff m (j + 1)) * Complex.exp ((j : ℂ) * z) := by
  have hterm : ∀ (j : ℕ) (w : ℂ),
      HasDerivAt (fun y ↦ freiCoeff m j * Complex.exp ((j : ℂ) * y))
        (freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * w)) w := fun j w ↦ by
    convert ((hasDerivAt_id' w).const_mul (j : ℂ)).cexp.const_mul (freiCoeff m j) using 1
    ring
  have hd_w : HasDerivAt (freiSolution m)
      (0 + ∑ j ∈ Finset.Icc 1 m, freiCoeff m j * (j : ℂ) * Complex.exp ((j : ℂ) * z)) z := by
    rw [freiSolution_def]
    exact (hasDerivAt_const z (1 : ℂ)).add (HasDerivAt.fun_sum fun j _ ↦ hterm j z)
  rw [hd_w.deriv, zero_add, Finset.mul_sum]
  have himg : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hm⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, heq⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc Complex.exp (-z) *
        (freiCoeff m (j + 1) * ((j + 1 : ℕ) : ℂ) * Complex.exp (((j + 1 : ℕ) : ℂ) * z))
      = (((j + 1 : ℂ) * freiCoeff m (j + 1)) *
          (Complex.exp (-z) * Complex.exp (((j : ℂ) + 1) * z))) := by
        push_cast; ring
    _ = ((j + 1 : ℂ) * freiCoeff m (j + 1)) * Complex.exp ((j : ℂ) * z) := by
        rw [← Complex.exp_add]
        congr 2
        ring

/-- For `m ≥ 2`, `A(z) f'(z) = exp(-z) * deriv (freiSolution m) z` has exact exponential order
`1`, matching `exactExpOrder (freiSolution m) = 1` (`main.tex:608-609`). -/
theorem exactExpOrder_cexp_neg_mul_deriv_freiSolution {m : ℕ} (hm : 2 ≤ m) :
    exactExpOrder (fun z ↦ Complex.exp (-z) * deriv (freiSolution m) z) = 1 ∧
      exactExpOrder (freiSolution m) = 1 := by
  have hs_eq : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hAdf := order_one_sum_nat_props (F₀ := freiCoeff m 1) h0_not ⟨1, h1_mem⟩
    (fun j ↦ (j + 1 : ℂ) * freiCoeff m (j + 1))
    (fun j hj ↦ mul_ne_zero (by exact_mod_cast (by omega : j + 1 ≠ 0))
      (freiCoeff_ne_zero (by have := (Finset.mem_Icc.mp hj).2; omega)))
    (f := fun z ↦ Complex.exp (-z) * deriv (freiSolution m) z)
    fun z ↦ by
      rw [cexp_neg_mul_deriv_freiSolution m z, hs_eq, Finset.sum_insert h0_not]
      simp
  have hf := order_one_sum_nat_props (F₀ := 1) (s := Finset.Icc 1 m) (by simp)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun j ↦ freiCoeff m j)
    (fun j hj ↦ freiCoeff_ne_zero (Finset.mem_Icc.mp hj).2)
    (f := freiSolution m) (fun z ↦ freiSolution_apply m z)
  exact ⟨hAdf.2.1, hf.2.1⟩

/-- For `m ≥ 2`, `ρ(A f') = ρ(f) = 1` in Nevanlinna order (`main.tex:608-609`). -/
theorem nevanlinnaOrder_cexp_neg_mul_deriv_freiSolution {m : ℕ} (hm : 2 ≤ m) :
    ValueDistribution.nevanlinnaOrder (fun z ↦ Complex.exp (-z) * deriv (freiSolution m) z) = 1 ∧
      ValueDistribution.nevanlinnaOrder (freiSolution m) = 1 := by
  have hord := exactExpOrder_cexp_neg_mul_deriv_freiSolution hm
  have h1 : IsExpPoly (fun z ↦ Complex.exp (-z) * deriv (freiSolution m) z) :=
    ((IsExpPoly.cexp_eval (-Polynomial.X)).congr fun z ↦ by simp).mul
      (isExpPolyOfOrderLe_one_freiSolution m).isExpPoly.deriv
  rw [nevanlinnaOrder_eq_exactExpOrder h1,
    nevanlinnaOrder_eq_exactExpOrder (isExpPolyOfOrderLe_one_freiSolution m).isExpPoly,
    hord.1, hord.2]
  simp

/-! ### 3. Theorem 3.2: Single-Term Solutions and Polynomial-`A` Erratum Counterexamples -/

/-- Erratum counterexample 1 to Theorem 3.2 (`\label{one-term}`) when `1 ≤ exactExpOrder A` is
omitted: `f(z) = exp (z ^ 2)` solves `f'' - 2 z f' - 2 f = 0` with `T(r, -2) = o(T(r, -2 z))`,
yet `q = 2 ≠ 1`. -/
theorem oneTerm_erratum_counterexample_order_two :
    let q : ℕ := 2
    let w : ℂ := 1
    let F₀ : ℂ → ℂ := 0
    let F₁ : ℂ → ℂ := 1
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
    let A : ℂ → ℂ := fun z ↦ -2 * z
    let B : ℂ → ℂ := fun _ ↦ -2
    1 ≤ q ∧ w ≠ 0 ∧ IsExpPolyOfOrderLe (q - 1) F₀ ∧ IsExpPolyOfOrderLe (q - 1) F₁ ∧
      F₁ ≠ 0 ∧ (∀ z : ℂ, f z = F₀ z + F₁ z * Complex.exp (w * z ^ q)) ∧
      IsExpPoly A ∧ exactExpOrder A = 0 ∧ Differentiable ℂ B ∧
      IsSecondOrderLinearODESolution A B f ∧
      (ValueDistribution.characteristic B ⊤ =o[atTop]
        ValueDistribution.characteristic A ⊤) ∧ q ≠ 1 := by
  intro q w F₀ F₁ f A B
  have hd1 : deriv f = fun z ↦ 2 * z * Complex.exp (z ^ 2) := funext fun z ↦ by
    have h := ((hasDerivAt_pow 2 z).cexp).deriv
    simp [f, h, mul_comm]
  have hd2 : ∀ z : ℂ, deriv (deriv f) z = (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) := fun z ↦ by
    rw [hd1]
    have h := (((hasDerivAt_id' z).const_mul (2 : ℂ)).mul (hasDerivAt_pow 2 z).cexp).deriv
    convert h using 1
    simp only [mul_one, Nat.add_one_sub_one, pow_one]
    ring
  have hode : IsSecondOrderLinearODESolution A B f :=
    (isSecondOrderLinearODESolution_iff A B f).mpr fun z ↦ by
      rw [hd2 z, hd1]
      dsimp only [A, B, f]
      ring
  have hA_poly : A = (-2 * Polynomial.X).eval := funext fun z ↦ by simp [A]
  have hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤ := by
    have hB_eq : ValueDistribution.characteristic B ⊤ = fun _ ↦ Real.posLog ‖(-2 : ℂ)‖ :=
      ValueDistribution.characteristic_const
    have hA_eq : ∀ r : ℝ, 1 ≤ r → ValueDistribution.characteristic A ⊤ r = Real.log (2 * r) := by
      intro r hr1
      dsimp only [A]
      rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable
        (show Differentiable ℂ (fun z : ℂ ↦ (-2 : ℂ) * z) from differentiable_id.const_mul (-2)),
        ValueDistribution.proximity_top]
      refine Real.circleAverage_const_on_circle fun x hx ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right, abs_of_nonneg (zero_le_one.trans hr1)] at hx
      have hnorm : ‖(-2 : ℂ) * x‖ = 2 * r := by
        rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, hx]
      rw [hnorm, Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; linarith)]
    have htend : Tendsto (ValueDistribution.characteristic A ⊤) atTop atTop := by
      have hlog : Tendsto (fun r : ℝ ↦ Real.log (2 * r)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
      exact hlog.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ (hA_eq r hr).symm)
    rw [hB_eq]
    exact isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp htend))
  refine ⟨by omega, one_ne_zero, isExpPolyOfOrderLe_zero_fun 1, isExpPolyOfOrderLe_one_fun 1,
    fun h ↦ one_ne_zero (congr_fun h 0), fun z ↦ by simp [F₀, F₁, f, w, q],
    hA_poly ▸ IsExpPoly.polynomial_eval _, hA_poly ▸ exactExpOrder_polynomial_eval _,
    differentiable_const _, hode, hTB, by omega⟩

/-- Erratum counterexample 2 to Theorem 3.2 (`\label{one-term}`) when `1 ≤ exactExpOrder A` is
omitted: `f(z) = 1 + exp (2 z)` solves `f'' - 2 f' + 0 * f = 0`, yet `B = 0` cannot be written
as `-(w * b / c) * P.eval` for any nonzero `c, b` and nonzero polynomial `P`. -/
theorem oneTerm_erratum_counterexample_zero_coeff :
    let q : ℕ := 1
    let w : ℂ := 2
    let F₀ : ℂ → ℂ := 1
    let F₁ : ℂ → ℂ := 1
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp (2 * z)
    let A : ℂ → ℂ := fun _ ↦ -2
    let B : ℂ → ℂ := 0
    1 ≤ q ∧ w ≠ 0 ∧ IsExpPolyOfOrderLe (q - 1) F₀ ∧ IsExpPolyOfOrderLe (q - 1) F₁ ∧
      F₁ ≠ 0 ∧ (∀ z : ℂ, f z = F₀ z + F₁ z * Complex.exp (w * z ^ q)) ∧
      IsExpPoly A ∧ exactExpOrder A = 0 ∧ Differentiable ℂ B ∧
      IsSecondOrderLinearODESolution A B f ∧
      (ValueDistribution.characteristic B ⊤ =o[atTop]
        ValueDistribution.characteristic A ⊤) ∧
      ¬ (∃ c b : ℂ, c ≠ 0 ∧ b ≠ 0 ∧ ∃ P : ℂ[X], P ≠ 0 ∧
        ∀ z : ℂ, B z = -(w * b / c) * P.eval z) := by
  intro q w F₀ F₁ f A B
  have hd1 : deriv f = fun z ↦ 2 * Complex.exp (2 * z) := funext fun z ↦ by
    simp [f, mul_comm]
  have hd2 : ∀ z : ℂ, deriv (deriv f) z = 4 * Complex.exp (2 * z) := fun z ↦ by
    rw [hd1]
    have h := ((((hasDerivAt_id' z).const_mul (2 : ℂ)).cexp).const_mul (2 : ℂ)).deriv
    convert h using 1
    simp only [mul_one]
    ring
  have hode : IsSecondOrderLinearODESolution A B f :=
    (isSecondOrderLinearODESolution_iff A B f).mpr fun z ↦ by
      rw [hd2 z, hd1]
      simp only [Pi.zero_apply, A, B, f]
      ring
  have hA_poly : A = (Polynomial.C (-2 : ℂ)).eval := funext fun z ↦ by simp [A]
  have hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤ := by
    change ValueDistribution.characteristic (0 : ℂ → ℂ) ⊤ =o[atTop] _
    rw [ValueDistribution.characteristic_zero]
    exact isLittleO_const_left.mpr (.inl rfl)
  refine ⟨le_rfl, by norm_num, isExpPolyOfOrderLe_one_fun 0, isExpPolyOfOrderLe_one_fun 0,
    fun h ↦ one_ne_zero (congr_fun h 0), fun z ↦ by simp [F₀, F₁, f, w, q],
    hA_poly ▸ IsExpPoly.polynomial_eval _, hA_poly ▸ exactExpOrder_polynomial_eval _,
    differentiable_const _, hode, hTB, ?_⟩
  rintro ⟨c, b, hc, hb, P, hP, hB_eq⟩
  have hk_ne : -(w * b / c) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  exact hP (Polynomial.funext fun z ↦ by
    have hz : -(w * b / c) * P.eval z = 0 := (hB_eq z).symm
    exact (mul_eq_zero.mp hz).resolve_left hk_ne |>.trans (Polynomial.eval_zero).symm)

/-- **Theorem 3.2 (`\label{one-term}`, sharp repaired version)**: if a single-term exponential
polynomial `f(z) = F₀(z) + F₁(z) exp (w z ^ q)` (`1 ≤ q, w ≠ 0, F₁ ≠ 0`) solves
`f'' + A f' + B f = 0` where `A` is a transcendental exponential polynomial
(`1 ≤ exactExpOrder A`) and `B` is entire with `T(r, B) = o(T(r, A))`, then `q = 1`,
`f(z) = c + b exp (w z)`, `A(z) = (b / c) P(z) - w + P(z) exp (-w z)`, and
`B(z) = -(w b / c) P(z)` for nonzero constants `c, b` and a nonzero polynomial `P`. -/
theorem order_one_and_forms_of_singleTerm_secondOrderODE {q : ℕ} (hq : 1 ≤ q) {w : ℂ}
    (hw : w ≠ 0) {F₀ F₁ f A B : ℂ → ℂ} (hF₀ : IsExpPolyOfOrderLe (q - 1) F₀)
    (hF₁ : IsExpPolyOfOrderLe (q - 1) F₁) (hF₁_ne : F₁ ≠ 0)
    (hf_eq : ∀ z : ℂ, f z = F₀ z + F₁ z * Complex.exp (w * z ^ q))
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    q = 1 ∧ ∃ c b : ℂ, c ≠ 0 ∧ b ≠ 0 ∧ ∃ P : ℂ[X], P ≠ 0 ∧
      (∀ z : ℂ, f z = c + b * Complex.exp (w * z)) ∧
      (∀ z : ℂ, A z = (b / c) * P.eval z - w + P.eval z * Complex.exp (-w * z)) ∧
      (∀ z : ℂ, B z = -(w * b / c) * P.eval z) := by
  have hW0 : (0 : ℂ) ∉ ({w} : Finset ℂ) := by simpa using hw.symm
  obtain ⟨hf_ep, hfreq_f, hf_m0, hf_mw_all, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq
    (f := f) (W := {w}) hW0 hF₀ (fun _ _ ↦ hF₁) (fun _ _ ↦ hF₁_ne)
    fun z ↦ by simpa only [Finset.sum_singleton] using hf_eq z
  have hf_mw : expMultiplier q f w = F₁ := hf_mw_all w (Finset.mem_singleton_self w)
  have hf_ord : exactExpOrder f = q :=
    (exactExpOrder_eq_iff hf_ep).mpr (Or.inr ⟨w, hfreq_f ▸ Finset.mem_singleton_self w⟩)
  have hf_tr : 1 ≤ exactExpOrder f := hf_ord.symm ▸ hq
  obtain ⟨hord_eq, -, ⟨c, hc0, hc_eq⟩, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf_ep.isExpPoly hf_tr hA hA_tr
      hB_diff hode hTB
  have hA_ord : exactExpOrder A = q := hord_eq.symm.trans hf_ord
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  rw [hf_ord] at hc_eq
  have hF₀_eq : F₀ = fun _ ↦ c := hf_m0.symm.trans hc_eq
  have hfreq_A : expFreqSet q A = {-w} := by
    have h := expFreqSet_coeff_eq_neg_singleton_of_singleton hf_ep.isExpPoly hf_tr hA hA_tr
      hB_diff hode hTB (w := w) (by simpa [hf_ord] using hfreq_f)
    simpa [hf_ord] using h
  obtain ⟨w_min, hw_min, w_max, hw_max, -, -, -, hB_id, hmax_id⟩ :=
    exists_extremal_expFreq_equations_of_secondOrderODE hf_ep.isExpPoly hf_tr hA hA_tr
      hB_diff hode hTB
  rw [hf_ord, hfreq_f, Finset.mem_singleton] at hw_min hw_max
  rw [hf_ord, hw_min] at hB_id
  rw [hf_ord, hw_max] at hmax_id
  let A₀ : ℂ → ℂ := expMultiplier q A 0
  let A₁ : ℂ → ℂ := expMultiplier q A (-w)
  let G₁ : ℂ → ℂ := expMultiplier q (deriv f) w
  let H₁ : ℂ → ℂ := expMultiplier q (deriv (deriv f)) w
  have hA₀_ep : IsExpPolyOfOrderLe (q - 1) A₀ := isExpPolyOfOrderLe_expMultiplier hq hA_ep 0
  have hA₁_ep : IsExpPolyOfOrderLe (q - 1) A₁ := isExpPolyOfOrderLe_expMultiplier hq hA_ep (-w)
  have hG₁_ep : IsExpPolyOfOrderLe (q - 1) G₁ := isExpPolyOfOrderLe_expMultiplier hq hf_ep.deriv w
  have hA₁_ne : A₁ ≠ 0 :=
    ((mem_expFreqSet_iff hq).mp (hfreq_A ▸ Finset.mem_singleton_self (-w))).2
  have hG₁_ne : G₁ ≠ 0 :=
    expMultiplier_deriv_ne_zero hq hf_ep (hfreq_f ▸ Finset.mem_singleton_self w)
  have hG₁_eq : ∀ z : ℂ, G₁ z = deriv F₁ z + (q : ℂ) * w * z ^ (q - 1) * F₁ z := fun z ↦ by
    have h := congr_fun (expMultiplier_deriv_of_mem hq hf_ep
      (hfreq_f ▸ Finset.mem_singleton_self w)) z
    simpa [G₁, hf_mw] using h
  have hH₁_eq : ∀ z : ℂ, H₁ z = deriv G₁ z + (q : ℂ) * w * z ^ (q - 1) * G₁ z := fun z ↦ by
    have h := congr_fun (expMultiplier_deriv_of_mem hq hf_ep.deriv
      (by rw [expFreqSet_deriv hq hf_ep, hfreq_f]; exact Finset.mem_singleton_self w)) z
    simpa [H₁, G₁] using h
  have hcB : ∀ z : ℂ, B z = -(c⁻¹ * A₁ z * G₁ z) := fun z ↦ by
    have hz := hB_id z
    rw [congr_fun hc_eq 0] at hz
    change -A₁ z * G₁ z = c * B z at hz
    calc B z = c⁻¹ * (c * B z) := by field_simp [hc0]
      _ = c⁻¹ * (-A₁ z * G₁ z) := by rw [← hz]
      _ = -(c⁻¹ * A₁ z * G₁ z) := by ring
  let h : ℂ → ℂ := fun z ↦ c⁻¹ * A₁ z * F₁ z - A₀ z - (q : ℂ) * w * z ^ (q - 1)
  have hh_diff : Differentiable ℂ h :=
    (((hA₁_ep.differentiable.const_mul c⁻¹).mul hF₁.differentiable).sub
      hA₀_ep.differentiable).sub ((differentiable_pow (q - 1)).const_mul ((q : ℂ) * w))
  have hG₁_ode : ∀ z : ℂ, deriv G₁ z = h z * G₁ z := fun z ↦ by
    have hz := hmax_id z
    change A₀ z * G₁ z + B z * expMultiplier q f w z + H₁ z = 0 at hz
    rw [hcB z, hH₁_eq z, hf_mw] at hz
    dsimp only [h]
    linear_combination hz
  have hG₁_nz : ∀ z : ℂ, G₁ z ≠ 0 := fun z hz ↦
    hG₁_ne (eq_zero_of_deriv_eq_mul_of_exists_zero hG₁_ep.differentiable hh_diff hG₁_ode hz)
  obtain ⟨g, hg_deg, hg_eq⟩ := hG₁_ep.exists_eq_cexp_polynomial_of_ne_zero hG₁_nz
  have hderiv_term : deriv (fun z : ℂ ↦ F₁ z * Complex.exp (w * z ^ q)) =
      fun z ↦ 1 * Complex.exp ((Polynomial.C w * Polynomial.X ^ q + g).eval z) :=
    funext fun z ↦ by
    have hpow : HasDerivAt (fun x : ℂ ↦ w * x ^ q) (w * ((q : ℂ) * z ^ (q - 1))) z :=
      (hasDerivAt_pow q z).const_mul w
    rw [((hF₁.differentiable z).hasDerivAt.fun_mul hpow.cexp).deriv]
    have hexp_sum : (Polynomial.C w * Polynomial.X ^ q + g).eval z = w * z ^ q + g.eval z := by
      simp
    rw [one_mul, hexp_sum, Complex.exp_add, ← hg_eq z, hG₁_eq z]
    ring
  have hq_eq : q = 1 := by
    by_contra hq_ne
    have hq2 : 2 ≤ q := by omega
    let Q : ℂ[X] := Polynomial.C w * Polynomial.X ^ q + g
    have hQ_deg : Q.natDegree = q := by
      have hg_lt : g.natDegree < (Polynomial.C w * Polynomial.X ^ q).natDegree := by
        rw [Polynomial.natDegree_C_mul_X_pow q w hw]; omega
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hg_lt).trans
        (Polynomial.natDegree_C_mul_X_pow q w hw)
    have hterm_ep : IsExpPoly (fun z ↦ F₁ z * Complex.exp (w * z ^ q)) :=
      ((hF₁.mono (Nat.sub_le q 1)).mul (isExpPolyOfOrderLe_cexp_mul_pow w le_rfl)).isExpPoly
    exact not_isExpPoly_of_hasDerivAt_cexp_poly one_ne_zero (hQ_deg.symm ▸ hq2)
      hderiv_term hterm_ep
  subst hq_eq
  simp only [Nat.sub_self] at hF₀ hF₁ hA₀_ep hA₁_ep hG₁_ep hg_deg
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul] at hG₁_eq hG₁_ode
  have hg_const : g = Polynomial.C (g.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hg_deg)
  let d₀ : ℂ := Complex.exp (g.coeff 0)
  have hG₁_const : G₁ = fun _ ↦ d₀ := funext fun z ↦ by rw [hg_eq z, hg_const, Polynomial.eval_C]
  obtain ⟨F₁_poly, hF₁_poly⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp hF₁
  have hF₁_poly_eq : F₁_poly.derivative + Polynomial.C w * F₁_poly = Polynomial.C d₀ :=
    Polynomial.funext fun z ↦ by
      have hdF : deriv F₁ z = F₁_poly.derivative.eval z := by
        rw [hF₁_poly, Polynomial.deriv]
      have hz := hG₁_eq z
      rw [hG₁_const, hdF, hF₁_poly] at hz
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hz.symm
  have hF₁_deg0 : F₁_poly.natDegree = 0 := by
    by_contra hdeg
    have hlt : F₁_poly.derivative.natDegree < (Polynomial.C w * F₁_poly).natDegree := by
      rw [Polynomial.natDegree_C_mul hw]
      exact Polynomial.natDegree_derivative_lt hdeg
    have hdeg_sum : (F₁_poly.derivative + Polynomial.C w * F₁_poly).natDegree =
        F₁_poly.natDegree := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_C_mul hw]
    rw [hF₁_poly_eq, Polynomial.natDegree_C] at hdeg_sum
    exact hdeg hdeg_sum.symm
  let b : ℂ := F₁_poly.coeff 0
  have hF₁_const : F₁ = fun _ ↦ b := funext fun z ↦ by
    rw [hF₁_poly, Polynomial.eq_C_of_natDegree_eq_zero hF₁_deg0]
    simp [b]
  have hb0 : b ≠ 0 := fun hb ↦ hF₁_ne (funext fun z ↦ by simp [congr_fun hF₁_const z, hb])
  have hG₁_wb : ∀ z : ℂ, G₁ z = w * b := fun z ↦ by
    have hd0 : deriv F₁ z = 0 := by rw [hF₁_const]; exact deriv_const z b
    simpa [hF₁_const, hd0] using hG₁_eq z
  obtain ⟨P, hA₁_poly⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp hA₁_ep
  have hP0 : P ≠ 0 := fun h0 ↦ hA₁_ne (by simp [hA₁_poly, h0]; rfl)
  have hA₀_eq : ∀ z : ℂ, A₀ z = (b / c) * P.eval z - w := fun z ↦ by
    have hdG0 : deriv G₁ z = 0 := by rw [hG₁_const]; exact deriv_const z d₀
    have hdz := hG₁_ode z
    rw [hdG0] at hdz
    have hh0 : h z = 0 := (mul_eq_zero.mp hdz.symm).resolve_right (hG₁_nz z)
    dsimp only [h] at hh0
    rw [hA₁_poly, hF₁_const] at hh0
    calc A₀ z = c⁻¹ * P.eval z * b - w := by linear_combination -hh0
      _ = (b / c) * P.eval z - w := by ring
  have hA_eq : ∀ z : ℂ, A z = (b / c) * P.eval z - w + P.eval z * Complex.exp (-w * z) :=
    fun z ↦ by
      have hs := sum_expMultiplier_mul_cexp 1 hA z
      rw [hfreq_A, Finset.sum_singleton] at hs
      change A₀ z + A₁ z * Complex.exp (-w * z ^ 1) = A z at hs
      rw [← hs, hA₀_eq z, hA₁_poly, pow_one]
  have hB_eq : ∀ z : ℂ, B z = -(w * b / c) * P.eval z := fun z ↦ by
    rw [hcB z, hA₁_poly, hG₁_wb z]; ring
  refine ⟨rfl, c, b, hc0, hb0, P, hP0, ?_, hA_eq, hB_eq⟩
  intro z
  rw [hf_eq z, hF₀_eq, hF₁_const, pow_one]

/-! ### 4. Theorem A (`\label{second.theorem}`) and Frei `m = 1` Specialization -/

/-- **Theorem A(a)** (`\label{second.theorem}`(a), `main.tex:259-265`): if `f, A, B` are
exponential polynomials with `f` transcendental and `ρ(B) < ρ(A)` solving `f'' + A f' + B f = 0`,
then `f` and `A` are dual exponential polynomials of the same order and the degree-`0` multiplier
of `f` is a nonzero constant. -/
theorem dual_of_secondOrderODE_nevanlinnaOrder_lt {A B f : ℂ → ℂ} (hf : IsExpPoly f)
    (hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hB : IsExpPoly B)
    (hode : IsSecondOrderLinearODESolution A B f)
    (hord : ValueDistribution.nevanlinnaOrder B < ValueDistribution.nevanlinnaOrder A) :
    AreDualExpPoly f A ∧ exactExpOrder f = exactExpOrder A ∧
      (∃ c : ℂ, c ≠ 0 ∧ expMultiplier (exactExpOrder f) f 0 = fun _ ↦ c) := by
  rw [nevanlinnaOrder_eq_exactExpOrder hB, nevanlinnaOrder_eq_exactExpOrder hA,
    Nat.cast_lt] at hord
  have hA_tr : 1 ≤ exactExpOrder A := by omega
  have hTB := characteristic_isLittleO_of_exactExpOrder_lt hB hA hord
  obtain ⟨hord_eq, hdual, hc, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr
      hB.differentiable hode hTB
  exact ⟨hdual, hord_eq, hc⟩

/-- **Theorem A(b)** (`\label{second.theorem}`(b), `main.tex:267-271`): if in addition
`ρ(A f') < exactExpOrder f`, then `exactExpOrder f = 1` and
`A(z) = a exp (-w z)`, `B(z) = -w ^ 2`, `f(z) = c * (1 + (w / a) exp (w z))`. -/
theorem order_one_of_secondOrderODE_nevanlinnaOrder_mul_deriv_lt {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f) (hA : IsExpPoly A) (hB : IsExpPoly B)
    (hode : IsSecondOrderLinearODESolution A B f)
    (hord : ValueDistribution.nevanlinnaOrder B < ValueDistribution.nevanlinnaOrder A)
    (hAdf : ValueDistribution.nevanlinnaOrder (fun z ↦ A z * deriv f z) <
      (exactExpOrder f : ℝ≥0∞)) :
    exactExpOrder f = 1 ∧ ∃ w a c : ℂ, w ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧
      (∀ z : ℂ, A z = a * Complex.exp (-w * z)) ∧
      (∀ z : ℂ, B z = -w ^ 2) ∧
      (∀ z : ℂ, f z = c * (1 + (w / a) * Complex.exp (w * z))) := by
  have hord_exp := hord
  rw [nevanlinnaOrder_eq_exactExpOrder hB, nevanlinnaOrder_eq_exactExpOrder hA,
    Nat.cast_lt] at hord_exp
  have hA_tr : 1 ≤ exactExpOrder A := by omega
  have hTB := characteristic_isLittleO_of_exactExpOrder_lt hB hA hord_exp
  have hAdf_ep : IsExpPoly (fun z ↦ A z * deriv f z) := hA.mul hf.deriv
  rw [nevanlinnaOrder_eq_exactExpOrder hAdf_ep, Nat.cast_lt] at hAdf
  have hAdf_le : IsExpPolyOfOrderLe (exactExpOrder f - 1) (fun z ↦ A z * deriv f z) :=
    (exactExpOrder_le_iff hAdf_ep).mp (by omega)
  obtain ⟨hA0, w, hw0, hfreq⟩ :=
    expMultiplier_zero_and_singleton_of_order_mul_deriv_lt hf hf_tr hA hA_tr
      hB.differentiable hode hTB hAdf_le
  let q := exactExpOrder f
  have hf_ep : IsExpPolyOfOrderLe q f := isExpPolyOfOrderLe_exactExpOrder hf
  have hF₀_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q f 0) :=
    isExpPolyOfOrderLe_expMultiplier hf_tr hf_ep 0
  have hF₁_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q f w) :=
    isExpPolyOfOrderLe_expMultiplier hf_tr hf_ep w
  have hF₁_ne : expMultiplier q f w ≠ 0 :=
    ((mem_expFreqSet_iff hf_tr).mp (hfreq ▸ Finset.mem_singleton_self w)).2
  have hf_sum : ∀ z : ℂ,
      f z = expMultiplier q f 0 z + expMultiplier q f w z * Complex.exp (w * z ^ q) := fun z ↦ by
    have hs := sum_expMultiplier_mul_cexp q hf z
    rw [hfreq, Finset.sum_singleton] at hs
    exact hs.symm
  obtain ⟨hq1, c, b, hc0, hb0, P, hP0, hf_form, hA_form, hB_form⟩ :=
    order_one_and_forms_of_singleTerm_secondOrderODE hf_tr hw0 hF₀_ep hF₁_ep hF₁_ne hf_sum
      hA hA_tr hB.differentiable hode hTB
  have hA_W0 : (0 : ℂ) ∉ ({-w} : Finset ℂ) := by simpa using (neg_ne_zero.mpr hw0).symm
  have hA_P0 : ∀ z : ℂ, (b / c) * P.eval z - w = 0 := fun z ↦ by
    have hA_m := (eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := A) (W := {-w})
      hA_W0 (isExpPolyOfOrderLe_polynomial_eval 0 ((Polynomial.C (b / c)) * P - Polynomial.C w))
      (fun _ _ ↦ isExpPolyOfOrderLe_polynomial_eval 0 P)
      (fun _ _ h0 ↦ hP0 (Polynomial.funext fun z ↦ by simpa using congr_fun h0 z))
      fun x ↦ by
        rw [Finset.sum_singleton, pow_one]
        simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hA_form x).2.2.1
    rw [hq1] at hA0
    have hz := congr_fun (hA0.symm.trans hA_m) z
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hz.symm
  have hP_val : ∀ z : ℂ, P.eval z = w * c / b := fun z ↦ by
    calc P.eval z = (c / b) * ((b / c) * P.eval z) := by field_simp [hb0, hc0]
      _ = (c / b) * w := by rw [sub_eq_zero.mp (hA_P0 z)]
      _ = w * c / b := by ring
  let a : ℂ := w * c / b
  refine ⟨hq1, w, a, c, hw0, div_ne_zero (mul_ne_zero hw0 hc0) hb0, hc0, ?_, ?_, ?_⟩
  · intro z
    rw [hA_form z, hA_P0 z, zero_add, hP_val z]
  · intro z
    rw [hB_form z, hP_val z]
    field_simp [hb0, hc0]
  · intro z
    rw [hf_form z]
    dsimp only [a]
    field_simp [hw0, hb0, hc0]

/-- Frei `m = 1` specialization (`main.tex:275-276`): with `a = c = w = 1`, Theorem A(b)'s
normal form reduces directly to Frei's `m = 1` equation and `freiSolution 1`. -/
theorem freiSolution_one_eq_theoremA_specialization :
    (∀ z : ℂ, Complex.exp (-z) = 1 * Complex.exp (-(1 : ℂ) * z)) ∧
      (-(1 : ℂ) ^ 2 = -((1 : ℕ) : ℂ) ^ 2) ∧
      (∀ z : ℂ, freiSolution 1 z = 1 * (1 + ((1 : ℂ) / 1) * Complex.exp (1 * z))) ∧
      IsSecondOrderLinearODESolution (fun z ↦ 1 * Complex.exp (-(1 : ℂ) * z))
        (fun _ ↦ -(1 : ℂ) ^ 2) (freiSolution 1) := by
  refine ⟨fun z ↦ by simp, by simp, fun z ↦ by simp [freiSolution_apply], ?_⟩
  have hA : (fun z : ℂ ↦ 1 * Complex.exp (-(1 : ℂ) * z)) = fun z ↦ Complex.exp (-z) :=
    funext fun z ↦ by simp
  have hB : (fun _ : ℂ ↦ -(1 : ℂ) ^ 2) = fun _ ↦ -((1 : ℕ) : ℂ) ^ 2 := funext fun _ ↦ by simp
  rw [hA, hB]
  exact isSecondOrderLinearODESolution_freiSolution 1

/-! ### 5. Proposition 3.3 and Remark 3.4(a) -/

private lemma norm_log_deriv_two_le {F : ℂ → ℂ} {q : ℕ} (hq2 : 2 ≤ q) {C r : ℝ} (hC : 0 < C)
    (hr1 : 1 ≤ r) {hs : List (ℂ → ℂ)} {z : ℂ} (hF_ord : exactExpOrder F ≤ q - 1)
    (hdF_ord : exactExpOrder (deriv F) ≤ q - 1) (hF_mem : F ∈ hs)
    (hdF_mem : deriv F = 0 ∨ deriv F ∈ hs)
    (hlist : ∀ h ∈ hs, h z ≠ 0 ∧ Real.exp (-C * r ^ exactExpOrder h - C) ≤ ‖h z‖ ∧
      ‖deriv h z / h z‖ ≤ C * r ^ ((exactExpOrder h : ℤ) - 1)) :
    F z ≠ 0 ∧ ‖deriv F z / F z‖ ≤ C * r ^ (q - 2) ∧
      ‖deriv (deriv F) z / F z‖ ≤ C ^ 2 * r ^ (2 * q - 4) := by
  have hrpow_le : ∀ {n : ℕ}, n ≤ q - 1 → r ^ ((n : ℤ) - 1) ≤ r ^ (q - 2) := fun {n} hn ↦ by
    have hexp : (((n : ℤ) - 1 : ℤ) : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by
      have hnat : n ≤ (q - 2) + 1 := by omega
      have hreal : (n : ℝ) ≤ ((q - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    simpa only [Real.rpow_intCast, Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hr1 hexp
  obtain ⟨hFz, -, hF_log⟩ := hlist F hF_mem
  have hF_q : ‖deriv F z / F z‖ ≤ C * r ^ (q - 2) :=
    hF_log.trans (mul_le_mul_of_nonneg_left (hrpow_le hF_ord) hC.le)
  refine ⟨hFz, hF_q, ?_⟩
  rcases hdF_mem with hd0 | hd_mem
  · have hd0z : deriv (deriv F) z = 0 := by rw [hd0]; exact deriv_const z (0 : ℂ)
    simp only [hd0z, zero_div, norm_zero]
    positivity
  · obtain ⟨hdFz, -, hdF_log⟩ := hlist (deriv F) hd_mem
    have hdF_q : ‖deriv (deriv F) z / deriv F z‖ ≤ C * r ^ (q - 2) :=
      hdF_log.trans (mul_le_mul_of_nonneg_left (hrpow_le hdF_ord) hC.le)
    rw [show deriv (deriv F) z / F z = (deriv (deriv F) z / deriv F z) * (deriv F z / F z) by
      field_simp [hdFz, hFz], norm_mul]
    calc ‖deriv (deriv F) z / deriv F z‖ * ‖deriv F z / F z‖
        ≤ (C * r ^ (q - 2)) * (C * r ^ (q - 2)) :=
          mul_le_mul hdF_q hF_q (norm_nonneg _) (by positivity)
      _ = C ^ 2 * r ^ (2 * q - 4) := by
          rw [mul_mul_mul_comm, ← sq, ← pow_add, show (q - 2) + (q - 2) = 2 * q - 4 by omega]

/-- **Proposition 3.3, Part 1** (`\label{polynomials-lemma}`, `main.tex:676-713`): under the
assumptions of Theorem 3.1, the degree-`0` multiplier `expMultiplier (exactExpOrder f) A 0` is a
polynomial if and only if `B` is a polynomial. -/
theorem expMultiplier_zero_isPolynomial_iff_isPolynomial_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤) :
    (∃ P : ℂ[X], expMultiplier (exactExpOrder f) A 0 = P.eval) ↔
      (∃ Q : ℂ[X], B = Q.eval) := by
  classical
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hord_eq, -, -, hB_ep, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hA_ord : exactExpOrder A = q := hord_eq.symm
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  have hA₀_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q A 0) :=
    isExpPolyOfOrderLe_expMultiplier hq hA_ep 0
  rcases Nat.eq_or_lt_of_le hq with hq1 | hq2
  · have hq0 : q - 1 = 0 := by omega
    rw [hq0] at hA₀_ep hB_ep
    simp only [isExpPolyOfOrderLe_zero_iff_exists_polynomial] at hA₀_ep hB_ep
    exact ⟨fun _ ↦ hB_ep, fun _ ↦ hA₀_ep⟩
  · have hq2' : 2 ≤ q := hq2
    obtain ⟨_, _, w_max, hw_max, hminmax, _, _, _, _⟩ :=
      exists_extremal_expFreq_equations_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
    have hw_max_ne : w_max ≠ 0 := Finset.ne_of_mem_erase hw_max
    let F_m : ℂ → ℂ := expMultiplier q f w_max
    let A₀ : ℂ → ℂ := expMultiplier q A 0
    have hFm_ep : IsExpPolyOfOrderLe (q - 1) F_m :=
      isExpPolyOfOrderLe_expMultiplier hq (isExpPolyOfOrderLe_exactExpOrder hf) w_max
    have hFm_ne : F_m ≠ 0 := ((mem_expFreqSet_iff hq).mp hw_max).2
    have hFm_ord_le : exactExpOrder F_m ≤ q - 1 := exactExpOrder_le_of_isExpPolyOfOrderLe hFm_ep
    have hFm_d_ord_le : exactExpOrder (deriv F_m) ≤ q - 1 :=
      exactExpOrder_le_of_isExpPolyOfOrderLe hFm_ep.deriv
    have hFm_ode := (isSecondOrderLinearODESolution_iff _ _ _).mp
      (maximal_expMultiplier_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
        hw_max (fun w hw ↦ (hminmax w hw).2))
    let hs : List (ℂ → ℂ) := if deriv F_m = 0 then [F_m] else [F_m, deriv F_m]
    have hhs_ep : ∀ h ∈ hs, IsExpPoly h := fun h hh ↦ by
      dsimp only [hs] at hh
      split_ifs at hh <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      · exact hh ▸ hFm_ep.isExpPoly
      · rcases hh with rfl | rfl <;> [exact hFm_ep.isExpPoly; exact hFm_ep.deriv.isExpPoly]
    have hhs_ne : ∀ h ∈ hs, h ≠ 0 := fun h hh ↦ by
      dsimp only [hs] at hh
      split_ifs at hh with hd0 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      · exact hh ▸ hFm_ne
      · rcases hh with rfl | rfl <;> [exact hFm_ne; exact hd0]
    have hFm_mem : F_m ∈ hs := by dsimp only [hs]; split_ifs <;> simp
    have hdFm_mem : deriv F_m = 0 ∨ deriv F_m ∈ hs := by
      by_cases hd0 : deriv F_m = 0 <;> simp [hs, hd0]
    constructor
    · rintro ⟨P₀, hP₀⟩
      by_contra hB_not
      have hB_tr : 1 ≤ exactExpOrder B := by
        by_contra! hlt
        exact hB_not ((exactExpOrder_eq_zero_iff hB_ep.isExpPoly).mp (Nat.lt_one_iff.mp hlt))
      obtain ⟨θ, δ, hδ_pos, C, hC_pos, R₀, hR₀, hray⟩ :=
        exists_ray_blowup_and_list_asymptotic hB_tr
          (isExpPolyOfOrderLe_exactExpOrder hB_ep.isExpPoly) rfl hs hhs_ep hhs_ne
      let P_rem : ℂ[X] :=
        Polynomial.C (2 * (q : ℂ) * w_max) * Polynomial.X ^ (q - 1) + P₀
      let Q_rem : ℂ[X] :=
        Polynomial.C ((q : ℂ) * w_max) * Polynomial.X ^ (q - 1) * P₀ +
          Polynomial.C ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max) * Polynomial.X ^ (q - 2) +
          Polynomial.C (((q : ℂ) * w_max) ^ 2) * Polynomial.X ^ (2 * q - 2)
      obtain ⟨CP, hCP_pos, hCP⟩ := exists_poly_norm_bound P_rem
      obtain ⟨CQ, hCQ_pos, hCQ⟩ := exists_poly_norm_bound Q_rem
      let M : ℕ := max (2 * q - 4 + 1) (max (P_rem.natDegree + (q - 2)) Q_rem.natDegree)
      let K : ℝ := C ^ 2 + CP * C + CQ + 1
      refine not_exp_le_const_mul_pow one_pos hδ_pos (by positivity : 0 < K) (M := M)
        (R₀ := R₀) fun r hr ↦ ?_
      have hr1 : 1 ≤ r := hR₀.trans hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hzr : ‖z‖ = r := by
        simp [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      obtain ⟨-, hB_lo, -, hlist⟩ := hray r hr
      obtain ⟨hFmz, hFm_log_q, hFdm_log_q⟩ :=
        norm_log_deriv_two_le hq2' hC_pos hr1 hFm_ord_le hFm_d_ord_le hFm_mem hdFm_mem hlist
      have hBz_eq : B z = -(deriv (deriv F_m) z / F_m z + P_rem.eval z * (deriv F_m z / F_m z) +
          Q_rem.eval z) := by
        have hode_z : deriv (deriv F_m) z +
            (2 * (q : ℂ) * w_max * z ^ (q - 1) + A₀ z) * deriv F_m z +
            ((q : ℂ) * w_max * z ^ (q - 1) * A₀ z +
              (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
              ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + B z) * F_m z = 0 := hFm_ode z
        have hA₀z : A₀ z = P₀.eval z := congr_fun hP₀ z
        have hP_eval : P_rem.eval z = 2 * (q : ℂ) * w_max * z ^ (q - 1) + A₀ z := by
          simp [P_rem, hA₀z]
        have hQ_eval : Q_rem.eval z = (q : ℂ) * w_max * z ^ (q - 1) * A₀ z +
            (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
            ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 := by
          have hexp : 2 * q - 2 = (q - 1) * 2 := by omega
          simp only [Q_rem, hexp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, hA₀z]
          ring
        have hFmz' : F_m z ≠ 0 := hFmz
        rw [hP_eval, hQ_eval]
        field_simp [hFmz']
        linear_combination hode_z
      have hexp_le_B : 1 * Real.exp (δ * r) ≤ ‖B z‖ := by
        rw [one_mul]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_self_pow₀ hr1 (by omega : exactExpOrder B ≠ 0)) hδ_pos.le)).trans hB_lo
      have hB_up : ‖B z‖ ≤ K * r ^ M := by
        rw [hBz_eq, norm_neg]
        have h1 : ‖deriv (deriv F_m) z / F_m z‖ ≤ C ^ 2 * r ^ M :=
          hFdm_log_q.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1 (by omega : 2 * q - 4 ≤ M)) (sq_nonneg C))
        have h2 : ‖P_rem.eval z * (deriv F_m z / F_m z)‖ ≤ CP * C * r ^ M := by
          rw [norm_mul]
          calc ‖P_rem.eval z‖ * ‖deriv F_m z / F_m z‖
              ≤ (CP * r ^ P_rem.natDegree) * (C * r ^ (q - 2)) :=
                mul_le_mul (hCP r hr1 z hzr) hFm_log_q (norm_nonneg _) (by positivity)
            _ = (CP * C) * r ^ (P_rem.natDegree + (q - 2)) := by
                rw [mul_mul_mul_comm, ← pow_add]
            _ ≤ (CP * C) * r ^ M := mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hr1 (by omega : P_rem.natDegree + (q - 2) ≤ M)) (by positivity)
        have h3 : ‖Q_rem.eval z‖ ≤ CQ * r ^ M :=
          (hCQ r hr1 z hzr).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1 (by omega : Q_rem.natDegree ≤ M)) hCQ_pos.le)
        calc ‖deriv (deriv F_m) z / F_m z + P_rem.eval z * (deriv F_m z / F_m z) + Q_rem.eval z‖
            ≤ ‖deriv (deriv F_m) z / F_m z‖ + ‖P_rem.eval z * (deriv F_m z / F_m z)‖ +
              ‖Q_rem.eval z‖ := norm_add₃_le
          _ ≤ C ^ 2 * r ^ M + CP * C * r ^ M + CQ * r ^ M := add_le_add (add_le_add h1 h2) h3
          _ ≤ K * r ^ M := by dsimp only [K]; nlinarith [pow_nonneg hr_pos.le M]
      exact hexp_le_B.trans hB_up
    · rintro ⟨Q₀, hQ₀⟩
      by_contra hA₀_not
      have hA₀_tr : 1 ≤ exactExpOrder A₀ := by
        by_contra! hlt
        exact hA₀_not ((exactExpOrder_eq_zero_iff hA₀_ep.isExpPoly).mp (Nat.lt_one_iff.mp hlt))
      obtain ⟨θ, δ, hδ_pos, C, hC_pos, R₀, hR₀, hray⟩ :=
        exists_ray_blowup_and_list_asymptotic hA₀_tr
          (isExpPolyOfOrderLe_exactExpOrder hA₀_ep.isExpPoly) rfl hs hhs_ep hhs_ne
      let a_coeff : ℝ := (q : ℝ) * ‖w_max‖ / 2
      have ha_pos : 0 < a_coeff := by
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        have hw_pos : 0 < ‖w_max‖ := norm_pos_iff.mpr hw_max_ne
        dsimp only [a_coeff]; positivity
      let R₁ : ℝ := max R₀ (2 * C / ((q : ℝ) * ‖w_max‖))
      let Q_poly : ℂ[X] :=
        Polynomial.C ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max) * Polynomial.X ^ (q - 2) +
          Polynomial.C (((q : ℂ) * w_max) ^ 2) * Polynomial.X ^ (2 * q - 2) + Q₀
      obtain ⟨CQ, hCQ_pos, hCQ⟩ := exists_poly_norm_bound Q_poly
      let M : ℕ := max (2 * q - 4 + 1) (max (2 * q - 3) Q_poly.natDegree)
      let K : ℝ := C ^ 2 + 2 * (q : ℝ) * ‖w_max‖ * C + CQ + 1
      refine not_exp_le_const_mul_pow ha_pos hδ_pos (by positivity : 0 < K) (M := M)
        (R₀ := R₁) fun r hr ↦ ?_
      have hr_R₀ : R₀ ≤ r := (le_max_left _ _).trans hr
      have hr_bd : 2 * C / ((q : ℝ) * ‖w_max‖) ≤ r := (le_max_right _ _).trans hr
      have hr1 : 1 ≤ r := hR₀.trans hr_R₀
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hzr : ‖z‖ = r := by
        simp [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      obtain ⟨-, hA₀_lo, -, hlist⟩ := hray r hr_R₀
      obtain ⟨hFmz, hFm_log_q, hFdm_log_q⟩ :=
        norm_log_deriv_two_le hq2' hC_pos hr1 hFm_ord_le hFm_d_ord_le hFm_mem hdFm_mem hlist
      have hfac_lo : a_coeff ≤ ‖(q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z‖ := by
        have hqw_norm : ‖(q : ℂ) * w_max * z ^ (q - 1)‖ = (q : ℝ) * ‖w_max‖ * r ^ (q - 1) := by
          rw [norm_mul, norm_mul, norm_pow, hzr, Complex.norm_natCast]
        have hC_le : C * r ^ (q - 2) ≤ a_coeff * r ^ (q - 1) := by
          have hpow_eq : r ^ (q - 1) = r * r ^ (q - 2) := by
            rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
          have hqw_pos : 0 < (q : ℝ) * ‖w_max‖ := by positivity
          have hr_mul : C ≤ a_coeff * r := by
            dsimp only [a_coeff]
            have h1 := mul_le_mul_of_nonneg_left hr_bd hqw_pos.le
            rw [mul_div_cancel₀ _ hqw_pos.ne'] at h1
            linarith
          rw [hpow_eq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hr_mul (pow_nonneg hr_pos.le _)
        calc a_coeff ≤ a_coeff * r ^ (q - 1) :=
              le_mul_of_one_le_right ha_pos.le (one_le_pow₀ hr1)
          _ = (q : ℝ) * ‖w_max‖ * r ^ (q - 1) - a_coeff * r ^ (q - 1) := by
              dsimp only [a_coeff]; ring
          _ ≤ ‖(q : ℂ) * w_max * z ^ (q - 1)‖ - ‖deriv F_m z / F_m z‖ := by
              rw [hqw_norm]; exact sub_le_sub_left (hFm_log_q.trans hC_le) _
          _ ≤ ‖(q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z‖ := by
              have htri :=
                norm_sub_norm_le ((q : ℂ) * w_max * z ^ (q - 1)) (-(deriv F_m z / F_m z))
              rwa [norm_neg, sub_neg_eq_add] at htri
      have hA_eq : A₀ z * ((q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z) =
          -(deriv (deriv F_m) z / F_m z +
            2 * (q : ℂ) * w_max * z ^ (q - 1) * (deriv F_m z / F_m z) + Q_poly.eval z) := by
        have hode_z : deriv (deriv F_m) z +
            (2 * (q : ℂ) * w_max * z ^ (q - 1) + A₀ z) * deriv F_m z +
            ((q : ℂ) * w_max * z ^ (q - 1) * A₀ z +
              (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
              ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + B z) * F_m z = 0 := hFm_ode z
        have hQ_eval : Q_poly.eval z =
            (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
              ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + B z := by
          have hexp : 2 * q - 2 = (q - 1) * 2 := by omega
          simp only [Q_poly, hexp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, hQ₀]
          ring
        have hFmz' : F_m z ≠ 0 := hFmz
        rw [hQ_eval]
        field_simp [hFmz']
        linear_combination hode_z
      have hlo_lhs : a_coeff * Real.exp (δ * r) ≤
          ‖A₀ z * ((q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z)‖ := by
        rw [norm_mul]
        have hrexp : Real.exp (δ * r) ≤ ‖A₀ z‖ :=
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (le_self_pow₀ hr1 (by omega : exactExpOrder A₀ ≠ 0)) hδ_pos.le)).trans hA₀_lo
        calc a_coeff * Real.exp (δ * r)
            ≤ a_coeff * ‖A₀ z‖ := mul_le_mul_of_nonneg_left hrexp ha_pos.le
          _ ≤ ‖(q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z‖ * ‖A₀ z‖ :=
              mul_le_mul_of_nonneg_right hfac_lo (norm_nonneg _)
          _ = ‖A₀ z‖ * ‖(q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z‖ := mul_comm _ _
      have hup_rhs :
          ‖A₀ z * ((q : ℂ) * w_max * z ^ (q - 1) + deriv F_m z / F_m z)‖ ≤ K * r ^ M := by
        rw [hA_eq, norm_neg]
        have h1 : ‖deriv (deriv F_m) z / F_m z‖ ≤ C ^ 2 * r ^ M :=
          hFdm_log_q.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1 (by omega : 2 * q - 4 ≤ M)) (sq_nonneg C))
        have h2 : ‖2 * (q : ℂ) * w_max * z ^ (q - 1) * (deriv F_m z / F_m z)‖ ≤
            (2 * (q : ℝ) * ‖w_max‖ * C) * r ^ M := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hzr, Complex.norm_natCast,
            show ‖(2 : ℂ)‖ = 2 by norm_num]
          calc 2 * (q : ℝ) * ‖w_max‖ * r ^ (q - 1) * ‖deriv F_m z / F_m z‖
              ≤ (2 * (q : ℝ) * ‖w_max‖ * r ^ (q - 1)) * (C * r ^ (q - 2)) :=
                mul_le_mul_of_nonneg_left hFm_log_q (by positivity)
            _ = (2 * (q : ℝ) * ‖w_max‖ * C) * r ^ (2 * q - 3) := by
                rw [mul_mul_mul_comm, ← pow_add, show (q - 1) + (q - 2) = 2 * q - 3 by omega]
            _ ≤ (2 * (q : ℝ) * ‖w_max‖ * C) * r ^ M :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hr1 (by omega : 2 * q - 3 ≤ M)) (by positivity)
        have h3 : ‖Q_poly.eval z‖ ≤ CQ * r ^ M :=
          (hCQ r hr1 z hzr).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1 (by omega : Q_poly.natDegree ≤ M)) hCQ_pos.le)
        calc ‖deriv (deriv F_m) z / F_m z +
              2 * (q : ℂ) * w_max * z ^ (q - 1) * (deriv F_m z / F_m z) + Q_poly.eval z‖
            ≤ ‖deriv (deriv F_m) z / F_m z‖ +
              ‖2 * (q : ℂ) * w_max * z ^ (q - 1) * (deriv F_m z / F_m z)‖ + ‖Q_poly.eval z‖ :=
              norm_add₃_le
          _ ≤ C ^ 2 * r ^ M + (2 * (q : ℝ) * ‖w_max‖ * C) * r ^ M + CQ * r ^ M :=
              add_le_add (add_le_add h1 h2) h3
          _ ≤ K * r ^ M := by dsimp only [K]; nlinarith [pow_nonneg hr_pos.le M]
      exact hlo_lhs.trans hup_rhs

/-- **Proposition 3.3, Part 2** (`\label{polynomials-lemma}`, `main.tex:678-680, 714-718`): if
the multipliers of `f` and `A` are all constant functions, then `exactExpOrder f = 1` and `B` is
a constant function. -/
theorem order_one_and_const_of_const_expMultipliers_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤)
    (hf_const : ∀ w ∈ insert 0 (expFreqSet (exactExpOrder f) f),
      ∃ a : ℂ, expMultiplier (exactExpOrder f) f w = fun _ ↦ a)
    (hA_const : ∀ ν ∈ insert 0 (expFreqSet (exactExpOrder f) A),
      ∃ a : ℂ, expMultiplier (exactExpOrder f) A ν = fun _ ↦ a) :
    exactExpOrder f = 1 ∧ ∃ b₀ : ℂ, B = fun _ ↦ b₀ := by
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hord_eq, -, ⟨c, hc0, hc_eq⟩, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  obtain ⟨w_min, hw_min, w_max, hw_max, hminmax, hneg_min, -, hB_id, -⟩ :=
    exists_extremal_expFreq_equations_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hf_ep : IsExpPolyOfOrderLe q f := isExpPolyOfOrderLe_exactExpOrder hf
  obtain ⟨f_min, hf_min⟩ := hf_const w_min (Finset.mem_insert_of_mem hw_min)
  obtain ⟨f_max, hf_max⟩ := hf_const w_max (Finset.mem_insert_of_mem hw_max)
  obtain ⟨a₀, ha₀⟩ := hA_const 0 (Finset.mem_insert_self 0 _)
  obtain ⟨a₁, ha₁⟩ := hA_const (-w_min) (Finset.mem_insert_of_mem hneg_min)
  have hf_max_ne : f_max ≠ 0 := fun h0 ↦
    ((mem_expFreqSet_iff hq).mp hw_max).2 (by rw [hf_max, h0]; rfl)
  have hw_max_ne : w_max ≠ 0 := Finset.ne_of_mem_erase hw_max
  have hG_min : ∀ z : ℂ,
      expMultiplier q (deriv f) w_min z = (q : ℂ) * w_min * z ^ (q - 1) * f_min := fun z ↦ by
    have h := congr_fun (expMultiplier_deriv_of_mem hq hf_ep hw_min) z
    have hd0 : deriv (expMultiplier q f w_min) z = 0 := by
      rw [hf_min]; exact deriv_const z f_min
    dsimp only [q] at h
    rw [hd0, hf_min, zero_add] at h
    exact h
  let C_B : ℂ := -(a₁ * (q : ℂ) * w_min * f_min) / c
  have hB_pow : ∀ z : ℂ, B z = C_B * z ^ (q - 1) := fun z ↦ by
    have hz := hB_id z
    rw [congr_fun hc_eq 0, ha₁, hG_min z] at hz
    dsimp only [C_B]
    calc B z = (c * B z) / c := by field_simp [hc0]
      _ = (-a₁ * ((q : ℂ) * w_min * z ^ (q - 1) * f_min)) / c := by rw [← hz]
      _ = -(a₁ * (q : ℂ) * w_min * f_min) / c * z ^ (q - 1) := by ring
  have hFm_ode := (isSecondOrderLinearODESolution_iff _ _ _).mp
    (maximal_expMultiplier_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
      hw_max (fun w hw ↦ (hminmax w hw).2))
  have hQ_zero : ∀ z : ℂ,
      ((q : ℂ) * w_max * a₀ + C_B) * z ^ (q - 1) +
        ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max) * z ^ (q - 2) +
        ((q : ℂ) ^ 2 * w_max ^ 2) * z ^ (2 * q - 2) = 0 := fun z ↦ by
    have hz : deriv (deriv (expMultiplier q f w_max)) z +
        (2 * (q : ℂ) * w_max * z ^ (q - 1) + expMultiplier q A 0 z) *
          deriv (expMultiplier q f w_max) z +
        ((q : ℂ) * w_max * z ^ (q - 1) * expMultiplier q A 0 z +
          (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
          ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + B z) *
          expMultiplier q f w_max z = 0 := hFm_ode z
    have hd1 : deriv (expMultiplier q f w_max) = 0 := by
      change expMultiplier q f w_max = fun _ ↦ f_max at hf_max
      rw [hf_max]; ext x; exact deriv_const x f_max
    have hd2 : deriv (deriv (expMultiplier q f w_max)) z = 0 := by
      rw [hd1]; exact deriv_const z (0 : ℂ)
    change expMultiplier q f w_max = fun _ ↦ f_max at hf_max
    change expMultiplier q A 0 = fun _ ↦ a₀ at ha₀
    rw [hd2, hd1, Pi.zero_apply, hf_max, ha₀, hB_pow z] at hz
    have hmul0 : ((q : ℂ) * w_max * z ^ (q - 1) * a₀ +
        (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
        ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + C_B * z ^ (q - 1)) * f_max = 0 := by
      simpa [mul_zero, zero_add] using hz
    have hcoeff0 := (mul_eq_zero.mp hmul0).resolve_right hf_max_ne
    have hexp : 2 * q - 2 = (q - 1) * 2 := by omega
    rw [hexp]
    linear_combination hcoeff0
  let R : ℂ[X] :=
    Polynomial.C ((q : ℂ) * w_max * a₀ + C_B) * Polynomial.X ^ (q - 1) +
      Polynomial.C ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max) * Polynomial.X ^ (q - 2) +
      Polynomial.C ((q : ℂ) ^ 2 * w_max ^ 2) * Polynomial.X ^ (2 * q - 2)
  have hR_zero : R = 0 := Polynomial.funext fun z ↦ by
    simpa [R] using hQ_zero z
  have hq_eq : q = 1 := by
    by_contra hq_ne
    have hq2 : 2 ≤ q := by omega
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * q - 2)) hR_zero
    have hne1 : 2 * q - 2 ≠ q - 1 := by omega
    have hne2 : 2 * q - 2 ≠ q - 2 := by omega
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      hne1, hne2, ↓reduceIte, add_zero, zero_add] at hcoeff
    have hnz : (q : ℂ) ^ 2 * w_max ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 hw_max_ne)
    exact hnz hcoeff
  refine ⟨hq_eq, C_B, funext fun z ↦ ?_⟩
  rw [hB_pow z, hq_eq, Nat.sub_self, pow_zero, mul_one]

/-- **Remark 3.4(a)** (`main.tex:722-723`): under the assumptions of Theorem 3.1, every zero of
the maximal-modulus multiplier `F_m = expMultiplier (exactExpOrder f) f w_max` is simple. -/
theorem simple_zeros_maximal_expMultiplier_of_secondOrderODE {A B f : ℂ → ℂ}
    (hf : IsExpPoly f) (hf_tr : 1 ≤ exactExpOrder f)
    (hA : IsExpPoly A) (hA_tr : 1 ≤ exactExpOrder A)
    (hB_diff : Differentiable ℂ B) (hode : IsSecondOrderLinearODESolution A B f)
    (hTB : ValueDistribution.characteristic B ⊤ =o[atTop]
      ValueDistribution.characteristic A ⊤)
    {w_max : ℂ} (hw_max : w_max ∈ expFreqSet (exactExpOrder f) f)
    (hmax : ∀ w ∈ expFreqSet (exactExpOrder f) f, ‖w‖ ≤ ‖w_max‖) :
    ∀ z₀ : ℂ, expMultiplier (exactExpOrder f) f w_max z₀ = 0 →
      deriv (expMultiplier (exactExpOrder f) f w_max) z₀ ≠ 0 := by
  intro z₀ hz₀ hdz₀
  let q := exactExpOrder f
  have hq : 1 ≤ q := hf_tr
  obtain ⟨hord_eq, -, -, -, -⟩ :=
    exactExpOrder_eq_and_areDualExpPoly_of_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB
  have hA_ord : exactExpOrder A = q := hord_eq.symm
  have hA_ep : IsExpPolyOfOrderLe q A := hA_ord ▸ isExpPolyOfOrderLe_exactExpOrder hA
  have hFm_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q f w_max) :=
    isExpPolyOfOrderLe_expMultiplier hq (isExpPolyOfOrderLe_exactExpOrder hf) w_max
  have hFm_ne : expMultiplier q f w_max ≠ 0 := ((mem_expFreqSet_iff hq).mp hw_max).2
  have hA₀_diff : Differentiable ℂ (expMultiplier q A 0) :=
    (isExpPolyOfOrderLe_expMultiplier hq hA_ep 0).differentiable
  have hP_diff : Differentiable ℂ
      (fun z ↦ 2 * (q : ℂ) * w_max * z ^ (q - 1) + expMultiplier q A 0 z) :=
    ((differentiable_pow (q - 1)).const_mul _).add hA₀_diff
  have hQ_diff : Differentiable ℂ
      (fun z ↦ (q : ℂ) * w_max * z ^ (q - 1) * expMultiplier q A 0 z +
        (q : ℂ) * ((q - 1 : ℕ) : ℂ) * w_max * z ^ (q - 2) +
        ((q : ℂ) * w_max * z ^ (q - 1)) ^ 2 + B z) :=
    (((((differentiable_pow (q - 1)).const_mul _).mul hA₀_diff).add
      ((differentiable_pow (q - 2)).const_mul _)).add
      (((differentiable_pow (q - 1)).const_mul _).pow 2)).add hB_diff
  have hFm_ode := (isSecondOrderLinearODESolution_iff _ _ _).mp
    (maximal_expMultiplier_secondOrderODE hf hf_tr hA hA_tr hB_diff hode hTB hw_max hmax)
  exact hFm_ne (eq_zero_of_second_order_ode_of_vanish hFm_ep.differentiable hP_diff hQ_diff
    hFm_ode hz₀ hdz₀)

/-! ### 6. Open Problem 1 Fragility Equations -/

/-- Fragility ODE (`main.tex:745-747`): for `q ≥ 2` and `w : ℂ`,
`f(z) = exp (w z ^ q) - (q - 1)⁻¹` solves
`f'' - (q w z ^ (q - 1) + z⁻¹ exp (-w z ^ q)) f' - q (q - 1) w z ^ (q - 2) f = 0` on
`ℂ \ {0}`. -/
theorem fragility_meromorphic_ode_solution {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (w * z ^ q) - ((q - 1 : ℂ))⁻¹
    ∀ z : ℂ, z ≠ 0 →
      deriv (deriv f) z -
        ((q : ℂ) * w * z ^ (q - 1) + z⁻¹ * Complex.exp (-w * z ^ q)) * deriv f z -
        (q : ℂ) * (q - 1 : ℂ) * w * z ^ (q - 2) * f z = 0 := by
  intro f z hz
  have hq1_ne : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hd1 : deriv f = fun x ↦ (q : ℂ) * w * x ^ (q - 1) * Complex.exp (w * x ^ q) :=
    funext fun x ↦ by
      have h := (((hasDerivAt_pow q x).const_mul w).cexp.sub_const ((q - 1 : ℂ))⁻¹).deriv
      convert h using 1; ring
  have hd2 : deriv (deriv f) z =
      (q : ℂ) * w * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2)) * Complex.exp (w * z ^ q) +
        (q : ℂ) * w * z ^ (q - 1) * (w * ((q : ℂ) * z ^ (q - 1)) * Complex.exp (w * z ^ q)) := by
    rw [hd1]
    have hpow : HasDerivAt (fun x : ℂ ↦ (q : ℂ) * w * x ^ (q - 1))
        ((q : ℂ) * w * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2))) z := by
      simpa only [show q - 1 - 1 = q - 2 by omega] using
        (hasDerivAt_pow (q - 1) z).const_mul ((q : ℂ) * w)
    have hexp : HasDerivAt (fun x : ℂ ↦ Complex.exp (w * x ^ q))
        (w * ((q : ℂ) * z ^ (q - 1)) * Complex.exp (w * z ^ q)) z := by
      convert ((hasDerivAt_pow q z).const_mul w).cexp using 1; ring
    exact (hpow.mul hexp).deriv
  have hinv_pow : z⁻¹ * z ^ (q - 1) = z ^ (q - 2) := by
    rw [show q - 1 = (q - 2) + 1 by omega, pow_succ', inv_mul_cancel_left₀ hz]
  have hexp_inv : Complex.exp (-w * z ^ q) * Complex.exp (w * z ^ q) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have hcast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [hd2, hd1, hcast]
  dsimp only [f]
  calc ((q : ℂ) * w * (((q : ℂ) - 1) * z ^ (q - 2)) * Complex.exp (w * z ^ q) +
        (q : ℂ) * w * z ^ (q - 1) *
          (w * ((q : ℂ) * z ^ (q - 1)) * Complex.exp (w * z ^ q))) -
        ((q : ℂ) * w * z ^ (q - 1) + z⁻¹ * Complex.exp (-w * z ^ q)) *
          ((q : ℂ) * w * z ^ (q - 1) * Complex.exp (w * z ^ q)) -
        (q : ℂ) * (q - 1 : ℂ) * w * z ^ (q - 2) * (Complex.exp (w * z ^ q) - ((q - 1 : ℂ))⁻¹)
      = (q : ℂ) * w * z ^ (q - 2) * ((q - 1 : ℂ) * ((q - 1 : ℂ))⁻¹) -
          (q : ℂ) * w * (z⁻¹ * z ^ (q - 1)) *
            (Complex.exp (-w * z ^ q) * Complex.exp (w * z ^ q)) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hq1_ne, hinv_pow, hexp_inv, sub_self]

/-- First entire fragility coefficient `(exp (-z ^ 2) - 1) / (2 z) - 2 z` from
`\eqref{two-equations}` (`main.tex:750`), extended continuously to `0` at `z = 0`. -/
noncomputable def fragilityCoeffOne (z : ℂ) : ℂ :=
  if z = 0 then 0 else (Complex.exp (-z ^ 2) - 1) / (2 * z) - 2 * z

/-- Unapplied definitional expansion of `fragilityCoeffOne`. -/
theorem fragilityCoeffOne_def :
    fragilityCoeffOne = fun z ↦
      if z = 0 then 0 else (Complex.exp (-z ^ 2) - 1) / (2 * z) - 2 * z := by
  rfl

/-- Pointwise evaluation of `fragilityCoeffOne`. -/
@[simp, grind =]
theorem fragilityCoeffOne_apply (z : ℂ) :
    fragilityCoeffOne z = if z = 0 then 0 else (Complex.exp (-z ^ 2) - 1) / (2 * z) - 2 * z := by
  rfl

/-- Value of `fragilityCoeffOne` at its removable singularity `0`. -/
theorem fragilityCoeffOne_zero : fragilityCoeffOne 0 = 0 := by
  simp [fragilityCoeffOne_apply]

/-- Explicit rational-exponential formula for `fragilityCoeffOne z` away from `0`. -/
theorem fragilityCoeffOne_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    fragilityCoeffOne z = (Complex.exp (-z ^ 2) - 1) / (2 * z) - 2 * z := by
  simp [fragilityCoeffOne_apply, hz]

/-- `fragilityCoeffOne` is entire (`z = 0` is a removable singularity). -/
theorem differentiable_fragilityCoeffOne : Differentiable ℂ fragilityCoeffOne := by
  let g₁ : ℂ → ℂ := fun w ↦ Complex.exp (-w ^ 2)
  have hg₁_diff : Differentiable ℂ g₁ := ((differentiable_pow 2).neg).cexp
  have hg₁_d0 : deriv g₁ 0 = 0 := by simp [g₁]
  have heq : fragilityCoeffOne = fun z ↦ (1 / 2 : ℂ) * dslope g₁ 0 z - 2 * z := funext fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [dslope_same, hg₁_d0]
    · rw [fragilityCoeffOne_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field]
      simp only [g₁, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        Complex.exp_zero]
      ring
  rw [heq]
  have hd_ds : Differentiable ℂ (dslope g₁ 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₁_diff.differentiableOn)
  exact (hd_ds.const_mul (1 / 2 : ℂ)).sub (differentiable_id.const_mul (2 : ℂ))

/-- Second entire fragility coefficient `-(exp (-z ^ 2) * (z - 1) + 4 z ^ 2 + z + 1) / (2 z)`
from `\eqref{two-equations}` (`main.tex:751`), extended continuously to `-1` at `z = 0`. -/
noncomputable def fragilityCoeffTwo (z : ℂ) : ℂ :=
  if z = 0 then -1 else -(Complex.exp (-z ^ 2) * (z - 1) + 4 * z ^ 2 + z + 1) / (2 * z)

/-- Unapplied definitional expansion of `fragilityCoeffTwo`. -/
theorem fragilityCoeffTwo_def :
    fragilityCoeffTwo = fun z ↦
      if z = 0 then -1 else -(Complex.exp (-z ^ 2) * (z - 1) + 4 * z ^ 2 + z + 1) / (2 * z) := by
  rfl

/-- Pointwise evaluation of `fragilityCoeffTwo`. -/
@[simp, grind =]
theorem fragilityCoeffTwo_apply (z : ℂ) :
    fragilityCoeffTwo z =
      if z = 0 then -1 else -(Complex.exp (-z ^ 2) * (z - 1) + 4 * z ^ 2 + z + 1) / (2 * z) := by
  rfl

/-- Value of `fragilityCoeffTwo` at its removable singularity `0`. -/
theorem fragilityCoeffTwo_zero : fragilityCoeffTwo 0 = -1 := by
  simp [fragilityCoeffTwo_apply]

/-- Explicit rational-exponential formula for `fragilityCoeffTwo z` away from `0`. -/
theorem fragilityCoeffTwo_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    fragilityCoeffTwo z = -(Complex.exp (-z ^ 2) * (z - 1) + 4 * z ^ 2 + z + 1) / (2 * z) := by
  simp [fragilityCoeffTwo_apply, hz]

/-- `fragilityCoeffTwo` is entire (`z = 0` is a removable singularity). -/
theorem differentiable_fragilityCoeffTwo : Differentiable ℂ fragilityCoeffTwo := by
  let g₂ : ℂ → ℂ := fun w ↦ -(Complex.exp (-w ^ 2) * (w - 1) + 4 * w ^ 2 + w + 1)
  have hg₂_diff : Differentiable ℂ g₂ :=
    ((((((differentiable_pow 2).neg).cexp.mul (differentiable_id.sub_const 1)).add
      ((differentiable_pow 2).const_mul 4)).add differentiable_id).add_const 1).neg
  have hg₂_d0 : deriv g₂ 0 = -2 := by
    have h1 := ((hasDerivAt_pow 2 (0 : ℂ)).neg).cexp.mul ((hasDerivAt_id' (0 : ℂ)).sub_const 1)
    have h2 := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul 4)
    have hd : HasDerivAt g₂ (-2) 0 := by
      convert (((h1.add h2).add (hasDerivAt_id' 0)).add_const 1).neg using 1
      norm_num
    exact hd.deriv
  have heq : fragilityCoeffTwo = fun z ↦ (1 / 2 : ℂ) * dslope g₂ 0 z := funext fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [fragilityCoeffTwo_zero, dslope_same, hg₂_d0]; norm_num
    · rw [fragilityCoeffTwo_of_ne_zero hz, dslope_of_ne _ hz, slope_def_field]
      have hg₂0 : g₂ 0 = 0 := by simp [g₂]
      rw [hg₂0, sub_zero, sub_zero]
      dsimp only [g₂]; ring
  rw [heq]
  have hd_ds : Differentiable ℂ (dslope g₂ 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₂_diff.differentiableOn)
  exact hd_ds.const_mul (1 / 2 : ℂ)

private lemma deriv_cexp_sq_add_one :
    deriv (fun z : ℂ ↦ Complex.exp (z ^ 2) + 1) = (fun z ↦ 2 * z * Complex.exp (z ^ 2)) ∧
      ∀ z : ℂ, deriv (deriv (fun z : ℂ ↦ Complex.exp (z ^ 2) + 1)) z =
        (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) := by
  have hd1 : deriv (fun z : ℂ ↦ Complex.exp (z ^ 2) + 1) =
      fun z ↦ 2 * z * Complex.exp (z ^ 2) := funext fun z ↦ by
    have h := ((hasDerivAt_pow 2 z).cexp.add_const (1 : ℂ)).deriv
    simp [h, mul_comm]
  refine ⟨hd1, fun z ↦ ?_⟩
  rw [hd1]
  have h := (((hasDerivAt_id' z).const_mul (2 : ℂ)).mul (hasDerivAt_pow 2 z).cexp).deriv
  convert h using 1
  simp only [mul_one, Nat.add_one_sub_one, pow_one]
  ring

/-- First equation of `\eqref{two-equations}` (`main.tex:750`): `f(z) = exp (z ^ 2) + 1` solves
`f'' + fragilityCoeffOne f' - f = 0`. -/
theorem isSecondOrderLinearODESolution_fragility_one :
    IsSecondOrderLinearODESolution fragilityCoeffOne (fun _ ↦ -1)
      (fun z ↦ Complex.exp (z ^ 2) + 1) := by
  rw [isSecondOrderLinearODESolution_iff]
  intro z
  obtain ⟨hd1, hd2⟩ := deriv_cexp_sq_add_one
  rw [hd2 z, hd1]
  rcases eq_or_ne z 0 with rfl | hz
  · simp; norm_num
  · rw [fragilityCoeffOne_of_ne_zero hz]
    have hinv : Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) +
          ((Complex.exp (-z ^ 2) - 1) / (2 * z) - 2 * z) * (2 * z * Complex.exp (z ^ 2)) +
          (-1) * (Complex.exp (z ^ 2) + 1)
        = (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) +
            (Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) - Complex.exp (z ^ 2)) -
            4 * z ^ 2 * Complex.exp (z ^ 2) - Complex.exp (z ^ 2) - 1 := by
          field_simp [hz]; ring
      _ = 0 := by rw [hinv]; ring

/-- Second equation of `\eqref{two-equations}` (`main.tex:751`): `f(z) = exp (z ^ 2) + 1` solves
`f'' + fragilityCoeffTwo f' + (z - 1) f = 0`. -/
theorem isSecondOrderLinearODESolution_fragility_two :
    IsSecondOrderLinearODESolution fragilityCoeffTwo (fun z ↦ z - 1)
      (fun z ↦ Complex.exp (z ^ 2) + 1) := by
  rw [isSecondOrderLinearODESolution_iff]
  intro z
  obtain ⟨hd1, hd2⟩ := deriv_cexp_sq_add_one
  rw [hd2 z, hd1]
  rcases eq_or_ne z 0 with rfl | hz
  · simp; norm_num
  · rw [fragilityCoeffTwo_of_ne_zero hz]
    have hinv : Complex.exp (-z ^ 2) * Complex.exp (z ^ 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) +
          (-(Complex.exp (-z ^ 2) * (z - 1) + 4 * z ^ 2 + z + 1) / (2 * z)) *
            (2 * z * Complex.exp (z ^ 2)) +
          (z - 1) * (Complex.exp (z ^ 2) + 1)
        = (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) -
            ((Complex.exp (-z ^ 2) * Complex.exp (z ^ 2)) * (z - 1) +
              (4 * z ^ 2 + z + 1) * Complex.exp (z ^ 2)) +
            (z - 1) * Complex.exp (z ^ 2) + (z - 1) := by
          field_simp [hz]; ring
      _ = 0 := by rw [hinv]; ring

/-! ### 7. Joint Non-Vacuity Check -/

/-- Joint non-vacuity witness: the concrete triple `f(z) = 1 + exp z`, `A(z) = exp (-z)`,
`B(z) = -1` simultaneously satisfies every hypothesis of Theorem 3.1, Theorem 3.2, Theorem A
parts (a) and (b), and Proposition 3.3 parts 1 and 2. -/
theorem joint_nonvacuity_singleTerm_duality_theoremA_prop33 :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp z
    let A : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    let B : ℂ → ℂ := fun _ ↦ -1
    let q : ℕ := 1
    let w : ℂ := 1
    let F₀ : ℂ → ℂ := fun _ ↦ 1
    let F₁ : ℂ → ℂ := fun _ ↦ 1
    IsExpPoly f ∧ 1 ≤ exactExpOrder f ∧ IsExpPoly A ∧ 1 ≤ exactExpOrder A ∧
      IsExpPoly B ∧ Differentiable ℂ B ∧ IsSecondOrderLinearODESolution A B f ∧
      (ValueDistribution.characteristic B ⊤ =o[atTop]
        ValueDistribution.characteristic A ⊤) ∧
      1 ≤ q ∧ w ≠ 0 ∧ IsExpPolyOfOrderLe (q - 1) F₀ ∧ IsExpPolyOfOrderLe (q - 1) F₁ ∧
      F₁ ≠ 0 ∧ (∀ z : ℂ, f z = F₀ z + F₁ z * Complex.exp (w * z ^ q)) ∧
      ValueDistribution.nevanlinnaOrder B < ValueDistribution.nevanlinnaOrder A ∧
      ValueDistribution.nevanlinnaOrder (fun z ↦ A z * deriv f z) < (exactExpOrder f : ℝ≥0∞) ∧
      (∀ u ∈ insert 0 (expFreqSet (exactExpOrder f) f),
        ∃ a : ℂ, expMultiplier (exactExpOrder f) f u = fun _ ↦ a) ∧
      (∀ ν ∈ insert 0 (expFreqSet (exactExpOrder f) A),
        ∃ a : ℂ, expMultiplier (exactExpOrder f) A ν = fun _ ↦ a) := by
  intro f A B q w F₀ F₁
  have hf_de : IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = {1} ∧
      expMultiplier 1 f 0 = fun _ ↦ 1 := by
    have h := order_one_sum_nat_props (F₀ := 1) (s := {1}) (by simp) ⟨1, by simp⟩
      (fun _ ↦ 1) (fun _ _ ↦ one_ne_zero) (f := f) fun z ↦ by simp [f]
    simpa using h
  have hf_m1 : expMultiplier 1 f 1 = fun _ ↦ 1 :=
    (eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := f) (W := {1}) (by simp)
      (isExpPolyOfOrderLe_one_fun 0) (fun _ _ ↦ isExpPolyOfOrderLe_one_fun 0)
      (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
      (fun z ↦ by simp [f])).2.2.2.1 1 (Finset.mem_singleton_self 1)
  have hA_d : IsExpPolyOfOrderLe 1 A ∧ expFreqSet 1 A = {-1} ∧
      expMultiplier 1 A 0 = 0 ∧ (∀ u ∈ ({-1} : Finset ℂ), expMultiplier 1 A u = fun _ ↦ 1) ∧
      ∀ u ∉ insert 0 ({-1} : Finset ℂ), expMultiplier 1 A u = 0 :=
    eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := A) (W := {-1}) (by simp)
      (isExpPolyOfOrderLe_zero_fun 0) (fun _ _ ↦ isExpPolyOfOrderLe_one_fun 0)
      (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0)) fun z ↦ by simp [A]
  have hA_ord : exactExpOrder A = 1 :=
    (exactExpOrder_eq_iff hA_d.1).mpr (Or.inr ⟨-1, hA_d.2.1 ▸ Finset.mem_singleton_self (-1)⟩)
  have hB_poly : B = (Polynomial.C (-1 : ℂ)).eval := funext fun _ ↦ by simp [B]
  have hB_ep : IsExpPoly B := hB_poly ▸ IsExpPoly.polynomial_eval _
  have hB_ord : exactExpOrder B = 0 := hB_poly ▸ exactExpOrder_polynomial_eval _
  have hTB := characteristic_isLittleO_of_exactExpOrder_lt hB_ep hA_d.1.isExpPoly
    (by rw [hB_ord, hA_ord]; omega)
  have hode : IsSecondOrderLinearODESolution A B f := by
    have hf_eq : f = freiSolution 1 := funext fun z ↦ by simp [f, freiSolution_apply]
    have hB_eq : B = fun _ ↦ -((1 : ℕ) : ℂ) ^ 2 := funext fun _ ↦ by simp [B]
    rw [hf_eq, hB_eq]
    exact isSecondOrderLinearODESolution_freiSolution 1
  have hord : ValueDistribution.nevanlinnaOrder B < ValueDistribution.nevanlinnaOrder A := by
    rw [nevanlinnaOrder_eq_exactExpOrder hB_ep, nevanlinnaOrder_eq_exactExpOrder hA_d.1.isExpPoly,
      hB_ord, hA_ord]
    norm_num
  have hAdf : ValueDistribution.nevanlinnaOrder (fun z ↦ A z * deriv f z) <
      (exactExpOrder f : ℝ≥0∞) := by
    have hd1 : deriv f = fun z ↦ Complex.exp z := funext fun z ↦ by
      have h := ((hasDerivAt_id' z).cexp.const_add (1 : ℂ)).deriv
      simp [f, h]
    have hprod_eq : (fun z ↦ A z * deriv f z) = (Polynomial.C (1 : ℂ)).eval := funext fun z ↦ by
      rw [hd1]
      dsimp only [A]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, Polynomial.eval_C]
    rw [hprod_eq, nevanlinnaOrder_eq_exactExpOrder (IsExpPoly.polynomial_eval _),
      exactExpOrder_polynomial_eval, hf_de.2.1]
    norm_num
  refine ⟨hf_de.1.isExpPoly, by rw [hf_de.2.1], hA_d.1.isExpPoly, by rw [hA_ord], hB_ep,
    differentiable_const _, hode, hTB, le_rfl, one_ne_zero, isExpPolyOfOrderLe_one_fun 0,
    isExpPolyOfOrderLe_one_fun 0, fun h0 ↦ one_ne_zero (congr_fun h0 0),
    fun z ↦ by simp [f, F₀, F₁, w, q], hord, hAdf, ?_, ?_⟩
  · intro u hu
    rw [hf_de.2.1, hf_de.2.2.1] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · exact ⟨1, by rw [hf_de.2.1, hf_de.2.2.2]⟩
    · rw [Finset.mem_singleton.mp hu1, hf_de.2.1]
      exact ⟨1, hf_m1⟩
  · intro ν hν
    rw [hf_de.2.1, hA_d.2.1] at hν
    rcases Finset.mem_insert.mp hν with rfl | hν1
    · exact ⟨0, by rw [hf_de.2.1, hA_d.2.2.1]; rfl⟩
    · rw [Finset.mem_singleton.mp hν1, hf_de.2.1]
      exact ⟨1, hA_d.2.2.2.1 (-1) (Finset.mem_singleton_self (-1))⟩

end Papers.arxiv_2101_12473
