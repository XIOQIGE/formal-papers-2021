module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_06325.DiscreteDefs

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Moment Generating Function Bounds for the Coincidence Statistic

Exact expectation formulas for the coincidence statistic `K₁(S)`, the upper Stirling inequality,
an exact generating-function Fourier integral representation for `E[exp(θ K₁)]`, and a saddle-point
Laplace/Gaussian upper bound under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_06325.integral_coincidenceCount_eq`: exact formula for `E_p[K₁(S)]`.
- `Papers.arxiv_2110_06325.expectedUniformCoincidence_eq`,
  `Papers.arxiv_2110_06325.expectedUniformCoincidence_le_sub`: exact formula and upper deficit
  bound for `c_u(n)`.
- `Papers.arxiv_2110_06325.factorial_mul_exp_div_pow_le`: upper Stirling inequality.
- `Papers.arxiv_2110_06325.mgfIntegrandFactor`,
  `Papers.arxiv_2110_06325.mgfIntegrand`,
  `Papers.arxiv_2110_06325.integral_exp_coincidenceCount_eq`: exact contour/Fourier identity for
  the coincidence moment generating function.
- `Papers.arxiv_2110_06325.norm_mgfIntegrandFactor_le_of_theta_nonneg`,
  `Papers.arxiv_2110_06325.norm_mgfIntegrandFactor_le_of_theta_nonpos`,
  `Papers.arxiv_2110_06325.norm_mgfIntegrandFactor_le_of_cos_nonpos`,
  `Papers.arxiv_2110_06325.mgfPeakSum`,
  `Papers.arxiv_2110_06325.integral_exp_coincidenceCount_sub_le`: pointwise factor estimates and
  Laplace/Gaussian MGF bound.

## Source correspondence

- `discrete_distributions.tex` (Section 2, definition of `c_u(n)`) and `appendix.tex`
  (Equations `\ref{eqn:MGF_defn}`, `\ref{eqn:pi2_to_pi2_bound}`, `\ref{eqn:mgf_upper_bound}`,
  and Stirling bounds) of `arXiv:2110.06325v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Exact Coincidence Expectation -/

/-- Exact expectation `E_p[K₁(S)] = ∑ j, n * p j * (1 - p j) ^ (n - 1)` for `n` i.i.d. draws
from `p : PMF (Fin m)`. -/
theorem integral_coincidenceCount_eq {m : ℕ} (p : PMF (Fin m)) (n : ℕ) :
    ∫ S : Fin n → Fin m, (coincidenceCount S : ℝ) ∂(discreteSampleMeasure p n) =
      ∑ j : Fin m, (n : ℝ) * (p j).toReal * (1 - (p j).toReal) ^ (n - 1) := by
  have hcast : ∀ S : Fin n → Fin m, (coincidenceCount S : ℝ) =
      ∑ j : Fin m, if symbolCount S j = 1 then (1 : ℝ) else 0 := fun S ↦ by
    rw [coincidenceCount_eq_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  simp_rw [hcast]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A : Fin n → Set (Fin n → Fin m) := fun i ↦
    Set.pi Set.univ fun i' ↦ if i' = i then ({j} : Set (Fin m)) else ({j} : Set (Fin m))ᶜ
  have hind : (fun S : Fin n → Fin m ↦ if symbolCount S j = 1 then (1 : ℝ) else 0) =
      (⋃ i : Fin n, A i).indicator (1 : (Fin n → Fin m) → ℝ) := by
    ext S
    have hmem : symbolCount S j = 1 ↔ S ∈ ⋃ i : Fin n, A i := by
      rw [symbolCount_def, Finset.card_eq_one, mem_iUnion]
      refine exists_congr fun i ↦ ?_
      simp only [A, Set.mem_pi, mem_univ, forall_true_left, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact forall_congr' fun i' ↦ by split_ifs with h <;> simp [h]
    by_cases hs : symbolCount S j = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), indicator_of_mem (hmem.mp hs), Pi.one_apply]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), indicator_of_notMem (mt hmem.mpr hs)]
  rw [hind, MeasureTheory.integral_indicator_one (MeasurableSet.of_discrete)]
  have hdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (A i₁) (A i₂)) := fun i₁ i₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro S h1 h2
    simp only [A, Set.mem_pi, mem_univ, forall_true_left] at h1 h2
    have h1' := h1 i₁; have h2' := h2 i₁
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mem_singleton_iff] at h1'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mem_compl_iff, mem_singleton_iff] at h2'
    exact h2' h1'
  rw [measureReal_def, discreteSampleMeasure_def,
    measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  have hterm : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n ↦ p.toMeasure) (A i) = p j * (1 - p j) ^ (n - 1) := fun i ↦ by
    rw [Measure.pi_pi]
    have hs : p.toMeasure {j} = p j := PMF.toMeasure_apply_singleton p j (MeasurableSet.singleton j)
    have hc : p.toMeasure ({j} : Set (Fin m))ᶜ = 1 - p j := by
      rw [prob_compl_eq_one_sub (MeasurableSet.singleton j), hs]
    simp_rw [fun i' : Fin n ↦ show p.toMeasure
        (if i' = i then ({j} : Set (Fin m)) else ({j} : Set (Fin m))ᶜ) =
        if i' = i then p j else 1 - p j by split_ifs <;> simp [hs, hc]]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' ↦ if i' = i then p j else 1 - p j)
      (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    congr 1
    have hprod : ∏ i' ∈ Finset.univ.erase i, (if i' = i then p j else 1 - p j) =
        ∏ _i' ∈ Finset.univ.erase i, (1 - p j) := Finset.prod_congr rfl fun i' hi' ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi').1
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (PMF.coe_le_one p j) ENNReal.one_ne_top, ENNReal.toReal_one,
    mul_assoc]

/-- Exact closed form `c_u(n) = n * (1 - 1 / m) ^ (n - 1)` for the expected uniform coincidence
count. -/
theorem expectedUniformCoincidence_eq (m n : ℕ) [NeZero m] :
    expectedUniformCoincidence m n = (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1) := by
  rw [expectedUniformCoincidence_def, integral_coincidenceCount_eq]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp_rw [fun j : Fin m ↦ show (n : ℝ) * (PMF.uniformFintype (Fin m) j).toReal *
      (1 - (PMF.uniformFintype (Fin m) j).toReal) ^ (n - 1) =
      (n : ℝ) * (m : ℝ)⁻¹ * (1 - (m : ℝ)⁻¹) ^ (n - 1) by
    simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Upper bound `c_u(n) ≤ n` and deficit bound `n - c_u(n) ≤ n ^ 2 / m`. -/
theorem expectedUniformCoincidence_le_sub (m n : ℕ) [NeZero m] :
    expectedUniformCoincidence m n ≤ (n : ℝ) ∧
      (n : ℝ) - expectedUniformCoincidence m n ≤ (n : ℝ) ^ 2 / m := by
  rw [expectedUniformCoincidence_eq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hinv_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have hinv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos m)
  refine ⟨mul_le_of_le_one_right (Nat.cast_nonneg n)
    (pow_le_one₀ (sub_nonneg.mpr hinv_le) (sub_le_self 1 hinv_nn)), ?_⟩
  have hbern := one_add_mul_le_pow (a := -(m : ℝ)⁻¹) (by linarith) (n - 1)
  rw [← sub_eq_add_neg, mul_neg] at hbern
  have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hdiff : 1 - (1 - (m : ℝ)⁻¹) ^ (n - 1) ≤ (n : ℝ) / m := by
    nlinarith [div_eq_mul_inv (n : ℝ) m]
  calc (n : ℝ) - (n : ℝ) * (1 - (m : ℝ)⁻¹) ^ (n - 1)
      = (n : ℝ) * (1 - (1 - (m : ℝ)⁻¹) ^ (n - 1)) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ) / m) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 / m := by ring

/-! ### Upper Stirling Bound -/

/-- Upper Stirling inequality: `n ! * exp n / n ^ n ≤ √(2 * π * n) * exp (1 / (12 * n))` for
`n ≥ 1`. -/
theorem factorial_mul_exp_div_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) * Real.exp n / (n : ℝ) ^ n ≤
      Real.sqrt (2 * Real.pi * n) * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htel : ∀ d : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + d)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + d : ℕ) : ℝ)) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : (0 : ℝ) < ((n + d : ℕ) : ℝ) := by positivity
      have halg : 1 / (12 * ((n + d : ℕ) : ℝ) * (((n + d : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + d : ℕ) : ℝ)) - 1 / (12 * ((n + (d + 1) : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have hsdiff : Real.log (Stirling.stirlingSeq (n + d)) -
          Real.log (Stirling.stirlingSeq (n + d + 1)) ≤
          1 / (12 * ((n + d : ℕ) : ℝ) * (((n + d : ℕ) : ℝ) + 1)) := by
        exact_mod_cast Stirling.log_stirlingSeq_sdiff_le (n + d)
      rw [← add_assoc] at halg ⊢; linarith
  have htend : Filter.Tendsto (fun d : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + d)))
      Filter.atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    Filter.Tendsto.const_sub _ <| (Real.continuousAt_log (by positivity)).tendsto.comp
      (by simpa [Function.comp_def, add_comm] using
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n))
  have hlog_stirling := le_of_tendsto htend <| Filter.Eventually.of_forall
    fun d ↦ (htel d).trans (sub_le_self _ (by positivity))
  rw [Stirling.log_stirlingSeq_formula n,
    Real.log_div hn_pos.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos] at hlog_stirling
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have h2pin_pos : (0 : ℝ) < 2 * Real.pi * n := by positivity
  have hlog_rhs : Real.log ((n ! : ℝ) * Real.exp n / (n : ℝ) ^ n) ≤
      Real.log (Real.sqrt (2 * Real.pi * n) * Real.exp (1 / (12 * (n : ℝ)))) := by
    rw [Real.log_div (mul_pos hfac_pos (Real.exp_pos n)).ne' (pow_pos hn_pos n).ne',
      Real.log_mul hfac_pos.ne' (Real.exp_pos n).ne', Real.log_exp, Real.log_pow,
      Real.log_mul (Real.sqrt_pos.mpr h2pin_pos).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow h2pin_pos,
      show (2 * Real.pi * (n : ℝ)) = Real.pi * (2 * (n : ℝ)) by ring,
      Real.log_mul Real.pi_pos.ne' h2n_pos.ne']
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_rhs

/-! ### Exact Generating-Function Fourier Identity -/

/-- Single-symbol exponential generating-function factor
`exp(u * e^{iψ}) + u * (e^θ - 1) * e^{iψ}`. -/
def mgfIntegrandFactor (u θ ψ : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.exp (Complex.I * ψ)) +
    (u : ℂ) * (Real.exp θ - 1 : ℂ) * Complex.exp (Complex.I * ψ)

/-- Definitional unfolding of `mgfIntegrandFactor`. -/
lemma mgfIntegrandFactor_def (u θ ψ : ℝ) :
    mgfIntegrandFactor u θ ψ =
      Complex.exp ((u : ℂ) * Complex.exp (Complex.I * ψ)) +
        (u : ℂ) * (Real.exp θ - 1 : ℂ) * Complex.exp (Complex.I * ψ) := by rfl

/-- Full Fourier integrand `e^{-inψ} ∏_j mgfIntegrandFactor(λ p_j, θ, ψ)` for the generating
function of `K₁`. -/
def mgfIntegrand {m : ℕ} (p : PMF (Fin m)) (lam θ : ℝ) (n : ℕ) (ψ : ℝ) : ℂ :=
  Complex.exp (-(n : ℂ) * Complex.I * ψ) *
    ∏ j : Fin m, mgfIntegrandFactor (lam * (p j).toReal) θ ψ

/-- Definitional unfolding of `mgfIntegrand`. -/
lemma mgfIntegrand_def {m : ℕ} (p : PMF (Fin m)) (lam θ : ℝ) (n : ℕ) (ψ : ℝ) :
    mgfIntegrand p lam θ n ψ =
      Complex.exp (-(n : ℂ) * Complex.I * ψ) *
        ∏ j : Fin m, mgfIntegrandFactor (lam * (p j).toReal) θ ψ := by rfl

private def mgfCoeff (u θ : ℝ) (k : ℕ) : ℂ :=
  ((u : ℂ) ^ k / (k ! : ℂ)) * (if k = 1 then (Real.exp θ : ℂ) else 1)

private lemma hasSum_mgfCoeff (u θ ψ : ℝ) :
    HasSum (fun k : ℕ ↦ mgfCoeff u θ k * Complex.exp ((k : ℂ) * Complex.I * ψ))
      (mgfIntegrandFactor u θ ψ) := by
  let z : ℂ := (u : ℂ) * Complex.exp (Complex.I * ψ)
  have hexp : HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z).congr_fun fun k ↦ by
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, div_eq_inv_mul]
  have hpoint : HasSum (fun k : ℕ ↦
      if k = 1 then (u : ℂ) * (Real.exp θ - 1 : ℂ) * Complex.exp (Complex.I * ψ) else 0)
      ((u : ℂ) * (Real.exp θ - 1 : ℂ) * Complex.exp (Complex.I * ψ)) := hasSum_ite_eq 1 _
  have hadd := hexp.add hpoint; rw [← mgfIntegrandFactor_def] at hadd
  refine hadd.congr_fun fun k ↦ ?_
  have hzpow : z ^ k = (u : ℂ) ^ k * Complex.exp ((k : ℂ) * Complex.I * ψ) := by
    dsimp [z]; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  dsimp [mgfCoeff]; rw [hzpow]
  by_cases hk : k = 1
  · subst hk; simp; ring
  · simp [hk, div_mul_eq_mul_div]

private lemma norm_mgfCoeff_le (u θ : ℝ) (k : ℕ) :
    ‖mgfCoeff u θ k‖ ≤ (|u| ^ k / (k ! : ℝ)) * max (Real.exp θ) 1 := by
  dsimp [mgfCoeff]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos θ).le]; exact le_max_left _ _
  · simp

private lemma summable_norm_mgfCoeff_mul (u θ ψ : ℝ) :
    Summable (fun k : ℕ ↦ ‖mgfCoeff u θ k * Complex.exp ((k : ℂ) * Complex.I * ψ)‖) := by
  have hsum : Summable (fun k : ℕ ↦ ‖mgfCoeff u θ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_mgfCoeff_le u θ)
      ((Real.summable_pow_div_factorial |u|).mul_right (max (Real.exp θ) 1))
  refine hsum.congr fun k ↦ ?_
  rw [norm_mul, show (k : ℂ) * Complex.I * ψ = Complex.I * (((k : ℝ) * ψ : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma summable_prod_and_prod_tsum (m : ℕ) (g : Fin m → ℕ → ℂ)
    (hg : ∀ j, Summable (fun k ↦ ‖g j k‖)) :
    Summable (fun k : Fin m → ℕ ↦ ∏ j : Fin m, ‖g j (k j)‖) ∧
      ∏ j : Fin m, (∑' k : ℕ, g j k) = ∑' k : Fin m → ℕ, ∏ j : Fin m, g j (k j) := by
  induction m with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {Fin.elim0})
      (fun k hk ↦ absurd (Finset.mem_singleton.mpr (Subsingleton.elim k _)) hk), ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty,
      tsum_eq_single Fin.elim0 (fun k hk ↦ absurd (Subsingleton.elim k _) hk)]; simp
  | succ m ih =>
    let g' : Fin m → ℕ → ℂ := fun j ↦ g j.succ
    obtain ⟨hsum', hprod'⟩ := ih g' (fun j ↦ hg j.succ)
    let e := Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ)
    have hprod_norm : Summable (fun p : ℕ × (Fin m → ℕ) ↦
        ‖g 0 p.1‖ * ∏ j : Fin m, ‖g' j (p.2 j)‖) :=
      (hg 0).mul_of_nonneg hsum' (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨(e.summable_iff).mp (hprod_norm.congr fun p ↦
      (Fin.prod_univ_succ fun j ↦ ‖g j (e p j)‖).symm), ?_⟩
    rw [Fin.prod_univ_succ, hprod',
      tsum_mul_tsum_of_summable_norm (hg 0) (by simpa [norm_prod] using hsum'),
      ← e.tsum_eq (fun k : Fin (m + 1) → ℕ ↦ ∏ j : Fin (m + 1), g j (k j))]
    exact tsum_congr fun p ↦ by rw [Fin.prod_univ_succ]; rfl

private lemma intervalIntegral_cexp_sub_eq (M n : ℕ) :
    ∫ ψ in (-Real.pi)..Real.pi, Complex.exp ((((M : ℂ) - (n : ℂ)) * Complex.I) * ψ) =
      if M = n then (2 * Real.pi : ℂ) else 0 := by
  by_cases hMn : M = n
  · subst hMn
    simp only [sub_self, zero_mul, Complex.exp_zero, ↓reduceIte, intervalIntegral.integral_const,
      Complex.real_smul]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMn]
    have hne : ((M : ℂ) - (n : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (fun h ↦ hMn (by exact_mod_cast sub_eq_zero.mp h)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne]
    have hdiff : (((M : ℂ) - (n : ℂ)) * Complex.I) * Real.pi =
        (((M : ℂ) - (n : ℂ)) * Complex.I) * (-Real.pi) +
          (((M : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    simp_rw [Complex.ofReal_neg]
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma symbolCount_cons {m n : ℕ} (j₀ : Fin m) (T : Fin n → Fin m) (j : Fin m) :
    symbolCount (Fin.cons j₀ T) j = (if j₀ = j then 1 else 0) + symbolCount T j := by
  rw [symbolCount_def, symbolCount_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private lemma card_filter_symbolCount_mul_factorial {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (hk : ∑ j : Fin m, k j = n) :
    (Finset.univ.filter fun S : Fin n → Fin m ↦ symbolCount S = k).card *
        ∏ j : Fin m, (k j)! = n ! := by
  induction n generalizing k with
  | zero =>
    have hk0 : ∀ j : Fin m, k j = 0 := fun j ↦ Finset.sum_eq_zero_iff.mp hk j (Finset.mem_univ j)
    have hsc0 : ∀ S : Fin 0 → Fin m, symbolCount S = k := fun S ↦ by
      ext j; rw [symbolCount_def, hk0 j]; simp
    rw [Finset.filter_true_of_mem (fun S _ ↦ hsc0 S), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin 0, pow_zero, Finset.prod_eq_one fun j _ ↦ by rw [hk0 j]; rfl]; rfl
  | succ n ih =>
    let F := Finset.univ.filter fun S : Fin (n + 1) → Fin m ↦ symbolCount S = k
    have hsplit : F.card = ∑ j₀ : Fin m, (F.filter fun S ↦ S 0 = j₀).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun S : Fin (n + 1) → Fin m ↦ S 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hsplit, Finset.sum_mul]
    have hterm : ∀ j₀ : Fin m,
        (F.filter fun S ↦ S 0 = j₀).card * ∏ j : Fin m, (k j)! = k j₀ * n ! := fun j₀ ↦ by
      by_cases hkj₀ : k j₀ = 0
      · have hempty : F.filter (fun S ↦ S 0 = j₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro S hSF hS0
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hSF
          have hpos : 0 < symbolCount S j₀ := by
            rw [symbolCount_def, Finset.card_pos]
            exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
          rw [hSF, hkj₀] at hpos; exact Nat.lt_irrefl 0 hpos
        rw [hempty, Finset.card_empty, hkj₀, zero_mul, zero_mul]
      · let k' : Fin m → ℕ := Function.update k j₀ (k j₀ - 1)
        have hsum_k' : ∑ j : Fin m, k' j = n := by
          have h1 : ∑ j : Fin m, k' j + 1 = ∑ j : Fin m, k j := by
            rw [← Finset.add_sum_erase Finset.univ k' (Finset.mem_univ j₀),
              ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀),
              Finset.sum_congr rfl fun j hj ↦
                Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
            dsimp [k']; rw [Function.update_self]; omega
          omega
        have hbij : (F.filter fun S ↦ S 0 = j₀).card =
            (Finset.univ.filter fun T : Fin n → Fin m ↦ symbolCount T = k').card := by
          refine Finset.card_bij (fun S _ ↦ Fin.tail S) ?_ ?_ ?_
          · intro S hS
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; ext j
            have hcons := symbolCount_cons (S 0) (Fin.tail S) j
            rw [Fin.cons_self_tail, hS.1, hS.2] at hcons; dsimp [k']
            by_cases hj : j = j₀
            · subst hj; rw [Function.update_self]; simp only [↓reduceIte] at hcons; omega
            · rw [Function.update_of_ne hj]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj)] at hcons; omega
          · intro S₁ hS₁ S₂ hS₂ htail
            simp only [Finset.mem_filter] at hS₁ hS₂
            rw [← Fin.cons_self_tail S₁, ← Fin.cons_self_tail S₂, hS₁.2, hS₂.2, htail]
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            refine ⟨Fin.cons j₀ T, ?_, by simp⟩
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
            ext j; rw [symbolCount_cons, hT]; dsimp [k']
            by_cases hj : j = j₀
            · subst hj; rw [Function.update_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega
            · rw [Function.update_of_ne hj, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj),
                zero_add]
        have hprod_k : ∏ j : Fin m, (k j)! = k j₀ * ∏ j : Fin m, (k' j)! := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (k j)!) (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ (k' j)!) (Finset.mem_univ j₀)]
          have hrest : ∏ j ∈ Finset.univ.erase j₀, (k j)! =
              ∏ j ∈ Finset.univ.erase j₀, (k' j)! :=
            Finset.prod_congr rfl fun j hj ↦ by
              dsimp [k']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [← hrest, show (k j₀)! = k j₀ * (k' j₀)! by
            dsimp [k']; rw [Function.update_self]; exact (Nat.mul_factorial_pred hkj₀).symm]
          ring
        rw [hbij, hprod_k, ← mul_assoc, mul_comm _ (k j₀), mul_assoc, ih k' hsum_k']
    simp_rw [hterm, ← Finset.sum_mul, hk, Nat.factorial_succ]

/-- Exact generating-function Fourier representation of `E_p[exp(θ K₁(S))]` valid for all
`lam > 0`, `θ : ℝ`, and `n : ℕ`. -/
theorem integral_exp_coincidenceCount_eq {m : ℕ} (p : PMF (Fin m)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    ∫ S : Fin n → Fin m, Real.exp (θ * (coincidenceCount S : ℝ)) ∂(discreteSampleMeasure p n) =
      ((n ! : ℝ) / (2 * Real.pi * lam ^ n)) *
        (∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ).re := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let g : Fin m → ℝ → ℕ → ℂ := fun j ψ k ↦
    mgfCoeff (lam * (p j).toReal) θ k * Complex.exp ((k : ℂ) * Complex.I * ψ)
  have hg_sum : ∀ ψ j, Summable (fun k ↦ ‖g j ψ k‖) :=
    fun ψ j ↦ summable_norm_mgfCoeff_mul (lam * (p j).toReal) θ ψ
  let F : (Fin m → ℕ) → ℝ → ℂ := fun k ψ ↦
    (∏ j : Fin m, mgfCoeff (lam * (p j).toReal) θ (k j)) *
      Complex.exp ((((∑ j : Fin m, k j : ℕ) : ℂ) - (n : ℂ)) * Complex.I * ψ)
  have hmgf_eq : ∀ ψ : ℝ, mgfIntegrand p lam θ n ψ = ∑' k : Fin m → ℕ, F k ψ := fun ψ ↦ by
    rw [mgfIntegrand_def]
    simp_rw [fun j : Fin m ↦ (hasSum_mgfCoeff (lam * (p j).toReal) θ ψ).tsum_eq.symm]
    rw [(summable_prod_and_prod_tsum m (fun j k ↦ g j ψ k) (hg_sum ψ)).2, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp [F, g]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum,
      show ∑ j : Fin m, (k j : ℂ) * Complex.I * ψ =
        ((∑ j : Fin m, k j : ℕ) : ℂ) * Complex.I * ψ by
        push_cast; rw [Finset.sum_mul, Finset.sum_mul],
      ← mul_assoc, mul_comm (Complex.exp (-(n : ℂ) * Complex.I * ψ)) _, mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  have hF_int : ∀ k : Fin m → ℕ,
      Integrable (F k) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun k ↦ by
    rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hF_norm_int : Summable (fun k : Fin m → ℕ ↦
      ∫ ψ in Set.Ioc (-Real.pi) Real.pi, ‖F k ψ‖) := by
    have hnorm_eq : ∀ k : Fin m → ℕ, (∫ ψ in Set.Ioc (-Real.pi) Real.pi, ‖F k ψ‖) =
        (2 * Real.pi) * ∏ j : Fin m, ‖mgfCoeff (lam * (p j).toReal) θ (k j)‖ := fun k ↦ by
      have hc : ∀ ψ : ℝ, ‖F k ψ‖ = ∏ j : Fin m, ‖mgfCoeff (lam * (p j).toReal) θ (k j)‖ :=
        fun ψ ↦ by
          dsimp [F]
          rw [norm_mul, norm_prod, show ((((∑ j : Fin m, k j : ℕ) : ℂ) - n) * Complex.I * ψ) =
            Complex.I * ((((((∑ j : Fin m, k j : ℕ) : ℝ) - n) * ψ : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal, mul_one]
      simp_rw [hc, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi_le]
      ring
    simp_rw [hnorm_eq]
    exact ((summable_prod_and_prod_tsum m (fun j k ↦ g j 0 k) (hg_sum 0)).1.congr
      fun k ↦ Finset.prod_congr rfl fun j _ ↦ by dsimp [g]; simp).mul_left _
  have hint_fin : ∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ =
      (2 * Real.pi : ℂ) * ∑ k ∈ Finset.finAntidiagonal m n,
        ∏ j : Fin m, mgfCoeff (lam * (p j).toReal) θ (k j) := by
    have hint_tsum : ∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ =
        ∑' k : Fin m → ℕ, if ∑ j : Fin m, k j = n then
          (2 * Real.pi : ℂ) * ∏ j : Fin m, mgfCoeff (lam * (p j).toReal) θ (k j) else 0 := by
      simp_rw [hmgf_eq, intervalIntegral.integral_of_le hpi_le]
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_int]
      refine tsum_congr fun k ↦ ?_; rw [← intervalIntegral.integral_of_le hpi_le]; dsimp [F]
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_sub_eq]
      split_ifs <;> simp [mul_comm]
    rw [hint_tsum, tsum_eq_sum (s := Finset.finAntidiagonal m n)]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_finAntidiagonal.mp hk) h
    · exact fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_finAntidiagonal.mpr h) hk
  have hre_rhs : ((n ! : ℝ) / (2 * Real.pi * lam ^ n)) *
        (∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ).re =
      ∑ k ∈ Finset.finAntidiagonal m n,
        ((Finset.univ.filter fun S : Fin n → Fin m ↦ symbolCount S = k).card : ℝ) *
          ((∏ j : Fin m, (p j).toReal ^ k j) *
            Real.exp (θ * ∑ j : Fin m, if k j = 1 then (1 : ℝ) else 0)) := by
    rw [hint_fin]
    have hsum_real : ∑ k ∈ Finset.finAntidiagonal m n,
        ∏ j : Fin m, mgfCoeff (lam * (p j).toReal) θ (k j) =
          ((∑ k ∈ Finset.finAntidiagonal m n, ∏ j : Fin m, (lam * (p j).toReal) ^ k j /
            ((k j)! : ℝ) * (if k j = 1 then Real.exp θ else 1) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [mgfCoeff]; split_ifs <;> simp
    rw [hsum_real, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_finAntidiagonal] at hk
    have hlam_prod : ∏ j : Fin m, (lam * (p j).toReal) ^ k j =
        lam ^ n * ∏ j : Fin m, (p j).toReal ^ k j := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
    have hfac_eq : (n ! : ℝ) / (∏ j : Fin m, ((k j)! : ℝ)) =
        ((Finset.univ.filter fun S : Fin n → Fin m ↦ symbolCount S = k).card : ℝ) :=
      (div_eq_iff (by positivity)).mpr
        (by exact_mod_cast (card_filter_symbolCount_mul_factorial n k hk).symm)
    have hexp_prod : ∏ j : Fin m, (if k j = 1 then Real.exp θ else 1) =
        Real.exp (θ * ∑ j : Fin m, if k j = 1 then (1 : ℝ) else 0) := by
      simp_rw [fun j : Fin m ↦ show (if k j = 1 then Real.exp θ else 1) =
          Real.exp (θ * if k j = 1 then (1 : ℝ) else 0) by split_ifs <;> simp,
        ← Real.exp_sum, ← Finset.mul_sum]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlam_ne : lam ^ n ≠ 0 := (pow_pos hlam n).ne'
    calc (n ! : ℝ) / (2 * Real.pi * lam ^ n) * (2 * Real.pi * ∏ j : Fin m,
          (lam * (p j).toReal) ^ k j / ((k j)! : ℝ) * (if k j = 1 then Real.exp θ else 1))
        = (n ! : ℝ) / (2 * Real.pi * lam ^ n) * (2 * Real.pi *
            ((∏ j : Fin m, (lam * (p j).toReal) ^ k j) / (∏ j : Fin m, ((k j)! : ℝ)) *
            (∏ j : Fin m, if k j = 1 then Real.exp θ else 1))) := by
            simp_rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
      _ = ((n ! : ℝ) / (∏ j : Fin m, ((k j)! : ℝ))) * ((∏ j : Fin m, (p j).toReal ^ k j) *
            (∏ j : Fin m, if k j = 1 then Real.exp θ else 1)) := by
            rw [hlam_prod]; field_simp [hpi_ne, hlam_ne]
      _ = ((Finset.univ.filter fun S : Fin n → Fin m ↦ symbolCount S = k).card : ℝ) *
            ((∏ j : Fin m, (p j).toReal ^ k j) *
            Real.exp (θ * ∑ j : Fin m, if k j = 1 then (1 : ℝ) else 0)) := by
            rw [hfac_eq, hexp_prod]
  rw [hre_rhs, MeasureTheory.integral_fintype (Integrable.of_finite)]
  have hmeas_S : ∀ S : Fin n → Fin m,
      (discreteSampleMeasure p n).real {S} * Real.exp (θ * (coincidenceCount S : ℝ)) =
        (∏ j : Fin m, (p j).toReal ^ symbolCount S j) *
          Real.exp (θ * ∑ j : Fin m, if symbolCount S j = 1 then (1 : ℝ) else 0) := fun S ↦ by
    rw [measureReal_def, discreteSampleMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
    have hprod_p : ∏ i : Fin n, (p.toMeasure {S i}).toReal =
        ∏ j : Fin m, (p j).toReal ^ symbolCount S j := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := S)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2,
          PMF.toMeasure_apply_singleton p j (MeasurableSet.singleton j)],
        Finset.prod_const, symbolCount_def]
    have hcoinc : (coincidenceCount S : ℝ) =
        ∑ j : Fin m, if symbolCount S j = 1 then (1 : ℝ) else 0 := by
      rw [coincidenceCount_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hprod_p, hcoinc]
  simp_rw [smul_eq_mul, hmeas_S]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n → Fin m)),
      symbolCount S ∈ Finset.finAntidiagonal m n := fun S _ ↦ by
    rw [Finset.mem_finAntidiagonal]; simp_rw [symbolCount_def]
    rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin m)) S]; simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, nsmul_eq_mul]

/-! ### Pointwise Factor Bounds and Main MGF Saddle-Point Bound -/

private lemma one_sub_cos_ge_of_abs_le {ψ : ℝ} (hψ : |ψ| ≤ Real.pi / 2) :
    0.4 * ψ ^ 2 ≤ 1 - Real.cos ψ := by
  let t : ℝ := (|ψ| / 2) / (Real.pi / 4)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hconv := strictConcaveOn_sin_Icc.concaveOn.2 (x := 0) (y := Real.pi / 4)
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp_rw [smul_eq_mul] at hconv
  rw [show (1 - t) * 0 + t * (Real.pi / 4) = |ψ| / 2 by
    dsimp [t]; rw [mul_zero, zero_add]; field_simp [Real.pi_ne_zero],
    Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_four] at hconv
  have hsin_lb : Real.sqrt 2 / Real.pi * |ψ| ≤ Real.sin (|ψ| / 2) :=
    le_of_eq_of_le (by dsimp [t]; field_simp [Real.pi_ne_zero]; ring) hconv
  have hsq : 2 / Real.pi ^ 2 * ψ ^ 2 ≤ Real.sin (|ψ| / 2) ^ 2 := by
    have hmul := pow_le_pow_left₀ (by positivity) hsin_lb 2
    have hsq_rhs : (Real.sqrt 2 / Real.pi * |ψ|) ^ 2 = 2 / Real.pi ^ 2 * ψ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), sq_abs]
    linarith
  have hcos : 1 - Real.cos ψ = 2 * Real.sin (|ψ| / 2) ^ 2 := by
    rw [← Real.cos_abs ψ]
    have h2 := Real.cos_two_mul' (|ψ| / 2)
    rw [show 2 * (|ψ| / 2) = |ψ| by ring] at h2; linarith [Real.sin_sq_add_cos_sq (|ψ| / 2)]
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by have hlt := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have h4pi : (0.4 : ℝ) ≤ 4 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
  calc 0.4 * ψ ^ 2 ≤ (4 / Real.pi ^ 2) * ψ ^ 2 := mul_le_mul_of_nonneg_right h4pi (sq_nonneg ψ)
    _ = 2 * (2 / Real.pi ^ 2 * ψ ^ 2) := by ring
    _ ≤ 2 * Real.sin (|ψ| / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 1 - Real.cos ψ := hcos.symm

private lemma exp_point_four_lt : Real.exp 0.4 < 1.5 := by
  have h := Real.exp_lt_two_add_div_two_sub (x := (0.4 : ℝ)) (by norm_num) (by norm_num)
  linarith [show ((2 + (0.4 : ℝ)) / (2 - 0.4) = 1.5) by norm_num]

private lemma exp_point_one_lt : Real.exp 0.1 < 21 / 19 := by
  have h := Real.exp_lt_two_add_div_two_sub (x := (0.1 : ℝ)) (by norm_num) (by norm_num)
  linarith [show ((2 + (0.1 : ℝ)) / (2 - 0.1) = 21 / 19) by norm_num]

private lemma re_ofReal_mul_cexp_I_mul (u ψ : ℝ) :
    ((u : ℂ) * Complex.exp (Complex.I * ψ)).re = u * Real.cos ψ := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I (ψ : ℂ), Complex.exp_ofReal_mul_I_re]

/-- Pointwise modulus bound on `mgfIntegrandFactor u θ ψ` for `0 ≤ θ ≤ 0.4`, `0 ≤ u`, and
`ψ ∈ [-π / 2, π / 2]`. -/
theorem norm_mgfIntegrandFactor_le_of_theta_nonneg {u θ ψ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 0.4)
    (hu : 0 ≤ u) (hψ0 : -(Real.pi / 2) ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2) :
    ‖mgfIntegrandFactor u θ ψ‖ ≤
      (Real.exp u + u * (Real.exp θ - 1)) * Real.exp (-0.2 * u * ψ ^ 2) := by
  have hexp_ge : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ0)
  have htri : ‖mgfIntegrandFactor u θ ψ‖ ≤ Real.exp (u * Real.cos ψ) + u * (Real.exp θ - 1) := by
    rw [mgfIntegrandFactor_def]; refine (norm_add_le _ _).trans_eq ?_
    rw [Complex.norm_exp, re_ofReal_mul_cexp_I_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu, show (Real.exp θ - 1 : ℂ) = ((Real.exp θ - 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hexp_ge,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have h1c : 0.4 * ψ ^ 2 ≤ 1 - Real.cos ψ := one_sub_cos_ge_of_abs_le (abs_le.mpr ⟨hψ0, hψ1⟩)
  let x : ℝ := 0.2 * u * ψ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hpsi_sq : ψ ^ 2 ≤ 2.5 := by
    have hpi := Real.pi_lt_d2
    have h1 : ψ ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (show 0 < Real.pi / 2 by positivity)]
      exact abs_le.mpr ⟨hψ0, hψ1⟩
    nlinarith [Real.pi_pos]
  have hx_le : x ≤ 0.5 * u := by dsimp [x]; nlinarith
  have hcos_x : u * Real.cos ψ + x ≤ u - x := by dsimp [x]; nlinarith
  have ha_le : Real.exp θ - 1 ≤ 0.5 := by
    linarith [(Real.exp_le_exp.mpr hθ1).trans exp_point_four_lt.le]
  have h05u : 0.5 * u ≤ Real.exp (u - x) := (show 0.5 * u ≤ 0.5 * u + 1 by linarith).trans
    ((Real.add_one_le_exp (0.5 * u)).trans (Real.exp_le_exp.mpr (by linarith)))
  have hexp_x1 : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx0)
  have hmain : u * (Real.exp θ - 1) * (Real.exp x - 1) ≤
      Real.exp u - Real.exp (u * Real.cos ψ + x) := by
    calc u * (Real.exp θ - 1) * (Real.exp x - 1) ≤ (0.5 * u) * (Real.exp x - 1) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha_le hu).trans_eq (mul_comm _ _))
            hexp_x1
      _ ≤ Real.exp (u - x) * (Real.exp x - 1) := mul_le_mul_of_nonneg_right h05u hexp_x1
      _ = Real.exp u - Real.exp (u - x) := by
          rw [mul_sub, mul_one, ← Real.exp_add, sub_add_cancel]
      _ ≤ Real.exp u - Real.exp (u * Real.cos ψ + x) :=
          sub_le_sub_left (Real.exp_le_exp.mpr hcos_x) _
  have hmul : (Real.exp (u * Real.cos ψ) + u * (Real.exp θ - 1)) * Real.exp x ≤
      Real.exp u + u * (Real.exp θ - 1) := by rw [add_mul, ← Real.exp_add]; linarith
  exact htri.trans (((Real.exp_neg x).symm ▸ (le_mul_inv_iff₀ (Real.exp_pos x)).mpr hmul).trans_eq
    (by dsimp [x]; ring_nf))

/-- Pointwise modulus bound on `mgfIntegrandFactor u θ ψ` for `-0.4 ≤ θ ≤ 0`, `0 ≤ u ≤ 0.1`,
and `ψ ∈ [-π / 2, π / 2]`. -/
theorem norm_mgfIntegrandFactor_le_of_theta_nonpos {u θ ψ : ℝ} (hθ0 : -0.4 ≤ θ) (hθ1 : θ ≤ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 0.1) (hψ0 : -(Real.pi / 2) ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2) :
    ‖mgfIntegrandFactor u θ ψ‖ ≤
      (Real.exp u + u * (Real.exp θ - 1)) * Real.exp (-0.2 * u * ψ ^ 2) := by
  let w : ℂ := (u : ℂ) * Complex.exp (Complex.I * ψ)
  let r : ℝ := u * Real.exp θ
  let z1 : ℂ := 1 + (r : ℂ) * Complex.exp (Complex.I * ψ)
  have hdecomp : mgfIntegrandFactor u θ ψ = z1 + (Complex.exp w - (1 + w)) := by
    rw [mgfIntegrandFactor_def]; dsimp [z1, w, r]; push_cast; ring
  have hw_norm : ‖w‖ = u := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hrem_norm : ‖Complex.exp w - (1 + w)‖ ≤ Real.exp u - (1 + u) := by
    have hbound := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 2
    simpa [Finset.sum_range_succ, hw_norm] using hbound
  have hcos_nn : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨hψ0, hψ1⟩
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 0.1 := by
    dsimp [r]; have hle : Real.exp θ ≤ 1 := Real.exp_le_one_iff.mpr hθ1; nlinarith
  have h1c_ge : 0.4 * ψ ^ 2 ≤ 1 - Real.cos ψ := one_sub_cos_ge_of_abs_le (abs_le.mpr ⟨hψ0, hψ1⟩)
  have hz1_sq : ‖z1‖ ^ 2 = (1 + r) ^ 2 - 2 * r * (1 - Real.cos ψ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z1.re = 1 + r * Real.cos ψ := by dsimp [z1]; rw [re_ofReal_mul_cexp_I_mul]
    have him : z1.im = r * Real.sin ψ := by
      dsimp [z1]; rw [zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, mul_comm Complex.I (ψ : ℂ), Complex.exp_ofReal_mul_I_im]
    rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq ψ]
  have hrp_pos : 0 < 1 + r := by linarith
  have hB : 0 ≤ (1 + r) - r * (1 - Real.cos ψ) / (1 + r) := by
    rw [sub_nonneg, div_le_iff₀ hrp_pos]
    nlinarith [mul_le_of_le_one_right hr0 (show 1 - Real.cos ψ ≤ 1 by linarith)]
  have hz1_le : ‖z1‖ ≤ (1 + r) - r * (1 - Real.cos ψ) / (1 + r) := by
    refine (abs_le_of_sq_le_sq' ?_ hB).2; rw [hz1_sq, sub_sq]
    have hsq : 0 ≤ (r * (1 - Real.cos ψ) / (1 + r)) ^ 2 := sq_nonneg _
    have hmid : 2 * (1 + r) * (r * (1 - Real.cos ψ) / (1 + r)) = 2 * r * (1 - Real.cos ψ) := by
      have : 1 + r ≠ 0 := hrp_pos.ne'; field_simp
    linarith
  have htri : ‖mgfIntegrandFactor u θ ψ‖ ≤
      (Real.exp u + u * (Real.exp θ - 1)) - r * (1 - Real.cos ψ) / (1 + r) := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans ((add_le_add hz1_le hrem_norm).trans_eq (by dsimp [r]; ring))
  let M : ℝ := Real.exp u + u * (Real.exp θ - 1)
  have hM_le : M < 21 / 19 := by
    have hneg : u * (Real.exp θ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu0 (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hθ1))
    linarith [Real.exp_le_exp.mpr hu1, exp_point_one_lt]
  have hM_nn : 0 ≤ M := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : 0 ≤ u * Real.exp θ := by positivity
    dsimp [M]; linarith
  have hexp_neg04 : 2 / 3 < Real.exp θ := by
    have h1 : Real.exp (-0.4) ≤ Real.exp θ := Real.exp_le_exp.mpr hθ0; rw [Real.exp_neg] at h1
    have h2 : (2 / 3 : ℝ) < (Real.exp 0.4)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith [exp_point_four_lt]
    linarith
  have hM_prod : 0.2 * M * (1 + r) ≤ 0.4 * Real.exp θ := by nlinarith
  have hmain : 0.2 * u * ψ ^ 2 * M ≤ r * (1 - Real.cos ψ) / (1 + r) := by
    rw [le_div_iff₀ hrp_pos]
    calc 0.2 * u * ψ ^ 2 * M * (1 + r) = (0.2 * M * (1 + r)) * (u * ψ ^ 2) := by ring
      _ ≤ (0.4 * Real.exp θ) * (u * ψ ^ 2) := mul_le_mul_of_nonneg_right hM_prod (by positivity)
      _ = r * (0.4 * ψ ^ 2) := by dsimp [r]; ring
      _ ≤ r * (1 - Real.cos ψ) := mul_le_mul_of_nonneg_left h1c_ge hr0
  exact htri.trans <| (show M - r * (1 - Real.cos ψ) / (1 + r) ≤ M * (1 - 0.2 * u * ψ ^ 2) by
    linarith).trans <| mul_le_mul_of_nonneg_left
      ((Real.one_sub_le_exp_neg (0.2 * u * ψ ^ 2)).trans_eq (by ring_nf)) hM_nn

/-- Pointwise modulus bound on `mgfIntegrandFactor u θ ψ` whenever `cos ψ ≤ 0` and `u ≥ 0`. -/
theorem norm_mgfIntegrandFactor_le_of_cos_nonpos {u : ℝ} (hu : 0 ≤ u) (θ : ℝ) {ψ : ℝ}
    (hcos : Real.cos ψ ≤ 0) :
    ‖mgfIntegrandFactor u θ ψ‖ ≤ Real.exp (u * |Real.exp θ - 1|) := by
  rw [mgfIntegrandFactor_def]
  have h1 : ‖Complex.exp ((u : ℂ) * Complex.exp (Complex.I * ψ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, re_ofReal_mul_cexp_I_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hu hcos
  have h2 : ‖(u : ℂ) * (Real.exp θ - 1 : ℂ) * Complex.exp (Complex.I * ψ)‖ =
      u * |Real.exp θ - 1| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu,
      show (Real.exp θ - 1 : ℂ) = ((Real.exp θ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact (norm_add_le _ _).trans <| (add_le_add h1 h2.le).trans
    (by linarith [Real.add_one_le_exp (u * |Real.exp θ - 1|)])

/-- Log-sum exponent `H(0)` at `λ = n * exp(-θ)` in the saddle-point bound for `K₁`. -/
def mgfPeakSum {m : ℕ} (p : PMF (Fin m)) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) * (p j).toReal) +
    (n : ℝ) * Real.exp (-θ) * (p j).toReal * (Real.exp θ - 1))

/-- Definitional unfolding of `mgfPeakSum`. -/
lemma mgfPeakSum_def {m : ℕ} (p : PMF (Fin m)) (n : ℕ) (θ : ℝ) :
    mgfPeakSum p n θ = ∑ j : Fin m, Real.log (Real.exp ((n : ℝ) * Real.exp (-θ) * (p j).toReal) +
      (n : ℝ) * Real.exp (-θ) * (p j).toReal * (Real.exp θ - 1)) := by rfl

private lemma pmf_toReal_sum_eq_one {m : ℕ} (p : PMF (Fin m)) : ∑ j : Fin m, (p j).toReal = 1 := by
  have h1 : ∑ j : Fin m, p j = 1 := by have ht := p.tsum_coe; rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top p j), h1, ENNReal.toReal_one]

private lemma continuous_mgfIntegrand {m : ℕ} (p : PMF (Fin m)) (lam θ : ℝ) (n : ℕ) :
    Continuous (mgfIntegrand p lam θ n) := by
  have hfun : mgfIntegrand p lam θ n = fun ψ : ℝ ↦ Complex.exp (-(n : ℂ) * Complex.I * ψ) *
      ∏ j : Fin m, mgfIntegrandFactor (lam * (p j).toReal) θ ψ :=
    funext (mgfIntegrand_def p lam θ n)
  rw [hfun]; simp_rw [mgfIntegrandFactor_def]; fun_prop

/-- Saddle-point Laplace/Gaussian bound on `E_p[exp(θ (K₁(S) - n))]` using `λ = n * exp(-θ)`. -/
theorem integral_exp_coincidenceCount_sub_le {m : ℕ} (p : PMF (Fin m)) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : |θ| ≤ 0.4)
    (hreg : 0 ≤ θ ∨ ∀ j : Fin m, (n : ℝ) * Real.exp (-θ) * (p j).toReal ≤ 0.1) :
    ∫ S : Fin n → Fin m, Real.exp (θ * ((coincidenceCount S : ℝ) - n))
        ∂(discreteSampleMeasure p n) ≤
      Real.exp (1 / (12 * (n : ℝ))) *
        (2 * Real.exp (mgfPeakSum p n θ - n) +
          Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let lam : ℝ := (n : ℝ) * Real.exp (-θ)
  have hlam : 0 < lam := by positivity
  simp_rw [show ∀ S : Fin n → Fin m, Real.exp (θ * ((coincidenceCount S : ℝ) - n)) =
      Real.exp (-θ * n) * Real.exp (θ * (coincidenceCount S : ℝ)) from
    fun S ↦ by rw [← Real.exp_add]; congr 1; ring]
  rw [MeasureTheory.integral_const_mul, integral_exp_coincidenceCount_eq p n hlam θ]
  have hlam_pow : Real.exp (-θ * n) / lam ^ n = 1 / (n : ℝ) ^ n := by
    dsimp [lam]; rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (-θ) = -θ * n by ring]
    have hne : Real.exp (-θ * n) ≠ 0 := Real.exp_ne_zero _
    have hnp : (n : ℝ) ^ n ≠ 0 := (pow_pos hn_pos n).ne'; field_simp
  rw [← mul_assoc, show Real.exp (-θ * n) * ((n ! : ℝ) / (2 * Real.pi * lam ^ n)) =
      ((n ! : ℝ) / (2 * Real.pi)) * (Real.exp (-θ * n) / lam ^ n) by ring,
    hlam_pow, show ((n ! : ℝ) / (2 * Real.pi)) * (1 / (n : ℝ) ^ n) =
      (n ! : ℝ) / (2 * Real.pi * (n : ℝ) ^ n) by ring]
  have hre_le : (∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ).re ≤
      ∫ ψ in (-Real.pi)..Real.pi, ‖mgfIntegrand p lam θ n ψ‖ :=
    (Complex.re_le_norm _).trans
      (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos]))
  have hcont : Continuous (fun ψ ↦ ‖mgfIntegrand p lam θ n ψ‖) :=
    (continuous_mgfIntegrand p lam θ n).norm
  have hint_split : ∫ ψ in (-Real.pi)..Real.pi, ‖mgfIntegrand p lam θ n ψ‖ =
      (∫ ψ in (-Real.pi)..(-(Real.pi / 2)), ‖mgfIntegrand p lam θ n ψ‖) +
        (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), ‖mgfIntegrand p lam θ n ψ‖) +
        (∫ ψ in (Real.pi / 2)..Real.pi, ‖mgfIntegrand p lam θ n ψ‖) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-(Real.pi / 2)) (μ := volume))
      (hcont.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2) (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2) (μ := volume))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi (μ := volume))
    linarith
  have htheta_bounds := abs_le.mp hθ
  have hlam_tail : lam * |Real.exp θ - 1| ≤ 0.5 * n := by
    have h1 : Real.exp (-θ) * |Real.exp θ - 1| ≤ 0.5 := by
      by_cases h0 : 0 ≤ θ
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h0)), mul_sub, mul_one, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero]
        have hlt : (2 / 3 : ℝ) < Real.exp (-θ) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          linarith [Real.exp_le_exp.mpr htheta_bounds.2, exp_point_four_lt]
        linarith
      · push Not at h0
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0.le)), mul_neg, mul_sub,
          mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith [Real.exp_le_exp.mpr (show -θ ≤ 0.4 by linarith), exp_point_four_lt]
    calc lam * |Real.exp θ - 1| = (n : ℝ) * (Real.exp (-θ) * |Real.exp θ - 1|) := by
          dsimp [lam]; ring
      _ ≤ (n : ℝ) * 0.5 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = 0.5 * n := by ring
  have hnorm_pref : ∀ ψ : ℝ, ‖Complex.exp (-(n : ℂ) * Complex.I * ψ)‖ = 1 := fun ψ ↦ by
    rw [show -(n : ℂ) * Complex.I * ψ = Complex.I * (((-(n : ℝ) * ψ : ℝ) : ℂ)) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  have hnorm_tail : ∀ {ψ : ℝ}, Real.cos ψ ≤ 0 →
      ‖mgfIntegrand p lam θ n ψ‖ ≤ Real.exp (0.5 * n) := fun {ψ} hcos ↦ by
    rw [mgfIntegrand_def, norm_mul, hnorm_pref, one_mul, norm_prod]
    calc ∏ j : Fin m, ‖mgfIntegrandFactor (lam * (p j).toReal) θ ψ‖
        ≤ ∏ j : Fin m, Real.exp (lam * (p j).toReal * |Real.exp θ - 1|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
            norm_mgfIntegrandFactor_le_of_cos_nonpos (mul_nonneg hlam.le ENNReal.toReal_nonneg)
              θ hcos
      _ = Real.exp (lam * |Real.exp θ - 1|) := by
          rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, pmf_toReal_sum_eq_one p, mul_one]
      _ ≤ Real.exp (0.5 * n) := Real.exp_le_exp.mpr hlam_tail
  have htail_left : ∫ ψ in (-Real.pi)..(-(Real.pi / 2)), ‖mgfIntegrand p lam θ n ψ‖ ≤
      Real.pi / 2 * Real.exp (0.5 * n) :=
    (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun ψ hψ ↦ hnorm_tail (by
        rw [← Real.cos_neg ψ]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hψ.2])
          (by linarith [hψ.1, Real.pi_pos]))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have htail_right : ∫ ψ in (Real.pi / 2)..Real.pi, ‖mgfIntegrand p lam θ n ψ‖ ≤
      Real.pi / 2 * Real.exp (0.5 * n) :=
    (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun ψ hψ ↦ hnorm_tail
        (Real.cos_nonpos_of_pi_div_two_le_of_le hψ.1 (by linarith [hψ.2, Real.pi_pos]))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hpeak_pos : ∀ j : Fin m, 0 < Real.exp (lam * (p j).toReal) +
      lam * (p j).toReal * (Real.exp θ - 1) := fun j ↦ by
    have hu : 0 ≤ lam * (p j).toReal := mul_nonneg hlam.le ENNReal.toReal_nonneg
    have h1 : 1 + lam * (p j).toReal ≤ Real.exp (lam * (p j).toReal) := by
      linarith [Real.add_one_le_exp (lam * (p j).toReal)]
    have h2 : 0 ≤ lam * (p j).toReal * Real.exp θ := by positivity
    linarith
  have hnorm_peak : ∀ ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ‖mgfIntegrand p lam θ n ψ‖ ≤
        Real.exp (mgfPeakSum p n θ) * Real.exp (-0.2 * lam * ψ ^ 2) := fun ψ hψ ↦ by
    rw [mgfIntegrand_def, norm_mul, hnorm_pref, one_mul, norm_prod]
    have hfac_le : ∀ j : Fin m, ‖mgfIntegrandFactor (lam * (p j).toReal) θ ψ‖ ≤
        (Real.exp (lam * (p j).toReal) + lam * (p j).toReal * (Real.exp θ - 1)) *
          Real.exp (-0.2 * (lam * (p j).toReal) * ψ ^ 2) := fun j ↦ by
      have hu0 : 0 ≤ lam * (p j).toReal := mul_nonneg hlam.le ENNReal.toReal_nonneg
      rcases hreg with hθ_nn | hsmall
      · exact norm_mgfIntegrandFactor_le_of_theta_nonneg hθ_nn htheta_bounds.2 hu0 hψ.1 hψ.2
      · by_cases hθ_nn : 0 ≤ θ
        · exact norm_mgfIntegrandFactor_le_of_theta_nonneg hθ_nn htheta_bounds.2 hu0 hψ.1 hψ.2
        · exact norm_mgfIntegrandFactor_le_of_theta_nonpos htheta_bounds.1 (le_of_not_ge hθ_nn) hu0
            (hsmall j) hψ.1 hψ.2
    calc ∏ j : Fin m, ‖mgfIntegrandFactor (lam * (p j).toReal) θ ψ‖
        ≤ ∏ j : Fin m, ((Real.exp (lam * (p j).toReal) + lam * (p j).toReal * (Real.exp θ - 1)) *
            Real.exp (-0.2 * (lam * (p j).toReal) * ψ ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hfac_le j)
      _ = (∏ j : Fin m, (Real.exp (lam * (p j).toReal) + lam * (p j).toReal * (Real.exp θ - 1))) *
            (∏ j : Fin m, Real.exp (-0.2 * (lam * (p j).toReal) * ψ ^ 2)) :=
          Finset.prod_mul_distrib
      _ = Real.exp (mgfPeakSum p n θ) * Real.exp (-0.2 * lam * ψ ^ 2) := by
          congr 1
          · rw [mgfPeakSum_def, Real.exp_sum]
            exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hpeak_pos j)).symm
          · rw [← Real.exp_sum, show ∑ j : Fin m, (-0.2 * (lam * (p j).toReal) * ψ ^ 2) =
              (-0.2 * lam * ψ ^ 2) * ∑ j : Fin m, (p j).toReal by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
              pmf_toReal_sum_eq_one p, mul_one]
  have hpeak_int : ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), ‖mgfIntegrand p lam θ n ψ‖ ≤
      Real.exp (mgfPeakSum p n θ) * Real.sqrt (Real.pi / (0.2 * lam)) := by
    have hle_ab : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hg_cont : Continuous (fun ψ : ℝ ↦
        Real.exp (mgfPeakSum p n θ) * Real.exp (-0.2 * lam * ψ ^ 2)) := by fun_prop
    refine (intervalIntegral.integral_mono_on hle_ab (hcont.intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) hnorm_peak).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle_ab]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hset_le := MeasureTheory.setIntegral_le_integral
      (s := Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))
      (integrable_exp_neg_mul_sq (b := 0.2 * lam) (by positivity))
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [integral_gaussian (0.2 * lam)] at hset_le; simpa [neg_mul] using hset_le
  have hint_total : (∫ ψ in (-Real.pi)..Real.pi, mgfIntegrand p lam θ n ψ).re ≤
      Real.exp (mgfPeakSum p n θ) * Real.sqrt (Real.pi / (0.2 * lam)) +
        Real.pi * Real.exp (0.5 * n) := by
    linarith [hre_le, hint_split, htail_left, htail_right, hpeak_int]
  have hrewrite : (n ! : ℝ) / (2 * Real.pi * (n : ℝ) ^ n) *
      (Real.exp (mgfPeakSum p n θ) * Real.sqrt (Real.pi / (0.2 * lam)) +
        Real.pi * Real.exp (0.5 * n)) =
      ((n ! : ℝ) * Real.exp n / (n : ℝ) ^ n) *
        (Real.exp (mgfPeakSum p n θ - n) * (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) +
          (Real.pi / (2 * Real.pi)) * Real.exp (-0.5 * n)) := by
    have hexp1 : Real.exp n * Real.exp (mgfPeakSum p n θ - n) = Real.exp (mgfPeakSum p n θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp n * Real.exp (-0.5 * n) = Real.exp (0.5 * n) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (n ! : ℝ) / (2 * Real.pi * (n : ℝ) ^ n) * (Real.exp (mgfPeakSum p n θ) *
          Real.sqrt (Real.pi / (0.2 * lam)) + Real.pi * Real.exp (0.5 * n))
        = ((n ! : ℝ) / (n : ℝ) ^ n) * (Real.exp (mgfPeakSum p n θ) *
            (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) +
            (Real.pi / (2 * Real.pi)) * Real.exp (0.5 * n)) := by ring
      _ = ((n ! : ℝ) * Real.exp n / (n : ℝ) ^ n) * (Real.exp (mgfPeakSum p n θ - n) *
            (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) +
            (Real.pi / (2 * Real.pi)) * Real.exp (-0.5 * n)) := by rw [← hexp1, ← hexp2]; ring
  have hsq : (Real.sqrt (2 * Real.pi * n) *
      (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi))) ^ 2 = 2.5 * Real.exp θ := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp [lam]; rw [Real.exp_neg]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
  have hcoeff1 : Real.sqrt (2 * Real.pi * n) *
      (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) ≤ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2; rw [hsq]
    linarith [Real.exp_le_exp.mpr htheta_bounds.2, exp_point_four_lt]
  have hcoeff2 : Real.sqrt (2 * Real.pi * n) * (Real.pi / (2 * Real.pi)) =
      Real.sqrt (Real.pi * n / 2) := by
    rw [show Real.pi * n / 2 = (2 * Real.pi * n) / 4 by ring, Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [Real.pi_ne_zero]
  refine (mul_le_mul_of_nonneg_left hint_total (by positivity)).trans ?_; rw [hrewrite]
  calc ((n ! : ℝ) * Real.exp n / (n : ℝ) ^ n) *
        (Real.exp (mgfPeakSum p n θ - n) * (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) +
          (Real.pi / (2 * Real.pi)) * Real.exp (-0.5 * n))
      ≤ (Real.sqrt (2 * Real.pi * n) * Real.exp (1 / (12 * (n : ℝ)))) *
          (Real.exp (mgfPeakSum p n θ - n) * (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi)) +
            (Real.pi / (2 * Real.pi)) * Real.exp (-0.5 * n)) :=
        mul_le_mul_of_nonneg_right (factorial_mul_exp_div_pow_le hn) (by positivity)
    _ = Real.exp (1 / (12 * (n : ℝ))) * ((Real.sqrt (2 * Real.pi * n) *
            (Real.sqrt (Real.pi / (0.2 * lam)) / (2 * Real.pi))) * Real.exp (mgfPeakSum p n θ - n) +
          (Real.sqrt (2 * Real.pi * n) * (Real.pi / (2 * Real.pi))) * Real.exp (-0.5 * n)) := by
        ring
    _ ≤ Real.exp (1 / (12 * (n : ℝ))) *
          (2 * Real.exp (mgfPeakSum p n θ - n) +
            Real.sqrt (Real.pi * n / 2) * Real.exp (-0.5 * n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le; rw [hcoeff2]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (Real.exp_pos _).le) le_rfl

end Papers.arxiv_2110_06325
