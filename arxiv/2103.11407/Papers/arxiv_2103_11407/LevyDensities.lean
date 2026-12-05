module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Lévy Densities, Generalized Gamma Laplace Exponent, and Moment Integrals

Real-variable Lévy density definitions, integrability, closed-form Laplace exponents, and moment
identities for Hierarchical Spike-and-Slab Indian Buffet Processes (`arXiv:2103.11407v1`).

## Main declarations

* Stable-Beta and Beta Lévy densities: `sbpLevyDensity`, `bpLevyDensity`,
  `sbpLevyDensity_zero_one`, `integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity`,
  `integral_pow_mul_one_sub_pow_mul_sbpLevyDensity`,
  `integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma`,
  `integrableOn_mul_one_sub_pow_mul_sbpLevyDensity`, `integrableOn_min_one_mul_sbpLevyDensity`,
  `integral_mul_one_sub_pow_mul_sbpLevyDensity_eq_beta`,
  `integral_mul_one_sub_pow_mul_sbpLevyDensity`,
  `integrableOn_one_sub_one_sub_pow_mul_sbpLevyDensity`,
  `integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum`,
  `integral_one_sub_one_sub_pow_mul_sbpLevyDensity`,
  `integral_one_sub_one_sub_pow_mul_bpLevyDensity`.
* Generalized Gamma Lévy density, 3-regime Laplace exponent, and moments: `ggLevyDensity`,
  `ggLevyDensity_zero`, `ggLaplaceExponent`, `ggLaplaceExponent_pos_val`,
  `integrableOn_one_sub_exp_mul_ggLevyDensity`, `integral_one_sub_exp_mul_ggLevyDensity`,
  `integrableOn_min_one_mul_ggLevyDensity`, `integrableOn_pow_exp_mul_ggLevyDensity`,
  `integral_pow_exp_mul_ggLevyDensity`.

## Source correspondence

Section 1.2 (`stablebetauni`) and Section 2.1 (`BLaplaceexponent`, `GGLevy`, `rfunction`) of
`arXiv:2103.11407v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Nat

namespace Papers.arxiv_2103_11407

/-! ### Private Helpers -/

private lemma one_sub_one_sub_pow_eq_sum_Icc (M : ℕ) (u : ℝ) :
    1 - (1 - u) ^ M = ∑ i ∈ Finset.Icc 1 M, u * (1 - u) ^ (i - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ← ih, Nat.add_sub_cancel]; ring

/-! ## Section 1: Stable-Beta and Beta Lévy Densities -/

/-- Stable-Beta Lévy density `ρ_{α,β}(p) = θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1)` on `(0, 1)`. -/
def sbpLevyDensity (α β θ p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1) else 0

/-- Unfolding lemma for `sbpLevyDensity`. -/
theorem sbpLevyDensity_def (α β θ p : ℝ) : sbpLevyDensity α β θ p =
    if 0 < p ∧ p < 1 then θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1) else 0 := (rfl)

@[simp, grind =]
theorem sbpLevyDensity_of_mem (α β θ : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    sbpLevyDensity α β θ p = θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1) := by
  simp [sbpLevyDensity, hp.1, hp.2]

@[simp, grind =]
theorem sbpLevyDensity_of_notMem (α β θ : ℝ) {p : ℝ} (hp : p ∉ Ioo (0 : ℝ) 1) :
    sbpLevyDensity α β θ p = 0 := by simp only [mem_Ioo] at hp; simp [sbpLevyDensity, hp]

/-- For `0 ≤ θ`, the stable-Beta Lévy density is everywhere nonnegative. -/
theorem sbpLevyDensity_nonneg {α β θ : ℝ} (hθ : 0 ≤ θ) (p : ℝ) :
    0 ≤ sbpLevyDensity α β θ p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [sbpLevyDensity_of_mem _ _ _ hp]
    exact mul_nonneg (mul_nonneg hθ (Real.rpow_nonneg hp.1.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _)
  · simp [hp]

/-- The stable-Beta Lévy density is Borel measurable in `p`. -/
@[fun_prop]
theorem measurable_sbpLevyDensity (α β θ : ℝ) : Measurable (sbpLevyDensity α β θ) := by
  unfold sbpLevyDensity; exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- The homogeneous Beta process Lévy density `ρ(p) = θ * p⁻¹` on `(0, 1)` (and `0` outside). -/
def bpLevyDensity (θ p : ℝ) : ℝ := if 0 < p ∧ p < 1 then θ * p⁻¹ else 0

/-- Unfolding lemma for `bpLevyDensity`. -/
theorem bpLevyDensity_def (θ p : ℝ) :
    bpLevyDensity θ p = if 0 < p ∧ p < 1 then θ * p⁻¹ else 0 := (rfl)

@[simp, grind =]
theorem bpLevyDensity_of_mem (θ : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bpLevyDensity θ p = θ * p⁻¹ := by simp [bpLevyDensity, hp.1, hp.2]

@[simp, grind =]
theorem bpLevyDensity_of_notMem (θ : ℝ) {p : ℝ} (hp : p ∉ Ioo (0 : ℝ) 1) :
    bpLevyDensity θ p = 0 := by simp only [mem_Ioo] at hp; simp [bpLevyDensity, hp]

/-- For `0 ≤ θ`, the Beta Lévy density is everywhere nonnegative. -/
theorem bpLevyDensity_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (p : ℝ) : 0 ≤ bpLevyDensity θ p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [bpLevyDensity_of_mem _ hp]; exact mul_nonneg hθ (inv_nonneg.mpr hp.1.le)
  · rw [bpLevyDensity_of_notMem _ hp]

/-- The Beta Lévy density is Borel measurable in `p`. -/
@[fun_prop]
theorem measurable_bpLevyDensity (θ : ℝ) : Measurable (bpLevyDensity θ) := by
  unfold bpLevyDensity; exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- Setting `α = 0` and `β = 1` in `sbpLevyDensity` recovers `bpLevyDensity`. -/
theorem sbpLevyDensity_zero_one (θ p : ℝ) : sbpLevyDensity 0 1 θ p = bpLevyDensity θ p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [sbpLevyDensity_of_mem _ _ _ hp, bpLevyDensity_of_mem _ hp]; simp [Real.rpow_neg_one]
  · rw [sbpLevyDensity_of_notMem _ _ _ hp, bpLevyDensity_of_notMem _ hp]

private lemma sbp_binomial_integrand_eq {α β θ : ℝ} {m M : ℕ} (hmM : m ≤ M) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p =
      θ * (p ^ (((m : ℝ) - α) - 1) * (1 - p) ^ (((M : ℝ) - m + β + α) - 1)) := by
  rw [sbpLevyDensity_of_mem _ _ _ hp]
  have hp_pow : p ^ m * p ^ (-α - 1) = p ^ (((m : ℝ) - α) - 1) := by
    rw [← Real.rpow_natCast p m, ← Real.rpow_add hp.1]; congr 1; ring
  have hq_pow : (1 - p) ^ (M - m) * (1 - p) ^ (β + α - 1) =
      (1 - p) ^ (((M : ℝ) - m + β + α) - 1) := by
    rw [← Real.rpow_natCast (1 - p) (M - m), ← Real.rpow_add (sub_pos.mpr hp.2),
      Nat.cast_sub hmM]
    congr 1; ring
  rw [← hp_pow, ← hq_pow]; ring

/-- Integrability of `p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p` on `(0, 1)`. -/
theorem integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} {m M : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hm : 1 ≤ m) (hmM : m ≤ M) :
    IntegrableOn (fun p ↦ p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p) (Ioo 0 1) := by
  have ha : 0 < (m : ℝ) - α := by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  have hb : 0 < (M : ℝ) - m + β + α := by linarith [(by exact_mod_cast hmM : (m : ℝ) ≤ M)]
  exact IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).const_mul θ)
    (fun p hp ↦ (sbp_binomial_integrand_eq hmM hp).symm) measurableSet_Ioo

/-- Beta closed form for `∫ p in Ioo 0 1, p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p`. -/
theorem integral_pow_mul_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} {m M : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p =
      θ * ProbabilityTheory.beta ((m : ℝ) - α) ((M : ℝ) - m + β + α) := by
  have ha : 0 < (m : ℝ) - α := by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  have hb : 0 < (M : ℝ) - m + β + α := by linarith [(by exact_mod_cast hmM : (m : ℝ) ≤ M)]
  rw [setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ sbp_binomial_integrand_eq hmM hp,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

/-- Gamma quotient form for `∫ p in Ioo 0 1, p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p`. -/
theorem integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma {α β θ : ℝ} {m M : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∫ p in Ioo (0 : ℝ) 1, p ^ m * (1 - p) ^ (M - m) * sbpLevyDensity α β θ p =
      θ * (Real.Gamma ((m : ℝ) - α) * Real.Gamma ((M : ℝ) - m + β + α) /
        Real.Gamma ((M : ℝ) + β)) := by
  rw [integral_pow_mul_one_sub_pow_mul_sbpLevyDensity hα hβα hm hmM, ProbabilityTheory.beta,
    show ((m : ℝ) - α) + ((M : ℝ) - m + β + α) = (M : ℝ) + β by ring]

/-- Integrability of `p * (1 - p) ^ (i - 1) * sbpLevyDensity α β θ p` on `(0, 1)` for `i ≥ 1`. -/
theorem integrableOn_mul_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} {i : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hi : 1 ≤ i) :
    IntegrableOn (fun p ↦ p * (1 - p) ^ (i - 1) * sbpLevyDensity α β θ p) (Ioo 0 1) := by
  simpa only [pow_one] using
    integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity (θ := θ) hα hβα le_rfl hi

/-- Stable-Beta Lévy integrability: `∫₀^∞ min p 1 * sbpLevyDensity α β θ p dp < ∞`. -/
theorem integrableOn_min_one_mul_sbpLevyDensity {α β θ : ℝ} (hα : α < 1) (hβα : 0 < β + α) :
    IntegrableOn (fun p ↦ min p 1 * sbpLevyDensity α β θ p) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union]
  exact ⟨(integrableOn_mul_one_sub_pow_mul_sbpLevyDensity (θ := θ) hα hβα le_rfl).congr_fun
      (fun p hp ↦ by simp [min_eq_left hp.2.le]) measurableSet_Ioo,
    integrableOn_zero.congr_fun (fun p hp ↦ by
      rw [sbpLevyDensity_of_notMem _ _ _ (fun h ↦ not_lt_of_ge hp h.2), mul_zero])
      measurableSet_Ici⟩

/-- Beta closed form for the `i`-th Bernoulli HIBP inclusion rate under `sbpLevyDensity`. -/
theorem integral_mul_one_sub_pow_mul_sbpLevyDensity_eq_beta {α β θ : ℝ} {i : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hi : 1 ≤ i) :
    ∫ p in Ioo (0 : ℝ) 1, p * (1 - p) ^ (i - 1) * sbpLevyDensity α β θ p =
      θ * ProbabilityTheory.beta (1 - α) (β + α + (i : ℝ) - 1) := by
  have h := integral_pow_mul_one_sub_pow_mul_sbpLevyDensity (θ := θ) hα hβα le_rfl hi
  simp only [pow_one, Nat.cast_one] at h
  rwa [show (i : ℝ) - 1 + β + α = β + α + (i : ℝ) - 1 by ring] at h

/-- Gamma quotient form for the `i`-th Bernoulli HIBP inclusion rate under `sbpLevyDensity`. -/
theorem integral_mul_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} {i : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hi : 1 ≤ i) :
    ∫ p in Ioo (0 : ℝ) 1, p * (1 - p) ^ (i - 1) * sbpLevyDensity α β θ p =
      θ * Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)) := by
  have h := integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma (θ := θ) hα hβα le_rfl hi
  simp only [pow_one, Nat.cast_one] at h
  rw [h, show (i : ℝ) - 1 + β + α = β + α + (i : ℝ) - 1 by ring, add_comm (i : ℝ) β]; ring

/-- Integrability of `(1 - (1 - p) ^ M) * sbpLevyDensity α β θ p` on `(0, 1)`. -/
theorem integrableOn_one_sub_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} (M : ℕ)
    (hα : α < 1) (hβα : 0 < β + α) :
    IntegrableOn (fun p ↦ (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p) (Ioo 0 1) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum _ fun _ hi ↦
      integrableOn_mul_one_sub_pow_mul_sbpLevyDensity hα hβα (Finset.mem_Icc.mp hi).1)
    (fun _ _ ↦ by rw [one_sub_one_sub_pow_eq_sum_Icc, Finset.sum_mul]) measurableSet_Ioo

/-- Telescoping sum for `∫ p in Ioo 0 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p`. -/
theorem integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum {α β θ : ℝ} (M : ℕ)
    (hα : α < 1) (hβα : 0 < β + α) :
    ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p =
      ∑ i ∈ Finset.Icc 1 M,
        ∫ p in Ioo (0 : ℝ) 1, p * (1 - p) ^ (i - 1) * sbpLevyDensity α β θ p := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ by
    rw [one_sub_one_sub_pow_eq_sum_Icc, Finset.sum_mul])]
  exact integral_finsetSum _ fun _ hi ↦
    integrableOn_mul_one_sub_pow_mul_sbpLevyDensity hα hβα (Finset.mem_Icc.mp hi).1

/-- Beta-sum closed form for the stable-Beta total rate `ψ(M)`. -/
theorem integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum_beta {α β θ : ℝ} (M : ℕ)
    (hα : α < 1) (hβα : 0 < β + α) :
    ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p =
      θ * ∑ i ∈ Finset.Icc 1 M, ProbabilityTheory.beta (1 - α) (β + α + (i : ℝ) - 1) := by
  rw [integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum M hα hβα, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hi ↦
    integral_mul_one_sub_pow_mul_sbpLevyDensity_eq_beta hα hβα (Finset.mem_Icc.mp hi).1

/-- Gamma-sum closed form for the stable-Beta total rate `ψ(M)`. -/
theorem integral_one_sub_one_sub_pow_mul_sbpLevyDensity {α β θ : ℝ} (M : ℕ)
    (hα : α < 1) (hβα : 0 < β + α) :
    ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * sbpLevyDensity α β θ p =
      θ * ∑ i ∈ Finset.Icc 1 M,
        Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)) := by
  rw [integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum M hα hβα, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ hi ↦ ?_
  rw [integral_mul_one_sub_pow_mul_sbpLevyDensity hα hβα (Finset.mem_Icc.mp hi).1]; ring

/-- Harmonic-sum closed form for `BP(θ)`: `ψ(M) = θ * ∑_{i=1}^M 1 / i`. -/
theorem integral_one_sub_one_sub_pow_mul_bpLevyDensity (θ : ℝ) (M : ℕ) :
    ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * bpLevyDensity θ p =
      θ * ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹ := by
  have hsbp : (fun p ↦ (1 - (1 - p) ^ M) * bpLevyDensity θ p) =
      fun p ↦ (1 - (1 - p) ^ M) * sbpLevyDensity 0 1 θ p := by ext p; rw [sbpLevyDensity_zero_one]
  rw [hsbp, integral_one_sub_one_sub_pow_mul_sbpLevyDensity_eq_sum_beta M zero_lt_one (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  rw [sub_zero, show (1 : ℝ) + 0 + (i : ℝ) - 1 = i by ring,
    ProbabilityTheory.beta_one_left hi_pos, one_div]

/-! ## Section 2: Generalized Gamma Lévy Density, Laplace Exponent, and Moments -/

/-- The generalized Gamma Lévy density `θ / Γ(1 - α) * x ^ (-α - 1) * exp (-ζ * x)` on `(0, ∞)`. -/
def ggLevyDensity (α ζ θ x : ℝ) : ℝ :=
  if 0 < x then θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x) else 0

/-- Unfolding lemma for `ggLevyDensity`. -/
theorem ggLevyDensity_def (α ζ θ x : ℝ) : ggLevyDensity α ζ θ x =
    if 0 < x then θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x) else 0 := (rfl)

@[simp, grind =]
theorem ggLevyDensity_of_pos (α ζ θ : ℝ) {x : ℝ} (hx : 0 < x) :
    ggLevyDensity α ζ θ x = θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x) := by
  simp [ggLevyDensity, hx]

@[simp, grind =]
theorem ggLevyDensity_of_nonpos (α ζ θ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    ggLevyDensity α ζ θ x = 0 := by simp [ggLevyDensity, hx.not_gt]

/-- For `α < 1` and `0 ≤ θ`, the generalized Gamma Lévy density is everywhere nonnegative. -/
theorem ggLevyDensity_nonneg {α ζ θ : ℝ} (hα : α < 1) (hθ : 0 ≤ θ) (x : ℝ) :
    0 ≤ ggLevyDensity α ζ θ x := by
  by_cases hx : 0 < x
  · rw [ggLevyDensity_of_pos _ _ _ hx]
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    exact mul_nonneg (mul_nonneg (div_nonneg hθ hG.le) (Real.rpow_nonneg hx.le _))
      (Real.exp_pos _).le
  · rw [ggLevyDensity_of_nonpos _ _ _ (le_of_not_gt hx)]

/-- The generalized Gamma Lévy density is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_ggLevyDensity (α ζ θ : ℝ) : Measurable (ggLevyDensity α ζ θ) := by
  unfold ggLevyDensity; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- At `α = 0`, `ggLevyDensity` reduces to the Gamma process density `θ / x * exp (-ζ * x)`. -/
theorem ggLevyDensity_zero (ζ θ x : ℝ) :
    ggLevyDensity 0 ζ θ x = if 0 < x then θ / x * Real.exp (-ζ * x) else 0 := by
  by_cases hx : 0 < x
  · rw [ggLevyDensity_of_pos _ _ _ hx, ite_eq_left hx]; simp [Real.rpow_neg_one, div_eq_mul_inv]
  · rw [ggLevyDensity_of_nonpos _ _ _ (le_of_not_gt hx), ite_eq_right hx]

/-- Generalized Gamma Laplace exponent `ψ_{α,ζ}(κ)` across `α > 0`, `α = 0`, and `α < 0`. -/
def ggLaplaceExponent (α ζ κ : ℝ) : ℝ :=
  if 0 < α then ((κ + ζ) ^ α - ζ ^ α) / α
  else if α = 0 then Real.log (1 + κ / ζ) else (ζ ^ α - (κ + ζ) ^ α) / (-α)

/-- Unfolding lemma for `ggLaplaceExponent`. -/
theorem ggLaplaceExponent_def (α ζ κ : ℝ) : ggLaplaceExponent α ζ κ =
    if 0 < α then ((κ + ζ) ^ α - ζ ^ α) / α
    else if α = 0 then Real.log (1 + κ / ζ) else (ζ ^ α - (κ + ζ) ^ α) / (-α) := (rfl)

/-- For `0 < α`, `ggLaplaceExponent α ζ κ` equals `((κ + ζ) ^ α - ζ ^ α) / α`. -/
theorem ggLaplaceExponent_pos {α : ℝ} (hα : 0 < α) (ζ κ : ℝ) :
    ggLaplaceExponent α ζ κ = ((κ + ζ) ^ α - ζ ^ α) / α := by simp [ggLaplaceExponent, hα]

/-- At `α = 0`, `ggLaplaceExponent 0 ζ κ` equals `log (1 + κ / ζ)`. -/
theorem ggLaplaceExponent_zero (ζ κ : ℝ) :
    ggLaplaceExponent 0 ζ κ = Real.log (1 + κ / ζ) := by simp [ggLaplaceExponent]

/-- For `α < 0`, `ggLaplaceExponent α ζ κ` equals `(ζ ^ α - (κ + ζ) ^ α) / (-α)`. -/
theorem ggLaplaceExponent_neg {α : ℝ} (hα : α < 0) (ζ κ : ℝ) :
    ggLaplaceExponent α ζ κ = (ζ ^ α - (κ + ζ) ^ α) / (-α) := by
  simp [ggLaplaceExponent, hα.not_gt, hα.ne]

@[simp]
theorem ggLaplaceExponent_zero_right (α ζ : ℝ) : ggLaplaceExponent α ζ 0 = 0 := by
  by_cases hα : 0 < α
  · simp [ggLaplaceExponent_pos hα]
  · by_cases hα0 : α = 0
    · simp [hα0, ggLaplaceExponent_zero]
    · simp [ggLaplaceExponent_neg (lt_of_le_of_ne (le_of_not_gt hα) hα0)]

/-- For `0 < κ`, `0 ≤ ζ`, and `α ≤ 0 → 0 < ζ`, `ggLaplaceExponent α ζ κ` is strictly positive. -/
theorem ggLaplaceExponent_pos_val {α ζ κ : ℝ} (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ)
    (hκ : 0 < κ) : 0 < ggLaplaceExponent α ζ κ := by
  by_cases hα : 0 < α
  · rw [ggLaplaceExponent_pos hα]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow hζ (by linarith) hα)) hα
  · by_cases hα0 : α = 0
    · subst hα0; rw [ggLaplaceExponent_zero]
      exact Real.log_pos (by linarith [div_pos hκ (hζ_pos le_rfl)])
    · have hα_neg : α < 0 := lt_of_le_of_ne (le_of_not_gt hα) hα0
      have hδ : 0 < -α := neg_pos.mpr hα_neg
      have hζp : 0 < ζ := hζ_pos hα_neg.le
      rw [ggLaplaceExponent_neg hα_neg]
      have hlt : (κ + ζ) ^ α < ζ ^ α := by
        rw [show α = -(-α) by ring, Real.rpow_neg (by linarith), Real.rpow_neg hζp.le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hζp (-α))
          (Real.rpow_lt_rpow hζp.le (by linarith) hδ)
      exact div_pos (sub_pos.mpr hlt) hδ

/-- For `0 ≤ κ`, `0 ≤ ζ`, and `α ≤ 0 → 0 < ζ`, `ggLaplaceExponent α ζ κ` is nonnegative. -/
theorem ggLaplaceExponent_nonneg {α ζ κ : ℝ} (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ)
    (hκ : 0 ≤ κ) : 0 ≤ ggLaplaceExponent α ζ κ := by
  rcases eq_or_lt_of_le hκ with rfl | hκp
  · simp
  · exact (ggLaplaceExponent_pos_val hζ hζ_pos hκp).le

private lemma integral_exp_neg_mul_Ioo {x κ : ℝ} (hx : 0 < x) (hκ : 0 < κ) :
    ∫ t in Ioo (0 : ℝ) κ, Real.exp (-x * t) = (1 - Real.exp (-x * κ)) / x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hκ.le]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) κ,
      HasDerivAt (fun u ↦ -Real.exp (-x * u) / x) (Real.exp (-x * t)) t := by
    intro t _
    have hd : HasDerivAt (fun u ↦ -x * u) (-x) t := by
      simpa using (hasDerivAt_id t).const_mul (-x)
    refine (hd.exp.neg.div_const x).congr_deriv ?_
    field_simp [hx.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 κ)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma gg_tonelli_fubini {α ζ κ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hκ : 0 < κ) :
    IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ 1 x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ 1 x =
        ggLaplaceExponent α ζ κ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) κ)
  let g : ℝ → ℝ → ℝ :=
    fun x t ↦ (Real.Gamma (1 - α))⁻¹ * (x ^ (-α) * Real.exp (-((t + ζ) * x)))
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hinner_int : ∀ t ∈ Ioo (0 : ℝ) κ, Integrable (fun x ↦ g x t) μ := fun t ht ↦
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (r := t + ζ)
        (by linarith) (by linarith [ht.1, hζ])).const_mul (Real.Gamma (1 - α))⁻¹)
      (fun x _ ↦ by simp only [g, sub_sub_cancel_left]) measurableSet_Ioi
  have hinner_val : ∀ t ∈ Ioo (0 : ℝ) κ, ∫ x, g x t ∂μ = (t + ζ) ^ (α - 1) := by
    intro t ht; have htζ : 0 < t + ζ := by linarith [ht.1, hζ]
    have heq : ∫ x in Ioi (0 : ℝ), g x t = (Real.Gamma (1 - α))⁻¹ *
        ∫ x in Ioi (0 : ℝ), x ^ ((1 - α) - 1) * Real.exp (-((t + ζ) * x)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [g, sub_sub_cancel_left]
    rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) htζ,
      one_div, Real.inv_rpow htζ.le, ← Real.rpow_neg htζ.le,
      show -(1 - α) = α - 1 by ring, mul_comm ((t + ζ) ^ (α - 1)) _, ← mul_assoc,
      inv_mul_cancel₀ hG_pos.ne', one_mul]
  have hinner_norm : ∀ t ∈ Ioo (0 : ℝ) κ, ∫ x, ‖g x t‖ ∂μ = (t + ζ) ^ (α - 1) := fun t ht ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ Real.norm_of_nonneg (mul_nonneg
      (inv_nonneg.mpr hG_pos.le) (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
      (Real.exp_pos _).le))), hinner_val t ht]
  have houter_int : IntegrableOn (fun t : ℝ ↦ (t + ζ) ^ (α - 1)) (Ioo 0 κ) := by
    rcases eq_or_lt_of_le hζ with rfl | hζp
    · have hα_pos : 0 < α := lt_of_not_ge fun hle ↦ (hζ_pos hle).false
      simpa only [add_zero] using
        (intervalIntegral.integrableOn_Ioo_rpow_iff hκ).mpr (by linarith : -1 < α - 1)
    · exact (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by linarith [ht.1, hζp])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_prod : Integrable (Function.uncurry g) (μ.prod ν) :=
    (integrable_prod_iff' (by fun_prop : Measurable (Function.uncurry g)).aestronglyMeasurable).mpr
      ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hinner_int),
       houter_int.congr_fun (fun t ht ↦ (hinner_norm t ht).symm) measurableSet_Ioo⟩
  have h_x_slice : ∀ x ∈ Ioi (0 : ℝ),
      ∫ t, g x t ∂ν = (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ 1 x := by
    intro x hx
    have hpull : ∫ t in Ioo (0 : ℝ) κ, g x t =
        ((Real.Gamma (1 - α))⁻¹ * x ^ (-α) * Real.exp (-ζ * x)) *
          ∫ t in Ioo (0 : ℝ) κ, Real.exp (-x * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp only [g, show -((t + ζ) * x) = -ζ * x + -x * t by ring, Real.exp_add]; ring
    rw [hpull, integral_exp_neg_mul_Ioo hx hκ, ggLevyDensity_of_pos _ _ _ hx]
    have hpow : x ^ (-α) * x⁻¹ = x ^ (-α - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, sub_eq_add_neg]
    rw [div_eq_mul_inv, one_div, ← hpow]; ring
  refine ⟨IntegrableOn.congr_fun hg_prod.integral_prod_left
    (fun x hx ↦ h_x_slice x hx) measurableSet_Ioi, ?_⟩
  have hswap := integral_integral_swap hg_prod
  rw [setIntegral_congr_fun measurableSet_Ioi h_x_slice,
    setIntegral_congr_fun measurableSet_Ioo hinner_val] at hswap
  rw [hswap, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hκ.le,
    intervalIntegral.integral_comp_add_right (fun u ↦ u ^ (α - 1)) ζ, zero_add]
  by_cases hα_pos : 0 < α
  · rw [ggLaplaceExponent_pos hα_pos]
    simpa only [sub_add_cancel] using _root_.integral_rpow (a := ζ) (b := κ + ζ)
      (r := α - 1) (Or.inl (by linarith))
  · by_cases hα0 : α = 0
    · subst hα0; have hζp : 0 < ζ := hζ_pos le_rfl; rw [ggLaplaceExponent_zero]
      rw [intervalIntegral.integral_congr
          (fun u _ ↦ (by simp [Real.rpow_neg_one] : u ^ ((0 : ℝ) - 1) = u⁻¹)),
        _root_.integral_inv_of_pos hζp (by linarith)]
      congr 1; field_simp [hζp.ne']; ring
    · have hα_neg : α < 0 := lt_of_le_of_ne (le_of_not_gt hα_pos) hα0
      have hζp : 0 < ζ := hζ_pos hα_neg.le
      rw [ggLaplaceExponent_neg hα_neg]
      have h := _root_.integral_rpow (a := ζ) (b := κ + ζ) (r := α - 1)
        (Or.inr ⟨by linarith, notMem_uIcc_of_lt hζp (by linarith)⟩)
      simp only [sub_add_cancel] at h; rw [h]; ring

private lemma ggLevyDensity_eq_mul_one (α ζ θ x : ℝ) :
    ggLevyDensity α ζ θ x = θ * ggLevyDensity α ζ 1 x := by
  by_cases hx : 0 < x
  · rw [ggLevyDensity_of_pos _ _ _ hx, ggLevyDensity_of_pos _ _ _ hx]; ring
  · rw [ggLevyDensity_of_nonpos _ _ _ (le_of_not_gt hx),
      ggLevyDensity_of_nonpos _ _ _ (le_of_not_gt hx), mul_zero]

/-- Integrability of `(1 - exp (-x * κ)) * ggLevyDensity α ζ θ x` on `(0, ∞)` across all three
regimes (`0 < α < 1` with `ζ ≥ 0`, `α = 0` with `ζ > 0`, and `α < 0` with `ζ > 0`) for `0 ≤ κ`. -/
theorem integrableOn_one_sub_exp_mul_ggLevyDensity {α ζ θ κ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hκ : 0 ≤ κ) :
    IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ θ x) (Ioi 0) := by
  rcases eq_or_lt_of_le hκ with rfl | hκp
  · simp
  · exact IntegrableOn.congr_fun ((gg_tonelli_fubini hα hζ hζ_pos hκp).1.const_mul θ)
      (fun x _ ↦ by rw [ggLevyDensity_eq_mul_one α ζ θ x]; ring) measurableSet_Ioi

/-- **Generalized Gamma Laplace exponent across all three regimes** (`0 < α < 1` with `ζ ≥ 0`,
`α = 0` with `ζ > 0`, and `α < 0` with `ζ > 0`):
`∫₀^∞ (1 - exp (-x * κ)) * ggLevyDensity α ζ θ x dx = θ * ggLaplaceExponent α ζ κ` for `0 ≤ κ`. -/
theorem integral_one_sub_exp_mul_ggLevyDensity {α ζ θ κ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hκ : 0 ≤ κ) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ θ x =
      θ * ggLaplaceExponent α ζ κ := by
  rcases eq_or_lt_of_le hκ with rfl | hκp
  · simp
  · have hcongr : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ θ x =
        θ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * ggLevyDensity α ζ 1 x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [ggLevyDensity_eq_mul_one α ζ θ x]; ring
    rw [hcongr, (gg_tonelli_fubini hα hζ hζ_pos hκp).2]

/-- The generalized Gamma Lévy density satisfies `∫₀^∞ min x 1 * ggLevyDensity α ζ θ x dx < ∞`
across all three regimes. -/
theorem integrableOn_min_one_mul_ggLevyDensity {α ζ θ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) :
    IntegrableOn (fun x ↦ min x 1 * ggLevyDensity α ζ θ x) (Ioi 0) := by
  set C : ℝ := max 2 (1 - Real.exp (-1))⁻¹
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbase := (integrableOn_one_sub_exp_mul_ggLevyDensity (θ := |θ|) hα hζ hζ_pos
    zero_le_one).const_mul C
  have hmeas : AEStronglyMeasurable (fun x ↦ min x 1 * ggLevyDensity α ζ θ x)
      (volume.restrict (Ioi 0)) :=
    ((continuous_id.min continuous_const).measurable.mul
      (measurable_ggLevyDensity α ζ θ)).aestronglyMeasurable
  refine hbase.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx0 : 0 < x)
  have h1x : 0 ≤ 1 - Real.exp (-x * 1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hmin_bound : min x 1 ≤ C * (1 - Real.exp (-x * 1)) := by
    rw [mul_one]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [min_eq_left hx1]
      have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
      have hdiv : x / 2 ≤ 1 - (1 + x)⁻¹ := by
        have h1x_pos : (0 : ℝ) < 1 + x := by linarith
        rw [div_le_iff₀ two_pos, show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring,
          mul_comm, ← mul_div_assoc, le_div_iff₀ h1x_pos]; nlinarith
      exact (show x ≤ 2 * (1 - Real.exp (-x)) by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by simpa using h1x))
    · rw [min_eq_right hx1.le]
      have h1_le : 1 ≤ (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-x)) :=
        (inv_mul_cancel₀ h1e.ne').symm.trans_le (mul_le_mul_of_nonneg_left
          (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1) (inv_nonneg.mpr h1e.le))
      exact h1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by simpa using h1x))
  have hgg_nn : 0 ≤ ggLevyDensity α ζ |θ| x := ggLevyDensity_nonneg hα (abs_nonneg θ) x
  have hgg_abs : |ggLevyDensity α ζ θ x| = ggLevyDensity α ζ |θ| x := by
    rw [ggLevyDensity_eq_mul_one α ζ θ x, abs_mul,
      abs_of_nonneg (ggLevyDensity_nonneg hα zero_le_one x), ← ggLevyDensity_eq_mul_one α ζ |θ| x]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min hx0.le zero_le_one), hgg_abs]
  exact (mul_le_mul_of_nonneg_right hmin_bound hgg_nn).trans_eq (by ring)

private lemma gg_moment_integrand_eq {α ζ θ κ : ℝ} {m : ℕ} {x : ℝ} (hx : 0 < x) :
    x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ x =
      (θ / Real.Gamma (1 - α)) * (x ^ ((m : ℝ) - α - 1) * Real.exp (-((κ + ζ) * x))) := by
  rw [ggLevyDensity_of_pos _ _ _ hx]
  have hpow : x ^ m * x ^ (-α - 1) = x ^ ((m : ℝ) - α - 1) := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_add hx]; congr 1; ring
  have hexp : Real.exp (-x * κ) * Real.exp (-ζ * x) = Real.exp (-((κ + ζ) * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hpow, ← hexp]; ring

/-- Integrability of `x ^ m * exp (-x * κ) * ggLevyDensity α ζ θ x` on `(0, ∞)` for `α < 1`,
`1 ≤ m`, and `0 < κ + ζ`. -/
theorem integrableOn_pow_exp_mul_ggLevyDensity {α ζ θ κ : ℝ} {m : ℕ}
    (hα : α < 1) (hm : 1 ≤ m) (hκζ : 0 < κ + ζ) :
    IntegrableOn (fun x ↦ x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ x) (Ioi 0) := by
  have hshape : 0 < (m : ℝ) - α := by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  exact IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hshape hκζ).const_mul (θ / Real.Gamma (1 - α)))
    (fun x hx ↦ (gg_moment_integrand_eq hx).symm) measurableSet_Ioi

/-- Euler Gamma evaluation of the `m`-th exponentially tilted moment of `ggLevyDensity α ζ θ`
for `α < 1`, `1 ≤ m`, and `0 < κ + ζ`. -/
theorem integral_pow_exp_mul_ggLevyDensity {α ζ θ κ : ℝ} {m : ℕ}
    (hα : α < 1) (hm : 1 ≤ m) (hκζ : 0 < κ + ζ) :
    ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-x * κ) * ggLevyDensity α ζ θ x =
      θ / Real.Gamma (1 - α) * (κ + ζ) ^ (α - m) * Real.Gamma (m - α) := by
  have hshape : 0 < (m : ℝ) - α := by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ gg_moment_integrand_eq hx,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hshape hκζ,
    one_div, Real.inv_rpow hκζ.le, ← Real.rpow_neg hκζ.le, show -((m : ℝ) - α) = α - m by ring]
  ring

end Papers.arxiv_2103_11407
