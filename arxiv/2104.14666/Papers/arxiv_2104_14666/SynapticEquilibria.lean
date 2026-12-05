module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo R. Laing, "The effects of degree
   distributions in random networks of Type-I neurons", arXiv:2104.14666,
   https://arxiv.org/abs/2104.14666, DOI: https://doi.org/10.1103/PhysRevE.103.052305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2104_14666.SynapticNetwork

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Steady-State Equilibria and Degree-Distribution Bifurcations in Synaptic Theta Networks

This module formalizes under standard Lean axioms Section II.B of Carlo R. Laing, *"The effects
of degree distributions in random networks of Type-I neurons"*, Phys. Rev. E 103, 052305
(`arXiv:2104.14666`), covering steady-state order-parameter equilibria, the firing-rate transfer
function and its strict suprathreshold concavity, universal fixed-point existence, inhibitory
uniqueness, excitatory Jensen degree-broadening, and the `σ = 10` bistability versus `σ = 90`
monostability benchmark.

## Main declarations

* `steadyFiringRate`, `steadyFiringRate_pos`, `continuous_steadyFiringRate`,
  `synapticOrderParamRHS_eq_of_norm_lt_one`, `synapticOrderParamRHS_unique_fixedPoint`,
  `isReducedSynapticSystem_equilibrium_iff`: steady-state firing-rate transfer function and unique
  open-disk equilibrium characterization of `IsReducedSynapticSystem`.
* `hasDerivAt_steadyFiringRate`, `strictMono_steadyFiringRate`,
  `hasDerivAt_deriv_steadyFiringRate`, `steadyFiringRate_strictConcaveOn_suprathreshold`:
  exact first and second derivatives, strict monotonicity, and strict concavity on `[Δ / √3, ∞)`.
* `synapticSteadyStateMap`, `steadyFiringRate_fixedPoint_exists`,
  `inhibitory_equilibrium_unique`, `excitatory_jensen_narrowing`,
  `symmetric_twoPoint_width_strictAnti`: scalar self-consistency map, universal positive
  equilibrium existence, inhibitory uniqueness (`K ≤ 0`), and excitatory Jensen narrowing (`K > 0`).
* `bistable_narrow_sigma10_exists_three`, `monostable_broad_sigma90_unique`: rigorous proof of
  three coexistence equilibria (`s₁ < 1 / 10 < s₂ < 1 / 4 < s₃ < 2 / 5`) for narrow width `σ = 10`
  versus a globally unique equilibrium (`s* ∈ (0, 1 / 50)`) for broad width `σ = 90` at the
  Fig. 5 parameters (`Δ = 1 / 20`, `K = 5`, `mk = 100`, `η₀ = -3 / 5`).

## Source correspondence

* `revised.tex` lines 250–263 (`eq:dsdt`, `eq:dbdt`): `synapticOrderParamRHS_unique_fixedPoint`,
  `isReducedSynapticSystem_equilibrium_iff`.
* `revised.tex` lines 265–305 (Sec. II.B.1, inhibitory coupling): `steadyFiringRate`,
  `steadyFiringRate_fixedPoint_exists`, `inhibitory_equilibrium_unique`.
* `revised.tex` lines 307–384 (Sec. II.B.2, excitatory coupling and Fig. 5):
  `steadyFiringRate_strictConcaveOn_suprathreshold`, `excitatory_jensen_narrowing`,
  `symmetric_twoPoint_width_strictAnti`, `bistable_narrow_sigma10_exists_three`,
  `monostable_broad_sigma90_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14666

open Complex Filter MeasureTheory Metric Real Set
open scoped BigOperators Topology

/-! ### Section 1: Steady-State Transfer Function and Equilibrium Characterization -/

private lemma continuous_sum_univ {α E : Type*} [Fintype α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (f : α → ℝ → E)
    (hf : ∀ a, Continuous (f a)) : Continuous (fun x ↦ ∑ a : α, f a x) := by
  classical
  have : ∀ t : Finset α, Continuous (fun x ↦ ∑ a ∈ t, f a x) := fun t ↦ by
    induction t using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact this Finset.univ


/-- Exact steady-state firing-rate transfer function
`F_eq(c, Δ) = √(c + √(c^2 + Δ^2)) / (π √2)` (`c = η₀ + I_val`). -/
noncomputable def steadyFiringRate (c Δ : ℝ) : ℝ :=
  Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) / (Real.pi * Real.sqrt 2)

theorem steadyFiringRate_def (c Δ : ℝ) :
    steadyFiringRate c Δ =
      Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) / (Real.pi * Real.sqrt 2) := by rfl

/-- Strict positivity of `c + √(c^2 + Δ^2)` whenever `0 < Δ`. -/
lemma add_sqrt_sq_add_sq_pos (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < c + Real.sqrt (c ^ 2 + Δ ^ 2) := by
  have hsq : c ^ 2 < c ^ 2 + Δ ^ 2 := by nlinarith
  have hlt : |c| < Real.sqrt (c ^ 2 + Δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  linarith [neg_abs_le c]

/-- Strict positivity of `steadyFiringRate c Δ` for all `c : ℝ` when `0 < Δ`. -/
theorem steadyFiringRate_pos (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < steadyFiringRate c Δ := by
  rw [steadyFiringRate_def]
  have h1 : 0 < c + Real.sqrt (c ^ 2 + Δ ^ 2) := add_sqrt_sq_add_sq_pos c hΔ
  have h2 : 0 < Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) := Real.sqrt_pos.mpr h1
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Continuity of `c ↦ steadyFiringRate c Δ` on `ℝ` for `0 < Δ`. -/
theorem continuous_steadyFiringRate (Δ : ℝ) : Continuous (fun c ↦ steadyFiringRate c Δ) := by
  rw [show (fun c ↦ steadyFiringRate c Δ) = fun c ↦
    Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) / (Real.pi * Real.sqrt 2) by
      ext c; exact steadyFiringRate_def c Δ]
  fun_prop

/-- **Uniqueness of Equilibrium Order Parameter in the Open Unit Disk**: for any `η₀, Δ, I_val`,
any `b₁, b₂` in `{‖b‖ < 1}` satisfying `synapticOrderParamRHS η₀ Δ I_val b_k = 0` must coincide. -/
theorem synapticOrderParamRHS_eq_of_norm_lt_one {η₀ Δ I_val : ℝ}
    {b₁ b₂ : ℂ} (hb₁_lt : ‖b₁‖ < 1) (hb₂_lt : ‖b₂‖ < 1)
    (hb₁_zero : synapticOrderParamRHS η₀ Δ I_val b₁ = 0)
    (hb₂_zero : synapticOrderParamRHS η₀ Δ I_val b₂ = 0) : b₁ = b₂ := by
  set c : ℝ := η₀ + I_val
  have aux : ∀ b : ℂ, ‖b‖ < 1 → synapticOrderParamRHS η₀ Δ I_val b = 0 →
      ∃ u : ℂ, 0 < u.re ∧ u ^ 2 = ↑c + Complex.I * ↑Δ ∧ b = (1 - u) / (1 + u) := by
    intro b hb_lt hb_zero
    have h1b_ne : 1 + b ≠ 0 := fun h0 ↦ by
      have hbeq : b = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hbeq, norm_neg, norm_one] at hb_lt; exact lt_irrefl 1 hb_lt
    set u : ℂ := (1 - b) / (1 + b)
    have hu_re : 0 < u.re := by
      have hrate_pos := firingRateFromOrderParam_pos hb_lt
      rw [← firingRateFromOrderParam_star, firingRateFromOrderParam_def, star_star] at hrate_pos
      have hpi_inv : 0 < 1 / Real.pi := by positivity
      exact (mul_pos_iff_of_pos_left hpi_inv).mp hrate_pos
    have h1u_ne : 1 + u ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hb_of_u : b = (1 - u) / (1 + u) := by
      dsimp [u]; field_simp [h1b_ne]; ring
    have h1b_u : b + 1 = 2 / (1 + u) := by rw [hb_of_u]; field_simp [h1u_ne]; ring
    have hbm1_u : b - 1 = -2 * u / (1 + u) := by rw [hb_of_u]; field_simp [h1u_ne]; ring
    have hrhs_rew : synapticOrderParamRHS η₀ Δ I_val b =
        2 * Complex.I * (-u ^ 2 + (↑c + Complex.I * ↑Δ)) / (1 + u) ^ 2 := by
      rw [synapticOrderParamRHS_def, hbm1_u, h1b_u]
      have hrew : -↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val =
          Complex.I * (↑c + Complex.I * ↑Δ) := by
        dsimp [c]; push_cast; linear_combination -↑Δ * Complex.I_sq
      rw [hrew]; field_simp [h1u_ne]
    have hu_sq : u ^ 2 = ↑c + Complex.I * ↑Δ := by
      rw [hb_zero] at hrhs_rew
      have hnum0 : 2 * Complex.I * (-u ^ 2 + (↑c + Complex.I * ↑Δ)) = 0 := by
        have hm := congrArg (· * (1 + u) ^ 2) hrhs_rew.symm
        simpa [pow_ne_zero 2 h1u_ne] using hm
      have hdiff0 : -u ^ 2 + (↑c + Complex.I * ↑Δ) = 0 :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by simpa using hnum0)
      linear_combination -hdiff0
    exact ⟨u, hu_re, hu_sq, hb_of_u⟩
  rcases aux b₁ hb₁_lt hb₁_zero with ⟨u₁, hu₁_re, hu₁_sq, rfl⟩
  rcases aux b₂ hb₂_lt hb₂_zero with ⟨u₂, hu₂_re, hu₂_sq, rfl⟩
  have hsq : u₁ ^ 2 = u₂ ^ 2 := hu₁_sq.trans hu₂_sq.symm
  rcases eq_or_eq_neg_of_sq_eq_sq u₁ u₂ hsq with rfl | rfl
  · rfl
  · exfalso; simp only [Complex.neg_re] at hu₁_re; linarith

/-- **Fixed-Point Characterization of `synapticOrderParamRHS`**: for `0 < Δ` and any `η₀, I_val`,
there exists a unique `b* : ℂ` with `‖b*‖ < 1` and `synapticOrderParamRHS η₀ Δ I_val b* = 0`, and
it satisfies `firingRateFromOrderParam b* = steadyFiringRate (η₀ + I_val) Δ`. -/
theorem synapticOrderParamRHS_unique_fixedPoint (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (I_val : ℝ) :
    ∃! b : ℂ, ‖b‖ < 1 ∧ synapticOrderParamRHS η₀ Δ I_val b = 0 ∧
      firingRateFromOrderParam b = steadyFiringRate (η₀ + I_val) Δ := by
  set c : ℝ := η₀ + I_val
  set R : ℝ := Real.sqrt (c ^ 2 + Δ ^ 2)
  set x : ℝ := Real.sqrt ((c + R) / 2)
  set y : ℝ := Δ / (2 * x)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = c ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)
  have hcR_pos : 0 < c + R := add_sqrt_sq_add_sq_pos c hΔ
  have hRmc_pos : 0 < R - c := by
    have hlt : |c| < R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by nlinarith)
    linarith [le_abs_self c]
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx_sq : x ^ 2 = (c + R) / 2 := Real.sq_sqrt (by positivity)
  have hy_sq : y ^ 2 = (R - c) / 2 := by
    dsimp [y]
    have h4x : 4 * x ^ 2 = 2 * (c + R) := by rw [hx_sq]; ring
    have hR2 : R ^ 2 - c ^ 2 = Δ ^ 2 := by linarith
    have hcR0 : c + R ≠ 0 := hcR_pos.ne'
    calc (Δ / (2 * x)) ^ 2 = Δ ^ 2 / (4 * x ^ 2) := by ring
      _ = (R ^ 2 - c ^ 2) / (2 * (c + R)) := by rw [h4x, hR2]
      _ = (R - c) / 2 := by field_simp; ring
  let w : ℂ := ⟨x, y⟩
  have hw_sq : w ^ 2 = ↑c + Complex.I * ↑Δ := by
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, w]
      linarith [hx_sq, hy_sq]
    · simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re, one_mul, zero_mul, zero_add, w]
      have hx0 : x ≠ 0 := hx_pos.ne'
      dsimp [y]; field_simp; ring
  have hw1_re : 0 < (1 + w).re := by simp [w]; linarith
  have h1w_ne : 1 + w ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  let bstar : ℂ := (1 - w) / (1 + w)
  have hb_norm : ‖bstar‖ < 1 := by
    rw [show bstar = (1 - w) / (1 + w) by rfl, norm_div, div_lt_one (norm_pos_iff.mpr h1w_ne)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp [w]; linarith
  have h1b_eq : bstar + 1 = 2 / (1 + w) := by
    dsimp [bstar]; field_simp; ring
  have hb_m1_eq : bstar - 1 = -2 * w / (1 + w) := by
    dsimp [bstar]; field_simp; ring
  have hrhs_zero : synapticOrderParamRHS η₀ Δ I_val bstar = 0 := by
    rw [synapticOrderParamRHS_def, hb_m1_eq, h1b_eq]
    have hrew : -↑Δ + Complex.I * ↑η₀ + Complex.I * ↑I_val = Complex.I * (↑c + Complex.I * ↑Δ) := by
      dsimp [c]; push_cast
      linear_combination -↑Δ * Complex.I_sq
    rw [hrew, ← hw_sq]
    field_simp [h1w_ne]; ring
  have hrate : firingRateFromOrderParam bstar = steadyFiringRate (η₀ + I_val) Δ := by
    rw [← firingRateFromOrderParam_star, firingRateFromOrderParam_def, star_star]
    have hfrac : (1 - bstar) / (1 + bstar) = w := by
      dsimp [bstar]; field_simp [h1w_ne]; ring
    rw [hfrac, steadyFiringRate_def]
    simp only [w]
    have hx_eq : x = Real.sqrt (c + R) / Real.sqrt 2 := by
      dsimp [x]; rw [Real.sqrt_div hcR_pos.le]
    rw [hx_eq]; ring
  refine ⟨bstar, ⟨hb_norm, hrhs_zero, hrate⟩, ?_⟩
  rintro b ⟨hb_lt, hb_zero, -⟩
  exact synapticOrderParamRHS_eq_of_norm_lt_one hb_lt hb_norm hb_zero hrhs_zero

/-- **Fixed-Point Characterization of `IsReducedSynapticSystem`**:
For `0 < Δ`, a constant state `(fun _ _ ↦ b i, fun _ ↦ s)` with `∀ i, ‖b i‖ < 1` is a steady
state of `IsReducedSynapticSystem` on `[0, 1]` iff `s` solves the scalar self-consistency equation
`s = ∑ i, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ` and each `b i` is the unique
equilibrium order parameter in `{‖z‖ < 1}` for drive `K * k_in i * s / mk`. -/
theorem isReducedSynapticSystem_equilibrium_iff {ι_in : Type*} [Fintype ι_in]
    {η₀ Δ K mk τ : ℝ} (hΔ : 0 < Δ)
    (k_in p_in : ι_in → ℝ) (b : ι_in → ℂ) (s : ℝ)
    (hb_norm : ∀ i, ‖b i‖ < 1) :
    IsReducedSynapticSystem η₀ Δ K mk τ k_in p_in 0 1 (fun i _ ↦ b i) (fun _ ↦ s) ↔
      s = (∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ) ∧
      ∀ i, synapticOrderParamRHS η₀ Δ (K * k_in i * s / mk) (b i) = 0 := by
  have hrate_of : ∀ i, synapticOrderParamRHS η₀ Δ (K * k_in i * s / mk) (b i) = 0 →
      firingRateFromOrderParam (b i) = steadyFiringRate (η₀ + K * k_in i * s / mk) Δ :=
    fun i hb0 ↦ by
      rcases synapticOrderParamRHS_unique_fixedPoint η₀ hΔ (K * k_in i * s / mk) with
        ⟨b_star, ⟨hb_star_lt, hb_star_zero, hb_star_rate⟩, _⟩
      have heq := synapticOrderParamRHS_eq_of_norm_lt_one (hb_norm i) hb_star_lt hb0 hb_star_zero
      rwa [heq]
  rw [isReducedSynapticSystem_def]
  constructor
  · rintro ⟨_, hs_d, hb_d⟩
    rcases hs_d 0 ⟨le_rfl, zero_le_one⟩ with ⟨s', hs'_d, hs'_eq⟩
    have hunq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
    have hs'_zero : s' = 0 := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ s) 0 (Icc 0 1) 0 := hasDerivWithinAt_const 0 _ s
      exact hunq.eq_deriv _ hs'_d h0
    have hb_zero : ∀ i, synapticOrderParamRHS η₀ Δ (K * k_in i * s / mk) (b i) = 0 := fun i ↦ by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ b i) 0 (Icc 0 1) 0 := hasDerivWithinAt_const 0 _ (b i)
      simpa using hunq.eq_deriv _ (hb_d i 0 ⟨le_rfl, zero_le_one⟩) h0
    have hs_eq : s = ∑ i : ι_in, p_in i * firingRateFromOrderParam (b i) := by
      rw [hs'_zero, mul_zero] at hs'_eq; linarith
    refine ⟨?_, hb_zero⟩
    simpa only [fun i ↦ hrate_of i (hb_zero i)] using hs_eq
  · rintro ⟨hs_eq, hb_zero⟩
    refine ⟨zero_le_one, fun t _ ↦ ⟨0, hasDerivWithinAt_const t _ s, ?_⟩,
      fun i t _ ↦ ?_⟩
    · simp only [fun i ↦ hrate_of i (hb_zero i), mul_zero, ← hs_eq, sub_self]
    · rw [hb_zero i]; exact hasDerivWithinAt_const t _ (b i)

/-- **First Derivative of `c ↦ steadyFiringRate c Δ`**:
`d/dc steadyFiringRate c Δ = steadyFiringRate c Δ / (2 * √(c^2 + Δ^2))`. -/
theorem hasDerivAt_steadyFiringRate (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasDerivAt (fun x ↦ steadyFiringRate x Δ)
      (steadyFiringRate c Δ / (2 * Real.sqrt (c ^ 2 + Δ ^ 2))) c := by
  set R : ℝ → ℝ := fun x ↦ Real.sqrt (x ^ 2 + Δ ^ 2)
  have hsq_pos : ∀ x : ℝ, x ^ 2 + Δ ^ 2 ≠ 0 := fun x ↦ by positivity
  have hR_d : HasDerivAt R (2 * c / (2 * R c)) c := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + Δ ^ 2) (2 * c) c := by
      convert (hasDerivAt_pow 2 c).add_const (Δ ^ 2) using 1; ring
    simpa [R] using hpoly.sqrt (hsq_pos c)
  have hsum_pos : 0 < c + R c := add_sqrt_sq_add_sq_pos c hΔ
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 c := hasDerivAt_id c
  have hinner_d : HasDerivAt (fun x ↦ x + R x) (1 + c / R c) c := by
    have h1 := hid.fun_add hR_d
    rwa [mul_div_mul_left c (R c) two_ne_zero] at h1
  have hsqrt_d := (hinner_d.sqrt hsum_pos.ne').div_const (Real.pi * Real.sqrt 2)
  convert hsqrt_d using 1
  · ext x; exact steadyFiringRate_def x Δ
  · rw [steadyFiringRate_def]
    have hR0 : R c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hS0 : Real.sqrt (c + R c) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have h20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hS_sq : Real.sqrt (c + R c) ^ 2 = c + R c := Real.sq_sqrt hsum_pos.le
    calc Real.sqrt (c + R c) / (Real.pi * Real.sqrt 2) / (2 * R c)
        = Real.sqrt (c + R c) ^ 2 / (2 * Real.sqrt (c + R c) * R c * (Real.pi * Real.sqrt 2)) := by
          field_simp
      _ = (1 + c / R c) / (2 * Real.sqrt (c + R c)) / (Real.pi * Real.sqrt 2) := by
          rw [hS_sq]; field_simp; ring

/-- Strict monotonicity of `c ↦ steadyFiringRate c Δ` on `ℝ` for `0 < Δ`. -/
theorem strictMono_steadyFiringRate {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMono (fun c ↦ steadyFiringRate c Δ) :=
  strictMono_of_deriv_pos fun c ↦ by
    rw [(hasDerivAt_steadyFiringRate c hΔ).deriv]
    exact div_pos (steadyFiringRate_pos c hΔ) (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))

/-- **Second Derivative of `c ↦ steadyFiringRate c Δ`**:
`d/dc (deriv (steadyFiringRate · Δ)) c` equals
`steadyFiringRate c Δ * (√(c^2 + Δ^2) - 2 c) / (4 (c^2 + Δ^2) √(c^2 + Δ^2))`. -/
theorem hasDerivAt_deriv_steadyFiringRate (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasDerivAt (deriv (fun x ↦ steadyFiringRate x Δ))
      (steadyFiringRate c Δ * (Real.sqrt (c ^ 2 + Δ ^ 2) - 2 * c) /
        (4 * (c ^ 2 + Δ ^ 2) * Real.sqrt (c ^ 2 + Δ ^ 2))) c := by
  have hderiv_eq : deriv (fun x ↦ steadyFiringRate x Δ) =
      fun x ↦ steadyFiringRate x Δ / (2 * Real.sqrt (x ^ 2 + Δ ^ 2)) :=
    funext fun x ↦ (hasDerivAt_steadyFiringRate x hΔ).deriv
  rw [hderiv_eq]
  have hR_pos : 0 < Real.sqrt (c ^ 2 + Δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : Real.sqrt (c ^ 2 + Δ ^ 2) ^ 2 = c ^ 2 + Δ ^ 2 := Real.sq_sqrt (by positivity)
  have hden_d : HasDerivAt (fun x ↦ 2 * Real.sqrt (x ^ 2 + Δ ^ 2))
      (2 * (2 * c / (2 * Real.sqrt (c ^ 2 + Δ ^ 2)))) c := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + Δ ^ 2) (2 * c) c := by
      convert (hasDerivAt_pow 2 c).add_const (Δ ^ 2) using 1; ring
    exact (hpoly.sqrt (by positivity)).const_mul 2
  have hdiv := (hasDerivAt_steadyFiringRate c hΔ).fun_div hden_d (by positivity)
  convert hdiv using 1
  have hF0 := (steadyFiringRate_pos c hΔ).ne'
  have hR0 := hR_pos.ne'
  have hC0 : c ^ 2 + Δ ^ 2 ≠ 0 := by positivity
  field_simp
  rw [hR_sq]; ring

/-- **Suprathreshold Strict Concavity**:
for `0 < Δ`, `c ↦ steadyFiringRate c Δ` is strictly concave on `[Δ / √3, ∞)`. -/
theorem steadyFiringRate_strictConcaveOn_suprathreshold {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictConcaveOn ℝ (Ici (Δ / Real.sqrt 3)) (fun c ↦ steadyFiringRate c Δ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _) (continuous_steadyFiringRate Δ).continuousOn
    fun c hc ↦ ?_
  rw [interior_Ici] at hc
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < c := lt_trans (div_pos hΔ h3_pos) hc
  have hcsq_gt : Δ ^ 2 < 3 * c ^ 2 := by
    have hlt : Δ < c * Real.sqrt 3 := (div_lt_iff₀ h3_pos).mp hc
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pos hc_pos h3_pos]
  have hR_lt_2c : Real.sqrt (c ^ 2 + Δ ^ 2) < 2 * c := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hd2_eq : deriv^[2] (fun x ↦ steadyFiringRate x Δ) c =
      steadyFiringRate c Δ * (Real.sqrt (c ^ 2 + Δ ^ 2) - 2 * c) /
        (4 * (c ^ 2 + Δ ^ 2) * Real.sqrt (c ^ 2 + Δ ^ 2)) := by
    simpa [Function.iterate_succ, Function.iterate_zero] using
      (hasDerivAt_deriv_steadyFiringRate c hΔ).deriv
  rw [hd2_eq]
  have hF_pos := steadyFiringRate_pos c hΔ
  have hR_pos : 0 < Real.sqrt (c ^ 2 + Δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hF_pos (sub_neg.mpr hR_lt_2c)) (by positivity)

/-- Fixed-point operator `Φ(s) = ∑ i, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ`. -/
noncomputable def synapticSteadyStateMap {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk : ℝ) (k_in p_in : ι_in → ℝ) (s : ℝ) : ℝ :=
  ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ

theorem synapticSteadyStateMap_def {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk : ℝ) (k_in p_in : ι_in → ℝ) (s : ℝ) :
    synapticSteadyStateMap η₀ Δ K mk k_in p_in s =
      ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ := by rfl

@[simp]
theorem synapticSteadyStateMap_apply {ι_in : Type*} [Fintype ι_in]
    (η₀ Δ K mk : ℝ) (k_in p_in : ι_in → ℝ) (s : ℝ) :
    synapticSteadyStateMap η₀ Δ K mk k_in p_in s =
      ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * s / mk) Δ := by rfl

private lemma steadyFiringRate_le_linear_bound (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    steadyFiringRate c Δ ≤ Real.sqrt (|c| + Δ) / Real.pi := by
  rw [steadyFiringRate_def]
  have hR_le : Real.sqrt (c ^ 2 + Δ ^ 2) ≤ |c| + Δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs c, abs_nonneg c]
  have hcR_le : c + Real.sqrt (c ^ 2 + Δ ^ 2) ≤ 2 * (|c| + Δ) := by
    linarith [le_abs_self c]
  have hsqrt_le :
      Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) ≤ Real.sqrt 2 * Real.sqrt (|c| + Δ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hcR_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ (mul_pos hpi h2) hpi]
  calc Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) * Real.pi
      ≤ (Real.sqrt 2 * Real.sqrt (|c| + Δ)) * Real.pi := by gcongr
    _ = Real.sqrt (|c| + Δ) * (Real.pi * Real.sqrt 2) := by ring

/-- **Universal Equilibrium Existence Theorem (`K ∈ ℝ`, `0 < Δ`)**:
For any coupling strength `K : ℝ`, positive dispersion `0 < Δ`, `mk ≠ 0`, and probability
distribution `p_in` (`0 ≤ p_in`, `∑ p_in = 1`), there exists `s* > 0` satisfying
`synapticSteadyStateMap η₀ Δ K mk k_in p_in s* = s*`. -/
theorem steadyFiringRate_fixedPoint_exists {ι_in : Type*} [Fintype ι_in]
    (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (K mk : ℝ) (k_in p_in : ι_in → ℝ)
    (hp_nn : ∀ i, 0 ≤ p_in i) (hp_sum : (∑ i : ι_in, p_in i) = 1) :
    ∃ s : ℝ, 0 < s ∧ synapticSteadyStateMap η₀ Δ K mk k_in p_in s = s := by
  let g : ℝ → ℝ := fun s ↦ synapticSteadyStateMap η₀ Δ K mk k_in p_in s - s
  have hg_cont : Continuous g := by
    dsimp [g, synapticSteadyStateMap]
    refine (continuous_sum_univ _ fun i ↦ ?_).sub continuous_id
    exact continuous_const.mul ((continuous_steadyFiringRate Δ).comp (by fun_prop))
  have hg0 : 0 < g 0 := by
    dsimp [g, synapticSteadyStateMap]
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    rw [← Finset.sum_mul, hp_sum, one_mul]
    exact steadyFiringRate_pos η₀ hΔ
  let C : ℝ := |η₀| + Δ + ∑ i : ι_in, p_in i * |K * k_in i / mk|
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ i : ι_in, p_in i * |K * k_in i / mk| :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (abs_nonneg _)
    have := abs_nonneg η₀
    linarith
  let M : ℝ := max 1 ((C + 1) ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_ge : (C + 1) ^ 2 ≤ M := le_max_right _ _
  have hgM : g M < 0 := by
    dsimp [g, synapticSteadyStateMap]
    have hbound : ∀ i : ι_in,
        steadyFiringRate (η₀ + K * k_in i * M / mk) Δ ≤
          Real.sqrt ((|η₀| + Δ + |K * k_in i / mk|) * M) / Real.pi := fun i ↦ by
      refine (steadyFiringRate_le_linear_bound _ hΔ).trans ?_
      gcongr
      calc |η₀ + K * k_in i * M / mk| + Δ
          ≤ |η₀| + |K * k_in i * M / mk| + Δ := by gcongr; exact abs_add_le _ _
        _ = (|η₀| + Δ) * 1 + |K * k_in i / mk| * M := by
            rw [show K * k_in i * M / mk = (K * k_in i / mk) * M by ring, abs_mul,
              abs_of_pos hM_pos]; ring
        _ ≤ (|η₀| + Δ) * M + |K * k_in i / mk| * M := by gcongr
        _ = (|η₀| + Δ + |K * k_in i / mk|) * M := by ring
    have hsum_le : ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * M / mk) Δ ≤
        ∑ i : ι_in, p_in i * (Real.sqrt ((|η₀| + Δ + |K * k_in i / mk|) * M) / Real.pi) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbound i) (hp_nn i)
    have hsqrt_le : ∀ i : ι_in,
        Real.sqrt ((|η₀| + Δ + |K * k_in i / mk|) * M) ≤
          Real.sqrt M * ((|η₀| + Δ + |K * k_in i / mk| + 1) / 2) := fun i ↦ by
      rw [Real.sqrt_mul (by positivity), mul_comm (Real.sqrt _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg M)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (|η₀| + Δ + |K * k_in i / mk| - 1)]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hsum_ub : ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * M / mk) Δ ≤
        Real.sqrt M * (C + 1) / (2 * Real.pi) := by
      calc ∑ i : ι_in, p_in i * steadyFiringRate (η₀ + K * k_in i * M / mk) Δ
          ≤ ∑ i : ι_in, p_in i *
              (Real.sqrt M * ((|η₀| + Δ + |K * k_in i / mk| + 1) / 2) / Real.pi) :=
            hsum_le.trans (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (hsqrt_le i) Real.pi_pos.le) (hp_nn i))
        _ = Real.sqrt M * ((∑ i : ι_in, p_in i * (|η₀| + Δ + |K * k_in i / mk| + 1))) /
              (2 * Real.pi) := by
            rw [Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = Real.sqrt M * (C + 1) / (2 * Real.pi) := by
            congr 2
            have hadd : ∑ i : ι_in, p_in i * (|η₀| + Δ + |K * k_in i / mk| + 1) =
                (|η₀| + Δ + 1) * (∑ i : ι_in, p_in i) +
                  ∑ i : ι_in, p_in i * |K * k_in i / mk| := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hadd, hp_sum, mul_one]; dsimp [C]; ring
    have hsqrt_M : C + 1 ≤ Real.sqrt M := (Real.le_sqrt_of_sq_le hM_ge)
    have hmul_M : Real.sqrt M * (C + 1) ≤ M := by
      calc Real.sqrt M * (C + 1) ≤ Real.sqrt M * Real.sqrt M := by gcongr
        _ = M := Real.mul_self_sqrt hM_pos.le
    have hlt_M : Real.sqrt M * (C + 1) / (2 * Real.pi) < M := by
      have hpos_num : 0 < Real.sqrt M * (C + 1) := by positivity
      calc Real.sqrt M * (C + 1) / (2 * Real.pi)
          < Real.sqrt M * (C + 1) / 1 := by
            gcongr; linarith
        _ = Real.sqrt M * (C + 1) := div_one _
        _ ≤ M := hmul_M
    linarith
  have hivt := intermediate_value_Icc' hM_pos.le hg_cont.continuousOn
  rcases hivt ⟨hgM.le, hg0.le⟩ with ⟨s, hs_mem, hgs0⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun heq ↦ by
    rw [← heq] at hgs0; linarith
  exact ⟨s, hs_pos, sub_eq_zero.mp hgs0⟩

/-- **Inhibitory Equilibrium Uniqueness Theorem (`K ≤ 0`)**:
For inhibitory coupling (`K ≤ 0`), `0 < Δ`, `0 < mk`, nonnegative degrees `k_in ≥ 0`, and
probability distribution `p_in` (`0 ≤ p_in`, `∑ p_in = 1`), there is a unique steady-state mean
activity `s*` (necessarily `s* > 0`) solving `synapticSteadyStateMap η₀ Δ K mk k_in p_in s* = s*`,
and consequently a unique equilibrium `(b*, s*)` of `IsReducedSynapticSystem` inside `{‖b‖ < 1}`.
-/
theorem inhibitory_equilibrium_unique {ι_in : Type*} [Fintype ι_in]
    (η₀ : ℝ) {Δ K mk : ℝ} (hΔ : 0 < Δ) (hK : K ≤ 0) (hmk : 0 < mk)
    (k_in p_in : ι_in → ℝ) (hk_nn : ∀ i, 0 ≤ k_in i)
    (hp_nn : ∀ i, 0 ≤ p_in i) (hp_sum : (∑ i : ι_in, p_in i) = 1) :
    ∃! s : ℝ, synapticSteadyStateMap η₀ Δ K mk k_in p_in s = s := by
  rcases steadyFiringRate_fixedPoint_exists η₀ hΔ K mk k_in p_in hp_nn hp_sum with ⟨s0, _, hs0⟩
  refine ⟨s0, hs0, fun s₁ hs₁ ↦ ?_⟩
  have hanti : Antitone (synapticSteadyStateMap η₀ Δ K mk k_in p_in) := fun a b hab ↦ by
    rw [synapticSteadyStateMap_def, synapticSteadyStateMap_def]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn i)
    refine (strictMono_steadyFiringRate hΔ).monotone ?_
    have hcoeff : K * k_in i / mk ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK (hk_nn i)) hmk.le
    have hprod : (K * k_in i / mk) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (sub_nonneg.mpr hab)
    have hsub : (η₀ + K * k_in i * b / mk) - (η₀ + K * k_in i * a / mk) =
        (K * k_in i / mk) * (b - a) := by ring
    linarith
  dsimp only at hs₁
  rcases lt_trichotomy s₁ s0 with hlt | rfl | hgt
  · linarith [hanti hlt.le]
  · rfl
  · linarith [hanti hgt.le]

/-- **Excitatory Jensen Degree-Broadening Inequality (`K > 0`)**:
In the suprathreshold concave regime (`η₀ + K * k_in i * s / mk ≥ Δ / √3` for all `i`), any
in-degree distribution `(p_in, k_in)` with mean `mk` satisfies
`synapticSteadyStateMap η₀ Δ K mk k_in p_in s ≤ steadyFiringRate (η₀ + K * s) Δ`, with strict
inequality whenever two positively weighted nodes have distinct degrees `k_in i₁ ≠ k_in i₂`. -/
theorem excitatory_jensen_narrowing {ι_in : Type*} [Fintype ι_in]
    {η₀ Δ K mk s : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) (hmk : 0 < mk) (hs : 0 < s)
    (k_in p_in : ι_in → ℝ) (hp_nn : ∀ i, 0 ≤ p_in i) (hp_sum : (∑ i : ι_in, p_in i) = 1)
    (hk_mean : (∑ i : ι_in, p_in i * k_in i) = mk)
    (hsupra : ∀ i, Δ / Real.sqrt 3 ≤ η₀ + K * k_in i * s / mk) :
    synapticSteadyStateMap η₀ Δ K mk k_in p_in s ≤ steadyFiringRate (η₀ + K * s) Δ ∧
      ((∃ i₁ i₂, p_in i₁ ≠ 0 ∧ p_in i₂ ≠ 0 ∧ k_in i₁ ≠ k_in i₂) →
        synapticSteadyStateMap η₀ Δ K mk k_in p_in s < steadyFiringRate (η₀ + K * s) Δ) := by
  have hconc := steadyFiringRate_strictConcaveOn_suprathreshold hΔ
  let c : ι_in → ℝ := fun i ↦ η₀ + K * k_in i * s / mk
  have hc_mean : ∑ i : ι_in, p_in i • c i = η₀ + K * s := by
    simp only [smul_eq_mul, c, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have hsum_k : (∑ i : ι_in, p_in i * (K * k_in i * s / mk)) =
        (K * s / mk) * ∑ i : ι_in, p_in i * k_in i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_k, hk_mean, div_mul_cancel₀ _ hmk.ne']
  have hle : synapticSteadyStateMap η₀ Δ K mk k_in p_in s ≤ steadyFiringRate (η₀ + K * s) Δ := by
    rw [synapticSteadyStateMap_def, ← hc_mean]
    exact hconc.concaveOn.le_map_sum (fun i _ ↦ hp_nn i) hp_sum (fun i _ ↦ hsupra i)
  refine ⟨hle, ?_⟩
  rintro ⟨i₁, i₂, hp1, hp2, hk12⟩
  rw [synapticSteadyStateMap_def, ← hc_mean]
  refine (hconc.lt_map_sum_iff_of_nonneg (fun i _ ↦ hp_nn i) hp_sum (fun i _ ↦ hsupra i)).mpr ?_
  refine ⟨i₁, Finset.mem_univ i₁, i₂, Finset.mem_univ i₂, hp1, hp2, ?_⟩
  intro heq
  apply hk12
  have hdiff : K * s / mk * (k_in i₁ - k_in i₂) = 0 := by
    change η₀ + K * k_in i₁ * s / mk = η₀ + K * k_in i₂ * s / mk at heq
    linear_combination heq
  have hks : K * s / mk ≠ 0 := by positivity
  exact sub_eq_zero.mp (mul_left_cancel₀ hks (by simpa using hdiff))

/-- For a symmetric two-point distribution `{mk - σ, mk + σ}` with weights `1 / 2` in the
suprathreshold regime `η₀ + K * (mk - σ₂) * s / mk ≥ Δ / √3`, increasing `σ` from `σ₁` to `σ₂`
(`0 ≤ σ₁ < σ₂`) strictly decreases the fixed-point map. -/
theorem symmetric_twoPoint_width_strictAnti
    {η₀ Δ K mk s σ₁ σ₂ : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) (hmk : 0 < mk) (hs : 0 < s)
    (hσ1 : 0 ≤ σ₁) (hσ12 : σ₁ < σ₂)
    (hsupra : Δ / Real.sqrt 3 ≤ η₀ + K * (mk - σ₂) * s / mk) :
    (1 / 2 : ℝ) * steadyFiringRate (η₀ + K * (mk - σ₂) * s / mk) Δ +
        (1 / 2 : ℝ) * steadyFiringRate (η₀ + K * (mk + σ₂) * s / mk) Δ <
      (1 / 2 : ℝ) * steadyFiringRate (η₀ + K * (mk - σ₁) * s / mk) Δ +
        (1 / 2 : ℝ) * steadyFiringRate (η₀ + K * (mk + σ₁) * s / mk) Δ := by
  have hconc := steadyFiringRate_strictConcaveOn_suprathreshold hΔ
  have hσ2 : 0 < σ₂ := lt_of_le_of_lt hσ1 hσ12
  have hσ2_ne : σ₂ ≠ 0 := hσ2.ne'
  set a : ℝ := η₀ + K * (mk - σ₂) * s / mk
  set b : ℝ := η₀ + K * (mk + σ₂) * s / mk
  set a' : ℝ := η₀ + K * (mk - σ₁) * s / mk
  set b' : ℝ := η₀ + K * (mk + σ₁) * s / mk
  have hab : a < b := by
    have hks : 0 < K * s / mk := by positivity
    have hsub : b - a = 2 * (K * s / mk) * σ₂ := by dsimp [a, b]; ring
    linarith [mul_pos hks hσ2]
  have ha_mem : a ∈ Ici (Δ / Real.sqrt 3) := hsupra
  have hb_mem : b ∈ Ici (Δ / Real.sqrt 3) := ha_mem.trans hab.le
  set t : ℝ := (σ₂ - σ₁) / (2 * σ₂)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hσ12) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have ha'_eq : (1 - t) • a + t • b = a' := by
    dsimp [t, a, b, a']; field_simp [hσ2_ne, hmk.ne']; ring
  have hb'_eq : t • a + (1 - t) • b = b' := by
    dsimp [t, a, b, b']; field_simp [hσ2_ne, hmk.ne']; ring
  have h1 := hconc.2 ha_mem hb_mem hab.ne ht0 (sub_pos.mpr ht1) (by ring)
  have h2 := hconc.2 ha_mem hb_mem hab.ne (sub_pos.mpr ht1) ht0 (by ring)
  rw [hb'_eq] at h1
  rw [ha'_eq] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-! ### Section 2: Excitatory Bistability (`σ = 10`) vs. Monostability (`σ = 90`) Benchmark -/

private lemma steadyFiringRate_lt_of_bounds {c Δ r v b : ℝ}
    (hr_nn : 0 ≤ r) (hr : c ^ 2 + Δ ^ 2 ≤ r ^ 2)
    (hv_nn : 0 ≤ v) (hv : c + r ≤ v ^ 2) (hb : v / (42 / 10) < b) :
    steadyFiringRate c Δ < b := by
  have hR : Real.sqrt (c ^ 2 + Δ ^ 2) ≤ r := Real.sqrt_le_iff.mpr ⟨hr_nn, hr⟩
  have hsqrt : Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) ≤ v :=
    Real.sqrt_le_iff.mpr ⟨hv_nn, by linarith⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2 : 14 / 10 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hden : 42 / 10 < Real.pi * Real.sqrt 2 := by nlinarith
  rw [steadyFiringRate_def]
  calc Real.sqrt (c + Real.sqrt (c ^ 2 + Δ ^ 2)) / (Real.pi * Real.sqrt 2)
      ≤ v / (Real.pi * Real.sqrt 2) := by gcongr
    _ ≤ v / (42 / 10) := by gcongr
    _ < b := hb

private lemma steadyFiringRate_at_neg_three_twentieths :
    steadyFiringRate (-3 / 20) (1 / 20) < 1 / 40 :=
  steadyFiringRate_lt_of_bounds (r := 4 / 25) (v := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma steadyFiringRate_at_neg_one_twentieth :
    steadyFiringRate (-1 / 20) (1 / 20) < 1 / 25 :=
  steadyFiringRate_lt_of_bounds (r := 71 / 1000) (v := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma steadyFiringRate_at_21_40 :
    230 / 1000 < steadyFiringRate (21 / 40) (1 / 20) := by
  have hR : 527 / 1000 ≤ Real.sqrt ((21 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hv : 1025 / 1000 ≤
      Real.sqrt ((21 / 40 : ℝ) + Real.sqrt ((21 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2 : Real.sqrt 2 < 14143 / 10000 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  rw [steadyFiringRate_def]
  have hden : Real.pi * Real.sqrt 2 < 3.1416 * (14143 / 10000) := by
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  calc (230 / 1000 : ℝ) < (1025 / 1000) / (3.1416 * (14143 / 10000)) := by norm_num
    _ < (1025 / 1000) / (Real.pi * Real.sqrt 2) := by gcongr
    _ ≤ Real.sqrt ((21 / 40 : ℝ) + Real.sqrt ((21 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) /
          (Real.pi * Real.sqrt 2) := by gcongr

private lemma steadyFiringRate_at_31_40 :
    279 / 1000 < steadyFiringRate (31 / 40) (1 / 20) := by
  have hR : 776 / 1000 ≤ Real.sqrt ((31 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hv : 1245 / 1000 ≤
      Real.sqrt ((31 / 40 : ℝ) + Real.sqrt ((31 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2 : Real.sqrt 2 < 14143 / 10000 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  rw [steadyFiringRate_def]
  have hden : Real.pi * Real.sqrt 2 < 3.1416 * (14143 / 10000) := by
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  calc (279 / 1000 : ℝ) < (1245 / 1000) / (3.1416 * (14143 / 10000)) := by norm_num
    _ < (1245 / 1000) / (Real.pi * Real.sqrt 2) := by gcongr
    _ ≤ Real.sqrt ((31 / 40 : ℝ) + Real.sqrt ((31 / 40 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) /
          (Real.pi * Real.sqrt 2) := by gcongr

private lemma steadyFiringRate_at_seven_fifths :
    steadyFiringRate (7 / 5) (1 / 20) < 38 / 100 := by
  have hR : Real.sqrt ((7 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ 1401 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hv :
      Real.sqrt ((7 / 5 : ℝ) + Real.sqrt ((7 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) ≤ 1674 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have h2 : 14142 / 10000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [steadyFiringRate_def]
  have hden : 3.1415 * (14142 / 10000) < Real.pi * Real.sqrt 2 := by nlinarith
  calc Real.sqrt ((7 / 5 : ℝ) + Real.sqrt ((7 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) /
        (Real.pi * Real.sqrt 2)
      ≤ (1674 / 1000) / (Real.pi * Real.sqrt 2) := by gcongr
    _ < (1674 / 1000) / (3.1415 * (14142 / 10000)) := by gcongr
    _ < 38 / 100 := by norm_num

/-- **Excitatory Narrow-Degree Bistability Benchmark (`σ = 10`)**:
At excitatory parameters `Δ = 1 / 20`, `K = 5`, `mk = 100`, `η₀ = -3 / 5`:
1. On the symmetric two-degree distribution `{90, 110}` (weights `1 / 2, 1 / 2`), there exist at
   least three distinct equilibria `0 < s₁ < 1 / 10 < s₂ < 1 / 4 < s₃ < 2 / 5`.
2. On the `100`-point midpoint-discretized uniform distribution
   (`midpointDegreeNode 100 10 100`, `midpointDegreeWeight 100`), there likewise exist at least
   three distinct equilibria `0 < s₁ < 1 / 10 < s₂ < 1 / 4 < s₃ < 2 / 5`. -/
theorem bistable_narrow_sigma10_exists_three :
    let twoPt : Bool → ℝ := fun b ↦ if b then 90 else 110
    let wTwo : Bool → ℝ := fun _ ↦ 1 / 2
    let fTwo : ℝ → ℝ := synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100 twoPt wTwo
    let fMid : ℝ → ℝ := synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100
      (midpointDegreeNode 100 10 100) (midpointDegreeWeight 100)
    (∃ s₁ s₂ s₃ : ℝ, 0 < s₁ ∧ s₁ < 1 / 10 ∧ 1 / 10 < s₂ ∧ s₂ < 1 / 4 ∧ 1 / 4 < s₃ ∧ s₃ < 2 / 5 ∧
      fTwo s₁ = s₁ ∧ fTwo s₂ = s₂ ∧ fTwo s₃ = s₃) ∧
    (∃ s₁ s₂ s₃ : ℝ, 0 < s₁ ∧ s₁ < 1 / 10 ∧ 1 / 10 < s₂ ∧ s₂ < 1 / 4 ∧ 1 / 4 < s₃ ∧ s₃ < 2 / 5 ∧
      fMid s₁ = s₁ ∧ fMid s₂ = s₂ ∧ fMid s₃ = s₃) := by
  dsimp only
  have hΔ : (0 : ℝ) < 1 / 20 := by norm_num
  have hK : (0 : ℝ) < 5 := by norm_num
  have hmk : (0 : ℝ) < 100 := by norm_num
  let twoPt : Bool → ℝ := fun b ↦ if b then 90 else 110
  let wTwo : Bool → ℝ := fun _ ↦ 1 / 2
  let gTwo : ℝ → ℝ := fun s ↦ synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100 twoPt wTwo s - s
  let gMid : ℝ → ℝ := fun s ↦ synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100
    (midpointDegreeNode 100 10 100) (midpointDegreeWeight 100) s - s
  have hgTwo_cont : Continuous gTwo :=
    ((continuous_sum_univ _ fun b ↦ continuous_const.mul
      ((continuous_steadyFiringRate (1 / 20)).comp (by fun_prop))).sub continuous_id)
  have hgMid_cont : Continuous gMid :=
    ((continuous_sum_univ _ fun m ↦ continuous_const.mul
      ((continuous_steadyFiringRate (1 / 20)).comp (by fun_prop))).sub continuous_id)
  have hgTwo_0 : 0 < gTwo 0 := by
    dsimp only [gTwo]
    rw [synapticSteadyStateMap_def, Fintype.sum_bool]
    dsimp [twoPt, wTwo]
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    linarith [steadyFiringRate_pos (-3 / 5) hΔ]
  have hgTwo_10 : gTwo (1 / 10) < 0 := by
    dsimp only [gTwo]
    rw [synapticSteadyStateMap_def, Fintype.sum_bool]
    dsimp [twoPt, wTwo]
    have h1 : (-3 / 5 : ℝ) + 5 * 90 * (1 / 10) / 100 = -3 / 20 := by norm_num
    have h2 : (-3 / 5 : ℝ) + 5 * 110 * (1 / 10) / 100 = -1 / 20 := by norm_num
    rw [h1, h2]
    linarith [steadyFiringRate_at_neg_three_twentieths, steadyFiringRate_at_neg_one_twentieth]
  have hgTwo_25 : 0 < gTwo (1 / 4) := by
    dsimp only [gTwo]
    rw [synapticSteadyStateMap_def, Fintype.sum_bool]
    dsimp [twoPt, wTwo]
    have h1 : (-3 / 5 : ℝ) + 5 * 90 * (1 / 4) / 100 = 21 / 40 := by norm_num
    have h2 : (-3 / 5 : ℝ) + 5 * 110 * (1 / 4) / 100 = 31 / 40 := by norm_num
    rw [h1, h2]
    linarith [steadyFiringRate_at_21_40, steadyFiringRate_at_31_40]
  have hgTwo_40 : gTwo (2 / 5) < 0 := by
    dsimp only [gTwo]
    have hp_nn : ∀ b : Bool, 0 ≤ wTwo b := fun _ ↦ by norm_num
    have hp_sum : (∑ b : Bool, wTwo b) = 1 := by
      rw [Fintype.sum_bool]; dsimp [wTwo]; norm_num
    have hk_mean : (∑ b : Bool, wTwo b * twoPt b) = 100 := by
      rw [Fintype.sum_bool]; dsimp [wTwo, twoPt]; norm_num
    have hsupra : ∀ b : Bool,
        (1 / 20 : ℝ) / Real.sqrt 3 ≤ -3 / 5 + 5 * twoPt b * (2 / 5) / 100 := by
      have h3_gt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hdiv_lt : (1 / 20 : ℝ) / Real.sqrt 3 < 1 / 20 := div_lt_self (by norm_num) h3_gt
      intro b; cases b <;> dsimp [twoPt] <;> linarith
    have hj := (excitatory_jensen_narrowing hΔ hK hmk (by norm_num : (0 : ℝ) < 2 / 5)
      twoPt wTwo hp_nn hp_sum hk_mean hsupra).1
    have hrew : (-3 / 5 : ℝ) + 5 * (2 / 5) = 7 / 5 := by norm_num
    rw [hrew] at hj
    linarith [hj, steadyFiringRate_at_seven_fifths]
  have hgMid_0 : 0 < gMid 0 := by
    dsimp only [gMid]
    rw [synapticSteadyStateMap_def]
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    rw [← Finset.sum_mul, sum_midpointDegreeWeight (by decide), one_mul]
    exact steadyFiringRate_pos (-3 / 5) hΔ
  have hgMid_10 : gMid (1 / 10) < 0 := by
    dsimp only [gMid]
    rw [synapticSteadyStateMap_def]
    have hnode : ∀ m : Fin 100,
        steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 10 100 m * (1 / 10) / 100) (1 / 20) <
          1 / 25 := fun m ↦ by
      have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 10) m
      refine lt_trans ((strictMono_steadyFiringRate hΔ) ?_) steadyFiringRate_at_neg_one_twentieth
      linarith [hmem.2]
    have hsum_lt : (∑ m : Fin 100, midpointDegreeWeight 100 m *
        steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 10 100 m * (1 / 10) / 100) (1 / 20)) <
        ∑ m : Fin 100, midpointDegreeWeight 100 m * (1 / 25 : ℝ) := by
      refine Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (hnode m).le
        (by rw [midpointDegreeWeight_apply]; norm_num)) ?_
      refine ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hnode 0)
        (by rw [midpointDegreeWeight_apply]; norm_num)⟩
    rw [← Finset.sum_mul, sum_midpointDegreeWeight (by decide), one_mul] at hsum_lt
    linarith
  have hgMid_25 : 0 < gMid (1 / 4) := by
    dsimp only [gMid]
    rw [synapticSteadyStateMap_def]
    have hconc := steadyFiringRate_strictConcaveOn_suprathreshold hΔ |>.concaveOn
    have h3_gt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv_lt : (1 / 20 : ℝ) / Real.sqrt 3 < 1 / 20 := div_lt_self (by norm_num) h3_gt
    have ha_mem : (21 / 40 : ℝ) ∈ Ici ((1 / 20 : ℝ) / Real.sqrt 3) := by rw [mem_Ici]; linarith
    have hb_mem : (31 / 40 : ℝ) ∈ Ici ((1 / 20 : ℝ) / Real.sqrt 3) := by rw [mem_Ici]; linarith
    have hpt : ∀ m : Fin 100,
        let t : ℝ := (midpointDegreeNode 100 10 100 m - 90) / 20
        (1 - t) * steadyFiringRate (21 / 40) (1 / 20) +
          t * steadyFiringRate (31 / 40) (1 / 20) ≤
          steadyFiringRate
            (-3 / 5 + 5 * midpointDegreeNode 100 10 100 m * (1 / 4) / 100) (1 / 20) := by
      intro m t
      have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 10) m
      have ht0 : 0 ≤ t := by dsimp [t]; linarith [hmem.1]
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith [hmem.2]
      have hconv := hconc.2 ha_mem hb_mem ht1 ht0 (by ring)
      convert hconv using 2
      dsimp [t]; ring
    have hsum_ge :
        ∑ m : Fin 100, midpointDegreeWeight 100 m *
            ((1 - (midpointDegreeNode 100 10 100 m - 90) / 20) *
              steadyFiringRate (21 / 40) (1 / 20) +
              ((midpointDegreeNode 100 10 100 m - 90) / 20) *
              steadyFiringRate (31 / 40) (1 / 20)) ≤
          ∑ m : Fin 100, midpointDegreeWeight 100 m *
            steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 10 100 m * (1 / 4) / 100)
              (1 / 20) :=
      Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hpt m) (by rw [midpointDegreeWeight_apply]; norm_num)
    have hsum_t : (∑ m : Fin 100, midpointDegreeWeight 100 m *
        ((midpointDegreeNode 100 10 100 m - 90) / 20)) = 1 / 2 := by
      have hrew : (∑ m : Fin 100, midpointDegreeWeight 100 m *
          ((midpointDegreeNode 100 10 100 m - 90) / 20)) =
          ((∑ m : Fin 100, midpointDegreeWeight 100 m * midpointDegreeNode 100 10 100 m) -
            90 * ∑ m : Fin 100, midpointDegreeWeight 100 m) / 20 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hrew, sum_midpointDegree_100, sum_midpointDegreeWeight (by decide)]; norm_num
    have hsum_1mt : (∑ m : Fin 100, midpointDegreeWeight 100 m *
        (1 - (midpointDegreeNode 100 10 100 m - 90) / 20)) = 1 / 2 := by
      have hadd : (∑ m : Fin 100, midpointDegreeWeight 100 m *
          (1 - (midpointDegreeNode 100 10 100 m - 90) / 20)) +
          (∑ m : Fin 100, midpointDegreeWeight 100 m *
          ((midpointDegreeNode 100 10 100 m - 90) / 20)) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ m : Fin 100, (midpointDegreeWeight 100 m *
              (1 - (midpointDegreeNode 100 10 100 m - 90) / 20) +
              midpointDegreeWeight 100 m *
              ((midpointDegreeNode 100 10 100 m - 90) / 20))
            = ∑ m : Fin 100, midpointDegreeWeight 100 m :=
              Finset.sum_congr rfl fun m _ ↦ by ring
          _ = 1 := sum_midpointDegreeWeight (by decide)
      linarith
    have hlhs_eq : ∑ m : Fin 100, midpointDegreeWeight 100 m *
        ((1 - (midpointDegreeNode 100 10 100 m - 90) / 20) *
          steadyFiringRate (21 / 40) (1 / 20) +
          ((midpointDegreeNode 100 10 100 m - 90) / 20) *
          steadyFiringRate (31 / 40) (1 / 20)) =
        (1 / 2) * steadyFiringRate (21 / 40) (1 / 20) +
          (1 / 2) * steadyFiringRate (31 / 40) (1 / 20) := by
      calc ∑ m : Fin 100, midpointDegreeWeight 100 m *
            ((1 - (midpointDegreeNode 100 10 100 m - 90) / 20) *
              steadyFiringRate (21 / 40) (1 / 20) +
              ((midpointDegreeNode 100 10 100 m - 90) / 20) *
              steadyFiringRate (31 / 40) (1 / 20))
          = (∑ m : Fin 100, midpointDegreeWeight 100 m *
              (1 - (midpointDegreeNode 100 10 100 m - 90) / 20)) *
              steadyFiringRate (21 / 40) (1 / 20) +
            (∑ m : Fin 100, midpointDegreeWeight 100 m *
              ((midpointDegreeNode 100 10 100 m - 90) / 20)) *
              steadyFiringRate (31 / 40) (1 / 20) := by
            simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (1 / 2) * steadyFiringRate (21 / 40) (1 / 20) +
              (1 / 2) * steadyFiringRate (31 / 40) (1 / 20) := by rw [hsum_1mt, hsum_t]
    rw [hlhs_eq] at hsum_ge
    linarith [steadyFiringRate_at_21_40, steadyFiringRate_at_31_40]
  have hgMid_40 : gMid (2 / 5) < 0 := by
    dsimp only [gMid]
    have hp_nn : ∀ m : Fin 100, 0 ≤ midpointDegreeWeight 100 m := fun m ↦ by
      rw [midpointDegreeWeight_apply]; norm_num
    have hp_sum : (∑ m : Fin 100, midpointDegreeWeight 100 m) = 1 :=
      sum_midpointDegreeWeight (by decide)
    have hk_mean : (∑ m : Fin 100, midpointDegreeWeight 100 m * midpointDegreeNode 100 10 100 m) =
        100 := sum_midpointDegree_100 10
    have hsupra : ∀ m : Fin 100, (1 / 20 : ℝ) / Real.sqrt 3 ≤
        -3 / 5 + 5 * midpointDegreeNode 100 10 100 m * (2 / 5) / 100 := fun m ↦ by
      have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 10) m
      have h3_gt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hdiv_lt : (1 / 20 : ℝ) / Real.sqrt 3 < 1 / 20 := div_lt_self (by norm_num) h3_gt
      linarith [hmem.1]
    have hj := (excitatory_jensen_narrowing hΔ hK hmk (by norm_num : (0 : ℝ) < 2 / 5)
      (midpointDegreeNode 100 10 100) (midpointDegreeWeight 100) hp_nn hp_sum hk_mean hsupra).1
    have hrew : (-3 / 5 : ℝ) + 5 * (2 / 5) = 7 / 5 := by norm_num
    rw [hrew] at hj
    linarith [hj, steadyFiringRate_at_seven_fifths]
  have solve_three : ∀ {g : ℝ → ℝ}, Continuous g →
      0 < g 0 → g (1 / 10) < 0 → 0 < g (1 / 4) → g (2 / 5) < 0 →
      ∃ s₁ s₂ s₃ : ℝ, 0 < s₁ ∧ s₁ < 1 / 10 ∧ 1 / 10 < s₂ ∧ s₂ < 1 / 4 ∧ 1 / 4 < s₃ ∧ s₃ < 2 / 5 ∧
        g s₁ = 0 ∧ g s₂ = 0 ∧ g s₃ = 0 := by
    intro g hg hg0 hg10 hg25 hg40
    rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 10) hg.continuousOn
      ⟨hg10.le, hg0.le⟩ with ⟨s₁, hs₁_m, hs₁_z⟩
    rcases intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4) hg.continuousOn
      ⟨hg10.le, hg25.le⟩ with ⟨s₂, hs₂_m, hs₂_z⟩
    rcases intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 2 / 5) hg.continuousOn
      ⟨hg40.le, hg25.le⟩ with ⟨s₃, hs₃_m, hs₃_z⟩
    have hs₁_gt : 0 < s₁ := lt_of_le_of_ne hs₁_m.1 fun h ↦ by rw [← h] at hs₁_z; linarith
    have hs₁_lt : s₁ < 1 / 10 := lt_of_le_of_ne hs₁_m.2 fun h ↦ by rw [h] at hs₁_z; linarith
    have hs₂_gt : 1 / 10 < s₂ := lt_of_le_of_ne hs₂_m.1 fun h ↦ by rw [← h] at hs₂_z; linarith
    have hs₂_lt : s₂ < 1 / 4 := lt_of_le_of_ne hs₂_m.2 fun h ↦ by rw [h] at hs₂_z; linarith
    have hs₃_gt : 1 / 4 < s₃ := lt_of_le_of_ne hs₃_m.1 fun h ↦ by rw [← h] at hs₃_z; linarith
    have hs₃_lt : s₃ < 2 / 5 := lt_of_le_of_ne hs₃_m.2 fun h ↦ by rw [h] at hs₃_z; linarith
    exact ⟨s₁, s₂, s₃, hs₁_gt, hs₁_lt, hs₂_gt, hs₂_lt, hs₃_gt, hs₃_lt, hs₁_z, hs₂_z, hs₃_z⟩
  obtain ⟨a1, a2, a3, ha⟩ := solve_three hgTwo_cont hgTwo_0 hgTwo_10 hgTwo_25 hgTwo_40
  obtain ⟨b1, b2, b3, hb⟩ := solve_three hgMid_cont hgMid_0 hgMid_10 hgMid_25 hgMid_40
  refine ⟨⟨a1, a2, a3, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    sub_eq_zero.mp ha.2.2.2.2.2.2.1, sub_eq_zero.mp ha.2.2.2.2.2.2.2.1,
    sub_eq_zero.mp ha.2.2.2.2.2.2.2.2⟩,
    ⟨b1, b2, b3, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    sub_eq_zero.mp hb.2.2.2.2.2.2.1, sub_eq_zero.mp hb.2.2.2.2.2.2.2.1,
    sub_eq_zero.mp hb.2.2.2.2.2.2.2.2⟩⟩

private noncomputable def steadyFiringRateAntideriv (c Δ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (2 * c - Real.sqrt (c ^ 2 + Δ ^ 2)) * steadyFiringRate c Δ

private lemma hasDerivAt_steadyFiringRateAntideriv (c : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasDerivAt (fun x ↦ steadyFiringRateAntideriv x Δ) (steadyFiringRate c Δ) c := by
  have hR_pos : 0 < Real.sqrt (c ^ 2 + Δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + Δ ^ 2))
      (2 * c / (2 * Real.sqrt (c ^ 2 + Δ ^ 2))) c := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 + Δ ^ 2) (2 * c) c := by
      convert (hasDerivAt_pow 2 c).add_const (Δ ^ 2) using 1; ring
    exact hp.sqrt (by positivity)
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 c := hasDerivAt_id c
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * (2 * x - Real.sqrt (x ^ 2 + Δ ^ 2)))
      ((2 / 3 : ℝ) * (2 - 2 * c / (2 * Real.sqrt (c ^ 2 + Δ ^ 2)))) c := by
    simpa only [mul_one] using ((hid.const_mul 2).fun_sub hR_d).const_mul (2 / 3 : ℝ)
  have hprod := hlin.mul (hasDerivAt_steadyFiringRate c hΔ)
  convert hprod using 1
  · ext x; simp [steadyFiringRateAntideriv]
  · have hR0 : Real.sqrt (c ^ 2 + Δ ^ 2) ≠ 0 := hR_pos.ne'
    calc steadyFiringRate c Δ
        = (6 * Real.sqrt (c ^ 2 + Δ ^ 2) * steadyFiringRate c Δ) /
            (6 * Real.sqrt (c ^ 2 + Δ ^ 2)) := by
          rw [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hR0)]
      _ = (2 / 3 : ℝ) * (2 - 2 * c / (2 * Real.sqrt (c ^ 2 + Δ ^ 2))) * steadyFiringRate c Δ +
            (2 / 3 : ℝ) * (2 * c - Real.sqrt (c ^ 2 + Δ ^ 2)) *
              (steadyFiringRate c Δ / (2 * Real.sqrt (c ^ 2 + Δ ^ 2))) := by
          field_simp [hR0]; ring

private lemma steadyFiringRateAntideriv_sub_bound (a b : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in a..b, steadyFiringRate x Δ =
      steadyFiringRateAntideriv b Δ - steadyFiringRateAntideriv a Δ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_steadyFiringRateAntideriv x hΔ)
    ((continuous_steadyFiringRate Δ).intervalIntegrable a b)

private lemma steadyFiringRateAntideriv_neg_three_fifths :
    -(1 / 80 : ℝ) < steadyFiringRateAntideriv (-3 / 5) (1 / 20) := by
  have hR : Real.sqrt ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ 6021 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hv : Real.sqrt ((-3 / 5 : ℝ) + Real.sqrt ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) ≤
      46 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have h2 : 14142 / 10000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hF_ub : steadyFiringRate (-3 / 5) (1 / 20) ≤ 1036 / 100000 := by
    rw [steadyFiringRate_def]
    have hden : 3.1415 * (14142 / 10000) < Real.pi * Real.sqrt 2 := by nlinarith
    calc Real.sqrt ((-3 / 5 : ℝ) + Real.sqrt ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)) /
          (Real.pi * Real.sqrt 2)
        ≤ (46 / 1000) / (Real.pi * Real.sqrt 2) := by gcongr
      _ ≤ (46 / 1000) / (3.1415 * (14142 / 10000)) := by gcongr
      _ ≤ 1036 / 100000 := by norm_num
  have hF_nn : 0 ≤ steadyFiringRate (-3 / 5) (1 / 20) :=
    (steadyFiringRate_pos (-3 / 5) (by norm_num)).le
  dsimp [steadyFiringRateAntideriv]
  have hfac : (-18021 / 10000 : ℝ) ≤ 2 * (-3 / 5 : ℝ) -
      Real.sqrt ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) := by linarith
  have hfac_neg : 2 * (-3 / 5 : ℝ) - Real.sqrt ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ 0 := by
    have := Real.sqrt_nonneg ((-3 / 5 : ℝ) ^ 2 + (1 / 20 : ℝ) ^ 2)
    linarith
  nlinarith

private lemma steadyFiringRateAntideriv_upper (c : ℝ) :
    steadyFiringRateAntideriv c (1 / 20) ≤
      (2 / (3 * Real.pi)) * (max c 0 + 1 / 40) ^ (3 / 2 : ℝ) := by
  have hΔ : (0 : ℝ) < 1 / 20 := by norm_num
  have hR_pos : 0 < Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hF_nn : 0 ≤ steadyFiringRate c (1 / 20) := (steadyFiringRate_pos c hΔ).le
  rcases le_or_gt c 0 with hc0 | hc0
  · have hG_nonpos : steadyFiringRateAntideriv c (1 / 20) ≤ 0 := by
      dsimp [steadyFiringRateAntideriv]
      have : 2 * c - Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ 0 := by linarith
      nlinarith
    have hrhs_nn : 0 ≤ (2 / (3 * Real.pi)) * (max c 0 + 1 / 40) ^ (3 / 2 : ℝ) := by positivity
    exact hG_nonpos.trans hrhs_nn
  · have hmax : max c 0 = c := max_eq_left hc0.le
    rw [hmax]
    have hR_gt : c < Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hR_le : Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ c + 1 / 20 := by
      rw [Real.sqrt_le_iff]; refine ⟨by linarith, by nlinarith⟩
    have h2cR : 2 * c - Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ c := by linarith
    have hsum_le : c + Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2) ≤ 2 * (c + 1 / 40) := by linarith
    have hv_le : Real.sqrt (c + Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2)) ≤
        Real.sqrt 2 * Real.sqrt (c + 1 / 40) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hsum_le
    have hF_le : steadyFiringRate c (1 / 20) ≤ Real.sqrt (c + 1 / 40) / Real.pi := by
      rw [steadyFiringRate_def]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_div_iff₀ (mul_pos hpi h2) hpi]
      calc Real.sqrt (c + Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2)) * Real.pi
          ≤ (Real.sqrt 2 * Real.sqrt (c + 1 / 40)) * Real.pi := by gcongr
        _ = Real.sqrt (c + 1 / 40) * (Real.pi * Real.sqrt 2) := by ring
    have hpow : (c + 1 / 40) * Real.sqrt (c + 1 / 40) = (c + 1 / 40) ^ (3 / 2 : ℝ) := by
      have hu : 0 ≤ c + 1 / 40 := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hu (by norm_num)]
      norm_num
    dsimp [steadyFiringRateAntideriv]
    calc (2 / 3 : ℝ) * (2 * c - Real.sqrt (c ^ 2 + (1 / 20 : ℝ) ^ 2)) * steadyFiringRate c (1 / 20)
        ≤ (2 / 3 : ℝ) * (c + 1 / 40) * steadyFiringRate c (1 / 20) := by nlinarith
      _ ≤ (2 / 3 : ℝ) * (c + 1 / 40) * (Real.sqrt (c + 1 / 40) / Real.pi) := by gcongr
      _ = (2 / (3 * Real.pi)) * ((c + 1 / 40) * Real.sqrt (c + 1 / 40)) := by ring
      _ = (2 / (3 * Real.pi)) * (c + 1 / 40) ^ (3 / 2 : ℝ) := by rw [hpow]

private lemma polynomial_global_pos_aux {u : ℝ} (hu : 0 ≤ u) :
    0 < (9 * ((200 * u + 115) / 1918) ^ 2 - 1 / 80 : ℝ) ^ 2 - (1 / 22 : ℝ) * u ^ 3 := by
  have heq : (9 * ((200 * u + 115) / 1918) ^ 2 - 1 / 80 : ℝ) ^ 2 - (1 / 22 : ℝ) * u ^ 3 =
      ((8100000000 : ℝ) / 845813141761) *
          (u ^ 2 - (435953141761 : ℝ) / 356400000000 * u) ^ 2 +
        ((29473031057113437818879 : ℝ) / 13263703363839297600000000) * u ^ 2 +
        ((7559738325 : ℝ) / 1691626283522) * u +
        (2133992150761 : ℝ) / 5413204107270400 := by ring
  rw [heq]
  positivity

private lemma steadyFiringRate_at_neg_2675 :
    steadyFiringRate (-2675 / 10000) (1 / 20) < 1 / 50 :=
  steadyFiringRate_lt_of_bounds (r := 273 / 1000) (v := 75 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma steadyFiringRate_at_neg_068 :
    steadyFiringRate (-68 / 1000) (1 / 20) < 7 / 200 :=
  steadyFiringRate_lt_of_bounds (r := 85 / 1000) (v := 131 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def sigma90Map (s : ℝ) : ℝ :=
  synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100
    (midpointDegreeNode 100 90 100) (midpointDegreeWeight 100) s

/-- **Excitatory Broad-Degree Monostability Benchmark (`σ = 90`)**:
At the same excitatory parameters `Δ = 1 / 20`, `K = 5`, `mk = 100`, `η₀ = -3 / 5`, on the broad
`100`-point midpoint-discretized uniform distribution (`midpointDegreeNode 100 90 100`,
`midpointDegreeWeight 100`), the equilibrium `s*` of `synapticSteadyStateMap` is **unique** and
lies strictly inside `(0, 1 / 50)`. -/
theorem monostable_broad_sigma90_unique :
    ∃! s : ℝ, synapticSteadyStateMap (-3 / 5) (1 / 20) 5 100
      (midpointDegreeNode 100 90 100) (midpointDegreeWeight 100) s = s := by
  have hΔ : (0 : ℝ) < 1 / 20 := by norm_num
  change ∃! s : ℝ, sigma90Map s = s
  have hf_cont : Continuous sigma90Map := by
    unfold sigma90Map synapticSteadyStateMap
    exact continuous_sum_univ _ fun m ↦ continuous_const.mul
      ((continuous_steadyFiringRate (1 / 20)).comp (by fun_prop))
  have hf_mono : Monotone sigma90Map := fun a b hab ↦ by
    unfold sigma90Map
    rw [synapticSteadyStateMap_def, synapticSteadyStateMap_def]
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
      (by rw [midpointDegreeWeight_apply]; norm_num)
    refine (strictMono_steadyFiringRate hΔ).monotone ?_
    have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 90) m
    have hk_pos : 0 < midpointDegreeNode 100 90 100 m := by linarith [hmem.1]
    nlinarith
  have hf_pos : ∀ s : ℝ, 0 < sigma90Map s := fun s ↦ by
    unfold sigma90Map
    rw [synapticSteadyStateMap_def]
    refine Finset.sum_pos (fun m _ ↦ mul_pos (by rw [midpointDegreeWeight_apply]; norm_num)
      (steadyFiringRate_pos _ hΔ)) Finset.univ_nonempty
  have h_le_bound : ∀ {s_eval bound : ℝ},
      (∀ m : Fin 100, steadyFiringRate
        (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s_eval / 100) (1 / 20) < bound) →
      sigma90Map s_eval < bound := fun {s_eval bound} hnode ↦ by
    unfold sigma90Map
    rw [synapticSteadyStateMap_def]
    have hsum_lt : (∑ m : Fin 100, midpointDegreeWeight 100 m *
        steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s_eval / 100)
          (1 / 20)) < ∑ m : Fin 100, midpointDegreeWeight 100 m * bound := by
      refine Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (hnode m).le
        (by rw [midpointDegreeWeight_apply]; norm_num)) ?_
      exact ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hnode 0)
        (by rw [midpointDegreeWeight_apply]; norm_num)⟩
    rwa [← Finset.sum_mul, sum_midpointDegreeWeight (by decide), one_mul] at hsum_lt
  have h_lt_7_200 : sigma90Map (7 / 200) < 1 / 50 := h_le_bound fun m ↦ by
    have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 90) m
    exact lt_trans ((strictMono_steadyFiringRate hΔ) (by linarith [hmem.2]))
      steadyFiringRate_at_neg_2675
  have h_lt_1_50 : sigma90Map (1 / 50) < 1 / 50 :=
    (hf_mono (by norm_num : (1 / 50 : ℝ) ≤ 7 / 200)).trans_lt h_lt_7_200
  have h_lt_7_125 : sigma90Map (7 / 125) < 7 / 200 := h_le_bound fun m ↦ by
    have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 90) m
    exact lt_trans ((strictMono_steadyFiringRate hΔ) (by linarith [hmem.2]))
      steadyFiringRate_at_neg_068
  have hg0 : 0 < sigma90Map 0 - 0 := by linarith [hf_pos 0]
  have hg_end : sigma90Map (1 / 50) - 1 / 50 < 0 := sub_neg.mpr h_lt_1_50
  rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 50)
      (hf_cont.sub continuous_id).continuousOn ⟨hg_end.le, hg0.le⟩ with ⟨s_star, hs_mem, hs_eq⟩
  have hs_fix : sigma90Map s_star = s_star := sub_eq_zero.mp hs_eq
  have hderiv_lt : ∀ s ∈ Icc (0 : ℝ) (1 / 50), deriv sigma90Map s < 1 := by
    intro s hs
    have hd_f : HasDerivAt sigma90Map
        (∑ m : Fin 100, midpointDegreeWeight 100 m *
          ((5 * midpointDegreeNode 100 90 100 m / 100) *
            (steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) /
              (2 * Real.sqrt ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 +
                (1 / 20 : ℝ) ^ 2))))) s := by
      unfold sigma90Map synapticSteadyStateMap
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
      have hlin : HasDerivAt (fun x : ℝ ↦ -3 / 5 + 5 * midpointDegreeNode 100 90 100 m * x / 100)
          (5 * midpointDegreeNode 100 90 100 m / 100) s := by
        simpa only [mul_one, zero_add] using (hasDerivAt_const s (-3 / 5 : ℝ)).fun_add
          ((hid.const_mul (5 * midpointDegreeNode 100 90 100 m)).div_const 100)
      have hcomp : HasDerivAt
          (fun x ↦ steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * x / 100)
            (1 / 20))
          ((5 * midpointDegreeNode 100 90 100 m / 100) *
            (steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) /
              (2 * Real.sqrt ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 +
                (1 / 20 : ℝ) ^ 2)))) s := by
        simpa only [Function.comp_def, smul_eq_mul] using
          (hasDerivAt_steadyFiringRate _ hΔ).scomp s hlin
      exact hcomp.const_mul (midpointDegreeWeight 100 m)
    rw [hd_f.deriv]
    have hterm_lt : ∀ m : Fin 100,
        (5 * midpointDegreeNode 100 90 100 m / 100) *
          (steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) /
            (2 * Real.sqrt ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 +
              (1 / 20 : ℝ) ^ 2))) < 1 := fun m ↦ by
      have hmem := midpointDegreeNode_mem_Ioo (mk := 100) (by norm_num : (0 : ℝ) < 90) m
      have hc_lt : -3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100 < -3 / 20 := by
        have hk_pos : 0 < midpointDegreeNode 100 90 100 m := by linarith [hmem.1]
        nlinarith [hmem.2, hs.2]
      have hF_lt : steadyFiringRate
          (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) < 1 / 40 :=
        lt_trans ((strictMono_steadyFiringRate hΔ) hc_lt) steadyFiringRate_at_neg_three_twentieths
      have hR_gt : 3 / 20 < Real.sqrt
          ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 + (1 / 20 : ℝ) ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by nlinarith)
      have hF_pos := steadyFiringRate_pos
        (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) hΔ
      have hdF_lt : steadyFiringRate
          (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) /
          (2 * Real.sqrt
            ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 + (1 / 20 : ℝ) ^ 2)) <
          (1 / 40) / (2 * (3 / 20)) := by gcongr
      have hk_le : 5 * midpointDegreeNode 100 90 100 m / 100 < 19 / 2 := by linarith [hmem.2]
      have hk_pos : 0 < 5 * midpointDegreeNode 100 90 100 m / 100 := by linarith [hmem.1]
      nlinarith
    calc ∑ m : Fin 100, midpointDegreeWeight 100 m *
          ((5 * midpointDegreeNode 100 90 100 m / 100) *
            (steadyFiringRate (-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) (1 / 20) /
              (2 * Real.sqrt ((-3 / 5 + 5 * midpointDegreeNode 100 90 100 m * s / 100) ^ 2 +
                (1 / 20 : ℝ) ^ 2))))
        < ∑ m : Fin 100, midpointDegreeWeight 100 m * 1 := by
          refine Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (hterm_lt m).le
            (by rw [midpointDegreeWeight_apply]; norm_num)) ?_
          exact ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hterm_lt 0)
            (by rw [midpointDegreeWeight_apply]; norm_num)⟩
      _ = 1 := by rw [← Finset.sum_mul, sum_midpointDegreeWeight (by decide), one_mul]
  have hf_lt_large : ∀ s : ℝ, 7 / 125 ≤ s → sigma90Map s < s := by
    intro s hs_ge
    have hs_pos : 0 < s := by linarith
    let step : ℝ := (9 / 5 : ℝ)
    let a : ℕ → ℝ := fun m ↦ 10 + step * (m : ℝ)
    let x_node : Fin 100 → ℝ := fun m ↦ -3 / 5 + (1 / 20 : ℝ) * midpointDegreeNode 100 90 100 m * s
    have hfx_eq : sigma90Map s =
        ∑ m : Fin 100, (1 / 100 : ℝ) * steadyFiringRate (x_node m) (1 / 20) := by
      unfold sigma90Map
      rw [synapticSteadyStateMap_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [midpointDegreeWeight_apply]; congr 2; dsimp [x_node]; ring
    have ha_val : ∀ m : Fin 100, midpointDegreeNode 100 90 100 m = (a m + a (m + 1)) / 2 :=
      fun m ↦ by
        rw [midpointDegreeNode_apply]
        dsimp [a, step]; push_cast; ring
    let c_pt : ℕ → ℝ := fun m ↦ -3 / 5 + (1 / 20 : ℝ) * a m * s
    have hc_mono : ∀ m : ℕ, c_pt m ≤ c_pt (m + 1) := fun m ↦ by
      dsimp [c_pt, a, step]; push_cast; linarith
    have hx_le_c : ∀ m : Fin 100, x_node m ≤ c_pt (m.1 + 1) := fun m ↦ by
      dsimp [x_node, c_pt]
      rw [ha_val m]
      have ha_lt : a m.1 < a (m.1 + 1) := by dsimp [a, step]; push_cast; linarith
      nlinarith
    have hmid_int : ∀ m : Fin 100,
        (9 / 5 : ℝ) * (s / 20) * steadyFiringRate (x_node m) (1 / 20) ≤
          ∫ x in c_pt (m.1 + 1)..c_pt (m.1 + 2), steadyFiringRate x (1 / 20) := fun m ↦ by
      have hlen : c_pt (m.1 + 2) - c_pt (m.1 + 1) = (9 / 5 : ℝ) * (s / 20) := by
        dsimp [c_pt, a, step]; push_cast; ring
      have hle_c : c_pt (m.1 + 1) ≤ c_pt (m.1 + 2) := hc_mono (m.1 + 1)
      calc (9 / 5 : ℝ) * (s / 20) * steadyFiringRate (x_node m) (1 / 20)
          = ∫ _ in c_pt (m.1 + 1)..c_pt (m.1 + 2), steadyFiringRate (x_node m) (1 / 20) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
        _ ≤ ∫ x in c_pt (m.1 + 1)..c_pt (m.1 + 2), steadyFiringRate x (1 / 20) :=
            intervalIntegral.integral_mono_on hle_c intervalIntegrable_const
              ((continuous_steadyFiringRate (1 / 20)).intervalIntegrable _ _)
              fun x hx ↦ (strictMono_steadyFiringRate hΔ).monotone ((hx_le_c m).trans hx.1)
    have hsum_int :
        (9 / 5 : ℝ) * (s / 20) * (∑ m : Fin 100, steadyFiringRate (x_node m) (1 / 20)) ≤
          ∫ x in c_pt 1..c_pt 101, steadyFiringRate x (1 / 20) := by
      rw [Finset.mul_sum]
      calc ∑ m : Fin 100, (9 / 5 : ℝ) * (s / 20) * steadyFiringRate (x_node m) (1 / 20)
          ≤ ∑ m : Fin 100, ∫ x in c_pt (m.1 + 1)..c_pt (m.1 + 2), steadyFiringRate x (1 / 20) :=
            Finset.sum_le_sum fun m _ ↦ hmid_int m
        _ = ∫ x in c_pt 1..c_pt 101, steadyFiringRate x (1 / 20) := by
            rw [Fin.sum_univ_eq_sum_range (fun m ↦
              ∫ x in c_pt (m + 1)..c_pt (m + 2), steadyFiringRate x (1 / 20))]
            have hsum_con : ∀ n : ℕ,
                ∑ m ∈ Finset.range n,
                  ∫ x in c_pt (m + 1)..c_pt (m + 2), steadyFiringRate x (1 / 20) =
                  ∫ x in c_pt 1..c_pt (n + 1), steadyFiringRate x (1 / 20) := fun n ↦ by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals]
                · exact (continuous_steadyFiringRate (1 / 20)).intervalIntegrable _ _
                · exact (continuous_steadyFiringRate (1 / 20)).intervalIntegrable _ _
            exact hsum_con 100
    have hc1_ge : (-3 / 5 : ℝ) ≤ c_pt 1 := by
      dsimp [c_pt, a, step]; push_cast; linarith
    have hc101_eq : c_pt 101 = -3 / 5 + (959 / 100 : ℝ) * s := by
      dsimp [c_pt, a, step]; ring
    have hint_le : ∫ x in c_pt 1..c_pt 101, steadyFiringRate x (1 / 20) ≤
        steadyFiringRateAntideriv (c_pt 101) (1 / 20) -
          steadyFiringRateAntideriv (-3 / 5) (1 / 20) := by
      have hsub : ∫ x in c_pt 1..c_pt 101, steadyFiringRate x (1 / 20) ≤
          ∫ x in (-3 / 5 : ℝ)..c_pt 101, steadyFiringRate x (1 / 20) := by
        have hle1 : c_pt 1 ≤ c_pt 101 := by
          dsimp [c_pt, a, step]; push_cast; linarith
        exact intervalIntegral.integral_mono_interval hc1_ge hle1 le_rfl
          (Eventually.of_forall fun x ↦ (steadyFiringRate_pos x hΔ).le)
          ((continuous_steadyFiringRate (1 / 20)).intervalIntegrable _ _)
      exact hsub.trans_eq (steadyFiringRateAntideriv_sub_bound (-3 / 5) (c_pt 101) hΔ)
    have hnum_ub : (9 / 5 : ℝ) * (s / 20) * (∑ m : Fin 100, steadyFiringRate (x_node m) (1 / 20)) <
        9 * s ^ 2 := by
      have hG0 := steadyFiringRateAntideriv_neg_three_fifths
      have hG1 := steadyFiringRateAntideriv_upper (c_pt 101)
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      have hpi_sq : 88 < 9 * Real.pi ^ 2 := by nlinarith
      rcases le_or_gt (c_pt 101) 0 with hc101_le0 | hc101_pos
      · have hmax0 : max (c_pt 101) 0 = 0 := max_eq_right hc101_le0
        rw [hmax0] at hG1
        have hpow_ub : (0 + 1 / 40 : ℝ) ^ (3 / 2 : ℝ) < 1 / 200 := by
          have h1 : (1 / 40 : ℝ) ^ (3 / 2 : ℝ) = (1 / 40 : ℝ) * Real.sqrt (1 / 40) := by
            rw [Real.sqrt_eq_rpow,
              ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 1 / 40) (by norm_num)]
            norm_num
          have hsqrt : Real.sqrt (1 / 40 : ℝ) < 1 / 6 :=
            Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
          rw [zero_add, h1]; nlinarith
        have hG1_num : (2 / (3 * Real.pi)) * (0 + 1 / 40 : ℝ) ^ (3 / 2 : ℝ) < 1 / 800 := by
          have hpi3 : 3 < Real.pi := Real.pi_gt_three
          have hinv : 2 / (3 * Real.pi) < 2 / 9 := by gcongr; linarith
          calc (2 / (3 * Real.pi)) * (0 + 1 / 40 : ℝ) ^ (3 / 2 : ℝ)
              < (2 / 9) * (1 / 200) := mul_lt_mul'' hinv hpow_ub (by positivity) (by positivity)
            _ < 1 / 800 := by norm_num
        have h9s2 : (1 / 80 + 1 / 800 : ℝ) < 9 * s ^ 2 := by nlinarith
        linarith [hsum_int.trans hint_le]
      · have hmax_eq : max (c_pt 101) 0 = c_pt 101 := max_eq_left hc101_pos.le
        have hcomb := hsum_int.trans hint_le
        rw [hmax_eq, hc101_eq] at hG1
        rw [hc101_eq] at hcomb
        set u : ℝ := -3 / 5 + (959 / 100 : ℝ) * s + 1 / 40
        have hu_pos : 0 < u := by dsimp [u]; linarith [hc101_eq ▸ hc101_pos]
        have hs_eq_u : s = (200 * u + 115) / 1918 := by dsimp [u]; ring
        have hlhs_pos : 0 < 9 * s ^ 2 - 1 / 80 := by nlinarith
        have hsq_gt := polynomial_global_pos_aux hu_pos.le
        rw [← hs_eq_u] at hsq_gt
        have hrhs_lt : ((2 / (3 * Real.pi)) * u ^ (3 / 2 : ℝ)) ^ 2 < (9 * s ^ 2 - 1 / 80) ^ 2 := by
          have hpow2 : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
          have hcoef : (2 / (3 * Real.pi)) ^ 2 < (1 / 22 : ℝ) := by
            have heq : (2 / (3 * Real.pi)) ^ 2 = 4 / (9 * Real.pi ^ 2) := by ring
            rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
          calc ((2 / (3 * Real.pi)) * u ^ (3 / 2 : ℝ)) ^ 2
              = (2 / (3 * Real.pi)) ^ 2 * u ^ 3 := by rw [mul_pow, hpow2]
            _ < (1 / 22 : ℝ) * u ^ 3 := mul_lt_mul_of_pos_right hcoef (pow_pos hu_pos 3)
            _ < (9 * s ^ 2 - 1 / 80) ^ 2 := sub_pos.mp hsq_gt
        have hlin_lt : (2 / (3 * Real.pi)) * u ^ (3 / 2 : ℝ) < 9 * s ^ 2 - 1 / 80 :=
          (sq_lt_sq₀ (by positivity) hlhs_pos.le).mp hrhs_lt
        linarith
    have hscale : (9 / 5 : ℝ) * (s / 20) * (∑ m : Fin 100, steadyFiringRate (x_node m) (1 / 20)) =
        9 * s * sigma90Map s := by
      rw [hfx_eq, ← Finset.mul_sum]; ring
    rw [hscale] at hnum_ub
    have h9s_pos : 0 < 9 * s := by positivity
    exact lt_of_mul_lt_mul_left (by linarith : (9 * s) * sigma90Map s < (9 * s) * s) h9s_pos.le
  have hf_diff : Differentiable ℝ sigma90Map := fun s ↦ by
    unfold sigma90Map synapticSteadyStateMap
    refine DifferentiableAt.fun_sum fun m _ ↦ ?_
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    have hlin : HasDerivAt (fun x : ℝ ↦ -3 / 5 + 5 * midpointDegreeNode 100 90 100 m * x / 100)
        (5 * midpointDegreeNode 100 90 100 m / 100) s := by
      simpa only [mul_one, zero_add] using (hasDerivAt_const s (-3 / 5 : ℝ)).fun_add
        ((hid.const_mul (5 * midpointDegreeNode 100 90 100 m)).div_const 100)
    exact ((hasDerivAt_steadyFiringRate _ hΔ).scomp s hlin).const_mul
      (midpointDegreeWeight 100 m) |>.differentiableAt
  refine ⟨s_star, hs_fix, fun s hs ↦ ?_⟩
  dsimp only at hs
  rcases lt_or_ge s (1 / 50) with hs_lt | hs_ge
  · have hs_nonneg : 0 ≤ s := by rw [← hs]; exact (hf_pos s).le
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases exists_deriv_eq_slope sigma90Map hlt hf_cont.continuousOn
          hf_diff.differentiableOn with ⟨c, hc, hslope⟩
      have hc_mem : c ∈ Icc (0 : ℝ) (1 / 50) :=
        ⟨hs_nonneg.trans hc.1.le, hc.2.le.trans hs_mem.2⟩
      have hderiv_c := hderiv_lt c hc_mem
      have hslope_eq : (sigma90Map s_star - sigma90Map s) / (s_star - s) = 1 := by
        rw [hs_fix, hs, div_self (sub_ne_zero.mpr hlt.ne')]
      linarith
    · rcases exists_deriv_eq_slope sigma90Map hgt hf_cont.continuousOn
          hf_diff.differentiableOn with ⟨c, hc, hslope⟩
      have hc_mem : c ∈ Icc (0 : ℝ) (1 / 50) :=
        ⟨hs_mem.1.trans hc.1.le, hc.2.le.trans hs_lt.le⟩
      have hderiv_c := hderiv_lt c hc_mem
      have hslope_eq : (sigma90Map s - sigma90Map s_star) / (s - s_star) = 1 := by
        rw [hs_fix, hs, div_self (sub_ne_zero.mpr hgt.ne')]
      linarith
  · exfalso
    rcases le_or_gt s (7 / 200) with h1 | h2
    · have := hf_mono h1; linarith
    · rcases le_or_gt s (7 / 125) with h3 | h4
      · have := hf_mono h3; linarith
      · exact (hf_lt_large s h4.le).not_ge hs.ge

end Papers.arxiv_2104_14666
