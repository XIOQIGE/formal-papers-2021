module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Papers.arxiv_2106_00101.Defs

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2106_00101.MeromorphicDiffDiff

/-!
# Homogeneous Meromorphic-Coefficient Examples for Linear Differential-Difference Equations

Complete formalization of Example `4.4` (Cases `1`–`3`) from Section 4 of Bellaama and Belaïdi
(`main.tex`, `arXiv:2106.00101v1`) under standard Lean axioms.

Each case defines the concrete shift vector `c = ![0, iπ, 2iπ]`, the meromorphic coefficient
matrix `A : Fin 3 → Fin 2 → ℂ → ℂ`, and the explicit meromorphic solution
`h(z) = exp(2iz^3) / cos(2iz)`, proves all exact `nevanlinnaOrder`, `lowerOrder`,
`nevanlinnaType`, `lowerType`, `poleConvergenceExponent`, and `nevanlinnaDeficiency` invariants
stated in `main.tex`, and invokes both `theorem_1_2_homogeneous` and `theorem_D_repaired` directly
to certify intended-domain joint non-vacuity and sharpness across all three homogeneous
meromorphic-coefficient regimes.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:

* `example44Shifts`, `example44Shifts_def`, `example44Shifts_apply`,
  `injective_example44Shifts`: concrete shift tuple `![0, iπ, 2iπ]` and its injectivity.
* `example44Sol`, `example44Sol_def`, `example44Sol_apply`: explicit meromorphic solution
  `h(z) = exp(2iz^3) / cos(2iz)`.
* `example44Case1Coeff`, `example44Case1Coeff_def`, `example44Case1Coeff_apply`,
  `example_4_4_case_1`: Case `1` (`max {μ(A_{11}), ρ(A_{ij})} = 1 < μ(A_{20}) = 2`) verified via
  `theorem_1_2_homogeneous` and `theorem_D_repaired`.
* `example44Case2Coeff`, `example44Case2Coeff_def`, `example44Case2Coeff_apply`,
  `example_4_4_case_2`: Case `2` (`μ(A_{20}) = μ(A_{11}) = 2 > ρ(A_{00}) = 0` with
  `τ̲(A_{20}) = 12 > τ̲(A_{11}) = 6`) verified via `theorem_1_2_homogeneous` and
  `theorem_D_repaired`.
* `example44Case3Coeff`, `example44Case3Coeff_def`, `example44Case3Coeff_apply`,
  `example_4_4_case_3`: Case `3` (`μ(A_{20}) = μ(A_{11}) = ρ(A_{00}) = 2` with
  `τ̲(A_{20}) = 13 > τ(A_{00}) + τ̲(A_{11}) = 1 + 7 = 8`) verified via `theorem_1_2_homogeneous`
  and `theorem_D_repaired`.

## Source correspondence

* `main.tex`:
  - Example `4.4`, Eq. `(4.4)`, Case `1` (lines 1597–1623):
    `example44Shifts`, `injective_example44Shifts`, `example44Sol`, `example44Case1Coeff`,
    `example_4_4_case_1`
  - Example `4.4`, Case `2` (lines 1625–1653):
    `example44Case2Coeff`, `example_4_4_case_2`
  - Example `4.4`, Case `3` (lines 1655–1686):
    `example44Case3Coeff`, `example_4_4_case_3`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Complex Filter MeromorphicOn Metric Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1: Internal Trigonometric, Counting, and Exponential Growth Helpers -/

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma not_codiscrete_zero_of_continuousAt {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ContinuousAt f z₀) (hz₀ : f z₀ ≠ 0) : ¬ (f =ᶠ[codiscrete ℂ] 0) := by
  intro hcod
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, f z = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z₀
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    (hf.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  rcases (h1.and h2).exists with ⟨_, hz1, hz2⟩
  exact hz2 hz1

private lemma two_I_mul_mul_I (z : ℂ) : 2 * Complex.I * z * Complex.I = (-2 : ℂ) * z ^ 1 := by
  calc 2 * Complex.I * z * Complex.I
      = 2 * (Complex.I * Complex.I) * z := by ring
    _ = (-2 : ℂ) * z ^ 1 := by rw [Complex.I_mul_I]; ring

private lemma neg_two_I_mul_mul_I (z : ℂ) : -(2 * Complex.I * z) * Complex.I = (2 : ℂ) * z ^ 1 := by
  calc -(2 * Complex.I * z) * Complex.I
      = -2 * (Complex.I * Complex.I) * z := by ring
    _ = (2 : ℂ) * z ^ 1 := by rw [Complex.I_mul_I]; ring

private lemma nevanlinnaOrder_cos_two_I_le :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) ≤ 1 := by
  let e₁ : ℂ → ℂ := fun z ↦ Complex.exp ((-2 : ℂ) * z ^ 1)
  let e₂ : ℂ → ℂ := fun z ↦ Complex.exp ((2 : ℂ) * z ^ 1)
  have he₁_m : Meromorphic e₁ := meromorphic_of_differentiable (by dsimp [e₁]; fun_prop)
  have he₂_m : Meromorphic e₂ := meromorphic_of_differentiable (by dsimp [e₂]; fun_prop)
  have he₁_o : nevanlinnaOrder e₁ = 1 :=
    (nevanlinnaOrder_cexp_mul_pow (a := (-2 : ℂ)) (by norm_num) le_rfl).trans (by norm_num)
  have he₂_o : nevanlinnaOrder e₂ = 1 :=
    (nevanlinnaOrder_cexp_mul_pow (a := (2 : ℂ)) (by norm_num) le_rfl).trans (by norm_num)
  have heq : (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) =
      (e₂ + e₁) / fun _ ↦ (2 : ℂ) := by
    ext z
    dsimp [e₁, e₂]
    rw [Complex.cos, two_I_mul_mul_I, neg_two_I_mul_mul_I, add_comm]
  rw [heq]
  refine (nevanlinnaOrder_div_le (he₂_m.add he₁_m) (Meromorphic.const 2)).trans ?_
  rw [nevanlinnaOrder_const]
  exact max_le ((nevanlinnaOrder_add_le he₂_m he₁_m).trans (by simp [he₁_o, he₂_o])) zero_le_one

private lemma nevanlinnaOrder_sin_two_I_le :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) ≤ 1 := by
  let e₁ : ℂ → ℂ := fun z ↦ Complex.exp ((-2 : ℂ) * z ^ 1)
  let e₂ : ℂ → ℂ := fun z ↦ Complex.exp ((2 : ℂ) * z ^ 1)
  have he₁_m : Meromorphic e₁ := meromorphic_of_differentiable (by dsimp [e₁]; fun_prop)
  have he₂_m : Meromorphic e₂ := meromorphic_of_differentiable (by dsimp [e₂]; fun_prop)
  have he₁_o : nevanlinnaOrder e₁ = 1 :=
    (nevanlinnaOrder_cexp_mul_pow (a := (-2 : ℂ)) (by norm_num) le_rfl).trans (by norm_num)
  have he₂_o : nevanlinnaOrder e₂ = 1 :=
    (nevanlinnaOrder_cexp_mul_pow (a := (2 : ℂ)) (by norm_num) le_rfl).trans (by norm_num)
  have heq : (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) =
      ((e₂ - e₁) * fun _ ↦ Complex.I) / fun _ ↦ (2 : ℂ) := by
    ext z
    dsimp [e₁, e₂]
    rw [Complex.sin, neg_two_I_mul_mul_I, two_I_mul_mul_I]
  rw [heq]
  refine (nevanlinnaOrder_div_le ((he₂_m.sub he₁_m).mul (Meromorphic.const Complex.I))
    (Meromorphic.const 2)).trans ?_
  rw [nevanlinnaOrder_const]
  refine max_le ((nevanlinnaOrder_mul_le (he₂_m.sub he₁_m) (Meromorphic.const Complex.I)).trans ?_)
    zero_le_one
  rw [nevanlinnaOrder_const]
  exact max_le ((nevanlinnaOrder_sub_le he₂_m he₁_m).trans (by simp [he₁_o, he₂_o])) zero_le_one

private noncomputable def cosZeroSeq (k : ℕ) : ℂ :=
  -Complex.I * (((k : ℂ) + 1 / 2) * Real.pi) / 2

private lemma two_I_mul_cosZeroSeq (k : ℕ) :
    2 * Complex.I * cosZeroSeq k = (k : ℂ) * Real.pi + Real.pi / 2 := by
  dsimp [cosZeroSeq]
  calc 2 * Complex.I * (-Complex.I * (((k : ℂ) + 1 / 2) * Real.pi) / 2)
      = -(Complex.I * Complex.I) * (((k : ℂ) + 1 / 2) * Real.pi) := by ring
    _ = (k : ℂ) * Real.pi + Real.pi / 2 := by rw [Complex.I_mul_I]; ring

private lemma injective_cosZeroSeq : Function.Injective cosZeroSeq := by
  intro j k hjk
  have h1 : 2 * Complex.I * cosZeroSeq j = 2 * Complex.I * cosZeroSeq k :=
    congr_arg (fun z : ℂ ↦ 2 * Complex.I * z) hjk
  rw [two_I_mul_cosZeroSeq, two_I_mul_cosZeroSeq, add_left_inj] at h1
  have h2 : (j : ℂ) = (k : ℂ) := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h1
  exact Nat.cast_injective h2

private lemma norm_cosZeroSeq_le (k : ℕ) : ‖cosZeroSeq k‖ ≤ ((k : ℝ) + 1) * 2 := by
  have heq : cosZeroSeq k = -Complex.I * ((((k : ℝ) + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) := by
    dsimp [cosZeroSeq]; push_cast; ring
  rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma cos_two_I_cosZeroSeq (k : ℕ) : Complex.cos (2 * Complex.I * cosZeroSeq k) = 0 := by
  rw [two_I_mul_cosZeroSeq, Complex.cos_add_pi_div_two,
    show (k : ℂ) * Real.pi = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero, neg_zero]

private lemma sin_two_I_cosZeroSeq_ne_zero (k : ℕ) :
    Complex.sin (2 * Complex.I * cosZeroSeq k) ≠ 0 := by
  rw [two_I_mul_cosZeroSeq, Complex.sin_add_pi_div_two,
    show (k : ℂ) * Real.pi = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero k (by norm_num))

private lemma one_le_poleMultiplicity_div_cos {N : ℂ → ℂ} (hN : Differentiable ℂ N) (k : ℕ)
    (hNk : N (cosZeroSeq k) ≠ 0) :
    1 ≤ poleMultiplicity (fun z ↦ N z / Complex.cos (2 * Complex.I * z)) (cosZeroSeq k) := by
  let D : ℂ → ℂ := fun z ↦ Complex.cos (2 * Complex.I * z)
  have hD_diff : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hD_mero : Meromorphic D := meromorphic_of_differentiable hD_diff
  have hN_mero : Meromorphic N := meromorphic_of_differentiable hN
  have hD_ntop : meromorphicOrderAt D (cosZeroSeq k) ≠ ⊤ := by
    intro htop
    have hcod := hD_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
      ⟨cosZeroSeq k, htop⟩
    exact not_codiscrete_zero_of_continuousAt hD_diff.continuous.continuousAt
      (z₀ := 0) (by simp [D]) hcod
  have hN_an : AnalyticAt ℂ N (cosZeroSeq k) := hN.analyticAt _
  have hD_an : AnalyticAt ℂ D (cosZeroSeq k) := hD_diff.analyticAt _
  have hN_ord : meromorphicOrderAt N (cosZeroSeq k) = 0 :=
    hN_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hNk
  have hD_ne0 : meromorphicOrderAt D (cosZeroSeq k) ≠ 0 := by
    rw [ne_eq, hD_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff, not_not]
    exact cos_two_I_cosZeroSeq k
  have hD_nn : 0 ≤ meromorphicOrderAt D (cosZeroSeq k) := hD_an.meromorphicOrderAt_nonneg
  lift meromorphicOrderAt D (cosZeroSeq k) to ℤ using hD_ntop with m hm
  have hm_pos : 1 ≤ m := by
    have h0 : (0 : ℤ) ≤ m := by exact_mod_cast hD_nn
    have hne : m ≠ 0 := by exact_mod_cast hD_ne0
    omega
  have hq_ord : meromorphicOrderAt (N / D) (cosZeroSeq k) = (-m : ℤ) := by
    rw [meromorphicOrderAt_div (hN_mero _) (hD_mero _), hN_ord, ← hm, zero_sub]; rfl
  have hdiv : divisor (N / D) univ (cosZeroSeq k) = -m := by
    rw [divisor_apply (hN_mero.div hD_mero).meromorphicOn (mem_univ _), hq_ord]; rfl
  change 1 ≤ poleMultiplicity (N / D) (cosZeroSeq k)
  rw [poleMultiplicity_def, hdiv]
  omega

private lemma one_le_lowerOrder_of_cosZeroSeq_poles {g : ℂ → ℂ}
    (hpole : ∀ k : ℕ, 1 ≤ poleMultiplicity g (cosZeroSeq k)) :
    1 ≤ lowerOrder g := by
  classical
  have hcnt : ∀ {r : ℝ}, 8 ≤ r → Real.log 2 / 8 * r ≤ characteristic g ⊤ r := by
    intro r hr8
    set M := ⌊r / 4⌋₊
    let S : Finset ℂ := (Finset.range M).image cosZeroSeq
    have hS_sub : ∀ z ∈ S, z ∈ closedBall (0 : ℂ) (r / 2) ∧ 1 ≤ (poleMultiplicity g z : ℝ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk_mem, rfl⟩
      have hk_lt : k < M := Finset.mem_range.mp hk_mem
      have hk_le : (k : ℝ) + 1 ≤ r / 4 := by
        have h1 : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt hk_lt
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h1
        have h3 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
        exact h3.trans (Nat.floor_le (by linarith))
      refine ⟨mem_closedBall_zero_iff.mpr ((norm_cosZeroSeq_le k).trans (by linarith)), ?_⟩
      exact_mod_cast hpole k
    have hfin_poles : {z : ℂ | z ∈ closedBall (0 : ℂ) (r / 2) ∧ 0 < poleMultiplicity g z}.Finite :=
      (Function.locallyFinsuppWithin.finiteSupport ((divisor g univ).toClosedBall (r / 2))
        (isCompact_closedBall (0 : ℂ) |r / 2|)).subset fun z hz ↦ by
          have hzr : z ∈ closedBall (0 : ℂ) |r / 2| :=
            closedBall_subset_closedBall (le_abs_self _) hz.1
          rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
          intro h0
          have hpm : poleMultiplicity g z = 0 := by simp [poleMultiplicity_def, h0]
          linarith [hz.2]
    let t : Finset ℂ := S ∪ hfin_poles.toFinset
    have hsum_le : (M : ℝ) ≤ unintegratedCounting g (r / 2) := by
      have hcard : ∑ z ∈ S, (1 : ℝ) = (M : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_image_of_injective _ injective_cosZeroSeq, Finset.card_range]
      have hfinsum : unintegratedCounting g (r / 2) =
          ∑ z ∈ t, (poleMultiplicity g z : ℝ) := by
        rw [unintegratedCounting_def]
        refine finsum_mem_eq_sum_of_subset (fun z ↦ (poleMultiplicity g z : ℝ))
          (t := t) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
        · refine Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_poles.mem_toFinset.mpr
            ⟨hz.1, Nat.pos_of_ne_zero ?_⟩))
          exact_mod_cast Function.mem_support.mp hz.2
        · rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hS | hP
          · exact (hS_sub z hS).1
          · exact (hfin_poles.mem_toFinset.mp hP).1
      rw [← hcard, hfinsum]
      exact (Finset.sum_le_sum fun z hz ↦ (hS_sub z hz).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Nat.cast_nonneg _)
    have hM_ge : r / 8 ≤ (M : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (r / 4)
      linarith
    have hlog_le := unintegratedCounting_mul_log_div_le_logCounting_sub g
      (r := r / 2) (R := r) (by linarith) (by linarith)
    have hdiv2 : r / (r / 2) = 2 := by field_simp [(by linarith : r ≠ 0)]
    rw [hdiv2] at hlog_le
    have hN_half : 0 ≤ logCounting g ⊤ (r / 2) :=
      logCounting_nonneg (f := g) (e := ⊤) (by linarith)
    have hm_nn : 0 ≤ proximity g ⊤ r := proximity_nonneg r
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log 2 / 8 * r ≤ unintegratedCounting g (r / 2) * Real.log 2 := by
      nlinarith
    change Real.log 2 / 8 * r ≤ proximity g ⊤ r + logCounting g ⊤ r
    linarith
  let c₀ : ℝ := Real.log 2 / 8
  have hc₀ : 0 < c₀ := div_pos (Real.log_pos one_lt_two) (by norm_num)
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((Real.log c₀ + Real.log r) / Real.log r))
      atTop (𝓝 1) := by
    have hreal : Tendsto (fun r : ℝ ↦ Real.log c₀ / Real.log r + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hcongr : (fun r : ℝ ↦ (Real.log c₀ + Real.log r) / Real.log r) =ᶠ[atTop]
        fun r : ℝ ↦ Real.log c₀ / Real.log r + 1 :=
      (eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦ by
        dsimp only; rw [add_div, div_self (Real.log_pos hr1).ne']
    have hcomp : Tendsto (ENNReal.ofReal ∘ fun r : ℝ ↦ (Real.log c₀ + Real.log r) / Real.log r)
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp (hreal.congr' hcongr.symm)
    simpa [Function.comp_def] using hcomp
  rw [lowerOrder_def, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (max 8 (1 / c₀ + 1))] with r hr
  have hr8 : 8 ≤ r := (le_max_left _ _).trans hr
  have hr_c : 1 / c₀ + 1 ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 < r := by linarith [div_nonneg zero_le_one hc₀.le]
  have hc₀r : 1 ≤ c₀ * r := by
    have hmul := mul_le_mul_of_nonneg_left hr_c hc₀.le
    rw [mul_add, mul_one_div_cancel hc₀.ne', mul_one] at hmul
    linarith
  have hT := hcnt hr8
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_pos hr1).le)
  rw [Real.posLog_apply, max_eq_right (Real.log_nonneg (hc₀r.trans hT)),
    ← Real.log_mul hc₀.ne' (zero_lt_one.trans hr1).ne']
  exact Real.log_le_log (by positivity) hT

private lemma inv_cos_two_I_growth :
    lowerOrder (fun z : ℂ ↦ (Complex.cos (2 * Complex.I * z))⁻¹) = 1 ∧
      nevanlinnaOrder (fun z : ℂ ↦ (Complex.cos (2 * Complex.I * z))⁻¹) = 1 := by
  let g : ℂ → ℂ := fun z ↦ (Complex.cos (2 * Complex.I * z))⁻¹
  have hc_m : Meromorphic (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) :=
    meromorphic_of_differentiable (by fun_prop)
  have hhi : nevanlinnaOrder g ≤ 1 := by
    rw [show g = (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z))⁻¹ from rfl,
      nevanlinnaOrder_inv hc_m]
    exact nevanlinnaOrder_cos_two_I_le
  have hlo : 1 ≤ lowerOrder g := by
    have heq : g = fun z ↦ (1 : ℂ) / Complex.cos (2 * Complex.I * z) := by
      ext z; simp [g, one_div]
    rw [heq]
    exact one_le_lowerOrder_of_cosZeroSeq_poles fun k ↦
      one_le_poleMultiplicity_div_cos (differentiable_const 1) k one_ne_zero
  exact ⟨le_antisymm ((lowerOrder_le_nevanlinnaOrder g).trans hhi) hlo,
    le_antisymm hhi (hlo.trans (lowerOrder_le_nevanlinnaOrder g))⟩

private lemma tan_two_I_growth :
    lowerOrder (fun z : ℂ ↦ Complex.tan (2 * Complex.I * z)) = 1 ∧
      nevanlinnaOrder (fun z : ℂ ↦ Complex.tan (2 * Complex.I * z)) = 1 := by
  let g : ℂ → ℂ := fun z ↦ Complex.tan (2 * Complex.I * z)
  have heq : g = (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) /
      fun z : ℂ ↦ Complex.cos (2 * Complex.I * z) := by
    ext z; exact Complex.tan_eq_sin_div_cos (2 * Complex.I * z)
  have hs_d : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) := by fun_prop
  have hc_m : Meromorphic (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) :=
    meromorphic_of_differentiable (by fun_prop)
  have hhi : nevanlinnaOrder g ≤ 1 := by
    rw [heq]
    exact (nevanlinnaOrder_div_le (meromorphic_of_differentiable hs_d) hc_m).trans
      (max_le nevanlinnaOrder_sin_two_I_le nevanlinnaOrder_cos_two_I_le)
  have hlo : 1 ≤ lowerOrder g := by
    rw [heq]
    exact one_le_lowerOrder_of_cosZeroSeq_poles fun k ↦
      one_le_poleMultiplicity_div_cos hs_d k (sin_two_I_cosZeroSeq_ne_zero k)
  exact ⟨le_antisymm ((lowerOrder_le_nevanlinnaOrder g).trans hhi) hlo,
    le_antisymm hhi (hlo.trans (lowerOrder_le_nevanlinnaOrder g))⟩

private noncomputable def baseA11 (z : ℂ) : ℂ :=
  Complex.cos (2 * Complex.I * z) /
    (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
      2 * Complex.I * Complex.sin (2 * Complex.I * z))

private lemma meromorphic_baseA11 : Meromorphic baseA11 := by
  have hn : Differentiable ℂ (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) := by fun_prop
  have hd : Differentiable ℂ (fun z : ℂ ↦
      6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
        2 * Complex.I * Complex.sin (2 * Complex.I * z)) := by fun_prop
  exact (meromorphic_of_differentiable hn).div (meromorphic_of_differentiable hd)

private lemma baseA11_denom_zero_ne_zero :
    6 * Complex.I * ((0 : ℂ) + Complex.I * Real.pi) ^ 2 *
      Complex.cos (2 * Complex.I * (0 : ℂ)) +
      2 * Complex.I * Complex.sin (2 * Complex.I * (0 : ℂ)) ≠ 0 := by
  have hrew : 6 * Complex.I * ((0 : ℂ) + Complex.I * Real.pi) ^ 2 *
      Complex.cos (2 * Complex.I * (0 : ℂ)) +
      2 * Complex.I * Complex.sin (2 * Complex.I * (0 : ℂ)) =
      -6 * Complex.I * (Real.pi : ℂ) ^ 2 := by
    simp only [zero_add, mul_zero, Complex.cos_zero, Complex.sin_zero, mul_one, add_zero]
    calc 6 * Complex.I * (Complex.I * Real.pi) ^ 2
        = 6 * Complex.I * (Complex.I ^ 2 * (Real.pi : ℂ) ^ 2) := by ring
      _ = -6 * Complex.I * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hrew]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

private lemma not_codiscrete_zero_baseA11 : ¬ (baseA11 =ᶠ[codiscrete ℂ] 0) := by
  have hd0 := baseA11_denom_zero_ne_zero
  have hcont : ContinuousAt baseA11 0 :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) 0).div
      (by fun_prop) hd0
  exact not_codiscrete_zero_of_continuousAt hcont
    (div_ne_zero (by simp) hd0)

private lemma baseA11_growth : lowerOrder baseA11 = 1 ∧ nevanlinnaOrder baseA11 = 1 := by
  let t : ℂ → ℂ := fun z ↦ Complex.tan (2 * Complex.I * z)
  let u : ℂ → ℂ := t * fun _ ↦ 2 * Complex.I
  let p : ℂ → ℂ := fun z ↦ 6 * Complex.I * (z + Complex.I * Real.pi) ^ 2
  have hs_d : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) := by fun_prop
  have hcos_d : Differentiable ℂ (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) := by fun_prop
  have ht_eq : t = (fun z : ℂ ↦ Complex.sin (2 * Complex.I * z)) /
      fun z : ℂ ↦ Complex.cos (2 * Complex.I * z) := by
    ext z; exact Complex.tan_eq_sin_div_cos (2 * Complex.I * z)
  have ht_m : Meromorphic t :=
    ht_eq ▸ (meromorphic_of_differentiable hs_d).div (meromorphic_of_differentiable hcos_d)
  have hc_d : Differentiable ℂ (fun _ : ℂ ↦ 2 * Complex.I) := differentiable_const _
  have hc_m : Meromorphic (fun _ : ℂ ↦ 2 * Complex.I) := meromorphic_of_differentiable hc_d
  have hc_ne : ¬ ((fun _ : ℂ ↦ 2 * Complex.I) =ᶠ[codiscrete ℂ] 0) :=
    not_codiscrete_zero_of_continuousAt (z₀ := 0) continuousAt_const
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have ht_g := tan_two_I_growth
  have ht_lo : lowerOrder t = 1 := ht_g.1
  have ht_no : nevanlinnaOrder t = 1 := ht_g.2
  have hu_lo : lowerOrder u = 1 := by
    rw [lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt ht_m hc_m
      (by simp [nevanlinnaOrder_const, ht_lo]) hc_ne, ht_lo]
  have hu_no : nevanlinnaOrder u = 1 := by
    rw [nevanlinnaOrder_mul_eq_left_of_lt ht_m hc_m
      (by simp [nevanlinnaOrder_const, ht_no]) hc_ne, ht_no]
  have hp_m : Meromorphic p := meromorphic_of_differentiable (by dsimp [p]; fun_prop)
  have hp_no : nevanlinnaOrder p = 0 := by
    let P : Polynomial ℂ := Polynomial.C (6 * Complex.I) *
      (Polynomial.X + Polynomial.C (Complex.I * Real.pi)) ^ 2
    have heq : P.eval = p := by ext z; simp [P, p]
    rw [← heq]
    exact nevanlinnaOrder_polynomial_eval P
  have hu_m : Meromorphic u := ht_m.mul hc_m
  have hup_lo : lowerOrder (u + p) = 1 := by
    rw [lowerOrder_add_eq_left_of_nevanlinnaOrder_lt hu_m hp_m (by simp [hp_no, hu_lo]), hu_lo]
  have hup_no : nevanlinnaOrder (u + p) = 1 := by
    rw [nevanlinnaOrder_add_eq_left_of_lt hu_m hp_m (by simp [hp_no, hu_no]), hu_no]
  have hcos_cod : ∀ᶠ z in codiscrete ℂ, Complex.cos (2 * Complex.I * z) ≠ 0 :=
    eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero
      (meromorphic_of_differentiable hcos_d)
      (not_codiscrete_zero_of_continuousAt hcos_d.continuous.continuousAt (z₀ := 0) (by simp))
  have hcod_eq : baseA11 =ᶠ[codiscrete ℂ] (u + p)⁻¹ := by
    filter_upwards [hcos_cod] with z hz
    dsimp [baseA11, u, t, p]
    rw [Complex.tan_eq_sin_div_cos]
    have hden : 6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
        2 * Complex.I * Complex.sin (2 * Complex.I * z) =
        (Complex.sin (2 * Complex.I * z) / Complex.cos (2 * Complex.I * z) * (2 * Complex.I) +
          6 * Complex.I * (z + Complex.I * Real.pi) ^ 2) *
            Complex.cos (2 * Complex.I * z) := by
      rw [add_mul, mul_right_comm _ (2 * Complex.I), div_mul_cancel₀ _ hz, add_comm]
      ring
    rw [hden, ← one_mul (Complex.cos (2 * Complex.I * z)),
      ← mul_assoc (Complex.sin _ / _ * _ + _), one_mul]
    simpa [one_div] using mul_div_mul_right (1 : ℂ)
      (Complex.sin (2 * Complex.I * z) / Complex.cos (2 * Complex.I * z) * (2 * Complex.I) +
        6 * Complex.I * (z + Complex.I * Real.pi) ^ 2) hz
  rw [lowerOrder_congr_codiscrete hcod_eq, nevanlinnaOrder_congr_codiscrete hcod_eq,
    lowerOrder_inv (hu_m.add hp_m), nevanlinnaOrder_inv (hu_m.add hp_m)]
  exact ⟨hup_lo, hup_no⟩

private lemma cexp_quad_mul_growth {a : ℝ} (ha : 0 < a) (b d : ℂ) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    {B : ℂ → ℂ} (hB : Meromorphic B) (hB0 : ¬ (B =ᶠ[codiscrete ℂ] 0))
    (hB_ord : nevanlinnaOrder B ≤ 1) :
    let F : ℂ → ℂ := fun z ↦ c₀ * Complex.exp ((a : ℂ) * z ^ 2 + b * z + d) * B z
    Meromorphic F ∧
      nevanlinnaOrder F = 2 ∧
      lowerOrder F = 2 ∧
      nevanlinnaType F = ENNReal.ofReal (a / Real.pi) ∧
      lowerType F = ENNReal.ofReal (a / Real.pi) := by
  intro F
  let f₀ : ℂ → ℂ := fun z ↦ Complex.exp ((a : ℂ) * z ^ 2)
  let e_lin : ℂ → ℂ := fun z ↦ c₀ * Complex.exp (b * z + d)
  let g : ℂ → ℂ := e_lin * B
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_norm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hf₀_m : Meromorphic f₀ := meromorphic_of_differentiable (by dsimp [f₀]; fun_prop)
  have he_m : Meromorphic e_lin := meromorphic_of_differentiable (by dsimp [e_lin]; fun_prop)
  have hg_m : Meromorphic g := he_m.mul hB
  have hf₀_no : nevanlinnaOrder f₀ = 2 :=
    (nevanlinnaOrder_cexp_mul_pow ha_ne (by omega : 1 ≤ 2)).trans (by norm_num)
  have hf₀_lo : lowerOrder f₀ = 2 :=
    (lowerOrder_cexp_mul_pow ha_ne (by omega : 1 ≤ 2)).trans (by norm_num)
  have hf₀_nt : nevanlinnaType f₀ = ENNReal.ofReal (a / Real.pi) := by
    rw [nevanlinnaType_cexp_mul_pow ha_ne (by omega : 1 ≤ 2), ha_norm]
  have hf₀_lt : lowerType f₀ = ENNReal.ofReal (a / Real.pi) := by
    rw [lowerType_cexp_mul_pow ha_ne (by omega : 1 ≤ 2), ha_norm]
  have he_ord : nevanlinnaOrder e_lin ≤ 1 := by
    have heq : e_lin = (fun _ : ℂ ↦ c₀ * Complex.exp d) * fun z ↦ Complex.exp (b * z ^ 1) := by
      ext z; dsimp [e_lin]; rw [pow_one, Complex.exp_add]; ring
    rw [heq]
    refine (nevanlinnaOrder_mul_le (Meromorphic.const _)
      (meromorphic_of_differentiable (by fun_prop))).trans ?_
    rw [nevanlinnaOrder_const]
    refine max_le zero_le_one ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp [nevanlinnaOrder_const]
    · exact (nevanlinnaOrder_cexp_mul_pow hb le_rfl).trans_le (by norm_num)
  have hg_ord : nevanlinnaOrder g ≤ 1 :=
    (nevanlinnaOrder_mul_le he_m hB).trans (max_le he_ord hB_ord)
  have hg_ne : ¬ (g =ᶠ[codiscrete ℂ] 0) := by
    intro hg0
    have hB_nz := eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero hB hB0
    have h0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 ∧ B w ≠ 0 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp (hg0.and hB_nz) 0
    obtain ⟨w, hgw, hBw⟩ := h0.exists
    dsimp [g, e_lin] at hgw
    exact mul_ne_zero (mul_ne_zero hc₀ (Complex.exp_ne_zero _)) hBw hgw
  have hF_eq : F = f₀ * g := by
    ext z; dsimp [F, f₀, g, e_lin]
    rw [show (a : ℂ) * z ^ 2 + b * z + d = (a : ℂ) * z ^ 2 + (b * z + d) by ring,
      Complex.exp_add]
    ring
  have hlt_no : nevanlinnaOrder g < nevanlinnaOrder f₀ :=
    hg_ord.trans_lt (by rw [hf₀_no]; norm_num)
  have hlt_lo : nevanlinnaOrder g < lowerOrder f₀ :=
    hg_ord.trans_lt (by rw [hf₀_lo]; norm_num)
  rw [hF_eq]
  refine ⟨hf₀_m.mul hg_m,
    (nevanlinnaOrder_mul_eq_left_of_lt hf₀_m hg_m hlt_no hg_ne).trans hf₀_no,
    (lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt hf₀_m hg_m hlt_lo hg_ne).trans hf₀_lo,
    (nevanlinnaType_mul_of_nevanlinnaOrder_lt hf₀_m hg_m (by rw [hf₀_no]; norm_num)
      (by rw [hf₀_no]; exact ENNReal.ofNat_lt_top) hlt_no hg_ne).trans hf₀_nt,
    (lowerType_mul_of_nevanlinnaOrder_lt hf₀_m hg_m (by rw [hf₀_lo]; norm_num)
      (by rw [hf₀_lo]; exact ENNReal.ofNat_lt_top) hlt_lo hg_ne).trans hf₀_lt⟩

private lemma poleExp_and_deficiency_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤) :
    poleConvergenceExponent f = 0 ∧ nevanlinnaDeficiency f ⊤ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [poleConvergenceExponent_def]
    have h0 : (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (logCounting f ⊤ r) / Real.log r)) =
        fun _ ↦ 0 := by
      ext r; simp [logCounting_top_of_differentiable hf r]
    rw [h0, limsup_const]
  · refine nevanlinnaDeficiency_top_eq_one_of_differentiable hf ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_rpow_le_characteristic hpos hfin (by norm_num : (0 : ℝ) < 1 / 2)] with r hr hle
    exact (Real.rpow_pos_of_pos hr _).trans_le hle

/-! ### Section 2: Shifts, Explicit Meromorphic Solution, and Shared Operator Evaluation -/

/-- Shift tuple `![0, iπ, 2iπ]` for the homogeneous meromorphic-coefficient differential-difference
family. -/
noncomputable def example44Shifts : Fin 3 → ℂ :=
  ![0, Complex.I * Real.pi, 2 * Complex.I * Real.pi]

/-- Unfolding of `example44Shifts`. -/
theorem example44Shifts_def :
    example44Shifts = ![0, Complex.I * Real.pi, 2 * Complex.I * Real.pi] := by rfl

/-- Pointwise evaluation of `example44Shifts`. -/
@[simp, grind =]
theorem example44Shifts_apply (i : Fin 3) :
    example44Shifts i = (![0, Complex.I * Real.pi, 2 * Complex.I * Real.pi] : Fin 3 → ℂ) i := by
  rfl

/-- The shift tuple `example44Shifts = ![0, iπ, 2iπ]` has pairwise distinct entries. -/
theorem injective_example44Shifts : Function.Injective example44Shifts := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [example44Shifts_apply, Complex.I_ne_zero, Real.pi_ne_zero] at hij ⊢

/-- Explicit meromorphic solution `h(z) = exp(2iz^3) / cos(2iz)`. -/
noncomputable def example44Sol (z : ℂ) : ℂ :=
  Complex.exp (2 * Complex.I * z ^ 3) / Complex.cos (2 * Complex.I * z)

/-- Function-level unfolding of `example44Sol`. -/
theorem example44Sol_def :
    example44Sol = fun z ↦ Complex.exp (2 * Complex.I * z ^ 3) / Complex.cos (2 * Complex.I * z) :=
  by rfl

/-- Pointwise evaluation of `example44Sol`. -/
@[simp, grind =]
theorem example44Sol_apply (z : ℂ) :
    example44Sol z = Complex.exp (2 * Complex.I * z ^ 3) / Complex.cos (2 * Complex.I * z) := by
  rfl

private lemma meromorphic_example44Sol : Meromorphic example44Sol := by
  rw [example44Sol_def]
  exact (meromorphic_of_differentiable (by fun_prop)).div
    (meromorphic_of_differentiable (by fun_prop))

private lemma not_codiscrete_zero_example44Sol : ¬ (example44Sol =ᶠ[codiscrete ℂ] 0) := by
  have hcont : ContinuousAt example44Sol 0 := by
    rw [example44Sol_def]
    exact (by fun_prop : ContinuousAt (fun z : ℂ ↦ Complex.exp (2 * Complex.I * z ^ 3)) 0).div
      (by fun_prop) (by simp)
  exact not_codiscrete_zero_of_continuousAt hcont (by simp)

private lemma nevanlinnaOrder_example44Sol : nevanlinnaOrder example44Sol = 3 := by
  let f₀ : ℂ → ℂ := fun z ↦ Complex.exp ((2 * Complex.I) * z ^ 3)
  let g : ℂ → ℂ := fun z ↦ (Complex.cos (2 * Complex.I * z))⁻¹
  have hf₀_m : Meromorphic f₀ := meromorphic_of_differentiable (by dsimp [f₀]; fun_prop)
  have hg_m : Meromorphic g := (meromorphic_of_differentiable (by fun_prop)).inv
  have hf₀_o : nevanlinnaOrder f₀ = 3 :=
    (nevanlinnaOrder_cexp_mul_pow
      (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by omega : 1 ≤ 3)).trans (by norm_num)
  have hg_ne : ¬ (g =ᶠ[codiscrete ℂ] 0) :=
    not_codiscrete_zero_of_continuousAt
      ((by fun_prop : ContinuousAt (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) 0).inv₀ (by simp))
      (by simp [g])
  have heq : example44Sol = f₀ * g := by ext z; simp [f₀, g, div_eq_mul_inv]
  rw [heq, nevanlinnaOrder_mul_eq_left_of_lt hf₀_m hg_m
    (by rw [inv_cos_two_I_growth.2, hf₀_o]; norm_num) hg_ne, hf₀_o]

private lemma cos_two_I_add_I_pi (w : ℂ) :
    Complex.cos (2 * Complex.I * (w + Complex.I * Real.pi)) = Complex.cos (2 * Complex.I * w) := by
  have hrew : 2 * Complex.I * (w + Complex.I * Real.pi) = 2 * Complex.I * w - 2 * Real.pi := by
    calc 2 * Complex.I * (w + Complex.I * Real.pi)
        = 2 * Complex.I * w + 2 * (Complex.I * Complex.I) * Real.pi := by ring
      _ = 2 * Complex.I * w - 2 * Real.pi := by rw [Complex.I_mul_I]; ring
  rw [hrew, Complex.cos_sub_two_pi]

private lemma deriv_example44Sol {w : ℂ} (hw : Complex.cos (2 * Complex.I * w) ≠ 0) :
    deriv example44Sol w =
      (6 * Complex.I * w ^ 2 * Complex.cos (2 * Complex.I * w) +
        2 * Complex.I * Complex.sin (2 * Complex.I * w)) *
          Complex.exp (2 * Complex.I * w ^ 3) / Complex.cos (2 * Complex.I * w) ^ 2 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (2 * Complex.I * z ^ 3))
      (Complex.exp (2 * Complex.I * w ^ 3) * (2 * Complex.I * (3 * w ^ 2))) w := by
    simpa using ((hasDerivAt_pow 3 w).const_mul (2 * Complex.I)).cexp
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z))
      (-Complex.sin (2 * Complex.I * w) * (2 * Complex.I)) w := by
    simpa using ((hasDerivAt_id' w).const_mul (2 * Complex.I)).ccos
  have hdiv : HasDerivAt example44Sol
      ((Complex.exp (2 * Complex.I * w ^ 3) * (2 * Complex.I * (3 * w ^ 2)) *
          Complex.cos (2 * Complex.I * w) -
        Complex.exp (2 * Complex.I * w ^ 3) *
          (-Complex.sin (2 * Complex.I * w) * (2 * Complex.I))) /
        Complex.cos (2 * Complex.I * w) ^ 2) w :=
    h1.div h2 hw
  rw [hdiv.deriv]
  congr 1
  ring

private lemma isMeroDiffDiffSolution_example44
    {A : Fin 3 → Fin 2 → ℂ → ℂ} {E : ℂ → ℂ}
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (h21 : A 2 1 = 0)
    (h11 : ∀ z, A 1 1 z = E z * baseA11 z)
    (hcomb : ∀ z,
      E z * Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3) +
        A 2 0 z * Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) +
        A 0 0 z = 0) :
    IsMeroDiffDiffSolution 2 1 A example44Shifts 0 example44Sol := by
  rw [isMeroDiffDiffSolution_iff]
  refine ⟨meromorphic_example44Sol, ?_⟩
  have hcos_d : Differentiable ℂ (fun z : ℂ ↦ Complex.cos (2 * Complex.I * z)) := by fun_prop
  let D : ℂ → ℂ := fun z ↦
    6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
      2 * Complex.I * Complex.sin (2 * Complex.I * z)
  have hD_d : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hcos_cod := eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero
    (meromorphic_of_differentiable hcos_d)
    (not_codiscrete_zero_of_continuousAt hcos_d.continuous.continuousAt (z₀ := 0) (by simp))
  have hD_cod := eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero
    (meromorphic_of_differentiable hD_d)
    (not_codiscrete_zero_of_continuousAt hD_d.continuous.continuousAt (z₀ := 0)
      baseA11_denom_zero_ne_zero)
  filter_upwards [hcos_cod, hD_cod] with z hcos_ne hD_ne
  rw [linDiffDiffEval_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, h01, h10, h21]
  have hs0 : example44Shifts 0 = 0 := rfl
  have hs1 : example44Shifts 1 = Complex.I * Real.pi := rfl
  have hs2 : example44Shifts 2 = 2 * Complex.I * Real.pi := rfl
  simp only [Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, Pi.zero_apply,
    zero_mul, add_zero, zero_add, hs0, hs1, hs2]
  have hcos1 : Complex.cos (2 * Complex.I * (z + Complex.I * Real.pi)) =
      Complex.cos (2 * Complex.I * z) := cos_two_I_add_I_pi z
  have hsin1 : Complex.sin (2 * Complex.I * (z + Complex.I * Real.pi)) =
      Complex.sin (2 * Complex.I * z) := by
    have hrew : 2 * Complex.I * (z + Complex.I * Real.pi) = 2 * Complex.I * z - 2 * Real.pi := by
      calc 2 * Complex.I * (z + Complex.I * Real.pi)
          = 2 * Complex.I * z + 2 * (Complex.I * Complex.I) * Real.pi := by ring
        _ = 2 * Complex.I * z - 2 * Real.pi := by rw [Complex.I_mul_I]; ring
    rw [hrew, Complex.sin_sub_two_pi]
  have hcos2 : Complex.cos (2 * Complex.I * (z + 2 * Complex.I * Real.pi)) =
      Complex.cos (2 * Complex.I * z) := by
    rw [show z + 2 * Complex.I * Real.pi = (z + Complex.I * Real.pi) + Complex.I * Real.pi by ring,
      cos_two_I_add_I_pi, cos_two_I_add_I_pi]
  have hcub1 : 2 * Complex.I * (z + Complex.I * Real.pi) ^ 3 =
      2 * Complex.I * z ^ 3 +
        (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    calc 2 * Complex.I * (z + Complex.I * Real.pi) ^ 3
        = 2 * Complex.I * z ^ 3 + 6 * Complex.I ^ 2 * Real.pi * z ^ 2 +
            6 * Complex.I ^ 3 * (Real.pi : ℂ) ^ 2 * z +
            2 * Complex.I ^ 2 * Complex.I ^ 2 * (Real.pi : ℂ) ^ 3 := by ring
      _ = _ := by rw [hI2, hI3]; ring
  have hcub2 : 2 * Complex.I * (z + 2 * Complex.I * Real.pi) ^ 3 =
      2 * Complex.I * z ^ 3 +
        (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    calc 2 * Complex.I * (z + 2 * Complex.I * Real.pi) ^ 3
        = 2 * Complex.I * z ^ 3 + 12 * Complex.I ^ 2 * Real.pi * z ^ 2 +
            24 * Complex.I ^ 3 * (Real.pi : ℂ) ^ 2 * z +
            16 * Complex.I ^ 2 * Complex.I ^ 2 * (Real.pi : ℂ) ^ 3 := by ring
      _ = _ := by rw [hI2, hI3]; ring
  have hder := deriv_example44Sol (w := z + Complex.I * Real.pi) (by rwa [hcos1])
  rw [hcos1, hsin1] at hder
  have hterm1 : A 1 1 z * deriv example44Sol (z + Complex.I * Real.pi) =
      E z * Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
        2 * (Real.pi : ℂ) ^ 3) * example44Sol z := by
    rw [h11 z, hder, hcub1, Complex.exp_add, example44Sol_apply]
    change E z * (Complex.cos (2 * Complex.I * z) / D z) *
      (D z * (Complex.exp (2 * Complex.I * z ^ 3) *
        Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3)) / Complex.cos (2 * Complex.I * z) ^ 2) = _
    field_simp [hcos_ne, hD_ne]
  have hterm2 : example44Sol (z + 2 * Complex.I * Real.pi) =
      Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
        16 * (Real.pi : ℂ) ^ 3) * example44Sol z := by
    rw [example44Sol_apply, hcos2, hcub2, Complex.exp_add, example44Sol_apply]
    ring
  rw [hterm1, hterm2]
  linear_combination example44Sol z * hcomb z

/-! ### Section 3: First Homogeneous Meromorphic-Coefficient Regime -/

/-- Coefficient matrix for the first homogeneous meromorphic-coefficient configuration. -/
noncomputable def example44Case1Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun _ ↦ -1, (0 : ℂ → ℂ)],
    ![(0 : ℂ → ℂ), fun z ↦ Complex.cos (2 * Complex.I * z) /
      (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
        2 * Complex.I * Complex.sin (2 * Complex.I * z))],
    ![fun z ↦ Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        16 * (Real.pi : ℂ) ^ 3) -
      Complex.exp (6 * Real.pi * z ^ 2 + 18 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        14 * (Real.pi : ℂ) ^ 3), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example44Case1Coeff`. -/
theorem example44Case1Coeff_def :
    example44Case1Coeff =
      ![![fun _ ↦ -1, (0 : ℂ → ℂ)],
        ![(0 : ℂ → ℂ), fun z ↦ Complex.cos (2 * Complex.I * z) /
          (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
            2 * Complex.I * Complex.sin (2 * Complex.I * z))],
        ![fun z ↦ Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
            16 * (Real.pi : ℂ) ^ 3) -
          Complex.exp (6 * Real.pi * z ^ 2 + 18 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
            14 * (Real.pi : ℂ) ^ 3), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example44Case1Coeff`. -/
@[simp, grind =]
theorem example44Case1Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example44Case1Coeff i j z =
      (![![fun _ ↦ -1, (0 : ℂ → ℂ)],
         ![(0 : ℂ → ℂ), fun z ↦ Complex.cos (2 * Complex.I * z) /
           (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
             2 * Complex.I * Complex.sin (2 * Complex.I * z))],
         ![fun z ↦ Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
             16 * (Real.pi : ℂ) ^ 3) -
           Complex.exp (6 * Real.pi * z ^ 2 + 18 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
             14 * (Real.pi : ℂ) ^ 3), (0 : ℂ → ℂ)]] :
        Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

private lemma example44Case1_20_eq :
    example44Case1Coeff 2 0 = fun z ↦
      Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        16 * (Real.pi : ℂ) ^ 3) -
      Complex.exp (6 * Real.pi * z ^ 2 + 18 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        14 * (Real.pi : ℂ) ^ 3) := by
  ext z; rfl

private lemma example44Case1_11_eq : example44Case1Coeff 1 1 = baseA11 := by
  ext z; rfl

private lemma example44Case1_00_eq : example44Case1Coeff 0 0 = fun _ ↦ (-1 : ℂ) := by
  ext z; rfl

private lemma example44Case1_01_eq : example44Case1Coeff 0 1 = 0 := by ext z; rfl
private lemma example44Case1_10_eq : example44Case1Coeff 1 0 = 0 := by ext z; rfl
private lemma example44Case1_21_eq : example44Case1Coeff 2 1 = 0 := by ext z; rfl

private lemma lowerOrder_example44Case1_A20 : lowerOrder (example44Case1Coeff 2 0) = 2 := by
  let f₁ : ℂ → ℂ := fun z ↦
    1 * Complex.exp (((12 * Real.pi : ℝ) : ℂ) * z ^ 2 +
      24 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-16 * (Real.pi : ℂ) ^ 3)) * 1
  let f₂ : ℂ → ℂ := fun z ↦
    1 * Complex.exp (((6 * Real.pi : ℝ) : ℂ) * z ^ 2 +
      18 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-14 * (Real.pi : ℂ) ^ 3)) * 1
  have h1_m : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := Meromorphic.const 1
  have h1_ne : ¬ ((fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[codiscrete ℂ] 0) :=
    not_codiscrete_zero_of_continuousAt (z₀ := 0) continuousAt_const one_ne_zero
  have h1_o : nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ 1 := by simp [nevanlinnaOrder_const]
  have hf₁ := cexp_quad_mul_growth (a := 12 * Real.pi) (by positivity)
    (24 * (Real.pi : ℂ) ^ 2 * Complex.I) (-16 * (Real.pi : ℂ) ^ 3) one_ne_zero h1_m h1_ne h1_o
  have hf₂ := cexp_quad_mul_growth (a := 6 * Real.pi) (by positivity)
    (18 * (Real.pi : ℂ) ^ 2 * Complex.I) (-14 * (Real.pi : ℂ) ^ 3) one_ne_zero h1_m h1_ne h1_o
  have hA_eq : example44Case1Coeff 2 0 = f₁ - f₂ := by
    rw [example44Case1_20_eq]
    ext z
    dsimp [f₁, f₂]
    simp only [one_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_eq_add_neg]
    congr 1 <;> [skip; congr 1] <;> congr 1 <;> ring
  have hhi : lowerOrder (example44Case1Coeff 2 0) ≤ 2 := by
    refine (lowerOrder_le_nevanlinnaOrder _).trans ?_
    rw [hA_eq]
    exact (nevanlinnaOrder_sub_le hf₁.1 hf₂.1).trans (by rw [hf₁.2.1, hf₂.2.1, max_self])
  have hdiff : Differentiable ℂ (example44Case1Coeff 2 0) := by
    rw [example44Case1_20_eq]; fun_prop
  have hlo : 2 ≤ lowerOrder (example44Case1Coeff 2 0) := by
    let g : ℂ → ℂ := fun z ↦ Complex.exp (((6 * Real.pi : ℝ) : ℂ) * z ^ 2)
    have hg_ord : maxModLowerOrder g = 2 :=
      maxModLowerOrder_cexp_mul_pow
        (Complex.ofReal_ne_zero.mpr (by positivity)) (by omega : 1 ≤ 2)
    rw [← maxModLowerOrder_eq_lowerOrder hdiff, ← hg_ord,
      maxModLowerOrder_def, maxModLowerOrder_def]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    have hdom : ∀ᶠ r : ℝ in atTop, 1 ≤ 6 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3 := by
      have ht : Tendsto (fun r : ℝ ↦ 6 * Real.pi * r ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 ≠ 0)).const_mul_atTop (by positivity)
      filter_upwards [ht.eventually_ge_atTop (1 + 16 * Real.pi ^ 3)] with r hr
      linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ), hdom] with r hr1 hge1
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hmax_g : maxMod g r = Real.exp (6 * Real.pi * r ^ 2) := by
      rw [maxMod_cexp_mul_pow _ (by omega : 1 ≤ 2) hr0, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by simp [Real.norm_of_nonneg hr0]
    have hnorm1 : ‖Complex.exp (12 * Real.pi * (r : ℂ) ^ 2 +
        24 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 16 * (Real.pi : ℂ) ^ 3)‖ =
        Real.exp (12 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3) := by
      rw [Complex.norm_exp]
      have hre : (12 * (Real.pi : ℂ) * (r : ℂ) ^ 2 +
          24 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 16 * (Real.pi : ℂ) ^ 3).re =
          12 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3 := by
        have h : 12 * (Real.pi : ℂ) * (r : ℂ) ^ 2 +
            24 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 16 * (Real.pi : ℂ) ^ 3 =
            ((12 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3 : ℝ) : ℂ) +
              ((24 * Real.pi ^ 2 * r : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [hre]
    have hnorm2 : ‖Complex.exp (6 * Real.pi * (r : ℂ) ^ 2 +
        18 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 14 * (Real.pi : ℂ) ^ 3)‖ =
        Real.exp (6 * Real.pi * r ^ 2 - 14 * Real.pi ^ 3) := by
      rw [Complex.norm_exp]
      have hre : (6 * (Real.pi : ℂ) * (r : ℂ) ^ 2 +
          18 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 14 * (Real.pi : ℂ) ^ 3).re =
          6 * Real.pi * r ^ 2 - 14 * Real.pi ^ 3 := by
        have h : 6 * (Real.pi : ℂ) * (r : ℂ) ^ 2 +
            18 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 14 * (Real.pi : ℂ) ^ 3 =
            ((6 * Real.pi * r ^ 2 - 14 * Real.pi ^ 3 : ℝ) : ℂ) +
              ((18 * Real.pi ^ 2 * r : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [hre]
    have hexp_le : Real.exp (6 * Real.pi * r ^ 2 - 14 * Real.pi ^ 3) +
        Real.exp (6 * Real.pi * r ^ 2) ≤
          Real.exp (12 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3) := by
      have hpi3 : 0 ≤ 14 * Real.pi ^ 3 := by positivity [Real.pi_pos]
      have he1 : Real.exp (-14 * Real.pi ^ 3) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have he2 : (2 : ℝ) ≤ Real.exp (6 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans (Real.exp_le_exp.mpr hge1)
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : Real.exp (-14 * Real.pi ^ 3) + 1 ≤
          Real.exp (6 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3))
        (Real.exp_pos (6 * Real.pi * r ^ 2)).le
      rw [mul_add, ← Real.exp_add, mul_one, ← Real.exp_add] at hmul
      have heqL : Real.exp (6 * Real.pi * r ^ 2 + -14 * Real.pi ^ 3) =
          Real.exp (6 * Real.pi * r ^ 2 - 14 * Real.pi ^ 3) := by congr 1; ring
      have heqR : Real.exp (6 * Real.pi * r ^ 2 + (6 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3)) =
          Real.exp (12 * Real.pi * r ^ 2 - 16 * Real.pi ^ 3) := by congr 1; ring
      rwa [heqL, heqR] at hmul
    have hpt : Real.exp (6 * Real.pi * r ^ 2) ≤ ‖example44Case1Coeff 2 0 (r : ℂ)‖ := by
      have hsub := norm_sub_norm_le
        (Complex.exp (12 * Real.pi * (r : ℂ) ^ 2 +
          24 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 16 * (Real.pi : ℂ) ^ 3))
        (Complex.exp (6 * Real.pi * (r : ℂ) ^ 2 +
          18 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) - 14 * (Real.pi : ℂ) ^ 3))
      rw [example44Case1_20_eq]
      dsimp only
      linarith [hnorm1, hnorm2, hexp_le]
    have hmax_le : maxMod g r ≤ maxMod (example44Case1Coeff 2 0) r := by
      rw [hmax_g]
      exact hpt.trans (norm_le_maxMod_of_mem_sphere hdiff.continuous hmem)
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_nonneg hr1))
    exact Real.posLog_le_posLog (by linarith [Real.posLog_nonneg (x := maxMod g r)])
      (Real.posLog_le_posLog (by linarith [maxMod_nonneg g r]) hmax_le)
  exact le_antisymm hhi hlo

/-- First homogeneous meromorphic-coefficient configuration (`(l, 0) = (2, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 2 0) = 2` strictly dominates `lowerOrder (A 1 1) = 1` and
`nevanlinnaOrder (A i j) = 0`, and `example44Sol` achieves the sharp order lower bound
`lowerOrder (A 2 0) + 1 = 3` certified by both `theorem_1_2_homogeneous` and
`theorem_D_repaired`. -/
theorem example_4_4_case_1 :
    Function.Injective example44Shifts ∧
      IsMeroDiffDiffSolution 2 1 example44Case1Coeff example44Shifts 0 example44Sol ∧
      ¬ (example44Sol =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example44Case1Coeff 2 0) = 2 ∧
      poleConvergenceExponent (example44Case1Coeff 2 0) = 0 ∧
      nevanlinnaDeficiency (example44Case1Coeff 2 0) ⊤ = 1 ∧
      lowerOrder (example44Case1Coeff 1 1) = 1 ∧
      nevanlinnaOrder (example44Case1Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example44Case1Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example44Case1Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example44Case1Coeff 2 1) = 0 ∧
      nevanlinnaOrder example44Sol = 3 ∧
      (∀ g : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example44Case1Coeff example44Shifts 0 g →
          ¬ (g =ᶠ[codiscrete ℂ] 0) →
            lowerOrder (example44Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example44Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol := by
  classical
  have hsol : IsMeroDiffDiffSolution 2 1 example44Case1Coeff example44Shifts 0 example44Sol := by
    refine isMeroDiffDiffSolution_example44 (E := fun _ ↦ 1)
      example44Case1_01_eq example44Case1_10_eq example44Case1_21_eq
      (fun z ↦ by rw [example44Case1_11_eq, one_mul]) fun z ↦ ?_
    rw [example44Case1_20_eq, example44Case1_00_eq]
    dsimp only
    rw [one_mul, sub_mul]
    have hexp1 : Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        16 * (Real.pi : ℂ) ^ 3) *
        Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) = 1 := by
      rw [← Complex.exp_add]
      have h0 : 12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
          16 * (Real.pi : ℂ) ^ 3 +
          (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
            16 * (Real.pi : ℂ) ^ 3) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hexp2 : Complex.exp (6 * Real.pi * z ^ 2 + 18 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        14 * (Real.pi : ℂ) ^ 3) *
        Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) =
        Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp1, hexp2]
    ring
  have hA20 : lowerOrder (example44Case1Coeff 2 0) = 2 := lowerOrder_example44Case1_A20
  have hA20_diff : Differentiable ℂ (example44Case1Coeff 2 0) := by
    rw [example44Case1_20_eq]; fun_prop
  obtain ⟨hA20_pole, hA20_def⟩ := poleExp_and_deficiency_of_differentiable hA20_diff
    (by rw [hA20]; norm_num) (by rw [hA20]; exact ENNReal.ofNat_lt_top)
  have hA11 : lowerOrder (example44Case1Coeff 1 1) = 1 := by
    rw [example44Case1_11_eq]; exact baseA11_growth.1
  have hA00 : nevanlinnaOrder (example44Case1Coeff 0 0) = 0 := by
    rw [example44Case1_00_eq]; exact nevanlinnaOrder_const (-1)
  have hA01 : nevanlinnaOrder (example44Case1Coeff 0 1) = 0 := by
    rw [example44Case1_01_eq]; exact nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example44Case1Coeff 1 0) = 0 := by
    rw [example44Case1_10_eq]; exact nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example44Case1Coeff 2 1) = 0 := by
    rw [example44Case1_21_eq]; exact nevanlinnaOrder_const 0
  have hA_mero : ∀ i j, Meromorphic (example44Case1Coeff i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change Meromorphic (example44Case1Coeff 0 0)
      rw [example44Case1_00_eq]; exact Meromorphic.const (-1)
    · change Meromorphic (example44Case1Coeff 0 1)
      rw [example44Case1_01_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case1Coeff 1 0)
      rw [example44Case1_10_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case1Coeff 1 1)
      rw [example44Case1_11_eq]; exact meromorphic_baseA11
    · exact meromorphic_of_differentiable hA20_diff
    · change Meromorphic (example44Case1Coeff 2 1)
      rw [example44Case1_21_eq]; exact Meromorphic.const 0
  have h1_ij : ∀ i j, (i, j) ≠ (2, 0) → (i, j) ≠ (1, 1) →
      nevanlinnaOrder (example44Case1Coeff i j) ≤ lowerOrder (example44Case1Coeff 2 0) := by
    intro i j h1 h2; fin_cases i <;> fin_cases j <;> simp_all
  have hno_eq : ¬ ∃ i j, (i, j) ≠ (2, 0) ∧ (i, j) ≠ (1, 1) ∧
      nevanlinnaOrder (example44Case1Coeff i j) = lowerOrder (example44Case1Coeff 2 0) := by
    rintro ⟨i, j, h1, h2, h3⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hno_eq_D : ¬ ∃ i j, (i, j) ≠ (1, 1) ∧ (i, j) ≠ (2, 0) ∧
      nevanlinnaOrder (example44Case1Coeff i j) = lowerOrder (example44Case1Coeff 2 0) := by
    rintro ⟨i, j, h1, h2, h3⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hall : ∀ g : ℂ → ℂ,
      IsMeroDiffDiffSolution 2 1 example44Case1Coeff example44Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example44Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder g :=
    fun _ hg hg0 ↦ theorem_1_2_homogeneous (k := 1) (l := 2) (p := 1) hA_mero
      (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20]) h1_ij
      (fun h ↦ by simp [hA20, hA11] at h) (fun hex ↦ absurd hex hno_eq)
      (fun h _ ↦ by simp [hA20, hA11] at h) (by simp [hA20_pole, hA20]) hg hg0
  have hthmD : lowerOrder (example44Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol :=
    theorem_D_repaired (a := 1) (l := 2) (b := 1) hA_mero (by simp [hA20_def])
      (by simp [hA20]) (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20])
      (fun i j hab hl ↦ h1_ij i j hl hab) (fun h ↦ by simp [hA20, hA11] at h)
      (fun hex ↦ absurd hex hno_eq_D) (fun h _ ↦ by simp [hA20, hA11] at h)
      hsol not_codiscrete_zero_example44Sol
  exact ⟨injective_example44Shifts, hsol, not_codiscrete_zero_example44Sol, hA20, hA20_pole,
    hA20_def, hA11, hA00, hA01, hA10, hA21, nevanlinnaOrder_example44Sol, hall, hthmD⟩

/-! ### Section 4: Second Homogeneous Meromorphic-Coefficient Regime -/

/-- Coefficient matrix for the second homogeneous meromorphic-coefficient configuration. -/
noncomputable def example44Case2Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun _ ↦ 1, (0 : ℂ → ℂ)],
    ![(0 : ℂ → ℂ), fun z ↦
      Complex.exp (6 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
      (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
        2 * Complex.I * Complex.sin (2 * Complex.I * z))],
    ![fun z ↦ -2 * Complex.exp (12 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        16 * (Real.pi : ℂ) ^ 3), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example44Case2Coeff`. -/
theorem example44Case2Coeff_def :
    example44Case2Coeff =
      ![![fun _ ↦ 1, (0 : ℂ → ℂ)],
        ![(0 : ℂ → ℂ), fun z ↦
          Complex.exp (6 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
            2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
          (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
            2 * Complex.I * Complex.sin (2 * Complex.I * z))],
        ![fun z ↦ -2 * Complex.exp (12 * Real.pi * z ^ 2 +
            24 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 16 * (Real.pi : ℂ) ^ 3),
          (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example44Case2Coeff`. -/
@[simp, grind =]
theorem example44Case2Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example44Case2Coeff i j z =
      (![![fun _ ↦ 1, (0 : ℂ → ℂ)],
         ![(0 : ℂ → ℂ), fun z ↦
           Complex.exp (6 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
             2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
           (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
             2 * Complex.I * Complex.sin (2 * Complex.I * z))],
         ![fun z ↦ -2 * Complex.exp (12 * Real.pi * z ^ 2 +
             24 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 16 * (Real.pi : ℂ) ^ 3),
           (0 : ℂ → ℂ)]] :
        Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

private lemma example44Case2_20_eq :
    example44Case2Coeff 2 0 = fun z ↦
      (-2 : ℂ) * Complex.exp (((12 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        24 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-16 * (Real.pi : ℂ) ^ 3)) * 1 := by
  ext z; change -2 * Complex.exp _ = _; simp [sub_eq_add_neg]

private lemma example44Case2_11_eq :
    example44Case2Coeff 1 1 = fun z ↦
      (1 : ℂ) * Complex.exp (((6 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        6 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-2 * (Real.pi : ℂ) ^ 3)) * baseA11 z := by
  ext z
  change Complex.exp _ * Complex.cos _ / _ = _
  simp [baseA11, sub_eq_add_neg, mul_div_assoc]

private lemma example44Case2_00_eq : example44Case2Coeff 0 0 = fun _ ↦ (1 : ℂ) := by ext z; rfl
private lemma example44Case2_01_eq : example44Case2Coeff 0 1 = 0 := by ext z; rfl
private lemma example44Case2_10_eq : example44Case2Coeff 1 0 = 0 := by ext z; rfl
private lemma example44Case2_21_eq : example44Case2Coeff 2 1 = 0 := by ext z; rfl

/-- Second homogeneous meromorphic-coefficient configuration (`(l, 0) = (2, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 2 0) = lowerOrder (A 1 1) = 2` with
`lowerType (A 1 1) = 6 < 12 = lowerType (A 2 0)`, verified via both `theorem_1_2_homogeneous` and
`theorem_D_repaired`. -/
theorem example_4_4_case_2 :
    Function.Injective example44Shifts ∧
      IsMeroDiffDiffSolution 2 1 example44Case2Coeff example44Shifts 0 example44Sol ∧
      ¬ (example44Sol =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example44Case2Coeff 2 0) = 2 ∧
      lowerOrder (example44Case2Coeff 1 1) = 2 ∧
      nevanlinnaOrder (example44Case2Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example44Case2Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example44Case2Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example44Case2Coeff 2 1) = 0 ∧
      poleConvergenceExponent (example44Case2Coeff 2 0) = 0 ∧
      nevanlinnaDeficiency (example44Case2Coeff 2 0) ⊤ = 1 ∧
      lowerType (example44Case2Coeff 2 0) = 12 ∧
      lowerType (example44Case2Coeff 1 1) = 6 ∧
      lowerType (example44Case2Coeff 1 1) < lowerType (example44Case2Coeff 2 0) ∧
      nevanlinnaOrder example44Sol = 3 ∧
      (∀ g : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example44Case2Coeff example44Shifts 0 g →
          ¬ (g =ᶠ[codiscrete ℂ] 0) →
            lowerOrder (example44Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example44Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol := by
  classical
  have hsol : IsMeroDiffDiffSolution 2 1 example44Case2Coeff example44Shifts 0 example44Sol := by
    refine isMeroDiffDiffSolution_example44
      (E := fun z ↦ Complex.exp (6 * Real.pi * z ^ 2 +
        6 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 2 * (Real.pi : ℂ) ^ 3))
      example44Case2_01_eq example44Case2_10_eq example44Case2_21_eq
      (fun z ↦ by rw [example44Case2_11_eq]; dsimp only; rw [one_mul]; simp [sub_eq_add_neg])
      fun z ↦ ?_
    rw [example44Case2_20_eq, example44Case2_00_eq]
    dsimp only
    have hexp1 : Complex.exp (6 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        2 * (Real.pi : ℂ) ^ 3) *
        Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3) = 1 := by
      rw [← Complex.exp_add]
      have h0 : 6 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
          2 * (Real.pi : ℂ) ^ 3 +
          (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
            2 * (Real.pi : ℂ) ^ 3) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hexp2 : Complex.exp (((12 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        24 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-16 * (Real.pi : ℂ) ^ 3)) *
        Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) = 1 := by
      rw [← Complex.exp_add]
      have h0 : ((12 * Real.pi : ℝ) : ℂ) * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          (-16 * (Real.pi : ℂ) ^ 3) +
          (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
            16 * (Real.pi : ℂ) ^ 3) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [hexp1, mul_one, mul_assoc (-2 : ℂ), hexp2]
    norm_num
  have h1_m : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := Meromorphic.const 1
  have h1_ne : ¬ ((fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[codiscrete ℂ] 0) :=
    not_codiscrete_zero_of_continuousAt (z₀ := 0) continuousAt_const one_ne_zero
  have h1_o : nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ 1 := by simp [nevanlinnaOrder_const]
  have hA20_g := cexp_quad_mul_growth (a := 12 * Real.pi) (by positivity)
    (24 * (Real.pi : ℂ) ^ 2 * Complex.I) (-16 * (Real.pi : ℂ) ^ 3) (c₀ := -2) (by norm_num)
    h1_m h1_ne h1_o
  have hA20 : lowerOrder (example44Case2Coeff 2 0) = 2 := by
    rw [example44Case2_20_eq]; exact hA20_g.2.2.1
  have hA20_t : lowerType (example44Case2Coeff 2 0) = 12 := by
    rw [example44Case2_20_eq, hA20_g.2.2.2.2, mul_div_cancel_right₀ _ Real.pi_ne_zero]; norm_num
  have hA11_g := cexp_quad_mul_growth (a := 6 * Real.pi) (by positivity)
    (6 * (Real.pi : ℂ) ^ 2 * Complex.I) (-2 * (Real.pi : ℂ) ^ 3) one_ne_zero
    meromorphic_baseA11 not_codiscrete_zero_baseA11 baseA11_growth.2.le
  have hA11 : lowerOrder (example44Case2Coeff 1 1) = 2 := by
    rw [example44Case2_11_eq]; exact hA11_g.2.2.1
  have hA11_t : lowerType (example44Case2Coeff 1 1) = 6 := by
    rw [example44Case2_11_eq, hA11_g.2.2.2.2, mul_div_cancel_right₀ _ Real.pi_ne_zero]; norm_num
  have ht_lt : lowerType (example44Case2Coeff 1 1) < lowerType (example44Case2Coeff 2 0) := by
    rw [hA11_t, hA20_t]; norm_num
  have hA20_diff : Differentiable ℂ (example44Case2Coeff 2 0) := by
    rw [example44Case2_20_eq]; fun_prop
  obtain ⟨hA20_pole, hA20_def⟩ := poleExp_and_deficiency_of_differentiable hA20_diff
    (by rw [hA20]; norm_num) (by rw [hA20]; exact ENNReal.ofNat_lt_top)
  have hA00 : nevanlinnaOrder (example44Case2Coeff 0 0) = 0 := by
    rw [example44Case2_00_eq]; exact nevanlinnaOrder_const 1
  have hA01 : nevanlinnaOrder (example44Case2Coeff 0 1) = 0 := by
    rw [example44Case2_01_eq]; exact nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example44Case2Coeff 1 0) = 0 := by
    rw [example44Case2_10_eq]; exact nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example44Case2Coeff 2 1) = 0 := by
    rw [example44Case2_21_eq]; exact nevanlinnaOrder_const 0
  have hA_mero : ∀ i j, Meromorphic (example44Case2Coeff i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change Meromorphic (example44Case2Coeff 0 0)
      rw [example44Case2_00_eq]; exact Meromorphic.const 1
    · change Meromorphic (example44Case2Coeff 0 1)
      rw [example44Case2_01_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case2Coeff 1 0)
      rw [example44Case2_10_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case2Coeff 1 1)
      rw [example44Case2_11_eq]; exact hA11_g.1
    · exact meromorphic_of_differentiable hA20_diff
    · change Meromorphic (example44Case2Coeff 2 1)
      rw [example44Case2_21_eq]; exact Meromorphic.const 0
  have h1_ij : ∀ i j, (i, j) ≠ (2, 0) → (i, j) ≠ (1, 1) →
      nevanlinnaOrder (example44Case2Coeff i j) ≤ lowerOrder (example44Case2Coeff 2 0) := by
    intro i j h1 h2; fin_cases i <;> fin_cases j <;> simp_all
  have hno_eq : ¬ ∃ i j, (i, j) ≠ (2, 0) ∧ (i, j) ≠ (1, 1) ∧
      nevanlinnaOrder (example44Case2Coeff i j) = lowerOrder (example44Case2Coeff 2 0) := by
    rintro ⟨i, j, h1, h2, h3⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hno_eq_D : ¬ ∃ i j, (i, j) ≠ (1, 1) ∧ (i, j) ≠ (2, 0) ∧
      nevanlinnaOrder (example44Case2Coeff i j) = lowerOrder (example44Case2Coeff 2 0) := by
    rintro ⟨i, j, h1, h2, h3⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hall : ∀ g : ℂ → ℂ,
      IsMeroDiffDiffSolution 2 1 example44Case2Coeff example44Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example44Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder g :=
    fun _ hg hg0 ↦ theorem_1_2_homogeneous (k := 1) (l := 2) (p := 1) hA_mero
      (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20]) h1_ij
      (fun _ ↦ ht_lt) (fun hex ↦ absurd hex hno_eq) (fun _ hex ↦ absurd hex hno_eq)
      (by simp [hA20_pole, hA20]) hg hg0
  have hthmD : lowerOrder (example44Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol :=
    theorem_D_repaired (a := 1) (l := 2) (b := 1) hA_mero (by simp [hA20_def])
      (by simp [hA20]) (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20])
      (fun i j hab hl ↦ h1_ij i j hl hab) (fun _ ↦ by simpa [hA20_def] using ht_lt)
      (fun hex ↦ absurd hex hno_eq_D) (fun _ hex ↦ absurd hex hno_eq_D)
      hsol not_codiscrete_zero_example44Sol
  exact ⟨injective_example44Shifts, hsol, not_codiscrete_zero_example44Sol, hA20, hA11,
    hA00, hA01, hA10, hA21, hA20_pole, hA20_def, hA20_t, hA11_t, ht_lt,
    nevanlinnaOrder_example44Sol, hall, hthmD⟩

/-! ### Section 5: Third Homogeneous Meromorphic-Coefficient Regime -/

/-- Coefficient matrix for the third homogeneous meromorphic-coefficient configuration. -/
noncomputable def example44Case3Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun z ↦ Complex.exp (Real.pi * z ^ 2), (0 : ℂ → ℂ)],
    ![(0 : ℂ → ℂ), fun z ↦
      Complex.exp (7 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
      (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
        2 * Complex.I * Complex.sin (2 * Complex.I * z))],
    ![fun z ↦ -2 * Complex.exp (13 * Real.pi * z ^ 2 + 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        16 * (Real.pi : ℂ) ^ 3), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example44Case3Coeff`. -/
theorem example44Case3Coeff_def :
    example44Case3Coeff =
      ![![fun z ↦ Complex.exp (Real.pi * z ^ 2), (0 : ℂ → ℂ)],
        ![(0 : ℂ → ℂ), fun z ↦
          Complex.exp (7 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
            2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
          (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
            2 * Complex.I * Complex.sin (2 * Complex.I * z))],
        ![fun z ↦ -2 * Complex.exp (13 * Real.pi * z ^ 2 +
            24 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 16 * (Real.pi : ℂ) ^ 3),
          (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example44Case3Coeff`. -/
@[simp, grind =]
theorem example44Case3Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example44Case3Coeff i j z =
      (![![fun z ↦ Complex.exp (Real.pi * z ^ 2), (0 : ℂ → ℂ)],
         ![(0 : ℂ → ℂ), fun z ↦
           Complex.exp (7 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
             2 * (Real.pi : ℂ) ^ 3) * Complex.cos (2 * Complex.I * z) /
           (6 * Complex.I * (z + Complex.I * Real.pi) ^ 2 * Complex.cos (2 * Complex.I * z) +
             2 * Complex.I * Complex.sin (2 * Complex.I * z))],
         ![fun z ↦ -2 * Complex.exp (13 * Real.pi * z ^ 2 +
             24 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 16 * (Real.pi : ℂ) ^ 3),
           (0 : ℂ → ℂ)]] :
        Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

private lemma example44Case3_20_eq :
    example44Case3Coeff 2 0 = fun z ↦
      (-2 : ℂ) * Complex.exp (((13 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        24 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-16 * (Real.pi : ℂ) ^ 3)) * 1 := by
  ext z; change -2 * Complex.exp _ = _; simp [sub_eq_add_neg]

private lemma example44Case3_11_eq :
    example44Case3Coeff 1 1 = fun z ↦
      (1 : ℂ) * Complex.exp (((7 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        6 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-2 * (Real.pi : ℂ) ^ 3)) * baseA11 z := by
  ext z
  change Complex.exp _ * Complex.cos _ / _ = _
  simp [baseA11, sub_eq_add_neg, mul_div_assoc]

private lemma example44Case3_00_eq :
    example44Case3Coeff 0 0 = fun z ↦ Complex.exp ((Real.pi : ℂ) * z ^ 2) := by
  ext z; rfl

private lemma example44Case3_01_eq : example44Case3Coeff 0 1 = 0 := by ext z; rfl
private lemma example44Case3_10_eq : example44Case3Coeff 1 0 = 0 := by ext z; rfl
private lemma example44Case3_21_eq : example44Case3Coeff 2 1 = 0 := by ext z; rfl

/-- Third homogeneous meromorphic-coefficient configuration (`(l, 0) = (2, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 2 0) = lowerOrder (A 1 1) = nevanlinnaOrder (A 0 0) = 2`
with `nevanlinnaType (A 0 0) + lowerType (A 1 1) = 1 + 7 = 8 < 13 = lowerType (A 2 0)`, verified
via both `theorem_1_2_homogeneous` and `theorem_D_repaired`. -/
theorem example_4_4_case_3 :
    Function.Injective example44Shifts ∧
      IsMeroDiffDiffSolution 2 1 example44Case3Coeff example44Shifts 0 example44Sol ∧
      ¬ (example44Sol =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example44Case3Coeff 2 0) = 2 ∧
      lowerOrder (example44Case3Coeff 1 1) = 2 ∧
      nevanlinnaOrder (example44Case3Coeff 0 0) = 2 ∧
      nevanlinnaOrder (example44Case3Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example44Case3Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example44Case3Coeff 2 1) = 0 ∧
      poleConvergenceExponent (example44Case3Coeff 2 0) = 0 ∧
      nevanlinnaDeficiency (example44Case3Coeff 2 0) ⊤ = 1 ∧
      lowerType (example44Case3Coeff 2 0) = 13 ∧
      nevanlinnaType (example44Case3Coeff 0 0) = 1 ∧
      lowerType (example44Case3Coeff 1 1) = 7 ∧
      nevanlinnaType (example44Case3Coeff 0 0) + lowerType (example44Case3Coeff 1 1) = 8 ∧
      nevanlinnaType (example44Case3Coeff 0 0) + lowerType (example44Case3Coeff 1 1) <
        lowerType (example44Case3Coeff 2 0) ∧
      nevanlinnaOrder example44Sol = 3 ∧
      (∀ g : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example44Case3Coeff example44Shifts 0 g →
          ¬ (g =ᶠ[codiscrete ℂ] 0) →
            lowerOrder (example44Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example44Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol := by
  classical
  have hsol : IsMeroDiffDiffSolution 2 1 example44Case3Coeff example44Shifts 0 example44Sol := by
    refine isMeroDiffDiffSolution_example44
      (E := fun z ↦ Complex.exp (7 * Real.pi * z ^ 2 +
        6 * (Real.pi : ℂ) ^ 2 * Complex.I * z - 2 * (Real.pi : ℂ) ^ 3))
      example44Case3_01_eq example44Case3_10_eq example44Case3_21_eq
      (fun z ↦ by rw [example44Case3_11_eq]; dsimp only; rw [one_mul]; simp [sub_eq_add_neg])
      fun z ↦ ?_
    rw [example44Case3_20_eq, example44Case3_00_eq]
    dsimp only
    have hexp1 : Complex.exp (7 * Real.pi * z ^ 2 + 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z -
        2 * (Real.pi : ℂ) ^ 3) *
        Complex.exp (-6 * Real.pi * z ^ 2 - 6 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          2 * (Real.pi : ℂ) ^ 3) = Complex.exp (Real.pi * z ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (((13 * Real.pi : ℝ) : ℂ) * z ^ 2 +
        24 * (Real.pi : ℂ) ^ 2 * Complex.I * z + (-16 * (Real.pi : ℂ) ^ 3)) *
        Complex.exp (-12 * Real.pi * z ^ 2 - 24 * (Real.pi : ℂ) ^ 2 * Complex.I * z +
          16 * (Real.pi : ℂ) ^ 3) = Complex.exp (Real.pi * z ^ 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, mul_one, mul_assoc (-2 : ℂ), hexp2]
    ring
  have h1_m : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := Meromorphic.const 1
  have h1_ne : ¬ ((fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[codiscrete ℂ] 0) :=
    not_codiscrete_zero_of_continuousAt (z₀ := 0) continuousAt_const one_ne_zero
  have h1_o : nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ 1 := by simp [nevanlinnaOrder_const]
  have hA20_g := cexp_quad_mul_growth (a := 13 * Real.pi) (by positivity)
    (24 * (Real.pi : ℂ) ^ 2 * Complex.I) (-16 * (Real.pi : ℂ) ^ 3) (c₀ := -2) (by norm_num)
    h1_m h1_ne h1_o
  have hA20 : lowerOrder (example44Case3Coeff 2 0) = 2 := by
    rw [example44Case3_20_eq]; exact hA20_g.2.2.1
  have hA20_t : lowerType (example44Case3Coeff 2 0) = 13 := by
    rw [example44Case3_20_eq, hA20_g.2.2.2.2, mul_div_cancel_right₀ _ Real.pi_ne_zero]; norm_num
  have hA11_g := cexp_quad_mul_growth (a := 7 * Real.pi) (by positivity)
    (6 * (Real.pi : ℂ) ^ 2 * Complex.I) (-2 * (Real.pi : ℂ) ^ 3) one_ne_zero
    meromorphic_baseA11 not_codiscrete_zero_baseA11 baseA11_growth.2.le
  have hA11 : lowerOrder (example44Case3Coeff 1 1) = 2 := by
    rw [example44Case3_11_eq]; exact hA11_g.2.2.1
  have hA11_t : lowerType (example44Case3Coeff 1 1) = 7 := by
    rw [example44Case3_11_eq, hA11_g.2.2.2.2, mul_div_cancel_right₀ _ Real.pi_ne_zero]; norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA00 : nevanlinnaOrder (example44Case3Coeff 0 0) = 2 := by
    rw [example44Case3_00_eq]
    exact (nevanlinnaOrder_cexp_mul_pow hpi_ne (by omega : 1 ≤ 2)).trans (by norm_num)
  have hA00_t : nevanlinnaType (example44Case3Coeff 0 0) = 1 := by
    rw [example44Case3_00_eq, nevanlinnaType_cexp_mul_pow hpi_ne (by omega : 1 ≤ 2),
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_self Real.pi_ne_zero]
    norm_num
  have hsum_eq : nevanlinnaType (example44Case3Coeff 0 0) +
      lowerType (example44Case3Coeff 1 1) = 8 := by rw [hA00_t, hA11_t]; norm_num
  have hsum_lt : nevanlinnaType (example44Case3Coeff 0 0) +
      lowerType (example44Case3Coeff 1 1) < lowerType (example44Case3Coeff 2 0) := by
    rw [hsum_eq, hA20_t]; norm_num
  have hA20_diff : Differentiable ℂ (example44Case3Coeff 2 0) := by
    rw [example44Case3_20_eq]; fun_prop
  obtain ⟨hA20_pole, hA20_def⟩ := poleExp_and_deficiency_of_differentiable hA20_diff
    (by rw [hA20]; norm_num) (by rw [hA20]; exact ENNReal.ofNat_lt_top)
  have hA01 : nevanlinnaOrder (example44Case3Coeff 0 1) = 0 := by
    rw [example44Case3_01_eq]; exact nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example44Case3Coeff 1 0) = 0 := by
    rw [example44Case3_10_eq]; exact nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example44Case3Coeff 2 1) = 0 := by
    rw [example44Case3_21_eq]; exact nevanlinnaOrder_const 0
  have hA_mero : ∀ i j, Meromorphic (example44Case3Coeff i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change Meromorphic (example44Case3Coeff 0 0)
      rw [example44Case3_00_eq]; exact meromorphic_of_differentiable (by fun_prop)
    · change Meromorphic (example44Case3Coeff 0 1)
      rw [example44Case3_01_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case3Coeff 1 0)
      rw [example44Case3_10_eq]; exact Meromorphic.const 0
    · change Meromorphic (example44Case3Coeff 1 1)
      rw [example44Case3_11_eq]; exact hA11_g.1
    · exact meromorphic_of_differentiable hA20_diff
    · change Meromorphic (example44Case3Coeff 2 1)
      rw [example44Case3_21_eq]; exact Meromorphic.const 0
  have h1_ij : ∀ i j, (i, j) ≠ (2, 0) → (i, j) ≠ (1, 1) →
      nevanlinnaOrder (example44Case3Coeff i j) ≤ lowerOrder (example44Case3Coeff 2 0) := by
    intro i j h1 h2; fin_cases i <;> fin_cases j <;> simp_all
  have hfilt12 : ({q ∈ (Finset.univ : Finset (Fin 3 × Fin 2)) |
      q ≠ (2, 0) ∧ q ≠ (1, 1) ∧
        nevanlinnaOrder (example44Case3Coeff q.1 q.2) =
          lowerOrder (example44Case3Coeff 2 0)}) = {(0, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hA20, hA00, hA01, hA10, hA21]
  have hfiltD : ({q ∈ (Finset.univ : Finset (Fin 3 × Fin 2)) |
      q ≠ (1, 1) ∧ q ≠ (2, 0) ∧
        nevanlinnaOrder (example44Case3Coeff q.1 q.2) =
          lowerOrder (example44Case3Coeff 2 0)}) = {(0, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hA20, hA00, hA01, hA10, hA21]
  have hall : ∀ g : ℂ → ℂ,
      IsMeroDiffDiffSolution 2 1 example44Case3Coeff example44Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example44Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder g :=
    fun _ hg hg0 ↦ theorem_1_2_homogeneous (k := 1) (l := 2) (p := 1) hA_mero
      (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20]) h1_ij
      (fun _ ↦ by rw [hA11_t, hA20_t]; norm_num)
      (fun _ ↦ by rw [hfilt12, Finset.sum_singleton, hA00_t, hA20_t]; norm_num)
      (fun _ _ ↦ by rw [hfilt12, Finset.sum_singleton]; exact hsum_lt)
      (by simp [hA20_pole, hA20]) hg hg0
  have hthmD : lowerOrder (example44Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder example44Sol :=
    theorem_D_repaired (a := 1) (l := 2) (b := 1) hA_mero (by simp [hA20_def])
      (by simp [hA20]) (by rw [hA20]; exact ENNReal.ofNat_lt_top) (by simp [hA11, hA20])
      (fun i j hab hl ↦ h1_ij i j hl hab)
      (fun _ ↦ by rw [hA11_t, hA20_def, hA20_t]; norm_num)
      (fun _ ↦ by rw [hfiltD, Finset.sum_singleton, hA00_t, hA20_def, hA20_t]; norm_num)
      (fun _ _ ↦ by rw [hfiltD, Finset.sum_singleton, hA20_def, one_mul]; exact hsum_lt)
      hsol not_codiscrete_zero_example44Sol
  exact ⟨injective_example44Shifts, hsol, not_codiscrete_zero_example44Sol, hA20, hA11,
    hA00, hA01, hA10, hA21, hA20_pole, hA20_def, hA20_t, hA00_t, hA11_t, hsum_eq, hsum_lt,
    nevanlinnaOrder_example44Sol, hall, hthmD⟩

end Papers.arxiv_2106_00101
