module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Guo, Erik Mårtensson, Paul Stankovski
   Wagner, "On the Sample Complexity of solving LWE using BKW-Style Algorithms",
   arXiv:2102.02126, https://arxiv.org/abs/2102.02126. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02126.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson Summation and Fourier Analysis of the Rounded Gaussian (`arXiv:2102.02126`)

Exact Fourier series, strict cosine bias lower bound, BKW convolution bias multiplicativity, and
high-noise cosine approximation of the log-likelihood ratio for the rounded Gaussian distribution
`Ψ̄_{σ, q}` studied in Qian Guo, Erik Mårtensson, and Paul Stankovski Wagner,
*On the Sample Complexity of solving LWE using BKW-Style Algorithms* (`arXiv:2102.02126`).

## Main definitions

* `Papers.arxiv_2102_02126.roundedGaussianFourierCoeff`: the `r`-th Fourier coefficient
  `(q / (π r)) sin(π r / q) exp(-2 π² σ² r² / q²)` of `q · Pr_{Ψ̄_{σ, q}}`.
* `Papers.arxiv_2102_02126.roundedGaussianCosineRemainder`: higher-harmonic deviation of
  `q · Pr_{Ψ̄_{σ, q}}(e)` from its fundamental cosine `1 + 2 c₁(σ, q) cos(2π e / q)`.

## Main results

* `Papers.arxiv_2102_02126.mul_roundedGaussianProb_eq_tsum_fourier`: exact Poisson summation
  expansion of `q · Pr_{Ψ̄_{σ, q}}(e)`.
* `Papers.arxiv_2102_02126.fftBiasLowerBound_lt_fftCosineBias`: strict lower bound
  `(q / π) sin(π / q) exp(-2 π² σ² / q²) < 𝔼_{e ~ Ψ̄_{σ, q}}[cos(2π e / q)]` for `3 ≤ q`, `σ > 0`.
* `Papers.arxiv_2102_02126.fftCosineBias_iteratedAddPMF_of_symm` &
  `fftBiasLowerBound_pow_le_iteratedAddPMF`: exact `2^t`-power multiplicativity of cosine bias
  under `t` plain BKW steps and its lower bound `((q / π) sin(π / q) exp(-2 π² σ² / q²))^{2^t}`.
* `Papers.arxiv_2102_02126.abs_log_mul_roundedGaussianProb_sub_cos_le` &
  `exists_sigma_abs_normalized_log_sub_cos_le`: quantitative and uniform high-noise cosine
  approximation of `log(q · Pr_{Ψ̄_{σ, q}}(e))` explaining why the FFT and optimal LLR
  distinguishers coincide (Appendix A, `sec:FFTisOptimal`).
-/

public section

namespace Papers.arxiv_2102_02126

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

/-! ### Additive Character Identities on `ZMod q` -/

/-- Real part of `ZMod.stdAddChar` evaluated on any integer lift `z` of `e : ZMod q`. -/
theorem stdAddChar_re_eq_cos_of_intCast {q : ℕ} [NeZero q] (e : ZMod q) (z : ℤ)
    (hz : (z : ZMod q) = e) :
    (ZMod.stdAddChar e).re = Real.cos (2 * Real.pi * (z : ℝ) / (q : ℝ)) := by
  rw [← hz, ZMod.stdAddChar_coe]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * (z : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `ZMod.stdAddChar` evaluated on any integer lift `z` of `e : ZMod q`. -/
theorem stdAddChar_im_eq_sin_of_intCast {q : ℕ} [NeZero q] (e : ZMod q) (z : ℤ)
    (hz : (z : ZMod q) = e) :
    (ZMod.stdAddChar e).im = Real.sin (2 * Real.pi * (z : ℝ) / (q : ℝ)) := by
  rw [← hz, ZMod.stdAddChar_coe]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * (z : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

/-- Real part of `ZMod.stdAddChar e` in terms of the centered representative `e.valMinAbs`. -/
theorem stdAddChar_re_eq_cos {q : ℕ} [NeZero q] (e : ZMod q) :
    (ZMod.stdAddChar e).re = Real.cos (2 * Real.pi * (e.valMinAbs : ℝ) / (q : ℝ)) :=
  stdAddChar_re_eq_cos_of_intCast e e.valMinAbs (ZMod.coe_valMinAbs e)

/-- Real part of `ZMod.stdAddChar e` in terms of `e.val`. -/
theorem stdAddChar_re_eq_cos_val {q : ℕ} [NeZero q] (e : ZMod q) :
    (ZMod.stdAddChar e).re = Real.cos (2 * Real.pi * (e.val : ℝ) / (q : ℝ)) := by
  have h := stdAddChar_re_eq_cos_of_intCast e (e.val : ℤ) (by simp)
  simpa using h

/-- Symmetry of `(ZMod.stdAddChar e).re` under negation. -/
theorem stdAddChar_neg_re {q : ℕ} [NeZero q] (e : ZMod q) :
    (ZMod.stdAddChar (-e)).re = (ZMod.stdAddChar e).re := by
  have h1 := stdAddChar_re_eq_cos_of_intCast (-e) (-e.valMinAbs) (by simp [ZMod.coe_valMinAbs])
  rw [h1, stdAddChar_re_eq_cos]
  have hneg : 2 * Real.pi * ((-e.valMinAbs : ℤ) : ℝ) / (q : ℝ) =
      -(2 * Real.pi * (e.valMinAbs : ℝ) / (q : ℝ)) := by
    push_cast
    ring
  rw [hneg, Real.cos_neg]

/-- Antisymmetry of `(ZMod.stdAddChar e).im` under negation. -/
theorem stdAddChar_neg_im {q : ℕ} [NeZero q] (e : ZMod q) :
    (ZMod.stdAddChar (-e)).im = -(ZMod.stdAddChar e).im := by
  have h1 := stdAddChar_im_eq_sin_of_intCast (-e) (-e.valMinAbs) (by simp [ZMod.coe_valMinAbs])
  have h2 := stdAddChar_im_eq_sin_of_intCast e e.valMinAbs (ZMod.coe_valMinAbs e)
  rw [h1, h2]
  have hneg : 2 * Real.pi * ((-e.valMinAbs : ℤ) : ℝ) / (q : ℝ) =
      -(2 * Real.pi * (e.valMinAbs : ℝ) / (q : ℝ)) := by
    push_cast
    ring
  rw [hneg, Real.sin_neg]

/-- Boundedness `|(ZMod.stdAddChar e).re| ≤ 1`. -/
theorem abs_stdAddChar_re_le_one {q : ℕ} [NeZero q] (e : ZMod q) :
    |(ZMod.stdAddChar e).re| ≤ 1 := by
  rw [stdAddChar_re_eq_cos]
  exact Real.abs_cos_le_one _

/-- Discrete character orthogonality on `ZMod q`: `∑ e, θ_q^{r e} = q` if `r = 0`, else `0`. -/
theorem sum_stdAddChar_mul {q : ℕ} [NeZero q] (r : ZMod q) :
    ∑ e : ZMod q, ZMod.stdAddChar (r * e) = if r = 0 then (q : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    simp [ZMod.card]
  · have hshift : ZMod.stdAddChar r * ∑ e : ZMod q, ZMod.stdAddChar (r * e) =
        ∑ e : ZMod q, ZMod.stdAddChar (r * e) := by
      rw [Finset.mul_sum]
      calc
        ∑ e : ZMod q, ZMod.stdAddChar r * ZMod.stdAddChar (r * e)
            = ∑ e : ZMod q, ZMod.stdAddChar (r * (1 + e)) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← AddChar.map_add_eq_mul]
              congr 1
              ring
        _ = ∑ e : ZMod q, ZMod.stdAddChar (r * e) := by
              refine Finset.sum_bij (fun e _ => 1 + e) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => add_left_cancel h)
                (fun e _ => ⟨e - 1, Finset.mem_univ _, by ring⟩)
                (fun _ _ => rfl)
    have hne : ZMod.stdAddChar r ≠ 1 := by
      intro h1
      apply hr
      have h0 : ZMod.stdAddChar (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _
      exact ZMod.injective_stdAddChar (h1.trans h0.symm)
    have hmul : (ZMod.stdAddChar r - 1) * ∑ e : ZMod q, ZMod.stdAddChar (r * e) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-! ### Private `tsum` Splitting and Summability Helpers -/

/-- Bijection splitting `ℤ` into `0`, positive integers `n + 1`, and negative integers
`-(n + 1)`. -/
private def intSplitEquiv : Unit ⊕ (ℕ × Bool) ≃ ℤ where
  toFun
    | Sum.inl () => 0
    | Sum.inr (n, false) => (n + 1 : ℤ)
    | Sum.inr (n, true) => -((n + 1 : ℕ) : ℤ)
  invFun z :=
    if z = 0 then Sum.inl ()
    else if 0 < z then Sum.inr (z.natAbs - 1, false)
    else Sum.inr (z.natAbs - 1, true)
  left_inv x := by
    rcases x with ⟨⟩ | ⟨n, b⟩
    · simp
    · cases b
      · have hpos : (0 : ℤ) < (n + 1 : ℤ) := by omega
        have hne : (n + 1 : ℤ) ≠ 0 := hpos.ne'
        have habs : (n + 1 : ℤ).natAbs = n + 1 := by omega
        simp [hne, hpos, habs]
      · dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have habs : (-((n + 1 : ℕ) : ℤ)).natAbs - 1 = n := by omega
        rw [habs]
  right_inv z := by
    by_cases h0 : z = 0
    · simp [h0]
    · by_cases hpos : 0 < z
      · simp only [h0, ↓reduceIte, hpos]
        omega
      · simp only [h0, ↓reduceIte, hpos]
        omega

private theorem tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' r : ℤ, f r = f 0 + ∑' n : ℕ, (f (n + 1 : ℤ) + f (-(n + 1 : ℤ))) := by
  have hcomp : Summable (fun x : Unit ⊕ (ℕ × Bool) => f (intSplitEquiv x)) :=
    hf.comp_injective intSplitEquiv.injective
  rw [← Equiv.tsum_eq intSplitEquiv]
  rw [(hcomp.comp_injective Sum.inl_injective).tsum_sum (hcomp.comp_injective Sum.inr_injective)]
  have hunit : (∑' u : Unit, f (intSplitEquiv (Sum.inl u))) = f 0 := by
    rw [tsum_fintype]
    simp [intSplitEquiv]
  rw [hunit]
  congr 1
  have hprod : Summable (fun p : ℕ × Bool => f (intSplitEquiv (Sum.inr p))) :=
    hcomp.comp_injective Sum.inr_injective
  rw [hprod.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  simp [intSplitEquiv, add_comm]

private theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℤ => Real.exp (-c * (r : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hr)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat' : n ≤ n ^ 2 := by
        cases n with
        | zero => simp
        | succ k => nlinarith
      exact_mod_cast hnat'
    nlinarith
  refine summable_of_sum_le (fun _ => Real.exp_nonneg _)
    (c := 2 * ∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2)) fun s => ?_
  have hsplit : s = (s.filter fun r : ℤ => 0 ≤ r) ∪ (s.filter fun r : ℤ => r < 0) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      rcases le_or_gt 0 r with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj : Disjoint (s.filter fun r : ℤ => 0 ≤ r) (s.filter fun r : ℤ => r < 0) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ r ∈ s.filter (fun r : ℤ => 0 ≤ r), Real.exp (-c * (r : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2) := by
    have hinj : Set.InjOn Int.toNat (s.filter fun r : ℤ => 0 ≤ r : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      omega
    have hsum_img : ∑ r ∈ s.filter (fun r : ℤ => 0 ≤ r), Real.exp (-c * (r : ℝ) ^ 2) =
        ∑ n ∈ (s.filter fun r : ℤ => 0 ≤ r).image Int.toNat, Real.exp (-c * (n : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter] at hr
      have hcast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.2
        exact_mod_cast this
      rw [hcast]
    rw [hsum_img]
    exact hnat.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  have h2 : ∑ r ∈ s.filter (fun r : ℤ => r < 0), Real.exp (-c * (r : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2) := by
    have hinj : Set.InjOn Int.natAbs (s.filter fun r : ℤ => r < 0 : Set ℤ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      omega
    have hsum_img : ∑ r ∈ s.filter (fun r : ℤ => r < 0), Real.exp (-c * (r : ℝ) ^ 2) =
        ∑ n ∈ (s.filter fun r : ℤ => r < 0).image Int.natAbs, Real.exp (-c * (n : ℝ) ^ 2) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter] at hr
      have hsq : ((r.natAbs : ℕ) : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
        have hnat_eq : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hr.2.le
        have hR : ((r.natAbs : ℕ) : ℝ) = -(r : ℝ) := by
          rw [← Int.cast_natCast, hnat_eq, Int.cast_neg]
        rw [hR, neg_sq]
      rw [hsq]
    rw [hsum_img]
    exact hnat.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  linarith

/-! ### Pointwise Periodized Gaussian Identity via Mathlib Poisson Summation -/

/-- Pointwise Poisson summation for the `q`-periodized zero-mean Gaussian density:
`∑_{k ∈ ℤ} f(x + k q | 0, σ²) = (1 / q) ∑_{r ∈ ℤ} exp(-2 π² σ² r² / q²) cos(2 π r x / q)`. -/
theorem periodized_gaussianPDFReal_eq_tsum {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q] (x : ℝ) :
    (∑' k : ℤ, ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ))) =
      ((q : ℝ)⁻¹) * ∑' r : ℤ,
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (r : ℝ) * x / (q : ℝ)) := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha_pos : (0 : ℝ) < (q : ℝ) ^ 2 / (2 * Real.pi * σ ^ 2) := by positivity
  let aR : ℝ := (q : ℝ) ^ 2 / (2 * Real.pi * σ ^ 2)
  let bR : ℝ := -(q : ℝ) * x / (2 * Real.pi * σ ^ 2)
  have haC : 0 < (aR : ℂ).re := by simpa using ha_pos
  have hpoi := Complex.tsum_exp_neg_quadratic haC (bR : ℂ)
  have hsqrt_a : ((aR : ℂ) ^ (1 / 2 : ℂ)) =
      (((q : ℝ) / Real.sqrt (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow ha_pos.le]
    congr 1
    rw [← Real.sqrt_eq_rpow]
    simp only [Real.sqrt_div (sq_nonneg (q : ℝ)), Real.sqrt_sq hq.le]
  let pref : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  have hmul := congrArg (fun z : ℂ => (pref : ℂ) * z) hpoi
  have hlhs_term : ∀ k : ℤ,
      (pref : ℂ) * Complex.exp (-Real.pi * (aR : ℂ) * (k : ℂ) ^ 2 +
        2 * Real.pi * (bR : ℂ) * (k : ℂ)) =
      ((ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ)) : ℝ) : ℂ) := by
    intro k
    simp only [pref, ProbabilityTheory.gaussianPDFReal, gaussianVar_coe, sub_zero]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    simp only [aR, bR]
    push_cast
    field_simp
    ring
  have hrhs_pref : (pref : ℂ) * (1 / (aR : ℂ) ^ (1 / 2 : ℂ)) =
      (((q : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((-x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    rw [hsqrt_a]
    simp only [pref]
    push_cast
    have hsqrt_ne : (Real.sqrt (2 * Real.pi * σ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * σ ^ 2)).ne'
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  have hrhs_term : ∀ r : ℤ,
      Complex.exp ((-x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Real.pi / (aR : ℂ) * ((r : ℂ) + Complex.I * (bR : ℂ)) ^ 2) =
      Complex.exp ((-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (r : ℝ) * x / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro r
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [aR, bR]
    push_cast
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hCeq :
      (∑' k : ℤ, ((ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
          (x + (k : ℝ) * (q : ℝ)) : ℝ) : ℂ)) =
      (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑' r : ℤ,
        Complex.exp ((-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (r : ℝ) * x / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← tsum_mul_left] at hmul
    simp_rw [hlhs_term] at hmul
    rw [← mul_assoc, hrhs_pref, mul_assoc, ← tsum_mul_left] at hmul
    simp_rw [hrhs_term] at hmul
    exact hmul
  have hc_pos : 0 < 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by positivity
  have hsum_rhs_norm : Summable (fun r : ℤ =>
      ‖Complex.exp ((-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (r : ℝ) * x / (q : ℝ) : ℝ) : ℂ) * Complex.I)‖) := by
    refine (summable_exp_neg_mul_int_sq hc_pos).congr fun r => ?_
    rw [norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one]
    congr 1
    ring
  have hsum_rhs : Summable (fun r : ℤ =>
      Complex.exp ((-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (r : ℝ) * x / (q : ℝ) : ℝ) : ℂ) * Complex.I)) :=
    hsum_rhs_norm.of_norm
  have hre := congrArg Complex.re hCeq
  have hlhs_re : (∑' k : ℤ, ((ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
      (x + (k : ℝ) * (q : ℝ)) : ℝ) : ℂ)).re =
      ∑' k : ℤ, ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ)) := by
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_re : ((((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑' r : ℤ,
      Complex.exp ((-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (r : ℝ) * x / (q : ℝ) : ℝ) : ℂ) * Complex.I)).re =
      (q : ℝ)⁻¹ * ∑' r : ℤ,
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (r : ℝ) * x / (q : ℝ)) := by
    rw [Complex.re_ofReal_mul, Complex.re_tsum hsum_rhs]
    congr 1
    refine tsum_congr fun r => ?_
    rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hlhs_re, hrhs_re] at hre
  exact hre

/-! ### Exact Fourier Series of the Rounded Gaussian Distribution `Ψ̄_{σ, q}` -/

/-- The `r`-th Fourier coefficient of `q · Pr_{Ψ̄_{σ, q}}`:
`1` for `r = 0`, and `(q / (π r)) sin(π r / q) exp(-2 π² σ² r² / q²)` for `r ≠ 0`. -/
noncomputable def roundedGaussianFourierCoeff (σ : ℝ) (q : ℕ) (r : ℤ) : ℝ :=
  if r = 0 then 1
  else (q : ℝ) / (Real.pi * (r : ℝ)) * Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) *
    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2)

@[simp]
theorem roundedGaussianFourierCoeff_zero (σ : ℝ) (q : ℕ) :
    roundedGaussianFourierCoeff σ q 0 = 1 := by
  simp [roundedGaussianFourierCoeff]

theorem roundedGaussianFourierCoeff_one (σ : ℝ) (q : ℕ) :
    roundedGaussianFourierCoeff σ q 1 = fftBiasLowerBound σ q := by
  rw [roundedGaussianFourierCoeff, fftBiasLowerBound_eq]
  simp

theorem roundedGaussianFourierCoeff_neg (σ : ℝ) (q : ℕ) (r : ℤ) :
    roundedGaussianFourierCoeff σ q (-r) = roundedGaussianFourierCoeff σ q r := by
  unfold roundedGaussianFourierCoeff
  by_cases hr : r = 0
  · simp [hr]
  · have hneg : -r ≠ 0 := neg_ne_zero.mpr hr
    simp only [hneg, hr, ↓reduceIte]
    have hsin : Real.sin (Real.pi * ((-r : ℤ) : ℝ) / (q : ℝ)) =
        -Real.sin (Real.pi * (r : ℝ) / (q : ℝ)) := by
      have harg : Real.pi * ((-r : ℤ) : ℝ) / (q : ℝ) = -(Real.pi * (r : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [harg, Real.sin_neg]
    rw [hsin]
    push_cast
    simp only [mul_neg, neg_mul, div_neg, neg_neg, neg_sq]

/-- Gaussian envelope bound `|roundedGaussianFourierCoeff σ q r| ≤ exp(-2 π² σ² r² / q²)`. -/
theorem abs_roundedGaussianFourierCoeff_le (σ : ℝ) {q : ℕ} [NeZero q] (r : ℤ) :
    |roundedGaussianFourierCoeff σ q r| ≤
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) := by
  unfold roundedGaussianFourierCoeff
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hr_ne : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hsinc : |(q : ℝ) / (Real.pi * (r : ℝ)) * Real.sin (Real.pi * (r : ℝ) / (q : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos hq]
      have hsin := Real.abs_sin_le_abs (x := Real.pi * (r : ℝ) / (q : ℝ))
      rw [abs_div, abs_of_pos hq] at hsin
      have hpos : 0 < |Real.pi * (r : ℝ)| := abs_pos.mpr (mul_ne_zero hpi.ne' hr_ne)
      calc
        (q : ℝ) / |Real.pi * (r : ℝ)| * |Real.sin (Real.pi * (r : ℝ) / (q : ℝ))|
            ≤ (q : ℝ) / |Real.pi * (r : ℝ)| * (|Real.pi * (r : ℝ)| / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = 1 := by field_simp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa using mul_le_mul_of_nonneg_right hsinc (Real.exp_nonneg _)

/-- Summability of `|roundedGaussianFourierCoeff σ q r|` over `r ∈ ℤ`. -/
theorem summable_abs_roundedGaussianFourierCoeff {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q] :
    Summable (fun r : ℤ => |roundedGaussianFourierCoeff σ q r|) := by
  have hc : 0 < 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by
    have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    positivity
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
    (summable_exp_neg_mul_int_sq hc)
  have h := abs_roundedGaussianFourierCoeff_le σ (q := q) r
  convert h using 2
  ring

private theorem intervalIntegral_cos_unit (c z : ℝ) (hc : c ≠ 0) :
    ∫ x in (z - 1 / 2)..(z + 1 / 2), Real.cos (c * x) =
      2 / c * Real.sin (c / 2) * Real.cos (c * z) := by
  have hderiv : ∀ x ∈ Set.uIcc (z - 1 / 2) (z + 1 / 2),
      HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hint : IntervalIntegrable (fun x => Real.cos (c * x)) volume (z - 1 / 2) (z + 1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : c * (z + 1 / 2) = c * z + c / 2 := by ring
  have h2 : c * (z - 1 / 2) = c * z - c / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- Exact Poisson summation / Fourier series expansion of `q · Pr_{Ψ̄_{σ, q}}(e)`
(`arXiv:2102.02126`, Section 2.2 & Appendix A):
`q · Pr_{Ψ̄_{σ, q}}(e) = ∑_{r ∈ ℤ} c_r(σ, q) cos(2 π r e / q)`. -/
theorem mul_roundedGaussianProb_eq_tsum_fourier {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q) :
    (q : ℝ) * roundedGaussianProb σ q e =
      ∑' r : ℤ, roundedGaussianFourierCoeff σ q r *
        Real.cos (2 * Real.pi * (r : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  set z : ℝ := (e.valMinAbs : ℝ)
  set S : Set ℝ := Set.Ioc (z - 1 / 2) (z + 1 / 2)
  have hle : z - 1 / 2 ≤ z + 1 / 2 := by linarith
  have hvolS : (volume S).toReal = 1 := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  -- Step 1: Integrate LHS term-by-term over S = (z - 1/2, z + 1/2]
  have hLHS_int : ∀ k : ℤ,
      Integrable (fun x => ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ))) (volume.restrict S) := by
    intro k
    have hcont : Continuous (fun x : ℝ =>
        ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ))) := by
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hLHS_norm : ∀ k : ℤ,
      ∫ x in S, ‖ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ))‖ =
      roundedGaussianIntervalProb σ (e.valMinAbs + k * (q : ℤ)) := by
    intro k
    have hnn : ∀ x, ‖ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ))‖ =
        ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ)) := fun x =>
      Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 _ _)
    simp_rw [hnn]
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_add_right
        (f := ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)) ((k : ℝ) * (q : ℝ)),
      roundedGaussianIntervalProb_eq_integral]
    congr 1 <;> push_cast <;> ring
  have hLHS_sum :
      ∫ x in S, ∑' k : ℤ, ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ)) = roundedGaussianProb σ q e := by
    have hsumm : Summable fun k : ℤ =>
        ∫ x in S, ‖ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
          (x + (k : ℝ) * (q : ℝ))‖ := by
      simp_rw [hLHS_norm]
      exact summable_roundedGaussianProb_terms hσ e
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hLHS_int hsumm]
    rw [roundedGaussianProb_eq_tsum_of_intCast σ e e.valMinAbs (ZMod.coe_valMinAbs e)]
    refine tsum_congr fun k => ?_
    have hnn : ∀ x, ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ)) =
        ‖ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (x + (k : ℝ) * (q : ℝ))‖ := fun x =>
      (Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 _ _)).symm
    conv_lhs => arg 2; ext x; rw [hnn x]
    exact hLHS_norm k
  -- Step 2: Integrate RHS term-by-term over S = (z - 1/2, z + 1/2]
  let G : ℤ → ℝ → ℝ := fun r x =>
    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * (r : ℝ) * x / (q : ℝ))
  have hRHS_int : ∀ r : ℤ, Integrable (G r) (volume.restrict S) := by
    intro r
    have hcont : Continuous (G r) := by
      unfold G
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hRHS_summ : Summable fun r : ℤ => ∫ x in S, ‖G r x‖ := by
    have hc : 0 < 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by positivity
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun r => ?_) (summable_exp_neg_mul_int_sq hc)
    have hle_pt : ∀ x, ‖G r x‖ ≤
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
      intro x
      simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) *
            |Real.cos (2 * Real.pi * (r : ℝ) * x / (q : ℝ))|
            ≤ Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
        _ = Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
              rw [mul_one]; congr 1; ring
    have hconst_int : Integrable (fun _ : ℝ =>
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (r : ℝ) ^ 2)) (volume.restrict S) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    calc
      ∫ x in S, ‖G r x‖
          ≤ ∫ _ in S, Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (r : ℝ) ^ 2) :=
            integral_mono (hRHS_int r).norm hconst_int hle_pt
      _ = Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
            simp [Measure.real, hvolS]
      _ = Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2) * (r : ℝ) ^ 2) := by
            congr 1; ring
  have hRHS_term : ∀ r : ℤ,
      ∫ x in S, G r x = roundedGaussianFourierCoeff σ q r *
        Real.cos (2 * Real.pi * (r : ℝ) * z / (q : ℝ)) := by
    intro r
    rw [← intervalIntegral.integral_of_le hle]
    simp only [G, intervalIntegral.integral_const_mul]
    by_cases hr : r = 0
    · simp [hr, roundedGaussianFourierCoeff]
      linarith
    · have hc : 2 * Real.pi * (r : ℝ) / (q : ℝ) ≠ 0 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hr' : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
        exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hr') hq.ne'
      have hrew : (fun x : ℝ => Real.cos (2 * Real.pi * (r : ℝ) * x / (q : ℝ))) =
          fun x : ℝ => Real.cos ((2 * Real.pi * (r : ℝ) / (q : ℝ)) * x) := by
        ext x; congr 1; ring
      rw [hrew, intervalIntegral_cos_unit _ z hc]
      simp only [roundedGaussianFourierCoeff, hr, ↓reduceIte]
      have harg1 : 2 * Real.pi * (r : ℝ) / (q : ℝ) / 2 = Real.pi * (r : ℝ) / (q : ℝ) := by ring
      have harg2 : 2 * Real.pi * (r : ℝ) / (q : ℝ) * z =
          2 * Real.pi * (r : ℝ) * z / (q : ℝ) := by ring
      rw [harg1, harg2]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hr' : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
      field_simp
  -- Step 3: Equate integrals via `periodized_gaussianPDFReal_eq_tsum`
  have hEq : roundedGaussianProb σ q e =
      (q : ℝ)⁻¹ * ∑' r : ℤ, roundedGaussianFourierCoeff σ q r *
        Real.cos (2 * Real.pi * (r : ℝ) * z / (q : ℝ)) := by
    rw [← hLHS_sum]
    have hpt : (fun x => ∑' k : ℤ, ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)
        (x + (k : ℝ) * (q : ℝ))) = fun x => (q : ℝ)⁻¹ * ∑' r : ℤ, G r x := by
      ext x
      exact periodized_gaussianPDFReal_eq_tsum hσ x
    rw [hpt, integral_const_mul,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hRHS_int hRHS_summ]
    congr 1
    exact tsum_congr hRHS_term
  rw [hEq, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

/-- Folded `ℕ`-indexed cosine expansion of `q · Pr_{Ψ̄_{σ, q}}(e)` separating the constant term `1`,
the fundamental cosine harmonic `2 c₁(σ, q) cos(2π e / q)`, and higher harmonics `r ≥ 2`. -/
theorem mul_roundedGaussianProb_eq_one_add_cos_add_tail {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q) :
    (q : ℝ) * roundedGaussianProb σ q e =
      1 + 2 * fftBiasLowerBound σ q * (ZMod.stdAddChar e).re +
        2 * ∑' n : ℕ, roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
          Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) := by
  have hsum : Summable (fun r : ℤ => roundedGaussianFourierCoeff σ q r *
      Real.cos (2 * Real.pi * (r : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))) := by
    refine Summable.of_norm_bounded
      (summable_abs_roundedGaussianFourierCoeff hσ (q := q)) fun r => ?_
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
  rw [mul_roundedGaussianProb_eq_tsum_fourier hσ e, tsum_int_split hsum]
  have hzero : roundedGaussianFourierCoeff σ q 0 *
      Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) = 1 := by
    simp
  have hpair : ∀ n : ℕ,
      roundedGaussianFourierCoeff σ q (n + 1 : ℤ) *
          Real.cos (2 * Real.pi * ((n + 1 : ℤ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) +
        roundedGaussianFourierCoeff σ q (-(n + 1 : ℤ)) *
          Real.cos (2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) =
      2 * (roundedGaussianFourierCoeff σ q ((n + 1 : ℕ) : ℤ) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))) := by
    intro n
    rw [roundedGaussianFourierCoeff_neg]
    have hcos : Real.cos (2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) =
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) := by
      have harg : 2 * Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ) =
          -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [harg, Real.cos_neg]
    rw [hcos]
    push_cast
    ring
  rw [hzero]
  simp_rw [hpair]
  have hsum_nat : Summable (fun n : ℕ =>
      roundedGaussianFourierCoeff σ q ((n + 1 : ℕ) : ℤ) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))) := by
    refine hsum.comp_injective (fun a b hab => by dsimp at hab; omega :
      Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ))) |>.congr fun n => ?_
    simp
  rw [tsum_mul_left, hsum_nat.tsum_eq_zero_add]
  have hfirst : roundedGaussianFourierCoeff σ q ((0 + 1 : ℕ) : ℤ) *
      Real.cos (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) =
      fftBiasLowerBound σ q * (ZMod.stdAddChar e).re := by
    rw [stdAddChar_re_eq_cos]
    simp only [zero_add, Nat.cast_one, mul_one, roundedGaussianFourierCoeff_one]
  rw [hfirst]
  ring

/-! ### Exact Cosine Bias and Strict Lower Bound for `Ψ̄_{σ, q}` -/

/-- Complex Fourier series of `q · Pr_{Ψ̄_{σ, q}}(e)` in terms of `ZMod.stdAddChar`. -/
private theorem mul_roundedGaussianProb_eq_tsum_stdAddChar {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q) :
    (((q : ℝ) * roundedGaussianProb σ q e : ℝ) : ℂ) =
      ∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) * ZMod.stdAddChar ((r : ZMod q) * e) := by
  have hsumC : Summable (fun r : ℤ =>
      (roundedGaussianFourierCoeff σ q r : ℂ) * ZMod.stdAddChar ((r : ZMod q) * e)) := by
    refine Summable.of_norm_bounded
      (summable_abs_roundedGaussianFourierCoeff hσ (q := q)) fun r => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ZMod.stdAddChar_apply, Circle.norm_coe,
      mul_one]
  have hre : (∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
      ZMod.stdAddChar ((r : ZMod q) * e)).re =
      (q : ℝ) * roundedGaussianProb σ q e := by
    rw [Complex.re_tsum hsumC, mul_roundedGaussianProb_eq_tsum_fourier hσ e]
    refine tsum_congr fun r => ?_
    rw [Complex.re_ofReal_mul]
    congr 1
    have hlift : ((r * e.valMinAbs : ℤ) : ZMod q) = (r : ZMod q) * e := by
      simp [ZMod.coe_valMinAbs]
    rw [stdAddChar_re_eq_cos_of_intCast _ (r * e.valMinAbs) hlift]
    push_cast
    ring_nf
  have him : (∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
      ZMod.stdAddChar ((r : ZMod q) * e)).im = 0 := by
    rw [Complex.im_tsum hsumC]
    have hsum_im : Summable (fun r : ℤ =>
        ((roundedGaussianFourierCoeff σ q r : ℂ) * ZMod.stdAddChar ((r : ZMod q) * e)).im) :=
      Complex.imCLM.summable hsumC
    have hneg_eq : ∑' r : ℤ,
        ((roundedGaussianFourierCoeff σ q r : ℂ) * ZMod.stdAddChar ((r : ZMod q) * e)).im =
        -(∑' r : ℤ, ((roundedGaussianFourierCoeff σ q r : ℂ) *
          ZMod.stdAddChar ((r : ZMod q) * e)).im) := by
      rw [← tsum_neg, ← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun r => ?_
      simp only [Equiv.neg_apply, Complex.im_ofReal_mul, roundedGaussianFourierCoeff_neg,
        Int.cast_neg, neg_mul, stdAddChar_neg_im, mul_neg]
    linarith
  apply Complex.ext
  · simpa using hre.symm
  · simpa using him.symm

/-- Exact aliasing expansion of `fftCosineBias (roundedGaussianPMF σ hσ q)`:
`𝔼_{e ~ Ψ̄_{σ, q}}[cos(2π e / q)] = ∑_{m ∈ ℤ} c_{1 + m q}(σ, q)`. -/
theorem fftCosineBias_roundedGaussianPMF_eq_tsum {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q] :
    fftCosineBias (roundedGaussianPMF σ hσ q) =
      ∑' m : ℤ, roundedGaussianFourierCoeff σ q (1 + m * (q : ℤ)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsumC : ∀ e : ZMod q, Summable (fun r : ℤ =>
      (roundedGaussianFourierCoeff σ q r : ℂ) *
        ZMod.stdAddChar (((r : ZMod q) - 1) * e)) := by
    intro e
    refine Summable.of_norm_bounded
      (summable_abs_roundedGaussianFourierCoeff hσ (q := q)) fun r => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ZMod.stdAddChar_apply, Circle.norm_coe,
      mul_one]
  have hstep1 : (q : ℂ) * ∑ e : ZMod q,
      (roundedGaussianProb σ q e : ℂ) * ZMod.stdAddChar (-e) =
      ∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
        ∑ e : ZMod q, ZMod.stdAddChar (((r : ZMod q) - 1) * e) := by
    rw [Finset.mul_sum]
    have hrew : ∀ e : ZMod q,
        (q : ℂ) * ((roundedGaussianProb σ q e : ℂ) * ZMod.stdAddChar (-e)) =
          ∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
            ZMod.stdAddChar (((r : ZMod q) - 1) * e) := by
      intro e
      have hmul := mul_roundedGaussianProb_eq_tsum_stdAddChar hσ e
      calc
        (q : ℂ) * ((roundedGaussianProb σ q e : ℂ) * ZMod.stdAddChar (-e))
            = (((q : ℝ) * roundedGaussianProb σ q e : ℝ) : ℂ) * ZMod.stdAddChar (-e) := by
              push_cast; ring
        _ = (∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
              ZMod.stdAddChar ((r : ZMod q) * e)) * ZMod.stdAddChar (-e) := by rw [hmul]
        _ = ∑' r : ℤ, ((roundedGaussianFourierCoeff σ q r : ℂ) *
              ZMod.stdAddChar ((r : ZMod q) * e)) * ZMod.stdAddChar (-e) := by
              rw [← tsum_mul_right]
        _ = ∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
              ZMod.stdAddChar (((r : ZMod q) - 1) * e) := by
              refine tsum_congr fun r => ?_
              rw [mul_assoc, ← AddChar.map_add_eq_mul]
              congr 2
              ring
    simp_rw [hrew]
    rw [← Summable.tsum_finsetSum (fun e _ => hsumC e)]
    refine tsum_congr fun r => ?_
    rw [Finset.mul_sum]
  have hstep2 : ∑' r : ℤ, (roundedGaussianFourierCoeff σ q r : ℂ) *
      ∑ e : ZMod q, ZMod.stdAddChar (((r : ZMod q) - 1) * e) =
      (q : ℂ) * ∑' m : ℤ, (roundedGaussianFourierCoeff σ q (1 + m * (q : ℤ)) : ℂ) := by
    classical
    simp_rw [sum_stdAddChar_mul]
    rw [← tsum_mul_left]
    have hsupp : ∀ r : ℤ,
        (roundedGaussianFourierCoeff σ q r : ℂ) *
            (if (r : ZMod q) - 1 = 0 then (q : ℂ) else 0) =
          if ∃ m : ℤ, r = 1 + m * (q : ℤ) then
            (q : ℂ) * (roundedGaussianFourierCoeff σ q r : ℂ)
          else 0 := by
      intro r
      have hiff : (r : ZMod q) - 1 = 0 ↔ ∃ m : ℤ, r = 1 + m * (q : ℤ) := by
        rw [sub_eq_zero]
        have hcast : ((r - 1 : ℤ) : ZMod q) = 0 ↔ (r : ZMod q) = 1 := by
          simp [sub_eq_zero]
        rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨m, hm⟩
          exact ⟨m, by linarith⟩
        · rintro ⟨m, hm⟩
          exact ⟨m, by linarith⟩
      by_cases h : (r : ZMod q) - 1 = 0
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_comm]
      · rw [ite_eq_right h, ite_eq_right (fun hx => h (hiff.mpr hx)), mul_zero]
    simp_rw [hsupp]
    have hinj : Function.Injective (fun m : ℤ => 1 + m * (q : ℤ)) := by
      intro m₁ m₂ h
      have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
      exact mul_right_cancel₀ hqZ (add_left_cancel h)
    symm
    let eRange := Equiv.ofInjective (fun m : ℤ => 1 + m * (q : ℤ)) hinj
    rw [← Equiv.tsum_eq eRange.symm]
    have hrew_sub :
        (∑' x : Set.range (fun m : ℤ => 1 + m * (q : ℤ)),
            (q : ℂ) * (roundedGaussianFourierCoeff σ q (1 + eRange.symm x * (q : ℤ)) : ℂ)) =
        ∑' x : Set.range (fun m : ℤ => 1 + m * (q : ℤ)),
            (q : ℂ) * (roundedGaussianFourierCoeff σ q (x : ℤ) : ℂ) := by
      refine tsum_congr fun x => ?_
      have hx : 1 + eRange.symm x * (q : ℤ) = (x : ℤ) := by
        have := eRange.apply_symm_apply x
        exact congrArg Subtype.val this
      rw [hx]
    rw [hrew_sub, tsum_subtype (Set.range fun m : ℤ => 1 + m * (q : ℤ))
      (fun r => (q : ℂ) * (roundedGaussianFourierCoeff σ q r : ℂ))]
    refine tsum_congr fun r => ?_
    simp only [Set.indicator, Set.mem_range, eq_comm]
  have hC : ∑ e : ZMod q, (roundedGaussianProb σ q e : ℂ) * ZMod.stdAddChar (-e) =
      ∑' m : ℤ, (roundedGaussianFourierCoeff σ q (1 + m * (q : ℤ)) : ℂ) :=
    mul_left_cancel₀ hq (hstep1.trans hstep2)
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, ← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  rw [fftCosineBias_eq_sum]
  rw [← hre]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [roundedGaussianPMF_toReal, Complex.re_ofReal_mul, stdAddChar_neg_re]

/-- Elementary strictly decreasing convexity helper: for `c > 0` and `h > 0`, the finite difference
`t ↦ (t - h)⁻¹ exp(-c(t - h)²) - (t + h)⁻¹ exp(-c(t + h)²)` is strictly decreasing on `(h, ∞)`. -/
private theorem strictAntiOn_inv_mul_exp_diff {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    StrictAntiOn (fun t : ℝ =>
      (t - h)⁻¹ * Real.exp (-c * (t - h) ^ 2) - (t + h)⁻¹ * Real.exp (-c * (t + h) ^ 2))
      (Set.Ioi h) := by
  let φ : ℝ → ℝ := fun x => x⁻¹ * Real.exp (-c * x ^ 2)
  have hφ_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt φ (-(x⁻¹ ^ 2 + 2 * c) * Real.exp (-c * x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have h2 : HasDerivAt (fun y : ℝ => -c * y ^ 2) (-2 * c * x) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul (-c)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-c * y ^ 2))
        (Real.exp (-c * x ^ 2) * (-2 * c * x)) x :=
      (Real.hasDerivAt_exp _).comp x h2
    have h4 := h1.mul h3
    convert h4 using 1
    field_simp [hx.ne']
    ring
  have hφ'_mono : ∀ {x y : ℝ}, 0 < x → x < y →
      -(x⁻¹ ^ 2 + 2 * c) * Real.exp (-c * x ^ 2) <
        -(y⁻¹ ^ 2 + 2 * c) * Real.exp (-c * y ^ 2) := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans hxy
    have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
    have hinv_sq : y⁻¹ ^ 2 < x⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hy, inv_pos.mpr hx]
    have hfac1 : y⁻¹ ^ 2 + 2 * c < x⁻¹ ^ 2 + 2 * c := by linarith
    have hexp : Real.exp (-c * y ^ 2) < Real.exp (-c * x ^ 2) := by
      apply Real.exp_lt_exp.mpr
      have hsq : x ^ 2 < y ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hsq hc]
    have hmul : (y⁻¹ ^ 2 + 2 * c) * Real.exp (-c * y ^ 2) <
        (x⁻¹ ^ 2 + 2 * c) * Real.exp (-c * x ^ 2) :=
      mul_lt_mul hfac1 hexp.le (Real.exp_pos _) (by positivity)
    linarith
  have hψ_deriv : ∀ t ∈ Set.Ioi h,
      HasDerivAt (fun u => φ (u - h) - φ (u + h))
        ((-( (t - h)⁻¹ ^ 2 + 2 * c) * Real.exp (-c * (t - h) ^ 2)) -
          (-( (t + h)⁻¹ ^ 2 + 2 * c) * Real.exp (-c * (t + h) ^ 2))) t := by
    intro t ht
    have ht1 : 0 < t - h := sub_pos.mpr ht
    have ht2 : 0 < t + h := by linarith [ht.out]
    have hd1 := (hφ_deriv (t - h) ht1).comp t ((hasDerivAt_id t).sub_const h)
    have hd2 := (hφ_deriv (t + h) ht2).comp t ((hasDerivAt_id t).add_const h)
    exact HasDerivAt.sub (f := fun u => φ (u - h)) (g := fun u => φ (u + h))
      (by simpa [Function.comp_def] using hd1) (by simpa [Function.comp_def] using hd2)
  apply strictAntiOn_of_deriv_neg (convex_Ioi h)
  · intro t ht
    exact (hψ_deriv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hψ_deriv t ht).deriv]
    have hlt := hφ'_mono (sub_pos.mpr ht) (by linarith : t - h < t + h)
    linarith

private theorem sin_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.sin (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : x + ((n + 1 : ℕ) : ℝ) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi, ih, pow_succ]
    ring

private theorem sin_sub_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.sin (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : x - ((n + 1 : ℕ) : ℝ) * Real.pi = (x - (n : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_sub_pi, ih, pow_succ]
    ring

private def natPairEquiv : ℕ × Bool ≃ ℕ where
  toFun
    | (j, false) => 2 * j
    | (j, true) => 2 * j + 1
  invFun n := (n / 2, decide (n % 2 = 1))
  left_inv x := by
    rcases x with ⟨j, b⟩
    cases b
    · simp
    · simp; omega
  right_inv n := by
    by_cases h : n % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

private theorem tsum_nat_pair {g : ℕ → ℝ} (hg : Summable g) :
    ∑' k : ℕ, g k = ∑' j : ℕ, (g (2 * j) + g (2 * j + 1)) := by
  have hcomp : Summable (fun p : ℕ × Bool => g (natPairEquiv p)) :=
    hg.comp_injective natPairEquiv.injective
  rw [← Equiv.tsum_eq natPairEquiv, hcomp.tsum_prod]
  refine tsum_congr fun j => ?_
  rw [tsum_fintype]
  simp [natPairEquiv, add_comm]

/-- Strict lower bound on the cosine bias of the rounded Gaussian distribution `Ψ̄_{σ, q}`
for all `3 ≤ q` and `σ > 0` (`arXiv:2102.02126`, Sections 4.2–4.3):
`(q / π) sin(π / q) exp(-2 π² σ² / q²) < 𝔼_{e ~ Ψ̄_{σ, q}}[cos(2π e / q)]`. -/
theorem fftBiasLowerBound_lt_fftCosineBias {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    fftBiasLowerBound σ q < fftCosineBias (roundedGaussianPMF σ hσ q) := by
  rw [fftCosineBias_roundedGaussianPMF_eq_tsum hσ]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsin_pos : 0 < Real.sin (Real.pi / (q : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact (div_lt_iff₀ hqR).mpr (by nlinarith [Real.pi_pos])
  set c : ℝ := 2 * Real.pi ^ 2 * σ ^ 2
  have hc : 0 < c := by positivity
  set h : ℝ := (q : ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr hqR
  have hh_lt : h < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  let w : ℤ → ℝ := fun m => roundedGaussianFourierCoeff σ q (1 + m * (q : ℤ))
  have hw_sum : Summable w := by
    have hinj : Function.Injective (fun m : ℤ => 1 + m * (q : ℤ)) := by
      intro m₁ m₂ hm
      have hqZ : (q : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hqZ (add_left_cancel hm)
    exact ((summable_abs_roundedGaussianFourierCoeff hσ (q := q)).of_abs).comp_injective hinj
  rw [tsum_int_split hw_sum]
  have hw0 : w 0 = fftBiasLowerBound σ q := by
    simp [w, roundedGaussianFourierCoeff_one]
  rw [hw0]
  let ψ : ℝ → ℝ := fun t =>
    (t - h)⁻¹ * Real.exp (-c * (t - h) ^ 2) - (t + h)⁻¹ * Real.exp (-c * (t + h) ^ 2)
  have hpair_eq : ∀ k : ℕ,
      w ((k + 1 : ℕ) : ℤ) + w (-((k + 1 : ℕ) : ℤ)) =
        (-1 : ℝ) ^ k * (Real.sin (Real.pi / (q : ℝ)) / Real.pi) * ψ (k + 1 : ℕ) := by
    intro k
    have hpos_ne : (1 + ((k + 1 : ℕ) : ℤ) * (q : ℤ)) ≠ 0 := by
      have hk : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
      have hqZ : (3 : ℤ) ≤ (q : ℤ) := by omega
      nlinarith
    have hneg_ne : (1 + -((k + 1 : ℕ) : ℤ) * (q : ℤ)) ≠ 0 := by
      have hk : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
      have hqZ : (3 : ℤ) ≤ (q : ℤ) := by omega
      nlinarith
    simp only [w, roundedGaussianFourierCoeff, hpos_ne, hneg_ne, ↓reduceIte]
    have hsin1 : Real.sin (Real.pi * ((1 + ((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * Real.sin (Real.pi / (q : ℝ)) := by
      have harg : Real.pi * ((1 + ((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) =
          Real.pi / (q : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp
      rw [harg, sin_add_nat_mul_pi]
    have hsin2 : Real.sin (Real.pi * ((1 + -((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * Real.sin (Real.pi / (q : ℝ)) := by
      have harg : Real.pi * ((1 + -((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) =
          Real.pi / (q : ℝ) - ((k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp; ring
      rw [harg, sin_sub_nat_mul_pi]
    rw [hsin1, hsin2]
    have hexp1 : -2 * Real.pi ^ 2 * σ ^ 2 *
        ((1 + ((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) ^ 2 / (q : ℝ) ^ 2 =
        -c * (((k + 1 : ℕ) : ℝ) + h) ^ 2 := by
      simp only [c, h]; push_cast; field_simp; ring
    have hexp2 : -2 * Real.pi ^ 2 * σ ^ 2 *
        ((1 + -((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ) ^ 2 / (q : ℝ) ^ 2 =
        -c * (((k + 1 : ℕ) : ℝ) - h) ^ 2 := by
      simp only [c, h]; push_cast; field_simp; ring
    rw [hexp1, hexp2]
    have hden1 : ((k + 1 : ℕ) : ℝ) + h ≠ 0 := by positivity
    have hden2 : ((k + 1 : ℕ) : ℝ) - h ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
    have h1 : (q : ℝ) / (Real.pi * ((1 + ((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ)) =
        (Real.pi)⁻¹ * (((k + 1 : ℕ) : ℝ) + h)⁻¹ := by
      simp only [h]; push_cast; field_simp; ring
    have h2 : (q : ℝ) / (Real.pi * ((1 + -((k + 1 : ℕ) : ℤ) * (q : ℤ) : ℤ) : ℝ)) =
        -((Real.pi)⁻¹ * (((k + 1 : ℕ) : ℝ) - h)⁻¹) := by
      simp only [h]; push_cast; field_simp
      rw [one_div, one_div, ← inv_neg]
      congr 1
      ring
    rw [h1, h2]
    simp only [ψ, pow_succ]
    ring
  have hg_sum : Summable (fun k : ℕ => w ((k + 1 : ℕ) : ℤ) + w (-((k + 1 : ℕ) : ℤ))) := by
    have hpos : Summable (fun k : ℕ => w ((k + 1 : ℕ) : ℤ)) :=
      hw_sum.comp_injective (fun a b h => by omega)
    have hneg : Summable (fun k : ℕ => w (-((k + 1 : ℕ) : ℤ))) :=
      hw_sum.comp_injective (fun a b h => by omega)
    exact hpos.add hneg
  have htail_eq : ∑' n : ℕ, (w (n + 1 : ℤ) + w (-(n + 1 : ℤ))) =
      ∑' j : ℕ, (Real.sin (Real.pi / (q : ℝ)) / Real.pi) *
        (ψ ((2 * j + 1 : ℕ) : ℝ) - ψ ((2 * j + 2 : ℕ) : ℝ)) := by
    have hrew : (fun n : ℕ => w (n + 1 : ℤ) + w (-(n + 1 : ℤ))) =
        fun k : ℕ => w ((k + 1 : ℕ) : ℤ) + w (-((k + 1 : ℕ) : ℤ)) := by
      ext k; push_cast; rfl
    rw [hrew, tsum_nat_pair hg_sum]
    refine tsum_congr fun j => ?_
    rw [hpair_eq (2 * j), hpair_eq (2 * j + 1)]
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, heven]; ring
    rw [heven, hodd]
    have hnat2 : ((2 * j + 1 + 1 : ℕ) : ℝ) = ((2 * j + 2 : ℕ) : ℝ) := by norm_cast
    rw [hnat2]
    ring
  have hanti : StrictAntiOn ψ (Set.Ioi h) := strictAntiOn_inv_mul_exp_diff hc hh
  have hterm_pos : ∀ j : ℕ,
      0 < (Real.sin (Real.pi / (q : ℝ)) / Real.pi) *
        (ψ ((2 * j + 1 : ℕ) : ℝ) - ψ ((2 * j + 2 : ℕ) : ℝ)) := by
    intro j
    have hmem1 : ((2 * j + 1 : ℕ) : ℝ) ∈ Set.Ioi h := by
      change h < ((2 * j + 1 : ℕ) : ℝ)
      have h1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * j)
      linarith
    have hmem2 : ((2 * j + 2 : ℕ) : ℝ) ∈ Set.Ioi h := by
      change h < ((2 * j + 2 : ℕ) : ℝ)
      have h2 : (1 : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * j + 1)
      linarith
    have hlt : ((2 * j + 1 : ℕ) : ℝ) < ((2 * j + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * j + 1)
    have hdiff : 0 < ψ ((2 * j + 1 : ℕ) : ℝ) - ψ ((2 * j + 2 : ℕ) : ℝ) :=
      sub_pos.mpr (hanti hmem1 hmem2 hlt)
    exact mul_pos (div_pos hsin_pos Real.pi_pos) hdiff
  have hpair_sum : Summable (fun j : ℕ =>
      (Real.sin (Real.pi / (q : ℝ)) / Real.pi) *
        (ψ ((2 * j + 1 : ℕ) : ℝ) - ψ ((2 * j + 2 : ℕ) : ℝ))) := by
    have h0 : Summable (fun j : ℕ =>
        (w ((2 * j + 1 : ℕ) : ℤ) + w (-((2 * j + 1 : ℕ) : ℤ))) +
        (w ((2 * j + 1 + 1 : ℕ) : ℤ) + w (-((2 * j + 1 + 1 : ℕ) : ℤ)))) := by
      refine (hg_sum.comp_injective (fun a b hab => by dsimp at hab; omega :
          Function.Injective (fun j : ℕ => 2 * j))).add
        (hg_sum.comp_injective (fun a b hab => by dsimp at hab; omega :
          Function.Injective (fun j : ℕ => 2 * j + 1)))
    refine h0.congr fun j => ?_
    rw [hpair_eq (2 * j), hpair_eq (2 * j + 1)]
    have heven : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, heven]; ring
    rw [heven, hodd]
    have hnat2 : ((2 * j + 1 + 1 : ℕ) : ℝ) = ((2 * j + 2 : ℕ) : ℝ) := by norm_cast
    rw [hnat2]
    ring
  have htail_pos : 0 < ∑' n : ℕ, (w (n + 1 : ℤ) + w (-(n + 1 : ℤ))) := by
    rw [htail_eq]
    exact hpair_sum.tsum_pos (fun j => (hterm_pos j).le) 0 (hterm_pos 0)
  linarith

/-! ### Multiplicativity of Cosine Bias under BKW Convolutions -/

/-- For any symmetric PMF `p` on `ZMod q`, the complex character expectation `𝔼[θ_q^e]` is real
and equals `fftCosineBias p`. -/
theorem sum_toReal_mul_stdAddChar_of_symm {q : ℕ} [NeZero q] (p : PMF (ZMod q))
    (hp : ∀ e : ZMod q, p (-e) = p e) :
    ∑ e : ZMod q, ((p e).toReal : ℂ) * ZMod.stdAddChar e = (fftCosineBias p : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, fftCosineBias_eq_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.re_ofReal_mul]
  · rw [Complex.im_sum, Complex.ofReal_im]
    have hneg : ∑ e : ZMod q, (((p e).toReal : ℂ) * ZMod.stdAddChar e).im =
        -(∑ e : ZMod q, (((p e).toReal : ℂ) * ZMod.stdAddChar e).im) := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.neg (ZMod q))]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Equiv.neg_apply, Complex.im_ofReal_mul, hp, stdAddChar_neg_im, mul_neg]
    linarith

/-- Cosine bias of the sum of two independent symmetric `ZMod q`-valued distributions multiplies. -/
theorem fftCosineBias_addPMF_of_symm {q : ℕ} [NeZero q] (p₁ p₂ : PMF (ZMod q))
    (h₁ : ∀ x, p₁ (-x) = p₁ x) (h₂ : ∀ y, p₂ (-y) = p₂ y) :
    fftCosineBias (addPMF p₁ p₂) = fftCosineBias p₁ * fftCosineBias p₂ := by
  have hsymm : ∀ z, addPMF p₁ p₂ (-z) = addPMF p₁ p₂ z := addPMF_neg p₁ p₂ h₁ h₂
  have hC : ((fftCosineBias (addPMF p₁ p₂) : ℝ) : ℂ) =
      ((fftCosineBias p₁ * fftCosineBias p₂ : ℝ) : ℂ) := by
    rw [← sum_toReal_mul_stdAddChar_of_symm (addPMF p₁ p₂) hsymm, Complex.ofReal_mul,
      ← sum_toReal_mul_stdAddChar_of_symm p₁ h₁, ← sum_toReal_mul_stdAddChar_of_symm p₂ h₂]
    have hconv : ∀ z : ZMod q,
        ((addPMF p₁ p₂ z).toReal : ℂ) =
          ∑ x : ZMod q, ((p₁ x).toReal : ℂ) * ((p₂ (z - x)).toReal : ℂ) := by
      intro z
      rw [addPMF_eq_bind, PMF.bind_apply, tsum_fintype]
      have hmap : ∀ x : ZMod q,
          (p₂.map fun y => x + y) z = p₂ (z - x) := by
        intro x
        rw [PMF.map_apply, tsum_eq_single (z - x)]
        · simp
        · intro y hy
          rw [ite_eq_right]
          intro hz
          exact absurd (eq_sub_of_add_eq' hz.symm) hy
      simp_rw [hmap]
      rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul]
      push_cast
      rfl
    simp_rw [hconv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun y _ => y - x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun y _ => ⟨y + x, Finset.mem_univ _, by ring⟩)
      (fun y _ => ?_)
    have hchar : ZMod.stdAddChar y = ZMod.stdAddChar x * ZMod.stdAddChar (y - x) := by
      rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    rw [hchar]
    ring
  exact Complex.ofReal_injective hC

/-- After `t` plain BKW steps on independent samples from a symmetric error distribution `D`,
the cosine bias raises to the `2^t`-th power (`arXiv:2102.02126`, Section 4.2). -/
theorem fftCosineBias_iteratedAddPMF_of_symm {q : ℕ} [NeZero q] (t : ℕ) (D : PMF (ZMod q))
    (hD : ∀ x, D (-x) = D x) :
    fftCosineBias (iteratedAddPMF t D) = (fftCosineBias D) ^ (2 ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iteratedAddPMF_succ,
      fftCosineBias_addPMF_of_symm _ _ (iteratedAddPMF_neg t D hD) (iteratedAddPMF_neg t D hD),
      ih, pow_succ, pow_mul, sq]

/-- Exact lower bound on the `t`-step BKW cosine bias for rounded Gaussian noise `Ψ̄_{σ, q}`
(`arXiv:2102.02126`, Sections 4.2–4.3, `eq:SamplesTheory` & `eq:SamplesLimHypTheory`):
`((q / π) sin(π / q) exp(-2 π² σ² / q²))^{2^t} ≤ fftCosineBias (iteratedAddPMF t Ψ̄_{σ, q})`. -/
theorem fftBiasLowerBound_pow_le_iteratedAddPMF {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (hq : 3 ≤ q) (t : ℕ) :
    (fftBiasLowerBound σ q) ^ (2 ^ t) ≤
      fftCosineBias (iteratedAddPMF t (roundedGaussianPMF σ hσ q)) := by
  rw [fftCosineBias_iteratedAddPMF_of_symm t _ (roundedGaussianPMF_neg hσ q)]
  have hpos : 0 ≤ fftBiasLowerBound σ q := (fftBiasLowerBound_pos σ (by omega)).le
  have hlt : fftBiasLowerBound σ q < fftCosineBias (roundedGaussianPMF σ hσ q) :=
    fftBiasLowerBound_lt_fftCosineBias hσ hq
  exact pow_le_pow_left₀ hpos hlt.le (2 ^ t)

/-! ### Appendix A: High-Noise Cosine Approximation of `log(q · Pr_{Ψ̄_{σ, q}}(e))` -/

/-- Higher-harmonic remainder of `q · Pr_{Ψ̄_{σ, q}}(e)` beyond its fundamental cosine
`1 + 2 c₁(σ, q) cos(2π e / q)`. -/
noncomputable def roundedGaussianCosineRemainder (σ : ℝ) (q : ℕ) [NeZero q] (e : ZMod q) : ℝ :=
  (q : ℝ) * roundedGaussianProb σ q e - (1 + 2 * fftBiasLowerBound σ q * (ZMod.stdAddChar e).re)

/-- Explicit exponential upper bound on the higher-harmonic remainder (`r ≥ 2` terms):
`|q · Pr_{Ψ̄_{σ, q}}(e) - (1 + 2 c₁(σ, q) cos(2π e / q))| ≤ 2 r⁴ / (1 - r⁴)`,
where `r = exp(-2 π² σ² / q²)`. -/
theorem abs_roundedGaussianCosineRemainder_le {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q) :
    let r := Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2)
    |roundedGaussianCosineRemainder σ q e| ≤ 2 * r ^ 4 / (1 - r ^ 4) := by
  intro r
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hpos : 0 < 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by positivity
    linarith [show -2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 =
      -(2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2) by ring]
  have hr4_lt : r ^ 4 < 1 := by
    have h1 : r ^ 4 ≤ r := by
      have hpow : r ^ 4 = r * r ^ 3 := by ring
      nlinarith [pow_nonneg hr_pos.le 3, pow_le_one₀ hr_pos.le hr_lt.le (n := 3)]
    linarith
  have hrem_eq : roundedGaussianCosineRemainder σ q e =
      2 * ∑' n : ℕ, roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
        Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ)) := by
    unfold roundedGaussianCosineRemainder
    rw [mul_roundedGaussianProb_eq_one_add_cos_add_tail hσ e]
    ring
  rw [hrem_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm_le : ∀ n : ℕ,
      |roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
          Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))| ≤
        (r ^ 4) ^ (n + 1) := by
    intro n
    rw [abs_mul]
    have h1 := abs_roundedGaussianFourierCoeff_le σ (q := q) ((n + 2 : ℕ) : ℤ)
    have h2 := Real.abs_cos_le_one (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))
    have h3 : |roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ)| *
        |Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))| ≤
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2 / (q : ℝ) ^ 2) := by
      calc
        _ ≤ Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2 / (q : ℝ) ^ 2) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _)
        _ = _ := mul_one _
    refine h3.trans ?_
    have hr_pow : (r ^ 4) ^ (n + 1) =
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (4 * ((n + 1 : ℕ) : ℝ)) / (q : ℝ) ^ 2) := by
      simp only [r, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hr_pow]
    apply Real.exp_le_exp.mpr
    have hsq : (4 * ((n + 1 : ℕ) : ℝ)) ≤ (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hfac : 0 ≤ 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by positivity
    have hmul : 2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (4 * ((n + 1 : ℕ) : ℝ)) ≤
        2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hfac
    linarith [show -2 * Real.pi ^ 2 * σ ^ 2 * (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2 / (q : ℝ) ^ 2 =
        -(2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (((n + 2 : ℕ) : ℤ) : ℝ) ^ 2) by ring,
      show -2 * Real.pi ^ 2 * σ ^ 2 * (4 * ((n + 1 : ℕ) : ℝ)) / (q : ℝ) ^ 2 =
        -(2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 * (4 * ((n + 1 : ℕ) : ℝ))) by ring]
  have hgeom : Summable (fun n : ℕ => (r ^ 4) ^ (n + 1)) := by
    have h := (summable_geometric_of_lt_one (pow_nonneg hr_pos.le 4) hr4_lt).mul_left (r ^ 4)
    refine h.congr fun n => ?_
    exact (pow_succ' (r ^ 4) n).symm
  have hsum_abs : Summable (fun n : ℕ =>
      |roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
        Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hgeom
  have htsum_abs : |∑' n : ℕ, roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
      Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))| ≤
      ∑' n : ℕ, (r ^ 4) ^ (n + 1) := by
    calc
      _ ≤ ∑' n : ℕ, |roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
            Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (e.valMinAbs : ℝ) / (q : ℝ))| := by
          have hnorm_sum : Summable (fun n : ℕ =>
              ‖roundedGaussianFourierCoeff σ q ((n + 2 : ℕ) : ℤ) *
                Real.cos (2 * Real.pi * ((n + 2 : ℕ) : ℝ) *
                  (e.valMinAbs : ℝ) / (q : ℝ))‖) := by
            simpa only [Real.norm_eq_abs] using hsum_abs
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (r ^ 4) ^ (n + 1) := hsum_abs.tsum_le_tsum hterm_le hgeom
  have hgeom_val : ∑' n : ℕ, (r ^ 4) ^ (n + 1) = r ^ 4 / (1 - r ^ 4) := by
    have hrew : (fun n : ℕ => (r ^ 4) ^ (n + 1)) = fun n : ℕ => r ^ 4 * (r ^ 4) ^ n := by
      ext n; rw [pow_succ']
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr_pos.le 4) hr4_lt,
      div_eq_mul_inv]
  rw [hgeom_val] at htsum_abs
  linarith [mul_le_mul_of_nonneg_left htsum_abs (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * (r ^ 4 / (1 - r ^ 4)) = 2 * r ^ 4 / (1 - r ^ 4) by ring]

/-- Elementary log-linearization error bound: for `|u| ≤ 1/2`, `|log(1 + u) - u| ≤ 2 u²`. -/
theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith
  have hupper : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos h1u_pos
    linarith
  have hlower : u / (1 + u) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at h
    have halg : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
    linarith
  have hdiff : u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
    have h1 : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp; ring
    have h2 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]
  exact ⟨by linarith, by nlinarith [sq_nonneg u]⟩

/-- Quantitative cosine approximation of `log(q · Pr_{Ψ̄_{σ, q}}(e))` (`arXiv:2102.02126`,
Appendix A, `sec:FFTisOptimal`): whenever `2 c₁(σ, q) + R ≤ 1 / 2` where
`c₁ = fftBiasLowerBound σ q` and `R = 2 r⁴ / (1 - r⁴)` (`r = exp(-2 π² σ² / q²)`),
`|log(q · Pr_{Ψ̄_{σ, q}}(e)) - 2 c₁ cos(2π e / q)| ≤ R + 2 (2 c₁ + R)²`. -/
theorem abs_log_mul_roundedGaussianProb_sub_cos_le {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q)
    (hsmall :
      let r := Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2)
      2 * fftBiasLowerBound σ q + 2 * r ^ 4 / (1 - r ^ 4) ≤ 1 / 2) :
    let r := Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2)
    let c₁ := fftBiasLowerBound σ q
    let R := 2 * r ^ 4 / (1 - r ^ 4)
    |Real.log ((q : ℝ) * roundedGaussianProb σ q e) - 2 * c₁ * (ZMod.stdAddChar e).re| ≤
      R + 2 * (2 * c₁ + R) ^ 2 := by
  intro r c₁ R
  set u := 2 * c₁ * (ZMod.stdAddChar e).re + roundedGaussianCosineRemainder σ q e
  have hq_eq : (q : ℝ) * roundedGaussianProb σ q e = 1 + u := by
    simp only [u, roundedGaussianCosineRemainder]
    ring
  have hrem := abs_roundedGaussianCosineRemainder_le hσ e
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hc₁_nn : 0 ≤ c₁ := by
    rw [show c₁ = fftBiasLowerBound σ q from rfl, fftBiasLowerBound_eq]
    have hsin : 0 ≤ Real.sin (Real.pi / (q : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
        exact (div_le_iff₀ hq_pos).mpr (by nlinarith [Real.pi_pos])
    positivity
  have hu_le : |u| ≤ 2 * c₁ + R := by
    calc
      |u| ≤ |2 * c₁ * (ZMod.stdAddChar e).re| + |roundedGaussianCosineRemainder σ q e| :=
            abs_add_le _ _
      _ = 2 * c₁ * |(ZMod.stdAddChar e).re| + |roundedGaussianCosineRemainder σ q e| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * c₁ * 1 + R := by
            gcongr
            exact abs_stdAddChar_re_le_one e
      _ = 2 * c₁ + R := by ring
  have hu_half : |u| ≤ 1 / 2 := hu_le.trans hsmall
  have hlog := abs_log_one_add_sub_le hu_half
  have hsplit : Real.log ((q : ℝ) * roundedGaussianProb σ q e) - 2 * c₁ * (ZMod.stdAddChar e).re =
      (Real.log (1 + u) - u) + roundedGaussianCosineRemainder σ q e := by
    rw [hq_eq]
    simp only [u]
    ring
  rw [hsplit]
  calc
    |(Real.log (1 + u) - u) + roundedGaussianCosineRemainder σ q e|
        ≤ |Real.log (1 + u) - u| + |roundedGaussianCosineRemainder σ q e| := abs_add_le _ _
    _ ≤ 2 * u ^ 2 + R := add_le_add hlog hrem
    _ ≤ 2 * (2 * c₁ + R) ^ 2 + R := by
          have hsq : u ^ 2 ≤ (2 * c₁ + R) ^ 2 := by
            rw [← sq_abs u]
            exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
          linarith
    _ = R + 2 * (2 * c₁ + R) ^ 2 := by ring

/-- Uniform relative convergence of `log(q · Pr_{Ψ̄_{σ, q}}(e)) / (2 c₁(σ, q))` to
`cos(2π e / q)` as the noise level `σ → ∞` for any fixed modulus `q ≥ 3`
(`arXiv:2102.02126`, Appendix A, `sec:FFTisOptimal`). -/
theorem exists_sigma_abs_normalized_log_sub_cos_le {q : ℕ} [NeZero q] (hq : 3 ≤ q) {η : ℝ}
    (hη : 0 < η) :
    ∃ σ₀ > 0, ∀ {σ : ℝ}, σ₀ ≤ σ → ∀ e : ZMod q,
      |Real.log ((q : ℝ) * roundedGaussianProb σ q e) / (2 * fftBiasLowerBound σ q) -
          (ZMod.stdAddChar e).re| ≤ η := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set s : ℝ := (q : ℝ) / Real.pi * Real.sin (Real.pi / (q : ℝ))
  have hs_pos : 0 < s := by
    have hsin : 0 < Real.sin (Real.pi / (q : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        exact (div_lt_iff₀ hqR).mpr (by nlinarith [Real.pi_pos])
    positivity
  have hs_le : s ≤ 1 := by
    have hsin := Real.sin_le (by positivity : 0 ≤ Real.pi / (q : ℝ))
    have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (q : ℝ) / Real.pi)
    have h1 : (q : ℝ) / Real.pi * (Real.pi / (q : ℝ)) = 1 := by
      field_simp [Real.pi_pos.ne', hqR.ne']
    linarith
  -- Choose a small threshold δ ∈ (0, 1/8) for r = exp(-2 π² σ² / q²)
  set δ : ℝ := min (1 / 8) (η * s / 64)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_eta_s : δ ≤ η * s / 64 := min_le_right _ _
  -- Pick σ₀ large enough that exp(-2 π² σ₀² / q²) ≤ δ
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
  set σ₀ : ℝ := Real.sqrt (-(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2)) + 1
  have hσ₀_pos : 0 < σ₀ := by positivity
  refine ⟨σ₀, hσ₀_pos, fun {σ} hσ e => ?_⟩
  have hσ_pos : 0 < σ := hσ₀_pos.trans_le hσ
  set r : ℝ := Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_δ : r ≤ δ := by
    have harg_le : -2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 ≤ Real.log δ := by
      have hsq_ge : -(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2) ≤ σ ^ 2 := by
        have hsqrt_le : Real.sqrt (-(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2)) ≤ σ := by
          linarith
        have hnn : 0 ≤ -(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2) := by
          have hneg : 0 ≤ -Real.log δ := by linarith
          have hdiv : 0 ≤ (q : ℝ) ^ 2 * (-Real.log δ) / (2 * Real.pi ^ 2) := by positivity
          convert hdiv using 1
          ring
        calc
          -(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2)
              = (Real.sqrt (-(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2))) ^ 2 :=
                (Real.sq_sqrt hnn).symm
          _ ≤ σ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hmul : 2 * Real.pi ^ 2 / (q : ℝ) ^ 2 *
          (-(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2)) ≤
          2 * Real.pi ^ 2 / (q : ℝ) ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      have hsimp : 2 * Real.pi ^ 2 / (q : ℝ) ^ 2 *
          (-(q : ℝ) ^ 2 * Real.log δ / (2 * Real.pi ^ 2)) = -Real.log δ := by
        field_simp [Real.pi_pos.ne', hqR.ne']
      rw [hsimp] at hmul
      have hrew : 2 * Real.pi ^ 2 / (q : ℝ) ^ 2 * σ ^ 2 =
          2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 := by ring
      have hneg_rew : -2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2 =
          -(2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2) := by ring
      linarith
    calc
      r ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr harg_le
      _ = δ := Real.exp_log hδ_pos
  have hr_le_eighth : r ≤ 1 / 8 := hr_le_δ.trans hδ_le_eighth
  have hc₁_eq : fftBiasLowerBound σ q = s * r := fftBiasLowerBound_eq σ q
  have hc₁_pos : 0 < fftBiasLowerBound σ q := fftBiasLowerBound_pos σ (by omega)
  have hr4_le : r ^ 4 ≤ r / 2 := by
    have hr2 : r ^ 2 ≤ 1 / 64 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 2 := by nlinarith
    nlinarith
  have h1mr4 : 1 / 2 ≤ 1 - r ^ 4 := by nlinarith
  set R : ℝ := 2 * r ^ 4 / (1 - r ^ 4)
  have hR_le_4r4 : R ≤ 4 * r ^ 4 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - r ^ 4)]
    nlinarith [pow_nonneg hr_pos.le 4]
  have hR_le_2r : R ≤ 2 * r := by linarith
  have hsmall : 2 * fftBiasLowerBound σ q + R ≤ 1 / 2 := by
    rw [hc₁_eq]
    have hsr : s * r ≤ r := mul_le_of_le_one_left hr_pos.le hs_le
    linarith
  have hbound := abs_log_mul_roundedGaussianProb_sub_cos_le hσ_pos e hsmall
  have hBpos : 0 < 2 * fftBiasLowerBound σ q := by positivity
  have hdiv :
      |Real.log ((q : ℝ) * roundedGaussianProb σ q e) / (2 * fftBiasLowerBound σ q) -
          (ZMod.stdAddChar e).re| =
      |Real.log ((q : ℝ) * roundedGaussianProb σ q e) -
          2 * fftBiasLowerBound σ q * (ZMod.stdAddChar e).re| / (2 * fftBiasLowerBound σ q) := by
    have heq : Real.log ((q : ℝ) * roundedGaussianProb σ q e) / (2 * fftBiasLowerBound σ q) -
        (ZMod.stdAddChar e).re =
        (Real.log ((q : ℝ) * roundedGaussianProb σ q e) -
          2 * fftBiasLowerBound σ q * (ZMod.stdAddChar e).re) / (2 * fftBiasLowerBound σ q) := by
      field_simp [hBpos.ne']
    rw [heq, abs_div, abs_of_pos hBpos]
  rw [hdiv]
  have hstep : (R + 2 * (2 * fftBiasLowerBound σ q + R) ^ 2) / (2 * fftBiasLowerBound σ q) ≤ η := by
    rw [div_le_iff₀ hBpos, hc₁_eq]
    have hr3_le_δ : r ^ 3 ≤ δ := by
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith
      have hr3_le : r ^ 3 ≤ r := by
        have hmul := mul_le_mul_of_nonneg_left hr2_le hr_pos.le
        simpa [pow_succ'] using hmul
      exact hr3_le.trans hr_le_δ
    have h4δ_le : 4 * δ ≤ η * s := by linarith
    have h32δ_le : 32 * δ ≤ η * s := by linarith
    have hpart1 : R ≤ s * r * η := by
      calc
        R ≤ 4 * r ^ 4 := hR_le_4r4
        _ = 4 * r * r ^ 3 := by ring
        _ ≤ 4 * r * δ := mul_le_mul_of_nonneg_left hr3_le_δ (by positivity)
        _ = r * (4 * δ) := by ring
        _ ≤ r * (η * s) := mul_le_mul_of_nonneg_left h4δ_le hr_pos.le
        _ = s * r * η := by ring
    have hpart2 : 2 * (2 * (s * r) + R) ^ 2 ≤ s * r * η := by
      have hsr : s * r ≤ r := mul_le_of_le_one_left hr_pos.le hs_le
      have hsum_le : 2 * (s * r) + R ≤ 4 * r := by linarith
      have hsum_nn : 0 ≤ 2 * (s * r) + R := by positivity
      have hsq : (2 * (s * r) + R) ^ 2 ≤ (4 * r) ^ 2 :=
        pow_le_pow_left₀ hsum_nn hsum_le 2
      have hr2_le : r ^ 2 ≤ r * δ := by
        simpa [sq] using mul_le_mul_of_nonneg_left hr_le_δ hr_pos.le
      calc
        2 * (2 * (s * r) + R) ^ 2 ≤ 2 * (4 * r) ^ 2 := by linarith
        _ = 32 * r ^ 2 := by ring
        _ ≤ 32 * (r * δ) := mul_le_mul_of_nonneg_left hr2_le (by norm_num)
        _ = r * (32 * δ) := by ring
        _ ≤ r * (η * s) := mul_le_mul_of_nonneg_left h32δ_le hr_pos.le
        _ = s * r * η := by ring
    linarith
  exact (div_le_div_of_nonneg_right hbound hBpos.le).trans hstep

end Papers.arxiv_2102_02126
