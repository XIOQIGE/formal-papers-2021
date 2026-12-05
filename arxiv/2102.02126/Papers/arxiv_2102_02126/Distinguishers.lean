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

public import Papers.arxiv_2102_02126.BKW
public import Papers.arxiv_2102_02126.RoundedGaussianFourier
public import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal LLR, FFT, and Pruned FFT Distinguishers for LWE (`arXiv:2102.02126`)

Formalizes Sections 4, 5.1–5.2 (theoretical comparison ratios), and Appendix A of
Qian Guo, Erik Mårtensson, and Paul Stankovski Wagner,
*On the Sample Complexity of solving LWE using BKW-Style Algorithms* (`arXiv:2102.02126`).

## Main results

* `Papers.arxiv_2102_02126.llrDistinguisherScore_eq_sum_mul_card` &
  `llrDistinguisherScore_eq_sum_samples`: exact identities `eq:LLR` (Section 4.1) and
  `eq:LLRsum` (Appendix A) for the optimal log-likelihood ratio distinguisher, plus equivalence
  with maximum likelihood (`llrDistinguisherScore_le_iff_likelihood_le`).
* `Papers.arxiv_2102_02126.fftDistinguisher_eq_sum_neg_sub`,
  `fftDistinguisher_eq_sum_err`, `fftDistinguisher_re_eq_sum_cos`, &
  `fftDistinguisher_one_eq_zmod_dft`: exact identities `eq:FFT`, `eq:FFTsum`, and
  `eq:FFTsumRealPart`, and connection to Mathlib's `ZMod.dft`.
* `Papers.arxiv_2102_02126.fft_distinguisher_sample_complexity`: full FFT distinguisher sample
  complexity theorem (`eq:SamplesTheory`, Section 4.2, after Duc–Tramèr–Vaudenay EC'15 Thm. 16).
* `Papers.arxiv_2102_02126.pruned_fft_distinguisher_sample_complexity`: pruned FFT distinguisher
  sample complexity theorem (`eq:SamplesLimHypTheory`, Section 4.3).
* `Papers.arxiv_2102_02126.prunedFFTSampleComplexityBound_lt_fftSampleComplexityBound`,
  `fftSampleComplexityBound_div_pruned`, `pruned_gain_ratio_lt_of_q_lt`,
  `pruned_gain_ratio_lt_of_d_lt`, `log_pow_div_le_mul_log_div`, &
  `prunedFFTTimeCost_lt_fftTimeCost`: strict sample/time complexity improvements and theoretical
  gain-ratio monotonicity (Sections 4.2–4.3 and 5.1–5.2).
* `Papers.arxiv_2102_02126.affine_cosine_maximizer_iff_fft_maximizer`,
  `llr_and_fft_same_maximizer_of_margin`, & `llr_distinguisher_agrees_with_fft_high_noise`:
  high-noise optimality equivalence between the optimal LLR distinguisher and the FFT distinguisher
  (Appendix A, `sec:FFTisOptimal`).
-/

public section

namespace Papers.arxiv_2102_02126

open scoped BigOperators ENNReal NNReal Real

/-! ### Section 4.1 & Appendix A: Optimal LLR Distinguisher Identities -/

/-- Exact identity in `eq:LLR` (`arXiv:2102.02126`, Section 4.1):
`∑_e N(e) log(Pr_D(e) / Pr_{U(0, q - 1)}(e)) = ∑_e N(e) log(q · Pr_D(e))`. -/
theorem llrDistinguisherScore_eq_sum_mul_card {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    llrDistinguisherScore D samples sHat =
      ∑ e : ZMod q, (errorCount samples sHat e : ℝ) * Real.log ((q : ℝ) * (D e).toReal) := by
  rw [llrDistinguisherScore_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_inv_eq_mul, mul_comm]

/-- Rewriting the optimal LLR score `eq:LLR` as a sum over samples `eq:LLRsum`
(`arXiv:2102.02126`, Appendix A):
`∑_e N(e) log(q · Pr_D(e)) = ∑_{j=1}^m log(q · Pr_D(êⱼ))`. -/
theorem llrDistinguisherScore_eq_sum_samples {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    llrDistinguisherScore D samples sHat =
      ∑ j : Fin m,
        Real.log ((q : ℝ) * (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) := by
  rw [llrDistinguisherScore_eq_sum_mul_card]
  have hfiber :
      ∑ j : Fin m,
          Real.log ((q : ℝ) * (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) =
      ∑ e : ZMod q,
        ∑ _j ∈ Finset.univ.filter (fun j : Fin m =>
            (samples j).2 - dotProduct (samples j).1 sHat = e),
          Real.log ((q : ℝ) * (D e).toReal) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin m =>
      (samples j).2 - dotProduct (samples j).1 sHat) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter] at hj
    rw [hj.2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, errorCount_eq_card]

/-- Decomposition of the LLR score into the sample log-likelihood plus the guess-independent
constant `m log q`. -/
theorem llrDistinguisherScore_eq_sum_log_add_const {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (hD : ∀ e : ZMod q, 0 < (D e).toReal)
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    llrDistinguisherScore D samples sHat =
      (∑ j : Fin m, Real.log (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) +
        (m : ℝ) * Real.log (q : ℝ) := by
  rw [llrDistinguisherScore_eq_sum_samples]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hrew : ∀ j : Fin m,
      Real.log ((q : ℝ) * (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) =
        Real.log (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal + Real.log (q : ℝ) := by
    intro j
    rw [Real.log_mul hq (hD _).ne', add_comm]
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Ordering of candidate guesses by the optimal LLR score `eq:LLR` coincides with ordering by
the sample likelihood `∏_{j=1}^m Pr_D(bⱼ - ⟨aⱼ, ŝ⟩)`. -/
theorem llrDistinguisherScore_le_iff_likelihood_le {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (hD : ∀ e : ZMod q, 0 < (D e).toReal)
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (s₁ s₂ : Fin k → ZMod q) :
    llrDistinguisherScore D samples s₁ ≤ llrDistinguisherScore D samples s₂ ↔
      (∏ j : Fin m, (D ((samples j).2 - dotProduct (samples j).1 s₁)).toReal) ≤
        (∏ j : Fin m, (D ((samples j).2 - dotProduct (samples j).1 s₂)).toReal) := by
  rw [llrDistinguisherScore_eq_sum_log_add_const D hD,
    llrDistinguisherScore_eq_sum_log_add_const D hD, add_le_add_iff_right]
  have h1 : 0 < ∏ j : Fin m, (D ((samples j).2 - dotProduct (samples j).1 s₁)).toReal :=
    Finset.prod_pos fun j _ => hD _
  have h2 : 0 < ∏ j : Fin m, (D ((samples j).2 - dotProduct (samples j).1 s₂)).toReal :=
    Finset.prod_pos fun j _ => hD _
  rw [← Real.log_prod (fun j _ => (hD _).ne'), ← Real.log_prod (fun j _ => (hD _).ne'),
    Real.log_le_log_iff h1 h2]

/-! ### Section 4.2 & Appendix A: FFT Distinguisher Identities -/

/-- Exact identity in `eq:FFT` (`arXiv:2102.02126`, Section 4.2):
`f̂(α) = ∑_{x ∈ ZMod q^k} f(x) θ_q^{-⟨x, α⟩} = ∑_{j=1}^m θ_q^{-(⟨aⱼ, α⟩ - bⱼ)}`. -/
theorem fftDistinguisher_eq_sum_neg_sub {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (α : Fin k → ZMod q) :
    fftDistinguisher samples α =
      ∑ j : Fin m, ZMod.stdAddChar (-(dotProduct (samples j).1 α - (samples j).2)) := by
  rw [fftDistinguisher_eq_sum]
  simp_rw [fftSampleTable_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hite : ∀ x : Fin k → ZMod q,
      (if (samples j).1 = x then ZMod.stdAddChar (samples j).2 else 0) *
          ZMod.stdAddChar (-(dotProduct x α)) =
        if x = (samples j).1 then
          ZMod.stdAddChar (samples j).2 * ZMod.stdAddChar (-(dotProduct (samples j).1 α))
        else 0 := by
    intro x
    by_cases hx : x = (samples j).1
    · subst hx; simp
    · have hne : (samples j).1 ≠ x := Ne.symm hx
      simp [hx, hne]
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Rewriting the FFT distinguisher score in terms of candidate errors `êⱼ = bⱼ - ⟨aⱼ, ŝ⟩`
(`arXiv:2102.02126`, Appendix A, `eq:FFTsum`): `f̂(ŝ) = ∑_{j=1}^m θ_q^{êⱼ}`. -/
theorem fftDistinguisher_eq_sum_err {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    fftDistinguisher samples sHat =
      ∑ j : Fin m, ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 sHat) := by
  rw [fftDistinguisher_eq_sum_neg_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- Real part of the FFT distinguisher score (`arXiv:2102.02126`, Appendix A, `eq:FFTsumRealPart`):
`Re(f̂(ŝ)) = ∑_{j=1}^m cos(2π êⱼ / q)`. -/
theorem fftDistinguisher_re_eq_sum_cos {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    (fftDistinguisher samples sHat).re =
      ∑ j : Fin m,
        Real.cos (2 * Real.pi *
          (((samples j).2 - dotProduct (samples j).1 sHat).valMinAbs : ℝ) / (q : ℝ)) := by
  rw [fftDistinguisher_eq_sum_err, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact stdAddChar_re_eq_cos _

/-- Real part of the FFT distinguisher score expressed via `(ZMod.stdAddChar êⱼ).re`. -/
theorem fftDistinguisher_re_eq_sum_stdAddChar_re {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    (fftDistinguisher samples sHat).re =
      ∑ j : Fin m, (ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 sHat)).re := by
  rw [fftDistinguisher_eq_sum_err, Complex.re_sum]

/-- Bridge to Mathlib's `ZMod.dft` in dimension `k = 1`: `fftDistinguisher` coincides with
`ZMod.dft` applied to the 1D sample table `fftSampleTable`. -/
theorem fftDistinguisher_one_eq_zmod_dft {m q : ℕ} [NeZero q]
    (samples : Fin m → (Fin 1 → ZMod q) × ZMod q) (α : Fin 1 → ZMod q) :
    fftDistinguisher samples α =
      ZMod.dft (fun x : ZMod q => fftSampleTable samples (fun _ => x)) (α 0) := by
  rw [fftDistinguisher_eq_sum, ZMod.dft_apply]
  refine Finset.sum_bij (fun x _ => x 0) (fun _ _ => Finset.mem_univ _)
    (fun x _ y _ hxy => by funext i; fin_cases i; exact hxy)
    (fun x _ => ⟨fun _ => x, Finset.mem_univ _, rfl⟩)
    (fun x _ => ?_)
  have hfun : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
  have hdot : dotProduct x α = x 0 * α 0 := by simp [dotProduct]
  rw [hfun, hdot, smul_eq_mul, mul_comm]

/-! ### Sections 4.2–4.3: Hoeffding Analysis & Sample Complexity Theorems -/

/-- Character orthogonality on `ZMod q^k`: for any nonzero `v : Fin k → ZMod q`,
`∑_{a ∈ ZMod q^k} θ_q^{⟨a, v⟩} = 0`. -/
theorem sum_stdAddChar_dotProduct_eq_zero {k q : ℕ} [NeZero q] {v : Fin k → ZMod q}
    (hv : v ≠ 0) :
    ∑ a : Fin k → ZMod q, ZMod.stdAddChar (dotProduct a v) = 0 := by
  have hex : ∃ i : Fin k, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hprod : ∑ a : Fin k → ZMod q, ZMod.stdAddChar (dotProduct a v) =
      ∏ i : Fin k, ∑ x : ZMod q, ZMod.stdAddChar (v i * x) := by
    have hterm : ∀ a : Fin k → ZMod q,
        ZMod.stdAddChar (dotProduct a v) = ∏ i : Fin k, ZMod.stdAddChar (v i * a i) := by
      intro a
      simp only [dotProduct]
      have hmap : ∀ s : Finset (Fin k),
          ZMod.stdAddChar (∑ i ∈ s, a i * v i) = ∏ i ∈ s, ZMod.stdAddChar (v i * a i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih,
            mul_comm (a i)]
      exact hmap Finset.univ
    simp_rw [hterm]
    exact (Fintype.prod_sum (fun i x => ZMod.stdAddChar (v i * x))).symm
  rw [hprod]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [sum_stdAddChar_mul, ite_eq_right hi₀]

/-- Expected shifted FFT score `1 + Re(θ_q^{b - ⟨a, s⟩})` under `lweSamplePMF s χ` for the true
secret `s` equals `1 + fftCosineBias χ`. -/
theorem sum_lweSamplePMF_score_correct {k q : ℕ} [NeZero q] (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) :
    ∑ p : (Fin k → ZMod q) × ZMod q,
      (lweSamplePMF s χ p).toReal * (1 + (ZMod.stdAddChar (p.2 - dotProduct p.1 s)).re) =
      1 + fftCosineBias χ := by
  rw [Fintype.sum_prod_type]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → ZMod q) : ℝ) := by positivity
  have hinner : ∀ a : Fin k → ZMod q,
      ∑ b : ZMod q,
          (lweSamplePMF s χ (a, b)).toReal * (1 + (ZMod.stdAddChar (b - dotProduct a s)).re) =
        (Fintype.card (Fin k → ZMod q) : ℝ)⁻¹ * (1 + fftCosineBias χ) := by
    intro a
    have hrew : ∀ b : ZMod q,
        (lweSamplePMF s χ (a, b)).toReal * (1 + (ZMod.stdAddChar (b - dotProduct a s)).re) =
          (Fintype.card (Fin k → ZMod q) : ℝ)⁻¹ *
            ((χ (b - dotProduct a s)).toReal *
              (1 + (ZMod.stdAddChar (b - dotProduct a s)).re)) := by
      intro b
      rw [lweSamplePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_assoc]
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    have hshift :
        ∑ b : ZMod q, (χ (b - dotProduct a s)).toReal *
            (1 + (ZMod.stdAddChar (b - dotProduct a s)).re) =
        ∑ e : ZMod q, (χ e).toReal * (1 + (ZMod.stdAddChar e).re) := by
      refine Finset.sum_bij (fun b _ => b - dotProduct a s) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun e _ => ⟨e + dotProduct a s, Finset.mem_univ _, by ring⟩)
        (fun _ _ => rfl)
    rw [hshift]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    rw [Cslib.Probability.PMF.sum_toReal, fftCosineBias_eq_sum]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- Expected shifted FFT score `1 + Re(θ_q^{b - ⟨a, α⟩})` under `lweSamplePMF s χ` for any
incorrect guess `α ≠ s` equals `1` (zero cosine bias). -/
theorem sum_lweSamplePMF_score_wrong {k q : ℕ} [NeZero q] (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) {α : Fin k → ZMod q} (hα : α ≠ s) :
    ∑ p : (Fin k → ZMod q) × ZMod q,
      (lweSamplePMF s χ p).toReal * (1 + (ZMod.stdAddChar (p.2 - dotProduct p.1 α)).re) = 1 := by
  have hsum1 : ∑ p : (Fin k → ZMod q) × ZMod q, (lweSamplePMF s χ p).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hsplit :
      ∑ p : (Fin k → ZMod q) × ZMod q,
          (lweSamplePMF s χ p).toReal * (1 + (ZMod.stdAddChar (p.2 - dotProduct p.1 α)).re) =
      (∑ p : (Fin k → ZMod q) × ZMod q, (lweSamplePMF s χ p).toReal) +
        ∑ p : (Fin k → ZMod q) × ZMod q,
          (lweSamplePMF s χ p).toReal * (ZMod.stdAddChar (p.2 - dotProduct p.1 α)).re := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hsplit, hsum1]
  suffices hzero : ∑ p : (Fin k → ZMod q) × ZMod q,
      (lweSamplePMF s χ p).toReal * (ZMod.stdAddChar (p.2 - dotProduct p.1 α)).re = 0 by
    linarith
  have hC : ∑ p : (Fin k → ZMod q) × ZMod q,
      ((lweSamplePMF s χ p).toReal : ℂ) * ZMod.stdAddChar (p.2 - dotProduct p.1 α) = 0 := by
    rw [Fintype.sum_prod_type]
    have hrew : ∀ a : Fin k → ZMod q,
        ∑ b : ZMod q, ((lweSamplePMF s χ (a, b)).toReal : ℂ) *
            ZMod.stdAddChar (b - dotProduct a α) =
          ((Fintype.card (Fin k → ZMod q) : ℝ)⁻¹ : ℂ) *
            ZMod.stdAddChar (dotProduct a (s - α)) *
            ∑ e : ZMod q, ((χ e).toReal : ℂ) * ZMod.stdAddChar e := by
      intro a
      have hterm : ∀ b : ZMod q,
          ((lweSamplePMF s χ (a, b)).toReal : ℂ) * ZMod.stdAddChar (b - dotProduct a α) =
            ((Fintype.card (Fin k → ZMod q) : ℝ)⁻¹ : ℂ) *
              ZMod.stdAddChar (dotProduct a (s - α)) *
              (((χ (b - dotProduct a s)).toReal : ℂ) *
                ZMod.stdAddChar (b - dotProduct a s)) := by
        intro b
        rw [lweSamplePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        push_cast
        have harg : b - dotProduct a α = dotProduct a (s - α) + (b - dotProduct a s) := by
          rw [dotProduct_sub]
          ring
        rw [harg, AddChar.map_add_eq_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun b _ => b - dotProduct a s) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun e _ => ⟨e + dotProduct a s, Finset.mem_univ _, by ring⟩)
        (fun _ _ => rfl)
    simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum]
    have hv : s - α ≠ 0 := sub_ne_zero.mpr hα.symm
    rw [sum_stdAddChar_dotProduct_eq_zero hv, mul_zero, zero_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_ofReal_mul]

/-- Hoeffding lower-tail bound for the true secret `s`:
`Pr[Re(f̂(s)) ≤ m μ / 2] ≤ exp(-m μ² / 8)`, where `μ = fftCosineBias χ ≥ 0`. -/
theorem prob_fft_correct_le_half_mean {m k q : ℕ} [NeZero q] (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) (hμ : 0 ≤ fftCosineBias χ) :
    ((lweSamplesPMF m s χ).toOuterMeasure
      {samples | (fftDistinguisher samples s).re ≤ (m : ℝ) * fftCosineBias χ / 2}).toReal ≤
      Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
  let score : Fin m → (Fin k → ZMod q) × ZMod q → ℝ :=
    fun _ p => 1 + (ZMod.stdAddChar (p.2 - dotProduct p.1 s)).re
  have hscore : ∀ (i : Fin m) (p : (Fin k → ZMod q) × ZMod q),
      p ∈ (lweSamplePMF s χ).support → score i p ∈ Set.Icc (0 : ℝ) 2 := by
    intro _ p _
    have hbd := abs_le.mp (abs_stdAddChar_re_le_one (p.2 - dotProduct p.1 s))
    exact ⟨by linarith, by linarith⟩
  have hε : 0 ≤ (m : ℝ) * fftCosineBias χ / 2 := by positivity
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub
    (p := fun _ : Fin m => lweSamplePMF s χ) score (bound := 2) (ε := (m : ℝ) * fftCosineBias χ / 2)
    (by norm_num) hscore hε
  have hmean : ∑ _i : Fin m, ∑ p : (Fin k → ZMod q) × ZMod q,
      (lweSamplePMF s χ p).toReal * score _i p = (m : ℝ) * (1 + fftCosineBias χ) := by
    simp_rw [score, sum_lweSamplePMF_score_correct, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hevent :
      {samples : Fin m → (Fin k → ZMod q) × ZMod q |
        (fftDistinguisher samples s).re ≤ (m : ℝ) * fftCosineBias χ / 2} =
      {outcome | ∑ i : Fin m, score i (outcome i) ≤
        (∑ i : Fin m, ∑ p, (lweSamplePMF s χ p).toReal * score i p) -
          (m : ℝ) * fftCosineBias χ / 2} := by
    ext samples
    simp only [Set.mem_ofPred_eq, hmean]
    have hsum : ∑ i : Fin m, score i (samples i) = (m : ℝ) + (fftDistinguisher samples s).re := by
      simp only [score, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, fftDistinguisher_re_eq_sum_stdAddChar_re]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [lweSamplesPMF_eq_pi, hevent]
  refine hhoeff.trans ?_
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    apply le_of_eq
    congr 1
    field_simp [hmR.ne']
    ring

/-- Hoeffding upper-tail bound for any wrong guess `α ≠ s`:
`Pr[m μ / 2 ≤ Re(f̂(α))] ≤ exp(-m μ² / 8)`, where `μ = fftCosineBias χ ≥ 0`. -/
theorem prob_fft_wrong_ge_half_mean {m k q : ℕ} [NeZero q] (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) {α : Fin k → ZMod q} (hα : α ≠ s) (hμ : 0 ≤ fftCosineBias χ) :
    ((lweSamplesPMF m s χ).toOuterMeasure
      {samples | (m : ℝ) * fftCosineBias χ / 2 ≤ (fftDistinguisher samples α).re}).toReal ≤
      Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
  let score : Fin m → (Fin k → ZMod q) × ZMod q → ℝ :=
    fun _ p => 1 + (ZMod.stdAddChar (p.2 - dotProduct p.1 α)).re
  have hscore : ∀ (i : Fin m) (p : (Fin k → ZMod q) × ZMod q),
      p ∈ (lweSamplePMF s χ).support → score i p ∈ Set.Icc (0 : ℝ) 2 := by
    intro _ p _
    have hbd := abs_le.mp (abs_stdAddChar_re_le_one (p.2 - dotProduct p.1 α))
    exact ⟨by linarith, by linarith⟩
  have hε : 0 ≤ (m : ℝ) * fftCosineBias χ / 2 := by positivity
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
    (p := fun _ : Fin m => lweSamplePMF s χ) score (bound := 2) (ε := (m : ℝ) * fftCosineBias χ / 2)
    (by norm_num) hscore hε
  have hmean : ∑ _i : Fin m, ∑ p : (Fin k → ZMod q) × ZMod q,
      (lweSamplePMF s χ p).toReal * score _i p = (m : ℝ) := by
    simp_rw [score, sum_lweSamplePMF_score_wrong s χ hα, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hevent :
      {samples : Fin m → (Fin k → ZMod q) × ZMod q |
        (m : ℝ) * fftCosineBias χ / 2 ≤ (fftDistinguisher samples α).re} =
      {outcome | (∑ i : Fin m, ∑ p, (lweSamplePMF s χ p).toReal * score i p) +
          (m : ℝ) * fftCosineBias χ / 2 ≤ ∑ i : Fin m, score i (outcome i)} := by
    ext samples
    simp only [Set.mem_ofPred_eq, hmean]
    have hsum : ∑ i : Fin m, score i (samples i) = (m : ℝ) + (fftDistinguisher samples α).re := by
      simp only [score, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, fftDistinguisher_re_eq_sum_stdAddChar_re]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [lweSamplesPMF_eq_pi, hevent]
  refine hhoeff.trans ?_
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    apply le_of_eq
    congr 1
    field_simp [hmR.ne']
    ring

/-- Union-bound failure probability estimate for the FFT distinguisher over any hypothesis subset
`H ⊆ ZMod q^k` containing `s`:
`Pr[∃ α ∈ H, α ≠ s ∧ Re(f̂(s)) ≤ Re(f̂(α))] ≤ |H| · exp(-m μ² / 8)`. -/
theorem fft_distinguisher_failure_prob_le_card_mul_exp {m k q : ℕ} [NeZero q]
    (s : Fin k → ZMod q) (χ : PMF (ZMod q)) (H : Finset (Fin k → ZMod q)) (hs : s ∈ H)
    (hμ : 0 ≤ fftCosineBias χ) :
    ((lweSamplesPMF m s χ).toOuterMeasure
      {samples | ∃ α ∈ H, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤
      (H.card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
  let P := lweSamplesPMF m s χ
  let E_s : Set (Fin m → (Fin k → ZMod q) × ZMod q) :=
    {samples | (fftDistinguisher samples s).re ≤ (m : ℝ) * fftCosineBias χ / 2}
  let E_wrong : (Fin k → ZMod q) → Set (Fin m → (Fin k → ZMod q) × ZMod q) :=
    fun α => {samples | (m : ℝ) * fftCosineBias χ / 2 ≤ (fftDistinguisher samples α).re}
  have hsub :
      {samples | ∃ α ∈ H, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re} ⊆
      E_s ∪ ⋃ α ∈ H.erase s, E_wrong α := by
    intro samples hfail
    rcases hfail with ⟨α, hαH, hαne, hle⟩
    by_cases hlow : (fftDistinguisher samples s).re ≤ (m : ℝ) * fftCosineBias χ / 2
    · exact Or.inl hlow
    · refine Or.inr ?_
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨α, Finset.mem_erase.mpr ⟨hαne, hαH⟩, ?_⟩
      change (m : ℝ) * fftCosineBias χ / 2 ≤ (fftDistinguisher samples α).re
      linarith
  have hmono : P.toOuterMeasure
      {samples | ∃ α ∈ H, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re} ≤
      P.toOuterMeasure E_s + ∑ α ∈ H.erase s, P.toOuterMeasure (E_wrong α) := by
    calc
      P.toOuterMeasure _ ≤ P.toOuterMeasure (E_s ∪ ⋃ α ∈ H.erase s, E_wrong α) :=
        P.toOuterMeasure.mono hsub
      _ ≤ P.toOuterMeasure E_s + P.toOuterMeasure (⋃ α ∈ H.erase s, E_wrong α) :=
        MeasureTheory.measure_union_le _ _
      _ ≤ P.toOuterMeasure E_s + ∑ α ∈ H.erase s, P.toOuterMeasure (E_wrong α) :=
        add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le _ _)
  have hne_top_any : ∀ S : Set (Fin m → (Fin k → ZMod q) × ZMod q), P.toOuterMeasure S ≠ ⊤ := by
    intro S
    have hle : P.toOuterMeasure S ≤ P.toOuterMeasure Set.univ :=
      P.toOuterMeasure.mono (Set.subset_univ S)
    have huniv : P.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ]
      exact P.tsum_coe
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq huniv)
  have hne_top_s : P.toOuterMeasure E_s ≠ ⊤ := hne_top_any E_s
  have hne_top_wrong : ∀ α ∈ H.erase s, P.toOuterMeasure (E_wrong α) ≠ ⊤ := fun α _ =>
    hne_top_any (E_wrong α)
  have hne_top_sum : (∑ α ∈ H.erase s, P.toOuterMeasure (E_wrong α)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hne_top_wrong
  have htoReal : (P.toOuterMeasure
      {samples | ∃ α ∈ H, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤
      (P.toOuterMeasure E_s).toReal +
        ∑ α ∈ H.erase s, (P.toOuterMeasure (E_wrong α)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_top_s, hne_top_sum⟩) hmono
    rw [ENNReal.toReal_add hne_top_s hne_top_sum, ENNReal.toReal_sum hne_top_wrong] at h1
    exact h1
  have hsum_wrong : ∑ α ∈ H.erase s, (P.toOuterMeasure (E_wrong α)).toReal ≤
      ((H.erase s).card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
    calc
      ∑ α ∈ H.erase s, (P.toOuterMeasure (E_wrong α)).toReal
          ≤ ∑ _α ∈ H.erase s, Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) :=
            Finset.sum_le_sum fun α hα =>
              prob_fft_wrong_ge_half_mean s χ (Finset.mem_erase.mp hα).1 hμ
      _ = ((H.erase s).card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (1 : ℝ) + ((H.erase s).card : ℝ) = (H.card : ℝ) := by
    have hnat : 1 + (H.erase s).card = H.card := by
      rw [Finset.card_erase_of_mem hs]
      have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    exact_mod_cast hnat
  calc
    (P.toOuterMeasure _).toReal
        ≤ (P.toOuterMeasure E_s).toReal +
            ∑ α ∈ H.erase s, (P.toOuterMeasure (E_wrong α)).toReal := htoReal
    _ ≤ Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) +
          ((H.erase s).card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) :=
          add_le_add (prob_fft_correct_le_half_mean s χ hμ) hsum_wrong
    _ = (1 + ((H.erase s).card : ℝ)) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by
          ring
    _ = (H.card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) := by rw [hcard]

/-- General subset-pruned FFT sample complexity theorem: for any hypothesis subset `H ⊆ ZMod q^k`
containing `s` and any noise distribution `χ` with cosine bias at least `μ_lb > 0`, taking
`m ≥ 8 ln(|H| / ε) / μ_lb²` independent samples guarantees failure probability at most `ε`. -/
theorem fft_distinguisher_failure_prob_le_of_bias {m k q : ℕ} [NeZero q]
    (s : Fin k → ZMod q) (χ : PMF (ZMod q)) (H : Finset (Fin k → ZMod q)) (hs : s ∈ H)
    {μ_lb ε : ℝ} (hμ_pos : 0 < μ_lb) (hμ_le : μ_lb ≤ fftCosineBias χ) (hε : 0 < ε)
    (hm : 8 * Real.log ((H.card : ℝ) / ε) / μ_lb ^ 2 ≤ (m : ℝ)) :
    ((lweSamplesPMF m s χ).toOuterMeasure
      {samples | ∃ α ∈ H, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤ ε := by
  have hμ_nn : 0 ≤ fftCosineBias χ := hμ_pos.le.trans hμ_le
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hsq : μ_lb ^ 2 ≤ (fftCosineBias χ) ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_le 2
  have hexp_arg : Real.log ((H.card : ℝ) / ε) ≤ (m : ℝ) * (fftCosineBias χ) ^ 2 / 8 := by
    have h1 : 8 * Real.log ((H.card : ℝ) / ε) ≤ (m : ℝ) * μ_lb ^ 2 :=
      (div_le_iff₀ (by positivity : 0 < μ_lb ^ 2)).mp hm
    have h2 : (m : ℝ) * μ_lb ^ 2 ≤ (m : ℝ) * (fftCosineBias χ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
    linarith
  have hexp_le : Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) ≤ ε / (H.card : ℝ) := by
    have hneg : -((m : ℝ) * (fftCosineBias χ) ^ 2) / 8 ≤ Real.log (ε / (H.card : ℝ)) := by
      have hlog_inv : Real.log (ε / (H.card : ℝ)) = -Real.log ((H.card : ℝ) / ε) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      linarith
    calc
      Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8)
          ≤ Real.exp (Real.log (ε / (H.card : ℝ))) := Real.exp_le_exp.mpr hneg
      _ = ε / (H.card : ℝ) := Real.exp_log (div_pos hε hH_pos)
  calc
    ((lweSamplesPMF m s χ).toOuterMeasure _).toReal
        ≤ (H.card : ℝ) * Real.exp (-((m : ℝ) * (fftCosineBias χ) ^ 2) / 8) :=
          fft_distinguisher_failure_prob_le_card_mul_exp s χ H hs hμ_nn
    _ ≤ (H.card : ℝ) * (ε / (H.card : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hH_pos.le
    _ = ε := mul_div_cancel₀ ε hH_pos.ne'

/-- **Full FFT Distinguisher Sample Complexity Theorem** (`arXiv:2102.02126`, Section 4.2,
`eq:SamplesTheory`, after Duc–Tramèr–Vaudenay EC'15 Thm. 16):
after `t` plain BKW steps on independent rounded Gaussian errors `Ψ̄_{σ, q}` (`3 ≤ q`, `σ > 0`),
if `m ≥ 8 ln(q^k / ε) ((q / π) sin(π / q) exp(-2 π² σ² / q²))^{-2^{t+1}}`,
then the FFT distinguisher recovers `s` as the unique strict maximizer of `Re(f̂(α))` over
`ZMod q^k` except with failure probability at most `ε`. -/
theorem fft_distinguisher_sample_complexity {m k q t : ℕ} [NeZero q] (hq : 3 ≤ q)
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (s : Fin k → ZMod q)
    (hm : fftSampleComplexityBound q k t σ ε ≤ (m : ℝ)) :
    ((lweSamplesPMF m s (iteratedAddPMF t (roundedGaussianPMF σ hσ q))).toOuterMeasure
      {samples | ∃ α : Fin k → ZMod q, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤ ε := by
  have hbias_pos : 0 < (fftBiasLowerBound σ q) ^ (2 ^ t) :=
    pow_pos (fftBiasLowerBound_pos σ (by omega)) _
  have hbias_le : (fftBiasLowerBound σ q) ^ (2 ^ t) ≤
      fftCosineBias (iteratedAddPMF t (roundedGaussianPMF σ hσ q)) :=
    fftBiasLowerBound_pow_le_iteratedAddPMF hσ hq t
  have hcard : ((Finset.univ : Finset (Fin k → ZMod q)).card : ℝ) = (q : ℝ) ^ k := by
    rw [Finset.card_univ, card_fullHypotheses]
    push_cast
    rfl
  have hm' : 8 * Real.log (((Finset.univ : Finset (Fin k → ZMod q)).card : ℝ) / ε) /
      ((fftBiasLowerBound σ q) ^ (2 ^ t)) ^ 2 ≤ (m : ℝ) := by
    rw [hcard, ← fftSampleComplexityBound_eq_div]
    exact hm
  have hmain := fft_distinguisher_failure_prob_le_of_bias s
    (iteratedAddPMF t (roundedGaussianPMF σ hσ q)) Finset.univ (Finset.mem_univ s)
    hbias_pos hbias_le hε hm'
  simpa using hmain

/-- **Pruned FFT Distinguisher Sample Complexity Theorem** (`arXiv:2102.02126`, Section 4.3,
`eq:SamplesLimHypTheory`):
limiting each coordinate of the guess to centered magnitude at most `d` (with `2d + 1 ≤ q` and
`s ∈ prunedHypotheses q k d`), if
`m ≥ 8 ln((2d + 1)^k / ε) ((q / π) sin(π / q) exp(-2 π² σ² / q²))^{-2^{t+1}}`,
then the pruned FFT distinguisher recovers `s` as the unique strict maximizer of `Re(f̂(α))` over
`prunedHypotheses q k d` except with failure probability at most `ε`. -/
theorem pruned_fft_distinguisher_sample_complexity {m k q d t : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hd : 2 * d + 1 ≤ q) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {s : Fin k → ZMod q}
    (hs : s ∈ prunedHypotheses q k d)
    (hm : prunedFFTSampleComplexityBound q k d t σ ε ≤ (m : ℝ)) :
    ((lweSamplesPMF m s (iteratedAddPMF t (roundedGaussianPMF σ hσ q))).toOuterMeasure
      {samples | ∃ α ∈ prunedHypotheses q k d, α ≠ s ∧
        (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤ ε := by
  have hbias_pos : 0 < (fftBiasLowerBound σ q) ^ (2 ^ t) :=
    pow_pos (fftBiasLowerBound_pos σ (by omega)) _
  have hbias_le : (fftBiasLowerBound σ q) ^ (2 ^ t) ≤
      fftCosineBias (iteratedAddPMF t (roundedGaussianPMF σ hσ q)) :=
    fftBiasLowerBound_pow_le_iteratedAddPMF hσ hq t
  have hcard : ((prunedHypotheses q k d).card : ℝ) = ((2 * d + 1 : ℕ) : ℝ) ^ k := by
    rw [card_prunedHypotheses hd]
    push_cast
    rfl
  have hm' : 8 * Real.log (((prunedHypotheses q k d).card : ℝ) / ε) /
      ((fftBiasLowerBound σ q) ^ (2 ^ t)) ^ 2 ≤ (m : ℝ) := by
    rw [hcard, ← prunedFFTSampleComplexityBound_eq_div]
    exact hm
  exact fft_distinguisher_failure_prob_le_of_bias s
    (iteratedAddPMF t (roundedGaussianPMF σ hσ q)) (prunedHypotheses q k d) hs
    hbias_pos hbias_le hε hm'

/-! ### Sections 4.2–4.3 & 5.1–5.2: Sample/Time Complexity Improvements & Theoretical Ratios -/

/-- Strict sample complexity improvement of the pruned FFT bound `eq:SamplesLimHypTheory` over
the full FFT bound `eq:SamplesTheory` whenever `2d + 1 < q` and `1 ≤ k`
(`arXiv:2102.02126`, Section 4.3). -/
theorem prunedFFTSampleComplexityBound_lt_fftSampleComplexityBound {q k d t : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hd : 2 * d + 1 < q) {σ ε : ℝ} (hε : 0 < ε) :
    prunedFFTSampleComplexityBound q k d t σ ε < fftSampleComplexityBound q k t σ ε := by
  rw [prunedFFTSampleComplexityBound_eq_div, fftSampleComplexityBound_eq_div]
  have hden : 0 < ((fftBiasLowerBound σ q) ^ (2 ^ t)) ^ 2 :=
    pow_pos (pow_pos (fftBiasLowerBound_pos σ hq) _) 2
  apply div_lt_div_of_pos_right _ hden
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 8)
  have hpow_pos : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) ^ k := by positivity
  have hlt : ((2 * d + 1 : ℕ) : ℝ) ^ k < (q : ℝ) ^ k := by
    exact pow_lt_pow_left₀ (by exact_mod_cast hd) (by positivity) (by omega)
  exact Real.log_lt_log (div_pos hpow_pos hε) (div_lt_div_of_pos_right hlt hε)

/-- Exact theoretical sample-complexity improvement ratio comparing `eq:SamplesTheory` to
`eq:SamplesLimHypTheory` (`arXiv:2102.02126`, Sections 5.1–5.2):
`fftSampleComplexityBound / prunedFFTSampleComplexityBound = ln(q^k / ε) / ln((2d + 1)^k / ε)`. -/
theorem fftSampleComplexityBound_div_pruned {q k d t : ℕ} (hq : 2 ≤ q) {σ ε : ℝ} :
    fftSampleComplexityBound q k t σ ε / prunedFFTSampleComplexityBound q k d t σ ε =
      Real.log ((q : ℝ) ^ k / ε) / Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) := by
  rw [fftSampleComplexityBound_eq_div, prunedFFTSampleComplexityBound_eq_div]
  have hden : (fftBiasLowerBound σ q) ^ (2 ^ t) ≠ 0 :=
    (pow_pos (fftBiasLowerBound_pos σ hq) _).ne'
  field_simp [hden]

/-- Theoretical pruned-FFT gain ratio strictly increases with modulus `q` when `d, k, ε` are held
fixed (`arXiv:2102.02126`, Section 5.2). -/
theorem pruned_gain_ratio_lt_of_q_lt {q₁ q₂ k d : ℕ} (hq₁ : 1 ≤ q₁) (hq : q₁ < q₂)
    (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log ((q₁ : ℝ) ^ k / ε) / Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) <
      Real.log ((q₂ : ℝ) ^ k / ε) / Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) := by
  have hden_pos : 0 < Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) := by
    apply Real.log_pos
    have hpow : (1 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * d)))
    exact (one_lt_div hε0).mpr (by linarith)
  apply div_lt_div_of_pos_right _ hden_pos
  have hpow1_pos : (0 : ℝ) < (q₁ : ℝ) ^ k := by
    have : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
    positivity
  have hpow_lt : (q₁ : ℝ) ^ k < (q₂ : ℝ) ^ k :=
    pow_lt_pow_left₀ (by exact_mod_cast hq) (by positivity) (by omega)
  exact Real.log_lt_log (div_pos hpow1_pos hε0) (div_lt_div_of_pos_right hpow_lt hε0)

/-- Theoretical pruned-FFT gain ratio strictly decreases as the coordinate bound `d` increases
when `q, k, ε` are held fixed (`arXiv:2102.02126`, Section 5.1). -/
theorem pruned_gain_ratio_lt_of_d_lt {q k d₁ d₂ : ℕ} (hq : 1 ≤ q) (hd : d₁ < d₂)
    (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log ((q : ℝ) ^ k / ε) / Real.log (((2 * d₂ + 1 : ℕ) : ℝ) ^ k / ε) <
      Real.log ((q : ℝ) ^ k / ε) / Real.log (((2 * d₁ + 1 : ℕ) : ℝ) ^ k / ε) := by
  have hnum_pos : 0 < Real.log ((q : ℝ) ^ k / ε) := by
    apply Real.log_pos
    have hpow : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hq)
    exact (one_lt_div hε0).mpr (by linarith)
  have hden1_pos : 0 < Real.log (((2 * d₁ + 1 : ℕ) : ℝ) ^ k / ε) := by
    apply Real.log_pos
    have hpow : (1 : ℝ) ≤ ((2 * d₁ + 1 : ℕ) : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (2 * d₁)))
    exact (one_lt_div hε0).mpr (by linarith)
  have hden_lt : Real.log (((2 * d₁ + 1 : ℕ) : ℝ) ^ k / ε) <
      Real.log (((2 * d₂ + 1 : ℕ) : ℝ) ^ k / ε) := by
    have hpow1_pos : (0 : ℝ) < ((2 * d₁ + 1 : ℕ) : ℝ) ^ k := by positivity
    have hbase : ((2 * d₁ + 1 : ℕ) : ℝ) < ((2 * d₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * d₁ + 1 < 2 * d₂ + 1)
    have hpow_lt : ((2 * d₁ + 1 : ℕ) : ℝ) ^ k < ((2 * d₂ + 1 : ℕ) : ℝ) ^ k :=
      pow_lt_pow_left₀ hbase (by positivity) (by omega)
    exact Real.log_lt_log (div_pos hpow1_pos hε0) (div_lt_div_of_pos_right hpow_lt hε0)
  exact div_lt_div_of_pos_left hnum_pos hden1_pos hden_lt

/-- Footnote 3 (`arXiv:2102.02126`, Section 4.2): keeping `k` inside `ln(q^k / ε)` gives a tighter
factor than `k · ln(q / ε)` whenever `1 ≤ k` and `0 < ε ≤ 1`. -/
theorem log_pow_div_le_mul_log_div {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log ((q : ℝ) ^ k / ε) ≤ (k : ℝ) * Real.log ((q : ℝ) / ε) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Real.log_div (pow_pos hqR k).ne' hε0.ne', Real.log_pow,
    Real.log_div hqR.ne' hε0.ne', mul_sub]
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Strict time-complexity comparison between `eq:FFTComplexityPruned` and `eq:FFTComplexity`
(`arXiv:2102.02126`, Sections 4.2–4.3): `m + k q^k log(2d + 1) < m + k q^k log(q)` whenever
`2d + 1 < q` and `1 ≤ k`. -/
theorem prunedFFTTimeCost_lt_fftTimeCost {m k q d : ℕ} (hk : 1 ≤ k) (hd : 2 * d + 1 < q) :
    (m : ℝ) + (k : ℝ) * (q : ℝ) ^ k * Real.log ((2 * d + 1 : ℕ) : ℝ) <
      (m : ℝ) + (k : ℝ) * (q : ℝ) ^ k * Real.log (q : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfac : (0 : ℝ) < (k : ℝ) * (q : ℝ) ^ k := by positivity
  have hlog : Real.log ((2 * d + 1 : ℕ) : ℝ) < Real.log (q : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hd)
  linarith [mul_lt_mul_of_pos_left hlog hfac]

/-! ### Appendix A: High-Noise Optimality Equivalence of LLR and FFT Distinguishers -/

/-- Any positive affine cosine score `∑_{j=1}^m (A cos(2π êⱼ / q) + B)` with `A > 0` induces the
exact same preference order over guesses `ŝ` as `Re(f̂(ŝ))` (`arXiv:2102.02126`, Appendix A,
footnote 6). -/
theorem affine_cosine_maximizer_iff_fft_maximizer {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) {A : ℝ} (hA : 0 < A) (B : ℝ)
    (s₁ s₂ : Fin k → ZMod q) :
    (∑ j : Fin m, (A * (ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 s₁)).re + B)) <
      (∑ j : Fin m, (A * (ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 s₂)).re + B)) ↔
      (fftDistinguisher samples s₁).re < (fftDistinguisher samples s₂).re := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← fftDistinguisher_re_eq_sum_stdAddChar_re]
  constructor <;> intro h
  · have hlt : A * (fftDistinguisher samples s₁).re < A * (fftDistinguisher samples s₂).re := by
      linarith
    exact lt_of_mul_lt_mul_left hlt hA.le
  · have hlt := mul_lt_mul_of_pos_left h hA
    linarith

/-- Quantitative stability theorem comparing the normalized LLR score and the FFT score:
if every residue `e ∈ ZMod q` satisfies
`|log(q · Pr_{Ψ̄_{σ, q}}(e)) / (2 c₁(σ, q)) - cos(2π e / q)| ≤ η`, then for every guess `ŝ`,
`|llrScore(ŝ) / (2 c₁(σ, q)) - Re(f̂(ŝ))| ≤ m η`, so any strict FFT maximizer with margin
`> 2 m η` is simultaneously the unique strict LLR maximizer. -/
theorem llr_and_fft_same_maximizer_of_margin {m k q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ η : ℝ} (hσ : 0 < σ)
    (happrox : ∀ e : ZMod q,
      |Real.log ((q : ℝ) * roundedGaussianProb σ q e) / (2 * fftBiasLowerBound σ q) -
          (ZMod.stdAddChar e).re| ≤ η)
    (samples : Fin m → (Fin k → ZMod q) × ZMod q)
    (H : Finset (Fin k → ZMod q)) {sStar : Fin k → ZMod q}
    (hmargin : ∀ α ∈ H, α ≠ sStar →
      2 * (m : ℝ) * η < (fftDistinguisher samples sStar).re - (fftDistinguisher samples α).re) :
    ∀ α ∈ H, α ≠ sStar →
      llrDistinguisherScore (roundedGaussianPMF σ hσ q) samples α <
        llrDistinguisherScore (roundedGaussianPMF σ hσ q) samples sStar := by
  have hBpos : 0 < 2 * fftBiasLowerBound σ q := by
    have := fftBiasLowerBound_pos σ hq
    positivity
  have hdiff_le : ∀ sHat : Fin k → ZMod q,
      |llrDistinguisherScore (roundedGaussianPMF σ hσ q) samples sHat /
          (2 * fftBiasLowerBound σ q) - (fftDistinguisher samples sHat).re| ≤ (m : ℝ) * η := by
    intro sHat
    rw [llrDistinguisherScore_eq_sum_samples, fftDistinguisher_re_eq_sum_stdAddChar_re,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    calc
      |∑ j : Fin m,
          (Real.log ((q : ℝ) *
              (roundedGaussianPMF σ hσ q ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) /
            (2 * fftBiasLowerBound σ q) -
            (ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 sHat)).re)|
          ≤ ∑ j : Fin m,
              |Real.log ((q : ℝ) *
                  roundedGaussianProb σ q ((samples j).2 - dotProduct (samples j).1 sHat)) /
                (2 * fftBiasLowerBound σ q) -
                (ZMod.stdAddChar ((samples j).2 - dotProduct (samples j).1 sHat)).re| := by
            simp_rw [roundedGaussianPMF_toReal]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, η := Finset.sum_le_sum fun j _ => happrox _
      _ = (m : ℝ) * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  intro α hαH hαne
  have h1 := abs_le.mp (hdiff_le sStar)
  have h2 := abs_le.mp (hdiff_le α)
  have hm := hmargin α hαH hαne
  have hnorm_lt :
      llrDistinguisherScore (roundedGaussianPMF σ hσ q) samples α / (2 * fftBiasLowerBound σ q) <
        llrDistinguisherScore (roundedGaussianPMF σ hσ q) samples sStar /
          (2 * fftBiasLowerBound σ q) := by
    linarith
  exact (div_lt_div_iff_of_pos_right hBpos).mp hnorm_lt

/-- **High-Noise Optimality Equivalence Theorem** (`arXiv:2102.02126`, Appendix A,
`sec:FFTisOptimal`): for any modulus `q ≥ 3`, sample list `samples`, hypothesis subset
`H ⊆ ZMod q^k`, and unique strict maximizer `sStar ∈ H` of the FFT distinguisher score
`Re(f̂(·))`, there exists `σ₀ > 0` such that for every final noise standard deviation `σ_f ≥ σ₀`,
the optimal log-likelihood ratio distinguisher `eq:LLR` selects the exact same unique maximizer
`sStar`. -/
theorem llr_distinguisher_agrees_with_fft_high_noise {m k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (samples : Fin m → (Fin k → ZMod q) × ZMod q)
    (H : Finset (Fin k → ZMod q)) {sStar : Fin k → ZMod q}
    (hmax : ∀ α ∈ H, α ≠ sStar →
      (fftDistinguisher samples α).re < (fftDistinguisher samples sStar).re) :
    ∃ σ₀ > 0, ∀ (σ_f : ℝ) (hσ : 0 < σ_f), σ₀ ≤ σ_f →
      ∀ α ∈ H, α ≠ sStar →
        llrDistinguisherScore (roundedGaussianPMF σ_f hσ q) samples α <
          llrDistinguisherScore (roundedGaussianPMF σ_f hσ q) samples sStar := by
  by_cases hempty : (H.erase sStar).Nonempty
  · let gaps : Finset ℝ :=
      (H.erase sStar).image fun α =>
        (fftDistinguisher samples sStar).re - (fftDistinguisher samples α).re
    have hgaps_ne : gaps.Nonempty := hempty.image _
    set Δ : ℝ := gaps.min' hgaps_ne
    have hΔ_pos : 0 < Δ := by
      have hmem : Δ ∈ gaps := Finset.min'_mem gaps hgaps_ne
      simp only [gaps, Finset.mem_image, Finset.mem_erase] at hmem
      rcases hmem with ⟨α, ⟨hαne, hαH⟩, hαeq⟩
      rw [← hαeq]
      exact sub_pos.mpr (hmax α hαH hαne)
    set η : ℝ := Δ / (2 * ((m : ℝ) + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ := exists_sigma_abs_normalized_log_sub_cos_le hq hη_pos
    refine ⟨σ₀, hσ₀_pos, fun σ_f hσ hge => ?_⟩
    apply llr_and_fft_same_maximizer_of_margin (by omega) hσ (hσ₀ hge) samples H
    intro α hαH hαne
    have hmem : (fftDistinguisher samples sStar).re - (fftDistinguisher samples α).re ∈ gaps :=
      Finset.mem_image.mpr ⟨α, Finset.mem_erase.mpr ⟨hαne, hαH⟩, rfl⟩
    have hΔ_le : Δ ≤ (fftDistinguisher samples sStar).re - (fftDistinguisher samples α).re :=
      Finset.min'_le gaps _ hmem
    have hlt_Δ : 2 * (m : ℝ) * η < Δ := by
      simp only [η]
      have hden : 0 < 2 * ((m : ℝ) + 1) := by positivity
      have hrew : 2 * (m : ℝ) * (Δ / (2 * ((m : ℝ) + 1))) =
          Δ * ((m : ℝ) / ((m : ℝ) + 1)) := by
        field_simp [hden.ne']
      rw [hrew]
      have hfrac : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  · refine ⟨1, zero_lt_one, fun σ_f hσ _ α hαH hαne => ?_⟩
    exact False.elim (hempty ⟨α, Finset.mem_erase.mpr ⟨hαne, hαH⟩⟩)

/-- Every nonzero residue `e ∈ ZMod q` has strictly smaller cosine value
`Re(θ_q^e) < 1 = Re(θ_q^0)`, confirming that the FFT and LLR distinguishers *maximize* (rather
than minimize, cf. the verbal slip on line 633 of Appendix A) the cosine sum (`arXiv:2102.02126`,
Section 4.2 & Appendix A). -/
theorem stdAddChar_re_lt_one_of_ne_zero {q : ℕ} [NeZero q] {e : ZMod q} (he : e ≠ 0) :
    (ZMod.stdAddChar e).re < (ZMod.stdAddChar (0 : ZMod q)).re := by
  have h0 : (ZMod.stdAddChar (0 : ZMod q)).re = 1 := by simp
  rw [h0]
  have hle : (ZMod.stdAddChar e).re ≤ 1 := (abs_le.mp (abs_stdAddChar_re_le_one e)).2
  apply lt_of_le_of_ne hle
  intro hEq
  have hnorm : ‖ZMod.stdAddChar e‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hsq : (ZMod.stdAddChar e).re ^ 2 + (ZMod.stdAddChar e).im ^ 2 = 1 := by
    have hns : Complex.normSq (ZMod.stdAddChar e) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have him : (ZMod.stdAddChar e).im = 0 := by nlinarith
  have hz : ZMod.stdAddChar e = 1 := by
    apply Complex.ext
    · simpa using hEq
    · simpa using him
  have hzero : ZMod.stdAddChar (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _
  exact he (ZMod.injective_stdAddChar (hz.trans hzero.symm))

/-! ### Joint Non-Degenerate Domain Witnesses -/

/-- Non-degenerate concrete witness on `q = 5`, `k = 2`, `d = 1` (`2d + 1 = 3 < 5`), `t = 1`,
`σ = 1`, `ε = 1 / 2`, jointly inhabiting all hypotheses of
`pruned_fft_distinguisher_sample_complexity` and `fft_distinguisher_sample_complexity`. -/
theorem witness_pruned_fft_nonvacuous :
    ∃ (m : ℕ) (s : Fin 2 → ZMod 5),
      3 ≤ 5 ∧ 2 * 1 + 1 ≤ 5 ∧ s ∈ prunedHypotheses 5 2 1 ∧ s ≠ 0 ∧
      prunedFFTSampleComplexityBound 5 2 1 1 1 (1 / 2) ≤ (m : ℝ) ∧
      ((lweSamplesPMF m s (iteratedAddPMF 1 (roundedGaussianPMF 1 zero_lt_one 5))).toOuterMeasure
        {samples | ∃ α ∈ prunedHypotheses 5 2 1, α ≠ s ∧
          (fftDistinguisher samples s).re ≤ (fftDistinguisher samples α).re}).toReal ≤ 1 / 2 := by
  let s : Fin 2 → ZMod 5 := ![1, -1]
  have hs_mem : s ∈ prunedHypotheses 5 2 1 := by
    rw [mem_prunedHypotheses]
    intro i
    fin_cases i <;> decide
  have hs_ne : s ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  let m : ℕ := Nat.ceil (prunedFFTSampleComplexityBound 5 2 1 1 1 (1 / 2))
  have hm : prunedFFTSampleComplexityBound 5 2 1 1 1 (1 / 2) ≤ (m : ℝ) := Nat.le_ceil _
  exact ⟨m, s, by omega, by omega, hs_mem, hs_ne, hm,
    pruned_fft_distinguisher_sample_complexity (by omega) (by omega) zero_lt_one (by norm_num)
      hs_mem hm⟩

/-- Non-degenerate concrete witness on `q = 5`, `k = 2`, `m = 2` with exact noiseless basis
samples `((1, 0), 1)` and `((0, 1), 4)` for secret `s = (1, -1)`, jointly inhabiting all
hypotheses of `llr_distinguisher_agrees_with_fft_high_noise`. -/
theorem witness_llr_fft_equivalence_nonvacuous :
    ∃ (samples : Fin 2 → (Fin 2 → ZMod 5) × ZMod 5) (sStar : Fin 2 → ZMod 5),
      sStar ∈ prunedHypotheses 5 2 1 ∧ sStar ≠ 0 ∧
      (∀ α ∈ prunedHypotheses 5 2 1, α ≠ sStar →
        (fftDistinguisher samples α).re < (fftDistinguisher samples sStar).re) ∧
      ∃ σ₀ > 0, ∀ (σ_f : ℝ) (hσ : 0 < σ_f), σ₀ ≤ σ_f →
        ∀ α ∈ prunedHypotheses 5 2 1, α ≠ sStar →
          llrDistinguisherScore (roundedGaussianPMF σ_f hσ 5) samples α <
            llrDistinguisherScore (roundedGaussianPMF σ_f hσ 5) samples sStar := by
  let sStar : Fin 2 → ZMod 5 := ![1, -1]
  let samples : Fin 2 → (Fin 2 → ZMod 5) × ZMod 5 :=
    ![((![1, 0] : Fin 2 → ZMod 5), (1 : ZMod 5)),
      ((![0, 1] : Fin 2 → ZMod 5), (-1 : ZMod 5))]
  have hs_mem : sStar ∈ prunedHypotheses 5 2 1 := by
    rw [mem_prunedHypotheses]
    intro i
    fin_cases i <;> decide
  have hs_ne : sStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  have hmax : ∀ α ∈ prunedHypotheses 5 2 1, α ≠ sStar →
      (fftDistinguisher samples α).re < (fftDistinguisher samples sStar).re := by
    intro α _ hαne
    rw [fftDistinguisher_re_eq_sum_stdAddChar_re, fftDistinguisher_re_eq_sum_stdAddChar_re]
    have hs_err : ∀ j : Fin 2, (samples j).2 - dotProduct (samples j).1 sStar = 0 := by
      intro j
      fin_cases j <;> decide
    have hne_idx : ∃ j : Fin 2, (samples j).2 - dotProduct (samples j).1 α ≠ 0 := by
      by_contra h
      push Not at h
      apply hαne
      funext i
      fin_cases i
      · have h0 := h 0
        simp only [samples, sStar, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
          Fin.sum_univ_two, one_mul, zero_mul, add_zero, sub_eq_zero] at h0 ⊢
        exact h0.symm
      · have h1 := h 1
        simp only [samples, sStar, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
          Fin.sum_univ_two, one_mul, zero_mul, zero_add, sub_eq_zero] at h1 ⊢
        exact h1.symm
    rcases hne_idx with ⟨j₀, hj₀⟩
    refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      rw [hs_err j]
      have h0 : (ZMod.stdAddChar (0 : ZMod 5)).re = 1 := by simp
      rw [h0]
      exact (abs_le.mp (abs_stdAddChar_re_le_one _)).2
    · rw [hs_err j₀]
      exact stdAddChar_re_lt_one_of_ne_zero hj₀
  exact ⟨samples, sStar, hs_mem, hs_ne, hmax,
    llr_distinguisher_agrees_with_fft_high_noise (by omega) samples (prunedHypotheses 5 2 1) hmax⟩

end Papers.arxiv_2102_02126
