module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.RandomMeasure.BetaProcess
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2103_11407.LevyDensities
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.NegativeBinomial.Measurability
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Spike-and-Slab Rate Calculus, `ℝ≥0` Lévy Measures, and Mark Kernels

Thinned Lévy densities, inclusion/total rates `γ_{j,i}` and `ψ_j(M_j)` for Bernoulli, stable-Beta,
Beta, Poisson, generalized Gamma, and Negative Binomial HIBP models, `ℝ≥0` Lévy measures
(including the Frullani Laplace exponent for Gamma Lévy measures and bridges to `BetaProcess`),
and canonical spike-and-slab mark kernels on `ℝ≥0`.

## Main declarations

* Spike-and-slab rate calculus: `thinnedLevyDensity`, `gammaRate`, `psiRate`,
  `integrableOn_psiRate_of_gammaRate`, `psiRate_eq_sum_gammaRate`, `gammaRate_bernoulli_eq_Ioo`,
  `psiRate_bernoulli_eq_Ioo`, `gammaRate_bernoulli_sbp`, `psiRate_bernoulli_sbp`,
  `gammaRate_bernoulli_bp`, `psiRate_bernoulli_bp`, `gammaRate_poisson`, `psiRate_poisson`,
  `integrableOn_gammaRate_poisson_gg`, `gammaRate_poisson_gg`, `psiRate_poisson_gg`,
  `gammaRate_negBin_eq_Ioo`, `psiRate_negBin_eq_Ioo`, `psiRate_negBin`.
* `ℝ≥0` Lévy measures and `BetaProcess` bridge: `gammaLevyDensityNN`, `gammaLevyMeasureNNReal`,
  `sigmaFinite_gammaLevyMeasureNNReal`, `lintegral_one_sub_expNeg_gammaLevyMeasureNNReal`,
  `sbpLevyMeasureNNReal`, `ggLevyMeasureNNReal`, `bp_betaLevyDensity_eq_sbp`.
* Spike-and-slab mark kernels: `bernoulliMarkKernel`, `poissonMarkKernel`, `negBinMarkKernel`,
  `negBinMarkKernel_singleton_zero`, `negBinMarkKernel_cond_nonzero_singleton`.

## Source correspondence

Section 1.2 (`stablebetauni`), Section 2.1 (`GGLevy`), Section 2.2 (`spikeslabdist1`, `gamij`,
`genpsi`, `NBslab`), Section 2.4, Section 2.5, Section 3.6 (`psiPoisson`), Section 3.6.1, and
Section 3.7 of `arXiv:2103.11407v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2103_11407

/-! ### Private Helpers -/

private lemma one_sub_one_sub_pow_eq_sum_Icc (M : ℕ) (u : ℝ) :
    1 - (1 - u) ^ M = ∑ i ∈ Finset.Icc 1 M, u * (1 - u) ^ (i - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ← ih, Nat.add_sub_cancel]; ring

private lemma setIntegral_Ioi_eq_Ioo_of_vanish {f : ℝ → ℝ} (hf : ∀ p, 1 ≤ p → f p = 0) :
    ∫ p in Ioi (0 : ℝ), f p = ∫ p in Ioo (0 : ℝ) 1, f p := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  have h_ae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ∪ Ici 1)] (Ioo (0 : ℝ) 1).indicator f := by
    refine (ae_restrict_iff' (measurableSet_Ioo.union measurableSet_Ici)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    rcases hp with hp_in | hp_ge
    · rw [Set.indicator_of_mem hp_in]
    · rw [Set.indicator_of_notMem (fun h : p ∈ Ioo (0 : ℝ) 1 ↦ not_lt_of_ge hp_ge h.2),
        hf p hp_ge]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.subset_union_left]

/-! ## Section 1: General Spike-and-Slab Rate Calculus and Specializations -/

/-- The `i`-th thinned Lévy density `ρ_i(s) = (1 - π_A s) ^ i * ρ s` for a spike-and-slab
inclusion probability `π_A` and base Lévy density `ρ` (so `i = 0` gives `ρ`). -/
def thinnedLevyDensity (π_A ρ : ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ := (1 - π_A s) ^ i * ρ s

/-- Unfolding lemma for `thinnedLevyDensity`. -/
theorem thinnedLevyDensity_def (π_A ρ : ℝ → ℝ) (i : ℕ) (s : ℝ) :
    thinnedLevyDensity π_A ρ i s = (1 - π_A s) ^ i * ρ s := (rfl)

@[simp, grind =]
theorem thinnedLevyDensity_zero (π_A ρ : ℝ → ℝ) (s : ℝ) :
    thinnedLevyDensity π_A ρ 0 s = ρ s := by simp [thinnedLevyDensity]

/-- Step relation
`thinnedLevyDensity π_A ρ (i + 1) s = (1 - π_A s) * thinnedLevyDensity π_A ρ i s`. -/
theorem thinnedLevyDensity_succ (π_A ρ : ℝ → ℝ) (i : ℕ) (s : ℝ) :
    thinnedLevyDensity π_A ρ (i + 1) s = (1 - π_A s) * thinnedLevyDensity π_A ρ i s := by
  simp [thinnedLevyDensity, pow_succ', mul_assoc]

/-- If `π_A s ≤ 1` and `0 ≤ ρ s`, then `thinnedLevyDensity π_A ρ i s` is nonnegative. -/
theorem thinnedLevyDensity_nonneg {π_A ρ : ℝ → ℝ} {i : ℕ} {s : ℝ}
    (hπ : π_A s ≤ 1) (hρ : 0 ≤ ρ s) : 0 ≤ thinnedLevyDensity π_A ρ i s :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hπ) i) hρ

/-- If `π_A` and `ρ` are measurable, then `thinnedLevyDensity π_A ρ i` is measurable. -/
@[fun_prop]
theorem measurable_thinnedLevyDensity {π_A ρ : ℝ → ℝ} (hπ : Measurable π_A) (hρ : Measurable ρ)
    (i : ℕ) : Measurable (thinnedLevyDensity π_A ρ i) := by
  unfold thinnedLevyDensity; fun_prop

/-- The `i`-th inclusion rate `∫₀^∞ π_A s * thinnedLevyDensity π_A ρ (i - 1) s ds`. -/
def gammaRate (π_A ρ : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), π_A s * thinnedLevyDensity π_A ρ (i - 1) s

/-- Unfolding lemma for `gammaRate`. -/
theorem gammaRate_def (π_A ρ : ℝ → ℝ) (i : ℕ) :
    gammaRate π_A ρ i = ∫ s in Ioi (0 : ℝ), π_A s * thinnedLevyDensity π_A ρ (i - 1) s := (rfl)

/-- At `i + 1`, `gammaRate π_A ρ (i + 1)` equals `∫₀^∞ π_A s * (1 - π_A s) ^ i * ρ s ds`. -/
theorem gammaRate_succ (π_A ρ : ℝ → ℝ) (i : ℕ) :
    gammaRate π_A ρ (i + 1) = ∫ s in Ioi (0 : ℝ), π_A s * (1 - π_A s) ^ i * ρ s := by
  rw [gammaRate_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [Nat.add_sub_cancel, thinnedLevyDensity_def, mul_assoc]

/-- Nonnegativity of `gammaRate π_A ρ i` when `0 ≤ π_A ≤ 1` and `0 ≤ ρ` on `(0, ∞)`. -/
theorem gammaRate_nonneg {π_A ρ : ℝ → ℝ} (i : ℕ)
    (hπ0 : ∀ s > 0, 0 ≤ π_A s) (hπ1 : ∀ s > 0, π_A s ≤ 1) (hρ : ∀ s > 0, 0 ≤ ρ s) :
    0 ≤ gammaRate π_A ρ i := by
  rw [gammaRate_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (hπ0 s hs) (thinnedLevyDensity_nonneg (hπ1 s hs) (hρ s hs))

/-- Total spike-and-slab inclusion rate `ψ(M) = ∫₀^∞ (1 - (1 - π_A s) ^ M) * ρ s ds`. -/
def psiRate (π_A ρ : ℝ → ℝ) (M : ℕ) : ℝ := ∫ s in Ioi (0 : ℝ), (1 - (1 - π_A s) ^ M) * ρ s

/-- Unfolding lemma for `psiRate`. -/
theorem psiRate_def (π_A ρ : ℝ → ℝ) (M : ℕ) :
    psiRate π_A ρ M = ∫ s in Ioi (0 : ℝ), (1 - (1 - π_A s) ^ M) * ρ s := (rfl)

@[simp, grind =]
theorem psiRate_zero (π_A ρ : ℝ → ℝ) : psiRate π_A ρ 0 = 0 := by simp [psiRate]

/-- At `M = 1`, `psiRate π_A ρ 1` equals `gammaRate π_A ρ 1`. -/
theorem psiRate_one (π_A ρ : ℝ → ℝ) : psiRate π_A ρ 1 = gammaRate π_A ρ 1 := by
  rw [psiRate_def, gammaRate_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [thinnedLevyDensity]

/-- Nonnegativity of `psiRate π_A ρ M` when `0 ≤ π_A ≤ 1` and `0 ≤ ρ` on `(0, ∞)`. -/
theorem psiRate_nonneg {π_A ρ : ℝ → ℝ} (M : ℕ)
    (hπ0 : ∀ s > 0, 0 ≤ π_A s) (hπ1 : ∀ s > 0, π_A s ≤ 1) (hρ : ∀ s > 0, 0 ≤ ρ s) :
    0 ≤ psiRate π_A ρ M := by
  rw [psiRate_def]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (sub_nonneg.mpr ?_) (hρ s hs)
  exact pow_le_one₀ (sub_nonneg.mpr (hπ1 s hs)) (by linarith [hπ0 s hs])

/-- Integrability of `(1 - (1 - π_A s) ^ M) * ρ s` from the `M` `gammaRate` integrands. -/
theorem integrableOn_psiRate_of_gammaRate {π_A ρ : ℝ → ℝ} {M : ℕ}
    (hint : ∀ i ∈ Finset.Icc 1 M,
      IntegrableOn (fun s ↦ π_A s * (1 - π_A s) ^ (i - 1) * ρ s) (Ioi 0)) :
    IntegrableOn (fun s ↦ (1 - (1 - π_A s) ^ M) * ρ s) (Ioi 0) :=
  IntegrableOn.congr_fun (integrable_finsetSum _ hint)
    (fun _ _ ↦ by rw [one_sub_one_sub_pow_eq_sum_Icc, Finset.sum_mul]) measurableSet_Ioi

/-- **Telescoping identity for spike-and-slab total rates**: `ψ(M) = ∑_{i=1}^M γ_i`. -/
theorem psiRate_eq_sum_gammaRate {π_A ρ : ℝ → ℝ} {M : ℕ}
    (hint : ∀ i ∈ Finset.Icc 1 M,
      IntegrableOn (fun s ↦ π_A s * (1 - π_A s) ^ (i - 1) * ρ s) (Ioi 0)) :
    psiRate π_A ρ M = ∑ i ∈ Finset.Icc 1 M, gammaRate π_A ρ i := by
  rw [psiRate_def, setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
    rw [one_sub_one_sub_pow_eq_sum_Icc, Finset.sum_mul]), integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [gammaRate_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [thinnedLevyDensity_def, mul_assoc]

/-! ### Specializations: Bernoulli, Poisson, and Negative Binomial -/

/-- For a Lévy density `ρ` supported on `(0, 1)` (vanishing on `[1, ∞)`), the Bernoulli
inclusion rate `gammaRate (fun p ↦ p) ρ i` reduces to the integral over `(0, 1)`. -/
theorem gammaRate_bernoulli_eq_Ioo {ρ : ℝ → ℝ} (hρ : ∀ p, 1 ≤ p → ρ p = 0) (i : ℕ) :
    gammaRate (fun p ↦ p) ρ i = ∫ p in Ioo (0 : ℝ) 1, p * (1 - p) ^ (i - 1) * ρ p := by
  rw [gammaRate_def, setIntegral_Ioi_eq_Ioo_of_vanish
    (fun p hp ↦ by rw [thinnedLevyDensity_def, hρ p hp, mul_zero, mul_zero])]
  exact setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ by
    rw [thinnedLevyDensity_def, mul_assoc]

/-- For a Lévy density `ρ` supported on `(0, 1)` (vanishing on `[1, ∞)`), the Bernoulli total
rate `psiRate (fun p ↦ p) ρ M` reduces to the integral over `(0, 1)`. -/
theorem psiRate_bernoulli_eq_Ioo {ρ : ℝ → ℝ} (hρ : ∀ p, 1 ≤ p → ρ p = 0) (M : ℕ) :
    psiRate (fun p ↦ p) ρ M = ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p := by
  rw [psiRate_def, setIntegral_Ioi_eq_Ioo_of_vanish (fun p hp ↦ by rw [hρ p hp, mul_zero])]

/-- Bernoulli inclusion rate `γ_i` for the stable-Beta Lévy density `sbpLevyDensity α β θ`. -/
theorem gammaRate_bernoulli_sbp {α β θ : ℝ} {i : ℕ}
    (hα : α < 1) (hβα : 0 < β + α) (hi : 1 ≤ i) :
    gammaRate (fun p ↦ p) (sbpLevyDensity α β θ) i =
      θ * Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)) := by
  rw [gammaRate_bernoulli_eq_Ioo
    (fun p hp ↦ sbpLevyDensity_of_notMem _ _ _ (fun h ↦ not_lt_of_ge hp h.2)),
    integral_mul_one_sub_pow_mul_sbpLevyDensity hα hβα hi]

/-- Bernoulli total rate `ψ(M)` for the stable-Beta Lévy density `sbpLevyDensity α β θ`. -/
theorem psiRate_bernoulli_sbp {α β θ : ℝ} (M : ℕ) (hα : α < 1) (hβα : 0 < β + α) :
    psiRate (fun p ↦ p) (sbpLevyDensity α β θ) M =
      θ * ∑ i ∈ Finset.Icc 1 M,
        Real.Gamma (1 - α) * Real.Gamma (β + α + (i : ℝ) - 1) / Real.Gamma (β + (i : ℝ)) := by
  rw [psiRate_bernoulli_eq_Ioo
    (fun p hp ↦ sbpLevyDensity_of_notMem _ _ _ (fun h ↦ not_lt_of_ge hp h.2)),
    integral_one_sub_one_sub_pow_mul_sbpLevyDensity M hα hβα]

/-- Bernoulli inclusion rate `γ_i = θ / i` (`i ≥ 1`) for the homogeneous Beta process
`bpLevyDensity θ`. -/
theorem gammaRate_bernoulli_bp {θ : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    gammaRate (fun p ↦ p) (bpLevyDensity θ) i = θ * (i : ℝ)⁻¹ := by
  have hsbp : bpLevyDensity θ = sbpLevyDensity 0 1 θ := by
    ext p; exact (sbpLevyDensity_zero_one θ p).symm
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  rw [hsbp, gammaRate_bernoulli_sbp zero_lt_one (by norm_num) hi, sub_zero, Real.Gamma_one,
    mul_one, show (1 : ℝ) + 0 + (i : ℝ) - 1 = i by ring, show (1 : ℝ) + i = i + 1 by ring,
    Real.Gamma_add_one hi_pos.ne']
  field_simp [hi_pos.ne', (Real.Gamma_pos_of_pos hi_pos).ne']

/-- Bernoulli total rate `ψ(M) = θ * ∑_{i=1}^M 1 / i` for `bpLevyDensity θ`. -/
theorem psiRate_bernoulli_bp (θ : ℝ) (M : ℕ) :
    psiRate (fun p ↦ p) (bpLevyDensity θ) M = θ * ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹ := by
  rw [psiRate_bernoulli_eq_Ioo
    (fun p hp ↦ bpLevyDensity_of_notMem _ (fun h ↦ not_lt_of_ge hp h.2)),
    integral_one_sub_one_sub_pow_mul_bpLevyDensity θ M]

/-- Poisson HIBP inclusion rate `γ_i` for `π_A s = 1 - exp (-r * s)`. -/
theorem gammaRate_poisson (r : ℝ) (ρ : ℝ → ℝ) (i : ℕ) :
    gammaRate (fun s ↦ 1 - Real.exp (-r * s)) ρ i =
      ∫ s in Ioi (0 : ℝ),
        (1 - Real.exp (-r * s)) * Real.exp (-((i - 1 : ℕ) : ℝ) * r * s) * ρ s := by
  rw [gammaRate_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [thinnedLevyDensity_def, sub_sub_cancel, ← Real.exp_nat_mul,
    show ((i - 1 : ℕ) : ℝ) * (-r * s) = -((i - 1 : ℕ) : ℝ) * r * s by ring]; ring

/-- Poisson HIBP total rate: `psiRate (fun s ↦ 1 - exp (-r * s)) ρ M =
∫₀^∞ (1 - exp (-s * (M * r))) * ρ s ds`. -/
theorem psiRate_poisson (r : ℝ) (ρ : ℝ → ℝ) (M : ℕ) :
    psiRate (fun s ↦ 1 - Real.exp (-r * s)) ρ M =
      ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * ((M : ℝ) * r))) * ρ s := by
  rw [psiRate_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [sub_sub_cancel, ← Real.exp_nat_mul, show (M : ℝ) * (-r * s) = -s * ((M : ℝ) * r) by ring]

private lemma poisson_gg_integrand_eq {α ζ θ r : ℝ} {i : ℕ} (hi : 1 ≤ i) (s : ℝ) :
    (1 - Real.exp (-r * s)) * (1 - (1 - Real.exp (-r * s))) ^ (i - 1) *
        ggLevyDensity α ζ θ s =
      (1 - Real.exp (-s * ((i : ℝ) * r))) * ggLevyDensity α ζ θ s -
        (1 - Real.exp (-s * (((i - 1 : ℕ) : ℝ) * r))) * ggLevyDensity α ζ θ s := by
  rw [sub_sub_cancel, ← Real.exp_nat_mul, Nat.cast_sub hi]
  simp only [Nat.cast_one]
  rw [show Real.exp (-s * ((i : ℝ) * r)) = Real.exp (-r * s) * Real.exp (((i : ℝ) - 1) * (-r * s))
      by rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-s * (((i : ℝ) - 1) * r)) = Real.exp (((i : ℝ) - 1) * (-r * s)) by
      congr 1; ring]
  ring

/-- Integrability of the `i`-th Poisson inclusion-rate integrand against `ggLevyDensity α ζ θ`. -/
theorem integrableOn_gammaRate_poisson_gg {α ζ θ r : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hr : 0 ≤ r) {i : ℕ} (hi : 1 ≤ i) :
    IntegrableOn (fun s ↦ (1 - Real.exp (-r * s)) * (1 - (1 - Real.exp (-r * s))) ^ (i - 1) *
        ggLevyDensity α ζ θ s) (Ioi 0) :=
  ((integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos
      (mul_nonneg (Nat.cast_nonneg _) hr)).sub
    (integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos
      (mul_nonneg (Nat.cast_nonneg _) hr))).congr_fun
    (fun s _ ↦ (poisson_gg_integrand_eq hi s).symm) measurableSet_Ioi

/-- Closed-form `i`-th Poisson inclusion rate against a generalized Gamma Lévy density. -/
theorem gammaRate_poisson_gg {α ζ θ r : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hr : 0 ≤ r) {i : ℕ} (hi : 1 ≤ i) :
    gammaRate (fun s ↦ 1 - Real.exp (-r * s)) (ggLevyDensity α ζ θ) i =
      θ * (ggLaplaceExponent α ζ ((i : ℝ) * r) -
        ggLaplaceExponent α ζ (((i - 1 : ℕ) : ℝ) * r)) := by
  rw [gammaRate_def, setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ by
      rw [thinnedLevyDensity_def, ← mul_assoc, poisson_gg_integrand_eq hi s]),
    integral_sub
      (integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos
        (mul_nonneg (Nat.cast_nonneg _) hr))
      (integrableOn_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos
        (mul_nonneg (Nat.cast_nonneg _) hr)),
    integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos (mul_nonneg (Nat.cast_nonneg _) hr),
    integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos (mul_nonneg (Nat.cast_nonneg _) hr),
    mul_sub]

/-- **Poisson + Generalized Gamma rate specialization**:
`psiRate (fun s ↦ 1 - exp (-r * s)) (ggLevyDensity α ζ θ) M =
θ * ggLaplaceExponent α ζ (M * r)`. -/
theorem psiRate_poisson_gg {α ζ θ r : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hr : 0 ≤ r) (M : ℕ) :
    psiRate (fun s ↦ 1 - Real.exp (-r * s)) (ggLevyDensity α ζ θ) M =
      θ * ggLaplaceExponent α ζ ((M : ℝ) * r) := by
  rw [psiRate_poisson,
    integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos (mul_nonneg (Nat.cast_nonneg _) hr)]

/-- Negative-Binomial inclusion rate `γ_i` for `π_A p = 1 - (1 - p) ^ r` when `ρ` vanishes on
`[1, ∞)`. -/
theorem gammaRate_negBin_eq_Ioo (r : ℝ) {ρ : ℝ → ℝ} (hρ : ∀ p, 1 ≤ p → ρ p = 0) (i : ℕ) :
    gammaRate (fun p ↦ 1 - (1 - p) ^ r) ρ i =
      ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ r) * (1 - p) ^ (((i - 1 : ℕ) : ℝ) * r) * ρ p := by
  rw [gammaRate_def, setIntegral_Ioi_eq_Ioo_of_vanish
    (fun p hp ↦ by rw [thinnedLevyDensity_def, hρ p hp, mul_zero, mul_zero])]
  exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [thinnedLevyDensity_def, sub_sub_cancel, ← Real.rpow_natCast ((1 - p) ^ r),
      ← Real.rpow_mul (sub_nonneg.mpr hp.2.le), mul_comm r, mul_assoc]

/-- Negative-Binomial total rate `ψ(M)` on `(0, 1)` for `π_A p = 1 - (1 - p) ^ r` when `ρ`
vanishes on `[1, ∞)`. -/
theorem psiRate_negBin_eq_Ioo (r : ℝ) {ρ : ℝ → ℝ} (hρ : ∀ p, 1 ≤ p → ρ p = 0) (M : ℕ) :
    psiRate (fun p ↦ 1 - (1 - p) ^ r) ρ M =
      ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ ((M : ℝ) * r)) * ρ p := by
  rw [psiRate_def, setIntegral_Ioi_eq_Ioo_of_vanish (fun p hp ↦ by rw [hρ p hp, mul_zero])]
  exact setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [sub_sub_cancel, ← Real.rpow_natCast ((1 - p) ^ r),
      ← Real.rpow_mul (sub_nonneg.mpr hp.2.le), mul_comm r]

/-- Negative-Binomial total rate `ψ(M)` on `(0, ∞)` for `π_A p = 1 - (1 - p) ^ r` when `ρ`
vanishes on `[1, ∞)`. -/
theorem psiRate_negBin (r : ℝ) {ρ : ℝ → ℝ} (hρ : ∀ p, 1 ≤ p → ρ p = 0) (M : ℕ) :
    psiRate (fun p ↦ 1 - (1 - p) ^ r) ρ M =
      ∫ p in Ioi (0 : ℝ), (1 - (1 - p) ^ ((M : ℝ) * r)) * ρ p := by
  rw [psiRate_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
  by_cases hp : p ≤ 1
  · rw [sub_sub_cancel, ← Real.rpow_natCast ((1 - p) ^ r),
      ← Real.rpow_mul (sub_nonneg.mpr hp), mul_comm r]
  · rw [hρ p (le_of_not_ge hp), mul_zero, mul_zero]

/-! ## Section 2: `ℝ≥0` Lévy Measures, Frullani Exponent, and `BetaProcess` Bridges -/

/-- Gamma Lévy density `θ * x⁻¹ * exp (-ζ * x)` on `(0, ∞)` (zero elsewhere). -/
def gammaLevyDensityNN (θ ζ x : ℝ) : ℝ :=
  if 0 < x then θ / x * Real.exp (-ζ * x) else 0

/-- Defining equation for `gammaLevyDensityNN`. -/
theorem gammaLevyDensityNN_def (θ ζ x : ℝ) :
    gammaLevyDensityNN θ ζ x = if 0 < x then θ / x * Real.exp (-ζ * x) else 0 := (rfl)

/-- Measurability of `gammaLevyDensityNN θ ζ`. -/
@[fun_prop]
theorem measurable_gammaLevyDensityNN (θ ζ : ℝ) :
    Measurable (gammaLevyDensityNN θ ζ) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `gammaLevyDensityNN θ ζ` agrees with `ggLevyDensity 0 ζ θ` everywhere. -/
theorem gammaLevyDensityNN_eq_ggLevyDensity (θ ζ x : ℝ) :
    gammaLevyDensityNN θ ζ x = ggLevyDensity 0 ζ θ x := by
  rw [gammaLevyDensityNN_def, ggLevyDensity_zero]

private lemma sigmaFinite_pushRealToNNReal_of_density {ρ : ℝ → ℝ}
    (hρ_zero : ∀ x ≤ 0, ρ x ≤ 0)
    (hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ), ρ x ≤ C) :
    SigmaFinite ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) := by
  let S (n : ℕ) : Set ℝ≥0 := {s : ℝ≥0 | (n + 1 : ℝ)⁻¹ ≤ (s : ℝ) ∧ (s : ℝ) ≤ (n + 1 : ℝ)} ∪ {0}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    ((measurableSet_le measurable_const NNReal.continuous_coe.measurable).inter
      (measurableSet_le NNReal.continuous_coe.measurable measurable_const)).union
      (measurableSet_singleton 0)
  have hU : ⋃ n, S n = Set.univ := by
    ext s; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hs : s = 0
    · exact ⟨0, Or.inr hs⟩
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hs_pos
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge (s : ℝ)
      refine ⟨max n₁ n₂, Or.inl ⟨?_, ?_⟩⟩
      · have hle : (n₁ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂)
        exact (inv_anti₀ (by positivity) hle).trans (by simpa only [one_div] using hn₁.le)
      · have hle : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) + 1 := by
          exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _)
        exact hn₂.trans hle
  refine ⟨⟨⟨S, fun _ ↦ mem_univ _, fun n ↦ ?_, hU⟩⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal (hSm n), preimage_union]
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hsub : Real.toNNReal ⁻¹'
        {s : ℝ≥0 | (n + 1 : ℝ)⁻¹ ≤ (s : ℝ) ∧ (s : ℝ) ≤ (n + 1 : ℝ)} ⊆
        Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) := by
      intro x hx; simp only [mem_preimage, mem_ofPred_eq] at hx
      have hpos : (0 : ℝ) < (x.toNNReal : ℝ) := lt_of_lt_of_le (by positivity) hx.1
      have hx0 : 0 ≤ x := by
        by_contra hle; push Not at hle
        rw [Real.toNNReal_of_nonpos hle.le] at hpos; exact lt_irrefl 0 hpos
      rw [Real.coe_toNNReal x hx0] at hx; exact hx
    refine (measure_mono hsub).trans_lt ?_
    rw [withDensity_apply _ measurableSet_Icc]
    obtain ⟨C, hC⟩ := hbd n
    refine (setLIntegral_mono_ae measurable_const.aemeasurable
      (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hC x hx))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  · have hpre : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Iic (0 : ℝ) := by
      ext x; simp [Real.toNNReal_eq_zero]
    rw [hpre, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ENNReal.ofReal_eq_zero.mpr (hρ_zero x hx)]
    exact ENNReal.zero_lt_top

private lemma sigmaFinite_pushRealToNNReal_Ioo_of_density {ρ : ℝ → ℝ}
    (hρ_out : ∀ x, x ∉ Ioo (0 : ℝ) 1 → ρ x ≤ 0)
    (hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ Icc ((n + 2 : ℝ)⁻¹) (1 - (n + 2 : ℝ)⁻¹), ρ x ≤ C) :
    SigmaFinite ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) := by
  let A (n : ℕ) : Set ℝ≥0 :=
    {s : ℝ≥0 | (n + 2 : ℝ)⁻¹ ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 - (n + 2 : ℝ)⁻¹}
  let S (n : ℕ) : Set ℝ≥0 := A n ∪ ({0} ∪ Ici (1 : ℝ≥0))
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const NNReal.continuous_coe.measurable).inter
      (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    (hAm n).union ((measurableSet_singleton 0).union measurableSet_Ici)
  have hU : ⋃ n, S n = Set.univ := by
    ext s; simp only [mem_iUnion, mem_univ, iff_true]
    rcases eq_or_ne s 0 with rfl | hs0
    · exact ⟨0, Or.inr (Or.inl rfl)⟩
    · rcases le_or_gt (1 : ℝ≥0) s with hs1 | hs1
      · exact ⟨0, Or.inr (Or.inr hs1)⟩
      · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs0
        have hs_lt1 : (s : ℝ) < 1 := by exact_mod_cast hs1
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hs_pos
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt1)
        refine ⟨max n₁ n₂ + 1, Or.inl ⟨?_, ?_⟩⟩
        · have hle : (n₁ : ℝ) + 1 ≤ ((max n₁ n₂ + 1 : ℕ) + 2 : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (le_trans (le_max_left n₁ n₂) (by omega))
          exact (inv_anti₀ (by positivity) hle).trans (by simpa only [one_div] using hn₁.le)
        · have hle : (n₂ : ℝ) + 1 ≤ ((max n₁ n₂ + 1 : ℕ) + 2 : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (le_trans (le_max_right n₁ n₂) (by omega))
          have hinv : ((max n₁ n₂ + 1 : ℕ) + 2 : ℝ)⁻¹ ≤ 1 - (s : ℝ) :=
            (inv_anti₀ (by positivity) hle).trans (by simpa only [one_div] using hn₂.le)
          linarith
  refine ⟨⟨⟨S, fun _ ↦ mem_univ _, fun n ↦ ?_, hU⟩⟩⟩
  rw [Measure.map_apply measurable_real_toNNReal (hSm n), preimage_union]
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hsub : Real.toNNReal ⁻¹' A n ⊆ Icc ((n + 2 : ℝ)⁻¹) (1 - (n + 2 : ℝ)⁻¹) := by
      intro x hx; simp only [A, mem_preimage, mem_ofPred_eq] at hx
      have hpos : (0 : ℝ) < (x.toNNReal : ℝ) := lt_of_lt_of_le (by positivity) hx.1
      have hx0 : 0 ≤ x := by
        by_contra hle; push Not at hle
        rw [Real.toNNReal_of_nonpos hle.le] at hpos; exact lt_irrefl 0 hpos
      rw [Real.coe_toNNReal x hx0] at hx; exact hx
    refine (measure_mono hsub).trans_lt ?_
    rw [withDensity_apply _ measurableSet_Icc]
    obtain ⟨C, hC⟩ := hbd n
    refine (setLIntegral_mono_ae measurable_const.aemeasurable
      (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal (hC x hx))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  · have hpre : Real.toNNReal ⁻¹' (({0} : Set ℝ≥0) ∪ Ici (1 : ℝ≥0)) = (Ioo (0 : ℝ) 1)ᶜ := by
      ext x
      simp only [mem_preimage, mem_union, mem_singleton_iff, mem_Ici, mem_compl_iff, mem_Ioo,
        Real.toNNReal_eq_zero, not_and, not_lt]
      constructor
      · rintro (hx0 | hx1)
        · exact fun hx ↦ absurd hx hx0.not_gt
        · exact fun hx ↦ NNReal.coe_le_coe.mpr hx1 |>.trans_eq (Real.coe_toNNReal x hx.le)
      · intro h
        rcases le_or_gt x 0 with hx0 | hx0
        · exact Or.inl hx0
        · refine Or.inr (NNReal.coe_le_coe.mp ?_)
          rw [Real.coe_toNNReal x hx0.le]; exact h hx0
    rw [hpre, withDensity_apply _ measurableSet_Ioo.compl,
      setLIntegral_eq_zero measurableSet_Ioo.compl
        fun x hx ↦ ENNReal.ofReal_eq_zero.mpr (hρ_out x hx)]
    exact ENNReal.zero_lt_top

private lemma rpow_le_rpow_of_le_pos {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) {r : ℝ} (hr : r ≤ 0) :
    x ^ r ≤ a ^ r := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  rw [show r = -(-r) by ring, Real.rpow_neg hx.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-r)) (Real.rpow_le_rpow ha.le hax (neg_nonneg.mpr hr))

/-- Generalized Gamma Lévy measure on `ℝ≥0`. -/
def ggLevyMeasureNNReal (α ζ θ : ℝ) : Measure ℝ≥0 :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (ggLevyDensity α ζ θ x)).map Real.toNNReal

/-- Unfolding lemma for `ggLevyMeasureNNReal`. -/
theorem ggLevyMeasureNNReal_def (α ζ θ : ℝ) :
    ggLevyMeasureNNReal α ζ θ =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ggLevyDensity α ζ θ x)).map Real.toNNReal :=
  (rfl)

/-- Every `ggLevyMeasureNNReal α ζ θ` is `σ`-finite. -/
instance sigmaFinite_ggLevyMeasureNNReal (α ζ θ : ℝ) :
    SigmaFinite (ggLevyMeasureNNReal α ζ θ) := by
  refine sigmaFinite_pushRealToNNReal_of_density
    (fun x hx ↦ (ggLevyDensity_of_nonpos α ζ θ hx).le) fun n ↦ ?_
  let a : ℝ := (n + 1 : ℝ)⁻¹
  let b : ℝ := (n + 1 : ℝ)
  have ha : 0 < a := by positivity
  let c : ℝ := max (θ / Real.Gamma (1 - α)) 0
  let M : ℝ := max (a ^ (-α - 1)) (b ^ (-α - 1))
  refine ⟨c * M * Real.exp (|ζ| * b), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  rw [ggLevyDensity_of_pos _ _ _ hx0]
  have h1 : θ / Real.Gamma (1 - α) ≤ c := le_max_left _ _
  have h2 : x ^ (-α - 1) ≤ M := by
    by_cases hpow : 0 ≤ -α - 1
    · exact (Real.rpow_le_rpow hx0.le hx.2 hpow).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_le_pos ha hx.1 (le_of_not_ge hpow)).trans (le_max_left _ _)
  have h3 : Real.exp (-ζ * x) ≤ Real.exp (|ζ| * b) :=
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (neg_le_abs ζ) hx0.le).trans
      (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg ζ))
  have h2_nn : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg hx0.le _
  have hM_nn : 0 ≤ M := le_trans h2_nn h2
  have hc_nn : 0 ≤ c := le_max_right _ _
  refine mul_le_mul (mul_le_mul h1 h2 h2_nn hc_nn) h3 (Real.exp_nonneg _) (mul_nonneg hc_nn hM_nn)

/-- The Gamma Lévy measure `θ * s⁻¹ * exp (-ζ * s) ds` on `ℝ≥0`. -/
def gammaLevyMeasureNNReal (θ ζ : ℝ) : Measure ℝ≥0 :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (gammaLevyDensityNN θ ζ x)).map Real.toNNReal

/-- Unfolding lemma for `gammaLevyMeasureNNReal`. -/
theorem gammaLevyMeasureNNReal_def (θ ζ : ℝ) :
    gammaLevyMeasureNNReal θ ζ =
      (volume.withDensity fun x ↦ ENNReal.ofReal (gammaLevyDensityNN θ ζ x)).map Real.toNNReal :=
  (rfl)

/-- `gammaLevyMeasureNNReal θ ζ` coincides with `ggLevyMeasureNNReal 0 ζ θ`. -/
theorem gammaLevyMeasureNNReal_eq_ggLevyMeasureNNReal (θ ζ : ℝ) :
    gammaLevyMeasureNNReal θ ζ = ggLevyMeasureNNReal 0 ζ θ := by
  rw [gammaLevyMeasureNNReal_def, ggLevyMeasureNNReal_def]
  congr 2; ext x; rw [gammaLevyDensityNN_eq_ggLevyDensity]

/-- Every `gammaLevyMeasureNNReal θ ζ` is `σ`-finite. -/
instance sigmaFinite_gammaLevyMeasureNNReal (θ ζ : ℝ) :
    SigmaFinite (gammaLevyMeasureNNReal θ ζ) := by
  rw [gammaLevyMeasureNNReal_eq_ggLevyMeasureNNReal]; infer_instance

/-- The stable-Beta Lévy measure on `ℝ≥0` supported on `(0, 1)`. -/
def sbpLevyMeasureNNReal (α β θ : ℝ) : Measure ℝ≥0 :=
  (volume.withDensity fun p ↦ ENNReal.ofReal (sbpLevyDensity α β θ p)).map Real.toNNReal

/-- Unfolding lemma for `sbpLevyMeasureNNReal`. -/
theorem sbpLevyMeasureNNReal_def (α β θ : ℝ) :
    sbpLevyMeasureNNReal α β θ =
      (volume.withDensity fun p ↦ ENNReal.ofReal (sbpLevyDensity α β θ p)).map Real.toNNReal :=
  (rfl)

/-- Every `sbpLevyMeasureNNReal α β θ` is `σ`-finite. -/
instance sigmaFinite_sbpLevyMeasureNNReal (α β θ : ℝ) :
    SigmaFinite (sbpLevyMeasureNNReal α β θ) := by
  refine sigmaFinite_pushRealToNNReal_Ioo_of_density
    (fun x hx ↦ (sbpLevyDensity_of_notMem α β θ hx).le) fun n ↦ ?_
  let a : ℝ := (n + 2 : ℝ)⁻¹
  have ha : 0 < a := by positivity
  let M₁ : ℝ := max (a ^ (-α - 1)) 1
  let M₂ : ℝ := max (a ^ (β + α - 1)) 1
  refine ⟨max θ 0 * M₁ * M₂, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le ha hp.1
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hp_le1 : p ≤ 1 := hp_lt1.le
  have hq_le1 : 1 - p ≤ 1 := by linarith
  have hq_ge : a ≤ 1 - p := by linarith [hp.2]
  rw [sbpLevyDensity_of_mem _ _ _ ⟨hp_pos, hp_lt1⟩]
  have h1 : p ^ (-α - 1) ≤ M₁ := by
    by_cases hpow : 0 ≤ -α - 1
    · exact (Real.rpow_le_one hp_pos.le hp_le1 hpow).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_le_pos ha hp.1 (le_of_not_ge hpow)).trans (le_max_left _ _)
  have h2 : (1 - p) ^ (β + α - 1) ≤ M₂ := by
    by_cases hpow : 0 ≤ β + α - 1
    · exact (Real.rpow_le_one hq_pos.le hq_le1 hpow).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_le_pos ha hq_ge (le_of_not_ge hpow)).trans (le_max_left _ _)
  have hc_nn : 0 ≤ max θ 0 := le_max_right _ _
  have h1_nn : 0 ≤ p ^ (-α - 1) := Real.rpow_nonneg hp_pos.le _
  have hM₁_nn : 0 ≤ M₁ := le_trans h1_nn h1
  exact mul_le_mul (mul_le_mul (le_max_left _ _) h1 h1_nn hc_nn) h2
    (Real.rpow_nonneg hq_pos.le _) (mul_nonneg hc_nn hM₁_nn)

private lemma lintegral_one_sub_expNeg_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x) (u : ℝ≥0) :
    ∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * (u : ℝ≥0∞)) : ℝ≥0∞))
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * (u : ℝ))) * ρ x) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hm : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg ((s : ℝ≥0∞) * (u : ℝ≥0∞)) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_coe_nnreal_ennreal.mul_const _)))
  rw [lintegral_map hm measurable_real_toNNReal]
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hρ_zero x hx]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff]; convert hIic0 using 2; ext x; simp
  have hcongr : (fun x : ℝ ↦
      1 - (ENNReal.expNeg (((x.toNNReal : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞)) : ℝ≥0∞)) =ᵐ[μ]
      fun x : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-x * (u : ℝ))) := by
    filter_upwards [hae_pos] with x hx
    rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ← ENNReal.ofReal_one,
      ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal x hx.le, neg_mul]
  have hres : μ = μ.restrict (Ioi (0 : ℝ)) := (Measure.restrict_eq_self_of_ae_mem hae_pos).symm
  rw [lintegral_congr_ae hcongr, hres]
  change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - Real.exp (-x * (u : ℝ))) ∂μ = _
  rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_m.ennreal_ofReal (by fun_prop)
      measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  change ENNReal.ofReal (ρ x) * ENNReal.ofReal (1 - Real.exp (-x * (u : ℝ))) = _
  rw [← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]

/-- **Generalized Gamma Laplace exponent on `ℝ≥0`**: for `α < 1`, `0 ≤ ζ`, `(α ≤ 0 → 0 < ζ)`,
`0 ≤ θ`, and `u : ℝ≥0`, `∫⁻ s, (1 - exp (-s * u)) ∂ggLevyMeasureNNReal α ζ θ =
ENNReal.ofReal (θ * ggLaplaceExponent α ζ u)`. -/
theorem lintegral_one_sub_expNeg_ggLevyMeasureNNReal {α ζ θ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 ≤ θ) (u : ℝ≥0) :
    ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * (u : ℝ≥0∞)) : ℝ≥0∞))
        ∂ggLevyMeasureNNReal α ζ θ =
      ENNReal.ofReal (θ * ggLaplaceExponent α ζ (u : ℝ)) := by
  rw [ggLevyMeasureNNReal_def, lintegral_one_sub_expNeg_pushRealToNNReal
    (measurable_ggLevyDensity α ζ θ) (fun x hx ↦ ggLevyDensity_of_nonpos α ζ θ hx)
    (fun x _ ↦ ggLevyDensity_nonneg hα hθ x) u]
  have hint := integrableOn_one_sub_exp_mul_ggLevyDensity (θ := θ) hα hζ hζ_pos u.coe_nonneg
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ (1 - Real.exp (-x * (u : ℝ))) * ggLevyDensity α ζ θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 0 ≤ 1 - Real.exp (-x * (u : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out, u.coe_nonneg]))
    exact mul_nonneg h1x (ggLevyDensity_nonneg hα hθ x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_one_sub_exp_mul_ggLevyDensity hα hζ hζ_pos u.coe_nonneg]

/-- **Frullani Laplace exponent** of the Gamma Lévy measure on `ℝ≥0`. -/
theorem lintegral_one_sub_expNeg_gammaLevyMeasureNNReal {θ ζ : ℝ} (hθ : 0 < θ) (hζ : 0 < ζ)
    (u : ℝ≥0) :
    ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * (u : ℝ≥0∞)) : ℝ≥0∞))
        ∂gammaLevyMeasureNNReal θ ζ =
      ENNReal.ofReal (θ * Real.log (1 + (u : ℝ) / ζ)) := by
  rw [gammaLevyMeasureNNReal_eq_ggLevyMeasureNNReal,
    lintegral_one_sub_expNeg_ggLevyMeasureNNReal zero_lt_one hζ.le (fun _ ↦ hζ) hθ.le u,
    ggLaplaceExponent_zero]

/-- The generalized Gamma Lévy measure satisfies `∫⁻ s, (1 - exp (-s)) ∂ν < ∞` across all three
regimes. -/
theorem lintegral_one_sub_expNeg_ggLevyMeasureNNReal_lt_top {α ζ θ : ℝ} (hα : α < 1) (hζ : 0 ≤ ζ)
    (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 ≤ θ) :
    ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ggLevyMeasureNNReal α ζ θ < ∞ := by
  have h := lintegral_one_sub_expNeg_ggLevyMeasureNNReal hα hζ hζ_pos hθ 1
  simpa only [ENNReal.coe_one, mul_one] using h.trans_lt ENNReal.ofReal_lt_top

/-- When `α < 0` and `0 < ζ` (`0 ≤ θ`), `ggLevyMeasureNNReal α ζ θ` has finite total mass,
giving a compound Poisson generalized Gamma process. -/
theorem isFiniteMeasure_ggLevyMeasureNNReal_neg {α ζ θ : ℝ} (hα : α < 0) (hζ : 0 < ζ)
    (hθ : 0 ≤ θ) : IsFiniteMeasure (ggLevyMeasureNNReal α ζ θ) := by
  refine ⟨?_⟩
  rw [ggLevyMeasureNNReal_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hIic0 : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (ggLevyDensity α ζ θ x) = 0 :=
    setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [ggLevyDensity_of_nonpos α ζ θ hx]
  have hsplit : ∫⁻ x : ℝ, ENNReal.ofReal (ggLevyDensity α ζ θ x) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (ggLevyDensity α ζ θ x) := by
    have hc : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
    rw [← lintegral_add_compl _ measurableSet_Ioi, hc, hIic0, add_zero]
  rw [hsplit]
  have hint : IntegrableOn (ggLevyDensity α ζ θ) (Ioi 0) := by
    have hshape : 0 < -α := neg_pos.mpr hα
    have heq : ∀ x ∈ Ioi (0 : ℝ),
        ggLevyDensity α ζ θ x =
          (θ / Real.Gamma (1 - α)) * (x ^ ((-α) - 1) * Real.exp (-(ζ * x))) := by
      intro x hx
      rw [ggLevyDensity_of_pos _ _ _ hx, neg_mul, mul_assoc, mul_left_comm (θ / _)]
    exact IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := -α) (r := ζ) hshape hζ).const_mul _)
      (fun x hx ↦ (heq x hx).symm) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ ggLevyDensity_nonneg (hα.trans zero_lt_one) hθ x)]
  exact ENNReal.ofReal_lt_top

/-- The stable-Beta Lévy measure satisfies
`∫⁻ s, (1 - exp (-s)) ∂sbpLevyMeasureNNReal α β θ < ∞`. -/
theorem lintegral_one_sub_expNeg_sbpLevyMeasureNNReal_lt_top {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 ≤ θ) :
    ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂sbpLevyMeasureNNReal α β θ < ∞ := by
  rw [sbpLevyMeasureNNReal_def]
  have hrew := lintegral_one_sub_expNeg_pushRealToNNReal (measurable_sbpLevyDensity α β θ)
    (fun x hx ↦ sbpLevyDensity_of_notMem α β θ (fun h ↦ not_lt_of_ge hx h.1))
    (fun x _ ↦ sbpLevyDensity_nonneg hθ x) 1
  simp only [ENNReal.coe_one, NNReal.coe_one, mul_one] at hrew
  rw [hrew]
  refine (lintegral_mono_ae
    (g := fun x ↦ ENNReal.ofReal (min x 1 * sbpLevyDensity α β θ x)) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sbpLevyDensity_nonneg hθ x))
    exact le_min (by linarith [Real.add_one_le_exp (-x)]) (sub_le_self 1 (Real.exp_nonneg _))
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_min_one_mul_sbpLevyDensity (θ := θ) hα hβα)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (le_min hx.out.le zero_le_one) (sbpLevyDensity_nonneg hθ x)))]
    exact ENNReal.ofReal_lt_top

/-! ### Bridges to `BetaProcess` -/

/-- Pointwise agreement between Hjort's constant-concentration `betaLevyDensity (fun _ ↦ β)` and
`sbpLevyDensity 0 β β`. -/
theorem bp_betaLevyDensity_eq_sbp {X : Type*} {β : ℝ} (hβ : 0 < β) (x : X) (p : ℝ≥0) :
    betaLevyDensity (fun _ : X ↦ β) (x, p) = ENNReal.ofReal (sbpLevyDensity 0 β β p) := by
  rw [betaLevyDensity_def, sbpLevyDensity_def]
  by_cases hp : (0 : ℝ) < p ∧ (p : ℝ) < 1
  · rw [ite_eq_left ⟨hp.1, hp.2, hβ⟩, ite_eq_left hp, neg_zero, zero_sub,
      Real.rpow_neg_one, add_zero]
  · rw [ite_eq_right (fun h ↦ hp ⟨h.1, h.2.1⟩), ite_eq_right hp, ENNReal.ofReal_zero]

/-- Hjort's `betaLevyIntensity (fun _ ↦ β) (θ.toNNReal • B₀)` integrates identically to
`B₀.prod (sbpLevyMeasureNNReal 0 β (θ * β))`. -/
theorem lintegral_betaLevyIntensity_const {X : Type*} [MeasurableSpace X]
    (B₀ : Measure X) {θ β : ℝ} (hθ : 0 ≤ θ) (hβ : 0 < β)
    {F : X × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂betaLevyIntensity (fun _ : X ↦ β) (θ.toNNReal • B₀) =
      ∫⁻ x, ∫⁻ p, F (x, p) ∂sbpLevyMeasureNNReal 0 β (θ * β) ∂B₀ := by
  rw [lintegral_betaLevyIntensity measurable_const (fun _ ↦ hβ) hF, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  have hmul : (θ.toNNReal : ℝ≥0∞) * (∫⁻ p in Ioo (0 : ℝ) 1, F (x, p.toNNReal) *
        ENNReal.ofReal (β * p⁻¹ * (1 - p) ^ (β - 1))) =
      ∫⁻ p in Ioo (0 : ℝ) 1, F (x, p.toNNReal) *
        ENNReal.ofReal (sbpLevyDensity 0 β (θ * β) p) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
    rw [sbpLevyDensity_of_mem _ _ _ hp, neg_zero, zero_sub, Real.rpow_neg_one, add_zero,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal θ hθ, ← mul_left_comm,
      ← ENNReal.ofReal_mul hθ]
    congr 2; ring
  have hm_fx : Measurable fun p : ℝ≥0 ↦ F (x, p) := hF.comp measurable_prodMk_left
  rw [hmul, sbpLevyMeasureNNReal_def, lintegral_map hm_fx measurable_real_toNNReal]
  have hIic0 : (volume.withDensity fun p ↦ ENNReal.ofReal (sbpLevyDensity 0 β (θ * β) p))
      (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun p hp ↦ by
      simp [sbpLevyDensity_of_notMem _ _ _ hp]
  have hres :
      (volume.withDensity fun p ↦ ENNReal.ofReal (sbpLevyDensity 0 β (θ * β) p)) =
      (volume.withDensity fun p ↦ ENNReal.ofReal (sbpLevyDensity 0 β (θ * β) p)).restrict
        (Ioo (0 : ℝ) 1) :=
    (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hIic0)).symm
  conv_rhs => rw [hres]
  have hm_fx2 : Measurable fun p : ℝ ↦ F (x, p.toNNReal) :=
    hm_fx.comp measurable_real_toNNReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_sbpLevyDensity 0 β (θ * β)).ennreal_ofReal hm_fx2 measurableSet_Ioo]
  exact setLIntegral_congr_fun measurableSet_Ioo fun p _ ↦ mul_comm _ _

/-- Equivalence between `betaProcessLaplace` (with `c = 1`, zero fixed atoms, scaled base
`θ • B₀`) and the homogeneous CRM Laplace exponent with `sbpLevyMeasureNNReal 0 1 θ`. -/
theorem betaProcessLaplace_const_eq_sbp {X : Type*} [MeasurableSpace X]
    (B₀ : Measure X) {θ : ℝ} (hθ : 0 ≤ θ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    betaProcessLaplace (fun _ : X ↦ (1 : ℝ)) (θ.toNNReal • B₀) (Empty.elim : Empty → X)
        (Empty.elim : Empty → ℝ) f =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ p,
        (1 - (ENNReal.expNeg ((p : ℝ≥0∞) * f x) : ℝ≥0∞)) ∂sbpLevyMeasureNNReal 0 1 θ ∂B₀) :
        ℝ≥0∞) := by
  rw [betaProcessLaplace_def]
  simp only [tprod_empty, mul_one]
  congr 2
  have hm : Measurable fun q : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg ((q.2 : ℝ≥0∞) * f q.1) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf.comp measurable_fst))))
  simpa only [mul_one] using lintegral_betaLevyIntensity_const B₀ hθ zero_lt_one hm

/-! ## Section 3: Spike-and-Slab Mark Kernels -/

/-- General spike-and-slab mark kernel
`G(da | s) = (1 - π_A s) δ_0(da) + π_A s G_slab(da | s)`. -/
def spikeSlabKernel (π_A : ℝ≥0 → ℝ≥0) (hπ_m : Measurable π_A)
    (G_slab : Kernel ℝ≥0 ℝ≥0) : Kernel ℝ≥0 ℝ≥0 where
  toFun s := ((1 - π_A s : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + (π_A s : ℝ≥0∞) • G_slab s
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((measurable_coe_nnreal_ennreal.comp (measurable_const.sub hπ_m)).mul_const _).add
      ((measurable_coe_nnreal_ennreal.comp hπ_m).mul
        ((Measure.measurable_coe hA).comp G_slab.measurable))

/-- Evaluation of `spikeSlabKernel`. -/
@[simp, grind =]
theorem spikeSlabKernel_apply (π_A : ℝ≥0 → ℝ≥0) (hπ_m : Measurable π_A)
    (G_slab : Kernel ℝ≥0 ℝ≥0) (s : ℝ≥0) :
    spikeSlabKernel π_A hπ_m G_slab s =
      ((1 - π_A s : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + (π_A s : ℝ≥0∞) • G_slab s :=
  (rfl)

/-- `spikeSlabKernel` is a Markov kernel whenever `π_A s ≤ 1` and `G_slab` is a Markov kernel. -/
theorem isMarkovKernel_spikeSlabKernel {π_A : ℝ≥0 → ℝ≥0} (hπ : ∀ s, π_A s ≤ 1)
    (hπ_m : Measurable π_A) (G_slab : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_slab] :
    IsMarkovKernel (spikeSlabKernel π_A hπ_m G_slab) :=
  ⟨fun s ↦ ⟨by
    simp only [spikeSlabKernel_apply, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.coe_sub, ENNReal.coe_one]
    exact tsub_add_cancel_of_le (ENNReal.coe_le_coe.mpr (hπ s))⟩⟩

/-- When `G_slab s {0} = 0`, the spike mass of `spikeSlabKernel` at `0` is `1 - π_A s`. -/
theorem spikeSlabKernel_singleton_zero (π_A : ℝ≥0 → ℝ≥0) (hπ_m : Measurable π_A)
    (G_slab : Kernel ℝ≥0 ℝ≥0) (hG0 : ∀ s, G_slab s {0} = 0) (s : ℝ≥0) :
    spikeSlabKernel π_A hπ_m G_slab s {0} = ((1 - π_A s : ℝ≥0) : ℝ≥0∞) := by
  simp [hG0 s]

private noncomputable def clampUnitInterval (p : ℝ≥0) : unitInterval :=
  ⟨min (p : ℝ) 1, le_min p.coe_nonneg zero_le_one, min_le_right _ _⟩

private lemma measurable_clampUnitInterval : Measurable clampUnitInterval :=
  (NNReal.continuous_coe.measurable.min measurable_const).subtype_mk

/-- Bernoulli mark kernel sending `p : ℝ≥0` to `bernoulliMeasure (1 : ℝ≥0) 0 (min p 1)`. -/
def bernoulliMarkKernel : Kernel ℝ≥0 ℝ≥0 where
  toFun p := ProbabilityTheory.bernoulliMeasure (1 : ℝ≥0) 0 (clampUnitInterval p)
  measurable' := Measurable.bernoulliMeasure measurable_const measurable_const
    measurable_clampUnitInterval

/-- Evaluation of `bernoulliMarkKernel` for `p ≤ 1`. -/
theorem bernoulliMarkKernel_apply_of_le_one {p : ℝ≥0} (hp : p ≤ 1) :
    bernoulliMarkKernel p =
      (1 - (p : ℝ≥0∞)) • Measure.dirac 0 + (p : ℝ≥0∞) • Measure.dirac 1 := by
  change ProbabilityTheory.bernoulliMeasure (1 : ℝ≥0) 0 (clampUnitInterval p) = _
  rw [ProbabilityTheory.bernoulliMeasure_def]
  have h1 : unitInterval.toNNReal (clampUnitInterval p) = p := by
    apply NNReal.coe_injective
    simp [clampUnitInterval, min_eq_left (show (p : ℝ) ≤ 1 from hp)]
  have h2 : unitInterval.toNNReal (unitInterval.symm (clampUnitInterval p)) = 1 - p := by
    apply NNReal.coe_injective
    simp [clampUnitInterval, min_eq_left (show (p : ℝ) ≤ 1 from hp), NNReal.coe_sub hp]
  rw [h1, h2]
  ext s _
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_sub,
    ENNReal.coe_one, add_comm]

/-- `bernoulliMarkKernel` is a Markov kernel. -/
instance isMarkovKernel_bernoulliMarkKernel : IsMarkovKernel bernoulliMarkKernel :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure (1 : ℝ≥0) 0 _)
    infer_instance⟩

/-- For `p ≤ 1`, `bernoulliMarkKernel p {0} = 1 - p`. -/
@[simp]
theorem bernoulliMarkKernel_singleton_zero {p : ℝ≥0} (hp : p ≤ 1) :
    bernoulliMarkKernel p {0} = 1 - (p : ℝ≥0∞) := by
  rw [bernoulliMarkKernel_apply_of_le_one hp]; simp

/-- Poisson mark kernel sending `s : ℝ≥0` to the `ℝ≥0`-pushed `Poisson(r * s)` law. -/
def poissonMarkKernel (r : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 where
  toFun s := (poissonMeasure (r * s)).map (Nat.cast : ℕ → ℝ≥0)
  measurable' :=
    (Measure.measurable_map (Nat.cast : ℕ → ℝ≥0) Measurable.of_discrete).comp
      (TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id))

/-- Evaluation of `poissonMarkKernel`. -/
@[simp, grind =]
theorem poissonMarkKernel_apply (r s : ℝ≥0) :
    poissonMarkKernel r s = (poissonMeasure (r * s)).map (Nat.cast : ℕ → ℝ≥0) := (rfl)

/-- `poissonMarkKernel r` is a Markov kernel. -/
instance isMarkovKernel_poissonMarkKernel (r : ℝ≥0) : IsMarkovKernel (poissonMarkKernel r) :=
  ⟨fun s ↦ by
    rw [poissonMarkKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance⟩

/-- Spike probability `poissonMarkKernel r s {0} = exp (-(r * s))`. -/
theorem poissonMarkKernel_singleton_zero (r s : ℝ≥0) :
    poissonMarkKernel r s {0} = (ENNReal.expNeg ((r : ℝ≥0∞) * s) : ℝ≥0∞) := by
  rw [poissonMarkKernel_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' {0} = {0} := by ext n; simp
  rw [hpre, poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]

/-- Negative-binomial mark kernel (`NB(r, p)` pushed to `ℝ≥0`) for `r : ℝ≥0` on `p < 1`
(totalized to `dirac 0` for `1 ≤ p`). -/
def negBinMarkKernel (r : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 where
  toFun p := if (p : ℝ) < 1 then
      (negativeBinomialMeasure (r : ℝ) (1 - (p : ℝ))).map (Nat.cast : ℕ → ℝ≥0)
    else Measure.dirac 0
  measurable' := by
    have hS : MeasurableSet {p : ℝ≥0 | (p : ℝ) < 1} :=
      measurableSet_lt NNReal.continuous_coe.measurable measurable_const
    have hmNB : Measurable fun p : ℝ≥0 ↦
        (negativeBinomialMeasure (r : ℝ) (1 - (p : ℝ))).map (Nat.cast : ℕ → ℝ≥0) :=
      (Measure.measurable_map (Nat.cast : ℕ → ℝ≥0) Measurable.of_discrete).comp
        (TauCeti.Probability.measurable_negativeBinomialMeasure.comp
          (measurable_const.prodMk (measurable_const.sub NNReal.continuous_coe.measurable)))
    exact Measurable.ite hS hmNB measurable_const

/-- `negBinMarkKernel r` is a Markov kernel. -/
instance isMarkovKernel_negBinMarkKernel (r : ℝ≥0) : IsMarkovKernel (negBinMarkKernel r) := by
  refine ⟨fun p ↦ ?_⟩
  change IsProbabilityMeasure (if (p : ℝ) < 1 then
    (negativeBinomialMeasure (r : ℝ) (1 - (p : ℝ))).map (Nat.cast : ℕ → ℝ≥0) else Measure.dirac 0)
  by_cases hp : (p : ℝ) < 1
  · rw [ite_eq_left hp]
    let _ := isProbabilityMeasure_negativeBinomialMeasure r.coe_nonneg (sub_pos.mpr hp)
      (sub_le_self 1 p.coe_nonneg)
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  · rw [ite_eq_right hp]; infer_instance

/-- For `(p : ℝ) < 1`, `negBinMarkKernel r p {0} = ENNReal.ofReal ((1 - (p : ℝ)) ^ (r : ℝ))`. -/
@[simp]
theorem negBinMarkKernel_singleton_zero (r : ℝ≥0) {p : ℝ≥0} (hp : (p : ℝ) < 1) :
    negBinMarkKernel r p {0} = ENNReal.ofReal ((1 - (p : ℝ)) ^ (r : ℝ)) := by
  change (if (p : ℝ) < 1 then
      (negativeBinomialMeasure (r : ℝ) (1 - (p : ℝ))).map (Nat.cast : ℕ → ℝ≥0)
    else Measure.dirac 0) {0} = _
  rw [ite_eq_left hp, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' {0} = {0} := by ext n; simp
  let _ := isProbabilityMeasure_negativeBinomialMeasure r.coe_nonneg (sub_pos.mpr hp)
    (sub_le_self 1 p.coe_nonneg)
  rw [hpre, ← ofReal_measureReal,
    negativeBinomialMeasure_real_singleton_zero r.coe_nonneg (sub_pos.mpr hp)
      (sub_le_self 1 p.coe_nonneg)]

/-- Conditional Negative Binomial slab PMF (Equation `(2.14)` ``):
conditioning `negBinMarkKernel r p` on `{0}ᶜ` at `(a : ℝ≥0)` (`1 ≤ a`, `(p : ℝ) < 1`) yields
`negativeBinomialWeightReal r (1 - p) a / (1 - (1 - p) ^ r)`. -/
theorem negBinMarkKernel_cond_nonzero_singleton (r : ℝ≥0) {p : ℝ≥0} (hp : (p : ℝ) < 1)
    {a : ℕ} (ha : 1 ≤ a) :
    (ProbabilityTheory.cond (negBinMarkKernel r p) ({0}ᶜ)) {(a : ℝ≥0)} =
      ENNReal.ofReal (negativeBinomialWeightReal (r : ℝ) (1 - (p : ℝ)) a /
        (1 - (1 - (p : ℝ)) ^ (r : ℝ))) := by
  let _ := isMarkovKernel_negBinMarkKernel r
  have ha0 : (a : ℝ≥0) ∈ ({0}ᶜ : Set ℝ≥0) := by
    simp [Nat.pos_iff_ne_zero.mp ha]
  have hcompl : negBinMarkKernel r p ({0}ᶜ) =
      ENNReal.ofReal (1 - (1 - (p : ℝ)) ^ (r : ℝ)) := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
      negBinMarkKernel_singleton_zero r hp, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.rpow_nonneg (sub_nonneg.mpr hp.le) _)]
  have hsing : negBinMarkKernel r p {(a : ℝ≥0)} =
      ENNReal.ofReal (negativeBinomialWeightReal (r : ℝ) (1 - (p : ℝ)) a) := by
    change (if (p : ℝ) < 1 then
        (negativeBinomialMeasure (r : ℝ) (1 - (p : ℝ))).map (Nat.cast : ℕ → ℝ≥0)
      else Measure.dirac 0) {(a : ℝ≥0)} = _
    rw [ite_eq_left hp, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' {(a : ℝ≥0)} = {a} := by
      ext k; simp [Nat.cast_inj]
    let _ := isProbabilityMeasure_negativeBinomialMeasure r.coe_nonneg (sub_pos.mpr hp)
      (sub_le_self 1 p.coe_nonneg)
    rw [hpre, ← ofReal_measureReal,
      negativeBinomialMeasure_real_singleton r.coe_nonneg (sub_pos.mpr hp)
        (sub_le_self 1 p.coe_nonneg)]
  rw [ProbabilityTheory.cond_apply (measurableSet_singleton 0).compl,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha0), hcompl, hsing]
  by_cases hden : 0 < 1 - (1 - (p : ℝ)) ^ (r : ℝ)
  · rw [← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le),
      div_eq_mul_inv, mul_comm]
  · have hle : (1 - (p : ℝ)) ^ (r : ℝ) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hp.le) (sub_le_self 1 p.coe_nonneg) r.coe_nonneg
    have hden0 : 1 - (1 - (p : ℝ)) ^ (r : ℝ) = 0 :=
      le_antisymm (not_lt.mp hden) (sub_nonneg.mpr hle)
    have hnum0 : negativeBinomialWeightReal (r : ℝ) (1 - (p : ℝ)) a = 0 := by
      have hnot : ¬ (0 < negativeBinomialWeightReal (r : ℝ) (1 - (p : ℝ)) a) := by
        rw [negativeBinomialWeightReal_pos_iff r.coe_nonneg (sub_pos.mpr hp)
          (sub_le_self 1 p.coe_nonneg)]
        rintro (rfl | ⟨hr, h1p⟩)
        · omega
        · have hlt : (1 - (p : ℝ)) ^ (r : ℝ) < 1 :=
            Real.rpow_lt_one (sub_nonneg.mpr hp.le) h1p hr
          linarith
      exact le_antisymm (not_lt.mp hnot) (by
        rw [← negativeBinomialMeasure_real_singleton r.coe_nonneg (sub_pos.mpr hp)
          (sub_le_self 1 p.coe_nonneg)]
        exact measureReal_nonneg)
    simp [hden0, hnum0]

end Papers.arxiv_2103_11407
