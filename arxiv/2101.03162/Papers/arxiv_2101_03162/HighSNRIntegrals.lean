module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03162.ElementPDF
public import Papers.arxiv_2101_03162.SmallGainAsymptotics
public import Papers.arxiv_2101_03162.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Independence.ConvolutionPower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# High-SNR Complementary Error Function Integrals and 1-Bit SNR Analysis

This module establishes the Mellin transform of `TauCeti.Real.erfc`, a general parametric high-SNR
Laplace--`erfc` asymptotic engine for densities with $y^{2N-1}(-\ln y)^N$ small-argument behavior,
the repaired high-SNR BER integral and `tan π` erratum analysis, and the exact Erlang/Gamma law,
normalized SNR density, and high-SNR BER asymptotic for 1-bit ($L = 2$) quantized RIS from
Section 4 of Trigui, Agbogla, Benjillali, Ajib, and Zhu, *Bit Error Rate Analysis for
Reconfigurable Intelligent Surfaces with Phase Errors* (`arXiv:2101.03162v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».erfc_le_exp_neg_sq`,
  `Papers.«arxiv-2101.03162».erfc_eq_integral_Ioi`,
  `Papers.«arxiv-2101.03162».integral_Ioi_rpow_mul_erfc`,
  `Papers.«arxiv-2101.03162».integral_Ioi_pow_mul_erfc` — Gaussian tail bound and exact Mellin
  transform of `TauCeti.Real.erfc` on $(0, \infty)$.
* `Papers.«arxiv-2101.03162».tendsto_ber_integral_of_log_asymp` and
  `Papers.«arxiv-2101.03162».tendsto_ber_integral_of_log_asymp_inv_pow` — parametric high-SNR
  asymptotic engine for $\int_0^\infty \frac{1}{2}\mathrm{erfc}(\sqrt{\rho}\,y) g(y)\,\mathrm{d}y$
  when $g(y) \sim K y^{2N-1}(-\ln y)^N$ near $0^+$.
* `Papers.«arxiv-2101.03162».repairedPe3Integral`,
  `Papers.«arxiv-2101.03162».repairedPe3Integral_eq_erfc_integral`,
  `Papers.«arxiv-2101.03162».tendsto_repairedPe3Integral_div`,
  `Papers.«arxiv-2101.03162».literalPe3Integral`,
  `Papers.«arxiv-2101.03162».literalPe3Integral_eq_zero` — repaired asymptotic BER integral, its
  high-SNR limit, and the $\tan(\pi) = 0$ collapse of literal `\label{pe3}` (Eq. (25)).
* `Papers.«arxiv-2101.03162».hasLaw_oneBit_combinedAmplitude_gammaMeasure`,
  `Papers.«arxiv-2101.03162».oneBitCombinedAmplitudeLaplace`,
  `Papers.«arxiv-2101.03162».oneBitNormalizedSNRPDF`,
  `Papers.«arxiv-2101.03162».hasLaw_oneBit_normalizedSNR`,
  `Papers.«arxiv-2101.03162».hasPDF_oneBit_normalizedSNR` — exact $\mathrm{Gamma}(N, 2)$ law,
  Laplace transform $(s/2 + 1)^{-N}$, and normalized SNR density for $L = 2$.
* `Papers.«arxiv-2101.03162».literalOneBitNormalizedSNRPDF`,
  `Papers.«arxiv-2101.03162».integral_Ioi_literalOneBitNormalizedSNRPDF`,
  `Papers.«arxiv-2101.03162».asympBER_oneBit`,
  `Papers.«arxiv-2101.03162».tendsto_oneBit_avgBER_div_asympBER_oneBit` — normalization discrepancy
  of literal Eq. (28) and exact high-SNR BER asymptotic for $L = 2$ (`\label{pe5}`, Eq. (29)).

## Source correspondence

Formalizes Section 4 of `RIS_TWCL.tex` (`arXiv:2101.03162v1`):
* Repaired asymptotic BER integral (`\label{pe3}`, Eq. (25), line 268) and its high-SNR scaling;
* Exact 1-bit ($L = 2$) Laplace transform $(s / 2 + 1)^{-N}$ (line 302), repaired normalized SNR
  density (Eq. (28), line 304), and exact high-SNR BER (`\label{pe5}`, Eq. (29), line 308).

## Formalization notes

* Literal Eq. (25) (`\label{pe3}`, line 268) writes $\tan(\pi)$ in the prefactor instead of
  $\tan(\pi / L)$, causing the expression to vanish identically for all $N \ge 1$
  (`literalPe3Integral_eq_zero`), and carries $\ln(\rho\sqrt{x})^N$ with prefactor
  $2^N / (2\Gamma(2N))$ rather than $\ln(\sqrt{\rho}/\sqrt{x})^N$ with prefactor
  $4^N / (4\Gamma(2N))$.
* Literal Eq. (28) (line 304) writes $2^{N/2 - 1}$ instead of $2^{N - 1}$ in the normalized SNR
  density for $L = 2$, integrating over $(0, \infty)$ to $2^{-N/2} < 1$ for $N \ge 1$
  (`integral_Ioi_literalOneBitNormalizedSNRPDF`); Eq. (29) (`\label{pe5}`, line 308) uses the
  true $2^{N - 1}$ prefactor and holds without modification
  (`tendsto_oneBit_avgBER_div_asympBER_oneBit`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

/-! ### Section 1: Tail bound and exact Mellin transform of `erfc` -/

/-- Upper Gaussian tail bound for `TauCeti.Real.erfc` on `[0, ∞)`:
`erfc z ≤ exp (-z ^ 2)` for all `0 ≤ z`. -/
theorem erfc_le_exp_neg_sq {z : ℝ} (hz : 0 ≤ z) :
    TauCeti.Real.erfc z ≤ Real.exp (-z ^ 2) := by
  rw [craig_integral_erfc hz, intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun ψ : ℝ ↦ Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (by fun_prop : Measurable fun ψ : ℝ ↦
        Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2)).aestronglyMeasurable 1 ?_
    filter_upwards with ψ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (sq_nonneg _)
  have hmono : ∫ ψ in Set.Ioo 0 (Real.pi / 2), Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2) ≤
      ∫ _ in Set.Ioo 0 (Real.pi / 2), Real.exp (-z ^ 2) := by
    refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo
      fun ψ hψ ↦ Real.exp_le_exp.mpr ?_
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hsin_sq : (Real.sin ψ) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one ψ, hsin_pos]
    have hdiv : z ^ 2 ≤ z ^ 2 / (Real.sin ψ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hsin_pos)).mpr (mul_le_of_le_one_right (sq_nonneg z) hsin_sq)
    rw [neg_div]
    exact neg_le_neg hdiv
  have hconst : ∫ _ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.exp (-z ^ 2) =
      (Real.pi / 2) * Real.exp (-z ^ 2) := by
    simp [Real.pi_div_two_pos.le]
  calc (2 / Real.pi) * ∫ ψ in Set.Ioo 0 (Real.pi / 2), Real.exp (-z ^ 2 / (Real.sin ψ) ^ 2)
      ≤ (2 / Real.pi) * ((Real.pi / 2) * Real.exp (-z ^ 2)) :=
        mul_le_mul_of_nonneg_left (hmono.trans_eq hconst) (by positivity)
    _ = Real.exp (-z ^ 2) := by field_simp [Real.pi_ne_zero]

/-- Improper tail-integral representation of `TauCeti.Real.erfc` on `[0, ∞)`: for `0 ≤ u`,
`erfc u = (2 / √π) * ∫ t in Ioi u, exp (-t ^ 2)`. -/
theorem erfc_eq_integral_Ioi {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.Real.erfc u =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi u, Real.exp (-t ^ 2) := by
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hunion : Set.Ioc 0 u ∪ Set.Ioi u = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hu
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) =
      (∫ t in Set.Ioc 0 u, Real.exp (-t ^ 2)) + ∫ t in Set.Ioi u, Real.exp (-t ^ 2) := by
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def, intervalIntegral.integral_of_le hu]
  have h1 : 1 = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    rw [hgauss]; field_simp [hsqrt_ne]
  linarith [h1, congrArg ((2 / Real.sqrt Real.pi) * ·) hsplit]

private lemma mellin_erfc_inner_u {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0)
      (Set.Ioi 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0) =
        (t ^ p / p) * Real.exp (-t ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * Real.exp (-t ^ 2)
  have h_eq : Set.EqOn (fun u : ℝ ↦ if u < t then g u else 0)
      ((Set.Ioo 0 t).indicator g) (Set.Ioi 0) := by
    intro u hu
    have hu_pos : 0 < u := hu
    dsimp only
    by_cases hut : u < t
    · rw [ite_eq_left hut, Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hu_pos, hut⟩]
    · rw [ite_eq_right hut, Set.indicator_of_notMem (s := Set.Ioo 0 t) fun h ↦ hut h.2]
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (p - 1)) (Set.Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint_ioo : IntegrableOn g (Set.Ioo 0 t) :=
    (hint_rpow.mono_set Set.Ioo_subset_Ioc_self).mul_const (Real.exp (-t ^ 2))
  have hint_ind : IntegrableOn ((Set.Ioo 0 t).indicator g) (Set.Ioi 0) := by
    change Integrable ((Set.Ioo 0 t).indicator g) (volume.restrict (Set.Ioi 0))
    rw [integrable_indicator_iff measurableSet_Ioo]
    change Integrable g ((volume.restrict (Set.Ioi 0)).restrict (Set.Ioo 0 t))
    rw [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hint_ioo
  refine ⟨hint_ind.congr_fun h_eq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht.le]
  dsimp only [g]
  rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private lemma mellin_erfc_inner_t {p u : ℝ} (hu : 0 < u) :
    (∫ t in Set.Ioi (0 : ℝ), if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0) =
      (Real.sqrt Real.pi / 2) * (u ^ (p - 1) * TauCeti.Real.erfc u) := by
  let g : ℝ → ℝ := fun t ↦ u ^ (p - 1) * Real.exp (-t ^ 2)
  have hind : Set.EqOn (fun t : ℝ ↦ if u < t then g t else 0)
      ((Set.Ioi u).indicator g) (Set.Ioi 0) := by
    intro t _
    dsimp only
    by_cases hut : u < t
    · rw [ite_eq_left hut, Set.indicator_of_mem (s := Set.Ioi u) hut]
    · rw [ite_eq_right hut, Set.indicator_of_notMem (s := Set.Ioi u) hut]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu.le)]
  dsimp only [g]
  rw [integral_const_mul, erfc_eq_integral_Ioi hu.le]
  field_simp [hsqrt_ne]

private lemma integrable_mellin_erfc_kernel {p : ℝ} (hp : 0 < p) :
    Integrable
      (Function.uncurry fun u t : ℝ ↦ if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u t ↦ if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0
  have hmeas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mellin_erfc_inner_u hp ht).1
  · have h1 : IntegrableOn (fun t : ℝ ↦ p⁻¹ * (t ^ p * Real.exp (-1 * t ^ 2))) (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (by linarith : -1 < p)).const_mul p⁻¹
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hnorm_eq : Set.EqOn (fun u : ℝ ↦ ‖F u t‖) (fun u ↦ F u t) (Set.Ioi 0) := by
      intro u hu
      have hu_pos : 0 < u := hu
      dsimp only [F]
      split_ifs <;> simp [abs_of_nonneg, Real.rpow_nonneg hu_pos.le, (Real.exp_pos _).le]
    change p⁻¹ * (t ^ p * Real.exp (-1 * t ^ 2)) = ∫ u in Set.Ioi 0, ‖F u t‖
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, (mellin_erfc_inner_u hp ht).2]
    ring_nf

/-- Integrability of `u ↦ u ^ (p - 1) * TauCeti.Real.erfc u` on `(0, ∞)` for any `0 < p`. -/
theorem integrableOn_Ioi_rpow_mul_erfc {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ u ^ (p - 1) * TauCeti.Real.erfc u) (Set.Ioi 0) := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0
  have hint_left : IntegrableOn (fun u : ℝ ↦ (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi 0, F u t)
      (Set.Ioi 0) :=
    (integrable_mellin_erfc_kernel hp).integral_prod_left.const_mul (2 / Real.sqrt Real.pi)
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  refine hint_left.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only [F]
  rw [mellin_erfc_inner_t hu]
  field_simp [hsqrt_ne]

/-- **Exact Mellin transform of `TauCeti.Real.erfc`**: for any real `0 < p`,
`∫ u in Ioi 0, u ^ (p - 1) * erfc u = Gamma ((p + 1) / 2) / (p * √π)`. -/
theorem integral_Ioi_rpow_mul_erfc {p : ℝ} (hp : 0 < p) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * TauCeti.Real.erfc u =
      Real.Gamma ((p + 1) / 2) / (p * Real.sqrt Real.pi) := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ if u < t then u ^ (p - 1) * Real.exp (-t ^ 2) else 0
  have hswap := integral_integral_swap (integrable_mellin_erfc_kernel hp)
  have hlhs : ∫ u in Set.Ioi (0 : ℝ), (∫ t in Set.Ioi (0 : ℝ), F u t) =
      (Real.sqrt Real.pi / 2) * ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * TauCeti.Real.erfc u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ mellin_erfc_inner_t hu
  have hrhs : ∫ t in Set.Ioi (0 : ℝ), (∫ u in Set.Ioi (0 : ℝ), F u t) =
      (1 / (2 * p)) * Real.Gamma ((p + 1) / 2) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F u t)
        (fun t : ℝ ↦ p⁻¹ * (t ^ p * Real.exp (-t ^ (2 : ℝ)))) (Set.Ioi 0) := by
      intro t ht
      dsimp only [F]
      rw [(mellin_erfc_inner_u hp ht).2, Real.rpow_two]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_rpow two_pos (by linarith : -1 < p)]
    ring
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have heq : (Real.sqrt Real.pi / 2) *
      (∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * TauCeti.Real.erfc u) =
      (1 / (2 * p)) * Real.Gamma ((p + 1) / 2) := by linarith [hswap, hlhs, hrhs]
  calc ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * TauCeti.Real.erfc u
      = (2 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 2) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * TauCeti.Real.erfc u) := by field_simp [hsqrt_ne]
    _ = (2 / Real.sqrt Real.pi) * ((1 / (2 * p)) * Real.Gamma ((p + 1) / 2)) := by rw [heq]
    _ = Real.Gamma ((p + 1) / 2) / (p * Real.sqrt Real.pi) := by field_simp [hsqrt_ne, hp.ne']

/-- Integrability of `u ↦ u ^ (m - 1) * TauCeti.Real.erfc u` on `(0, ∞)` for `m : ℕ` with
`1 ≤ m`. -/
theorem integrableOn_Ioi_pow_mul_erfc {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * TauCeti.Real.erfc u) (Set.Ioi 0) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hsub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  refine (integrableOn_Ioi_rpow_mul_erfc hm_pos).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [hsub, Real.rpow_natCast]

/-- Natural-exponent Mellin transform of `TauCeti.Real.erfc`: for `m : ℕ` with `1 ≤ m`,
`∫ u in Ioi 0, u ^ (m - 1) * erfc u = Gamma ((m + 1) / 2) / (m * √π)`. -/
theorem integral_Ioi_pow_mul_erfc {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * TauCeti.Real.erfc u =
      Real.Gamma (((m : ℝ) + 1) / 2) / ((m : ℝ) * Real.sqrt Real.pi) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hsub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ u ^ (m - 1) * TauCeti.Real.erfc u)
      (fun u : ℝ ↦ u ^ ((m : ℝ) - 1) * TauCeti.Real.erfc u) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [hsub, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_rpow_mul_erfc hm_pos]

private lemma integral_Ioi_erfc_div_two_mul_odd_pow {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) =
      Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi) := by
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1))
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (u ^ (2 * N - 1) * TauCeti.Real.erfc u)) (Set.Ioi 0) :=
    fun _ _ ↦ by dsimp only; ring
  have h2N : 1 ≤ 2 * N := by omega
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_pow_mul_erfc h2N]
  push_cast
  rw [show (2 * (N : ℝ) + 1) / 2 = (N : ℝ) + 1 / 2 by ring]
  ring

/-! ### Section 2: Parametric High-SNR Laplace--`erfc` Asymptotic Engine -/

private lemma pow_le_pow_mul_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k * Real.exp x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using Real.one_le_exp hx
  · have hk_pos : 0 < (k : ℝ) := by positivity
    have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) :=
      (by linarith : x / (k : ℝ) ≤ x / (k : ℝ) + 1).trans (Real.add_one_le_exp (x / (k : ℝ)))
    have h2 : (x / (k : ℝ)) ^ k ≤ (Real.exp (x / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg hx hk_pos.le) h1 k
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ x hk_pos.ne'] at h2
    have h3 : x ^ k ≤ (k : ℝ) ^ k * Real.exp x := by
      rwa [div_le_iff₀ (pow_pos hk_pos k), mul_comm] at h2
    have hk_le : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ hk_pos.le (by exact_mod_cast Nat.le_succ k) k
    exact h3.trans (mul_le_mul_of_nonneg_right hk_le (Real.exp_pos x).le)

private lemma integrableOn_erfc_pow_mul_one_add_abs_log {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    IntegrableOn
      (fun u : ℝ ↦ (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ k)
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ k
  have hmeas : Measurable f := by fun_prop
  have hioc : IntegrableOn f (Set.Ioc 0 1) := by
    let M : ℝ := ((k + 1 : ℕ) : ℝ) ^ k * Real.exp 1
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
    have hpow_log : (1 + |Real.log u|) ^ k ≤ M * u⁻¹ := by
      rw [abs_of_nonpos hlog_np, show 1 + -Real.log u = 1 - Real.log u by ring]
      calc (1 - Real.log u) ^ k
          ≤ ((k + 1 : ℕ) : ℝ) ^ k * Real.exp (1 - Real.log u) :=
            pow_le_pow_mul_exp k (by linarith)
        _ = M * u⁻¹ := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hu0]
            dsimp only [M]; ring
    have hpow_u : u ^ (2 * N - 1) ≤ u := by
      rw [show 2 * N - 1 = 1 + (2 * N - 2) by omega, pow_add, pow_one]
      exact mul_le_of_le_one_right hu0.le (pow_le_one₀ hu0.le hu1)
    have herfc_le : TauCeti.Real.erfc u / 2 ≤ 1 := by linarith [TauCeti.Real.erfc_lt_two u]
    have hf_nn : 0 ≤ f u := by
      dsimp only [f]; have := TauCeti.Real.erfc_pos u; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
    calc (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ k
        ≤ 1 * u * (M * u⁻¹) := by gcongr
      _ = M := by field_simp [hu0.ne']
  have hioi1 : IntegrableOn f (Set.Ioi 1) := by
    have hexp_gt : -1 < ((2 * N - 1 + k : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * N - 1 + k)]
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ ((2 * N - 1 + k : ℕ) : ℝ) * Real.exp (-1 * u ^ 2))
        (Set.Ioi 1) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq one_pos hexp_gt).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hf_nn : 0 ≤ f u := by
      dsimp only [f]; have := TauCeti.Real.erfc_pos u; positivity
    have hlog_le : 1 + |Real.log u| ≤ u := by
      rw [abs_of_nonneg (Real.log_nonneg hu1.le)]
      linarith [Real.log_le_sub_one_of_pos hu0]
    have herfc_le : TauCeti.Real.erfc u / 2 ≤ Real.exp (-1 * u ^ 2) := by
      have h1 := erfc_le_exp_neg_sq hu0.le
      have h2 := TauCeti.Real.erfc_pos u
      simp only [neg_one_mul]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.rpow_natCast]
    dsimp only [f]
    calc (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ k
        ≤ Real.exp (-1 * u ^ 2) * u ^ (2 * N - 1) * u ^ k := by gcongr
      _ = u ^ (2 * N - 1 + k) * Real.exp (-1 * u ^ 2) := by rw [pow_add]; ring
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact hioc.union hioi1

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y ^ (N - 1) * Real.exp (-c * y)) (Set.Ioi 0) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hsub : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hdom : IntegrableOn (fun y : ℝ ↦ y ^ ((N : ℝ) - 1) * Real.exp (-c * y ^ (1 : ℝ)))
      (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hc
  refine hdom.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [hsub, Real.rpow_natCast, Real.rpow_one]

/-- Global integrability of `(erfc (√ρ * y) / 2) * g y` on `(0, ∞)` under an exponential tail
bound `g y ≤ B * y ^ (N - 1) * exp (-c * y)`. -/
theorem integrableOn_erfc_mul_of_exp_tail {N : ℕ} (hN : 1 ≤ N) (B : ℝ) {c : ℝ}
    (hc : 0 < c) (ρ : ℝ) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hg_tail : ∀ y > 0, g y ≤ B * y ^ (N - 1) * Real.exp (-c * y)) :
    IntegrableOn (fun y : ℝ ↦ (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun y : ℝ ↦ B * (y ^ (N - 1) * Real.exp (-c * y))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi hN hc).const_mul B
  refine Integrable.mono' hdom
    (((TauCeti.Real.continuous_erfc.measurable.comp
      (measurable_const.mul measurable_id)).div_const 2).mul hg_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have herfc_pos := TauCeti.Real.erfc_pos (Real.sqrt ρ * y)
  have herfc_le : TauCeti.Real.erfc (Real.sqrt ρ * y) / 2 ≤ 1 := by
    linarith [TauCeti.Real.erfc_lt_two (Real.sqrt ρ * y)]
  have hg_nn := hg_nonneg y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y
      ≤ 1 * (B * y ^ (N - 1) * Real.exp (-c * y)) :=
        mul_le_mul herfc_le (hg_tail y hy) hg_nn zero_le_one
    _ = B * (y ^ (N - 1) * Real.exp (-c * y)) := by ring

/-- **Parametric High-SNR Laplace--`erfc` Asymptotic Engine**: if a measurable nonnegative density
`g : ℝ → ℝ` has small-argument expansion
`|g y - K * y ^ (2 * N - 1) * (-log y) ^ N| ≤ C * y ^ (2 * N - 1) * (1 - log y) ^ (N - 1)` on
`(0, 1]` and global tail bound `g y ≤ B * y ^ (N - 1) * exp (-c * y)` on `(0, ∞)` (`1 ≤ N`,
`0 < K, C, B, c`), then
`(∫ y in Ioi 0, (erfc (√ρ * y) / 2) * g y) /
  (K * (log ρ / 2) ^ N * (Gamma (N + 1 / 2) / (4 * N * √π)) * ρ ^ (-N)) → 1` as `ρ → ∞`. -/
theorem tendsto_ber_integral_of_log_asymp {N : ℕ} (hN : 1 ≤ N)
    {K C B c : ℝ} (hK : 0 < K) (hC : 0 < C) (hB : 0 < B) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hg_asymp : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |g y - K * y ^ (2 * N - 1) * (-Real.log y) ^ N| ≤
        C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1))
    (hg_tail : ∀ y > 0, g y ≤ B * y ^ (N - 1) * Real.exp (-c * y)) :
    Tendsto (fun ρ : ℝ ↦
      (∫ y in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) /
        (K * (Real.log ρ / 2) ^ N *
          (Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi)) *
          ρ ^ (-(N : ℝ))))
      atTop (𝓝 1) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  let I_N : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi)
  have hI_N_pos : 0 < I_N := by
    dsimp only [I_N]
    have hgamma : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  let D : ℝ → ℝ := fun ρ ↦ K * (Real.log ρ / 2) ^ N * I_N * ρ ^ (-(N : ℝ))
  -- Step 1: Tail integral over `(1, ∞)` is `o(D ρ)`
  have htail_dom : IntegrableOn (fun y : ℝ ↦ B * (y ^ (N - 1) * Real.exp (-c * y)))
      (Set.Ioi 1) :=
    IntegrableOn.mono_set ((integrableOn_pow_mul_exp_neg_mul_Ioi hN hc).const_mul B)
      (Set.Ioi_subset_Ioi zero_le_one)
  let M_tail : ℝ := ∫ y in Set.Ioi (1 : ℝ), B * (y ^ (N - 1) * Real.exp (-c * y))
  have htail_lim : Tendsto (fun ρ : ℝ ↦
      (∫ y in Set.Ioi (1 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) / D ρ)
      atTop (𝓝 0) := by
    have hpow_exp : Tendsto (fun ρ : ℝ ↦
        (M_tail / (K * I_N)) * (ρ ^ N * Real.exp (-ρ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul (M_tail / (K * I_N))
    refine squeeze_zero' ?_ ?_ hpow_exp
    · filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
      have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ
      have hlog_ge2 : 2 ≤ Real.log ρ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
      have hD_pos : 0 < D ρ := by
        dsimp only [D]
        have : 0 < Real.log ρ / 2 := by linarith
        have : 0 < ρ ^ (-(N : ℝ)) := Real.rpow_pos_of_pos hρ_pos _
        positivity
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        mul_nonneg (div_nonneg (TauCeti.Real.erfc_pos _).le zero_le_two) (hg_nonneg y)) hD_pos.le
    · filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
      have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ
      have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
      have hlog_ge2 : 2 ≤ Real.log ρ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
      have hpow_log_ge1 : 1 ≤ (Real.log ρ / 2) ^ N := one_le_pow₀ (by linarith)
      have hint_ρ := (integrableOn_erfc_mul_of_exp_tail hN B hc ρ hg_meas hg_nonneg
        hg_tail).mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have htail_le : ∫ y in Set.Ioi (1 : ℝ),
          (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y ≤ Real.exp (-ρ) * M_tail := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_ρ (htail_dom.const_mul (Real.exp (-ρ))) measurableSet_Ioi
          fun y hy ↦ ?_
        have hy1 : 1 < y := hy
        have hy0 : 0 < y := zero_lt_one.trans hy1
        have herfc_le : TauCeti.Real.erfc (Real.sqrt ρ * y) / 2 ≤ Real.exp (-ρ) := by
          have hanti := TauCeti.Real.strictAnti_erfc.antitone
            (le_mul_of_one_le_right hsqrt_pos.le hy1.le)
          have hexp_sq : TauCeti.Real.erfc (Real.sqrt ρ) ≤ Real.exp (-ρ) := by
            simpa [Real.sq_sqrt hρ_pos.le] using erfc_le_exp_neg_sq hsqrt_pos.le
          linarith [TauCeti.Real.erfc_pos (Real.sqrt ρ * y)]
        calc (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y
            ≤ Real.exp (-ρ) * (B * y ^ (N - 1) * Real.exp (-c * y)) :=
              mul_le_mul herfc_le (hg_tail y hy0) (hg_nonneg y) (Real.exp_pos _).le
          _ = Real.exp (-ρ) * (B * (y ^ (N - 1) * Real.exp (-c * y))) := by ring
      have hD_ge : K * I_N * (ρ ^ N)⁻¹ ≤ D ρ := by
        dsimp only [D]
        rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast]
        calc K * I_N * (ρ ^ N)⁻¹ = K * 1 * I_N * (ρ ^ N)⁻¹ := by ring
          _ ≤ K * (Real.log ρ / 2) ^ N * I_N * (ρ ^ N)⁻¹ := by gcongr
      calc (∫ y in Set.Ioi (1 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) / D ρ
          ≤ (Real.exp (-ρ) * M_tail) / (K * I_N * (ρ ^ N)⁻¹) :=
            div_le_div₀ (mul_nonneg (Real.exp_pos _).le
              (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ by
                have hy0 : 0 < y := zero_lt_one.trans hy
                positivity)) htail_le (by positivity) hD_ge
        _ = (M_tail / (K * I_N)) * (ρ ^ N * Real.exp (-ρ)) := by
            field_simp [hK.ne', hI_N_pos.ne', (pow_pos hρ_pos N).ne']
  -- Step 2: Main integral over `(0, 1]` via `u = √ρ * y` and dominated convergence
  let Φ : ℝ → ℝ → ℝ := fun ρ u ↦
    (Set.Ioc 0 (Real.sqrt ρ)).indicator
      (fun u ↦ (TauCeti.Real.erfc u / 2) * g (u / Real.sqrt ρ) *
        (Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N)) u
  let bound : ℝ → ℝ := fun u ↦
    (1 + (C / K) * (2 : ℝ) ^ N) *
      ((TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ N)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
    (integrableOn_erfc_pow_mul_one_add_abs_log hN N).const_mul (1 + (C / K) * (2 : ℝ) ^ N)
  have hΦ_dct : Tendsto (fun ρ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), Φ ρ u) atTop (𝓝 I_N) := by
    rw [show I_N = ∫ u in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) from
      (integral_Ioi_erfc_div_two_mul_odd_pow hN).symm]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun ρ ↦
        (Measurable.indicator
          ((((TauCeti.Real.continuous_erfc.measurable.div_const 2).mul
            (hg_meas.comp (measurable_id.div_const (Real.sqrt ρ)))).mul measurable_const).div_const
            _) measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
      have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ
      have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
      have hlog_ge2 : 2 ≤ Real.log ρ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
      have hL2 : 1 ≤ Real.log ρ / 2 := by linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have herfc_pos := TauCeti.Real.erfc_pos u
      dsimp only [Φ, bound]
      by_cases hmem : u ∈ Set.Ioc 0 (Real.sqrt ρ)
      · rw [Set.indicator_of_mem hmem]
        let y : ℝ := u / Real.sqrt ρ
        have hy_mem : y ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨div_pos hu_pos hsqrt_pos, (div_le_one hsqrt_pos).mpr hmem.2⟩
        have hg_nn : 0 ≤ g y := hg_nonneg y
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hg_up : g y ≤ K * y ^ (2 * N - 1) * (-Real.log y) ^ N +
            C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1) := by
          linarith [(le_abs_self _).trans (hg_asymp y hy_mem)]
        have hlog_y : -Real.log y = Real.log ρ / 2 - Real.log u := by
          dsimp only [y]
          rw [Real.log_div hu_pos.ne' hsqrt_pos.ne', Real.log_sqrt hρ_pos.le]; ring
        have hnlog_nn : 0 ≤ -Real.log y :=
          neg_nonneg.mpr (Real.log_nonpos hy_mem.1.le hy_mem.2)
        have hp1 : (-Real.log y) ^ N ≤ (Real.log ρ / 2) ^ N * (1 + |Real.log u|) ^ N := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ hnlog_nn
            (by nlinarith [neg_le_abs (Real.log u), abs_nonneg (Real.log u)]) N
        have hp2 : (1 - Real.log y) ^ (N - 1) ≤
            (Real.log ρ / 2) ^ N * ((2 : ℝ) ^ N * (1 + |Real.log u|) ^ N) := by
          have hstep1 : (1 - Real.log y) ^ (N - 1) ≤
              (Real.log ρ / 2) ^ (N - 1) * (2 * (1 + |Real.log u|)) ^ (N - 1) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by linarith)
              (by nlinarith [neg_le_abs (Real.log u), abs_nonneg (Real.log u)]) (N - 1)
          have hstep2 : (Real.log ρ / 2) ^ (N - 1) ≤ (Real.log ρ / 2) ^ N :=
            pow_le_pow_right₀ hL2 (Nat.sub_le N 1)
          have hstep3 : (2 * (1 + |Real.log u|)) ^ (N - 1) ≤
              (2 : ℝ) ^ N * (1 + |Real.log u|) ^ N := by
            rw [← mul_pow]
            exact pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log u)]) (Nat.sub_le N 1)
          exact hstep1.trans (mul_le_mul hstep2 hstep3 (by positivity) (by positivity))
        have hy_pow : y ^ (2 * N - 1) * (Real.sqrt ρ) ^ (2 * N - 1) = u ^ (2 * N - 1) := by
          rw [← mul_pow]; congr 1; exact div_mul_cancel₀ u hsqrt_pos.ne'
        have hnum_le : g y * (Real.sqrt ρ) ^ (2 * N - 1) ≤
            u ^ (2 * N - 1) * (K * (-Real.log y) ^ N + C * (1 - Real.log y) ^ (N - 1)) := by
          calc g y * (Real.sqrt ρ) ^ (2 * N - 1)
              ≤ (K * y ^ (2 * N - 1) * (-Real.log y) ^ N +
                  C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1)) *
                  (Real.sqrt ρ) ^ (2 * N - 1) :=
                mul_le_mul_of_nonneg_right hg_up (by positivity)
            _ = (y ^ (2 * N - 1) * (Real.sqrt ρ) ^ (2 * N - 1)) *
                  (K * (-Real.log y) ^ N + C * (1 - Real.log y) ^ (N - 1)) := by ring
            _ = u ^ (2 * N - 1) *
                  (K * (-Real.log y) ^ N + C * (1 - Real.log y) ^ (N - 1)) := by rw [hy_pow]
        calc (TauCeti.Real.erfc u / 2) * g y * (Real.sqrt ρ) ^ (2 * N - 1) /
              (K * (Real.log ρ / 2) ^ N)
            = (TauCeti.Real.erfc u / 2) * (g y * (Real.sqrt ρ) ^ (2 * N - 1)) /
                (K * (Real.log ρ / 2) ^ N) := by ring
          _ ≤ (TauCeti.Real.erfc u / 2) *
                (u ^ (2 * N - 1) * (K * (-Real.log y) ^ N + C * (1 - Real.log y) ^ (N - 1))) /
                (K * (Real.log ρ / 2) ^ N) := by gcongr
          _ ≤ (TauCeti.Real.erfc u / 2) *
                (u ^ (2 * N - 1) *
                  (K * ((Real.log ρ / 2) ^ N * (1 + |Real.log u|) ^ N) +
                    C * ((Real.log ρ / 2) ^ N * ((2 : ℝ) ^ N * (1 + |Real.log u|) ^ N)))) /
                (K * (Real.log ρ / 2) ^ N) := by gcongr
          _ = (1 + (C / K) * (2 : ℝ) ^ N) *
                ((TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (1 + |Real.log u|) ^ N) := by
              have hLP_ne : (Real.log ρ / 2) ^ N ≠ 0 := by positivity
              field_simp [hK.ne', hLP_ne]
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have herfc_pos := TauCeti.Real.erfc_pos u
      have hhalf_top : Tendsto (fun ρ : ℝ ↦ Real.log ρ / 2) atTop atTop :=
        Real.tendsto_log_atTop.atTop_div_const two_pos
      have hmain_u : Tendsto
          (fun ρ : ℝ ↦ (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) *
            (1 - Real.log u / (Real.log ρ / 2)) ^ N)
          atTop (𝓝 ((TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1))) := by
        have hpow1 : Tendsto (fun ρ : ℝ ↦ (1 - Real.log u / (Real.log ρ / 2)) ^ N)
            atTop (𝓝 ((1 - 0 : ℝ) ^ N)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hhalf_top)).pow N
        simpa using hpow1.const_mul ((TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1))
      let errConst : ℝ := (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * (C / K) *
        (2 * (1 + |Real.log u|)) ^ (N - 1)
      have herr0 : Tendsto (fun ρ : ℝ ↦ errConst / (Real.log ρ / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hhalf_top
      have hdiff_zero : Tendsto
          (fun ρ : ℝ ↦ Φ ρ u - (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) *
            (1 - Real.log u / (Real.log ρ / 2)) ^ N)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr0
        filter_upwards [eventually_ge_atTop (max (u ^ 2) (Real.exp 2))] with ρ hρ
        have hρ_exp : Real.exp 2 ≤ ρ := (le_max_right _ _).trans hρ
        have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ_exp
        have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
        have hu_le_sqrt : u ≤ Real.sqrt ρ := by
          rw [← Real.sqrt_sq hu_pos.le]; exact Real.sqrt_le_sqrt ((le_max_left _ _).trans hρ)
        have hlog_ge2 : 2 ≤ Real.log ρ := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ_exp
        have hL2 : 1 ≤ Real.log ρ / 2 := by linarith
        let y : ℝ := u / Real.sqrt ρ
        have hy_mem : y ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨div_pos hu_pos hsqrt_pos, (div_le_one hsqrt_pos).mpr hu_le_sqrt⟩
        have hlog_y : -Real.log y = Real.log ρ / 2 - Real.log u := by
          dsimp only [y]
          rw [Real.log_div hu_pos.ne' hsqrt_pos.ne', Real.log_sqrt hρ_pos.le]; ring
        have hp2 : (1 - Real.log y) ^ (N - 1) ≤
            (Real.log ρ / 2) ^ (N - 1) * (2 * (1 + |Real.log u|)) ^ (N - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith [Real.log_nonpos hy_mem.1.le hy_mem.2])
            (by nlinarith [neg_le_abs (Real.log u), abs_nonneg (Real.log u)]) (N - 1)
        have hy_pow : y ^ (2 * N - 1) * (Real.sqrt ρ) ^ (2 * N - 1) = u ^ (2 * N - 1) := by
          rw [← mul_pow]; congr 1; exact div_mul_cancel₀ u hsqrt_pos.ne'
        have h_id : Φ ρ u - (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) *
            (1 - Real.log u / (Real.log ρ / 2)) ^ N =
            (TauCeti.Real.erfc u / 2) *
              (g y - K * y ^ (2 * N - 1) * (-Real.log y) ^ N) *
              (Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N) := by
          dsimp only [Φ]
          rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 (Real.sqrt ρ) from ⟨hu_pos, hu_le_sqrt⟩)]
          have hlog_ne : Real.log ρ ≠ 0 := by linarith
          have hLP_ne : Real.log ρ / 2 ≠ 0 := by linarith
          have hratio : 1 - Real.log u / (Real.log ρ / 2) =
              (-Real.log y) / (Real.log ρ / 2) := by rw [hlog_y]; field_simp [hLP_ne]
          have hLPN : (Real.log ρ / 2) ^ N ≠ 0 := pow_ne_zero N hLP_ne
          rw [hratio, div_pow (-Real.log y) (Real.log ρ / 2), ← hy_pow]
          field_simp [hK.ne', hLPN]
          dsimp only [y]
        rw [Real.norm_eq_abs, h_id, abs_div, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ TauCeti.Real.erfc u / 2),
          abs_of_pos (pow_pos hsqrt_pos _),
          abs_of_pos (by positivity : 0 < K * (Real.log ρ / 2) ^ N)]
        have hpow_N : (Real.log ρ / 2) ^ N =
            (Real.log ρ / 2) ^ (N - 1) * (Real.log ρ / 2) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
        calc (TauCeti.Real.erfc u / 2) *
              |g y - K * y ^ (2 * N - 1) * (-Real.log y) ^ N| *
              (Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N)
            ≤ (TauCeti.Real.erfc u / 2) *
                (C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1)) *
                (Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N) := by
              gcongr; exact hg_asymp y hy_mem
          _ = (TauCeti.Real.erfc u / 2) *
                (y ^ (2 * N - 1) * (Real.sqrt ρ) ^ (2 * N - 1)) *
                C * (1 - Real.log y) ^ (N - 1) / (K * (Real.log ρ / 2) ^ N) := by ring
          _ ≤ (TauCeti.Real.erfc u / 2) * u ^ (2 * N - 1) * C *
                ((Real.log ρ / 2) ^ (N - 1) * (2 * (1 + |Real.log u|)) ^ (N - 1)) /
                (K * (Real.log ρ / 2) ^ N) := by rw [hy_pow]; gcongr
          _ = errConst / (Real.log ρ / 2) := by
              rw [hpow_N]; dsimp only [errConst]
              have hLP1 : (Real.log ρ / 2) ^ (N - 1) ≠ 0 := by positivity
              have hLP0 : Real.log ρ / 2 ≠ 0 := by linarith
              field_simp [hK.ne', hLP1, hLP0]
      simpa using hmain_u.add hdiff_zero
  have hmain_lim : Tendsto (fun ρ : ℝ ↦
      (∫ y in Set.Ioc (0 : ℝ) 1, (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) / D ρ)
      atTop (𝓝 1) := by
    have hdiv := hΦ_dct.div_const I_N
    rw [div_self hI_N_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
    have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ
    have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
    have hlog_ge2 : 2 ≤ Real.log ρ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
    have hLP_ne : (Real.log ρ / 2) ^ N ≠ 0 := by
      have : 0 < Real.log ρ / 2 := by linarith
      positivity
    have hΦ_int : ∫ u in Set.Ioi (0 : ℝ), Φ ρ u =
        ((Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N)) *
          ∫ u in Set.Ioc 0 (Real.sqrt ρ), (TauCeti.Real.erfc u / 2) * g (u / Real.sqrt ρ) := by
      dsimp only [Φ]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
      have hcongr : Set.EqOn
          (fun u : ℝ ↦ (TauCeti.Real.erfc u / 2) * g (u / Real.sqrt ρ) *
            (Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N))
          (fun u : ℝ ↦ ((Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N)) *
            ((TauCeti.Real.erfc u / 2) * g (u / Real.sqrt ρ)))
          (Set.Ioc 0 (Real.sqrt ρ)) := fun _ _ ↦ by dsimp only; ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
    have hsub_cov : ∫ u in Set.Ioc 0 (Real.sqrt ρ),
        (TauCeti.Real.erfc u / 2) * g (u / Real.sqrt ρ) =
        Real.sqrt ρ * ∫ y in Set.Ioc (0 : ℝ) 1,
          (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y := by
      rw [← intervalIntegral.integral_of_le hsqrt_pos.le,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hcomp := intervalIntegral.integral_comp_div
        (fun y : ℝ ↦ (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) hsqrt_pos.ne'
          (a := 0) (b := Real.sqrt ρ)
      rw [zero_div, div_self hsqrt_pos.ne', smul_eq_mul] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_div_cancel₀ u hsqrt_pos.ne']
    have hsqrt_2N : (Real.sqrt ρ) ^ (2 * N - 1) * Real.sqrt ρ = ρ ^ N := by
      have h1 : (Real.sqrt ρ) ^ (2 * N - 1) * Real.sqrt ρ = (Real.sqrt ρ) ^ (2 * N) := by
        conv_rhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, pow_succ]
      rw [h1, pow_mul, Real.sq_sqrt hρ_pos.le]
    rw [hΦ_int, hsub_cov]
    dsimp only [D]
    rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast]
    have hρN_ne : ρ ^ N ≠ 0 := (pow_pos hρ_pos N).ne'
    calc ((Real.sqrt ρ) ^ (2 * N - 1) / (K * (Real.log ρ / 2) ^ N) *
          (Real.sqrt ρ * ∫ y in Set.Ioc (0 : ℝ) 1,
            (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y)) / I_N
        = (((Real.sqrt ρ) ^ (2 * N - 1) * Real.sqrt ρ) *
            ∫ y in Set.Ioc (0 : ℝ) 1,
              (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) /
            (K * (Real.log ρ / 2) ^ N * I_N) := by ring
      _ = (ρ ^ N * ∫ y in Set.Ioc (0 : ℝ) 1,
            (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) /
            (K * (Real.log ρ / 2) ^ N * I_N) := by rw [hsqrt_2N]
      _ = (∫ y in Set.Ioc (0 : ℝ) 1,
            (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) /
            (K * (Real.log ρ / 2) ^ N * I_N * (ρ ^ N)⁻¹) := by
          field_simp [hK.ne', hLP_ne, hI_N_pos.ne', hρN_ne]
  -- Step 3: Recombine `(0, 1]` and `(1, ∞)`
  have hsum := hmain_lim.add htail_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ _
  have hint_full := integrableOn_erfc_mul_of_exp_tail hN B hc ρ hg_meas hg_nonneg hg_tail
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : ∫ y in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y =
      (∫ y in Set.Ioc (0 : ℝ) 1, (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) +
        ∫ y in Set.Ioi (1 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y := by
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set (hunion ▸ Set.subset_union_left))
      (hint_full.mono_set (hunion ▸ Set.subset_union_right))]
  rw [hsplit, add_div]

/-- Natural-power variant of `tendsto_ber_integral_of_log_asymp` written with `(ρ ^ N)⁻¹`. -/
theorem tendsto_ber_integral_of_log_asymp_inv_pow {N : ℕ} (hN : 1 ≤ N)
    {K C B c : ℝ} (hK : 0 < K) (hC : 0 < C) (hB : 0 < B) (hc : 0 < c)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hg_asymp : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      |g y - K * y ^ (2 * N - 1) * (-Real.log y) ^ N| ≤
        C * y ^ (2 * N - 1) * (1 - Real.log y) ^ (N - 1))
    (hg_tail : ∀ y > 0, g y ≤ B * y ^ (N - 1) * Real.exp (-c * y)) :
    Tendsto (fun ρ : ℝ ↦
      (∫ y in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2) * g y) /
        (K * (Real.log ρ / 2) ^ N *
          (Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi)) *
          (ρ ^ N)⁻¹))
      atTop (𝓝 1) := by
  refine (tendsto_ber_integral_of_log_asymp hN hK hC hB hc hg_meas hg_nonneg hg_asymp
    hg_tail).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [Real.rpow_neg hρ.le, Real.rpow_natCast]

/-! ### Section 3: Repaired Asymptotic BER Integral & `tan π` Analysis -/

/-- Repaired asymptotic BPSK BER integral obtained by integrating
$\frac{1}{2}\mathrm{erfc}(\sqrt{w})$ against the small-SNR density in $w = x^2$. -/
def repairedPe3Integral (L ρ : ℝ) (N : ℕ) : ℝ :=
  ((asympCoeff L / ρ) ^ N / (4 * Real.Gamma (2 * N))) *
    ∫ w in Set.Ioi (0 : ℝ),
      TauCeti.Real.erfc (Real.sqrt w) * w ^ (N - 1) *
        (Real.log (Real.sqrt ρ / Real.sqrt w)) ^ N

/-- Defining equation for `repairedPe3Integral`. -/
theorem repairedPe3Integral_def (L ρ : ℝ) (N : ℕ) :
    repairedPe3Integral L ρ N =
      ((asympCoeff L / ρ) ^ N / (4 * Real.Gamma (2 * N))) *
        ∫ w in Set.Ioi (0 : ℝ),
          TauCeti.Real.erfc (Real.sqrt w) * w ^ (N - 1) *
            (Real.log (Real.sqrt ρ / Real.sqrt w)) ^ N :=
  (rfl)

/-- Change of variables $w = x^2$ identifying `repairedPe3Integral` with the `erfc(x) / 2`
integral against the repaired small-argument `sqrtSNR` density for `1 ≤ N` and `0 < ρ`. -/
theorem repairedPe3Integral_eq_erfc_integral (L : ℝ) {ρ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hρ : 0 < ρ) :
    repairedPe3Integral L ρ N =
      ∫ x in Set.Ioi (0 : ℝ),
        (TauCeti.Real.erfc x / 2) *
          ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) *
            (Real.log (Real.sqrt ρ / x)) ^ N / Real.Gamma (2 * N)) := by
  have hsqrt_ρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  let φ : ℝ → ℝ := fun x ↦ x ^ 2
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (2 * x) x := fun x _ ↦ by
    simpa [φ] using hasDerivAt_pow 2 x
  have hinj : Set.InjOn φ (Set.Ioi 0) :=
    (pow_left_strictMonoOn₀ two_ne_zero).injOn.mono fun _ hx ↦ le_of_lt hx
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext w; simp only [Set.mem_image, Set.mem_Ioi, φ]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ sq_pos_of_pos hx,
      fun hw ↦ ⟨Real.sqrt w, Real.sqrt_pos.mpr hw, Real.sq_sqrt hw.le⟩⟩
  let H : ℝ → ℝ := fun w ↦
    TauCeti.Real.erfc (Real.sqrt w) * w ^ (N - 1) * (Real.log (Real.sqrt ρ / Real.sqrt w)) ^ N
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hinj H
  rw [himg] at hcov
  rw [repairedPe3Integral_def, show (∫ w in Set.Ioi (0 : ℝ),
      TauCeti.Real.erfc (Real.sqrt w) * w ^ (N - 1) *
        (Real.log (Real.sqrt ρ / Real.sqrt w)) ^ N) = ∫ w in Set.Ioi (0 : ℝ), H w from rfl, hcov]
  have hcongr_lhs : Set.EqOn (fun x : ℝ ↦ |2 * x| • H (φ x))
      (fun x : ℝ ↦ 2 * (TauCeti.Real.erfc x * x ^ (2 * N - 1) *
        (Real.log ρ / 2 - Real.log x) ^ N)) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only [H, φ]
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * x), Real.sqrt_sq hx_pos.le,
      Real.log_div hsqrt_ρ.ne' hx_pos.ne', Real.log_sqrt hρ.le, ← pow_mul]
    have hpow : x * x ^ (2 * (N - 1)) = x ^ (2 * N - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    calc 2 * x * (TauCeti.Real.erfc x * x ^ (2 * (N - 1)) * (Real.log ρ / 2 - Real.log x) ^ N)
        = 2 * (TauCeti.Real.erfc x * (x * x ^ (2 * (N - 1))) *
            (Real.log ρ / 2 - Real.log x) ^ N) := by ring
      _ = 2 * (TauCeti.Real.erfc x * x ^ (2 * N - 1) *
            (Real.log ρ / 2 - Real.log x) ^ N) := by rw [hpow]
  have hcongr_rhs : Set.EqOn
      (fun x : ℝ ↦ (TauCeti.Real.erfc x / 2) *
        ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) *
          (Real.log (Real.sqrt ρ / x)) ^ N / Real.Gamma (2 * N)))
      (fun x : ℝ ↦ ((asympCoeff L / ρ) ^ N / (2 * Real.Gamma (2 * N))) *
        (TauCeti.Real.erfc x * x ^ (2 * N - 1) * (Real.log ρ / 2 - Real.log x) ^ N))
      (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only
    rw [Real.log_div hsqrt_ρ.ne' hx_pos.ne', Real.log_sqrt hρ.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_lhs, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi hcongr_rhs, integral_const_mul]
  ring

/-- High-SNR asymptotic limit of `repairedPe3Integral`: for `2 < L` and `1 ≤ N`,
`repairedPe3Integral L ρ N` is asymptotic as `ρ → ∞` to
`(2 * L * tan (π / L) / π) ^ N * (log ρ) ^ N * Gamma (N + 1 / 2) /
  (4 * N * √π * Gamma (2 * N)) * ρ ^ (-N)`. -/
theorem tendsto_repairedPe3Integral_div {L : ℝ} (hL : 2 < L) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun ρ : ℝ ↦
      repairedPe3Integral L ρ N /
        ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N *
          Real.Gamma ((N : ℝ) + 1 / 2) /
          (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * N)) *
          ρ ^ (-(N : ℝ))))
      atTop (𝓝 1) := by
  let I_N : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) / (4 * (N : ℝ) * Real.sqrt Real.pi)
  have hI_N_pos : 0 < I_N := by
    dsimp only [I_N]
    have hgamma : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hdct : Tendsto (fun ρ : ℝ ↦
      ∫ x in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) *
        (1 - 2 * Real.log x / Real.log ρ) ^ N)
      atTop (𝓝 I_N) := by
    rw [show I_N = ∫ x in Set.Ioi (0 : ℝ), (TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) from
      (integral_Ioi_erfc_div_two_mul_odd_pow hN).symm]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) * (1 + |Real.log x|) ^ N)
      ?_ ?_ (integrableOn_erfc_pow_mul_one_add_abs_log hN N) ?_
    · exact Eventually.of_forall fun ρ ↦ (by fun_prop : Measurable fun x : ℝ ↦
        (TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) *
          (1 - 2 * Real.log x / Real.log ρ) ^ N).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
      have hlog_ge2 : 2 ≤ Real.log ρ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := hx
      have herfc_nn : 0 ≤ TauCeti.Real.erfc x / 2 :=
        div_nonneg (TauCeti.Real.erfc_pos x).le zero_le_two
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg herfc_nn,
        abs_of_pos (pow_pos hx_pos _), abs_pow]
      gcongr
      calc |1 - 2 * Real.log x / Real.log ρ|
          ≤ |1| + |-(2 * Real.log x / Real.log ρ)| := by
            simpa [sub_eq_add_neg] using abs_add_le (1 : ℝ) (-(2 * Real.log x / Real.log ρ))
        _ = 1 + 2 * |Real.log x| / Real.log ρ := by
            rw [abs_one, abs_neg, abs_div, abs_mul, abs_of_pos two_pos,
              abs_of_pos (by linarith : 0 < Real.log ρ)]
        _ ≤ 1 + 2 * |Real.log x| / 2 := by gcongr
        _ = 1 + |Real.log x| := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hpow1 : Tendsto (fun ρ : ℝ ↦ (1 - 2 * Real.log x / Real.log ρ) ^ N)
          atTop (𝓝 ((1 - 0 : ℝ) ^ N)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).pow N
      simpa using hpow1.const_mul ((TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1))
  have hdiv_I := hdct.div_const I_N
  rw [div_self hI_N_pos.ne'] at hdiv_I
  refine hdiv_I.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with ρ hρ
  have hρ_pos : 0 < ρ := (Real.exp_pos 2).trans_le hρ
  have hsqrt_ρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hlog_ge2 : 2 ≤ Real.log ρ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hρ
  have hlog_pos : 0 < Real.log ρ := by linarith
  have hA_pos : 0 < asympCoeff L := asympCoeff_pos hL
  have hGamma2N : 0 < Real.Gamma (2 * N) := Real.Gamma_pos_of_pos (by positivity)
  rw [repairedPe3Integral_eq_erfc_integral L hN hρ_pos]
  have hcongr_int : Set.EqOn
      (fun x : ℝ ↦ (TauCeti.Real.erfc x / 2) *
        ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) *
          (Real.log (Real.sqrt ρ / x)) ^ N / Real.Gamma (2 * N)))
      (fun x : ℝ ↦ ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N /
        Real.Gamma (2 * N) * ρ ^ (-(N : ℝ))) *
        ((TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) * (1 - 2 * Real.log x / Real.log ρ) ^ N))
      (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only
    rw [Real.log_div hsqrt_ρ.ne' hx_pos.ne', Real.log_sqrt hρ_pos.le,
      Real.rpow_neg hρ_pos.le, Real.rpow_natCast]
    have hlog_fac : Real.log ρ / 2 - Real.log x =
        (Real.log ρ / 2) * (1 - 2 * Real.log x / Real.log ρ) := by field_simp [hlog_pos.ne']
    have hcoeff_fac : (asympCoeff L / ρ) ^ N * (Real.log ρ / 2) ^ N =
        (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N * (ρ ^ N)⁻¹ := by
      calc (asympCoeff L / ρ) ^ N * (Real.log ρ / 2) ^ N
          = (asympCoeff L / 2) ^ N * (Real.log ρ) ^ N * (ρ ^ N)⁻¹ := by
            rw [div_pow, div_pow, div_pow]; ring
        _ = (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N * (ρ ^ N)⁻¹ := by
            rw [asympCoeff_def]; congr 2; ring
    rw [hlog_fac, mul_pow]
    calc TauCeti.Real.erfc x / 2 *
          ((asympCoeff L / ρ) ^ N * x ^ (2 * N - 1) *
            ((Real.log ρ / 2) ^ N * (1 - 2 * Real.log x / Real.log ρ) ^ N) / Real.Gamma (2 * N))
        = (((asympCoeff L / ρ) ^ N * (Real.log ρ / 2) ^ N) / Real.Gamma (2 * N)) *
            ((TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) *
              (1 - 2 * Real.log x / Real.log ρ) ^ N) := by ring
      _ = ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N /
            Real.Gamma (2 * N) * (ρ ^ N)⁻¹) *
            ((TauCeti.Real.erfc x / 2) * x ^ (2 * N - 1) *
              (1 - 2 * Real.log x / Real.log ρ) ^ N) := by rw [hcoeff_fac]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_int, integral_const_mul]
  have htan_pos : 0 < 2 * L * Real.tan (Real.pi / L) / Real.pi := by
    have := hA_pos
    rw [asympCoeff_def] at this
    linarith [show 4 * L * Real.tan (Real.pi / L) / Real.pi =
      2 * (2 * L * Real.tan (Real.pi / L) / Real.pi) by ring]
  have hC_pos : 0 < (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N /
      Real.Gamma (2 * N) * ρ ^ (-(N : ℝ)) := by
    have := Real.rpow_pos_of_pos hρ_pos (-(N : ℝ))
    positivity
  have hden_eq : (2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N *
      Real.Gamma ((N : ℝ) + 1 / 2) /
      (4 * (N : ℝ) * Real.sqrt Real.pi * Real.Gamma (2 * N)) * ρ ^ (-(N : ℝ)) =
      ((2 * L * Real.tan (Real.pi / L) / Real.pi) ^ N * (Real.log ρ) ^ N /
        Real.Gamma (2 * N) * ρ ^ (-(N : ℝ))) * I_N := by dsimp only [I_N]; ring
  rw [hden_eq, mul_div_mul_left _ _ hC_pos.ne']

/-- Literal printed asymptotic BER integral carrying `Real.tan Real.pi` in the prefactor. -/
def literalPe3Integral (L ρ : ℝ) (N : ℕ) : ℝ :=
  ((2 * L * Real.tan Real.pi / (ρ * Real.pi)) ^ N / (2 * Real.Gamma (2 * N))) *
    ∫ x in Set.Ioi (0 : ℝ),
      TauCeti.Real.erfc (Real.sqrt x) * x ^ (N - 1) * (Real.log (ρ * Real.sqrt x)) ^ N

/-- Defining equation for `literalPe3Integral`. -/
theorem literalPe3Integral_def (L ρ : ℝ) (N : ℕ) :
    literalPe3Integral L ρ N =
      ((2 * L * Real.tan Real.pi / (ρ * Real.pi)) ^ N / (2 * Real.Gamma (2 * N))) *
        ∫ x in Set.Ioi (0 : ℝ),
          TauCeti.Real.erfc (Real.sqrt x) * x ^ (N - 1) * (Real.log (ρ * Real.sqrt x)) ^ N :=
  (rfl)

/-- For `1 ≤ N`, `literalPe3Integral L ρ N` vanishes identically because `Real.tan Real.pi = 0`. -/
theorem literalPe3Integral_eq_zero (L ρ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    literalPe3Integral L ρ N = 0 := by
  rw [literalPe3Integral_def, Real.tan_pi, mul_zero, zero_div, zero_pow (by omega), zero_div,
    zero_mul]

/-! ### Section 4: Exact 1-Bit (`L = 2`) Erlang/Gamma Law, Normalized SNR PDF, and High-SNR BER -/

private lemma expMeasure_two_eq_gammaMeasure_one_two :
    ProbabilityTheory.expMeasure 2 = ProbabilityTheory.gammaMeasure 1 2 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ z ∂volume, z ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with z hz
  rw [ProbabilityTheory.exponentialPDF_eq]
  rcases lt_or_gt_of_ne hz with hz0 | hz0
  · rw [ite_eq_right (not_le.mpr hz0), ENNReal.ofReal_zero]
    change 0 = ProbabilityTheory.gammaPDF 1 2 z
    rw [ProbabilityTheory.gammaPDF_of_neg hz0]
  · rw [ite_eq_left hz0.le, TauCeti.Probability.gammaPDFReal_of_nonneg hz0.le]
    congr 1
    rw [Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero]
    ring

private lemma convolutionPower_gammaMeasure_one_two {N : ℕ} (hN : 1 ≤ N) :
    (ProbabilityTheory.gammaMeasure 1 2).convolutionPower N =
      ProbabilityTheory.gammaMeasure N 2 := by
  induction N, hN using Nat.le_induction with
  | base => rw [Measure.convolutionPower_one, Nat.cast_one]
  | succ k hk ih =>
    have hk_pos : 0 < (k : ℝ) := by positivity
    rw [Measure.convolutionPower_succ, ih,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure hk_pos one_pos two_pos,
      Nat.cast_add, Nat.cast_one]

/-- Exact Erlang/Gamma law for 1-bit quantization (`L = 2`): for `1 ≤ N`, the combined channel
amplitude `combinedAmplitude` follows `ProbabilityTheory.gammaMeasure N 2`. -/
theorem hasLaw_oneBit_combinedAmplitude_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    ProbabilityTheory.HasLaw
      (fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω))
      (ProbabilityTheory.gammaMeasure N 2) P := by
  have hind := iIndepFun_elementGain (P := P) (L := 2) (h := h) (g := g) (θ := θ)
  have hlaw_each : ∀ i : Fin N,
      ProbabilityTheory.HasLaw (fun ω ↦ h i ω * g i ω * Real.cos (θ i ω))
        (ProbabilityTheory.gammaMeasure 1 2) P := by
    intro i
    rw [← expMeasure_two_eq_gammaMeasure_one_two]
    simpa only [elementGain_def] using
      remark1_oneBit_channel_hasLaw_expMeasure (P := P) (h := h) (g := g) (θ := θ) i
  have hsum := hind.hasLaw_sum_convolutionPower hlaw_each
  rw [Fintype.card_fin, convolutionPower_gammaMeasure_one_two hN] at hsum
  have hfun : (∑ i : Fin N, fun ω ↦ h i ω * g i ω * Real.cos (θ i ω)) =
      fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) := by
    ext ω; simp [combinedAmplitude_def, elementGain_def]
  rwa [hfun] at hsum

/-- Exact Laplace transform `(s / 2 + 1) ^ (-N)` of the combined channel amplitude in a 1-bit
(`L = 2`) RIS phase-error channel for `1 ≤ N` and `-2 < s`. -/
theorem oneBitCombinedAmplitudeLaplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {s : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hs : -2 < s)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    ∫ ω, Real.exp (-s * combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ∂P =
      (s / 2 + 1) ^ (-(N : ℝ)) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hlaw := hasLaw_oneBit_combinedAmplitude_gammaMeasure (P := P) (h := h) (g := g) (θ := θ) hN
  have hmeas_exp : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-s * y))
      (ProbabilityTheory.gammaMeasure N 2) :=
    (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-s * y)).aestronglyMeasurable
  have hint_map := integral_map hlaw.aemeasurable (hlaw.map_eq ▸ hmeas_exp)
  rw [← hint_map, hlaw.map_eq]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hN_pos two_pos (by linarith : -s < 2)
  rw [ProbabilityTheory.mgf] at hmgf
  simpa [id_eq, show 1 - -s / 2 = s / 2 + 1 by ring] using hmgf

/-- Exact probability density function of the normalized instantaneous SNR `γ / ρ` for 1-bit
(`L = 2`) quantization: `2 ^ (N - 1) * u ^ (N / 2 - 1) / Gamma N * exp (-2 * √u)` on `(0, ∞)`. -/
def oneBitNormalizedSNRPDF (N : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    (2 : ℝ) ^ (N - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u)
  else 0

/-- Defining equation for `oneBitNormalizedSNRPDF`. -/
theorem oneBitNormalizedSNRPDF_def (N : ℕ) (u : ℝ) :
    oneBitNormalizedSNRPDF N u =
      if 0 < u then
        (2 : ℝ) ^ (N - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u)
      else 0 :=
  (rfl)

/-- Evaluation of `oneBitNormalizedSNRPDF` on `(0, ∞)`. -/
@[simp]
theorem oneBitNormalizedSNRPDF_of_pos {N : ℕ} {u : ℝ} (hu : 0 < u) :
    oneBitNormalizedSNRPDF N u =
      (2 : ℝ) ^ (N - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u) := by
  rw [oneBitNormalizedSNRPDF_def, ite_eq_left hu]

/-- Evaluation of `oneBitNormalizedSNRPDF` on `(-∞, 0]`. -/
@[simp]
theorem oneBitNormalizedSNRPDF_of_nonpos {N : ℕ} {u : ℝ} (hu : u ≤ 0) :
    oneBitNormalizedSNRPDF N u = 0 := by
  rw [oneBitNormalizedSNRPDF_def, ite_eq_right (not_lt.mpr hu)]

/-- Nonnegativity of `oneBitNormalizedSNRPDF` everywhere on `ℝ` for `1 ≤ N`. -/
theorem oneBitNormalizedSNRPDF_nonneg {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    0 ≤ oneBitNormalizedSNRPDF N u := by
  rw [oneBitNormalizedSNRPDF_def]
  split_ifs with hu
  · have hGamma : 0 < Real.Gamma N := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · exact le_rfl

/-- Borel measurability of `oneBitNormalizedSNRPDF`. -/
@[fun_prop]
theorem measurable_oneBitNormalizedSNRPDF (N : ℕ) : Measurable (oneBitNormalizedSNRPDF N) := by
  rw [show oneBitNormalizedSNRPDF N = fun u ↦ if 0 < u then
      (2 : ℝ) ^ (N - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u)
    else 0 from funext (oneBitNormalizedSNRPDF_def N)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma integral_Ioi_rpow_half_exp_neg_two_sqrt {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ ((N : ℝ) / 2 - 1) * Real.exp (-2 * Real.sqrt u) =
      (2 : ℝ) ^ (1 - (N : ℝ)) * Real.Gamma N := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ u ^ ((N : ℝ) / 2 - 1) * Real.exp (-2 * Real.sqrt u))
      (fun u : ℝ ↦ u ^ ((N : ℝ) / 2 - 1) * Real.exp (-2 * u ^ (1 / 2 : ℝ))) (Set.Ioi 0) :=
    fun _ _ ↦ by simp only [Real.sqrt_eq_rpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num : 0 < (1 / 2 : ℝ))
      (by linarith : -1 < (N : ℝ) / 2 - 1) two_pos]
  rw [show -((N : ℝ) / 2 - 1 + 1) / (1 / 2 : ℝ) = -(N : ℝ) by ring,
    show ((N : ℝ) / 2 - 1 + 1) / (1 / 2 : ℝ) = (N : ℝ) by ring,
    show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
  congr 2; ring

/-- Unit normalization of `oneBitNormalizedSNRPDF` over `(0, ∞)` for `1 ≤ N`. -/
theorem integral_Ioi_oneBitNormalizedSNRPDF {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ), oneBitNormalizedSNRPDF N u = 1 := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hGamma : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
  have hcongr : Set.EqOn (oneBitNormalizedSNRPDF N)
      (fun u : ℝ ↦ ((2 : ℝ) ^ (N - 1) / Real.Gamma N) *
        (u ^ ((N : ℝ) / 2 - 1) * Real.exp (-2 * Real.sqrt u))) (Set.Ioi 0) :=
    fun _ hu ↦ by rw [oneBitNormalizedSNRPDF_of_pos hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_half_exp_neg_two_sqrt hN]
  have hpow2 : (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (1 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_natCast 2 (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add two_pos]
    norm_num
  calc ((2 : ℝ) ^ (N - 1) / Real.Gamma N) * ((2 : ℝ) ^ (1 - (N : ℝ)) * Real.Gamma N)
      = ((2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (1 - (N : ℝ))) *
          (Real.Gamma N / Real.Gamma N) := by ring
    _ = 1 := by rw [hpow2, div_self hGamma, mul_one]

/-- Exact law of the normalized instantaneous SNR `instSNR ρ ... / ρ` for 1-bit (`L = 2`)
quantization when `1 ≤ N` and `0 < ρ`. -/
theorem hasLaw_oneBit_normalizedSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    ProbabilityTheory.HasLaw
      (fun ω ↦ instSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) / ρ)
      (volume.withDensity fun u ↦ ENNReal.ofReal (oneBitNormalizedSNRPDF N u)) P := by
  have hlaw_amp :=
    hasLaw_oneBit_combinedAmplitude_gammaMeasure (P := P) (h := h) (g := g) (θ := θ) hN
  have hsq_meas : Measurable (fun y : ℝ ↦ y ^ 2) := by fun_prop
  have hlaw_sq : ProbabilityTheory.HasLaw
      (fun ω ↦ (combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ^ 2)
      ((ProbabilityTheory.gammaMeasure N 2).map (fun y : ℝ ↦ y ^ 2)) P :=
    ⟨hsq_meas.comp_aemeasurable hlaw_amp.aemeasurable, by
      change Measure.map ((fun y : ℝ ↦ y ^ 2) ∘
        fun ω ↦ combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable
        (hlaw_amp.map_eq ▸ hsq_meas.aemeasurable) hlaw_amp.aemeasurable, hlaw_amp.map_eq]⟩
  have hfun_eq : (fun ω ↦ instSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) / ρ) =
      fun ω ↦ (combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) ^ 2 := by
    ext ω; rw [instSNR_def, mul_div_cancel_left₀ _ hρ.ne']
  rw [hfun_eq]
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (oneBitNormalizedSNRPDF N u)
  have hmap_eq : (ProbabilityTheory.gammaMeasure N 2).map (fun y : ℝ ↦ y ^ 2) =
      volume.withDensity f := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
    have hweight : ProbabilityTheory.gammaPDF N 2 =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t ↦ ENNReal.ofReal (2 * t) * f (t ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      rw [ProbabilityTheory.gammaPDF_of_nonneg ht_pos.le]
      dsimp only [f]
      rw [oneBitNormalizedSNRPDF_of_pos (sq_pos_of_pos ht_pos),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t)]
      congr 1
      rw [Real.sqrt_sq ht_pos.le]
      have ht_pow : t * (t ^ 2) ^ ((N : ℝ) / 2 - 1) = t ^ ((N : ℝ) - 1) := by
        rw [← Real.rpow_two t, ← Real.rpow_mul ht_pos.le,
          show 2 * ((N : ℝ) / 2 - 1) = (N : ℝ) - 2 by ring]
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have h2_pow : (2 : ℝ) * (2 : ℝ) ^ (N - 1) = (2 : ℝ) ^ (N : ℝ) := by
        rw [Real.rpow_natCast]
        conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ, mul_comm]
      exact (calc 2 * t * ((2 : ℝ) ^ (N - 1) * (t ^ 2) ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
            Real.exp (-2 * t))
          = ((2 : ℝ) * (2 : ℝ) ^ (N - 1)) / Real.Gamma N *
              (t * (t ^ 2) ^ ((N : ℝ) / 2 - 1)) * Real.exp (-2 * t) := by ring
        _ = (2 : ℝ) ^ (N : ℝ) / Real.Gamma N * t ^ ((N : ℝ) - 1) * Real.exp (-(2 * t)) := by
            rw [h2_pow, ht_pow, show -2 * t = -(2 * t) by ring]).symm
    rw [withDensity_congr_ae hweight, TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi,
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 0 < u
    · exact Set.indicator_of_mem (s := Set.Ioi 0) hu f
    · dsimp only [f]
      rw [Set.indicator_of_notMem (s := Set.Ioi 0) hu,
        oneBitNormalizedSNRPDF_of_nonpos (not_lt.mp hu), ENNReal.ofReal_zero]
  rwa [hmap_eq] at hlaw_sq

/-- `HasPDF` formulation of `hasLaw_oneBit_normalizedSNR` for `1 ≤ N` and `0 < ρ`. -/
theorem hasPDF_oneBit_normalizedSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    MeasureTheory.HasPDF
      (fun ω ↦ instSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) / ρ) P ∧
      P.map (fun ω ↦ instSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω) / ρ) =
        volume.withDensity fun u ↦ ENNReal.ofReal (oneBitNormalizedSNRPDF N u) := by
  have hlaw := hasLaw_oneBit_normalizedSNR (P := P) (h := h) (g := g) (θ := θ) hN hρ
  exact ⟨TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_oneBitNormalizedSNRPDF N)).aemeasurable hlaw,
    hlaw.map_eq⟩

/-- Literal printed normalized SNR formula for `L = 2` carrying `2 ^ (N / 2 - 1)` instead of
`2 ^ (N - 1)`. -/
def literalOneBitNormalizedSNRPDF (N : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
      Real.exp (-2 * Real.sqrt u)
  else 0

/-- Defining equation for `literalOneBitNormalizedSNRPDF`. -/
theorem literalOneBitNormalizedSNRPDF_def (N : ℕ) (u : ℝ) :
    literalOneBitNormalizedSNRPDF N u =
      if 0 < u then
        (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
          Real.exp (-2 * Real.sqrt u)
      else 0 :=
  (rfl)

/-- Evaluation of `literalOneBitNormalizedSNRPDF` on `(0, ∞)`. -/
@[simp]
theorem literalOneBitNormalizedSNRPDF_of_pos {N : ℕ} {u : ℝ} (hu : 0 < u) :
    literalOneBitNormalizedSNRPDF N u =
      (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
        Real.exp (-2 * Real.sqrt u) := by
  rw [literalOneBitNormalizedSNRPDF_def, ite_eq_left hu]

/-- Evaluation of `literalOneBitNormalizedSNRPDF` on `(-∞, 0]`. -/
@[simp]
theorem literalOneBitNormalizedSNRPDF_of_nonpos {N : ℕ} {u : ℝ} (hu : u ≤ 0) :
    literalOneBitNormalizedSNRPDF N u = 0 := by
  rw [literalOneBitNormalizedSNRPDF_def, ite_eq_right (not_lt.mpr hu)]

/-- Total integral of `literalOneBitNormalizedSNRPDF N` over `(0, ∞)` equals `2 ^ (-N / 2)` for
`1 ≤ N`, rather than `1`. -/
theorem integral_Ioi_literalOneBitNormalizedSNRPDF {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ), literalOneBitNormalizedSNRPDF N u = (2 : ℝ) ^ (-(N : ℝ) / 2) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hGamma : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
  have hcongr : Set.EqOn (literalOneBitNormalizedSNRPDF N)
      (fun u : ℝ ↦ ((2 : ℝ) ^ ((N : ℝ) / 2 - 1) / Real.Gamma N) *
        (u ^ ((N : ℝ) / 2 - 1) * Real.exp (-2 * Real.sqrt u))) (Set.Ioi 0) :=
    fun _ hu ↦ by rw [literalOneBitNormalizedSNRPDF_of_pos hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_half_exp_neg_two_sqrt hN]
  have hpow2 : (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 - (N : ℝ)) =
      (2 : ℝ) ^ (-(N : ℝ) / 2) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  calc ((2 : ℝ) ^ ((N : ℝ) / 2 - 1) / Real.Gamma N) * ((2 : ℝ) ^ (1 - (N : ℝ)) * Real.Gamma N)
      = ((2 : ℝ) ^ ((N : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 - (N : ℝ))) *
          (Real.Gamma N / Real.Gamma N) := by ring
    _ = (2 : ℝ) ^ (-(N : ℝ) / 2) := by rw [hpow2, div_self hGamma, mul_one]

/-- For `1 ≤ N`, `literalOneBitNormalizedSNRPDF N` integrates to strictly less than `1` on
`(0, ∞)` and is therefore not a normalized probability density. -/
theorem integral_Ioi_literalOneBitNormalizedSNRPDF_lt_one {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in Set.Ioi (0 : ℝ), literalOneBitNormalizedSNRPDF N u < 1 := by
  rw [integral_Ioi_literalOneBitNormalizedSNRPDF hN]
  have hN_pos : 0 < (N : ℝ) := by positivity
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)

/-- For `1 ≤ N` and `0 < u`, `literalOneBitNormalizedSNRPDF N u` is strictly smaller than the
true density `oneBitNormalizedSNRPDF N u`. -/
theorem literalOneBitNormalizedSNRPDF_lt_oneBitNormalizedSNRPDF {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : 0 < u) :
    literalOneBitNormalizedSNRPDF N u < oneBitNormalizedSNRPDF N u := by
  rw [literalOneBitNormalizedSNRPDF_of_pos hu, oneBitNormalizedSNRPDF_of_pos hu]
  have hGamma_pos : 0 < Real.Gamma N := Real.Gamma_pos_of_pos (by positivity)
  have hu_pow_pos : 0 < u ^ ((N : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hu _
  have hexp_lt : (2 : ℝ) ^ ((N : ℝ) / 2 - 1) < (2 : ℝ) ^ (N - 1) := by
    rw [← Real.rpow_natCast 2 (N - 1), Nat.cast_sub hN, Nat.cast_one]
    exact (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith [show 0 < (N : ℝ) by positivity])
  calc (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
        Real.exp (-2 * Real.sqrt u)
      = (2 : ℝ) ^ ((N : ℝ) / 2 - 1) *
          (u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u)) := by ring
    _ < (2 : ℝ) ^ (N - 1) *
          (u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N * Real.exp (-2 * Real.sqrt u)) :=
        mul_lt_mul_of_pos_right hexp_lt (by positivity)
    _ = (2 : ℝ) ^ (N - 1) * u ^ ((N : ℝ) / 2 - 1) / Real.Gamma N *
          Real.exp (-2 * Real.sqrt u) := by ring

/-- High-SNR asymptotic BPSK BER formula for 1-bit (`L = 2`) quantized RIS:
`2 ^ (N - 1) * Gamma (N / 2 + 1 / 2) / (√π * Gamma (N + 1)) * ρ ^ (-N / 2)`. -/
def asympBER_oneBit (N : ℕ) (ρ : ℝ) : ℝ :=
  (2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
    (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1)) * ρ ^ (-(N : ℝ) / 2)

/-- Defining equation for `asympBER_oneBit`. -/
theorem asympBER_oneBit_def (N : ℕ) (ρ : ℝ) :
    asympBER_oneBit N ρ =
      (2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1)) * ρ ^ (-(N : ℝ) / 2) :=
  (rfl)

/-- Strict positivity of `asympBER_oneBit N ρ` for `0 < ρ`. -/
theorem asympBER_oneBit_pos (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < asympBER_oneBit N ρ := by
  rw [asympBER_oneBit_def]
  have h1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((N : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < ρ ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos hρ _
  positivity

/-- Exact rescaled integral representation of `avgBER` for 1-bit (`L = 2`) quantization at
positive SNR `0 < ρ` and `1 ≤ N`. -/
theorem oneBit_avgBER_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ρ : ℝ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N) (hρ : 0 < ρ)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    avgBER P ρ h g θ =
      ((2 : ℝ) ^ (N - 1) / Real.Gamma N * ρ ^ (-(N : ℝ) / 2)) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u * Real.exp (-2 * u / Real.sqrt ρ) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hae : (fun ω ↦ TauCeti.Real.erfc
      (sqrtSNR ρ (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) / 2) =ᵐ[P]
      fun ω ↦ TauCeti.Real.erfc
        (Real.sqrt ρ * combinedAmplitude (fun i ↦ h i ω) (fun i ↦ g i ω) (fun i ↦ θ i ω)) / 2 := by
    filter_upwards [ae_sqrtSNR_eq hρ.le le_rfl (P := P) (h := h) (g := g) (θ := θ)] with ω hω
    rw [hω]
  rw [avgBER_def, integral_congr_ae hae]
  have hlaw := hasLaw_oneBit_combinedAmplitude_gammaMeasure (P := P) (h := h) (g := g) (θ := θ) hN
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ TauCeti.Real.erfc (Real.sqrt ρ * y) / 2)
      (ProbabilityTheory.gammaMeasure N 2) :=
    ((TauCeti.Real.continuous_erfc.measurable.comp
      (measurable_const.mul measurable_id)).div_const 2).aestronglyMeasurable
  have hint_map := integral_map hlaw.aemeasurable (hlaw.map_eq ▸ hmeas)
  rw [← hint_map, hlaw.map_eq,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hN_pos two_pos]
  let φ : ℝ → ℝ := fun u ↦ u / Real.sqrt ρ
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt φ ((Real.sqrt ρ)⁻¹) u := fun u _ ↦ by
    simpa [φ, div_eq_mul_inv] using (hasDerivAt_id u).div_const (Real.sqrt ρ)
  have hinj : Set.InjOn φ (Set.Ioi 0) := fun _ _ _ _ h ↦ (div_left_inj₀ hsqrt_pos.ne').mp h
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, φ]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ div_pos hu hsqrt_pos,
      fun hy ↦ ⟨Real.sqrt ρ * y, mul_pos hsqrt_pos hy, mul_div_cancel_left₀ y hsqrt_pos.ne'⟩⟩
  let G : ℝ → ℝ := fun y ↦
    ((2 : ℝ) ^ (N : ℝ) / Real.Gamma N * y ^ ((N : ℝ) - 1) * Real.exp (-(2 * y))) •
      (TauCeti.Real.erfc (Real.sqrt ρ * y) / 2)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ (hderiv u hu).hasDerivWithinAt) hinj G
  rw [himg] at hcov
  change ∫ y in Set.Ioi (0 : ℝ), G y = _
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hu
  dsimp only [G, φ]
  rw [smul_eq_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
    mul_div_cancel₀ u hsqrt_pos.ne', Real.div_rpow hu_pos.le hsqrt_pos.le]
  have hsqrt_rpow : ((Real.sqrt ρ) ^ ((N : ℝ) - 1))⁻¹ * (Real.sqrt ρ)⁻¹ =
      ρ ^ (-(N : ℝ) / 2) := by
    rw [← Real.rpow_neg hsqrt_pos.le, ← Real.rpow_neg_one (Real.sqrt ρ),
      ← Real.rpow_add hsqrt_pos, show -((N : ℝ) - 1) + -1 = -(N : ℝ) by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    congr 1; ring
  have h2_pow : (2 : ℝ) ^ (N : ℝ) / 2 = (2 : ℝ) ^ (N - 1) := by
    rw [Real.rpow_natCast]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    field_simp
  rw [show -(2 * (u / Real.sqrt ρ)) = -2 * u / Real.sqrt ρ by ring]
  calc (Real.sqrt ρ)⁻¹ * (((2 : ℝ) ^ (N : ℝ) / Real.Gamma N *
        (u ^ ((N : ℝ) - 1) / (Real.sqrt ρ) ^ ((N : ℝ) - 1)) *
        Real.exp (-2 * u / Real.sqrt ρ)) * (TauCeti.Real.erfc u / 2))
      = (((2 : ℝ) ^ (N : ℝ) / 2) / Real.Gamma N *
          (((Real.sqrt ρ) ^ ((N : ℝ) - 1))⁻¹ * (Real.sqrt ρ)⁻¹)) *
          (u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u * Real.exp (-2 * u / Real.sqrt ρ)) := by ring
    _ = ((2 : ℝ) ^ (N - 1) / Real.Gamma N * ρ ^ (-(N : ℝ) / 2)) *
          (u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u * Real.exp (-2 * u / Real.sqrt ρ)) := by
        rw [h2_pow, hsqrt_rpow]

/-- **Exact High-SNR BER Asymptotic for 1-Bit Quantization (`L = 2`)**: for `1 ≤ N` in a 1-bit RIS
phase-error channel, `avgBER P ρ h g θ / asympBER_oneBit N ρ → 1` as `ρ → ∞`. -/
theorem tendsto_oneBit_avgBER_div_asympBER_oneBit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h g θ : Fin N → Ω → ℝ} (hN : 1 ≤ N)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    Tendsto (fun ρ : ℝ ↦ avgBER P ρ h g θ / asympBER_oneBit N ρ) atTop (𝓝 1) := by
  have hN_pos : 0 < (N : ℝ) := by positivity
  let J_N : ℝ := Real.Gamma (((N : ℝ) + 1) / 2) / ((N : ℝ) * Real.sqrt Real.pi)
  have hJ_N_pos : 0 < J_N := by
    dsimp only [J_N]
    have h1 : 0 < Real.Gamma (((N : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hdct : Tendsto (fun ρ : ℝ ↦
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u * Real.exp (-2 * u / Real.sqrt ρ))
      atTop (𝓝 J_N) := by
    rw [show J_N = ∫ u in Set.Ioi (0 : ℝ), u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u from
      (integral_Ioi_rpow_mul_erfc hN_pos).symm]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u) ?_ ?_
      (integrableOn_Ioi_rpow_mul_erfc hN_pos) ?_
    · exact Eventually.of_forall fun ρ ↦ (by fun_prop : Measurable fun u : ℝ ↦
        u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u *
          Real.exp (-2 * u / Real.sqrt ρ)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have herfc_pos := TauCeti.Real.erfc_pos u
      have hexp_le : Real.exp (-2 * u / Real.sqrt ρ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hsqrt_pos.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hexp_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp1 : Tendsto (fun ρ : ℝ ↦ Real.exp (-2 * u / Real.sqrt ρ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun ρ : ℝ ↦ (-2 * u) / Real.sqrt ρ) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
        simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
      simpa using hexp1.const_mul (u ^ ((N : ℝ) - 1) * TauCeti.Real.erfc u)
  have hdiv := hdct.div_const J_N
  rw [div_self hJ_N_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [oneBit_avgBER_eq_integral (P := P) (h := h) (g := g) (θ := θ) hN hρ, asympBER_oneBit_def]
  have hGammaN : 0 < Real.Gamma N := Real.Gamma_pos_of_pos hN_pos
  have hden_eq : (2 : ℝ) ^ (N - 1) * Real.Gamma ((N : ℝ) / 2 + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((N : ℝ) + 1)) * ρ ^ (-(N : ℝ) / 2) =
      ((2 : ℝ) ^ (N - 1) / Real.Gamma N * ρ ^ (-(N : ℝ) / 2)) * J_N := by
    rw [show (N : ℝ) / 2 + 1 / 2 = ((N : ℝ) + 1) / 2 by ring, Real.Gamma_add_one hN_pos.ne']
    dsimp only [J_N]; ring
  have hC_pos : 0 < (2 : ℝ) ^ (N - 1) / Real.Gamma N * ρ ^ (-(N : ℝ) / 2) := by
    have := Real.rpow_pos_of_pos hρ (-(N : ℝ) / 2)
    positivity
  rw [hden_eq, mul_div_mul_left _ _ hC_pos.ne']

end Papers.arxiv_2101_03162
