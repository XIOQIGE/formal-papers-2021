/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticOrder.ArrayStochasticOrder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Order-in-Probability Calculus (`O_p`, `o_p`) and Finite-Maximum $L^p$ Bounds

Stochastic-order calculus (`IsBigOProb`, `IsLittleOProb`) on sample-size-indexed probability
spaces `(Ω T, P T)` built on `ProbabilityTheory.IsBigOProbArray` and
`ProbabilityTheory.IsLittleOProbArray`, together with `Measure.real` high-probability bridges,
Markov $L^p$ tail bounds, fractional-power preservation, and finite-maximum $L^p$ bounds used
across `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».IsBigOProb`, `Papers.«arxiv-2110.14067».IsLittleOProb`: stochastic
  boundedness $X_T = O_p(r_T)$ and stochastic negligibility $X_T = o_p(r_T)$ for triangular arrays.
* `Papers.«arxiv-2110.14067».isBigOProb_iff_measureReal`,
  `Papers.«arxiv-2110.14067».isLittleOProb_iff_measureReal`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_high_prob`: bridges to `Measure.real` tail and
  high-probability formulations on probability/finite-measure spaces.
* `Papers.«arxiv-2110.14067».isBigOProb_mono`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_le_eventually`,
  `Papers.«arxiv-2110.14067».isBigOProb_const_mul`, `Papers.«arxiv-2110.14067».isBigOProb_add`,
  `Papers.«arxiv-2110.14067».isBigOProb_sub`, `Papers.«arxiv-2110.14067».isBigOProb_mul`,
  `Papers.«arxiv-2110.14067».isBigOProb_abs_rpow`, `Papers.«arxiv-2110.14067».isBigOProb_rpow`,
  `Papers.«arxiv-2110.14067».isBigOProb_rpow_of_le`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_const_bound`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_eLpNorm_le`: algebraic, fractional-power, and Markov
  $L^p$ rules for $O_p$.
* `Papers.«arxiv-2110.14067».isLittleOProb_of_le_eventually`,
  `Papers.«arxiv-2110.14067».isLittleOProb_const_mul`,
  `Papers.«arxiv-2110.14067».isLittleOProb_add`,
  `Papers.«arxiv-2110.14067».isLittleOProb_mul_isBigOProb`,
  `Papers.«arxiv-2110.14067».isLittleOProb_abs_rpow`,
  `Papers.«arxiv-2110.14067».isLittleOProb_rpow`,
  `Papers.«arxiv-2110.14067».isLittleOProb_of_isBigOProb_mul_tendsto_zero`,
  `Papers.«arxiv-2110.14067».isBigOProb_of_isLittleOProb`,
  `Papers.«arxiv-2110.14067».isLittleOProb_of_tendsto_zero`: algebraic, fractional-power, and
  rate-comparison rules for $o_p$.
* `Papers.«arxiv-2110.14067».eLpNorm_sup'_abs_le`,
  `Papers.«arxiv-2110.14067».isBigOProb_sup'_of_eLpNorm_le`: finite-maximum $L^p$ norm inequality
  and induced $O_p(|s_T|^{1/p} r_T)$ bound.
* `Papers.«arxiv-2110.14067».exists_nontrivial_isBigOProb_and_not`: positive and negative
  separation witnesses for `IsBigOProb` and `IsLittleOProb`.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* Notation paragraph (`Arxiv.tex`, lines 186–189): definitions of $O_p(\cdot)$, $o_p(\cdot)$,
  finite-set cardinality, and $L^m$ norms $\Vert X \Vert_m = (\mathbf{E}|X|^m)^{1/m}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

section OrderInProbability

variable {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]

/-- A triangular array `X T : Ω T → ℝ` is stochastically bounded of order `r` (`X = O_p(r)`),
defined via `ProbabilityTheory.IsBigOProbArray`. -/
public abbrev IsBigOProb (P : ∀ T, Measure (Ω T)) (X : ∀ T, Ω T → ℝ) (r : ℕ → ℝ) : Prop :=
  ProbabilityTheory.IsBigOProbArray P X r

@[grind =]
lemma isBigOProb_iff {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} :
    IsBigOProb P X r ↔
      ∀ ε > 0, ∃ C > 0, ∀ᶠ T in atTop, P T {ω | C * |r T| < |X T ω|} ≤ ENNReal.ofReal ε :=
  ProbabilityTheory.isBigOProbArray_def P X r

/-- A triangular array `X T : Ω T → ℝ` is stochastically negligible of order `r` (`X = o_p(r)`),
defined via `ProbabilityTheory.IsLittleOProbArray`. -/
public abbrev IsLittleOProb (P : ∀ T, Measure (Ω T)) (X : ∀ T, Ω T → ℝ) (r : ℕ → ℝ) : Prop :=
  ProbabilityTheory.IsLittleOProbArray P X r

@[grind =]
lemma isLittleOProb_iff {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} :
    IsLittleOProb P X r ↔
      ∀ ε > 0, Tendsto (fun T ↦ P T {ω | ε * |r T| < |X T ω|}) atTop (𝓝 0) :=
  ProbabilityTheory.isLittleOProbArray_def P X r

private lemma nullMeasurableSet_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEMeasurable f μ) (c : ℝ) : NullMeasurableSet {ω | |f ω| ≤ c} μ :=
  hf.norm.nullMeasurableSet_preimage measurableSet_Iic

/-- Bridge between `IsBigOProb` and the `Measure.real` complement-event formulation
`1 - ε ≤ (P T).real {ω | |X T ω| ≤ C * |r T|}` on probability spaces under a.e. measurability. -/
theorem isBigOProb_iff_measureReal {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hXm : ∀ᶠ T in atTop, AEMeasurable (X T) (P T)) :
    IsBigOProb P X r ↔
      ∀ ε > 0, ∃ C > 0, ∀ᶠ T in atTop, 1 - ε ≤ (P T).real {ω | |X T ω| ≤ C * |r T|} := by
  rw [isBigOProb_iff]
  refine forall₂_congr fun ε hε ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    ⟨fun hEv ↦ ?_, fun hEv ↦ ?_⟩
  · filter_upwards [hEv, hXm] with T hT hTm
    have hcompl : {ω | C * |r T| < |X T ω|} = {ω | |X T ω| ≤ C * |r T|}ᶜ := by
      ext ω; simp [not_le]
    have hreal : (P T).real {ω | C * |r T| < |X T ω|} ≤ ε :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq (ENNReal.toReal_ofReal hε.le)
    rw [hcompl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_abs_le hTm _)] at hreal
    linarith
  · filter_upwards [hEv, hXm] with T hT hTm
    have hcompl : {ω | C * |r T| < |X T ω|} = {ω | |X T ω| ≤ C * |r T|}ᶜ := by
      ext ω; simp [not_le]
    have hreal : (P T).real {ω | C * |r T| < |X T ω|} ≤ ε := by
      rw [hcompl, probReal_compl_eq_one_sub₀ (nullMeasurableSet_abs_le hTm _)]
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P T) _)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Constructor for `IsBigOProb` from the `Measure.real` high-probability formulation on
probability spaces under a.e. measurability. -/
theorem isBigOProb_of_high_prob {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hXm : ∀ᶠ T in atTop, AEMeasurable (X T) (P T))
    (h : ∀ ε > 0, ∃ C > 0, ∀ᶠ T in atTop, 1 - ε ≤ (P T).real {ω | |X T ω| ≤ C * |r T|}) :
    IsBigOProb P X r :=
  (isBigOProb_iff_measureReal hXm).mpr h

/-- Bridge between `IsLittleOProb` and the `Measure.real` tail-convergence formulation on
finite-measure spaces. -/
theorem isLittleOProb_iff_measureReal {P : ∀ T, Measure (Ω T)} [∀ T, IsFiniteMeasure (P T)]
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} :
    IsLittleOProb P X r ↔
      ∀ ε > 0, Tendsto (fun T ↦ (P T).real {ω | ε * |r T| < |X T ω|}) atTop (𝓝 0) := by
  rw [isLittleOProb_iff]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Measure.real,
    Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · have hEq : (fun T ↦ P T {ω | ε * |r T| < |X T ω|}) =
        fun T ↦ ENNReal.ofReal ((P T).real {ω | ε * |r T| < |X T ω|}) :=
      funext fun T ↦ (ENNReal.ofReal_toReal (measure_ne_top (P T) _)).symm
    rw [hEq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h

/-- Monotonicity of `IsBigOProb` in the rate sequence. -/
theorem isBigOProb_mono {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ} (hX : IsBigOProb P X r₁)
    (hr : ∀ᶠ T in atTop, |r₁ T| ≤ |r₂ T|) : IsBigOProb P X r₂ := by
  rw [isBigOProb_iff] at hX ⊢
  intro ε hε
  obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv, hr] with T hT hle
  exact (measure_mono fun _ hω ↦ (mul_le_mul_of_nonneg_left hle hC.le).trans_lt hω).trans hT

/-- Eventual almost-sure domination `|X T| ≤ |Y T|` transfers `Y = O_p(r)` to `X = O_p(r)`. -/
theorem isBigOProb_of_le_eventually {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hY : IsBigOProb P Y r)
    (hle : ∀ᶠ T in atTop, ∀ᵐ ω ∂(P T), |X T ω| ≤ |Y T ω|) : IsBigOProb P X r :=
  hY.of_ae_norm_le hle

/-- Closure of `IsBigOProb` under multiplication by a deterministic constant. -/
theorem isBigOProb_const_mul {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (c : ℝ) (hX : IsBigOProb P X r) :
    IsBigOProb P (fun T ω ↦ c * X T ω) r :=
  hX.const_smul c

/-- Closure of `IsBigOProb` under addition. -/
theorem isBigOProb_add {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hX : IsBigOProb P X r) (hY : IsBigOProb P Y r) :
    IsBigOProb P (fun T ω ↦ X T ω + Y T ω) r :=
  hX.add hY

/-- Closure of `IsBigOProb` under subtraction. -/
theorem isBigOProb_sub {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hX : IsBigOProb P X r) (hY : IsBigOProb P Y r) :
    IsBigOProb P (fun T ω ↦ X T ω - Y T ω) r :=
  hX.sub hY

/-- Closure of `IsBigOProb` under multiplication. -/
theorem isBigOProb_mul {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ} (hX : IsBigOProb P X r₁) (hY : IsBigOProb P Y r₂) :
    IsBigOProb P (fun T ω ↦ X T ω * Y T ω) (fun T ↦ r₁ T * r₂ T) :=
  hX.mul hY

/-- Positive real powers preserve `IsBigOProb` on absolute values: if `X = O_p(r)` and `c > 0`,
then `|X|^c = O_p(|r|^c)`. -/
theorem isBigOProb_abs_rpow {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hX : IsBigOProb P X r) :
    IsBigOProb P (fun T ω ↦ |X T ω| ^ c) (fun T ↦ |r T| ^ c) := by
  rw [isBigOProb_iff] at hX ⊢
  intro ε hε
  obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C ^ c, Real.rpow_pos_of_pos hC c,
    hEv.mono fun T hT ↦ (measure_mono fun ω hω ↦ ?_).trans hT⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) c),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) c), ← Real.mul_rpow hC.le (abs_nonneg _)] at hω
  by_contra hnot
  exact not_lt.mpr (Real.rpow_le_rpow (abs_nonneg _) (not_lt.mp hnot) hc.le) hω

/-- Positive real powers preserve `IsBigOProb` for eventually nonnegative random variables and
rates: if `X = O_p(r)`, `c > 0`, `0 ≤ X T ω` a.e., and `0 ≤ r T`, then `(X T)^c = O_p((r T)^c)`. -/
theorem isBigOProb_rpow {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hX : IsBigOProb P X r)
    (hX_nonneg : ∀ᶠ T in atTop, ∀ᵐ ω ∂(P T), 0 ≤ X T ω)
    (hr_nonneg : ∀ᶠ T in atTop, 0 ≤ r T) :
    IsBigOProb P (fun T ω ↦ (X T ω) ^ c) (fun T ↦ (r T) ^ c) := by
  refine isBigOProb_mono
    (isBigOProb_of_le_eventually (isBigOProb_abs_rpow hc hX) (hX_nonneg.mono fun T hT ↦ ?_))
    (hr_nonneg.mono fun T hT ↦ ?_)
  · filter_upwards [hT] with ω hω
    rw [abs_of_nonneg hω]
  · rw [abs_of_nonneg hT]

/-- Domination plus positive real power for `IsBigOProb`: if `0 ≤ X T ≤ |Y T|` eventually a.e. with
`Y = O_p(r)`, `0 ≤ r T` eventually, and `c > 0`, then `(X T)^c = O_p((r T)^c)`. -/
theorem isBigOProb_rpow_of_le {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hY : IsBigOProb P Y r)
    (hXY : ∀ᶠ T in atTop, ∀ᵐ ω ∂(P T), 0 ≤ X T ω ∧ X T ω ≤ |Y T ω|)
    (hr_nonneg : ∀ᶠ T in atTop, 0 ≤ r T) :
    IsBigOProb P (fun T ω ↦ (X T ω) ^ c) (fun T ↦ (r T) ^ c) := by
  refine isBigOProb_rpow hc (isBigOProb_of_le_eventually hY (hXY.mono fun T hT ↦ ?_))
    (hXY.mono fun T hT ↦ hT.mono fun _ h ↦ h.1) hr_nonneg
  filter_upwards [hT] with ω hω
  rw [abs_of_nonneg hω.1]
  exact hω.2

/-- Deterministic uniform domination `|X T ω| ≤ C * |r T|` implies `X = O_p(r)`. -/
theorem isBigOProb_of_const_bound {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ T in atTop, ∀ ω, |X T ω| ≤ C * |r T|) : IsBigOProb P X r := by
  rw [isBigOProb_iff]
  intro ε _
  refine ⟨C, hC, hbound.mono fun T hT ↦ ?_⟩
  have hemp : {ω | C * |r T| < |X T ω|} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ not_lt_of_ge (hT ω) hω
  rw [hemp, measure_empty]
  exact zero_le

/-- Markov's inequality for `IsBigOProb`: an eventual $L^p$ bound (`0 < p < ∞`) of order `r`
implies `X = O_p(r)`. -/
theorem isBigOProb_of_eLpNorm_le {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᶠ T in atTop, eLpNorm (X T) p (P T) ≤ ENNReal.ofReal (M * |r T|)) :
    IsBigOProb P X r := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [isBigOProb_iff]
  intro ε hε
  let C : ℝ := (M + 1) * (1 / ε) ^ (1 / p.toReal)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hle] with T hT
  by_cases hr0 : r T = 0
  · have hzero : eLpNorm (X T) p (P T) = 0 := le_antisymm (by simpa [hr0] using hT) bot_le
    have hsub0 : {ω | C * |r T| < |X T ω|} ⊆ {ω | ¬ X T ω = 0} := fun ω hω h0 ↦ by
      simp only [Set.mem_ofPred_eq, hr0, abs_zero, mul_zero, h0, lt_self_iff_false] at hω
    rw [measure_mono_null hsub0 (ae_iff.mp ((eLpNorm_eq_zero_iff hp0).mp hzero))]
    exact zero_le
  · have hrpos : 0 < |r T| := abs_pos.mpr hr0; have hCr_pos : 0 < C * |r T| := mul_pos hC hrpos
    have hmarkov : P T {ω | C * |r T| < |X T ω|} ≤
        (ENNReal.ofReal (C * |r T|))⁻¹ ^ p.toReal * eLpNorm (X T) p (P T) ^ p.toReal :=
      (measure_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans
        (meas_ge_le_mul_pow_eLpNorm_eNorm (P T) hp0 hptop
          (ENNReal.ofReal_pos.mpr hCr_pos).ne' (fun h ↦ (ENNReal.ofReal_ne_top h).elim))
    have hstep : P T {ω | C * |r T| < |X T ω|} ≤ ENNReal.ofReal ((M / C) ^ p.toReal) := by
      refine hmarkov.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hT hp_pos.le) _).trans ?_)
      rw [← ENNReal.ofReal_inv_of_pos hCr_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hCr_pos),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM hrpos.le) hp_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hCr_pos.le) _),
        ← Real.mul_rpow (inv_nonneg.mpr hCr_pos.le) (mul_nonneg hM hrpos.le)]
      exact le_of_eq (congrArg ENNReal.ofReal (by congr 1; field_simp [hC.ne', hrpos.ne']))
    have hMC : M / C ≤ ε ^ (1 / p.toReal) :=
      (div_le_div_of_nonneg_right (by linarith : M ≤ M + 1) hC.le).trans_eq <| by
        dsimp only [C]
        rw [div_mul_eq_div_div, div_self (by positivity : M + 1 ≠ 0), one_div, one_div,
          Real.inv_rpow hε.le, inv_inv]
    have hle_eps : (M / C) ^ p.toReal ≤ ε :=
      (Real.rpow_le_rpow (div_nonneg hM hC.le) hMC hp_pos.le).trans_eq
        (by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one])
    exact hstep.trans (ENNReal.ofReal_le_ofReal hle_eps)

/-- Eventual almost-sure domination `|X T| ≤ |Y T|` transfers `Y = o_p(r)` to `X = o_p(r)`. -/
theorem isLittleOProb_of_le_eventually {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hY : IsLittleOProb P Y r)
    (hle : ∀ᶠ T in atTop, ∀ᵐ ω ∂(P T), |X T ω| ≤ |Y T ω|) : IsLittleOProb P X r :=
  hY.of_ae_norm_le hle

/-- Closure of `IsLittleOProb` under multiplication by a deterministic constant. -/
theorem isLittleOProb_const_mul {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (c : ℝ) (hX : IsLittleOProb P X r) :
    IsLittleOProb P (fun T ω ↦ c * X T ω) r :=
  hX.const_smul c

/-- Closure of `IsLittleOProb` under addition. -/
theorem isLittleOProb_add {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hX : IsLittleOProb P X r) (hY : IsLittleOProb P Y r) :
    IsLittleOProb P (fun T ω ↦ X T ω + Y T ω) r :=
  hX.add hY

/-- Product of `o_p(r₁)` and `O_p(r₂)` is `o_p(r₁ * r₂)`. -/
theorem isLittleOProb_mul_isBigOProb {P : ∀ T, Measure (Ω T)}
    {X Y : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ} (hX : IsLittleOProb P X r₁) (hY : IsBigOProb P Y r₂) :
    IsLittleOProb P (fun T ω ↦ X T ω * Y T ω) (fun T ↦ r₁ T * r₂ T) :=
  hX.mul_isBigOProbArray hY

/-- Positive real powers preserve `IsLittleOProb` on absolute values: if `X = o_p(r)` and `c > 0`,
then `|X|^c = o_p(|r|^c)`. -/
theorem isLittleOProb_abs_rpow {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hX : IsLittleOProb P X r) :
    IsLittleOProb P (fun T ω ↦ |X T ω| ^ c) (fun T ↦ |r T| ^ c) := by
  rw [isLittleOProb_iff] at hX ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε ^ (1 / c)) (Real.rpow_pos_of_pos hε (1 / c))) (fun _ ↦ zero_le)
    (fun T ↦ measure_mono fun ω hω ↦ ?_)
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_lt] at hω hnot
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) c),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) c)] at hω
  have hpow : |X T ω| ^ c ≤ ε * |r T| ^ c := by
    calc |X T ω| ^ c ≤ (ε ^ (1 / c) * |r T|) ^ c :=
          Real.rpow_le_rpow (abs_nonneg _) hnot hc.le
      _ = ε * |r T| ^ c := by
          rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (abs_nonneg _), ← Real.rpow_mul hε.le,
            one_div_mul_cancel hc.ne', Real.rpow_one]
  exact not_lt_of_ge hpow hω

/-- Positive real powers preserve `IsLittleOProb` for eventually nonnegative random variables and
rates: if `X = o_p(r)`, `c > 0`, `0 ≤ X T ω` a.e., and `0 ≤ r T`, then `(X T)^c = o_p((r T)^c)`. -/
theorem isLittleOProb_rpow {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hX : IsLittleOProb P X r)
    (hX_nonneg : ∀ᶠ T in atTop, ∀ᵐ ω ∂(P T), 0 ≤ X T ω)
    (hr_nonneg : ∀ᶠ T in atTop, 0 ≤ r T) :
    IsLittleOProb P (fun T ω ↦ (X T ω) ^ c) (fun T ↦ (r T) ^ c) := by
  have h1 : IsLittleOProb P (fun T ω ↦ (X T ω) ^ c) (fun T ↦ |r T| ^ c) :=
    isLittleOProb_of_le_eventually (isLittleOProb_abs_rpow hc hX) (hX_nonneg.mono fun T hT ↦ by
      filter_upwards [hT] with ω hω; rw [abs_of_nonneg hω])
  rw [isLittleOProb_iff] at h1 ⊢
  intro ε hε
  refine (h1 ε hε).congr' (hr_nonneg.mono fun T hT ↦ ?_)
  dsimp only
  rw [abs_of_nonneg hT]

/-- If `X = O_p(a * r)` and `a T → 0`, then `X = o_p(r)`. -/
theorem isLittleOProb_of_isBigOProb_mul_tendsto_zero {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {a r : ℕ → ℝ}
    (hX : IsBigOProb P X (fun T ↦ a T * r T)) (ha : Tendsto a atTop (𝓝 0)) :
    IsLittleOProb P X r := by
  refine hX.of_isAsympNegligible ?_
  rw [ProbabilityTheory.isAsympNegligible_def]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hN T hT).le) (abs_nonneg _)

/-- Every `o_p(r)` sequence is `O_p(r)`. -/
theorem isBigOProb_of_isLittleOProb {P : ∀ T, Measure (Ω T)}
    {X : ∀ T, Ω T → ℝ} {r : ℕ → ℝ} (hX : IsLittleOProb P X r) : IsBigOProb P X r :=
  hX.isBigOProbArray

/-- A deterministic real sequence tending to `0` is `o_p(1)`. -/
theorem isLittleOProb_of_tendsto_zero {P : ∀ T, Measure (Ω T)} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) : IsLittleOProb P (fun T _ ↦ a T) (fun _ ↦ 1) := by
  refine isLittleOProb_of_isBigOProb_mul_tendsto_zero
    (isBigOProb_of_const_bound one_pos (Eventually.of_forall fun _ _ ↦ by simp)) ha

/-- Finite-maximum $L^p$ bound: `‖max_{j ∈ s} |X j|‖_p ≤ |s|^{1/p} * B`. -/
theorem eLpNorm_sup'_abs_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {s : Finset ι} (hs : s.Nonempty)
    {X : ι → α → ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤) (hle : ∀ j ∈ s, eLpNorm (X j) p μ ≤ B) :
    eLpNorm (fun ω ↦ s.sup' hs (fun j ↦ |X j ω|)) p μ ≤
      (s.card : ℝ≥0∞) ^ (1 / p.toReal) * B := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hmeas : ∀ j ∈ s, AEStronglyMeasurable (X j) μ := fun j hj ↦ by
    by_contra hnot; have htop := hle j hj
    rw [eLpNorm_of_not_aestronglyMeasurable hnot] at htop; exact hB (top_unique htop)
  have hsup_meas : AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun j ↦ |X j ω|)) μ := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => simpa using (hmeas j (Finset.mem_singleton_self j)).norm
    | cons j t hjt ht ih =>
      rw [show (fun ω ↦ (Finset.cons j t hjt).sup' _ (fun k ↦ |X k ω|)) =
          (fun ω ↦ |X j ω|) ⊔ (fun ω ↦ t.sup' ht (fun k ↦ |X k ω|)) from
        funext fun ω ↦ Finset.sup'_cons ht (fun k ↦ |X k ω|)]
      exact (hmeas j (Finset.mem_cons_self j t)).norm.sup
        (ih (fun k hk ↦ hle k (mem_cons_of_mem hk)) fun k hk ↦ hmeas k (Finset.mem_cons_of_mem hk))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hsup_meas]
  have hpt : ∀ ω, ‖s.sup' hs (fun j ↦ |X j ω|)‖ₑ ^ p.toReal ≤
      ∑ j ∈ s, ‖X j ω‖ₑ ^ p.toReal := fun ω ↦ by
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ |X j ω|)
    have hnn : 0 ≤ s.sup' hs (fun j ↦ |X j ω|) := by rw [hmax]; exact abs_nonneg _
    rw [Real.eNorm_eq_ofReal hnn, hmax, ← Real.eNorm_eq_ofReal_abs]
    exact Finset.single_le_sum (f := fun j ↦ ‖X j ω‖ₑ ^ p.toReal) (fun _ _ ↦ bot_le) hj₀
  have hlint : ∫⁻ ω, ‖s.sup' hs (fun j ↦ |X j ω|)‖ₑ ^ p.toReal ∂μ ≤
      (s.card : ℝ≥0∞) * B ^ p.toReal := by
    calc ∫⁻ ω, ‖s.sup' hs (fun j ↦ |X j ω|)‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ ω, ∑ j ∈ s, ‖X j ω‖ₑ ^ p.toReal ∂μ := lintegral_mono hpt
      _ = ∑ j ∈ s, ∫⁻ ω, ‖X j ω‖ₑ ^ p.toReal ∂μ :=
        lintegral_finsetSum' s fun j hj ↦ (hmeas j hj).eNorm.pow_const _
      _ ≤ ∑ _j ∈ s, B ^ p.toReal := Finset.sum_le_sum fun j hj ↦ by
        have hstep := hle j hj
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hmeas j hj)] at hstep
        have hpow := ENNReal.rpow_le_rpow hstep hp_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      _ = (s.card : ℝ≥0∞) * B ^ p.toReal := by simp
  refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Finite-maximum Markov bound for `IsBigOProb`. -/
theorem isBigOProb_sup'_of_eLpNorm_le {ι : ℕ → Type*} {P : ∀ T, Measure (Ω T)}
    {s : ∀ T, Finset (ι T)} (hs : ∀ T, (s T).Nonempty)
    {X : ∀ T, ι T → Ω T → ℝ} {r : ℕ → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᶠ T in atTop, ∀ j ∈ s T, eLpNorm (X T j) p (P T) ≤ ENNReal.ofReal (M * |r T|)) :
    IsBigOProb P (fun T ω ↦ (s T).sup' (hs T) (fun j ↦ |X T j ω|))
      (fun T ↦ ((s T).card : ℝ) ^ (1 / p.toReal) * r T) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine isBigOProb_of_eLpNorm_le hp0 hptop hM (hle.mono fun T hT ↦ ?_)
  refine (eLpNorm_sup'_abs_le hp0 hptop (hs T) ENNReal.ofReal_ne_top hT).trans ?_
  have hcard : (0 : ℝ) ≤ ((s T).card : ℝ) := Nat.cast_nonneg _
  rw [show ((s T).card : ℝ≥0∞) = ENNReal.ofReal ((s T).card : ℝ) by simp,
    ENNReal.ofReal_rpow_of_nonneg hcard (by positivity : (0 : ℝ) ≤ 1 / p.toReal),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hcard _),
    abs_mul, abs_of_nonneg (Real.rpow_nonneg hcard _)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Nontrivial positive and negative separation witnesses for `IsBigOProb` and `IsLittleOProb`
on `Bool`, reusing `ProbabilityTheory.exists_isLittleOInProb_witness` and
`ProbabilityTheory.exists_isBigOInProb_not_isLittleOInProb`. -/
theorem exists_nontrivial_isBigOProb_and_not :
    ∃ (P : ∀ _ : ℕ, Measure Bool) (_ : ∀ T, IsProbabilityMeasure (P T))
      (X Y Z : ∀ _ : ℕ, Bool → ℝ),
      IsLittleOProb P X (fun _ ↦ 1) ∧ IsBigOProb P X (fun _ ↦ 1) ∧
      IsBigOProb P Y (fun _ ↦ 1) ∧ ¬ IsLittleOProb P Y (fun _ ↦ 1) ∧
      ¬ IsBigOProb P Z (fun _ ↦ 1) ∧ ¬ IsLittleOProb P Z (fun _ ↦ 1) := by
  obtain ⟨μ, Y, hμ, hY_O, hY_noto⟩ := ProbabilityTheory.exists_isBigOInProb_not_isLittleOInProb
  have hX_o : IsLittleOProb (fun _ ↦ μ) (0 : ∀ _ : ℕ, Bool → ℝ) (fun _ ↦ 1) := by
    rw [isLittleOProb_iff]
    simpa [ProbabilityTheory.isLittleOInProb_def] using
      ProbabilityTheory.isLittleOInProb_zero (E := ℝ) μ (fun _ ↦ 1)
  have hY_O' : IsBigOProb (fun _ ↦ μ) Y (fun _ ↦ 1) := by
    rw [isBigOProb_iff]; rw [ProbabilityTheory.isBigOInProb_def] at hY_O; exact hY_O
  have hY_noto' : ¬ IsLittleOProb (fun _ ↦ μ) Y (fun _ ↦ 1) := fun h ↦ by
    rw [isLittleOProb_iff] at h; rw [ProbabilityTheory.isLittleOInProb_def] at hY_noto
    exact hY_noto h
  let Z : ∀ _ : ℕ, Bool → ℝ := fun T _ ↦ (T : ℝ)
  have hZ_notO : ¬ IsBigOProb (fun _ ↦ μ) Z (fun _ ↦ 1) := fun hZ ↦ by
    rw [isBigOProb_iff] at hZ
    obtain ⟨C, _, hEv⟩ := hZ (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
    let T := max N (Nat.ceil C + 1)
    have hT := hN T (le_max_left _ _)
    have hgt : C * |(1 : ℝ)| < |Z T true| := by
      have h3 : ((Nat.ceil C : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast le_max_right N _
      have hnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      simp only [Z, abs_one, mul_one, abs_of_nonneg hnn]
      linarith [Nat.le_ceil C]
    have huniv : {b : Bool | C * |(1 : ℝ)| < |Z T b|} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hgt
    rw [huniv, hμ.measure_univ] at hT
    exact not_le_of_gt (ENNReal.ofReal_lt_one.mpr (by norm_num)) hT
  exact ⟨fun _ ↦ μ, fun _ ↦ hμ, 0, Y, Z, hX_o, isBigOProb_of_isLittleOProb hX_o,
    hY_O', hY_noto', hZ_notO, fun h ↦ hZ_notO (isBigOProb_of_isLittleOProb h)⟩

end OrderInProbability

end Papers.arxiv_2110_14067
