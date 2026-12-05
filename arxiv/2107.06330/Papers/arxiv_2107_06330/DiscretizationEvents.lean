module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Papers.arxiv_2107_06330.SemiDiscreteSwitching
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.IbpMoments
public import Papers.arxiv_2107_06330.ShiftFiltration
public import Papers.arxiv_2107_06330.GaussianLaws
public import Papers.arxiv_2107_06330.DiscretizationCloseness
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Process.TimeIntegral

/-!
# Switching-Disagreement Events and `Ω(η √η)` Probability Lower Bounds (Subsection 4.1)

Constructs the initial OU/Euler localization event `eInitSet`, post-jump increment localization
event `eIncSet`, swapping-rate gap (`sContVal - sDiscVal ≥ exp(-10) √η`), and disjoint switching
disagreement events `disagreeEvent N k₁` on `ReLDSpace 1` for Subsection 4.1 of Lin–Wang–Zhang
(`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».eInitSet`, `Papers.«arxiv-2107.06330».cInit`,
  `Papers.«arxiv-2107.06330».eInitSet_measurable`,
  `Papers.«arxiv-2107.06330».eInitSet_prob_ge`: Gaussian coordinate localization and Chebyshev
  control of `|ouZero - discConstBeta₀|`.
* `Papers.«arxiv-2107.06330».eIncSet`, `Papers.«arxiv-2107.06330».cWiener`,
  `Papers.«arxiv-2107.06330».eIncSet_measurable`,
  `Papers.«arxiv-2107.06330».eInit_inter_eInc_prob_ge`: post-`t₀` shift-independence lower bound
  for `eInitSet ∩ eIncSet`.
* `Papers.«arxiv-2107.06330».phiSwap`, `Papers.«arxiv-2107.06330».sDiscValW`,
  `Papers.«arxiv-2107.06330».sContValW`, `Papers.«arxiv-2107.06330».sDiscVal`,
  `Papers.«arxiv-2107.06330».sContVal`, `Papers.«arxiv-2107.06330».sDiscVal_lt_sContVal_on_event`:
  strict swapping-rate gap `sContVal - sDiscVal ≥ exp(-10) √η` on `eInitSet ∩ eIncSet`.
* `Papers.«arxiv-2107.06330».disagreeEvent`, `Papers.«arxiv-2107.06330».cDisagreeProb`,
  `Papers.«arxiv-2107.06330».pairwise_disjoint_disagreeEvent`,
  `Papers.«arxiv-2107.06330».measurableSet_disagreeEvent`,
  `Papers.«arxiv-2107.06330».disagreeEvent_prob_ge`: disjointness, full-clock measurability, and
  `cDisagreeProb * η * √η` probability lower bound for `disagreeEvent N k₁`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, `\label{full_discretization}`, lines 337–390).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Initial Coordinate Localization and Chebyshev Bound -/

section InitEvent

private def ibpPrimSingle (t : ℝ≥0) (x : SingleWienerSpace) : ℝ :=
  Real.exp (t : ℝ) * gluedWienerProcess t x -
    ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * gluedWienerProcess s x ∂nnvolume

private lemma ibpPrimW_eq_ibpPrimSingle {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0)
    (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) :
    ibpPrimW j t ω₁ = ibpPrimSingle t (ω₁ j) := by
  simp only [ibpPrimW_def, ibpPrimSingle, multiWienerCoord_apply]

private lemma isStronglyProgressive_ibpPrimSingle :
    IsStronglyProgressive singleWienerFiltration ibpPrimSingle := by
  have had : StronglyAdapted singleWienerFiltration
      (fun t x ↦ Real.exp (t : ℝ) * gluedWienerProcess t x) := fun t ↦
    ((isFilteredPreBrownianReal_singleGluedWiener.adapted t).stronglyMeasurable).const_mul _
  have hprog1 : IsStronglyProgressive singleWienerFiltration
      (fun t x ↦ Real.exp (t : ℝ) * gluedWienerProcess t x) :=
    had.isStronglyProgressive_of_continuous fun x ↦
      (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_gluedWienerProcess x)
  intro t
  have heq : (fun p : Set.Iic t × SingleWienerSpace ↦ ibpPrimSingle (↑p.1) p.2) =
      fun p ↦ Real.exp (p.1 : ℝ) * gluedWienerProcess p.1 p.2 -
        ∫ s in Set.Ioc 0 (p.1 : ℝ≥0), Real.exp (s : ℝ) * gluedWienerProcess s p.2 ∂nnvolume :=
    funext fun p ↦ rfl
  rw [heq]
  exact (hprog1 t).sub (hprog1.integral_Ioc nnvolume 0 t)

private lemma measurable_ibpPrimW_coord {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0) :
    Measurable[(singleWienerFiltration t).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ω₁ j)]
      (ibpPrimW j t) := by
  let _ : MeasurableSpace SingleWienerSpace := singleWienerFiltration t
  have h0 : Measurable (ibpPrimSingle t) :=
    ((isStronglyProgressive_ibpPrimSingle t).comp_measurable
      (measurable_const.prodMk measurable_id :
        Measurable fun x : SingleWienerSpace ↦ ((⟨t, le_rfl⟩ : Set.Iic t), x))).measurable
  rw [show ibpPrimW j t = fun ω₁ ↦ ibpPrimSingle t (ω₁ j) from
    funext (ibpPrimW_eq_ibpPrimSingle j t)]
  exact h0.comp (comap_measurable _)

private lemma ouZero_snd_indep {d : ℕ} (τ₁ τ₂ : ℝ) (t : ℝ≥0) (ω₁ : MultiWienerSpace (Fin 2 × Fin d))
    (ω₂ : ClockMarkSpace) (i : Fin 2 × Fin d) :
    ouZero τ₁ τ₂ t (ω₁, ω₂) i = ouZero τ₁ τ₂ t (ω₁, 0) i := by
  simp only [ouZero_def, ibpPrim_eq_ibpPrimW]

private lemma discConstBeta₀_snd_indep {d : ℕ} (η τ₁ τ₂ : ℝ) (k : ℕ)
    (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) (ω₂ : ClockMarkSpace) (i : Fin 2 × Fin d) :
    discConstBeta₀ η τ₁ τ₂ k (ω₁, ω₂) i = discConstBeta₀ η τ₁ τ₂ k (ω₁, 0) i := by
  simp only [discConstBeta₀_def, discExpSum_def, reLDBrownian_apply]

private lemma twoChainDiffCol_1_4_zero_coord0 :
    (twoChainDiffCol 1 1 4 0 (0, 0)).ofLp (0, 0) = Real.sqrt 2 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_left rfl, mul_one]

private lemma twoChainDiffCol_1_4_zero_coord1 :
    (twoChainDiffCol 1 1 4 0 (1, 0)).ofLp (1, 0) = Real.sqrt 8 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_right (by decide)]; norm_num

private lemma twoChainDiffCol_1_4_one_coord0 :
    (twoChainDiffCol 1 1 4 1 (0, 0)).ofLp (0, 0) = Real.sqrt 8 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_right (by decide)]; norm_num

private lemma twoChainDiffCol_1_4_one_coord1 :
    (twoChainDiffCol 1 1 4 1 (1, 0)).ofLp (1, 0) = Real.sqrt 2 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_left rfl, mul_one]

private lemma measurable_ouZero_coord {d : ℕ} (τ₁ τ₂ : ℝ) (t : ℝ≥0) (i : Fin 2 × Fin d) :
    Measurable[(singleWienerFiltration t).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ω₁ i)]
      (fun ω₁ ↦ ouZero τ₁ τ₂ t (ω₁, 0) i) := by
  simp_rw [ouZero_def, ibpPrim_eq_ibpPrimW]
  exact measurable_const.mul (measurable_const.mul (measurable_ibpPrimW_coord i t))

private lemma measurable_discConstBeta₀_zero {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (τ₁ τ₂ : ℝ) (k : ℕ)
    (i : Fin 2 × Fin d) :
    Measurable[multiWienerFiltration (Fin 2 × Fin d) (gridTime η k)]
      (fun ω₁ ↦ discConstBeta₀ η τ₁ τ₂ k (ω₁, 0) i) := by
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin d)) :=
    multiWienerFiltration (Fin 2 × Fin d) (gridTime η k)
  simp_rw [discConstBeta₀_def, discExpSum_def, reLDBrownian_apply]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun m hm ↦ ?_)
  have hm_lt : m < k := Finset.mem_range.mp hm
  have h1 : Measurable (multiWienerCoord i (gridTime η (0 + m + 1))) :=
    (adapted_multiWienerCoord i _).mono
      ((multiWienerFiltration _).mono (monotone_gridTime hη (by omega))) le_rfl
  have h0 : Measurable (multiWienerCoord i (gridTime η (0 + m))) :=
    (adapted_multiWienerCoord i _).mono
      ((multiWienerFiltration _).mono (monotone_gridTime hη (by omega))) le_rfl
  exact measurable_const.mul (h1.sub h0)

private lemma gridTime_bounds_of_mem_Ico {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    let η := (N : ℝ)⁻¹
    0 < η ∧ η ≤ 1 / 2 ∧ (k₁ : ℝ) * η ≤ 1 ∧ ((k₁ + 1 : ℕ) : ℝ) * η ≤ 1 / 2 ∧
      (1 / 5 : ℝ) ≤ (k₁ : ℝ) * η := by
  intro η
  have hk₁_mem := Finset.mem_Ico.mp hk₁
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hηpos : 0 < η := inv_pos.mpr hNpos
  have hη_le : η ≤ 1 / 10 ^ 20 := by
    rw [one_div, inv_le_inv₀ hNpos (by positivity)]
    exact_mod_cast hN
  have hk1_lt_N2 : k₁ + 1 < N / 2 := by omega
  have h2k1 : 2 * (k₁ + 1) ≤ N := by omega
  have hk1η : ((k₁ + 1 : ℕ) : ℝ) * η ≤ 1 / 2 := by
    rw [show η = (N : ℝ)⁻¹ from rfl, mul_inv_le_iff₀ hNpos]
    have h2 : (2 : ℝ) * ((k₁ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2k1
    linarith
  have hk0η : (k₁ : ℝ) * η ≤ 1 := by
    have hk_le : (k₁ : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k₁
    exact ((mul_le_mul_of_nonneg_right hk_le hηpos.le).trans hk1η).trans (by norm_num)
  have hk_ge_N4 : N ≤ 4 * k₁ + 3 := by omega
  have hk_low : (1 / 5 : ℝ) ≤ (k₁ : ℝ) * η := by
    have h1 : (N : ℝ) ≤ 4 * (k₁ : ℝ) + 3 := by exact_mod_cast hk_ge_N4
    have h2 : 1 ≤ 4 * ((k₁ : ℝ) * η) + 3 * η := by
      have hmul := mul_le_mul_of_nonneg_right h1 hηpos.le
      rw [mul_inv_cancel₀ hNpos.ne'] at hmul
      linarith
    linarith
  exact ⟨hηpos, hη_le.trans (by norm_num), hk0η, hk1η, hk_low⟩

/-- Initial localization set on `MultiWienerSpace (Fin 2 × Fin 1)` at `t₀ = gridTime η k₁`:
`ouZero ... (0, 0) ∈ [0, 1/2]`, `ouZero ... (1, 0) ∈ [1, 3/2]`, and
`|ouZero - discConstBeta₀| ≤ 10⁵ η` in both coordinates. -/
def eInitSet (η : ℝ) (k₁ : ℕ) : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
  let t₀ := gridTime η k₁
  {ω₁ |
    ouZero 1 4 t₀ (ω₁, 0) (0, 0) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    ouZero 1 4 t₀ (ω₁, 0) (1, 0) ∈ Set.Icc (1 : ℝ) (3 / 2) ∧
    ∀ i : Fin 2 × Fin 1,
      |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i| ≤ 10 ^ 5 * η}

/-- Explicit positive constant lower bound `cInit := 1 / (6 * 10⁷)` for `(multiWienerMeasure _).real
(eInitSet η k₁)`. -/
def cInit : ℝ := 1 / (6 * 10 ^ 7)

/-- Definitional unfolding of `cInit`. -/
theorem cInit_def : cInit = 1 / (6 * 10 ^ 7) := by rfl

/-- Positivity of `cInit`. -/
theorem cInit_pos : 0 < cInit := by rw [cInit_def]; positivity

/-- For `0 ≤ η`, `eInitSet η k₁` is measurable with respect to
`multiWienerFiltration (Fin 2 × Fin 1) (gridTime η k₁)`. -/
theorem eInitSet_measurable {η : ℝ} (hη : 0 ≤ η) (k₁ : ℕ) :
    MeasurableSet[multiWienerFiltration (Fin 2 × Fin 1) (gridTime η k₁)] (eInitSet η k₁) := by
  let t₀ := gridTime η k₁
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin 1)) :=
    multiWienerFiltration (Fin 2 × Fin 1) t₀
  have hOU (i : Fin 2 × Fin 1) : Measurable (fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) i) := by
    have hle : (singleWienerFiltration t₀).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
        ω₁ i) ≤ multiWienerFiltration (Fin 2 × Fin 1) t₀ := by
      rw [multiWienerFiltration_apply]
      exact le_iSup (fun j : Fin 2 × Fin 1 ↦
        (singleWienerFiltration t₀).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j)) i
    exact (measurable_ouZero_coord 1 4 t₀ i).mono hle le_rfl
  have hD (i : Fin 2 × Fin 1) : Measurable (fun ω₁ ↦ discConstBeta₀ η 1 4 k₁ (ω₁, 0) i) :=
    measurable_discConstBeta₀_zero hη 1 4 k₁ i
  have h0 : MeasurableSet ((fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) (0, 0)) ⁻¹' Set.Icc 0 (1 / 2)) :=
    (hOU (0, 0)) measurableSet_Icc
  have h1 : MeasurableSet ((fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) (1, 0)) ⁻¹' Set.Icc 1 (3 / 2)) :=
    (hOU (1, 0)) measurableSet_Icc
  have hB : MeasurableSet (⋂ i : Fin 2 × Fin 1,
      (fun ω₁ ↦ |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|) ⁻¹'
        Set.Iic (10 ^ 5 * η)) :=
    MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp ((hOU i).sub (hD i))) measurableSet_Iic
  have heq : eInitSet η k₁ =
      ((fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) (0, 0)) ⁻¹' Set.Icc 0 (1 / 2)) ∩
        ((fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) (1, 0)) ⁻¹' Set.Icc 1 (3 / 2)) ∩
        ⋂ i : Fin 2 × Fin 1,
          (fun ω₁ ↦ |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|) ⁻¹'
            Set.Iic (10 ^ 5 * η) := by
    ext ω₁
    simp only [eInitSet, t₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_Icc,
      Set.mem_Iic, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (h0.inter h1).inter hB

/-- Probability lower bound `(multiWienerMeasure _).real (eInitSet η k₁) ≥ cInit`. -/
theorem eInitSet_prob_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    let η := (N : ℝ)⁻¹
    cInit ≤ (multiWienerMeasure (Fin 2 × Fin 1)).real (eInitSet η k₁) := by
  intro η
  obtain ⟨hηpos, hη1, hk0η, _, hk_low⟩ := gridTime_bounds_of_mem_Ico hN hk₁
  let t₀ := gridTime η k₁
  let μW := multiWienerMeasure (Fin 2 × Fin 1)
  have ht₀_coe : (t₀ : ℝ) = (k₁ : ℝ) * η := gridTime_coe_of_nonneg hηpos.le k₁
  have hexp_bound : Real.exp (-2 * (t₀ : ℝ)) ≤ 5 / 7 := by
    have h2t₀ : (2 / 5 : ℝ) ≤ 2 * (t₀ : ℝ) := by linarith [ht₀_coe, hk_low]
    have hadd : (7 / 5 : ℝ) ≤ Real.exp (2 * (t₀ : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * (t₀ : ℝ))]
    rw [show -2 * (t₀ : ℝ) = -(2 * (t₀ : ℝ)) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 5) hadd).trans (by norm_num)
  have hv₀_bounds : (1 / 4 : ℝ) ≤ 1 - Real.exp (-2 * (t₀ : ℝ)) ∧
      1 - Real.exp (-2 * (t₀ : ℝ)) ≤ 1 := ⟨by linarith, by linarith [Real.exp_pos (-2 * (t₀ : ℝ))]⟩
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt8_inv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
    have hlt : Real.sqrt (2 * Real.pi * 1) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact (le_of_lt ((inv_lt_inv₀ (by norm_num)
      (Real.sqrt_pos.mpr (by positivity))).mpr hlt)).trans' (by norm_num)
  have hsqrt32_inv : (1 / 6 : ℝ) ≤ (Real.sqrt (2 * Real.pi * 4))⁻¹ := by
    have hlt : Real.sqrt (2 * Real.pi * 4) < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact (le_of_lt ((inv_lt_inv₀ (by norm_num)
      (Real.sqrt_pos.mpr (by positivity))).mpr hlt)).trans' (by norm_num)
  have hexp_m1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1) hexp1.le |>.trans' (by norm_num)
  have hexp_m2 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    have h2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1, hexp1]
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 2) h2 |>.trans' (by norm_num)
  let A₀ : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
    {ω₁ | ouZero 1 4 t₀ (ω₁, 0) (0, 0) ∈ Set.Icc (0 : ℝ) (1 / 2)}
  let A₁ : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
    {ω₁ | ouZero 1 4 t₀ (ω₁, 0) (1, 0) ∈ Set.Icc (1 : ℝ) (3 / 2)}
  let B : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
    {ω₁ | ∀ i : Fin 2 × Fin 1,
      |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i| ≤ 10 ^ 5 * η}
  have hmp_fst : MeasurePreserving (Prod.fst : ReLDSpace 1 → MultiWienerSpace (Fin 2 × Fin 1))
      (reLDMeasure 1) μW := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  have hmeas_ou (i : Fin 2 × Fin 1) :
      Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ouZero 1 4 t₀ (ω₁, 0) i) :=
    (measurable_ouZero_coord 1 4 t₀ i).mono
      ((MeasurableSpace.comap_mono (singleWienerFiltration.le t₀)).trans
        (measurable_pi_apply i).comap_le) le_rfl
  have hlaw_ou (i : Fin 2 × Fin 1) :
      HasLaw (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ouZero 1 4 t₀ (ω₁, 0) i)
        (gaussianReal 0 (NNReal.mk (((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2) (sq_nonneg _) *
          ((1 - Real.exp (-2 * (t₀ : ℝ))) / 2).toNNReal))
        μW := by
    have hfull := hasLaw_ouZero (d := 1) η 1 4 k₁ i
    have heq_f : (fun ω : ReLDSpace 1 ↦ ouZero 1 4 t₀ ω i) =
        (fun ω₁ ↦ ouZero 1 4 t₀ (ω₁, 0) i) ∘ Prod.fst := by
      ext ω; exact ouZero_snd_indep 1 4 t₀ ω.1 ω.2 i
    refine ⟨(hmeas_ou i).aemeasurable, ?_⟩
    rw [← hmp_fst.map_eq, Measure.map_map (hmeas_ou i) measurable_fst, ← heq_f, hfull.map_eq]
  have hA₀_prob : (1 / 18 : ℝ) ≤ μW.real A₀ := by
    let v₀ : ℝ≥0 := NNReal.mk (((twoChainDiffCol 1 1 4 0 (0, 0)).ofLp (0, 0)) ^ 2) (sq_nonneg _) *
      ((1 - Real.exp (-2 * (t₀ : ℝ))) / 2).toNNReal
    have hv₀_coe : (v₀ : ℝ) = 1 - Real.exp (-2 * (t₀ : ℝ)) := by
      have hsq : ((twoChainDiffCol 1 1 4 0 (0, 0)).ofLp (0, 0)) ^ 2 = 2 := by
        rw [twoChainDiffCol_1_4_zero_coord0, Real.sq_sqrt (by norm_num)]
      rw [NNReal.coe_mul, NNReal.coe_mk, hsq, Real.coe_toNNReal _ (by linarith [hv₀_bounds.1])]
      ring
    have hA₀_eq : μW.real A₀ = (gaussianReal 0 v₀).real (Set.Icc 0 (1 / 2)) := by
      have hlaw := hlaw_ou (0, 0)
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply (hmeas_ou (0, 0)) measurableSet_Icc]
      rfl
    have hg := gaussianReal_Icc_ge (a := 0) (b := 1 / 2) (v_min := 1 / 4) (v_max := 1)
      (by norm_num) (by norm_num) (hv₀_coe ▸ hv₀_bounds.1) (hv₀_coe ▸ hv₀_bounds.2)
    have hmax : max |(0 : ℝ)| |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hmax] at hg
    have hexp_bd : (1 / 3 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * (1 / 4))) := by
      refine hexp_m1.trans (Real.exp_le_exp.mpr (by norm_num))
    calc (1 / 18 : ℝ) = (1 / 2 - 0) * (1 / 3) * (1 / 3) := by norm_num
      _ ≤ (1 / 2 - 0) * (Real.sqrt (2 * Real.pi * 1))⁻¹ *
            Real.exp (-((1 / 2 : ℝ) ^ 2) / (2 * (1 / 4))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt8_inv (by norm_num))
            hexp_bd (by norm_num) (by positivity)
      _ ≤ (gaussianReal 0 v₀).real (Set.Icc 0 (1 / 2)) := hg
      _ = μW.real A₀ := hA₀_eq.symm
  have hA₁_prob : (1 / 108 : ℝ) ≤ μW.real A₁ := by
    let v₁ : ℝ≥0 := NNReal.mk (((twoChainDiffCol 1 1 4 0 (1, 0)).ofLp (1, 0)) ^ 2) (sq_nonneg _) *
      ((1 - Real.exp (-2 * (t₀ : ℝ))) / 2).toNNReal
    have hv₁_coe : (v₁ : ℝ) = 4 * (1 - Real.exp (-2 * (t₀ : ℝ))) := by
      have hsq : ((twoChainDiffCol 1 1 4 0 (1, 0)).ofLp (1, 0)) ^ 2 = 8 := by
        rw [twoChainDiffCol_1_4_zero_coord1, Real.sq_sqrt (by norm_num)]
      rw [NNReal.coe_mul, NNReal.coe_mk, hsq, Real.coe_toNNReal _ (by linarith [hv₀_bounds.1])]
      ring
    have hv₁_bounds : (1 : ℝ) ≤ (v₁ : ℝ) ∧ (v₁ : ℝ) ≤ 4 := by
      rw [hv₁_coe]; exact ⟨by linarith [hv₀_bounds.1], by linarith [hv₀_bounds.2]⟩
    have hA₁_eq : μW.real A₁ = (gaussianReal 0 v₁).real (Set.Icc 1 (3 / 2)) := by
      have hlaw := hlaw_ou (1, 0)
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply (hmeas_ou (1, 0)) measurableSet_Icc]
      rfl
    have hg := gaussianReal_Icc_ge (a := 1) (b := 3 / 2) (v_min := 1) (v_max := 4)
      (by norm_num) (by norm_num) hv₁_bounds.1 hv₁_bounds.2
    have hmax : max |(1 : ℝ)| |(3 / 2 : ℝ)| = 3 / 2 := by norm_num
    rw [hmax] at hg
    have hexp_bd : (1 / 9 : ℝ) ≤ Real.exp (-((3 / 2 : ℝ) ^ 2) / (2 * 1)) := by
      refine hexp_m2.trans (Real.exp_le_exp.mpr (by norm_num))
    calc (1 / 108 : ℝ) = (3 / 2 - 1) * (1 / 6) * (1 / 9) := by norm_num
      _ ≤ (3 / 2 - 1) * (Real.sqrt (2 * Real.pi * 4))⁻¹ *
            Real.exp (-((3 / 2 : ℝ) ^ 2) / (2 * 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt32_inv (by norm_num))
            hexp_bd (by norm_num) (by positivity)
      _ ≤ (gaussianReal 0 v₁).real (Set.Icc 1 (3 / 2)) := hg
      _ = μW.real A₁ := hA₁_eq.symm
  have hind_A : IndepFun (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ouZero 1 4 t₀ (ω₁, 0) (0, 0))
      (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ouZero 1 4 t₀ (ω₁, 0) (1, 0)) μW := by
    let m₁ : (Fin 2 × Fin 1) → MeasurableSpace SingleWienerSpace := fun j ↦
      if j = (0, 0) then singleWienerFiltration t₀ else ⊥
    let m₂ : (Fin 2 × Fin 1) → MeasurableSpace SingleWienerSpace := fun j ↦
      if j = (1, 0) then singleWienerFiltration t₀ else ⊥
    have hm1 (j : Fin 2 × Fin 1) : m₁ j ≤ (inferInstance : MeasurableSpace SingleWienerSpace) := by
      dsimp only [m₁]; split_ifs
      · exact singleWienerFiltration.le t₀
      · exact bot_le
    have hm2 (j : Fin 2 × Fin 1) : m₂ j ≤ (inferInstance : MeasurableSpace SingleWienerSpace) := by
      dsimp only [m₂]; split_ifs
      · exact singleWienerFiltration.le t₀
      · exact bot_le
    have hind_m := indep_iSup_comap_multiWienerMeasure m₁ m₂ hm1 hm2 fun j ↦ by
      dsimp only [m₁, m₂]
      rcases eq_or_ne j (0, 0) with rfl | hj0
      · simp [indep_bot_right]
      · simp [hj0, indep_bot_left]
    have hle1 : MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
          ouZero 1 4 t₀ (ω₁, 0) (0, 0)) inferInstance ≤
        ⨆ j : Fin 2 × Fin 1, (m₁ j).comap (fun ω₁ ↦ ω₁ j) := by
      refine (measurable_ouZero_coord 1 4 t₀ (0, 0)).comap_le.trans ?_
      simpa only [m₁, ↓reduceIte] using le_iSup
        (fun j : Fin 2 × Fin 1 ↦ (m₁ j).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j))
        (0, 0)
    have hle2 : MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
          ouZero 1 4 t₀ (ω₁, 0) (1, 0)) inferInstance ≤
        ⨆ j : Fin 2 × Fin 1, (m₂ j).comap (fun ω₁ ↦ ω₁ j) := by
      refine (measurable_ouZero_coord 1 4 t₀ (1, 0)).comap_le.trans ?_
      simpa only [m₂, ↓reduceIte] using le_iSup
        (fun j : Fin 2 × Fin 1 ↦ (m₂ j).comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j))
        (1, 0)
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_m hle2) hle1
  have hA₀A₁_prob : (1 / 1944 : ℝ) ≤ μW.real (A₀ ∩ A₁) := by
    have hmul : μW.real (A₀ ∩ A₁) = μW.real A₀ * μW.real A₁ := by
      have h := hind_A.measure_inter_preimage_eq_mul (Set.Icc (0 : ℝ) (1 / 2))
        (Set.Icc (1 : ℝ) (3 / 2)) measurableSet_Icc measurableSet_Icc
      have hr := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def] at hr
      exact hr
    rw [hmul]
    calc (1 / 1944 : ℝ) = (1 / 18) * (1 / 108) := by norm_num
      _ ≤ μW.real A₀ * μW.real A₁ :=
          mul_le_mul hA₀_prob hA₁_prob (by norm_num) (by positivity)
  have hBc_term (i : Fin 2 × Fin 1) :
      μW.real {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} ≤
        (((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2 * 3) / 10 ^ 10 := by
    let g : ReLDSpace 1 → ℝ := fun ω ↦
      (ouZero 1 4 t₀ ω i - discConstBeta₀ η 1 4 k₁ ω i) ^ 2
    have hg_eq : (fun ω : ReLDSpace 1 ↦
        ouZero 1 4 t₀ ω i - discConstBeta₀ η 1 4 k₁ ω i) =
        fun ω ↦ (twoChainDiffCol 1 1 4 0 i).ofLp i *
          (contExpInc η i 0 k₁ ω - discExpSum η i 0 k₁ ω) := by
      ext ω
      simp only [ouZero_def, discConstBeta₀_def, contExpInc_def, gridTime_zero, ibpPrim_zero,
        sub_zero]
      ring
    have hg_lp : MemLp (fun ω : ReLDSpace 1 ↦
        ouZero 1 4 t₀ ω i - discConstBeta₀ η 1 4 k₁ ω i) 2 (reLDMeasure 1) := by
      rw [hg_eq]
      have hcont_eq : contExpInc η (d := 1) i 0 k₁ =
          fun ω ↦ Real.exp (-(t₀ : ℝ)) * ibpPrim i t₀ ω := by
        ext ω; simp [contExpInc_def, t₀]
      have hcont_lp : MemLp (contExpInc η i 0 k₁) 2 (reLDMeasure 1) := by
        rw [hcont_eq]
        simpa only [ibpPrim_zero, sub_zero] using
          (memLp_ibpPrim_sub i (zero_le (a := t₀))).const_mul (Real.exp (-(t₀ : ℝ)))
      exact (hcont_lp.sub (memLp_discExpSum hηpos.le i 0 k₁)).const_mul _
    have hg_int : Integrable g (reLDMeasure 1) := hg_lp.integrable_sq
    let thresh : ℝ := (10 ^ 5 * η) ^ 2
    have hthresh_pos : 0 < thresh := by positivity
    have hset_sub : Prod.fst ⁻¹' {ω₁ : MultiWienerSpace (Fin 2 × Fin 1) |
          10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} ⊆
        {ω : ReLDSpace 1 | thresh ≤ g ω} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
      rw [← ouZero_snd_indep 1 4 t₀ ω.1 ω.2 i, ← discConstBeta₀_snd_indep η 1 4 k₁ ω.1 ω.2 i]
        at hω
      dsimp only [g]
      rw [← sq_abs (ouZero 1 4 t₀ ω i - discConstBeta₀ η 1 4 k₁ ω i)]
      exact pow_le_pow_left₀ (by positivity) hω.le 2
    have hpre_eq : μW.real {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} =
        (reLDMeasure 1).real (Prod.fst ⁻¹' {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|}) := by
      have hm : MeasurableSet {ω₁ : MultiWienerSpace (Fin 2 × Fin 1) |
          10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i - discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} := by
        have hOU : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
            ouZero 1 4 t₀ (ω₁, 0) i) := hmeas_ou i
        have hD : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
            discConstBeta₀ η 1 4 k₁ (ω₁, 0) i) :=
          (measurable_discConstBeta₀_zero hηpos.le 1 4 k₁ i).mono
            ((multiWienerFiltration _).le t₀) le_rfl
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hOU.sub hD))
      rw [Measure.real_def, Measure.real_def, hmp_fst.measure_preimage hm.nullMeasurableSet]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := reLDMeasure 1)
      (.of_forall fun _ ↦ sq_nonneg _) hg_int thresh
    have hint_bd := integral_sq_ouZero_sub_discConstBeta₀_le hηpos hη1 1 4 hk0η i
    have hsub_meas := measureReal_mono (μ := reLDMeasure 1) hset_sub
      (measure_ne_top (reLDMeasure 1) _)
    have hbound1 : thresh * μW.real {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} ≤
        ((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2 * (3 * η ^ 2) := by
      calc thresh * μW.real _ = thresh * (reLDMeasure 1).real (Prod.fst ⁻¹' _) := by rw [hpre_eq]
        _ ≤ thresh * (reLDMeasure 1).real {ω | thresh ≤ g ω} :=
            mul_le_mul_of_nonneg_left hsub_meas hthresh_pos.le
        _ ≤ ∫ ω, g ω ∂reLDMeasure 1 := hmarkov
        _ ≤ ((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2 * (3 * η ^ 2) := hint_bd
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 10)]
    have hthresh_eq : thresh = 10 ^ 10 * η ^ 2 := by dsimp only [thresh]; ring
    have hcancel' : μW.real {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} * 10 ^ 10 * η ^ 2 ≤
        (((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2 * 3) * η ^ 2 := by
      linarith [hbound1, hthresh_eq]
    exact le_of_mul_le_mul_right hcancel' (sq_pos_of_pos hηpos)
  have hBc_prob : μW.real Bᶜ ≤ 30 / 10 ^ 10 := by
    have hsub : Bᶜ = ⋃ i : Fin 2 × Fin 1, {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} := by
      ext ω₁
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, not_le]
    rw [hsub]
    calc μW.real (⋃ i : Fin 2 × Fin 1, _)
        ≤ ∑ i : Fin 2 × Fin 1, μW.real {ω₁ | 10 ^ 5 * η < |ouZero 1 4 t₀ (ω₁, 0) i -
            discConstBeta₀ η 1 4 k₁ (ω₁, 0) i|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin 2 × Fin 1, (((twoChainDiffCol 1 1 4 0 i).ofLp i) ^ 2 * 3) / 10 ^ 10 :=
          Finset.sum_le_sum fun i _ ↦ hBc_term i
      _ = 30 / 10 ^ 10 := by
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, Fin.sum_univ_one]
          rw [twoChainDiffCol_1_4_zero_coord0, twoChainDiffCol_1_4_zero_coord1,
            Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
  have heInit_eq : eInitSet η k₁ = (A₀ ∩ A₁) ∩ B := by
    ext ω₁
    simp only [eInitSet, t₀, A₀, A₁, B, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hcover : μW.real (A₀ ∩ A₁) ≤ μW.real ((A₀ ∩ A₁) ∩ B) + μW.real Bᶜ := by
    calc μW.real (A₀ ∩ A₁)
        ≤ μW.real (((A₀ ∩ A₁) ∩ B) ∪ Bᶜ) :=
          measureReal_mono (fun ω₁ h ↦ by
            by_cases hb : ω₁ ∈ B <;> [exact Or.inl ⟨h, hb⟩; exact Or.inr hb])
            (measure_ne_top _ _)
      _ ≤ μW.real ((A₀ ∩ A₁) ∩ B) + μW.real Bᶜ := measureReal_union_le _ _
  rw [heInit_eq]
  rw [cInit_def]
  linarith [hA₀A₁_prob, hBc_prob, hcover]

end InitEvent

/-! ### 2. Post-`t₀` Increment Event and Wiener Factorization -/

section IncEvent

/-- Post-`t₀` discounted IBP increment event on `MultiWienerSpace (Fin 2 × Fin 1)` at time `s`:
`Δ₀(s) ∈ [0, √η]` and `Δ₁(s) ∈ [-2 √η, -√η]`. -/
def eIncSet (η : ℝ) (k₁ : ℕ) (s : ℝ≥0) : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
  let t₀ := gridTime η k₁
  {ω₁ |
    Real.exp (-(s : ℝ)) * (ibpPrimW (0, 0) s ω₁ - ibpPrimW (0, 0) t₀ ω₁) ∈
      Set.Icc 0 (Real.sqrt η) ∧
    Real.exp (-(s : ℝ)) * (ibpPrimW (1, 0) s ω₁ - ibpPrimW (1, 0) t₀ ω₁) ∈
      Set.Icc (-2 * Real.sqrt η) (-Real.sqrt η)}

/-- Explicit positive constant `cWiener := cInit * (2 * π)⁻¹ * exp (-10)` for the Wiener
localization lower bound `(multiWienerMeasure _).real (eInitSet η k₁ ∩ eIncSet η k₁ s)`. -/
def cWiener : ℝ := cInit * (2 * Real.pi)⁻¹ * Real.exp (-10)

/-- Definitional unfolding of `cWiener`. -/
theorem cWiener_def : cWiener = cInit * (2 * Real.pi)⁻¹ * Real.exp (-10) := by rfl

/-- Positivity of `cWiener`. -/
theorem cWiener_pos : 0 < cWiener := by
  rw [cWiener_def]; exact mul_pos (mul_pos cInit_pos (by positivity)) (Real.exp_pos _)

/-- For `gridTime η k₁ ≤ s ≤ T`, `eIncSet η k₁ s` is `multiWienerFiltration (Fin 2 × Fin 1) T`-
measurable. -/
theorem eIncSet_measurable {η : ℝ} (k₁ : ℕ) {s T : ℝ≥0} (hts : gridTime η k₁ ≤ s) (hsT : s ≤ T) :
    MeasurableSet[multiWienerFiltration (Fin 2 × Fin 1) T] (eIncSet η k₁ s) := by
  let t₀ := gridTime η k₁
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin 1)) :=
    multiWienerFiltration (Fin 2 × Fin 1) T
  have hΔ (j : Fin 2 × Fin 1) : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
      Real.exp (-(s : ℝ)) * (ibpPrimW j s ω₁ - ibpPrimW j t₀ ω₁)) :=
    measurable_const.mul ((measurable_ibpPrimW_of_le j hsT).sub
      (measurable_ibpPrimW_of_le j (hts.trans hsT)))
  exact ((hΔ (0, 0)) measurableSet_Icc).inter ((hΔ (1, 0)) measurableSet_Icc)

/-- Probability lower bound `(multiWienerMeasure _).real (eInitSet η k₁ ∩ eIncSet η k₁ s) ≥ cWiener`
when `10 ^ 20 ≤ N`, `k₁ ∈ Ico (N / 4) (N / 2 - 1)`, and `t₀ + η / 2 < s ≤ t₁`. -/
theorem eInit_inter_eInc_prob_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) {s : ℝ≥0} :
    let η := (N : ℝ)⁻¹
    let t₀ := gridTime η k₁
    let t₁ := gridTime η (k₁ + 1)
    (t₀ : ℝ) + η / 2 < (s : ℝ) → s ≤ t₁ →
      cWiener ≤ (multiWienerMeasure (Fin 2 × Fin 1)).real (eInitSet η k₁ ∩ eIncSet η k₁ s) := by
  intro η t₀ t₁ hs_lo hs_hi
  obtain ⟨hηpos, hη1, _, _, _⟩ := gridTime_bounds_of_mem_Ico hN hk₁
  let μW := multiWienerMeasure (Fin 2 × Fin 1)
  have ht₁_coe : (t₁ : ℝ) = (t₀ : ℝ) + η := gridTime_succ hηpos.le k₁
  have hs_coe_hi : (s : ℝ) ≤ (t₀ : ℝ) + η := by
    rw [← ht₁_coe]; exact NNReal.coe_le_coe.mpr hs_hi
  have hts : t₀ ≤ s := by
    rw [← NNReal.coe_le_coe]; linarith [hs_lo, hηpos]
  let δ : ℝ := (s : ℝ) - (t₀ : ℝ)
  have hδ_lo : η / 2 ≤ δ := by dsimp [δ]; linarith [hs_lo]
  have hδ_hi : δ ≤ η := by dsimp [δ]; linarith [hs_coe_hi]
  have hv_bounds : η / 4 ≤ (1 - Real.exp (-2 * δ)) / 2 ∧
      (1 - Real.exp (-2 * δ)) / 2 ≤ η := by
    have h2δ0 : 0 ≤ 2 * δ := by linarith [hηpos, hδ_lo]
    have h2δ1 : 2 * δ ≤ 1 := by linarith [hδ_hi, hη1]
    have hlo := one_sub_exp_neg_ge_half_of_le_one h2δ0 h2δ1
    rw [show -(2 * δ) = -2 * δ by ring] at hlo
    have hhi : 1 - Real.exp (-2 * δ) ≤ 2 * δ := by linarith [Real.add_one_le_exp (-2 * δ)]
    exact ⟨by linarith, by linarith⟩
  let v : ℝ≥0 := ((1 - Real.exp (-2 * δ)) / 2).toNNReal
  have hv_coe : (v : ℝ) = (1 - Real.exp (-2 * δ)) / 2 :=
    Real.coe_toNNReal _ (by linarith [hv_bounds.1, hηpos])
  let Z₀ : MultiWienerSpace (Fin 2 × Fin 1) → ℝ :=
    fun ω₁ ↦ Real.exp (-(s : ℝ)) * (ibpPrimW (0, 0) s ω₁ - ibpPrimW (0, 0) t₀ ω₁)
  let Z₁ : MultiWienerSpace (Fin 2 × Fin 1) → ℝ :=
    fun ω₁ ↦ Real.exp (-(s : ℝ)) * (ibpPrimW (1, 0) s ω₁ - ibpPrimW (1, 0) t₀ ω₁)
  let E₀ : Set (MultiWienerSpace (Fin 2 × Fin 1)) := Z₀ ⁻¹' Set.Icc 0 (Real.sqrt η)
  let E₁ : Set (MultiWienerSpace (Fin 2 × Fin 1)) :=
    Z₁ ⁻¹' Set.Icc (-2 * Real.sqrt η) (-Real.sqrt η)
  have hZ₀_shift : Measurable[multiWienerShiftSigma (Fin 2 × Fin 1) (0, 0) t₀] Z₀ :=
    (measurable_ibpPrimW_sub_shiftSigma (0, 0) hts).const_mul _
  have hZ₁_shift : Measurable[multiWienerShiftSigma (Fin 2 × Fin 1) (1, 0) t₀] Z₁ :=
    (measurable_ibpPrimW_sub_shiftSigma (1, 0) hts).const_mul _
  have hZ₀_meas : Measurable Z₀ := hZ₀_shift.mono (multiWienerShiftSigma_le _ _ _) le_rfl
  have hZ₁_meas : Measurable Z₁ := hZ₁_shift.mono (multiWienerShiftSigma_le _ _ _) le_rfl
  have hZ₀_law : HasLaw Z₀ (gaussianReal 0 v) μW :=
    hasLaw_exp_neg_ibpPrimW_sub_gaussianReal (0, 0) hts
  have hZ₁_law : HasLaw Z₁ (gaussianReal 0 v) μW :=
    hasLaw_exp_neg_ibpPrimW_sub_gaussianReal (1, 0) hts
  have hsqrt_prod : Real.sqrt η * (Real.sqrt (2 * Real.pi * η))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹ _,
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hηpos).ne', one_mul]
  have hE₀_prob : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ≤ μW.real E₀ := by
    have hE₀_eq : μW.real E₀ = (gaussianReal 0 v).real (Set.Icc 0 (Real.sqrt η)) := by
      rw [Measure.real_def, Measure.real_def, ← hZ₀_law.map_eq,
        Measure.map_apply hZ₀_meas measurableSet_Icc]
    have hg := gaussianReal_Icc_ge (a := 0) (b := Real.sqrt η) (v_min := η / 4) (v_max := η)
      (Real.sqrt_nonneg η) (by positivity) (hv_coe ▸ hv_bounds.1) (hv_coe ▸ hv_bounds.2)
    have hmax : max |(0 : ℝ)| |Real.sqrt η| = Real.sqrt η := by
      rw [abs_zero, abs_of_nonneg (Real.sqrt_nonneg η), max_eq_right (Real.sqrt_nonneg η)]
    rw [hmax, sub_zero, Real.sq_sqrt hηpos.le, hsqrt_prod] at hg
    have hexp_eq : -η / (2 * (η / 4)) = -2 := by
      calc -η / (2 * (η / 4)) = -2 * (η * η⁻¹) := by ring
        _ = -2 := by rw [mul_inv_cancel₀ hηpos.ne', mul_one]
    change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-η / (2 * (η / 4))) ≤ _ at hg
    rw [hexp_eq] at hg
    exact hg.trans_eq hE₀_eq.symm
  have hE₁_prob : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-8) ≤ μW.real E₁ := by
    have hE₁_eq : μW.real E₁ =
        (gaussianReal 0 v).real (Set.Icc (-2 * Real.sqrt η) (-Real.sqrt η)) := by
      rw [Measure.real_def, Measure.real_def, ← hZ₁_law.map_eq,
        Measure.map_apply hZ₁_meas measurableSet_Icc]
    have hg := gaussianReal_Icc_ge (a := -2 * Real.sqrt η) (b := -Real.sqrt η)
      (v_min := η / 4) (v_max := η) (by linarith [Real.sqrt_nonneg η]) (by positivity)
      (hv_coe ▸ hv_bounds.1) (hv_coe ▸ hv_bounds.2)
    have hmax : max |-2 * Real.sqrt η| |-Real.sqrt η| = 2 * Real.sqrt η := by
      rw [abs_mul, abs_of_neg (by norm_num), neg_neg, abs_of_nonneg (Real.sqrt_nonneg η), abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg η)]
      exact max_eq_left (by linarith [Real.sqrt_nonneg η])
    rw [hmax, show -Real.sqrt η - -2 * Real.sqrt η = Real.sqrt η by ring, hsqrt_prod,
      show (2 * Real.sqrt η) ^ 2 = 4 * η by rw [mul_pow, Real.sq_sqrt hηpos.le]; ring] at hg
    have hexp_eq : -(4 * η) / (2 * (η / 4)) = -8 := by
      calc -(4 * η) / (2 * (η / 4)) = -8 * (η * η⁻¹) := by ring
        _ = -8 := by rw [mul_inv_cancel₀ hηpos.ne', mul_one]
    rw [hexp_eq] at hg
    exact hg.trans_eq hE₁_eq.symm
  have hZ₁_coord : Measurable[MeasurableSpace.comap
      (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ (1, 0)) inferInstance] Z₁ := by
    have h1 := ((measurable_ibpPrimW_coord ((1, 0) : Fin 2 × Fin 1) s).mono
      (MeasurableSpace.comap_mono (singleWienerFiltration.le s)) le_rfl).sub
      ((measurable_ibpPrimW_coord ((1, 0) : Fin 2 × Fin 1) t₀).mono
        (MeasurableSpace.comap_mono (singleWienerFiltration.le t₀)) le_rfl)
    exact h1.const_mul _
  have hE₀_shift : MeasurableSet[multiWienerShiftSigma (Fin 2 × Fin 1) (0, 0) t₀] E₀ :=
    hZ₀_shift measurableSet_Icc
  have hE₁_shift : MeasurableSet[multiWienerShiftSigma (Fin 2 × Fin 1) (1, 0) t₀] E₁ :=
    hZ₁_shift measurableSet_Icc
  have hE₁_coord : MeasurableSet[MeasurableSpace.comap
      (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ (1, 0)) inferInstance] E₁ :=
    hZ₁_coord measurableSet_Icc
  have hInit_meas := eInitSet_measurable hηpos.le k₁
  have hfactor1 : μW.real ((eInitSet η k₁ ∩ E₁) ∩ E₀) =
      μW.real (eInitSet η k₁ ∩ E₁) * μW.real E₀ := by
    have hind := (indep_multiWienerShiftSigma (κ := Fin 2 × Fin 1) (0, 0) t₀).symm
    have hE₁_sup : MeasurableSet[multiWienerFiltration (Fin 2 × Fin 1) t₀ ⊔
        ⨆ (j : Fin 2 × Fin 1) (_ : j ≠ (0, 0)),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance]
        E₁ :=
      (le_sup_right :
        (⨆ (j : Fin 2 × Fin 1) (_ : j ≠ (0, 0)),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance) ≤
        multiWienerFiltration (Fin 2 × Fin 1) t₀ ⊔
        ⨆ (j : Fin 2 × Fin 1) (_ : j ≠ (0, 0)),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance)
        _ (le_iSup₂ (f := fun (j : Fin 2 × Fin 1) (_ : j ≠ (0, 0)) ↦
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance)
          (1, 0) (by decide) _ hE₁_coord)
    have hright : MeasurableSet[multiWienerFiltration (Fin 2 × Fin 1) t₀ ⊔
        ⨆ (j : Fin 2 × Fin 1) (_ : j ≠ (0, 0)),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance]
        (eInitSet η k₁ ∩ E₁) :=
      ((le_sup_left : multiWienerFiltration (Fin 2 × Fin 1) t₀ ≤ _) _ hInit_meas).inter hE₁_sup
    have hm : μW (eInitSet η k₁ ∩ E₁ ∩ E₀) = μW (eInitSet η k₁ ∩ E₁) * μW E₀ :=
      (Indep_iff _ _ _).mp hind (eInitSet η k₁ ∩ E₁) E₀ hright hE₀_shift
    rw [Measure.real_def, Measure.real_def, Measure.real_def, hm, ENNReal.toReal_mul]
  have hfactor2 : μW.real (eInitSet η k₁ ∩ E₁) = μW.real (eInitSet η k₁) * μW.real E₁ := by
    have hind := (indep_multiWienerShiftSigma (κ := Fin 2 × Fin 1) (1, 0) t₀).symm
    have hleft : MeasurableSet[multiWienerFiltration (Fin 2 × Fin 1) t₀ ⊔
        ⨆ (j : Fin 2 × Fin 1) (_ : j ≠ (1, 0)),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦ ω₁ j) inferInstance]
        (eInitSet η k₁) :=
      (le_sup_left : multiWienerFiltration (Fin 2 × Fin 1) t₀ ≤ _) _ hInit_meas
    have hm : μW (eInitSet η k₁ ∩ E₁) = μW (eInitSet η k₁) * μW E₁ :=
      (Indep_iff _ _ _).mp hind (eInitSet η k₁) E₁ hleft hE₁_shift
    rw [Measure.real_def, Measure.real_def, Measure.real_def, hm, ENNReal.toReal_mul]
  have hset_eq : eInitSet η k₁ ∩ eIncSet η k₁ s = (eInitSet η k₁ ∩ E₁) ∩ E₀ := by
    ext ω₁; simp only [eIncSet, E₀, E₁, Z₀, Z₁, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq]; tauto
  have hE_prod : (2 * Real.pi)⁻¹ * Real.exp (-10) ≤ μW.real E₀ * μW.real E₁ := by
    have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc (2 * Real.pi)⁻¹ * Real.exp (-10)
        = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-8)) := by
          rw [show Real.exp (-10) = Real.exp (-2) * Real.exp (-8) by
            rw [← Real.exp_add]; norm_num]
          rw [show (2 * Real.pi)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ by
            rw [← mul_inv, hsq2pi]]
          ring
      _ ≤ μW.real E₀ * μW.real E₁ :=
          mul_le_mul hE₀_prob hE₁_prob (by positivity) (by positivity)
  have hinit_ge : cInit ≤ μW.real (eInitSet η k₁) := eInitSet_prob_ge hN hk₁
  rw [hset_eq, hfactor1, hfactor2, mul_assoc, mul_comm (μW.real E₁) (μW.real E₀)]
  rw [cWiener_def, mul_assoc cInit]
  exact mul_le_mul hinit_ge hE_prod (by positivity) (by positivity)

end IncEvent

/-! ### 3. Swapping Rate Gap on `eInitSet ∩ eIncSet` -/

section SwappingGap

/-- Scalar two-chain clipped Metropolis swap rate for `harmonicEnergy 1`, `τ₁ = 1`, `τ₂ = 4`:
`min 1 (exp ((3 / 8) * (x² - y²)))`. -/
def phiSwap (x y : ℝ) : ℝ := min 1 (Real.exp ((3 / 8 : ℝ) * (x ^ 2 - y ^ 2)))

/-- Definitional unfolding of `phiSwap`. -/
theorem phiSwap_def (x y : ℝ) :
    phiSwap x y = min 1 (Real.exp ((3 / 8 : ℝ) * (x ^ 2 - y ^ 2))) := by rfl

/-- Exact agreement between `clippedSwapRate (harmonicEnergy 1) 1 4` and `phiSwap`. -/
theorem phiSwap_twoChain_eq (β : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    clippedSwapRate (harmonicEnergy 1) 1 4 (twoChainSplit₀ β) (twoChainSplit₁ β) =
      phiSwap (β.ofLp (0, 0)) (β.ofLp (1, 0)) := by
  rw [clippedSwapRate_def, swapRate_def, phiSwap_def, tempGap_def, harmonicEnergy_def,
    harmonicEnergy_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, twoChainSplit₀_apply, twoChainSplit₁_apply, Real.norm_eq_abs, sq_abs]
  congr 2; ring

/-- Wiener-coordinate discrete swap rate at grid step `k₁` along `discConstBeta₀`. -/
def sDiscValW (η : ℝ) (k₁ : ℕ) (ω₁ : MultiWienerSpace (Fin 2 × Fin 1)) : ℝ :=
  phiSwap (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0)) (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0))

/-- Wiener-coordinate continuous swap rate at time `s` along `ouZero`. -/
def sContValW (s : ℝ≥0) (ω₁ : MultiWienerSpace (Fin 2 × Fin 1)) : ℝ :=
  phiSwap (ouZero 1 4 s (ω₁, 0) (0, 0)) (ouZero 1 4 s (ω₁, 0) (1, 0))

/-- Discrete swap rate evaluated on `ReLDSpace 1` at `discConstBeta₀`. -/
def sDiscVal (η : ℝ) (k₁ : ℕ) (ω : ReLDSpace 1) : ℝ :=
  phiSwap (discConstBeta₀ η 1 4 k₁ ω (0, 0)) (discConstBeta₀ η 1 4 k₁ ω (1, 0))

/-- Definitional unfolding of `sDiscVal`. -/
theorem sDiscVal_def (η : ℝ) (k₁ : ℕ) (ω : ReLDSpace 1) :
    sDiscVal η k₁ ω =
      phiSwap (discConstBeta₀ η 1 4 k₁ ω (0, 0)) (discConstBeta₀ η 1 4 k₁ ω (1, 0)) := by rfl

/-- Continuous swap rate evaluated at the first Poisson arrival `reLDArrival 1 1 ω` along
`ouPathSeq 1 4 1 0 0`. -/
def sContVal (ω : ReLDSpace 1) : ℝ :=
  phiSwap ((ouPathSeq 1 4 1 0 0 (reLDArrival 1 1 ω) ω).ofLp (0, 0))
    ((ouPathSeq 1 4 1 0 0 (reLDArrival 1 1 ω) ω).ofLp (1, 0))

/-- Definitional unfolding of `sContVal`. -/
theorem sContVal_def (ω : ReLDSpace 1) :
    sContVal ω =
      phiSwap ((ouPathSeq 1 4 1 0 0 (reLDArrival 1 1 ω) ω).ofLp (0, 0))
        ((ouPathSeq 1 4 1 0 0 (reLDArrival 1 1 ω) ω).ofLp (1, 0)) := by rfl

/-- `sDiscVal` agrees with `sDiscValW` on `ω.1`. -/
theorem sDiscVal_eq_sDiscValW (η : ℝ) (k₁ : ℕ) (ω : ReLDSpace 1) :
    sDiscVal η k₁ ω = sDiscValW η k₁ ω.1 := by
  rw [sDiscVal, sDiscValW, ← discConstBeta₀_snd_indep η 1 4 k₁ ω.1 ω.2 (0, 0),
    ← discConstBeta₀_snd_indep η 1 4 k₁ ω.1 ω.2 (1, 0), Prod.eta]

/-- `sContVal` agrees with `sContValW` at `s = reLDExp 0 ω` and `ω.1`. -/
theorem sContVal_eq_sContValW (ω : ReLDSpace 1) :
    sContVal ω = sContValW (reLDExp 0 ω) ω.1 := by
  have harr : reLDArrival (d := 1) 1 1 ω = reLDExp 0 ω := by
    rw [reLDArrival_of_pos one_pos, Real.toNNReal_one, div_one, arrival_succ, arrival_zero,
      zero_add]
    simp [reLDExp_apply]
  rw [sContVal, sContValW, harr, ouZero_eq_ouPathSeq_zero, ouZero_eq_ouPathSeq_zero,
    ← ouZero_snd_indep 1 4 (reLDExp 0 ω) ω.1 ω.2 (0, 0),
    ← ouZero_snd_indep 1 4 (reLDExp 0 ω) ω.1 ω.2 (1, 0), Prod.eta]

private lemma swap_gap_real_algebra {η δ eδ sη s2 s8 x₀ y₀ x_d y_d Δ₀ Δ₁ x_c y_c : ℝ}
    (hη_pos : 0 < η) (hη_le20 : η ≤ 1 / 10 ^ 20) (hδ_le : δ ≤ η)
    (heδ : 1 - δ ≤ eδ ∧ eδ ≤ 1) (hsη0 : 0 ≤ sη) (hsη_sq : sη * sη = η)
    (hsη10 : sη ≤ 1 / 10 ^ 10) (hs2 : 1 < s2 ∧ s2 < 2) (hs8 : 5 / 2 < s8 ∧ s8 < 3)
    (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1 / 2) (hy₀ : 1 ≤ y₀ ∧ y₀ ≤ 3 / 2)
    (hcx : |x₀ - x_d| ≤ 10 ^ 5 * η) (hcy : |y₀ - y_d| ≤ 10 ^ 5 * η)
    (hΔ₀ : 0 ≤ Δ₀ ∧ Δ₀ ≤ sη) (hΔ₁ : -2 * sη ≤ Δ₁ ∧ Δ₁ ≤ -sη)
    (hx_step : x_c = eδ * x₀ + s2 * Δ₀) (hy_step : y_c = eδ * y₀ + s8 * Δ₁) :
    x_d ^ 2 - y_d ^ 2 < 0 ∧ x_c ^ 2 - y_c ^ 2 < 0 ∧
      (-10 : ℝ) ≤ (3 / 8 : ℝ) * (x_d ^ 2 - y_d ^ 2) ∧
      (3 / 2 : ℝ) * sη ≤ (3 / 8 : ℝ) * (x_c ^ 2 - y_c ^ 2) - (3 / 8 : ℝ) * (x_d ^ 2 - y_d ^ 2) := by
  have hη_le_sqrt : η ≤ (1 / 10 ^ 10 : ℝ) * sη := by
    calc η = sη * sη := hsη_sq.symm
      _ ≤ (1 / 10 ^ 10) * sη := mul_le_mul_of_nonneg_right hsη10 hsη0
  have htiny : (10 ^ 5 : ℝ) * η ≤ 1 / 10 ^ 15 := by linarith
  have heδ0 : 0 ≤ eδ := by linarith [heδ.1, hδ_le, hη_le20]
  have hxc_bd : 0 ≤ x_c ∧ x_c ≤ 3 / 5 := by
    rw [hx_step]
    refine ⟨add_nonneg (mul_nonneg heδ0 hx₀.1) (mul_nonneg (by linarith) hΔ₀.1), ?_⟩
    have hm1 : eδ * x₀ ≤ 1 * (1 / 2) := mul_le_mul heδ.2 hx₀.2 hx₀.1 zero_le_one
    have hm2 : s2 * Δ₀ ≤ 2 * (1 / 10 ^ 10) :=
      mul_le_mul hs2.2.le (hΔ₀.2.trans hsη10) hΔ₀.1 (by norm_num)
    linarith
  have hxd_bd : |x_d| ≤ 3 / 5 := by
    have h1 := abs_sub_le_iff.mp hcx
    exact abs_le.mpr ⟨by linarith [hx₀.1, htiny], by linarith [hx₀.2, htiny]⟩
  have hyd_bd : 9 / 10 ≤ y_d ∧ y_d ≤ 8 / 5 := by
    have h1 := abs_sub_le_iff.mp hcy
    exact ⟨by linarith [hy₀.1, htiny], by linarith [hy₀.2, htiny]⟩
  have hyc_bd : 9 / 10 ≤ y_c ∧ y_c ≤ 8 / 5 := by
    rw [hy_step]
    refine ⟨?_, ?_⟩
    · have hm1 : (1 - η) * 1 ≤ eδ * y₀ :=
        mul_le_mul (by linarith) hy₀.1 zero_le_one heδ0
      have hm2 : -(3 * (2 / 10 ^ 10)) ≤ s8 * Δ₁ := by
        have hpos : s8 * (-Δ₁) ≤ 3 * (2 / 10 ^ 10) :=
          mul_le_mul hs8.2.le (by linarith [hΔ₁.1, hsη10]) (by linarith [hΔ₁.2, hsη0])
            (by norm_num)
        linarith
      linarith [hη_le20]
    · have hm1 : eδ * y₀ ≤ 1 * (3 / 2) := mul_le_mul heδ.2 hy₀.2 (by linarith) zero_le_one
      have hm2 : s8 * Δ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  have hxd_yd_neg : x_d ^ 2 - y_d ^ 2 < 0 := by
    have hxsq : x_d ^ 2 ≤ (3 / 5) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxd_bd 2
    have hysq : (9 / 10 : ℝ) ^ 2 ≤ y_d ^ 2 := pow_le_pow_left₀ (by norm_num) hyd_bd.1 2
    linarith
  have hxc_yc_neg : x_c ^ 2 - y_c ^ 2 < 0 := by
    have hxsq : x_c ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ hxc_bd.1 hxc_bd.2 2
    have hysq : (9 / 10 : ℝ) ^ 2 ≤ y_c ^ 2 := pow_le_pow_left₀ (by norm_num) hyc_bd.1 2
    linarith
  have hx_diff_sq : -(2 * 10 ^ 5 * η) ≤ x_c ^ 2 - x_d ^ 2 := by
    have hxc_xd : -(1 + 10 ^ 5) * η ≤ x_c - x_d := by
      have h1 : -(δ * x₀) ≤ (eδ - 1) * x₀ :=
        calc -(δ * x₀) = (-δ) * x₀ := by ring
          _ ≤ (eδ - 1) * x₀ := mul_le_mul_of_nonneg_right (by linarith [heδ.1]) hx₀.1
      have h1' : δ * x₀ ≤ η * (1 / 2) := mul_le_mul hδ_le hx₀.2 hx₀.1 hη_pos.le
      have h2 : -(10 ^ 5 * η) ≤ x₀ - x_d := by linarith [abs_sub_le_iff.mp hcx]
      have h3 : 0 ≤ s2 * Δ₀ := mul_nonneg (by linarith) hΔ₀.1
      have hsplit : x_c - x_d = (eδ - 1) * x₀ + (x₀ - x_d) + s2 * Δ₀ := by rw [hx_step]; ring
      linarith
    rcases le_total 0 (x_c - x_d) with hpos | hneg
    · by_cases hxd0 : 0 ≤ x_d
      · have : x_d ^ 2 ≤ x_c ^ 2 := pow_le_pow_left₀ hxd0 (by linarith) 2
        linarith [hη_pos]
      · have hxmd : 0 ≤ -x_d ∧ -x_d ≤ 10 ^ 5 * η :=
          ⟨by linarith, by linarith [hx₀.1, abs_sub_le_iff.mp hcx]⟩
        have hsq_xd : x_d ^ 2 ≤ (10 ^ 5 * η) ^ 2 := by
          rw [← neg_sq]; exact pow_le_pow_left₀ hxmd.1 hxmd.2 2
        have hsq_lin : (10 ^ 5 * η) ^ 2 ≤ 10 ^ 5 * η := by
          have : (10 ^ 5 * η) ≤ 1 := by linarith
          calc (10 ^ 5 * η) ^ 2 = (10 ^ 5 * η) * (10 ^ 5 * η) := sq _
            _ ≤ 1 * (10 ^ 5 * η) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = 10 ^ 5 * η := one_mul _
        linarith [sq_nonneg x_c, hη_pos]
    · have habs_diff : |x_c - x_d| ≤ (1 + 10 ^ 5) * η :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_sum : |x_c + x_d| ≤ 6 / 5 := by
        calc |x_c + x_d| ≤ |x_c| + |x_d| := abs_add_le x_c x_d
          _ = x_c + |x_d| := by rw [abs_of_nonneg hxc_bd.1]
          _ ≤ 3 / 5 + 3 / 5 := add_le_add hxc_bd.2 hxd_bd
          _ = 6 / 5 := by norm_num
      have habs_sq : |x_c ^ 2 - x_d ^ 2| ≤ 2 * 10 ^ 5 * η := by
        rw [show x_c ^ 2 - x_d ^ 2 = (x_c - x_d) * (x_c + x_d) by ring, abs_mul]
        calc |x_c - x_d| * |x_c + x_d| ≤ ((1 + 10 ^ 5) * η) * (6 / 5) :=
              mul_le_mul habs_diff habs_sum (abs_nonneg _) (by positivity)
          _ ≤ 2 * 10 ^ 5 * η := by linarith [hη_pos]
      exact (abs_le.mp habs_sq).1
  have hy_diff_sq : (44 / 10 : ℝ) * sη ≤ y_d ^ 2 - y_c ^ 2 := by
    have hyd_yc : (5 / 2 - 1 / 100 : ℝ) * sη ≤ y_d - y_c := by
      have h1 : eδ * y₀ ≤ y₀ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right heδ.2 (by linarith [hy₀.1] : 0 ≤ y₀)
      have h2 : s8 * Δ₁ ≤ -(5 / 2) * sη := by
        have hpos : (5 / 2) * sη ≤ s8 * (-Δ₁) :=
          mul_le_mul hs8.1.le (by linarith [hΔ₁.2]) hsη0 (by linarith)
        linarith
      have h3 : -(10 ^ 5 * η) ≤ y_d - y₀ := by linarith [abs_sub_le_iff.mp hcy]
      have h4 : (10 ^ 5 : ℝ) * η ≤ (1 / 100 : ℝ) * sη := by linarith [hη_le_sqrt]
      have hsplit : y_d - y_c = (y_d - y₀) + (y₀ - eδ * y₀) - s8 * Δ₁ := by rw [hy_step]; ring
      linarith
    have hsum : (9 / 5 : ℝ) ≤ y_d + y_c := by linarith [hyd_bd.1, hyc_bd.1]
    calc (44 / 10 : ℝ) * sη ≤ ((5 / 2 - 1 / 100 : ℝ) * sη) * (9 / 5) := by linarith [hsη0]
      _ ≤ (y_d - y_c) * (y_d + y_c) :=
          mul_le_mul hyd_yc hsum (by norm_num) (by linarith [hyd_yc, hsη0])
      _ = y_d ^ 2 - y_c ^ 2 := by ring
  have htiny_sqrt : 2 * 10 ^ 5 * η ≤ (4 / 10 : ℝ) * sη := by linarith [hη_le_sqrt]
  have hdiff_all : 4 * sη ≤ (x_c ^ 2 - y_c ^ 2) - (x_d ^ 2 - y_d ^ 2) := by
    linarith [hx_diff_sq, hy_diff_sq, htiny_sqrt]
  have hlo_u : (-10 : ℝ) ≤ (3 / 8 : ℝ) * (x_d ^ 2 - y_d ^ 2) := by
    have hysq : y_d ^ 2 ≤ (8 / 5) ^ 2 := pow_le_pow_left₀ (by linarith [hyd_bd.1]) hyd_bd.2 2
    linarith [sq_nonneg x_d]
  exact ⟨hxd_yd_neg, hxc_yc_neg, hlo_u, by linarith⟩

/-- On `eInitSet η k₁ ∩ eIncSet η k₁ s` with `10 ^ 20 ≤ N`, `k₁ ∈ Ico (N / 4) (N / 2 - 1)`, and
`t₀ + η / 2 < s ≤ t₁`, both swap rates lie in `[exp (-10), 1]` and satisfy
`sContValW s ω₁ - sDiscValW η k₁ ω₁ ≥ exp (-10) * √η`. -/
theorem sDiscVal_lt_sContVal_on_event {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) {s : ℝ≥0} {ω₁ : MultiWienerSpace (Fin 2 × Fin 1)}
    (hs_lo : (gridTime (N : ℝ)⁻¹ k₁ : ℝ) + (N : ℝ)⁻¹ / 2 < (s : ℝ))
    (hs_hi : s ≤ gridTime (N : ℝ)⁻¹ (k₁ + 1))
    (hω₁ : ω₁ ∈ eInitSet (N : ℝ)⁻¹ k₁ ∩ eIncSet (N : ℝ)⁻¹ k₁ s) :
    let η := (N : ℝ)⁻¹
    Real.exp (-10) ≤ sDiscValW η k₁ ω₁ ∧ sDiscValW η k₁ ω₁ ≤ sContValW s ω₁ ∧
      sContValW s ω₁ ≤ 1 ∧
      Real.exp (-10) * Real.sqrt η ≤ sContValW s ω₁ - sDiscValW η k₁ ω₁ := by
  intro η
  obtain ⟨hηpos, _, _, _, _⟩ := gridTime_bounds_of_mem_Ico hN hk₁
  have hη_le20 : η ≤ 1 / 10 ^ 20 := by
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast hN
  have hsqrt_le10 : Real.sqrt η ≤ 1 / 10 ^ 10 := by
    calc Real.sqrt η ≤ Real.sqrt (1 / 10 ^ 20) := Real.sqrt_le_sqrt hη_le20
      _ = 1 / 10 ^ 10 := by rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 10)]; norm_num
  rcases hω₁ with ⟨⟨hx₀, hy₀, hclose⟩, ⟨hΔ₀, hΔ₁⟩⟩
  let t₀ := gridTime η k₁
  let t₁ := gridTime η (k₁ + 1)
  let δ : ℝ := (s : ℝ) - (t₀ : ℝ)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [hs_lo, hηpos]
  have hδ_le : δ ≤ η := by
    dsimp [δ]
    have h1 : (s : ℝ) ≤ (t₁ : ℝ) := NNReal.coe_le_coe.mpr hs_hi
    have h2 : (t₁ : ℝ) = (t₀ : ℝ) + η := gridTime_succ hηpos.le k₁
    linarith
  have hx_step : ouZero 1 4 s (ω₁, 0) (0, 0) =
      Real.exp (-δ) * ouZero 1 4 t₀ (ω₁, 0) (0, 0) +
        Real.sqrt 2 * (Real.exp (-(s : ℝ)) * (ibpPrimW (0, 0) s ω₁ - ibpPrimW (0, 0) t₀ ω₁)) := by
    have h := ouPathSeq_zero_step_coord (d := 1) 1 4 1 0 t₀ s (0, 0) (ω₁, 0)
    simp only [ouZero_eq_ouPathSeq_zero, twoChainDiffCol_1_4_zero_coord0, ibpPrim_eq_ibpPrimW] at h
    exact h
  have hy_step : ouZero 1 4 s (ω₁, 0) (1, 0) =
      Real.exp (-δ) * ouZero 1 4 t₀ (ω₁, 0) (1, 0) +
        Real.sqrt 8 * (Real.exp (-(s : ℝ)) * (ibpPrimW (1, 0) s ω₁ - ibpPrimW (1, 0) t₀ ω₁)) := by
    have h := ouPathSeq_zero_step_coord (d := 1) 1 4 1 0 t₀ s (1, 0) (ω₁, 0)
    simp only [ouZero_eq_ouPathSeq_zero, twoChainDiffCol_1_4_zero_coord1, ibpPrim_eq_ibpPrimW] at h
    exact h
  have hexpδ : 1 - δ ≤ Real.exp (-δ) ∧ Real.exp (-δ) ≤ 1 :=
    ⟨by linarith [Real.add_one_le_exp (-δ)], Real.exp_le_one_iff.mpr (by linarith)⟩
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hsqrt8 : (5 / 2 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 3 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  obtain ⟨hxd_yd_neg, hxc_yc_neg, hlo_u, hexp_gap⟩ := swap_gap_real_algebra hηpos hη_le20 hδ_le
    hexpδ (Real.sqrt_nonneg η) (Real.mul_self_sqrt hηpos.le) hsqrt_le10 hsqrt2 hsqrt8
    hx₀ hy₀ (hclose (0, 0)) (hclose (1, 0)) hΔ₀ hΔ₁ hx_step hy_step
  have hsD_eq : sDiscValW η k₁ ω₁ =
      Real.exp ((3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) := by
    rw [sDiscValW, phiSwap_def]
    exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith [hxd_yd_neg]))
  have hsC_eq : sContValW s ω₁ =
      Real.exp ((3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 -
        ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2)) := by
    rw [sContValW, phiSwap_def]
    exact min_eq_right (Real.exp_le_one_iff.mpr (by linarith [hxc_yc_neg]))
  rw [hsD_eq, hsC_eq]
  have hu_le_v : (3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
      discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2) ≤
      (3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 -
        ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2) := by
    linarith [hexp_gap, Real.sqrt_nonneg η]
  refine ⟨Real.exp_le_exp.mpr hlo_u, Real.exp_le_exp.mpr hu_le_v,
    Real.exp_le_one_iff.mpr (by linarith [hxc_yc_neg]), ?_⟩
  have hstep : Real.exp ((3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 -
        ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2)) -
      Real.exp ((3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) =
      Real.exp ((3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) *
        (Real.exp ((3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 -
            ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2) -
          (3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
            discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) - 1) := by
    rw [mul_sub (Real.exp ((3 / 8 : ℝ) * _)), mul_one, ← Real.exp_add]
    congr 2; ring
  rw [hstep]
  have h1 : Real.exp (-10) ≤ Real.exp ((3 / 8 : ℝ) *
      (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
        discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) :=
    Real.exp_le_exp.mpr hlo_u
  have h2 : Real.sqrt η ≤
      Real.exp ((3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 -
          ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2) -
        (3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2)) - 1 := by
    have hadd := Real.add_one_le_exp
      ((3 / 8 : ℝ) * (ouZero 1 4 s (ω₁, 0) (0, 0) ^ 2 - ouZero 1 4 s (ω₁, 0) (1, 0) ^ 2) -
        (3 / 8 : ℝ) * (discConstBeta₀ η 1 4 k₁ (ω₁, 0) (0, 0) ^ 2 -
          discConstBeta₀ η 1 4 k₁ (ω₁, 0) (1, 0) ^ 2))
    linarith [Real.sqrt_nonneg η]
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg η) (Real.exp_pos _).le

end SwappingGap

/-! ### 4. Disjoint Switching-Disagreement Events and Probability Lower Bound -/

section DisagreeEvent

/-- Switching-disagreement event `disagreeEvent N k₁` on `ReLDSpace 1` (`η = N⁻¹`):
first Poisson arrival in `(k₁ η + η / 2, (k₁ + 1) η]`, second interarrival `> 1`, no residual
flips before step `N`, Gaussian/increment localization, and mark `reLDMark 0 ∈ (sDiscVal,
sContVal]`. -/
def disagreeEvent (N k₁ : ℕ) : Set (ReLDSpace 1) :=
  let η : ℝ := (N : ℝ)⁻¹
  let t₀ : ℝ≥0 := gridTime η k₁
  let t₁ : ℝ≥0 := gridTime η (k₁ + 1)
  {ω |
    reLDExp 0 ω ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁ ∧
    1 < reLDExp 1 ω ∧
    (∀ j < N, discResRatio 1 η < reLDResMark j ω) ∧
    ω.1 ∈ eInitSet η k₁ ∩ eIncSet η k₁ (reLDExp 0 ω) ∧
    reLDMark 0 ω ∈ Set.Ioc (sDiscVal η k₁ ω) (sContVal ω)}

/-- Definitional unfolding of `disagreeEvent`. -/
theorem disagreeEvent_def (N k₁ : ℕ) :
    disagreeEvent N k₁ =
      let η : ℝ := (N : ℝ)⁻¹
      let t₀ : ℝ≥0 := gridTime η k₁
      let t₁ : ℝ≥0 := gridTime η (k₁ + 1)
      {ω |
        reLDExp 0 ω ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁ ∧
        1 < reLDExp 1 ω ∧
        (∀ j < N, discResRatio 1 η < reLDResMark j ω) ∧
        ω.1 ∈ eInitSet η k₁ ∩ eIncSet η k₁ (reLDExp 0 ω) ∧
        reLDMark 0 ω ∈ Set.Ioc (sDiscVal η k₁ ω) (sContVal ω)} := by rfl

/-- Explicit positive constant lower bound `cDisagreeProb := (1 / 36) * cWiener * exp (-10)` for
`(reLDMeasure 1).real (disagreeEvent N k₁) ≥ cDisagreeProb * η * √η`. -/
def cDisagreeProb : ℝ := (1 / 36 : ℝ) * cWiener * Real.exp (-10)

/-- Definitional unfolding of `cDisagreeProb`. -/
theorem cDisagreeProb_def : cDisagreeProb = (1 / 36 : ℝ) * cWiener * Real.exp (-10) := by rfl

/-- Positivity of `cDisagreeProb`. -/
theorem cDisagreeProb_pos : 0 < cDisagreeProb := by
  rw [cDisagreeProb_def]; exact mul_pos (mul_pos (by norm_num) cWiener_pos) (Real.exp_pos _)

/-- The disagreement events `{disagreeEvent N k₁ | k₁ : ℕ}` are pairwise disjoint when `0 < N`. -/
theorem pairwise_disjoint_disagreeEvent {N : ℕ} (hN : 0 < N) :
    Pairwise (fun k₁ k₁' ↦ Disjoint (disagreeEvent N k₁) (disagreeEvent N k₁')) := by
  intro k₁ k₁' hne
  have hηpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  rw [Set.disjoint_left]
  intro ω h1 h2
  have hI1 : gridTime (N : ℝ)⁻¹ k₁ < reLDExp 0 ω ∧
      reLDExp 0 ω ≤ gridTime (N : ℝ)⁻¹ (k₁ + 1) :=
    ⟨(le_add_of_nonneg_right bot_le).trans_lt h1.1.1, h1.1.2⟩
  have hI2 : gridTime (N : ℝ)⁻¹ k₁' < reLDExp 0 ω ∧
      reLDExp 0 ω ≤ gridTime (N : ℝ)⁻¹ (k₁' + 1) :=
    ⟨(le_add_of_nonneg_right bot_le).trans_lt h2.1.1, h2.1.2⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle := (monotone_gridTime hηpos.le hlt).trans_lt hI2.1
    exact hle.not_ge hI1.2
  · have hle := (monotone_gridTime hηpos.le hlt).trans_lt hI1.1
    exact hle.not_ge hI2.2

/-- Every `disagreeEvent N k₁` is measurable with respect to the full-clock filtration at
`gridTime (N : ℝ)⁻¹ (k₁ + 1)`. -/
theorem measurableSet_disagreeEvent (N k₁ : ℕ) :
    MeasurableSet[reLDFullClockFiltration 1 (gridTime (N : ℝ)⁻¹ (k₁ + 1))]
      (disagreeEvent N k₁) := by
  let η : ℝ := (N : ℝ)⁻¹
  let t₀ := gridTime η k₁
  let t₁ := gridTime η (k₁ + 1)
  let _ : MeasurableSpace (ReLDSpace 1) := reLDFullClockFiltration 1 t₁
  have hηnn : 0 ≤ η := by positivity
  have ht₀_le : t₀ ≤ t₁ := monotone_gridTime hηnn (Nat.le_succ k₁)
  have hfst : @Measurable (ReLDSpace 1) (MultiWienerSpace (Fin 2 × Fin 1))
      (reLDFullClockFiltration 1 t₁) (multiWienerFiltration (Fin 2 × Fin 1) t₁) Prod.fst :=
    (comap_measurable Prod.fst).mono (reLDFullClockFiltration_apply 1 t₁ ▸ le_sup_left) le_rfl
  have hsnd : @Measurable (ReLDSpace 1) ClockMarkSpace
      (reLDFullClockFiltration 1 t₁) inferInstance Prod.snd :=
    (comap_measurable Prod.snd).mono (reLDFullClockFiltration_apply 1 t₁ ▸ le_sup_right) le_rfl
  have he₀_m : Measurable (reLDExp (d := 1) 0) := by
    rw [reLDExp_def]; exact (measurable_pi_apply 0).comp (measurable_fst.comp hsnd)
  have he₁_m : Measurable (reLDExp (d := 1) 1) := by
    rw [reLDExp_def]; exact (measurable_pi_apply 1).comp (measurable_fst.comp hsnd)
  have hres_m (j : ℕ) : Measurable (reLDResMark (d := 1) j) := by
    rw [reLDResMark_def]
    exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hsnd))
  have hmark0_m : Measurable (reLDMark (d := 1) 0) := by
    rw [reLDMark_def]
    exact (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp hsnd))
  let sCap : ReLDSpace 1 → ℝ≥0 := fun ω ↦ min (reLDExp 0 ω) t₁
  have hsCap_m : Measurable sCap := he₀_m.min measurable_const
  have hibpCap_m (j : Fin 2 × Fin 1) : Measurable (fun ω : ReLDSpace 1 ↦
      ibpPrimW j (sCap ω) ω.1) := by
    let p : ReLDSpace 1 → Set.Iic t₁ × MultiWienerSpace (Fin 2 × Fin 1) :=
      fun ω ↦ (⟨sCap ω, min_le_right _ _⟩, ω.1)
    have hp_m : @Measurable (ReLDSpace 1) (Set.Iic t₁ × MultiWienerSpace (Fin 2 × Fin 1))
        (reLDFullClockFiltration 1 t₁)
        (@MeasurableSpace.prod _ _ inferInstance (multiWienerFiltration _ t₁)) p :=
      (hsCap_m.subtype_mk (h := fun ω ↦ min_le_right _ _)).prodMk hfst
    exact (isStronglyProgressive_ibpPrimW j t₁).measurable.comp hp_m
  have hibp0_m (j : Fin 2 × Fin 1) : Measurable (fun ω : ReLDSpace 1 ↦ ibpPrimW j t₀ ω.1) :=
    (measurable_ibpPrimW_of_le j ht₀_le).comp hfst
  have houCap_m (j : Fin 2 × Fin 1) : Measurable (fun ω : ReLDSpace 1 ↦
      ouZero 1 4 (sCap ω) (ω.1, 0) j) := by
    simp_rw [ouZero_def, ibpPrim_eq_ibpPrimW]
    exact measurable_const.mul
      (((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.comp hsCap_m).mul
        (hibpCap_m j))
  have hdisc_m (i : Fin 2 × Fin 1) :
      Measurable (fun ω : ReLDSpace 1 ↦ discConstBeta₀ η 1 4 k₁ ω i) := by
    rw [show (fun ω : ReLDSpace 1 ↦ discConstBeta₀ η 1 4 k₁ ω i) =
        fun ω ↦ discConstBeta₀ η 1 4 k₁ (ω.1, 0) i from
      funext fun ω ↦ discConstBeta₀_snd_indep η 1 4 k₁ ω.1 ω.2 i]
    exact ((measurable_discConstBeta₀_zero hηnn 1 4 k₁ i).mono
      ((multiWienerFiltration _).mono ht₀_le) le_rfl).comp hfst
  have hΔCap_m (j : Fin 2 × Fin 1) : Measurable (fun ω : ReLDSpace 1 ↦
      Real.exp (-(sCap ω : ℝ)) * (ibpPrimW j (sCap ω) ω.1 - ibpPrimW j t₀ ω.1)) :=
    ((Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable.comp hsCap_m).mul
      ((hibpCap_m j).sub (hibp0_m j))
  have hsContCap_m : Measurable (fun ω : ReLDSpace 1 ↦ sContValW (sCap ω) ω.1) := by
    simp only [sContValW, phiSwap_def]
    exact measurable_const.min (Real.continuous_exp.measurable.comp
      (measurable_const.mul (((houCap_m (0, 0)).pow_const 2).sub ((houCap_m (1, 0)).pow_const 2))))
  have hsDisc_m : Measurable (fun ω : ReLDSpace 1 ↦ sDiscVal η k₁ ω) := by
    simp only [sDiscVal, phiSwap_def]
    exact measurable_const.min (Real.continuous_exp.measurable.comp
      (measurable_const.mul (((hdisc_m (0, 0)).pow_const 2).sub ((hdisc_m (1, 0)).pow_const 2))))
  have hInit_full : MeasurableSet {ω : ReLDSpace 1 | ω.1 ∈ eInitSet η k₁} :=
    (((multiWienerFiltration _).mono ht₀_le) _ (eInitSet_measurable hηnn k₁)).preimage hfst
  have heq : disagreeEvent N k₁ =
      (reLDExp 0 ⁻¹' Set.Ioc (t₀ + (η / 2).toNNReal) t₁) ∩
      (reLDExp 1 ⁻¹' Set.Ioi 1) ∩
      (⋂ j ∈ Finset.range N, reLDResMark j ⁻¹' Set.Ioi (discResRatio 1 η)) ∩
      {ω | ω.1 ∈ eInitSet η k₁} ∩
      ((fun ω ↦ Real.exp (-(sCap ω : ℝ)) *
          (ibpPrimW (0, 0) (sCap ω) ω.1 - ibpPrimW (0, 0) t₀ ω.1)) ⁻¹' Set.Icc 0 (Real.sqrt η)) ∩
      ((fun ω ↦ Real.exp (-(sCap ω : ℝ)) *
          (ibpPrimW (1, 0) (sCap ω) ω.1 - ibpPrimW (1, 0) t₀ ω.1)) ⁻¹'
        Set.Icc (-2 * Real.sqrt η) (-Real.sqrt η)) ∩
      {ω | sDiscVal η k₁ ω < reLDMark 0 ω ∧ reLDMark 0 ω ≤ sContValW (sCap ω) ω.1} := by
    ext ω
    simp only [disagreeEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Finset.mem_range, sContVal_eq_sContValW]
    constructor
    · rintro ⟨hI, he1, hres, ⟨hinit, hinc⟩, hmark⟩
      have hcap : sCap ω = reLDExp 0 ω := min_eq_left hI.2
      rw [← hcap] at hinc hmark
      exact ⟨⟨⟨⟨⟨⟨hI, he1⟩, hres⟩, hinit⟩, hinc.1⟩, hinc.2⟩, hmark⟩
    · rintro ⟨⟨⟨⟨⟨⟨hI, he1⟩, hres⟩, hinit⟩, hinc0⟩, hinc1⟩, hmark⟩
      have hcap : sCap ω = reLDExp 0 ω := min_eq_left hI.2
      rw [hcap] at hinc0 hinc1 hmark
      exact ⟨hI, he1, hres, ⟨hinit, ⟨hinc0, hinc1⟩⟩, hmark⟩
  rw [heq]
  exact ((((((he₀_m measurableSet_Ioc).inter (he₁_m measurableSet_Ioi)).inter
    (MeasurableSet.biInter (Finset.range N).countable_toSet fun j _ ↦
      (hres_m j) measurableSet_Ioi)).inter hInit_full).inter
    ((hΔCap_m (0, 0)) measurableSet_Icc)).inter
    ((hΔCap_m (1, 0)) measurableSet_Icc)).inter
    ((measurableSet_lt hsDisc_m hmark0_m).inter (measurableSet_le hmark0_m hsContCap_m))

/-- Probability lower bound `(reLDMeasure 1).real (disagreeEvent N k₁) ≥ cDisagreeProb * η * √η`
when `10 ^ 20 ≤ N` and `k₁ ∈ Ico (N / 4) (N / 2 - 1)`. -/
theorem disagreeEvent_prob_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    let η := (N : ℝ)⁻¹
    cDisagreeProb * η * Real.sqrt η ≤ (reLDMeasure 1).real (disagreeEvent N k₁) := by
  intro η
  classical
  obtain ⟨hηpos, hη1, _, ht₁_le_half, _⟩ := gridTime_bounds_of_mem_Ico hN hk₁
  let t₀ := gridTime η k₁
  let t₁ := gridTime η (k₁ + 1)
  let μW := multiWienerMeasure (Fin 2 × Fin 1)
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  let μE : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let μU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hE_meas : MeasurableSet (disagreeEvent N k₁) :=
    ((reLDFullClockFiltration 1).le t₁) _ (measurableSet_disagreeEvent N k₁)
  let sE : Set (ℕ → ℝ≥0) := {e | e 0 ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁ ∧ 1 < e 1}
  let sR : Set (ℕ → ℝ) := {r | ∀ j < N, discResRatio 1 η < r j}
  have hsE_m : MeasurableSet sE :=
    ((measurable_pi_apply 0) measurableSet_Ioc).inter ((measurable_pi_apply 1) measurableSet_Ioi)
  have hsR_m : MeasurableSet sR := by
    have : sR = ⋂ j ∈ Finset.range N, (fun r : ℕ → ℝ ↦ r j) ⁻¹' Set.Ioi (discResRatio 1 η) := by
      ext r; simp [sR]
    rw [this]
    exact MeasurableSet.biInter (Finset.range N).countable_toSet fun j _ ↦
      (measurable_pi_apply j) measurableSet_Ioi
  have hE_prob : η / 18 ≤ μE.real sE := by
    have hind : iIndepFun (fun k (e : ℕ → ℝ≥0) ↦ (e k : ℝ)) μE := by
      have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ nnrealExpMeasure 1)
        (X := fun (_ : ℕ) (x : ℝ≥0) ↦ x) fun _ ↦ measurable_id
      exact hi.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ NNReal.continuous_coe.measurable
    have hlaw (k : ℕ) : HasLaw (fun e : ℕ → ℝ≥0 ↦ (e k : ℝ)) (expMeasure 1) μE := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) k
      refine ⟨(NNReal.continuous_coe.measurable.comp hmp.measurable).aemeasurable, ?_⟩
      rw [show (fun e : ℕ → ℝ≥0 ↦ (e k : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ (fun e : ℕ → ℝ≥0 ↦ e k) from rfl,
        ← Measure.map_map NNReal.continuous_coe.measurable hmp.measurable, hmp.map_eq,
        nnrealExpMeasure_def,
        Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
      have hae : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[expMeasure 1] id := by
        filter_upwards [ae_pos_expMeasure 1] with x hx; exact Real.coe_toNNReal x hx.le
      rw [Measure.map_congr hae, Measure.map_id]
    have ha_coe : ((t₀ + (η / 2).toNNReal : ℝ≥0) : ℝ) = (t₀ : ℝ) + η / 2 := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    have hb_coe : (t₁ : ℝ) = (t₀ : ℝ) + η := gridTime_succ hηpos.le k₁
    have hpre₀ : {e : ℕ → ℝ≥0 | e 0 ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁} =
        (fun e : ℕ → ℝ≥0 ↦ (e 0 : ℝ)) ⁻¹' Set.Ioc ((t₀ : ℝ) + η / 2) (t₁ : ℝ) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage, ← NNReal.coe_lt_coe,
        ← NNReal.coe_le_coe, ha_coe]
    have hpre₁ : {e : ℕ → ℝ≥0 | 1 < e 1} =
        (fun e : ℕ → ℝ≥0 ↦ (e 1 : ℝ)) ⁻¹' Set.Ioi (1 : ℝ) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_preimage]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    have hm0 : Measurable (fun e : ℕ → ℝ≥0 ↦ (e 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply 0)
    have hm1 : Measurable (fun e : ℕ → ℝ≥0 ↦ (e 1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply 1)
    have h0_eq : μE.real {e : ℕ → ℝ≥0 | e 0 ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁} =
        (expMeasure (1 : ℝ)).real (Set.Ioc ((t₀ : ℝ) + η / 2) (t₁ : ℝ)) := by
      rw [hpre₀, Measure.real_def, Measure.real_def, ← (hlaw 0).map_eq,
        Measure.map_apply hm0 measurableSet_Ioc]
    have h1_eq : μE.real {e : ℕ → ℝ≥0 | 1 < e 1} = (expMeasure (1 : ℝ)).real (Set.Ioi 1) := by
      rw [hpre₁, Measure.real_def, Measure.real_def, ← (hlaw 1).map_eq,
        Measure.map_apply hm1 measurableSet_Ioi]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp_m1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1) hexp1.le |>.trans' (by norm_num)
    have h0_prob : η / 6 ≤ μE.real {e : ℕ → ℝ≥0 | e 0 ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁} := by
      rw [h0_eq]
      have hle : (t₀ : ℝ) + η / 2 ≤ (t₁ : ℝ) := by linarith [hb_coe]
      have hbd := expMeasure_Ioc_ge (a := (t₀ : ℝ) + η / 2) (b := (t₁ : ℝ))
        (by positivity) hle
      have hexp_t1 : (1 / 3 : ℝ) ≤ Real.exp (-(t₁ : ℝ)) :=
        hexp_m1.trans (Real.exp_le_exp.mpr (by
          have : (t₁ : ℝ) ≤ 1 / 2 := by
            rw [gridTime_coe_of_nonneg hηpos.le]; exact ht₁_le_half
          linarith))
      have hsub : (t₁ : ℝ) - ((t₀ : ℝ) + η / 2) = η / 2 := by linarith [hb_coe]
      rw [hsub] at hbd
      calc η / 6 = (1 / 3) * (η / 2) := by ring
        _ ≤ Real.exp (-(t₁ : ℝ)) * (η / 2) := mul_le_mul_of_nonneg_right hexp_t1 (by positivity)
        _ ≤ _ := hbd
    have h1_prob : (1 / 3 : ℝ) ≤ μE.real {e : ℕ → ℝ≥0 | 1 < e 1} := by
      rw [h1_eq, measureReal_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr (by norm_num), one_mul]
      exact hexp_m1
    have h01 : IndepFun (fun e : ℕ → ℝ≥0 ↦ (e 0 : ℝ)) (fun e : ℕ → ℝ≥0 ↦ (e 1 : ℝ)) μE :=
      hind.indepFun (by decide)
    have hinter_eq : sE =
        ((fun e : ℕ → ℝ≥0 ↦ (e 0 : ℝ)) ⁻¹' Set.Ioc ((t₀ : ℝ) + η / 2) (t₁ : ℝ)) ∩
        ((fun e : ℕ → ℝ≥0 ↦ (e 1 : ℝ)) ⁻¹' Set.Ioi (1 : ℝ)) := by
      rw [← hpre₀, ← hpre₁]; rfl
    have hmul : μE.real sE =
        μE.real {e : ℕ → ℝ≥0 | e 0 ∈ Set.Ioc (t₀ + (η / 2).toNNReal) t₁} *
          μE.real {e : ℕ → ℝ≥0 | 1 < e 1} := by
      have h := h01.measure_inter_preimage_eq_mul (Set.Ioc ((t₀ : ℝ) + η / 2) (t₁ : ℝ))
        (Set.Ioi (1 : ℝ)) measurableSet_Ioc measurableSet_Ioi
      have hr := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
        ← hinter_eq, ← hpre₀, ← hpre₁] at hr
      exact hr
    rw [hmul]
    calc η / 18 = (η / 6) * (1 / 3) := by ring
      _ ≤ _ := mul_le_mul h0_prob h1_prob (by norm_num) (by positivity)
  have hR_prob : (1 / 2 : ℝ) ≤ μU.real sR := by
    have hind : iIndepFun (fun j (r : ℕ → ℝ) ↦ r j) μU :=
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    have heq_inter : sR = ⋂ j ∈ Finset.range N,
        (fun r : ℕ → ℝ ↦ r j) ⁻¹' Set.Ioi (discResRatio 1 η) := by
      ext r; simp [sR]
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range N)
      (sets := fun _ ↦ Set.Ioi (discResRatio 1 η)) (fun _ _ ↦ measurableSet_Ioi)
    rw [← heq_inter] at hprod
    have hterm (j : ℕ) : (1 - η ^ 2 : ℝ) ≤
        (μU ((fun r : ℕ → ℝ ↦ r j) ⁻¹' Set.Ioi (discResRatio 1 η))).toReal := by
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) j
      rw [hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet, ← Measure.real_def,
        ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        ← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
      have hq0 : 0 ≤ discResRatio 1 η := discResRatio_nonneg 1 η
      have hq_sq : discResRatio 1 η ≤ η ^ 2 := discResRatio_one_le_sq hηpos.le hη1
      have hq1 : discResRatio 1 η ≤ 1 := hq_sq.trans (by nlinarith [hηpos, hη1])
      split_ifs with h1 h2
      · linarith
      · linarith
      · linarith
    have hreal_prod : μU.real sR =
        ∏ j ∈ Finset.range N,
          (μU ((fun r : ℕ → ℝ ↦ r j) ⁻¹' Set.Ioi (discResRatio 1 η))).toReal := by
      rw [Measure.real_def, hprod, ENNReal.toReal_prod]
    rw [hreal_prod]
    calc (1 / 2 : ℝ) ≤ (1 - η ^ 2) ^ N := one_sub_inv_sq_pow_ge_half (by omega)
      _ = ∏ _j ∈ Finset.range N, (1 - η ^ 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range N,
            (μU ((fun r : ℕ → ℝ ↦ r j) ⁻¹' Set.Ioi (discResRatio 1 η))).toReal :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp only [η]; nlinarith [hηpos, hη1])
            fun j _ ↦ hterm j
  let gWM (e : ℕ → ℝ≥0) (ω₁ : MultiWienerSpace (Fin 2 × Fin 1)) (m : ℕ → ℝ) : ℝ :=
    if ω₁ ∈ eInitSet η k₁ ∩ eIncSet η k₁ (e 0) ∧
        m 0 ∈ Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁) then 1 else 0
  have hinner_ge (e : ℕ → ℝ≥0) (he : e ∈ sE) :
      cWiener * (Real.exp (-10) * Real.sqrt η) ≤ ∫ m, ∫ ω₁, gWM e ω₁ m ∂μW ∂μU := by
    have he0_lo : (t₀ : ℝ) + η / 2 < (e 0 : ℝ) := by
      have := NNReal.coe_lt_coe.mpr he.1.1
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at this
    have he0_hi : e 0 ≤ t₁ := he.1.2
    have hts : t₀ ≤ e 0 := by rw [← NNReal.coe_le_coe]; linarith [he0_lo, hηpos]
    have hg_meas : Measurable (fun p : MultiWienerSpace (Fin 2 × Fin 1) × (ℕ → ℝ) ↦
        gWM e p.1 p.2) := by
      have hset1 : MeasurableSet (eInitSet η k₁ ∩ eIncSet η k₁ (e 0)) :=
        (((multiWienerFiltration _).le t₀) _ (eInitSet_measurable hηpos.le k₁)).inter
          (((multiWienerFiltration _).le (e 0)) _ (eIncSet_measurable k₁ hts le_rfl))
      have hsD : Measurable (fun ω₁ ↦ sDiscValW η k₁ ω₁) := by
        simp only [sDiscValW, phiSwap_def]
        have hd (i : Fin 2 × Fin 1) : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
            discConstBeta₀ η 1 4 k₁ (ω₁, 0) i) :=
          (measurable_discConstBeta₀_zero hηpos.le 1 4 k₁ i).mono
            ((multiWienerFiltration _).le t₀) le_rfl
        exact measurable_const.min (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((hd (0, 0)).pow_const 2).sub ((hd (1, 0)).pow_const 2))))
      have hsC : Measurable (fun ω₁ ↦ sContValW (e 0) ω₁) := by
        simp only [sContValW, phiSwap_def]
        have ho (i : Fin 2 × Fin 1) : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin 1) ↦
            ouZero 1 4 (e 0) (ω₁, 0) i) :=
          (measurable_ouZero_coord 1 4 (e 0) i).mono
            ((MeasurableSpace.comap_mono (singleWienerFiltration.le (e 0))).trans
              (measurable_pi_apply i).comap_le) le_rfl
        exact measurable_const.min (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((ho (0, 0)).pow_const 2).sub ((ho (1, 0)).pow_const 2))))
      have hm0 : Measurable (fun p : MultiWienerSpace (Fin 2 × Fin 1) × (ℕ → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      exact Measurable.ite ((hset1.preimage measurable_fst).inter
          ((measurableSet_lt (hsD.comp measurable_fst) hm0).inter
            (measurableSet_le hm0 (hsC.comp measurable_fst))))
        measurable_const measurable_const
    have hg_int : Integrable (fun p : MultiWienerSpace (Fin 2 × Fin 1) × (ℕ → ℝ) ↦
        gWM e p.1 p.2) (μW.prod μU) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (.of_forall fun p ↦ by
        dsimp only [gWM]; split_ifs <;> norm_num)
    have hswap : ∫ m, ∫ ω₁, gWM e ω₁ m ∂μW ∂μU = ∫ ω₁, ∫ m, gWM e ω₁ m ∂μU ∂μW :=
      (integral_integral_swap hg_int).symm
    have hinner_m (ω₁ : MultiWienerSpace (Fin 2 × Fin 1)) :
        (eInitSet η k₁ ∩ eIncSet η k₁ (e 0)).indicator
            (fun _ ↦ Real.exp (-10) * Real.sqrt η) ω₁ ≤
          ∫ m, gWM e ω₁ m ∂μU := by
      by_cases hω₁ : ω₁ ∈ eInitSet η k₁ ∩ eIncSet η k₁ (e 0)
      · rw [Set.indicator_of_mem hω₁]
        have hgap := sDiscVal_lt_sContVal_on_event hN hk₁ he0_lo he0_hi hω₁
        have hlo0 : 0 ≤ sDiscValW η k₁ ω₁ := (Real.exp_pos _).le.trans hgap.1
        have hle_sc : sDiscValW η k₁ ω₁ ≤ sContValW (e 0) ω₁ := hgap.2.1
        have hhi1 : sContValW (e 0) ω₁ ≤ 1 := hgap.2.2.1
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) 0
        have heq_m : (fun m : ℕ → ℝ ↦ gWM e ω₁ m) =
            ((Function.eval 0 : (ℕ → ℝ) → ℝ) ⁻¹'
              Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext m; simp [gWM, hω₁.1, hω₁.2, Set.indicator]
        have hpre_m : MeasurableSet ((Function.eval 0 : (ℕ → ℝ) → ℝ) ⁻¹'
            Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁)) :=
          (measurable_pi_apply 0) measurableSet_Ioc
        have hmeas_int : ∫ m, gWM e ω₁ m ∂μU =
            (uniformMeasure 0 1).real (Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁)) := by
          rw [heq_m, integral_indicator hpre_m, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Measure.real_def,
            hmp.measure_preimage measurableSet_Ioc.nullMeasurableSet]
        have hU_eq : (uniformMeasure 0 1).real
            (Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁)) =
            sContValW (e 0) ω₁ - sDiscValW η k₁ ω₁ := by
          rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.mpr hle_sc)
              measurableSet_Iic (measure_ne_top _ _), ← cdf_eq_real, ← cdf_eq_real,
            cdf_uniformMeasure zero_lt_one, cdf_uniformMeasure zero_lt_one]
          split_ifs <;> linarith
        rw [hmeas_int, hU_eq]
        exact hgap.2.2.2
      · rw [Set.indicator_of_notMem hω₁]
        exact integral_nonneg fun m ↦ by dsimp only [gWM]; split_ifs <;> norm_num
    have hset1_m : MeasurableSet (eInitSet η k₁ ∩ eIncSet η k₁ (e 0)) :=
      (((multiWienerFiltration _).le t₀) _ (eInitSet_measurable hηpos.le k₁)).inter
        (((multiWienerFiltration _).le (e 0)) _ (eIncSet_measurable k₁ hts le_rfl))
    have hcw := eInit_inter_eInc_prob_ge hN hk₁ he0_lo he0_hi
    calc cWiener * (Real.exp (-10) * Real.sqrt η)
        ≤ μW.real (eInitSet η k₁ ∩ eIncSet η k₁ (e 0)) * (Real.exp (-10) * Real.sqrt η) :=
          mul_le_mul_of_nonneg_right hcw (by positivity)
      _ = ∫ ω₁, (eInitSet η k₁ ∩ eIncSet η k₁ (e 0)).indicator
            (fun _ ↦ Real.exp (-10) * Real.sqrt η) ω₁ ∂μW := by
          rw [integral_indicator hset1_m, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω₁, ∫ m, gWM e ω₁ m ∂μU ∂μW := by
          refine integral_mono ((integrable_const _).indicator hset1_m)
            (hg_int.integral_prod_left) hinner_m
      _ = ∫ m, ∫ ω₁, gWM e ω₁ m ∂μW ∂μU := hswap.symm
  let f : ReLDSpace 1 → ℝ := (disagreeEvent N k₁).indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f (reLDMeasure 1) := (integrable_const 1).indicator hE_meas
  have hf_eq (ω₁ : MultiWienerSpace (Fin 2 × Fin 1)) (e : ℕ → ℝ≥0) (m r : ℕ → ℝ) :
      f (ω₁, (e, (m, r))) =
        (if e ∈ sE then (1 : ℝ) else 0) * (gWM e ω₁ m * (if r ∈ sR then (1 : ℝ) else 0)) := by
    have hmem : (ω₁, (e, (m, r))) ∈ disagreeEvent N k₁ ↔
        e ∈ sE ∧ (ω₁ ∈ eInitSet η k₁ ∩ eIncSet η k₁ (e 0) ∧
          m 0 ∈ Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁)) ∧ r ∈ sR := by
      simp only [disagreeEvent, Set.mem_ofPred_eq, reLDExp_apply, reLDResMark_apply,
        reLDMark_apply, sDiscVal_eq_sDiscValW, sContVal_eq_sContValW, sE, sR]
      dsimp only [η, t₀, t₁]
      tauto
    dsimp only [f, Set.indicator, gWM]
    simp_rw [hmem]
    by_cases h1 : e ∈ sE <;> by_cases h2 : ω₁ ∈ eInitSet η k₁ ∩ eIncSet η k₁ (e 0) ∧
        m 0 ∈ Set.Ioc (sDiscValW η k₁ ω₁) (sContValW (e 0) ω₁) <;> by_cases h3 : r ∈ sR <;>
      simp [h1, h2, h3]
  have hreal_eq : (reLDMeasure 1).real (disagreeEvent N k₁) = ∫ ω, f ω ∂reLDMeasure 1 := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hstep1 : ∫ ω, f ω ∂reLDMeasure 1 =
      ∫ c, ∫ ω₁, f (ω₁, c) ∂μW ∂clockMarkMeasure := by
    rw [reLDMeasure_def]
    exact integral_prod_symm f (reLDMeasure_def 1 ▸ hf_int)
  have hstep2 : ∫ c, ∫ ω₁, f (ω₁, c) ∂μW ∂clockMarkMeasure =
      ∫ e, ∫ mr : (ℕ → ℝ) × (ℕ → ℝ), ∫ ω₁, f (ω₁, (e, mr)) ∂μW ∂(μU.prod μU) ∂μE := by
    have hf_clock : Integrable (fun c ↦ ∫ ω₁, f (ω₁, c) ∂μW) clockMarkMeasure :=
      (reLDMeasure_def 1 ▸ hf_int).integral_prod_right
    rw [clockMarkMeasure_def] at hf_clock ⊢
    exact integral_prod _ hf_clock
  have hstep3 (e : ℕ → ℝ≥0) :
      (∫ mr : (ℕ → ℝ) × (ℕ → ℝ), ∫ ω₁, f (ω₁, (e, mr)) ∂μW ∂(μU.prod μU)) =
        (if e ∈ sE then (1 : ℝ) else 0) *
          ((∫ m, ∫ ω₁, gWM e ω₁ m ∂μW ∂μU) * μU.real sR) := by
    have hfun : (fun mr : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∫ ω₁, f (ω₁, (e, mr)) ∂μW) =
        fun mr ↦ ((if e ∈ sE then (1 : ℝ) else 0) * (∫ ω₁, gWM e ω₁ mr.1 ∂μW)) *
          (if mr.2 ∈ sR then (1 : ℝ) else 0) := by
      ext ⟨m, r⟩
      simp_rw [hf_eq, integral_const_mul, integral_mul_const]
      ring
    rw [hfun,
      integral_prod_mul (μ := μU) (ν := μU)
        (fun m ↦ (if e ∈ sE then (1 : ℝ) else 0) * ∫ ω₁, gWM e ω₁ m ∂μW)
        (fun r ↦ if r ∈ sR then (1 : ℝ) else 0),
      integral_const_mul, mul_assoc]
    congr 2
    rw [show (fun r : ℕ → ℝ ↦ if r ∈ sR then (1 : ℝ) else 0) =
        sR.indicator (fun _ ↦ (1 : ℝ)) from by ext r; simp [Set.indicator],
      integral_indicator hsR_m, setIntegral_const, smul_eq_mul, mul_one]
  have houter_ge (e : ℕ → ℝ≥0) :
      sE.indicator (fun _ ↦ (1 / 2 : ℝ) * (cWiener * (Real.exp (-10) * Real.sqrt η))) e ≤
        ∫ mr : (ℕ → ℝ) × (ℕ → ℝ), ∫ ω₁, f (ω₁, (e, mr)) ∂μW ∂(μU.prod μU) := by
    rw [hstep3 e]
    by_cases he : e ∈ sE
    · rw [Set.indicator_of_mem he, ite_eq_left_iff.mpr fun h ↦ absurd he h, one_mul]
      calc (1 / 2 : ℝ) * (cWiener * (Real.exp (-10) * Real.sqrt η))
          = (cWiener * (Real.exp (-10) * Real.sqrt η)) * (1 / 2) := by ring
        _ ≤ (∫ m, ∫ ω₁, gWM e ω₁ m ∂μW ∂μU) * μU.real sR :=
            mul_le_mul (hinner_ge e he) hR_prob (by norm_num)
              (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by
                dsimp only [gWM]; split_ifs <;> norm_num)
    · rw [Set.indicator_of_notMem he, ite_eq_right_iff.mpr fun h ↦ absurd h he, zero_mul]
  have hf_clock_int : Integrable (fun e : ℕ → ℝ≥0 ↦
      ∫ mr : (ℕ → ℝ) × (ℕ → ℝ), ∫ ω₁, f (ω₁, (e, mr)) ∂μW ∂(μU.prod μU)) μE := by
    have hf_clock : Integrable (fun c ↦ ∫ ω₁, f (ω₁, c) ∂μW) clockMarkMeasure :=
      (reLDMeasure_def 1 ▸ hf_int).integral_prod_right
    rw [clockMarkMeasure_def] at hf_clock
    exact hf_clock.integral_prod_left
  rw [hreal_eq, hstep1, hstep2]
  calc cDisagreeProb * η * Real.sqrt η
      = (η / 18) * ((1 / 2 : ℝ) * (cWiener * (Real.exp (-10) * Real.sqrt η))) := by
        rw [cDisagreeProb_def]; ring
    _ ≤ μE.real sE * ((1 / 2 : ℝ) * (cWiener * (Real.exp (-10) * Real.sqrt η))) :=
        mul_le_mul_of_nonneg_right hE_prob
          (mul_nonneg (by norm_num)
            (mul_nonneg cWiener_pos.le (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))))
    _ = ∫ e, sE.indicator
          (fun _ ↦ (1 / 2 : ℝ) * (cWiener * (Real.exp (-10) * Real.sqrt η))) e ∂μE := by
        rw [integral_indicator hsE_m, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ e, ∫ mr : (ℕ → ℝ) × (ℕ → ℝ), ∫ ω₁, f (ω₁, (e, mr)) ∂μW ∂(μU.prod μU) ∂μE :=
        integral_mono ((integrable_const _).indicator hsE_m) hf_clock_int houter_ge

end DisagreeEvent

end

end

end Papers.arxiv_2107_06330
