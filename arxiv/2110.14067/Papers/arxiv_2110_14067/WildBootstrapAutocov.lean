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

public import Papers.arxiv_2110_14067.BootstrapComparison
public import Papers.arxiv_2110_14067.ConsistentVarianceAutocov

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conditional Residual Moment Bounds and Wild Bootstrap for Autocovariances

Conditional $L^{m/4}(\mathbf{P}^*)$ and Markov tail bounds for linear residual multiplier sums
(`eLpNorm_sum_sq_secondOrderResidual_le`, `isBigOProb_sup'_eLpNorm_bootResidualSum`,
`exists_goodEvent_bootResidualSum_tail_le`) and Theorem 4(i) (`\label{thm.bootstrap}`,
`\eqref{eq.Boot_delta_sigma}`) for simultaneous sample autocovariances under `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».eLpNorm_sum_sq_secondOrderResidual_le`,
  `Papers.«arxiv-2110.14067».eLpNorm_sqrt_sum_sq_secondOrderResidual_le`: uniform $L^{m/4}$ and
  $L^{m/2}$ residual square-sum bounds (`\eqref{eq.epsilonNorm}`).
* `Papers.«arxiv-2110.14067».isBigOProb_sup'_eLpNorm_bootResidualSum`,
  `Papers.«arxiv-2110.14067».exists_goodEvent_bootResidualSum_tail_le`: conditional-$L^{m/4}$
  multiplier moment and Markov tail helpers (`\eqref{eq.half_Cov}`).
* `Papers.«arxiv-2110.14067».bootAutocovRoot_kolmogorov_isBigOProb`,
  `Papers.«arxiv-2110.14067».bootAutocovRoot_kolmogorov_isBigOProb_hasLaw`: Theorem 4(i)
  simultaneous autocovariance wild-bootstrap Kolmogorov rate.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`), Theorem 4(i)
(`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_sigma}`, lines 889–920 and 2054–2152).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Conditional $L^{m/4}$ Moment and Markov Tail Bounds -/

private lemma bootResidualLin_eq_sum_fin {T l : ℕ} {s_i : Finset ℕ} (hs_subT : s_i ⊆ Icc 1 T)
    (X : ℤ → ℝ) (sc : ℝ) (ε : EuclideanSpace ℝ (Fin T)) :
    sc * ∑ i ∈ s_i, (if hi : i - 1 < T then secondOrderResidual X T l i * ε ⟨i - 1, hi⟩ else 0) =
      ∑ r : Fin T,
        (if r.1 + 1 ∈ s_i then sc * secondOrderResidual X T l (r.1 + 1) else 0) * ε r := by
  rw [← sum_fin_filter_Icc_eq hs_subT (secondOrderResidual X T l) (fun r ↦ ε r), mul_sum]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> ring

/-- Conditional $L^{m/4}(P_T)$ bound for $\sum_{i = 1}^{N_T} (\widehat{\epsilon}_i^{(j)})^2$
(`\eqref{eq.epsilonNorm}`, `Arxiv.tex:2127-2140`). -/
theorem eLpNorm_sum_sq_secondOrderResidual_le {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX γN : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX)
    (h2αβ : 2 * αX * βX ≤ 1) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (N : ℕ → ℕ) (hN : ∃ CN ≥ 0, ∀ᶠ T in atTop, (N T : ℝ) ≤ CN * (T : ℝ) ^ γN) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      MemLp (fun ω ↦ ∑ i ∈ Icc 1 (N T),
          (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j.1 i) ^ 2)
        (ENNReal.ofReal (m / 4)) (Measure.infinitePi (μ T)) ∧
      (eLpNorm (fun ω ↦ ∑ i ∈ Icc 1 (N T),
          (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j.1 i) ^ 2)
        (ENNReal.ofReal (m / 4)) (Measure.infinitePi (μ T))).toReal ≤ C * (T : ℝ) ^ γN := by
  obtain ⟨_, _, _, hg_meas, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i j ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocovSingleWeight (d T) j.1) i
  have hmrd_Z := isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1)) hm hαX
    hβX hX d hd (fun T j ↦ autocovSingleWeight (d T) j.1) ⟨1, zero_le_one, Eventually.of_forall
      fun T j ↦ (sum_sq_autocovSingleWeight_le_one (d T) j.1).trans_eq (one_pow 2).symm⟩
  obtain ⟨_, _, _, _, hZ_mem, _, _, ⟨C₁, _, hC₁_ev⟩, _⟩ := isMediumRangeDependent_iff.mp hmrd_Z
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := eLpNorm_sampleAutocovLag_sub_le hm hαX hβX hX hstat d hd
  obtain ⟨CN, hCN, hN_ev⟩ := hN
  have hm41 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 4) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 4)
  refine ⟨2 * CN * C₁ ^ 2 + 2 * CN * Cσ ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₁_ev, hσ_ev, hN_ev] with T hT1 hC₁T hσT hNT j
  set P := Measure.infinitePi (μ T); have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let X (ω : ℤ → E) (t : ℤ) : ℝ := causalProcess (g T t) t ω
  set Z_sq : (ℤ → E) → ℝ := fun ω ↦
    ∑ i ∈ Icc 1 (N T), (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω) ^ 2
  set D_sq : (ℤ → E) → ℝ := fun ω ↦
    (N T : ℝ) * (sampleAutocovLag (X ω) T j.1 - autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)) ^ 2
  have hZsq_i (i : ℕ) : MemLp (fun ω ↦ (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω) ^ 2)
      (ENNReal.ofReal (m / 4)) P ∧ (eLpNorm (fun ω ↦
        (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω) ^ 2) (ENNReal.ofReal (m / 4)) P).toReal ≤
      C₁ ^ 2 := by
    have hp := eLpNorm_mul_half_le (by linarith : 0 < m / 2) (hZ_mem T i j) (hZ_mem T i j)
    rw [show (m / 2) / 2 = m / 4 by ring] at hp; simp_rw [← sq] at hp
    exact ⟨hp.1, hp.2.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (hC₁T (i : ℤ) j) 2)⟩
  have hZsq_eq : Z_sq = ∑ i ∈ Icc 1 (N T), fun ω ↦
      (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω) ^ 2 := funext fun ω ↦ by simp [Z_sq]
  have hZsq_mem : MemLp Z_sq (ENNReal.ofReal (m / 4)) P :=
    hZsq_eq ▸ memLp_finsetSum' _ fun i _ ↦ (hZsq_i i).1
  have hZsq_le : (eLpNorm Z_sq (ENNReal.ofReal (m / 4)) P).toReal ≤ CN * C₁ ^ 2 * (T : ℝ) ^ γN := by
    rw [hZsq_eq]; refine (eLpNorm_toReal_sum_le hm41 (s := Icc 1 (N T))
      fun i _ ↦ (hZsq_i i).1).trans ((sum_le_sum fun i _ ↦ (hZsq_i i).2).trans ?_)
    rw [sum_const, Nat.card_Icc, show N T + 1 - 1 = N T by omega, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hNT (sq_nonneg C₁)).trans_eq (by ring)
  have hDsq_base := eLpNorm_mul_half_le (by linarith : 0 < m / 2)
    (lt_of_le_of_lt (hσT j) ENNReal.ofReal_lt_top) (lt_of_le_of_lt (hσT j) ENNReal.ofReal_lt_top)
  rw [show (m / 2) / 2 = m / 4 by ring] at hDsq_base; simp_rw [← sq] at hDsq_base
  have hDsq_mem : MemLp D_sq (ENNReal.ofReal (m / 4)) P := hDsq_base.1.const_mul (N T : ℝ)
  have hDsq_le : (eLpNorm D_sq (ENNReal.ofReal (m / 4)) P).toReal ≤ CN * Cσ ^ 2 * (T : ℝ) ^ γN := by
    have hD_to := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hσT j)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    have hbase : (eLpNorm (fun ω ↦ (sampleAutocovLag (X ω) T j.1 -
        autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)) ^ 2) (ENNReal.ofReal (m / 4)) P).toReal ≤
        Cσ ^ 2 * (T : ℝ) ^ (2 * αX * βX - 1) := by
      refine hDsq_base.2.trans ((pow_le_pow_left₀ ENNReal.toReal_nonneg hD_to 2).trans_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ _) 2, ← Real.rpow_mul hT_pos.le]; congr 2; ring
    rw [show D_sq = (N T : ℝ) • fun ω ↦ (sampleAutocovLag (X ω) T j.1 -
        autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)) ^ 2 by ext; simp [D_sq],
      eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    refine (mul_le_mul hNT hbase ENNReal.toReal_nonneg (by positivity)).trans ?_
    rw [show CN * (T : ℝ) ^ γN * (Cσ ^ 2 * (T : ℝ) ^ (2 * αX * βX - 1)) =
        CN * Cσ ^ 2 * ((T : ℝ) ^ γN * (T : ℝ) ^ (2 * αX * βX - 1)) by ring,
      ← Real.rpow_add hT_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) (by linarith)) (by positivity)
  set F : (ℤ → E) → ℝ := fun ω ↦ ∑ i ∈ Icc 1 (N T), (secondOrderResidual (X ω) T j.1 i) ^ 2
  have hF_meas : Measurable F := measurable_sum _ fun i _ ↦ by
    simp only [secondOrderResidual_apply]
    exact (((measurable_causalProcess (hg_meas T (i : ℤ) ()) (i : ℤ)).mul
      (measurable_causalProcess (hg_meas T ((i : ℤ) - (j.1 : ℤ)) ()) ((i : ℤ) - (j.1 : ℤ)))).sub
      (measurable_sampleAutocovLag_of (fun t ↦ measurable_causalProcess (hg_meas T t ()) t)
        T j.1)).pow_const 2
  have hF_le (ω : ℤ → E) : ‖F ω‖ ≤ ‖(2 : ℝ) • Z_sq ω + (2 : ℝ) • D_sq ω‖ := by
    have hpt (i : ℕ) : (secondOrderResidual (X ω) T j.1 i) ^ 2 ≤
        2 * (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω) ^ 2 + 2 * (sampleAutocovLag (X ω) T j.1 -
          autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)) ^ 2 := by
      have hZ_eq := causalProcess_autocovSingleWeight_eq_autocovCenteredLag
        (Nat.lt_succ_iff.mp j.isLt) (hstat T) (hmean_all T 0 ()) (i : ℤ) ω
      rw [autocovCenteredLag_apply] at hZ_eq
      rw [secondOrderResidual_apply, show X ω (i : ℤ) * X ω ((i : ℤ) - (j.1 : ℤ)) -
          sampleAutocovLag (X ω) T j.1 = causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω -
          (sampleAutocovLag (X ω) T j.1 - autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)) by
          dsimp only [X]; rw [hZ_eq]; ring]
      nlinarith [sq_nonneg (causalProcess (gZ T (i : ℤ) j) (i : ℤ) ω +
        (sampleAutocovLag (X ω) T j.1 - autocovariance (fun t ω ↦ X ω t) P (j.1 : ℤ)))]
    have hsum_le : F ω ≤ 2 * Z_sq ω + 2 * D_sq ω := by
      refine (sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, Nat.card_Icc,
        show N T + 1 - 1 = N T by omega, nsmul_eq_mul]
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _), Real.norm_of_nonneg (by
      simp only [smul_eq_mul]; exact add_nonneg (mul_nonneg zero_le_two
        (sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg zero_le_two (by positivity)))]
    simpa only [smul_eq_mul] using hsum_le
  have hRHS_mem : MemLp ((2 : ℝ) • Z_sq + (2 : ℝ) • D_sq) (ENNReal.ofReal (m / 4)) P :=
    (hZsq_mem.const_smul 2).add (hDsq_mem.const_smul 2)
  have heLp : eLpNorm F (ENNReal.ofReal (m / 4)) P ≤
      eLpNorm ((2 : ℝ) • Z_sq + (2 : ℝ) • D_sq) (ENNReal.ofReal (m / 4)) P :=
    eLpNorm_mono_ae hF_meas.aestronglyMeasurable (Eventually.of_forall hF_le)
  refine ⟨lt_of_le_of_lt heLp hRHS_mem.eLpNorm_lt_top, ?_⟩
  have hto := (ENNReal.toReal_mono hRHS_mem.eLpNorm_ne_top heLp).trans
    (eLpNorm_toReal_add_le hm41 (hZsq_mem.const_smul 2) (hDsq_mem.const_smul 2))
  simp_rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal zero_le_two,
    ENNReal.toReal_ofReal zero_le_two] at hto
  exact hto.trans ((add_le_add (mul_le_mul_of_nonneg_left hZsq_le zero_le_two)
    (mul_le_mul_of_nonneg_left hDsq_le zero_le_two)).trans_eq (by ring))

/-- Conditional $L^{m/2}(P_T)$ bound for
$\sqrt{\sum_{i = 1}^{N_T} (\widehat{\epsilon}_i^{(j)})^2}$. -/
theorem eLpNorm_sqrt_sum_sq_secondOrderResidual_le {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m αX βX γN : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hβX : 0 ≤ βX)
    (h2αβ : 2 * αX * βX ≤ 1) (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (N : ℕ → ℕ) (hN : ∃ CN ≥ 0, ∀ᶠ T in atTop, (N T : ℝ) ≤ CN * (T : ℝ) ^ γN) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ j : Fin (d T + 1),
      MemLp (fun ω ↦ Real.sqrt (∑ i ∈ Icc 1 (N T),
          (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j.1 i) ^ 2))
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ∧
      (eLpNorm (fun ω ↦ Real.sqrt (∑ i ∈ Icc 1 (N T),
          (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j.1 i) ^ 2))
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T))).toReal ≤ C * (T : ℝ) ^ (γN / 2) := by
  obtain ⟨C, hC, hEv⟩ := eLpNorm_sum_sq_secondOrderResidual_le hm hαX hβX h2αβ hX hstat d hd N hN
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hEv] with T hT1 hT j
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hmem := memLp_sqrt_two_mul_of_memLp (by linarith : 0 < m / 4)
    (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (hT j).1
  rw [show 2 * (m / 4) = m / 2 by ring] at hmem
  refine ⟨hmem.1, hmem.2.trans ((Real.sqrt_le_sqrt (hT j).2).trans_eq ?_)⟩
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((T : ℝ) ^ γN), ← Real.rpow_mul hT_pos.le, mul_one_div]

private lemma measurable_eLpNorm_bootResidual {E : Type*} [MeasurableSpace E]
    {g : ℤ → (ℕ → E) → ℝ} (hg : ∀ t, Measurable (g t)) {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    (k : ℝ) (T l : ℕ) (s_i : Finset ℕ) (hs_subT : s_i ⊆ Icc 1 T) (sc q : ℝ) :
    Measurable (fun ω : ℤ → E ↦ (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ sc * ∑ i ∈ s_i,
      if hi : i - 1 < T then
        secondOrderResidual (fun t ↦ causalProcess (g t) t ω) T l i * ε ⟨i - 1, hi⟩
      else 0) (ENNReal.ofReal q) (bootstrapMultiplierMeasure K k T)).toReal) := by
  let w (ω : ℤ → E) (r : Fin T) : ℝ :=
    if r.1 + 1 ∈ s_i then sc * secondOrderResidual (fun t ↦ causalProcess (g t) t ω) T l (r.1 + 1)
    else 0
  have heq : (fun ω : ℤ → E ↦ (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ sc * ∑ i ∈ s_i,
      if hi : i - 1 < T then
        secondOrderResidual (fun t ↦ causalProcess (g t) t ω) T l i * ε ⟨i - 1, hi⟩
      else 0) (ENNReal.ofReal q) (bootstrapMultiplierMeasure K k T)).toReal) =
      fun ω ↦ (eLpNorm id (ENNReal.ofReal q) (gaussianReal 0 1)).toReal * Real.sqrt
        (∑ r₁ : Fin T, ∑ r₂ : Fin T, K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k) * w ω r₁ * w ω r₂) :=
    funext fun ω ↦ by
      rw [show (fun ε : EuclideanSpace ℝ (Fin T) ↦ sc * ∑ i ∈ s_i, if hi : i - 1 < T then
          secondOrderResidual (fun t ↦ causalProcess (g t) t ω) T l i * ε ⟨i - 1, hi⟩ else 0) =
          fun ε ↦ ∑ r : Fin T, w ω r * ε r from
        funext fun ε ↦ bootResidualLin_eq_sum_fin hs_subT _ sc ε,
        eLpNorm_linear_bootstrapMultiplierMeasure_eq hK k T (w ω) q]
  rw [heq]; refine measurable_const.mul (measurable_sum _ fun r₁ _ ↦
    measurable_sum _ fun r₂ _ ↦ ?_).sqrt
  have hmw (r : Fin T) : Measurable (fun ω ↦ w ω r) := by
    dsimp only [w]; split_ifs
    · refine measurable_const.mul ?_; simp only [secondOrderResidual_apply]
      exact (((measurable_causalProcess (hg ((r.1 + 1 : ℕ) : ℤ)) _).mul
        (measurable_causalProcess (hg (((r.1 + 1 : ℕ) : ℤ) - (l : ℤ))) _)).sub
        (measurable_sampleAutocovLag_of (fun t ↦ measurable_causalProcess (hg t) t) T l))
    · exact measurable_const
  exact (measurable_const.mul (hmw r₁)).mul (hmw r₂)

/-- Uniform $O_p$ bound on the maximal conditional $L^{m/4}(\mathbf{P}^*)$ norms of linear
second-order residual sums (`\eqref{eq.half_Cov}`, `\eqref{eq.epsilonNorm}`). -/
theorem isBigOProb_sup'_eLpNorm_bootResidualSum {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX βX αp γN : ℝ} (hm : 8 ≤ m)
    (hαX : 2 < αX) (hβX : 0 ≤ βX) (h2αβ : 2 * αX * βX ≤ 1)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (N : ℕ → ℕ) (hN : ∃ CN ≥ 0, ∀ᶠ T in atTop, (N T : ℝ) ≤ CN * (T : ℝ) ^ γN)
    (b : ∀ T, Finset (Fin (d T + 1))) (hb_ne : ∀ T, (b T).Nonempty)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((b T).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (lag : ∀ T, Fin (d T + 1) → Fin (d T + 1))
    (s_i : ∀ T, Fin (d T + 1) → Finset ℕ) (hs_subN : ∀ T j, s_i T j ⊆ Icc 1 (N T))
    (hs_subT : ∀ T j, s_i T j ⊆ Icc 1 T) (T_scale : ℕ → ℝ) (hT_scale : ∀ T, 0 ≤ T_scale T) :
    (∀ T, Measurable (fun ω : ℤ → E ↦ (b T).sup' (hb_ne T) fun j ↦
      (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ T_scale T * ∑ i ∈ s_i T j,
        if hi : i - 1 < T then
          secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i * ε ⟨i - 1, hi⟩
        else 0) (ENNReal.ofReal (m / 4)) (bootstrapMultiplierMeasure K (k T) T)).toReal)) ∧
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ (b T).sup' (hb_ne T) fun j ↦
        (eLpNorm (fun ε : EuclideanSpace ℝ (Fin T) ↦ T_scale T * ∑ i ∈ s_i T j,
          if hi : i - 1 < T then
            secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i *
              ε ⟨i - 1, hi⟩
          else 0) (ENNReal.ofReal (m / 4)) (bootstrapMultiplierMeasure K (k T) T)).toReal)
      (fun T ↦ T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2 + 2 * αp / m)) := by
  let lin : ∀ T, Fin (d T + 1) → (ℤ → E) → EuclideanSpace ℝ (Fin T) → ℝ := fun T j ω ε ↦
    T_scale T * ∑ i ∈ s_i T j, if hi : i - 1 < T then
      secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i * ε ⟨i - 1, hi⟩
    else 0
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  have hmeas_j (T : ℕ) (j : Fin (d T + 1)) : Measurable (fun ω : ℤ → E ↦
      (eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4))
        (bootstrapMultiplierMeasure K (k T) T)).toReal) :=
    measurable_eLpNorm_bootResidual (fun t ↦ hg_meas T t ()) hK (k T) T (lag T j).1 (s_i T j)
      (hs_subT T j) (T_scale T) (m / 4)
  refine ⟨fun T ↦ measurable_sup'_of (hb_ne T) fun j _ ↦ hmeas_j T j, ?_⟩
  obtain ⟨Cq, hCq, hq_le⟩ := eLpNorm_linear_bootstrapMultiplierMeasure_le (q := m / 4) (by linarith)
  obtain ⟨Csq, hCsq, hsq_ev⟩ :=
    eLpNorm_sqrt_sum_sq_secondOrderResidual_le hm hαX hβX h2αβ hX hstat d hd N hN
  obtain ⟨Cs, _, hCs_ev⟩ := hcard
  set C_K : ℝ := 2 * (1 + ∫ x in Set.Ioi (0 : ℝ), K x)
  have hCK_nn : 0 ≤ C_K := mul_nonneg zero_le_two
    (add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hK.nonneg _))
  set M : ℝ := Cq * Real.sqrt C_K * Csq
  have hLp : ∀ᶠ T in atTop, ∀ j ∈ b T,
      eLpNorm (fun ω ↦ (eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4))
          (bootstrapMultiplierMeasure K (k T) T)).toReal)
        (ENNReal.ofReal (m / 2)) (Measure.infinitePi (μ T)) ≤
      ENNReal.ofReal (M * |T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2)|) := by
    filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1, hsq_ev] with
      T hT1 hk1 hsqT j _
    set P := Measure.infinitePi (μ T)
    have hTs_nn := hT_scale T; have hk_pos : 0 < k T := by linarith
    let w (ω : ℤ → E) (r : Fin T) : ℝ := if r.1 + 1 ∈ s_i T j then
      T_scale T * secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 (r.1 + 1)
      else 0
    let R : (ℤ → E) → ℝ := fun ω ↦ (Cq * Real.sqrt (C_K * k T) * T_scale T) * Real.sqrt
      (∑ i ∈ Icc 1 (N T),
        (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i) ^ 2)
    have hpt_le (ω : ℤ → E) : ‖(eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4))
        (bootstrapMultiplierMeasure K (k T) T)).toReal‖ ≤ ‖R ω‖ := by
      have hw_sq : ∑ r : Fin T, (w ω r) ^ 2 ≤ (T_scale T) ^ 2 * ∑ i ∈ Icc 1 (N T),
          (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i) ^ 2 := by
        let a (i : ℕ) : ℝ :=
          (T_scale T * secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i) ^ 2
        have h1 : ∑ r : Fin T, (w ω r) ^ 2 = ∑ i ∈ s_i T j, a i := by
          rw [sum_congr rfl fun r _ ↦ show (w ω r) ^ 2 =
              (if r.1 + 1 ∈ s_i T j then a (r.1 + 1) else 0) * (1 : ℝ) by
              dsimp only [w, a]; split_ifs <;> ring,
            sum_fin_filter_Icc_eq (hs_subT T j) a (fun _ ↦ 1)]
          exact sum_congr rfl fun i hi ↦ by
            have ⟨_, hiT⟩ := mem_Icc.mp (hs_subT T j hi); simp [show i - 1 < T by omega]
        rw [h1]; simp_rw [a, mul_pow, ← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (hs_subN T j) fun _ _ _ ↦ sq_nonneg _) (sq_nonneg _)
      have hlin_eq : lin T j ω = fun ε ↦ ∑ r : Fin T, w ω r * ε r :=
        funext fun ε ↦ bootResidualLin_eq_sum_fin (hs_subT T j) _ (T_scale T) ε
      have hbd := (hlin_eq ▸ hq_le hK hk_pos T (w ω)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (two_mul_tsum_kernel_le hK hk1)) hCq.le)
        ((Real.sqrt_le_sqrt hw_sq).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hTs_nn]))
        (Real.sqrt_nonneg _) (by positivity))
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
      exact hbd.trans_eq (by ring)
    have hR_mem : MemLp R (ENNReal.ofReal (m / 2)) P :=
      (hsqT (lag T j)).1.const_mul (Cq * Real.sqrt (C_K * k T) * T_scale T)
    have heLp : eLpNorm (fun ω ↦ (eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4))
          (bootstrapMultiplierMeasure K (k T) T)).toReal) (ENNReal.ofReal (m / 2)) P ≤
        eLpNorm R (ENNReal.ofReal (m / 2)) P :=
      eLpNorm_mono_ae (hmeas_j T j).aestronglyMeasurable (Eventually.of_forall hpt_le)
    have hR_le : (eLpNorm R (ENNReal.ofReal (m / 2)) P).toReal ≤
        M * |T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2)| := by
      rw [show R = (Cq * Real.sqrt (C_K * k T) * T_scale T) • fun ω ↦ Real.sqrt
          (∑ i ∈ Icc 1 (N T), (secondOrderResidual (fun t ↦ causalProcess (g T t) t ω)
            T (lag T j).1 i) ^ 2) from funext fun _ ↦ rfl,
        eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hsqT (lag T j)).2 (by positivity)).trans_eq ?_
      rw [abs_of_nonneg (by positivity), Real.sqrt_mul hCK_nn]; ring
    rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt heLp hR_mem.eLpNorm_lt_top).ne]
    exact ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono hR_mem.eLpNorm_ne_top heLp).trans hR_le)
  have hsup := isBigOProb_sup'_of_eLpNorm_le hb_ne
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < m / 2)) ENNReal.ofReal_ne_top
    (by positivity) hLp
  have hsup' := isBigOProb_of_le_eventually hsup (Eventually.of_forall fun _ ↦ Eventually.of_forall
    fun _ ↦ by simp_rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact le_rfl)
  let Cs' : ℝ := max Cs 1
  refine isBigOProb_of_rate_const_mul hsup' (Real.rpow_pos_of_pos (by positivity : 0 < Cs') (2 / m))
    ?_
  filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1, hCs_ev] with T hT1 hk1 hCsT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hTs_nn := hT_scale T; have hk_pos : 0 < k T := by linarith
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ m / 2),
    show 1 / (m / 2) = 2 / m by field_simp [show m ≠ 0 by linarith],
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (hCsT.trans (mul_le_mul_of_nonneg_right (le_max_left Cs 1) (by positivity)))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT_pos.le,
    show αp * (2 / m) = 2 * αp / m by ring]
  calc Cs' ^ (2 / m) * (T : ℝ) ^ (2 * αp / m) * (T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2))
      = Cs' ^ (2 / m) * (T_scale T * Real.sqrt (k T) *
          ((T : ℝ) ^ (γN / 2) * (T : ℝ) ^ (2 * αp / m))) := by ring
    _ = _ := by rw [← Real.rpow_add hT_pos]

/-- Conditional-Markov tail helper on good `P_T`-events (`1 - η ≤ P_T(E_good)`): bounds the
conditional `bootstrapMultiplierMeasure` tail probability at rate
`T_scale T * √(k T) * T^(γN / 2 + 6 αp / m)`. -/
theorem exists_goodEvent_bootResidualSum_tail_le {E : Type*} [MeasurableSpace E]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m αX βX αp γN : ℝ} (hm : 8 ≤ m)
    (hαX : 2 < αX) (hβX : 0 ≤ βX) (h2αβ : 2 * αX * βX ≤ 1)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (N : ℕ → ℕ) (hN : ∃ CN ≥ 0, ∀ᶠ T in atTop, (N T : ℝ) ≤ CN * (T : ℝ) ^ γN)
    (b : ∀ T, Finset (Fin (d T + 1))) (hb_ne : ∀ T, (b T).Nonempty)
    (hcard : ∃ Cs ≥ 0, ∀ᶠ T in atTop, ((b T).card : ℝ) ≤ Cs * (T : ℝ) ^ αp)
    (lag : ∀ T, Fin (d T + 1) → Fin (d T + 1))
    (s_i : ∀ T, Fin (d T + 1) → Finset ℕ) (hs_subN : ∀ T j, s_i T j ⊆ Icc 1 (N T))
    (hs_subT : ∀ T j, s_i T j ⊆ Icc 1 T) (T_scale : ℕ → ℝ) (hT_scale : ∀ T, 0 ≤ T_scale T)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ A > 0, ∃ E_good : ℕ → Set (ℤ → E),
      (∀ T, MeasurableSet (E_good T)) ∧
      (∀ᶠ T in atTop, 1 - η ≤ (Measure.infinitePi (μ T)).real (E_good T)) ∧
      (∀ᶠ T in atTop, ∀ ω ∈ E_good T,
        (bootstrapMultiplierMeasure K (k T) T).real
          {ε' : EuclideanSpace ℝ (Fin T) |
            A * (T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2 + 6 * αp / m)) <
              (b T).sup' (hb_ne T) fun j ↦
                |T_scale T * ∑ i ∈ s_i T j,
                  if hi : i - 1 < T then
                    secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i *
                      ε' ⟨i - 1, hi⟩
                  else 0|} ≤ ε) := by
  let lin : ∀ T, Fin (d T + 1) → (ℤ → E) → EuclideanSpace ℝ (Fin T) → ℝ := fun T j ω ε' ↦
    T_scale T * ∑ i ∈ s_i T j, if hi : i - 1 < T then
      secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 i * ε' ⟨i - 1, hi⟩
    else 0
  have hB := isBigOProb_sup'_eLpNorm_bootResidualSum hK hk hm hαX hβX h2αβ hX hstat d hd N hN
    b hb_ne hcard lag s_i hs_subN hs_subT T_scale hT_scale
  obtain ⟨Cs, _, hCs_ev⟩ := hcard
  let Cs' : ℝ := max Cs 1; have hCs'_pos : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right Cs 1)
  obtain ⟨CB, hCB, hBEv⟩ := (isBigOProb_iff_measureReal
    (P := fun T ↦ Measure.infinitePi (μ T))
    (Eventually.of_forall fun T ↦ (hB.1 T).aemeasurable)).mp hB.2 η hη
  let r_B : ℕ → ℝ := fun T ↦ T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2 + 2 * αp / m)
  let B : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ (b T).sup' (hb_ne T) fun j ↦
    (eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4)) (bootstrapMultiplierMeasure K (k T) T)).toReal
  let A : ℝ := CB * (Cs' / ε) ^ (4 / m) + 1; have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, fun T ↦ {ω | |B T ω| ≤ CB * |r_B T|},
    fun T ↦ (hB.1 T).norm measurableSet_Iic, hBEv, ?_⟩
  have hq0 : ENNReal.ofReal (m / 4) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hq_pos : 0 < m / 4 := by linarith
  filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 1, hCs_ev] with
    T hT1 hk1 hCsT ω hω
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hk_pos : 0 < k T := by linarith
  by_cases hTs : T_scale T = 0
  · have hemp : {ε' : EuclideanSpace ℝ (Fin T) |
        A * (T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2 + 6 * αp / m)) <
          (b T).sup' (hb_ne T) fun j ↦ |lin T j ω ε'|} = ∅ := by ext ε'; simp [lin, hTs]
    change (bootstrapMultiplierMeasure K (k T) T).real {ε' | _ < _} ≤ ε
    rw [hemp]; simp [hε.le]
  have hTs_pos : 0 < T_scale T := lt_of_le_of_ne (hT_scale T) (Ne.symm hTs)
  have hrB_pos : 0 < r_B T := by dsimp only [r_B]; positivity
  let δ : ℝ := A * (T_scale T * Real.sqrt (k T) * (T : ℝ) ^ (γN / 2 + 6 * αp / m))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set Q := bootstrapMultiplierMeasure K (k T) T
  have hsub : {ε' : EuclideanSpace ℝ (Fin T) | δ < (b T).sup' (hb_ne T) fun j ↦ |lin T j ω ε'|} ⊆
      ⋃ j ∈ b T, {ε' : EuclideanSpace ℝ (Fin T) | δ < |lin T j ω ε'|} := fun ε' hε' ↦ by
    obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_eq_sup' (hb_ne T) fun j ↦ |lin T j ω ε'|
    exact Set.mem_biUnion hj₀ (show δ < |lin T j₀ ω ε'| by rw [← hmax]; exact hε')
  have hterm (j : Fin (d T + 1)) (hj : j ∈ b T) :
      Q.real {ε' | δ < |lin T j ω ε'|} ≤ (CB / A) ^ (m / 4) * (T : ℝ) ^ (-αp) := by
    have hnorm_le : (eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4)) Q).toReal ≤ CB * r_B T := by
      have hB_nn : 0 ≤ B T ω := sup'_nonneg_of (hb_ne T) fun _ _ ↦ ENNReal.toReal_nonneg
      rw [abs_of_nonneg hB_nn, abs_of_pos hrB_pos] at hω
      exact (le_sup' (f := fun j' ↦ (eLpNorm (lin T j' ω)
        (ENNReal.ofReal (m / 4)) Q).toReal) hj).trans hω
    have hmarkov : Q {ε' | δ < |lin T j ω ε'|} ≤ (ENNReal.ofReal δ)⁻¹ ^ (m / 4) *
        eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4)) Q ^ (m / 4) := by
      have h1 := meas_ge_le_mul_pow_eLpNorm_eNorm Q hq0 ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr hδ_pos).ne' (fun h ↦ (ENNReal.ofReal_ne_top h).elim)
        (f := lin T j ω)
      rw [ENNReal.toReal_ofReal hq_pos.le] at h1
      exact (measure_mono fun ε' hε' ↦ by
        simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hε')).trans h1
    have hmem_f : eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4)) Q < ⊤ := by
      let w : Fin T → ℝ := fun r ↦ if r.1 + 1 ∈ s_i T j then T_scale T *
        secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T (lag T j).1 (r.1 + 1) else 0
      let L : StrongDual ℝ (EuclideanSpace ℝ (Fin T)) := innerSL ℝ (WithLp.toLp 2 w)
      have hfeq : lin T j ω = L := funext fun ε' ↦ by
        rw [show lin T j ω ε' = ∑ r : Fin T, w r * ε' r from
          bootResidualLin_eq_sum_fin (hs_subT T j) _ (T_scale T) ε']
        simp [L, w, PiLp.inner_apply, mul_comm]
      exact hfeq ▸ (IsGaussian.memLp_dual Q L (ENNReal.ofReal (m / 4))
        ENNReal.ofReal_ne_top).eLpNorm_lt_top
    have hpow_le : eLpNorm (lin T j ω) (ENNReal.ofReal (m / 4)) Q ^ (m / 4) ≤
        ENNReal.ofReal ((CB * r_B T) ^ (m / 4)) := by
      rw [← ENNReal.ofReal_toReal hmem_f.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg hnorm_le hq_pos.le)
    have hstep : Q {ε' | δ < |lin T j ω ε'|} ≤
        ENNReal.ofReal ((CB / A) ^ (m / 4) * (T : ℝ) ^ (-αp)) := by
      refine hmarkov.trans ((mul_le_mul_right hpow_le _).trans ?_)
      rw [← ENNReal.ofReal_inv_of_pos hδ_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hδ_pos),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hδ_pos.le) _),
        ← Real.mul_rpow (inv_nonneg.mpr hδ_pos.le) (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hdiv : δ⁻¹ * (CB * r_B T) = (CB / A) * (T : ℝ) ^ (-(4 * αp / m)) := by
        dsimp only [δ, r_B]
        rw [show (T : ℝ) ^ (γN / 2 + 6 * αp / m) =
            (T : ℝ) ^ (γN / 2 + 2 * αp / m) * (T : ℝ) ^ (4 * αp / m) by
            rw [← Real.rpow_add hT_pos]; congr 1; ring,
          Real.rpow_neg hT_pos.le]; field_simp [hA_pos.ne', hTs_pos.ne', hk_pos.ne']
      rw [hdiv, Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
        ← Real.rpow_mul hT_pos.le,
        show -(4 * αp / m) * (m / 4) = -αp by field_simp [show m ≠ 0 by linarith]]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ((measureReal_mono (μ := Q) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (b T) _)).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hCB_le : CB ≤ (ε / Cs') ^ (4 / m) * A := by
    have h2 := mul_le_mul_of_nonneg_right (show CB * (Cs' / ε) ^ (4 / m) ≤ A by
        dsimp only [A]; linarith) (Real.rpow_nonneg (div_nonneg hε.le hCs'_pos.le) (4 / m))
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hε.ne',
      div_self hCs'_pos.ne', Real.one_rpow, mul_one] at h2; linarith
  have hdiv_le : (CB / A) ^ (m / 4) ≤ ε / Cs' := by
    refine (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hA_pos).mpr hCB_le)
      hq_pos.le).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), show (4 / m) * (m / 4) = 1 by
      field_simp [show m ≠ 0 by linarith], Real.rpow_one]
  calc ((b T).card : ℝ) * ((CB / A) ^ (m / 4) * (T : ℝ) ^ (-αp))
      ≤ (Cs' * (T : ℝ) ^ αp) * ((CB / A) ^ (m / 4) * (T : ℝ) ^ (-αp)) :=
        mul_le_mul_of_nonneg_right (hCsT.trans (mul_le_mul_of_nonneg_right (le_max_left Cs 1)
          (by positivity))) (by positivity)
    _ = Cs' * (CB / A) ^ (m / 4) * ((T : ℝ) ^ αp * (T : ℝ) ^ (-αp)) := by ring
    _ = Cs' * (CB / A) ^ (m / 4) := by
        rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ Cs' * (ε / Cs') := mul_le_mul_of_nonneg_left hdiv_le hCs'_pos.le
    _ = ε := mul_div_cancel₀ ε hCs'_pos.ne'

/-! ### Section 2: Theorem 4(i) — Simultaneous Autocovariance Bootstrap Approximation -/

/-- **Theorem 4(i)** (`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_sigma}`): uniform conditional
Kolmogorov approximation rate for `bootAutocovRoot` over nonempty lag sets `ℋ T ⊆ {0, ..., d T}`.
-/
theorem bootAutocovRoot_kolmogorov_isBigOProb
    {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {m αX βX αs αl c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_ne : ∀ T, (ℋ T).Nonempty) (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℋ T,
      c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (1 : ℤ) (T : ℤ),
        autocovCenteredLag (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
        2 (Measure.infinitePi (μ T))).toReal)
    (hv_lim : Tendsto (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
        |(bootstrapMultiplierMeasure K (k T) T).real
            {ε | bootAutocovRoot (fun i ↦ causalProcess (g T i) i ω) T (ℋ T) (hℋ_ne T) ε ≤ x} -
          (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
            (fun i (j : ↥(ℋ T)) ↦ autocovCenteredLag (fun r ↦ causalProcess (g T r) r)
              (Measure.infinitePi (μ T)) i j.1) T)).real
            {y : EuclideanSpace ℝ ↥(ℋ T) | (univ : Finset ↥(ℋ T)).sup'
              ⟨⟨(hℋ_ne T).choose, (hℋ_ne T).choose_spec⟩, mem_univ _⟩
              (fun j ↦ |y j|) ≤ x}|))
      (fun T ↦ (kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) ^ ((1 : ℝ) / 6) +
        (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)) ^ ((1 : ℝ) / 6)) := by
  have hβX : 0 ≤ βX := nonneg_exponent_of_pos_nat_bound hd_pos hd
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cd, hCd, hd_ev⟩ := hd
  let _ (T : ℕ) : Nonempty ↥(ℋ T) := ⟨⟨(hℋ_ne T).choose, (hℋ_ne T).choose_spec⟩⟩
  let gZ : ∀ T, ℤ → Fin (d T + 1) → (ℕ → E) → ℝ := fun T i r ↦
    quadraticCombFunctional (g T) (μ T) (d T) (autocovSingleWeight (d T) r.1) i
  have hmrd_Z := isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (d T + 1)) hm hαX
    hβX hX d ⟨Cd, hCd, hd_ev⟩ (fun T r ↦ autocovSingleWeight (d T) r.1) ⟨1, zero_le_one,
      Eventually.of_forall fun T r ↦
        (sum_sq_autocovSingleWeight_le_one (d T) r.1).trans_eq (one_pow 2).symm⟩
  obtain ⟨hS₁_psd, hdiag_lo, hdiag_hi, hcard⟩ := normalizedSumCovMatrix_mrd_props hm hβX hmrd_Z ℋ
    hℋ_ne hℋ_le ⟨Cd, hCd, hd_ev⟩ (fun T i j ω ↦ autocovCenteredLag
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
    (fun T i j ω ↦ (causalProcess_autocovSingleWeight_eq_autocovCenteredLag (hℋ_le T j.1 j.2)
      (hstat T) (hmean_all T 0 ()) i ω).symm) hvar
  let S₁ : ∀ T, Matrix ↥(ℋ T) ↥(ℋ T) ℝ := fun T ↦ normalizedSumCovMatrix
    (Measure.infinitePi (μ T)) (fun i (j : ↥(ℋ T)) ↦ autocovCenteredLag
      (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j.1) T
  let S₂ : ∀ T, (ℤ → E) → Matrix ↥(ℋ T) ↥(ℋ T) ℝ := fun T ω ↦
    Matrix.of fun j₁ j₂ : ↥(ℋ T) ↦ (T : ℝ)⁻¹ *
      ∑ i₁ ∈ Icc (j₁.1 + 1) T, ∑ i₂ ∈ Icc (j₂.1 + 1) T,
        secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₁.1 i₁ *
          secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₂.1 i₂ *
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T)
  have hS₂_psd : ∀ᶠ T in atTop, ∀ ω, (S₂ T ω).PosSemidef := Eventually.of_forall fun T ω ↦ by
    let W (j : ↥(ℋ T)) (r : Fin T) : ℝ := if j.1 ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ *
      secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j.1 (r.1 + 1) else 0
    have heq : S₂ T ω = Matrix.of fun j₁ j₂ : ↥(ℋ T) ↦ ∑ r₁ : Fin T, ∑ r₂ : Fin T,
        W j₁ r₁ * W j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k T) := by
      ext j₁ j₂; simp only [S₂, Matrix.of_apply]
      rw [show (∑ i₁ ∈ Icc (j₁.1 + 1) T, ∑ i₂ ∈ Icc (j₂.1 + 1) T,
          secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₁.1 i₁ *
          secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₂.1 i₂ *
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T)) =
        ∑ i₁ ∈ Icc (j₁.1 + 1) T, ∑ i₂ ∈ Icc (j₂.1 + 1) T,
          K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) *
          secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₁.1 i₁ *
          secondOrderResidual (fun r ↦ causalProcess (g T r) r ω) T j₂.1 i₂ from
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
      simpa only [W, Nat.cast_add, Nat.cast_one] using (sum_fin_kernel_eq_Icc T j₁.1 j₂.1 K (k T)
        (fun i ↦ secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j₁.1 i)
        (fun i ↦ secondOrderResidual (fun t ↦ causalProcess (g T t) t ω) T j₂.1 i)).symm
    rw [heq]; exact posSemidef_linear_bootstrapCovMatrix hK (k T) T W
  have hΔ : IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ univ.sup' univ_nonempty fun q : ↥(ℋ T) × ↥(ℋ T) ↦
        |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|)
      (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (αX * βX) +
        k T * (T : ℝ) ^ (8 * βX / m + αX * βX - 1 / 2)) := by
    refine isBigOProb_of_le_eventually (consistentVariance_autocov hK hk hm hαX hX hstat d hd_pos
      ⟨Cd, hCd, hd_ev⟩ ℋ hℋ_ne hℋ_le hexp) (Eventually.of_forall fun T ↦ Eventually.of_forall
      fun ω ↦ ?_)
    rw [abs_of_nonneg (sup'_nonneg_of univ_nonempty fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (sup'_nonneg_of ((hℋ_ne T).product (hℋ_ne T)) fun _ _ ↦ abs_nonneg _)]
    refine sup'_le univ_nonempty _ fun q _ ↦ ?_
    have heq1 : S₂ T ω q.1 q.2 = sampleAutocovVarEst K (k T)
        (fun i ↦ causalProcess (g T i) i ω) T q.1.1 q.2.1 := by
      simp only [S₂, sampleAutocovVarEst_apply, Matrix.of_apply, secondOrderResidual_apply]
      congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have heq2 : S₁ T q.1 q.2 = normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i (j : ℕ) ω' ↦ causalProcess (g T i) i ω' *
            causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω' -
          autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (j : ℤ))
        T q.1.1 q.2.1 := by simp only [S₁, normalizedSumCovMatrix_apply, autocovCenteredLag_apply]
    rw [heq1, heq2]
    exact le_sup' (s := ℋ T ×ˢ ℋ T) (f := fun p : ℕ × ℕ ↦ |sampleAutocovVarEst K (k T)
      (fun i ↦ causalProcess (g T i) i ω) T p.1 p.2 - normalizedSumCovMatrix
        (Measure.infinitePi (μ T)) (fun i (j : ℕ) ω' ↦ causalProcess (g T i) i ω' *
          causalProcess (g T (i - (j : ℤ))) (i - (j : ℤ)) ω' - autocovariance
            (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (j : ℤ)) T p.1 p.2|)
      (mem_product.mpr ⟨q.1.2, q.2.2⟩ : (q.1.1, q.2.1) ∈ ℋ T ×ˢ ℋ T)
  let ξ : ∀ T, (ℤ → E) → EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ ↥(ℋ T) := fun T ω ε ↦
    WithLp.toLp 2 (fun j : ↥(ℋ T) ↦ Real.sqrt (T : ℝ) *
      (bootSampleAutocovLag (fun r ↦ causalProcess (g T r) r ω) T ε j.1 -
        sampleAutocovLag (fun r ↦ causalProcess (g T r) r ω) T j.1))
  refine isBigOProb_of_le_eventually (isBigOProb_bootMaxComp_covRate (S₁ := S₁) (S₂ := S₂)
    (ξ := ξ) hc (by linarith) hβX hβX (fun h ↦ mul_pos (by linarith) h) hS₁_psd hdiag_lo
    hdiag_hi hcard hS₂_psd
    (Eventually.of_forall fun T ω ↦ hasLaw_sqrt_bootSampleAutocovLag_sub _ T (ℋ T) hK (k T))
    (hk.eventually_ge_atTop 2 |>.mono fun _ _ ↦ (kernelBiasRate_pos (by linarith)).le)
    (hk.eventually_ge_atTop 2 |>.mono fun _ _ ↦ by linarith) hΔ hv_lim hk_lim)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦
      le_of_eq (congrArg abs (congrArg sSup ?_)))
  have hroot (ε' : EuclideanSpace ℝ (Fin T)) :
      univ.sup' univ_nonempty (fun j : ↥(ℋ T) ↦ |ξ T ω ε' j|) =
        bootAutocovRoot (fun i ↦ causalProcess (g T i) i ω) T (ℋ T) (hℋ_ne T) ε' := by
    rw [bootAutocovRoot_apply]
    exact (mul_sup'_abs_eq_univ (hℋ_ne T) (Real.sqrt_nonneg _)
      (fun j ↦ bootSampleAutocovLag (fun r ↦ causalProcess (g T r) r ω) T ε' j -
        sampleAutocovLag (fun r ↦ causalProcess (g T r) r ω) T j)).symm
  exact congrArg Set.range (funext fun x ↦ by dsimp only [S₁]; simp_rw [hroot])

/-- **`HasLaw` companion to Theorem 4(i)** (`\eqref{eq.Boot_delta_sigma}`). -/
theorem bootAutocovRoot_kolmogorov_isBigOProb_hasLaw
    {E : Type*} [MeasurableSpace E] {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)]
    {P' : ∀ T, Measure (Ω' T)} {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {m αX βX αs αl c : ℝ} (hm : 8 ≤ m) (hαX : 2 < αX) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m αX)
    (hstat : ∀ T, IsWeaklyStationary (fun i ↦ causalProcess (g T i) i)
      (Measure.infinitePi (μ T)))
    (d : ℕ → ℕ) (hd_pos : ∀ᶠ T in atTop, 1 ≤ d T)
    (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ βX)
    (ℋ : ℕ → Finset ℕ) (hℋ_ne : ∀ T, (ℋ T).Nonempty) (hℋ_le : ∀ T, ∀ j ∈ ℋ T, j ≤ d T)
    (hexp : GaussianApproxExponentCond m αX βX βX αs αl)
    (hvar : ∀ᶠ T in atTop, ∀ j ∈ ℋ T,
      c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (1 : ℤ) (T : ℤ),
        autocovCenteredLag (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j ω)
        2 (Measure.infinitePi (μ T))).toReal)
    (Y : ∀ T, Ω' T → EuclideanSpace ℝ ↥(ℋ T))
    (hY : ∀ T, HasLaw (Y T) (multivariateGaussian 0 (normalizedSumCovMatrix
      (Measure.infinitePi (μ T)) (fun i (j : ↥(ℋ T)) ↦ autocovCenteredLag
        (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) i j.1) T)) (P' T))
    (hv_lim : Tendsto (fun T ↦ kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) atTop (𝓝 0))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2))
      atTop (𝓝 0)) :
    IsBigOProb (fun T ↦ Measure.infinitePi (μ T))
      (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
        |(bootstrapMultiplierMeasure K (k T) T).real
            {ε | bootAutocovRoot (fun i ↦ causalProcess (g T i) i ω) T (ℋ T) (hℋ_ne T) ε ≤ x} -
          (P' T).real {y | (univ : Finset ↥(ℋ T)).sup'
            ⟨⟨(hℋ_ne T).choose, (hℋ_ne T).choose_spec⟩, mem_univ _⟩
            (fun j ↦ |Y T y j|) ≤ x}|))
      (fun T ↦ (kernelBiasRate αX (k T) * (T : ℝ) ^ (7 * αX * βX)) ^ ((1 : ℝ) / 6) +
        (k T * (T : ℝ) ^ (8 * βX / m + 7 * αX * βX - 1 / 2)) ^ ((1 : ℝ) / 6)) := by
  refine isBigOProb_of_le_eventually (bootAutocovRoot_kolmogorov_isBigOProb hK hk hm hαX hc hX
    hstat d hd_pos hd ℋ hℋ_ne hℋ_le hexp hvar hv_lim hk_lim)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ le_of_eq (congrArg abs ?_))
  let _ : Nonempty ↥(ℋ T) := ⟨⟨(hℋ_ne T).choose, (hℋ_ne T).choose_spec⟩⟩
  exact sSup_kolmogorov_hasLaw_congr (hY T)


end Papers.arxiv_2110_14067
