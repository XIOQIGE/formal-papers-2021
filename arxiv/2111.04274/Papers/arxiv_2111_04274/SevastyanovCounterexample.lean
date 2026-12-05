module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04274.SevastyanovAndExamples
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bellman–Harris Finite Generation Length and Sevastyanov Infinite-Mean Counterexample

Formalizes:
1. Lifespan integrability $\mathrm{E}(L) < \infty$ under $t^2 \mathrm{P}(L > t) \to d$ and the
   resulting finiteness $a = \mathrm{E}(L) < \infty$ for critical Bellman–Harris processes.
2. Sagitov's explicit critical Sevastyanov life law with $d = 0$ and $a = \infty$ (indexed from
   $t \ge 3$ where $\ln \ln t > 0$), proving that criticality and $t^2 \mathrm{P}(L > t) \to d$
   do not imply $a < \infty$ for general Sevastyanov or GWO processes.
3. Verification that `heavyTailCriticalGWOLaw` satisfies $a = 1$ with $\mathrm{P}(L > 1) > 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Lifespan Integrability and Bellman–Harris Finite Generation Length -/

private theorem tsum_ofReal_eq_ofReal_tsum {g : ℕ → ℝ} (hg0 : ∀ t, 0 ≤ g t)
    (hsum : Summable g) :
    (∑' t : ℕ, ENNReal.ofReal (g t)) = ENNReal.ofReal (∑' t : ℕ, g t) := by
  have h1 : Tendsto (fun m : ℕ ↦ ∑ t ∈ Finset.range m, ENNReal.ofReal (g t))
      atTop (𝓝 (∑' t : ℕ, ENNReal.ofReal (g t))) := ENNReal.tendsto_nat_tsum _
  have h2 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (∑ t ∈ Finset.range m, g t))
      atTop (𝓝 (ENNReal.ofReal (∑' t : ℕ, g t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have heq : (fun m : ℕ ↦ ∑ t ∈ Finset.range m, ENNReal.ofReal (g t)) =
      fun m : ℕ ↦ ENNReal.ofReal (∑ t ∈ Finset.range m, g t) := by
    ext m
    exact (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hg0 t).symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem lintegral_fst_eq_tsum_tail (μ : Measure (ℕ × List ℕ)) :
    (∫⁻ r : ℕ × List ℕ, (r.1 : ℝ≥0∞) ∂μ) = ∑' t : ℕ, μ {r : ℕ × List ℕ | t < r.1} := by
  have hpoint : ∀ r : ℕ × List ℕ,
      (r.1 : ℝ≥0∞) =
        ∑' t : ℕ, {r' : ℕ × List ℕ | t < r'.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) r := by
    intro r
    rw [tsum_eq_sum (s := Finset.range r.1) fun t ht ↦ by
      rw [Finset.mem_range, not_lt] at ht; simp [ht]]
    have hsum : (∑ t ∈ Finset.range r.1,
        {r' : ℕ × List ℕ | t < r'.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) r) =
        ∑ _ ∈ Finset.range r.1, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [Finset.mem_range] at ht; simp [ht]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  simp_rw [hpoint]
  rw [lintegral_tsum fun _ ↦ (measurable_const.indicator MeasurableSet.of_discrete).aemeasurable]
  exact tsum_congr fun _ ↦ lintegral_indicator_one MeasurableSet.of_discrete

/-- Under any probability law $\mu$ on life records $(L, \tau)$ satisfying the lifespan tail
condition $t^2 \mathrm{P}(L > t) \to d$, the founder lifespan $L$ is integrable. -/
theorem integrable_lifespan_of_hasLifespanTailIndex (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] {d : ℝ} (hd : HasLifespanTailIndex μ d) :
    Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ)) μ := by
  rw [hasLifespanTailIndex_iff] at hd
  obtain ⟨hd0, hlim⟩ := hd
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set T₁ : ℕ := max T 1
  set C : ℝ := max ((T₁ : ℝ) ^ 2) (4 * (d + 1))
  have hle : ∀ t : ℕ, μ.real {r : ℕ × List ℕ | t < r.1} ≤ C * (1 / ((t + 1 : ℝ) ^ 2)) := by
    intro t
    by_cases ht : T₁ ≤ t
    · have htT : T ≤ t := le_trans (le_max_left T 1) ht
      have ht1 : 1 ≤ t := le_trans (le_max_right T 1) ht
      have hdist := hT t htT
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have ht2pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
      have hle_d : (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1} ≤ d + 1 := by linarith [hdist.1]
      have htail : μ.real {r : ℕ × List ℕ | t < r.1} ≤ (d + 1) / (t : ℝ) ^ 2 :=
        (le_div_iff₀' ht2pos).mpr hle_d
      have h2t : (t + 1 : ℝ) ≤ 2 * (t : ℝ) := by
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        linarith
      have h4t : (t + 1 : ℝ) ^ 2 ≤ 4 * (t : ℝ) ^ 2 := by nlinarith
      have hd1 : 0 ≤ d + 1 := by linarith
      have hdiv : (d + 1) / (t : ℝ) ^ 2 ≤ (4 * (d + 1)) * (1 / ((t + 1 : ℝ) ^ 2)) := by
        rw [mul_one_div, div_le_div_iff₀ ht2pos (by positivity)]
        nlinarith
      exact le_trans (le_trans htail hdiv)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have htlt : t + 1 ≤ T₁ := by omega
      have h1 : μ.real {r : ℕ × List ℕ | t < r.1} ≤ 1 :=
        le_trans (measureReal_mono (Set.subset_univ _)) probReal_univ.le
      have hsq : (t + 1 : ℝ) ^ 2 ≤ (T₁ : ℝ) ^ 2 := by
        have hleR : (t + 1 : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast htlt
        nlinarith
      have hdiv : (1 : ℝ) ≤ (T₁ : ℝ) ^ 2 * (1 / ((t + 1 : ℝ) ^ 2)) := by
        rw [mul_one_div, one_le_div (by positivity)]; exact hsq
      exact le_trans (le_trans h1 hdiv)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hp : Summable (fun t : ℕ ↦ 1 / ((t + 1 : ℝ) ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hsum_real : Summable (fun t : ℕ ↦ μ.real {r : ℕ × List ℕ | t < r.1}) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle (hp.mul_left C)
  have htsum_eq : (∑' t : ℕ, μ {r : ℕ × List ℕ | t < r.1}) =
      ENNReal.ofReal (∑' t : ℕ, μ.real {r : ℕ × List ℕ | t < r.1}) := by
    have hofReal : (fun t : ℕ ↦ μ {r : ℕ × List ℕ | t < r.1}) =
        fun t : ℕ ↦ ENNReal.ofReal (μ.real {r : ℕ × List ℕ | t < r.1}) := by
      ext t; exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [hofReal]
    exact tsum_ofReal_eq_ofReal_tsum (fun _ ↦ measureReal_nonneg) hsum_real
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [lintegral_fst_eq_tsum_tail, htsum_eq]
  exact ENNReal.ofReal_lt_top

/-- Every critical Bellman–Harris life law satisfying the lifespan tail condition
$t^2 \mathrm{P}(L > t) \to d$ has finite mean generation length $a < \infty$. -/
theorem IsBellmanHarrisLaw.hasFiniteGenerationLength {μ : Measure (ℕ × List ℕ)}
    (hBH : IsBellmanHarrisLaw μ) [IsCriticalGWOLaw μ] {d : ℝ} (hd : HasLifespanTailIndex μ d) :
    HasFiniteGenerationLength μ := by
  rw [isBellmanHarrisLaw_iff] at hBH
  rw [hasFiniteGenerationLength_iff]
  have hind : IndepFun (fun r : ℕ × List ℕ ↦ (r.1 : ℝ))
      (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ :=
    hBH.2.comp (measurable_of_countable _) (measurable_of_countable _)
  have hmul : Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ) * (r.2.length : ℝ)) μ :=
    hind.integrable_mul (integrable_lifespan_of_hasLifespanTailIndex μ hd)
      (integrable_offspring μ)
  refine hmul.congr (hBH.1.ae_sum_eq_length_mul_fst.mono fun r hr ↦ ?_)
  dsimp only
  have hcast : (r.2.sum : ℝ) = ((r.2.length * r.1 : ℕ) : ℝ) := congrArg Nat.cast hr
  rw [hcast, Nat.cast_mul, mul_comm]

/-! ### 2. Sagitov's Critical Sevastyanov Counterexample with $d = 0$ and $a = \infty$ -/

/-- Offspring count $n_t := \lfloor t / \ln t \rfloor$ in Sagitov's critical Sevastyanov
counterexample with infinite mean generation length. -/
def sevastyanovOffspringCount (t : ℕ) : ℕ :=
  Nat.floor ((t : ℝ) / Real.log (t : ℝ))

/-- Definitional unfolding of `sevastyanovOffspringCount`. -/
theorem sevastyanovOffspringCount_def (t : ℕ) :
    sevastyanovOffspringCount t = Nat.floor ((t : ℝ) / Real.log (t : ℝ)) := by rfl

/-- Unnormalized lifespan weight $w(t) := t^{-3} (\ln \ln t)^{-1}$ for $t \ge 3$ (and $0$ for
$t < 3$, where $\ln \ln t$ is non-positive). -/
def sevastyanovBaseWeight (t : ℕ) : ℝ :=
  if 3 ≤ t then ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ else 0

/-- Definitional unfolding of `sevastyanovBaseWeight`. -/
theorem sevastyanovBaseWeight_def (t : ℕ) :
    sevastyanovBaseWeight t =
      if 3 ≤ t then ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ else 0 := by rfl

/-- Normalization constant $p_1 := \bigl(\sum_{t=3}^\infty t^{-3} (\ln \ln t)^{-1}\bigr)^{-1}$
making the founder lifespan distribution sum to $1$. -/
def sevastyanovNormP1 : ℝ :=
  (∑' t : ℕ, sevastyanovBaseWeight t)⁻¹

/-- Definitional unfolding of `sevastyanovNormP1`. -/
theorem sevastyanovNormP1_def :
    sevastyanovNormP1 = (∑' t : ℕ, sevastyanovBaseWeight t)⁻¹ := by rfl

/-- Conditional branching probability
$p_2 := \bigl(\sum_{t=3}^\infty w(t)\bigr) / \bigl(\sum_{t=3}^\infty n_t w(t)\bigr)$
ensuring criticality $\mathrm{E}(N) = 1$. -/
def sevastyanovBranchP2 : ℝ :=
  (∑' t : ℕ, sevastyanovBaseWeight t) /
    (∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t)

/-- Definitional unfolding of `sevastyanovBranchP2`. -/
theorem sevastyanovBranchP2_def :
    sevastyanovBranchP2 =
      (∑' t : ℕ, sevastyanovBaseWeight t) /
        (∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t) := by rfl

/-- Explicit Sevastyanov life law with $\mathrm{P}(L = t) = p_1 w(t)$ for $t \ge 3$ and
$\mathrm{P}(N = 0 \mid L = t) = 1 - p_2$, $\mathrm{P}(N = n_t \mid L = t) = p_2$ with all
births at age $L = t$. -/
def sevastyanovInfiniteGenLaw : Measure (ℕ × List ℕ) :=
  Measure.sum fun t : ℕ ↦
    ENNReal.ofReal ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t) •
        Measure.dirac (t, []) +
      ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t) •
        Measure.dirac (t, List.replicate (sevastyanovOffspringCount t) t)

/-- Definitional unfolding of `sevastyanovInfiniteGenLaw`. -/
theorem sevastyanovInfiniteGenLaw_def :
    sevastyanovInfiniteGenLaw =
      Measure.sum fun t : ℕ ↦
        ENNReal.ofReal
            ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t) •
            Measure.dirac (t, []) +
          ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t) •
            Measure.dirac (t, List.replicate (sevastyanovOffspringCount t) t) := by rfl

private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [← neg_neg (1 / 6 : ℝ), Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h2 6) (by norm_num)

private theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three

private theorem log_three_pos : 0 < Real.log 3 :=
  lt_trans zero_lt_one one_lt_log_three

private theorem log_log_three_pos : 0 < Real.log (Real.log 3) :=
  Real.log_pos one_lt_log_three

private theorem one_lt_log_of_three_le {t : ℕ} (ht : 3 ≤ t) : 1 < Real.log (t : ℝ) :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast ht))

private theorem log_log_pos_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    0 < Real.log (Real.log (t : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le ht)

private theorem two_mul_log_le_self {x : ℝ} (hx : 3 ≤ x) : 2 * Real.log x ≤ x := by
  have hexp : (9 : ℝ) ≤ Real.exp 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h3 : Real.exp 3 = (Real.exp (1 / 2 : ℝ)) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 6)
  have hlog3 : 2 * Real.log 3 ≤ 3 := by
    have h9 : Real.log 9 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp
    have hsq : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hmul : Real.log x = Real.log 3 + Real.log (x / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  have hsub : Real.log (x / 3) ≤ x / 3 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith

private theorem two_le_sevastyanovOffspringCount {t : ℕ} (ht : 3 ≤ t) :
    2 ≤ sevastyanovOffspringCount t := by
  rw [sevastyanovOffspringCount_def, Nat.le_floor_iff (by positivity)]
  have hlog : 0 < Real.log (t : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le ht)
  rw [le_div_iff₀ hlog]
  exact two_mul_log_le_self (by exact_mod_cast ht)

private theorem sevastyanovOffspringCount_le {t : ℕ} (ht : 3 ≤ t) :
    (sevastyanovOffspringCount t : ℝ) ≤ (t : ℝ) / Real.log (t : ℝ) := by
  rw [sevastyanovOffspringCount_def]
  exact Nat.floor_le (by positivity)

private theorem div_two_mul_log_le_sevastyanovOffspringCount {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) / (2 * Real.log (t : ℝ)) ≤ (sevastyanovOffspringCount t : ℝ) := by
  have hn2 : 2 ≤ sevastyanovOffspringCount t := two_le_sevastyanovOffspringCount ht
  have hlt : (t : ℝ) / Real.log (t : ℝ) < (sevastyanovOffspringCount t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hn1 : (1 : ℝ) ≤ (sevastyanovOffspringCount t : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ sevastyanovOffspringCount t)
  have h2n : (t : ℝ) / Real.log (t : ℝ) ≤ 2 * (sevastyanovOffspringCount t : ℝ) := by linarith
  have hlog : 0 < Real.log (t : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le ht)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hlog] at h2n
  linarith

private theorem sevastyanovBaseWeight_nonneg (t : ℕ) : 0 ≤ sevastyanovBaseWeight t := by
  rw [sevastyanovBaseWeight_def]
  split_ifs with ht
  · have h1 := log_log_pos_of_three_le ht; positivity
  · exact le_rfl

private theorem sevastyanovBaseWeight_pos {t : ℕ} (ht : 3 ≤ t) : 0 < sevastyanovBaseWeight t := by
  rw [sevastyanovBaseWeight_def]
  split_ifs
  have h1 := log_log_pos_of_three_le ht
  positivity

private theorem summable_sevastyanovBaseWeight : Summable sevastyanovBaseWeight := by
  set C : ℝ := (Real.log (Real.log 3))⁻¹
  have hC : 0 < C := inv_pos.mpr log_log_three_pos
  refine Summable.of_nonneg_of_le sevastyanovBaseWeight_nonneg (fun t ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).mul_left C)
  rw [sevastyanovBaseWeight_def]
  split_ifs with ht
  · have hll : Real.log (Real.log 3) ≤ Real.log (Real.log (t : ℝ)) :=
      Real.log_le_log log_three_pos (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have htpos : (0 : ℝ) < (t : ℝ) ^ 3 := by positivity
    exact (inv_anti₀ (mul_pos htpos log_log_three_pos)
      (mul_le_mul_of_nonneg_left hll htpos.le)).trans_eq (by dsimp only [C]; ring)
  · positivity

private theorem tsum_sevastyanovBaseWeight_pos : 0 < ∑' t : ℕ, sevastyanovBaseWeight t := by
  have h := summable_sevastyanovBaseWeight.sum_le_tsum {3}
    (fun t _ ↦ sevastyanovBaseWeight_nonneg t)
  simp only [Finset.sum_singleton] at h
  exact lt_of_lt_of_le (sevastyanovBaseWeight_pos le_rfl) h

private theorem sevastyanovNormP1_pos : 0 < sevastyanovNormP1 := by
  rw [sevastyanovNormP1_def]
  exact inv_pos.mpr tsum_sevastyanovBaseWeight_pos

private theorem summable_offspring_mul_baseWeight :
    Summable (fun t : ℕ ↦ (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t) := by
  set C : ℝ := (Real.log 3 * Real.log (Real.log 3))⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos log_three_pos log_log_three_pos)
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (Nat.cast_nonneg _) (sevastyanovBaseWeight_nonneg t))
    (fun t ↦ ?_) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C)
  by_cases ht : 3 ≤ t
  · have hn := sevastyanovOffspringCount_le ht
    have hw : sevastyanovBaseWeight t = ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    have hlog1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht
    have hlog : Real.log 3 ≤ Real.log (t : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast ht)
    have hll : Real.log (Real.log 3) ≤ Real.log (Real.log (t : ℝ)) :=
      Real.log_le_log log_three_pos hlog
    have hprod : Real.log 3 * Real.log (Real.log 3) ≤
        Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) :=
      mul_le_mul hlog hll log_log_three_pos.le (lt_trans zero_lt_one hlog1).le
    have hllpos := log_log_pos_of_three_le ht
    have h1 : (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t ≤
        ((t : ℝ) / Real.log (t : ℝ)) * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right hn
        (inv_nonneg.mpr (mul_pos (by positivity) hllpos).le)
    have h2 : ((t : ℝ) / Real.log (t : ℝ)) * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ ≤
        ((t : ℝ) ^ 2 * (Real.log 3 * Real.log (Real.log 3)))⁻¹ := by
      have htne : (t : ℝ) ≠ 0 := by positivity
      have hdiv_eq : ((t : ℝ) / Real.log (t : ℝ)) * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ =
          ((t : ℝ) ^ 2 * (Real.log (t : ℝ) * Real.log (Real.log (t : ℝ))))⁻¹ := by field_simp
      rw [hdiv_eq]
      exact inv_anti₀ (mul_pos (by positivity) (mul_pos log_three_pos log_log_three_pos))
        (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
    exact le_trans h1 (h2.trans_eq (by dsimp only [C]; ring))
  · have hw : sevastyanovBaseWeight t = 0 := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    rw [hw, mul_zero]
    positivity

private theorem two_mul_tsum_baseWeight_le :
    2 * (∑' t : ℕ, sevastyanovBaseWeight t) ≤
      ∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t := by
  rw [← tsum_mul_left]
  refine (summable_sevastyanovBaseWeight.mul_left 2).tsum_le_tsum (fun t ↦ ?_)
    summable_offspring_mul_baseWeight
  by_cases ht : 3 ≤ t
  · have hn : (2 : ℝ) ≤ (sevastyanovOffspringCount t : ℝ) := by
      exact_mod_cast two_le_sevastyanovOffspringCount ht
    exact mul_le_mul_of_nonneg_right hn (sevastyanovBaseWeight_nonneg t)
  · have hw : sevastyanovBaseWeight t = 0 := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    simp [hw]

private theorem sevastyanovBranchP2_pos : 0 < sevastyanovBranchP2 := by
  rw [sevastyanovBranchP2_def]
  have h1 := tsum_sevastyanovBaseWeight_pos
  have h2 : 0 < ∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t := by
    linarith [two_mul_tsum_baseWeight_le]
  exact div_pos h1 h2

private theorem sevastyanovBranchP2_le_half : sevastyanovBranchP2 ≤ 1 / 2 := by
  rw [sevastyanovBranchP2_def]
  have h1 := tsum_sevastyanovBaseWeight_pos
  have h2le := two_mul_tsum_baseWeight_le
  have h2 : 0 < ∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t := by
    linarith
  rw [div_le_div_iff₀ h2 (by norm_num)]
  linarith

private theorem inv_mul_log_sq_le_sub (t : ℕ) (ht : 3 ≤ t) :
    ((t : ℝ) * (Real.log (t : ℝ)) ^ 2)⁻¹ ≤
      8 * ((Real.log (t : ℝ))⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹) := by
  let f : ℝ → ℝ := fun x ↦ -(Real.log x)⁻¹
  have hderiv : ∀ x ∈ Set.Ioo (t : ℝ) ((t + 1 : ℕ) : ℝ),
      HasDerivAt f ((x * (Real.log x) ^ 2)⁻¹) x := by
    intro x hx
    have h3x : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast ht) hx.1.le
    have hlog1 : 1 < Real.log x :=
      lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) h3x)
    have hd := ((Real.hasDerivAt_log (x := x) (by linarith)).inv (by linarith)).neg
    convert hd using 1
    field_simp
  have hcont : ContinuousOn f (Set.Icc (t : ℝ) ((t + 1 : ℕ) : ℝ)) := by
    intro x hx
    have h3x : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast ht) hx.1
    have hlog1 : 1 < Real.log x :=
      lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) h3x)
    exact ((Real.hasDerivAt_log (x := x) (by linarith)).inv
      (by linarith)).neg.continuousAt.continuousWithinAt
  have hlt : (t : ℝ) < ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨c, ⟨htc, hct1⟩, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
  have hdiff : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
  have heq : (c * (Real.log c) ^ 2)⁻¹ =
      (Real.log (t : ℝ))⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ))⁻¹ := by
    rw [hdiff, div_one] at hslope
    dsimp only [f] at hslope
    linarith [hslope]
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hc2t : c ≤ 2 * (t : ℝ) := by
    have h1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    linarith
  have ht1sq : ((t + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
    have h1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    nlinarith
  have h3c : (3 : ℝ) ≤ c := le_trans ht3 htc.le
  have hlogc_pos : 0 < Real.log c :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) h3c))
  have hlogc_le : Real.log c ≤ 2 * Real.log (t : ℝ) := by
    calc Real.log c ≤ Real.log ((t + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) hct1.le
      _ ≤ Real.log ((t : ℝ) ^ 2) := Real.log_le_log (by positivity) ht1sq
      _ = 2 * Real.log (t : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogt_pos : 0 < Real.log (t : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le ht)
  have hprod : c * (Real.log c) ^ 2 ≤ 8 * ((t : ℝ) * (Real.log (t : ℝ)) ^ 2) := by
    have hsq : (Real.log c) ^ 2 ≤ (2 * Real.log (t : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogc_pos.le hlogc_le 2
    calc c * (Real.log c) ^ 2 ≤ (2 * (t : ℝ)) * (2 * Real.log (t : ℝ)) ^ 2 :=
          mul_le_mul hc2t hsq (sq_nonneg _) (by positivity)
      _ = 8 * ((t : ℝ) * (Real.log (t : ℝ)) ^ 2) := by ring
  have hinv : (8 * ((t : ℝ) * (Real.log (t : ℝ)) ^ 2))⁻¹ ≤ (c * (Real.log c) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hprod
  rw [heq, mul_inv] at hinv
  linarith

private theorem sum_range_log_inv_sub (m : ℕ) :
    (∑ k ∈ Finset.range m,
        ((Real.log ((3 + k : ℕ) : ℝ))⁻¹ - (Real.log ((3 + k + 1 : ℕ) : ℝ))⁻¹)) =
      (Real.log 3)⁻¹ - (Real.log ((3 + m : ℕ) : ℝ))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hcast1 : ((3 + m + 1 : ℕ) : ℝ) = ((3 + (m + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1]; ring

private theorem summable_offspringSq_mul_baseWeight :
    Summable (fun t : ℕ ↦ (sevastyanovOffspringCount t : ℝ) ^ 2 * sevastyanovBaseWeight t) := by
  let g : ℕ → ℝ := fun t ↦ if 3 ≤ t then ((t : ℝ) * (Real.log (t : ℝ)) ^ 2)⁻¹ else 0
  have hg_nonneg : ∀ t : ℕ, 0 ≤ g t := by
    intro t; dsimp only [g]; split_ifs with ht
    · have hlog := lt_trans zero_lt_one (one_lt_log_of_three_le ht); positivity
    · exact le_rfl
  have hg_sum : Summable g := by
    refine summable_of_sum_range_le hg_nonneg (c := 8 * (Real.log 3)⁻¹) fun n ↦ ?_
    by_cases hn : n ≤ 3
    · have hzero : (∑ t ∈ Finset.range n, g t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        have hnot : ¬ (3 ≤ t) := by omega
        simp [g, hnot]
      rw [hzero]
      have hlog3 := log_three_pos
      positivity
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 3 + m := ⟨n - 3, by omega⟩
      rw [Finset.sum_range_add]
      have hfirst : (∑ t ∈ Finset.range 3, g t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        have hnot : ¬ (3 ≤ t) := by omega
        simp [g, hnot]
      have hsecond : (∑ k ∈ Finset.range m, g (3 + k)) ≤
          ∑ k ∈ Finset.range m,
            8 * ((Real.log ((3 + k : ℕ) : ℝ))⁻¹ - (Real.log ((3 + k + 1 : ℕ) : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h3k : 3 ≤ 3 + k := by omega
        simp only [g, h3k, ↓reduceIte]
        exact inv_mul_log_sq_le_sub (3 + k) h3k
      rw [← Finset.mul_sum, sum_range_log_inv_sub] at hsecond
      have hlogm : 0 ≤ (Real.log ((3 + m : ℕ) : ℝ))⁻¹ :=
        inv_nonneg.mpr (lt_trans zero_lt_one (one_lt_log_of_three_le (by omega))).le
      rw [hfirst, zero_add]
      linarith
  set C : ℝ := (Real.log (Real.log 3))⁻¹
  have hC : 0 < C := inv_pos.mpr log_log_three_pos
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (sq_nonneg _) (sevastyanovBaseWeight_nonneg t))
    (fun t ↦ ?_) (hg_sum.mul_left C)
  by_cases ht : 3 ≤ t
  · have hn := sevastyanovOffspringCount_le ht
    have hw : sevastyanovBaseWeight t = ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    have hg : g t = ((t : ℝ) * (Real.log (t : ℝ)) ^ 2)⁻¹ := by simp [g, ht]
    have hll : Real.log (Real.log 3) ≤ Real.log (Real.log (t : ℝ)) :=
      Real.log_le_log log_three_pos (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have hllpos := log_log_pos_of_three_le ht
    have h1 : (sevastyanovOffspringCount t : ℝ) ^ 2 * sevastyanovBaseWeight t ≤
        ((t : ℝ) / Real.log (t : ℝ)) ^ 2 * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
        (inv_nonneg.mpr (mul_pos (by positivity) hllpos).le)
    have hlog := lt_trans zero_lt_one (one_lt_log_of_three_le ht)
    have h2 : ((t : ℝ) / Real.log (t : ℝ)) ^ 2 * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ ≤
        ((t : ℝ) * (Real.log (t : ℝ)) ^ 2 * Real.log (Real.log 3))⁻¹ := by
      have htne : (t : ℝ) ≠ 0 := by positivity
      have hdiv_eq : ((t : ℝ) / Real.log (t : ℝ)) ^ 2 *
          ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ =
          ((t : ℝ) * (Real.log (t : ℝ)) ^ 2 * Real.log (Real.log (t : ℝ)))⁻¹ := by field_simp
      rw [hdiv_eq]
      exact inv_anti₀ (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hlog)) log_log_three_pos)
        (mul_le_mul_of_nonneg_left hll (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    exact le_trans h1 (h2.trans_eq (by rw [hg]; dsimp only [C]; ring))
  · have hw : sevastyanovBaseWeight t = 0 := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    rw [hw, mul_zero]
    exact mul_nonneg hC.le (hg_nonneg t)

private theorem sevastyanovWeight0_nonneg (t : ℕ) :
    0 ≤ (1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t := by
  have hp2 : sevastyanovBranchP2 ≤ 1 := le_trans sevastyanovBranchP2_le_half (by norm_num)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp2) sevastyanovNormP1_pos.le)
    (sevastyanovBaseWeight_nonneg t)

private theorem sevastyanovWeight1_nonneg (t : ℕ) :
    0 ≤ sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t :=
  mul_nonneg (mul_nonneg sevastyanovBranchP2_pos.le sevastyanovNormP1_pos.le)
    (sevastyanovBaseWeight_nonneg t)

private theorem lintegral_sevastyanovInfiniteGenLaw (f : ℕ × List ℕ → ℝ≥0∞) :
    (∫⁻ r, f r ∂sevastyanovInfiniteGenLaw) =
      ∑' t : ℕ,
        (ENNReal.ofReal
            ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t) *
            f (t, []) +
          ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t) *
            f (t, List.replicate (sevastyanovOffspringCount t) t)) := by
  rw [sevastyanovInfiniteGenLaw_def, lintegral_sum_measure]
  refine tsum_congr fun t ↦ ?_
  have hf : Measurable f := measurable_of_countable f
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf, smul_eq_mul, smul_eq_mul]

/-- `sevastyanovInfiniteGenLaw` is a probability measure on
$\mathbb{N} \times \mathrm{List}\;\mathbb{N}$. -/
instance instIsProbabilityMeasureSevastyanovInfiniteGenLaw :
    IsProbabilityMeasure sevastyanovInfiniteGenLaw where
  measure_univ := by
    rw [sevastyanovInfiniteGenLaw_def, Measure.sum_apply_of_countable]
    have hterm : ∀ t : ℕ,
        (ENNReal.ofReal
            ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t) •
            Measure.dirac (t, []) +
          ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t) •
            Measure.dirac (t, List.replicate (sevastyanovOffspringCount t) t) :
          Measure (ℕ × List ℕ)) Set.univ =
          ENNReal.ofReal (sevastyanovNormP1 * sevastyanovBaseWeight t) := by
      intro t
      rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (sevastyanovWeight0_nonneg t) (sevastyanovWeight1_nonneg t)]
      congr 1; ring
    simp_rw [hterm]
    rw [tsum_ofReal_eq_ofReal_tsum
      (fun t ↦ mul_nonneg sevastyanovNormP1_pos.le (sevastyanovBaseWeight_nonneg t))
      (summable_sevastyanovBaseWeight.mul_left sevastyanovNormP1),
      tsum_mul_left, sevastyanovNormP1_def,
      inv_mul_cancel₀ tsum_sevastyanovBaseWeight_pos.ne', ENNReal.ofReal_one]

private theorem ae_sevastyanovInfiniteGenLaw {P : ℕ × List ℕ → Prop}
    (h0 : ∀ t : ℕ, 3 ≤ t → P (t, []))
    (h1 : ∀ t : ℕ, 3 ≤ t → P (t, List.replicate (sevastyanovOffspringCount t) t)) :
    ∀ᵐ r ∂sevastyanovInfiniteGenLaw, P r := by
  rw [ae_iff, sevastyanovInfiniteGenLaw_def, Measure.sum_apply_of_countable, tsum_eq_zero_iff]
  intro t
  by_cases ht : 3 ≤ t
  · have hmem0 : (t, ([] : List ℕ)) ∉ {r : ℕ × List ℕ | ¬ P r} := not_not.mpr (h0 t ht)
    have hmem1 : (t, List.replicate (sevastyanovOffspringCount t) t) ∉
        {r : ℕ × List ℕ | ¬ P r} := not_not.mpr (h1 t ht)
    rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [hmem0, hmem1]
  · have hw : sevastyanovBaseWeight t = 0 := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    rw [hw]
    simp

/-- `sevastyanovInfiniteGenLaw` is a valid GWO life law ($1 \le \tau_1 \le \dots \le \tau_N \le L$
almost surely). -/
instance instIsGWOLifeLawSevastyanovInfiniteGenLaw :
    IsGWOLifeLaw sevastyanovInfiniteGenLaw where
  ae_orderedBirthLife := by
    refine ae_sevastyanovInfiniteGenLaw (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [isOrderedBirthLife_iff]
      exact ⟨by omega, by simp, by simp⟩
    · rw [isOrderedBirthLife_iff]
      refine ⟨by omega, List.pairwise_replicate.mpr (Or.inr le_rfl), fun s hs ↦ ?_⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
      exact ⟨by omega, le_rfl⟩

/-- `sevastyanovInfiniteGenLaw` is a Sevastyanov life law
(all births occur at the parent's death). -/
theorem isSevastyanovLaw_sevastyanovInfiniteGenLaw :
    IsSevastyanovLaw sevastyanovInfiniteGenLaw := by
  rw [isSevastyanovLaw_iff]
  refine ⟨inferInstance, ae_sevastyanovInfiniteGenLaw (fun _ _ ↦ by simp) (fun t _ s hs ↦ ?_)⟩
  exact (List.mem_replicate.mp hs).2

private theorem integrable_and_integral_sevastyanovInfiniteGenLaw
    {f : ℕ × List ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r) (hfnil : ∀ t : ℕ, f (t, []) = 0)
    (hsum : Summable (fun t : ℕ ↦
      f (t, List.replicate (sevastyanovOffspringCount t) t) * sevastyanovBaseWeight t)) :
    Integrable f sevastyanovInfiniteGenLaw ∧
      (∫ r, f r ∂sevastyanovInfiniteGenLaw) =
        sevastyanovBranchP2 * sevastyanovNormP1 *
          ∑' t : ℕ, f (t, List.replicate (sevastyanovOffspringCount t) t) *
            sevastyanovBaseWeight t := by
  have hsum_scaled : Summable (fun t : ℕ ↦
      sevastyanovBranchP2 * sevastyanovNormP1 *
        (f (t, List.replicate (sevastyanovOffspringCount t) t) * sevastyanovBaseWeight t)) :=
    hsum.mul_left (sevastyanovBranchP2 * sevastyanovNormP1)
  have hlint : (∫⁻ r, ENNReal.ofReal (f r) ∂sevastyanovInfiniteGenLaw) =
      ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 *
        ∑' t : ℕ, f (t, List.replicate (sevastyanovOffspringCount t) t) *
          sevastyanovBaseWeight t) := by
    rw [lintegral_sevastyanovInfiniteGenLaw]
    have hterm : ∀ t : ℕ,
        ENNReal.ofReal
            ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight t) *
            ENNReal.ofReal (f (t, [])) +
          ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight t) *
            ENNReal.ofReal (f (t, List.replicate (sevastyanovOffspringCount t) t)) =
          ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 *
            (f (t, List.replicate (sevastyanovOffspringCount t) t) *
              sevastyanovBaseWeight t)) := by
      intro t
      rw [hfnil t, ENNReal.ofReal_zero, mul_zero, zero_add,
        ← ENNReal.ofReal_mul (sevastyanovWeight1_nonneg t)]
      congr 1; ring
    simp_rw [hterm]
    rw [tsum_ofReal_eq_ofReal_tsum (fun t ↦ mul_nonneg
      (mul_nonneg sevastyanovBranchP2_pos.le sevastyanovNormP1_pos.le)
      (mul_nonneg (hf0 _) (sevastyanovBaseWeight_nonneg t))) hsum_scaled, tsum_mul_left]
  have hint : Integrable f sevastyanovInfiniteGenLaw := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [fun r ↦ Real.eNorm_of_nonneg (hf0 r)]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hint.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg sevastyanovBranchP2_pos.le sevastyanovNormP1_pos.le)
    (tsum_nonneg fun t ↦ mul_nonneg (hf0 _) (sevastyanovBaseWeight_nonneg t))

/-- `sevastyanovInfiniteGenLaw` satisfies the criticality and positive finite variance condition. -/
instance instIsCriticalGWOLawSevastyanovInfiniteGenLaw :
    IsCriticalGWOLaw sevastyanovInfiniteGenLaw where
  integrable_offspringSq := by
    refine (integrable_and_integral_sevastyanovInfiniteGenLaw
      (f := fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ by simp) ?_).1
    simpa [List.length_replicate] using summable_offspringSq_mul_baseWeight
  offspringMean_eq_one := by
    have h := (integrable_and_integral_sevastyanovInfiniteGenLaw
      (f := fun r : ℕ × List ℕ ↦ (r.2.length : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ by simp) ?_).2
    · rw [offspringMean_def, h]
      simp only [List.length_replicate]
      rw [sevastyanovBranchP2_def, sevastyanovNormP1_def]
      have hS1 : (∑' t : ℕ, sevastyanovBaseWeight t) ≠ 0 :=
        tsum_sevastyanovBaseWeight_pos.ne'
      have hS2 : (∑' t : ℕ, (sevastyanovOffspringCount t : ℝ) * sevastyanovBaseWeight t) ≠ 0 :=
        by linarith [tsum_sevastyanovBaseWeight_pos, two_mul_tsum_baseWeight_le]
      field_simp
    · simpa [List.length_replicate] using summable_offspring_mul_baseWeight
  offspringHalfVar_pos := by
    rw [offspringHalfVar_def]
    have hsq : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
        sevastyanovInfiniteGenLaw :=
      (integrable_and_integral_sevastyanovInfiniteGenLaw
        (f := fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
        (fun _ ↦ sq_nonneg _) (fun _ ↦ by simp)
        (by simpa [List.length_replicate] using summable_offspringSq_mul_baseWeight)).1
    have hlin : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ))
        sevastyanovInfiniteGenLaw :=
      (integrable_and_integral_sevastyanovInfiniteGenLaw
        (f := fun r : ℕ × List ℕ ↦ (r.2.length : ℝ))
        (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ by simp)
        (by simpa [List.length_replicate] using summable_offspring_mul_baseWeight)).1
    have hg_int : Integrable (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2)
        sevastyanovInfiniteGenLaw := by
      have heq : (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) =
          fun r ↦ ((r.2.length : ℝ) ^ 2 - 2 * (r.2.length : ℝ)) + 1 := by ext r; ring
      rw [heq]
      exact (hsq.sub (hlin.const_mul 2)).add (integrable_const 1)
    let s₀ : Set (ℕ × List ℕ) := {(3, ([] : List ℕ))}
    have hind_le : ∀ r : ℕ × List ℕ,
        s₀.indicator (1 : ℕ × List ℕ → ℝ) r ≤ ((r.2.length : ℝ) - 1) ^ 2 := by
      intro r
      by_cases hr : r = (3, ([] : List ℕ))
      · subst hr; simp [s₀]
      · have hnot : r ∉ s₀ := hr
        rw [Set.indicator_of_notMem hnot]
        exact sq_nonneg _
    have hind_int : Integrable (s₀.indicator (1 : ℕ × List ℕ → ℝ)) sevastyanovInfiniteGenLaw :=
      (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
    have hmono := integral_mono hind_int hg_int hind_le
    rw [integral_indicator_one MeasurableSet.of_discrete] at hmono
    have hpos_meas : 0 < sevastyanovInfiniteGenLaw.real s₀ := by
      have hw0 : 0 < (1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight 3 := by
        have hp2 : sevastyanovBranchP2 < 1 :=
          lt_of_le_of_lt sevastyanovBranchP2_le_half (by norm_num)
        exact mul_pos (mul_pos (sub_pos.mpr hp2) sevastyanovNormP1_pos)
          (sevastyanovBaseWeight_pos le_rfl)
      have hterm_le : ENNReal.ofReal
          ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight 3) ≤
          sevastyanovInfiniteGenLaw s₀ := by
        rw [sevastyanovInfiniteGenLaw_def, Measure.sum_apply_of_countable]
        refine le_trans ?_ (le_tsum _ 3)
        rw [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have hmem : (3, ([] : List ℕ)) ∈ s₀ := rfl
        simp [hmem]
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw0) hterm_le,
        measure_lt_top sevastyanovInfiniteGenLaw _⟩
    linarith

private theorem inv_cube_le_inv_sq_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k + 1 : ℝ) ^ 3) ≤ 1 / ((k : ℝ) ^ 2) - 1 / ((k + 1 : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← sub_nonneg]
  have heq : 1 / ((k : ℝ) ^ 2) - 1 / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 1 : ℝ) ^ 3) =
      ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / ((k : ℝ) ^ 2 * (k + 1 : ℝ) ^ 3) := by
    field_simp; ring
  rw [heq]
  positivity

private theorem sum_range_inv_sq_sub (t m : ℕ) :
    (∑ j ∈ Finset.range m, (1 / ((t + j : ℝ) ^ 2) - 1 / ((t + j + 1 : ℝ) ^ 2))) =
      1 / ((t : ℝ) ^ 2) - 1 / ((t + m : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `sevastyanovInfiniteGenLaw` satisfies the lifespan tail condition $t^2 \mathrm{P}(L > t) \to 0$
with tail index $d = 0$. -/
theorem hasLifespanTailIndex_sevastyanovInfiniteGenLaw :
    HasLifespanTailIndex sevastyanovInfiniteGenLaw 0 := by
  rw [hasLifespanTailIndex_iff]
  refine ⟨le_rfl, ?_⟩
  have htail_bound : ∀ t : ℕ, 3 ≤ t →
      (t : ℝ) ^ 2 * sevastyanovInfiniteGenLaw.real {r : ℕ × List ℕ | t < r.1} ≤
        sevastyanovNormP1 / Real.log (Real.log (t : ℝ)) := by
    intro t ht
    have hlogt : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht
    have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_pos_of_three_le ht
    let f : ℕ → ℝ := fun m ↦ if t < m then sevastyanovNormP1 * sevastyanovBaseWeight m else 0
    have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := by
      intro m; dsimp only [f]; split_ifs
      · exact mul_nonneg sevastyanovNormP1_pos.le (sevastyanovBaseWeight_nonneg m)
      · exact le_rfl
    have hf_sum : Summable f := by
      refine Summable.of_nonneg_of_le hf_nonneg (fun m ↦ ?_)
        (summable_sevastyanovBaseWeight.mul_left sevastyanovNormP1)
      dsimp only [f]; split_ifs
      · exact le_rfl
      · exact mul_nonneg sevastyanovNormP1_pos.le (sevastyanovBaseWeight_nonneg m)
    have hmeas : sevastyanovInfiniteGenLaw {r : ℕ × List ℕ | t < r.1} =
        ENNReal.ofReal (∑' m : ℕ, f m) := by
      rw [sevastyanovInfiniteGenLaw_def, Measure.sum_apply_of_countable]
      have hterm : ∀ m : ℕ,
          (ENNReal.ofReal
              ((1 - sevastyanovBranchP2) * sevastyanovNormP1 * sevastyanovBaseWeight m) •
              Measure.dirac (m, []) +
            ENNReal.ofReal (sevastyanovBranchP2 * sevastyanovNormP1 * sevastyanovBaseWeight m) •
              Measure.dirac (m, List.replicate (sevastyanovOffspringCount m) m) :
            Measure (ℕ × List ℕ)) {r : ℕ × List ℕ | t < r.1} = ENNReal.ofReal (f m) := by
        intro m
        rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        by_cases hm : t < m
        · have hmem0 : (m, ([] : List ℕ)) ∈ {r : ℕ × List ℕ | t < r.1} := hm
          have hmem1 : (m, List.replicate (sevastyanovOffspringCount m) m) ∈
              {r : ℕ × List ℕ | t < r.1} := hm
          simp only [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem1, Pi.one_apply, mul_one]
          rw [← ENNReal.ofReal_add (sevastyanovWeight0_nonneg m) (sevastyanovWeight1_nonneg m)]
          simp only [f, hm, ↓reduceIte]
          congr 1; ring
        · have hmem0 : (m, ([] : List ℕ)) ∉ {r : ℕ × List ℕ | t < r.1} := hm
          have hmem1 : (m, List.replicate (sevastyanovOffspringCount m) m) ∉
              {r : ℕ × List ℕ | t < r.1} := hm
          rw [Set.indicator_of_notMem hmem0, Set.indicator_of_notMem hmem1]
          simp [f, hm]
      simp_rw [hterm]
      exact tsum_ofReal_eq_ofReal_tsum hf_nonneg hf_sum
    have hreal_eq : sevastyanovInfiniteGenLaw.real {r : ℕ × List ℕ | t < r.1} = ∑' m : ℕ, f m := by
      rw [Measure.real, hmeas, ENNReal.toReal_ofReal (tsum_nonneg hf_nonneg)]
    have htsum_le : (∑' m : ℕ, f m) ≤
        (sevastyanovNormP1 / Real.log (Real.log (t : ℝ))) * (1 / ((t : ℝ) ^ 2)) := by
      refine hf_sum.tsum_le_of_sum_range_le fun N ↦ ?_
      by_cases hN : N ≤ t + 1
      · have hzero : (∑ m ∈ Finset.range N, f m) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          have hnot : ¬ (t < m) := by omega
          simp [f, hnot]
        rw [hzero]
        exact mul_nonneg (div_pos sevastyanovNormP1_pos hll_pos).le (by positivity)
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = (t + 1) + k := ⟨N - (t + 1), by omega⟩
        rw [Finset.sum_range_add]
        have hfirst : (∑ m ∈ Finset.range (t + 1), f m) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          have hnot : ¬ (t < m) := by omega
          simp [f, hnot]
        have hsecond : (∑ j ∈ Finset.range k, f (t + 1 + j)) ≤
            (sevastyanovNormP1 / Real.log (Real.log (t : ℝ))) *
              ∑ j ∈ Finset.range k, (1 / ((t + j : ℝ) ^ 2) - 1 / ((t + j + 1 : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hlt : t < t + 1 + j := by omega
          have h3m : 3 ≤ t + 1 + j := by omega
          have hll_le : Real.log (Real.log (t : ℝ)) ≤
              Real.log (Real.log ((t + 1 + j : ℕ) : ℝ)) :=
            Real.log_le_log (lt_trans zero_lt_one hlogt)
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : t ≤ t + 1 + j)))
          have hfm : f (t + 1 + j) = sevastyanovNormP1 *
              (((t + 1 + j : ℕ) : ℝ) ^ 3 * Real.log (Real.log ((t + 1 + j : ℕ) : ℝ)))⁻¹ := by
            simp [f, hlt, sevastyanovBaseWeight_def, h3m]
          have hcube : 1 / (((t + 1 + j : ℕ) : ℝ) ^ 3) ≤
              1 / ((t + j : ℝ) ^ 2) - 1 / ((t + j + 1 : ℝ) ^ 2) := by
            have hcast : ((t + 1 + j : ℕ) : ℝ) = ((t + j : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            simpa [Nat.cast_add] using inv_cube_le_inv_sq_sub (k := t + j) (by omega)
          rw [hfm]
          calc sevastyanovNormP1 *
                (((t + 1 + j : ℕ) : ℝ) ^ 3 * Real.log (Real.log ((t + 1 + j : ℕ) : ℝ)))⁻¹
              ≤ sevastyanovNormP1 *
                  (((t + 1 + j : ℕ) : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
                refine mul_le_mul_of_nonneg_left ?_ sevastyanovNormP1_pos.le
                exact inv_anti₀ (mul_pos (by positivity) hll_pos)
                  (mul_le_mul_of_nonneg_left hll_le (by positivity))
            _ = (sevastyanovNormP1 / Real.log (Real.log (t : ℝ))) *
                  (1 / (((t + 1 + j : ℕ) : ℝ) ^ 3)) := by ring
            _ ≤ (sevastyanovNormP1 / Real.log (Real.log (t : ℝ))) *
                  (1 / ((t + j : ℝ) ^ 2) - 1 / ((t + j + 1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hcube (div_pos sevastyanovNormP1_pos hll_pos).le
        rw [sum_range_inv_sq_sub] at hsecond
        have hsub : 1 / ((t : ℝ) ^ 2) - 1 / ((t + k : ℝ) ^ 2) ≤ 1 / ((t : ℝ) ^ 2) := by
          linarith [show (0 : ℝ) ≤ 1 / ((t + k : ℝ) ^ 2) by positivity]
        rw [hfirst, zero_add]
        exact le_trans hsecond
          (mul_le_mul_of_nonneg_left hsub (div_pos sevastyanovNormP1_pos hll_pos).le)
    rw [hreal_eq]
    have htne : (t : ℝ) ≠ 0 := by positivity
    calc (t : ℝ) ^ 2 * ∑' m : ℕ, f m
        ≤ (t : ℝ) ^ 2 * ((sevastyanovNormP1 / Real.log (Real.log (t : ℝ))) *
            (1 / ((t : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left htsum_le (sq_nonneg _)
      _ = sevastyanovNormP1 / Real.log (Real.log (t : ℝ)) := by field_simp
  have hlim_top : Tendsto (fun t : ℕ ↦ sevastyanovNormP1 / Real.log (Real.log (t : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
    (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  exact htail_bound t ht

private theorem one_lt_log_log_of_28_le {x : ℝ} (hx : 28 ≤ x) : 1 < Real.log (Real.log x) := by
  have hexp3 : Real.exp 3 < 27 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [exp_one_lt_three, Real.exp_pos 1]
  have hlogx : 3 < Real.log x := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) (by linarith)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_trans exp_one_lt_three hlogx)

private theorem sub_triple_log_le_inv (t : ℕ) (ht : 28 ≤ t) :
    Real.log (Real.log (Real.log ((t + 1 : ℕ) : ℝ))) -
      Real.log (Real.log (Real.log (t : ℝ))) ≤
      ((t : ℝ) * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)))⁻¹ := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (Real.log (Real.log x))
  have hderiv : ∀ x ∈ Set.Ioo (t : ℝ) ((t + 1 : ℕ) : ℝ),
      HasDerivAt φ ((x * Real.log x * Real.log (Real.log x))⁻¹) x := by
    intro x hx
    have h28x : (28 : ℝ) ≤ x := le_trans (by exact_mod_cast ht) hx.1.le
    have hll1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_28_le h28x
    have hlog1 : 1 < Real.log x :=
      lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith))
    have hd := ((Real.hasDerivAt_log (x := x) (by linarith)).log (by linarith)).log (by linarith)
    convert hd using 1
    field_simp
  have hcont : ContinuousOn φ (Set.Icc (t : ℝ) ((t + 1 : ℕ) : ℝ)) := by
    intro x hx
    have h28x : (28 : ℝ) ≤ x := le_trans (by exact_mod_cast ht) hx.1
    have hll1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_28_le h28x
    have hlog1 : 1 < Real.log x :=
      lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith))
    exact (((Real.hasDerivAt_log (x := x) (by linarith)).log (by linarith)).log
      (by linarith)).continuousAt.continuousWithinAt
  have hlt : (t : ℝ) < ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨c, ⟨htc, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hlt hcont hderiv
  have hdiff : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
  rw [hdiff, div_one] at hslope
  rw [← hslope]
  have ht3 : 3 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcpos : 0 < c := lt_trans htpos htc
  have hlogt_pos : 0 < Real.log (t : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le ht3)
  have hllt_pos : 0 < Real.log (Real.log (t : ℝ)) := log_log_pos_of_three_le ht3
  have hlog_le : Real.log (t : ℝ) ≤ Real.log c := Real.log_le_log htpos htc.le
  have hll_le : Real.log (Real.log (t : ℝ)) ≤ Real.log (Real.log c) :=
    Real.log_le_log hlogt_pos hlog_le
  refine inv_anti₀ (mul_pos (mul_pos htpos hlogt_pos) hllt_pos) ?_
  exact mul_le_mul (mul_le_mul htc.le hlog_le hlogt_pos.le hcpos.le)
    hll_le hllt_pos.le (mul_nonneg hcpos.le (lt_trans hlogt_pos (Real.log_lt_log htpos htc)).le)

private theorem sum_range_triple_log_sub (m : ℕ) :
    (∑ j ∈ Finset.range m,
        (Real.log (Real.log (Real.log ((28 + j + 1 : ℕ) : ℝ))) -
          Real.log (Real.log (Real.log ((28 + j : ℕ) : ℝ))))) =
      Real.log (Real.log (Real.log ((28 + m : ℕ) : ℝ))) -
        Real.log (Real.log (Real.log 28)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hcast : ((28 + m + 1 : ℕ) : ℝ) = ((28 + (m + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; ring

/-- `sevastyanovInfiniteGenLaw` has infinite mean generation length ($a = \infty$). -/
theorem not_hasFiniteGenerationLength_sevastyanovInfiniteGenLaw :
    ¬ HasFiniteGenerationLength sevastyanovInfiniteGenLaw := by
  intro hfin
  rw [hasFiniteGenerationLength_iff] at hfin
  let h : ℕ → ℝ := fun t ↦
    sevastyanovBranchP2 * sevastyanovNormP1 *
      ((sevastyanovOffspringCount t : ℝ) * (t : ℝ) * sevastyanovBaseWeight t)
  have hh_nonneg : ∀ t : ℕ, 0 ≤ h t := fun t ↦
    mul_nonneg (mul_nonneg sevastyanovBranchP2_pos.le sevastyanovNormP1_pos.le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sevastyanovBaseWeight_nonneg t))
  have hlint : (∫⁻ r : ℕ × List ℕ, ‖(r.2.sum : ℝ)‖ₑ ∂sevastyanovInfiniteGenLaw) =
      ∑' t : ℕ, ENNReal.ofReal (h t) := by
    simp_rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), lintegral_sevastyanovInfiniteGenLaw]
    refine tsum_congr fun t ↦ ?_
    simp only [List.sum_nil, CharP.cast_eq_zero, ENNReal.ofReal_zero, mul_zero, zero_add,
      List.sum_replicate, smul_eq_mul, Nat.cast_mul]
    rw [← ENNReal.ofReal_mul (sevastyanovWeight1_nonneg t)]
    congr 1; dsimp only [h]; ring
  have htsum_lt : (∑' t : ℕ, ENNReal.ofReal (h t)) < ⊤ := by rw [← hlint]; exact hfin.2
  have hsum : Summable h := by
    refine summable_of_sum_range_le hh_nonneg
      (c := (∑' t : ℕ, ENNReal.ofReal (h t)).toReal) fun N ↦ ?_
    have h1 : ENNReal.ofReal (∑ t ∈ Finset.range N, h t) ≤
        ENNReal.ofReal (∑' t : ℕ, ENNReal.ofReal (h t)).toReal := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hh_nonneg t), ENNReal.ofReal_toReal htsum_lt.ne]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  set c₀ : ℝ := sevastyanovBranchP2 * sevastyanovNormP1 / 2
  have hc₀ : 0 < c₀ := div_pos (mul_pos sevastyanovBranchP2_pos sevastyanovNormP1_pos) zero_lt_two
  have hterm_ge : ∀ t : ℕ, 28 ≤ t →
      c₀ * (Real.log (Real.log (Real.log ((t + 1 : ℕ) : ℝ))) -
        Real.log (Real.log (Real.log (t : ℝ)))) ≤ h t := by
    intro t ht
    have ht3 : 3 ≤ t := by omega
    have hn := div_two_mul_log_le_sevastyanovOffspringCount ht3
    have hw : sevastyanovBaseWeight t = ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
      rw [sevastyanovBaseWeight_def]; split_ifs; rfl
    have hlog := lt_trans zero_lt_one (one_lt_log_of_three_le ht3)
    have hll := log_log_pos_of_three_le ht3
    have htriple := sub_triple_log_le_inv t ht
    have hmul_le : ((t : ℝ) * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)))⁻¹ ≤
        2 * ((sevastyanovOffspringCount t : ℝ) * (t : ℝ) * sevastyanovBaseWeight t) := by
      rw [hw]
      have htne : (t : ℝ) ≠ 0 := by positivity
      calc ((t : ℝ) * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)))⁻¹
          = 2 * (((t : ℝ) / (2 * Real.log (t : ℝ))) * (t : ℝ) *
              ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹) := by field_simp
        _ ≤ 2 * ((sevastyanovOffspringCount t : ℝ) * (t : ℝ) *
              ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))
              (inv_nonneg.mpr (mul_pos (by positivity) hll).le)) zero_le_two
    calc c₀ * (Real.log (Real.log (Real.log ((t + 1 : ℕ) : ℝ))) -
            Real.log (Real.log (Real.log (t : ℝ))))
        ≤ c₀ * ((t : ℝ) * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left htriple hc₀.le
      _ ≤ c₀ * (2 * ((sevastyanovOffspringCount t : ℝ) * (t : ℝ) * sevastyanovBaseWeight t)) :=
          mul_le_mul_of_nonneg_left hmul_le hc₀.le
      _ = h t := by dsimp only [c₀, h]; ring
  have hbound : ∀ m : ℕ,
      c₀ * (Real.log (Real.log (Real.log ((28 + m : ℕ) : ℝ))) -
        Real.log (Real.log (Real.log 28))) ≤ ∑' t : ℕ, h t := by
    intro m
    rw [← sum_range_triple_log_sub, Finset.mul_sum]
    have hsum1 : (∑ j ∈ Finset.range m,
        c₀ * (Real.log (Real.log (Real.log ((28 + j + 1 : ℕ) : ℝ))) -
          Real.log (Real.log (Real.log ((28 + j : ℕ) : ℝ))))) ≤
        ∑ j ∈ Finset.range m, h (28 + j) :=
      Finset.sum_le_sum fun j _ ↦ hterm_ge (28 + j) (by omega)
    have hsum2 : (∑ j ∈ Finset.range m, h (28 + j)) ≤ ∑' t : ℕ, h t := by
      have hinj : Function.Injective (fun j : ℕ ↦ 28 + j) := fun a b hab ↦ by
        dsimp only at hab; omega
      rw [← Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      exact hsum.sum_le_tsum ((Finset.range m).image (fun j : ℕ ↦ 28 + j))
        (fun t _ ↦ hh_nonneg t)
    exact le_trans hsum1 hsum2
  have hnat : Tendsto (fun m : ℕ ↦ ((28 + m : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_add] using
      (tendsto_const_nhds (x := (28 : ℝ))).add_atTop tendsto_natCast_atTop_atTop
  have hlll : Tendsto (fun m : ℕ ↦ Real.log (Real.log (Real.log ((28 + m : ℕ) : ℝ))))
      atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hnat))
  rw [tendsto_atTop_atTop] at hlll
  obtain ⟨m, hm⟩ := hlll ((∑' t : ℕ, h t) / c₀ + Real.log (Real.log (Real.log 28)) + 1)
  have hlt_bound : ∑' t : ℕ, h t <
      c₀ * (Real.log (Real.log (Real.log ((28 + m : ℕ) : ℝ))) -
        Real.log (Real.log (Real.log 28))) := by
    have hsub : (∑' t : ℕ, h t) / c₀ + 1 ≤
        Real.log (Real.log (Real.log ((28 + m : ℕ) : ℝ))) - Real.log (Real.log (Real.log 28)) := by
      linarith [hm m le_rfl]
    have hmul := mul_le_mul_of_nonneg_left hsub hc₀.le
    rw [mul_add, mul_div_cancel₀ _ hc₀.ne', mul_one] at hmul
    linarith
  linarith [hbound m]

/-- Existence of a critical Sevastyanov life law with lifespan tail index $d = 0$ and infinite
mean generation length $a = \infty$, showing that criticality and $t^2 \mathrm{P}(L > t) \to d$
do not imply $a < \infty$ without the Bellman–Harris independence assumption. -/
theorem exists_critical_sevastyanov_infinite_generationLength :
    ∃ μ : Measure (ℕ × List ℕ),
      IsSevastyanovLaw μ ∧
        IsCriticalGWOLaw μ ∧
          HasLifespanTailIndex μ 0 ∧
            ¬ HasFiniteGenerationLength μ :=
  ⟨sevastyanovInfiniteGenLaw, isSevastyanovLaw_sevastyanovInfiniteGenLaw, inferInstance,
    hasLifespanTailIndex_sevastyanovInfiniteGenLaw,
    not_hasFiniteGenerationLength_sevastyanovInfiniteGenLaw⟩

/-! ### 3. Mean Generation Length $a = 1$ with Non-Degenerate Lifespan Tail -/

/-- For `heavyTailCriticalGWOLaw`, the mean generation length satisfies $a = 1$ (since all births
occur at age $\tau_j = 1$) even though $\mathrm{P}(L > 1) = 1/4 > 0$. -/
theorem heavyTailCriticalGWOLaw_meanGenerationLength_eq_one_and_tail_pos :
    meanGenerationLength heavyTailCriticalGWOLaw = 1 ∧
      0 < heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | 1 < r.1} :=
  ⟨meanGenerationLength_heavyTailCriticalGWOLaw,
    by rw [heavyTailCriticalGWOLaw_tail]; norm_num⟩

/-! ### 4. Sign Failure of the Literal $t \ge 2$ Weight in Section 1 (Line 166) -/

/-- At $t = 2$, $\ln \ln 2 < 0$ (since $0 < \ln 2 < 1$). -/
theorem log_log_two_neg : Real.log (Real.log 2) < 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog2_lt_one : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  exact Real.log_neg hlog2_pos hlog2_lt_one

/-- Disproof of non-negativity for the literal $t \ge 2$ Sevastyanov PMF weight
$p_1 t^{-3} (\ln \ln t)^{-1}$ (`JAP2022.tex:166`): no nonzero $p_1 \in \mathbb{R}$ makes
$p_1 t^{-3} (\ln \ln t)^{-1} \ge 0$ for all $t \ge 2$, because $\ln \ln 2 < 0 < \ln \ln 3$. -/
theorem not_exists_nonneg_sevastyanovWeight_from_two :
    ¬ ∃ p₁ : ℝ, p₁ ≠ 0 ∧ ∀ t : ℕ, 2 ≤ t →
      0 ≤ p₁ * ((t : ℝ) ^ 3 * Real.log (Real.log (t : ℝ)))⁻¹ := by
  rintro ⟨p₁, hp₁_ne, hnn⟩
  have h2 := hnn 2 (by omega)
  have h3 := hnn 3 (by omega)
  have hd2_neg : ((2 : ℝ) ^ 3 * Real.log (Real.log (2 : ℝ)))⁻¹ < 0 :=
    inv_lt_zero.mpr (mul_neg_of_pos_of_neg (by positivity) log_log_two_neg)
  have hd3_pos : 0 < ((3 : ℝ) ^ 3 * Real.log (Real.log (3 : ℝ)))⁻¹ := by
    have hll3 : 0 < Real.log (Real.log ((3 : ℕ) : ℝ)) := log_log_pos_of_three_le (by omega)
    exact inv_pos.mpr (mul_pos (by positivity) (by simpa using hll3))
  have hp₁_le : p₁ ≤ 0 := nonpos_of_mul_nonneg_left (by simpa using h2) hd2_neg
  have hp₁_ge : 0 ≤ p₁ := nonneg_of_mul_nonneg_left (by simpa using h3) hd3_pos
  exact hp₁_ne (le_antisymm hp₁_le hp₁_ge)

/-! ### 5. Unconditional Non-Degenerate Bellman–Harris Witnesses -/

private lemma isProbabilityMeasure_binaryOffspring :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)) where
  measure_univ := by simp [ENNReal.inv_two_add_inv_two]

/-- Non-degenerate critical heavy-tailed Bellman–Harris life law ($d = 1 > 0$, $b = 1/2 > 0$):
founder lifespan $L \ge 1$ has law `heavyTailLifespanMeasure` ($\mathrm{P}(L > t) = (t + 1)^{-2}$),
offspring count $N \in \{0, 2\}$ is independent with $\mathrm{P}(N = 0) = \mathrm{P}(N = 2) = 1/2$,
and all $N$ births occur at death ($\tau = \mathrm{replicate}\;N\;L$). -/
def heavyTailBellmanHarrisLaw : Measure (ℕ × List ℕ) :=
  Measure.map (fun p : ℕ × ℕ ↦ (p.1, List.replicate p.2 p.1))
    (heavyTailLifespanMeasure.prod
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)))

/-- Definitional unfolding of `heavyTailBellmanHarrisLaw`. -/
theorem heavyTailBellmanHarrisLaw_def :
    heavyTailBellmanHarrisLaw =
      Measure.map (fun p : ℕ × ℕ ↦ (p.1, List.replicate p.2 p.1))
        (heavyTailLifespanMeasure.prod
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ))) := by
  rfl

/-- `heavyTailBellmanHarrisLaw` is a probability measure. -/
instance instIsProbabilityMeasureHeavyTailBellmanHarrisLaw :
    IsProbabilityMeasure heavyTailBellmanHarrisLaw where
  measure_univ := by
    have : IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)) :=
      isProbabilityMeasure_binaryOffspring
    rw [heavyTailBellmanHarrisLaw_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ,
      one_mul]

private theorem ae_one_le_heavyTailLifespan :
    ∀ᵐ L ∂heavyTailLifespanMeasure, 1 ≤ L := by
  rw [ae_iff, heavyTailLifespanMeasure_def, Measure.sum_apply_eq_zero]
  intro k; simp

/-- `heavyTailBellmanHarrisLaw` is a valid GWO life law. -/
instance instIsGWOLifeLawHeavyTailBellmanHarrisLaw :
    IsGWOLifeLaw heavyTailBellmanHarrisLaw where
  ae_orderedBirthLife := by
    have : IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)) :=
      isProbabilityMeasure_binaryOffspring
    rw [heavyTailBellmanHarrisLaw_def,
      ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
    have hfst : ∀ᵐ p ∂heavyTailLifespanMeasure.prod
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)),
        1 ≤ p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_one_le_heavyTailLifespan
    refine hfst.mono fun p hp ↦ ?_
    rw [isOrderedBirthLife_iff]
    refine ⟨hp, ?_, fun s hs ↦ ?_⟩
    · rw [List.pairwise_replicate]; exact Or.inr le_rfl
    · rw [List.mem_replicate] at hs; exact ⟨hs.2 ▸ hp, hs.2 ▸ le_rfl⟩

/-- `heavyTailBellmanHarrisLaw` is a Sevastyanov life law. -/
theorem isSevastyanovLaw_heavyTailBellmanHarrisLaw :
    IsSevastyanovLaw heavyTailBellmanHarrisLaw := by
  rw [isSevastyanovLaw_iff]
  refine ⟨inferInstance, ?_⟩
  rw [heavyTailBellmanHarrisLaw_def,
    ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
  exact Eventually.of_forall fun p s hs ↦ (List.mem_replicate.mp hs).2

private lemma integrable_binaryOffspring (g : ℕ → ℝ) :
    Integrable g
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)) :=
  integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure (by simp),
     (integrable_dirac (by simp)).smul_measure (by simp)⟩

/-- `heavyTailBellmanHarrisLaw` is a Bellman–Harris life law ($L \perp N$ and $\tau_j = L$). -/
theorem isBellmanHarrisLaw_heavyTailBellmanHarrisLaw :
    IsBellmanHarrisLaw heavyTailBellmanHarrisLaw := by
  have := isProbabilityMeasure_binaryOffspring
  set ν : Measure ℕ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℕ)
  rw [isBellmanHarrisLaw_iff]
  refine ⟨isSevastyanovLaw_heavyTailBellmanHarrisLaw, ?_⟩
  let φ : ℕ × ℕ → ℕ × List ℕ := fun p ↦ (p.1, List.replicate p.2 p.1)
  rw [heavyTailBellmanHarrisLaw_def,
    indepFun_iff_map_prod_eq_prod_map_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
  have h1 : Measure.map (fun r : ℕ × List ℕ ↦ (r.1, r.2.length))
      (Measure.map φ (heavyTailLifespanMeasure.prod ν)) =
      heavyTailLifespanMeasure.prod ν := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hid : ((fun r : ℕ × List ℕ ↦ (r.1, r.2.length)) ∘ φ) = id := by
      ext p <;> simp [φ]
    rw [hid, Measure.map_id]
  have h2 : Measure.map (fun r : ℕ × List ℕ ↦ r.1)
      (Measure.map φ (heavyTailLifespanMeasure.prod ν)) = heavyTailLifespanMeasure := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hfst : ((fun r : ℕ × List ℕ ↦ r.1) ∘ φ) = Prod.fst := rfl
    rw [hfst, Measure.map_fst_prod, measure_univ, one_smul]
  have h3 : Measure.map (fun r : ℕ × List ℕ ↦ r.2.length)
      (Measure.map φ (heavyTailLifespanMeasure.prod ν)) = ν := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hsnd : ((fun r : ℕ × List ℕ ↦ r.2.length) ∘ φ) = Prod.snd := by
      ext p; simp [φ]
    rw [hsnd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, h2, h3]

private theorem integrable_offspringFun_heavyTailBellmanHarrisLaw (g : ℕ → ℝ) :
    Integrable (fun r : ℕ × List ℕ ↦ g r.2.length) heavyTailBellmanHarrisLaw := by
  have := isProbabilityMeasure_binaryOffspring
  rw [heavyTailBellmanHarrisLaw_def]
  refine (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr ?_
  have hcomp : ((fun r : ℕ × List ℕ ↦ g r.2.length) ∘
      fun p : ℕ × ℕ ↦ (p.1, List.replicate p.2 p.1)) = fun p : ℕ × ℕ ↦ g p.2 := by
    ext p; simp
  rw [hcomp]
  exact (integrable_binaryOffspring g).comp_snd heavyTailLifespanMeasure

private theorem integral_offspringFun_heavyTailBellmanHarrisLaw (g : ℕ → ℝ) :
    (∫ r : ℕ × List ℕ, g r.2.length ∂heavyTailBellmanHarrisLaw) = (g 0 + g 2) / 2 := by
  have := isProbabilityMeasure_binaryOffspring
  rw [heavyTailBellmanHarrisLaw_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hcomp : (fun p : ℕ × ℕ ↦ g (List.replicate p.2 p.1).length) = fun p : ℕ × ℕ ↦ g p.2 := by
    ext p; simp
  rw [hcomp, integral_prod _ ((integrable_binaryOffspring g).comp_snd heavyTailLifespanMeasure)]
  dsimp only
  rw [integral_const, probReal_univ, one_smul,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [hhalf, smul_eq_mul, smul_eq_mul]; ring

/-- `heavyTailBellmanHarrisLaw` satisfies criticality and finite positive variance (1.1). -/
instance instIsCriticalGWOLawHeavyTailBellmanHarrisLaw :
    IsCriticalGWOLaw heavyTailBellmanHarrisLaw where
  integrable_offspringSq := integrable_offspringFun_heavyTailBellmanHarrisLaw (fun n ↦ (n : ℝ) ^ 2)
  offspringMean_eq_one := by
    rw [offspringMean_def, integral_offspringFun_heavyTailBellmanHarrisLaw (fun n ↦ (n : ℝ))]
    norm_num
  offspringHalfVar_pos := by
    rw [offspringHalfVar_def,
      integral_offspringFun_heavyTailBellmanHarrisLaw (fun n ↦ ((n : ℝ) - 1) ^ 2)]
    norm_num

/-- `heavyTailBellmanHarrisLaw` has lifespan tail index $d = 1 > 0$. -/
theorem hasLifespanTailIndex_heavyTailBellmanHarrisLaw :
    HasLifespanTailIndex heavyTailBellmanHarrisLaw 1 := by
  have := isProbabilityMeasure_binaryOffspring
  have htail_eq : ∀ t : ℕ,
      heavyTailBellmanHarrisLaw.real {r : ℕ × List ℕ | t < r.1} =
        heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | t < r.1} := fun t ↦ by
    have h1 : heavyTailBellmanHarrisLaw {r : ℕ × List ℕ | t < r.1} =
        heavyTailLifespanMeasure {L : ℕ | t < L} := by
      rw [heavyTailBellmanHarrisLaw_def,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      have hpre : (fun p : ℕ × ℕ ↦ (p.1, List.replicate p.2 p.1)) ⁻¹'
          {r : ℕ × List ℕ | t < r.1} = {L : ℕ | t < L} ×ˢ Set.univ := by ext ⟨L, n⟩; simp
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    have h2 : heavyTailCriticalGWOLaw {r : ℕ × List ℕ | t < r.1} =
        heavyTailLifespanMeasure {L : ℕ | t < L} := by
      rw [heavyTailCriticalGWOLaw_def]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      have hpre0 : (fun L : ℕ ↦ (L, ([] : List ℕ))) ⁻¹' {r : ℕ × List ℕ | t < r.1} =
          {L : ℕ | t < L} := rfl
      have hpre2 : (fun L : ℕ ↦ (L, [1, 1])) ⁻¹' {r : ℕ × List ℕ | t < r.1} =
          {L : ℕ | t < L} := rfl
      rw [hpre0, hpre2, ← add_mul,
        show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by simp [ENNReal.inv_two_add_inv_two], one_mul]
    rw [Measure.real, Measure.real, h1, h2]
  rw [hasLifespanTailIndex_iff]
  refine ⟨zero_le_one, ?_⟩
  simp_rw [htail_eq]
  exact ((hasLifespanTailIndex_iff _ _).mp hasLifespanTailIndex_heavyTailCriticalGWOLaw).2

/-- Unconditional non-degenerate joint-hypothesis witness for critical Bellman–Harris laws with
positive lifespan tail index $d = 1 > 0$: `heavyTailBellmanHarrisLaw` satisfies
`IsBellmanHarrisLaw`, `IsCriticalGWOLaw`, `HasLifespanTailIndex · 1`, and
`HasFiniteGenerationLength`. -/
theorem exists_critical_bellmanHarris_positive_tail_index :
    ∃ μ : Measure (ℕ × List ℕ),
      IsBellmanHarrisLaw μ ∧
        IsCriticalGWOLaw μ ∧
          HasLifespanTailIndex μ 1 ∧
            HasFiniteGenerationLength μ :=
  ⟨heavyTailBellmanHarrisLaw, isBellmanHarrisLaw_heavyTailBellmanHarrisLaw, inferInstance,
    hasLifespanTailIndex_heavyTailBellmanHarrisLaw,
    isBellmanHarrisLaw_heavyTailBellmanHarrisLaw.hasFiniteGenerationLength
      hasLifespanTailIndex_heavyTailBellmanHarrisLaw⟩

/-- `binaryCriticalGWLaw` is also a Bellman–Harris life law (with constant lifespan $L \equiv 1$
and $d = 0$). -/
theorem isBellmanHarrisLaw_binaryCriticalGWLaw :
    IsBellmanHarrisLaw binaryCriticalGWLaw := by
  rw [isBellmanHarrisLaw_iff]
  refine ⟨isSevastyanovLaw_binaryCriticalGWLaw, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  have hae : (fun r : ℕ × List ℕ ↦ r.1) =ᵐ[binaryCriticalGWLaw] fun _ ↦ (1 : ℕ) := by
    rw [Filter.EventuallyEq, ae_iff, binaryCriticalGWLaw_def]; simp
  have hae_prod : (fun r : ℕ × List ℕ ↦ (r.1, r.2.length)) =ᵐ[binaryCriticalGWLaw]
      fun r : ℕ × List ℕ ↦ (1, r.2.length) :=
    hae.mono fun r hr ↦ by simp [hr]
  rw [Measure.map_congr hae_prod, Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hcomp : (fun r : ℕ × List ℕ ↦ (1, r.2.length)) =
      (fun n : ℕ ↦ (1, n)) ∘ (fun r : ℕ × List ℕ ↦ r.2.length) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

end Papers.arxiv_2111_04274
