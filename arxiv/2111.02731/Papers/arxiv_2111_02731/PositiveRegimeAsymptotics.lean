module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2111_02731.AsymptoticHelpers
public import Papers.arxiv_2111_02731.SamplingModels

/-!
# Positive-Regime PGF Continuity & Block Count Limit (`arXiv:2111.02731v1`, Section 2)

This module formalizes the foundational positive-regime ($\alpha \in (0, 1)$, $z > 0$) weak
convergence tools and the block-count limit of Dolera and Favaro (`arXiv:2111.02731v1`, Section 2):

1. **PGF continuity on $\mathbb{N}$ (`tendsto_pmf_of_tendsto_pgf_Ioo`)**:
   pointwise convergence of probability generating functions on $(0, 1)$ implies pointwise
   convergence of probability mass functions on $\mathbb{N}$.
2. **Normalizing polynomial asymptotic (`tendsto_nbNormalizer_div_exp_mul_ascPochhammer`) &
   Theorem 1 (i) block count limit (`tendsto_nbBlockCount_pos`)**:
   for $\alpha \in (0, 1)$ and $z > 0$, as $n \to \infty$,
   $$K(\alpha, z, n) \stackrel{w}{\longrightarrow} 1 + P_z.$$
3. **Carleman determinacy (`isMomentDeterminate_poissonMeasure_map_natCast`) &
   Finset-supported integration helpers (`integrable_of_finset_support`,
   `integral_eq_sum_of_finset_support`)**:
   reusable moment-determinacy and discrete expectation tools used in `PositiveRegimeLimits` and
   `NegativeRegimeLimits`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

@[expose] public section

/-! ### 1. Discrete PGF-to-PMF Convergence & Falling-Factorial Moment Convergence -/

/-- Pointwise convergence of probability generating functions on $(0, 1)$ implies pointwise
convergence of probability mass functions on $\mathbb{N}$. -/
theorem tendsto_pmf_of_tendsto_pgf_Ioo {p : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (hp_nn : ∀ n k, 0 ≤ p n k) (hp_sum : ∀ n, HasSum (p n) 1)
    (hq_nn : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1)
    (hpgf : ∀ s : ℝ, 0 < s → s < 1 →
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, p n k * s ^ k) atTop
        (𝓝 (∑' k : ℕ, q k * s ^ k))) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ p n k) atTop (𝓝 (q k)) := by
  have hsum_le_one_p : ∀ n : ℕ, ∀ s : Finset ℕ, ∑ k ∈ s, p n k ≤ 1 := by
    intro n s
    rw [← (hp_sum n).tsum_eq]
    exact (hp_sum n).summable.sum_le_tsum s fun k _ ↦ hp_nn n k
  have hsum_le_one_q : ∀ s : Finset ℕ, ∑ k ∈ s, q k ≤ 1 := by
    intro s
    rw [← hq_sum.tsum_eq]
    exact hq_sum.summable.sum_le_tsum s fun k _ ↦ hq_nn k
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [Metric.tendsto_nhds]
    intro ε hε
    let s : ℝ := min ((1 : ℝ) / 2) (ε / 4)
    have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hs_le : s ≤ ε / 4 := min_le_right _ _
    have hsk_pos : 0 < s ^ (k + 1) := pow_pos hs0 (k + 1)
    have hev_pgf : ∀ᶠ n : ℕ in atTop,
        |(∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)| < (ε / 4) * s ^ (k + 1) := by
      have ht := Metric.tendsto_nhds.mp (hpgf s hs0 hs1) ((ε / 4) * s ^ (k + 1)) (by positivity)
      filter_upwards [ht] with n hn
      simpa [Real.dist_eq] using hn
    have hev_prev : ∀ᶠ n : ℕ in atTop,
        ∀ j ∈ Finset.range k,
          |p n j - q j| < (ε / (4 * ((k : ℝ) + 1))) * s ^ (k + 1 - j) := by
      rw [eventually_all_finset]
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hpow_pos : 0 < s ^ (k + 1 - j) := pow_pos hs0 _
      have ht := Metric.tendsto_nhds.mp (ih j hjk)
        ((ε / (4 * ((k : ℝ) + 1))) * s ^ (k + 1 - j)) (by positivity)
      filter_upwards [ht] with n hn
      simpa [Real.dist_eq] using hn
    filter_upwards [hev_pgf, hev_prev] with n hn_pgf hn_prev
    have hp_s_summ : Summable (fun j : ℕ ↦ p n j * s ^ j) := by
      refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp_nn n j) (pow_nonneg hs0.le j))
        (fun j ↦ mul_le_of_le_one_right (hp_nn n j) (pow_le_one₀ hs0.le hs1.le))
        (hp_sum n).summable
    have hq_s_summ : Summable (fun j : ℕ ↦ q j * s ^ j) := by
      refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hq_nn j) (pow_nonneg hs0.le j))
        (fun j ↦ mul_le_of_le_one_right (hq_nn j) (pow_le_one₀ hs0.le hs1.le))
        hq_sum.summable
    have hp_split := hp_s_summ.sum_add_tsum_nat_add (k + 1)
    have hq_split := hq_s_summ.sum_add_tsum_nat_add (k + 1)
    have hp_tail_bound :
        (∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) ≤ s ^ (k + 1) := by
      have hterm : ∀ m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1)) ≤
          s ^ (k + 1) * p n (m + (k + 1)) := by
        intro m
        rw [pow_add, mul_comm (s ^ m) (s ^ (k + 1))]
        have h1 : s ^ m ≤ 1 := pow_le_one₀ hs0.le hs1.le
        calc
          p n (m + (k + 1)) * (s ^ (k + 1) * s ^ m)
            ≤ p n (m + (k + 1)) * (s ^ (k + 1) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsk_pos.le) (hp_nn n _)
          _ = s ^ (k + 1) * p n (m + (k + 1)) := by ring
      have hsumm_shift : Summable (fun m : ℕ ↦ p n (m + (k + 1))) :=
        (_root_.summable_nat_add_iff (k + 1)).mpr (hp_sum n).summable
      have htsum_le : (∑' m : ℕ, p n (m + (k + 1))) ≤ 1 := by
        have hsp := (hp_sum n).summable.sum_add_tsum_nat_add (k + 1)
        rw [(hp_sum n).tsum_eq] at hsp
        have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), p n j :=
          Finset.sum_nonneg fun j _ ↦ hp_nn n j
        linarith
      calc
        ∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))
          ≤ ∑' m : ℕ, s ^ (k + 1) * p n (m + (k + 1)) :=
            Summable.tsum_le_tsum hterm ((_root_.summable_nat_add_iff (k + 1)).mpr hp_s_summ)
              (hsumm_shift.mul_left _)
        _ = s ^ (k + 1) * ∑' m : ℕ, p n (m + (k + 1)) := tsum_mul_left
        _ ≤ s ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left htsum_le hsk_pos.le
        _ = s ^ (k + 1) := mul_one _
    have hq_tail_bound :
        (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1))) ≤ s ^ (k + 1) := by
      have hterm : ∀ m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)) ≤
          s ^ (k + 1) * q (m + (k + 1)) := by
        intro m
        rw [pow_add, mul_comm (s ^ m) (s ^ (k + 1))]
        have h1 : s ^ m ≤ 1 := pow_le_one₀ hs0.le hs1.le
        calc
          q (m + (k + 1)) * (s ^ (k + 1) * s ^ m)
            ≤ q (m + (k + 1)) * (s ^ (k + 1) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsk_pos.le) (hq_nn _)
          _ = s ^ (k + 1) * q (m + (k + 1)) := by ring
      have hsumm_shift : Summable (fun m : ℕ ↦ q (m + (k + 1))) :=
        (_root_.summable_nat_add_iff (k + 1)).mpr hq_sum.summable
      have htsum_le : (∑' m : ℕ, q (m + (k + 1))) ≤ 1 := by
        have hsp := hq_sum.summable.sum_add_tsum_nat_add (k + 1)
        rw [hq_sum.tsum_eq] at hsp
        have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), q j :=
          Finset.sum_nonneg fun j _ ↦ hq_nn j
        linarith
      calc
        ∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1))
          ≤ ∑' m : ℕ, s ^ (k + 1) * q (m + (k + 1)) :=
            Summable.tsum_le_tsum hterm ((_root_.summable_nat_add_iff (k + 1)).mpr hq_s_summ)
              (hsumm_shift.mul_left _)
        _ = s ^ (k + 1) * ∑' m : ℕ, q (m + (k + 1)) := tsum_mul_left
        _ ≤ s ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left htsum_le hsk_pos.le
        _ = s ^ (k + 1) := mul_one _
    have hdiff_id :
        (p n k - q k) * s ^ k =
          ((∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)) -
            (∑ j ∈ Finset.range k, (p n j - q j) * s ^ j) -
            ((∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
              (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)))) := by
      rw [← hp_split, ← hq_split, Finset.sum_range_succ, Finset.sum_range_succ]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have hprev_sum_le :
        |∑ j ∈ Finset.range k, (p n j - q j) * s ^ j| ≤ (ε / 4) * s ^ (k + 1) := by
      calc
        |∑ j ∈ Finset.range k, (p n j - q j) * s ^ j|
          ≤ ∑ j ∈ Finset.range k, |(p n j - q j) * s ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range k, (ε / (4 * ((k : ℝ) + 1))) * s ^ (k + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j < k := Finset.mem_range.mp hj
            rw [abs_mul, abs_of_pos (pow_pos hs0 j)]
            have hjp := hn_prev j hj
            have hpow_eq : s ^ (k + 1 - j) * s ^ j = s ^ (k + 1) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            calc
              |p n j - q j| * s ^ j
                ≤ ((ε / (4 * ((k : ℝ) + 1))) * s ^ (k + 1 - j)) * s ^ j :=
                  mul_le_mul_of_nonneg_right hjp.le (pow_nonneg hs0.le j)
              _ = (ε / (4 * ((k : ℝ) + 1))) * s ^ (k + 1) := by rw [mul_assoc, hpow_eq]
        _ = ((k : ℝ) / ((k : ℝ) + 1)) * ((ε / 4) * s ^ (k + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1_ne]
        _ ≤ 1 * ((ε / 4) * s ^ (k + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]
            linarith
        _ = (ε / 4) * s ^ (k + 1) := one_mul _
    have hp_tail_nn : 0 ≤ ∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1)) :=
      tsum_nonneg fun m ↦ mul_nonneg (hp_nn n _) (pow_nonneg hs0.le _)
    have hq_tail_nn : 0 ≤ ∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)) :=
      tsum_nonneg fun m ↦ mul_nonneg (hq_nn _) (pow_nonneg hs0.le _)
    have htail_diff_le :
        |(∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
            (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)))| ≤ s ^ (k + 1) := by
      rw [abs_le]
      constructor <;> linarith
    have habs_prod : |p n k - q k| * s ^ k < ε * s ^ k := by
      have hpos_sk : 0 < s ^ k := pow_pos hs0 k
      have habs_sk : |s ^ k| = s ^ k := abs_of_pos hpos_sk
      calc
        |p n k - q k| * s ^ k = |p n k - q k| * |s ^ k| := by rw [habs_sk]
        _ = |(p n k - q k) * s ^ k| := (abs_mul _ _).symm
        _ = |((∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)) -
              (∑ j ∈ Finset.range k, (p n j - q j) * s ^ j) -
              ((∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
                (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1))))| := by rw [hdiff_id]
        _ ≤ |(∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)| +
              |∑ j ∈ Finset.range k, (p n j - q j) * s ^ j| +
              |(∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
                (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)))| := by
            calc
              |((∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)) -
                  (∑ j ∈ Finset.range k, (p n j - q j) * s ^ j) -
                  ((∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
                    (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1))))|
                ≤ |((∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)) -
                    (∑ j ∈ Finset.range k, (p n j - q j) * s ^ j)| +
                  |(∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
                    (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)))| := abs_sub _ _
              _ ≤ |(∑' j : ℕ, p n j * s ^ j) - (∑' j : ℕ, q j * s ^ j)| +
                  |∑ j ∈ Finset.range k, (p n j - q j) * s ^ j| +
                  |(∑' m : ℕ, p n (m + (k + 1)) * s ^ (m + (k + 1))) -
                    (∑' m : ℕ, q (m + (k + 1)) * s ^ (m + (k + 1)))| := by
                  gcongr
                  exact abs_sub _ _
        _ < (ε / 4) * s ^ (k + 1) + (ε / 4) * s ^ (k + 1) + s ^ (k + 1) := by linarith
        _ < ε * s ^ k := by
            rw [pow_succ' s k]
            have hstep1 : (ε / 4) * (s * s ^ k) + (ε / 4) * (s * s ^ k) + s * s ^ k =
                ((ε / 2 + 1) * s) * s ^ k := by ring
            rw [hstep1]
            refine mul_lt_mul_of_pos_right ?_ hpos_sk
            nlinarith
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_right habs_prod (pow_nonneg hs0.le k)

/-- A weighted sum of Dirac measures on $\mathbb{N}$ with nonnegative summable-to-one weights
is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_sum_dirac_natCast {q : ℕ → ℝ}
    (hq_nn : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1) :
    IsProbabilityMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ)) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hq_nn hq_sum.summable, hq_sum.tsum_eq, ENNReal.ofReal_one]

/-- Weak convergence in `ProbabilityMeasure ℝ` of pushed-forward discrete probability laws on
$\mathbb{N}$ from pointwise PMF convergence on $\mathbb{N}$. -/
theorem tendsto_map_natCast_of_tendsto_pmf {p : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (hp_nn : ∀ n k, 0 ≤ p n k) (hp_sum : ∀ n, HasSum (p n) 1)
    (hq_nn : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1)
    (hp_prob : ∀ n : ℕ, IsProbabilityMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ)))
    (hq_prob : IsProbabilityMeasure
      (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ)))
    (hpmf : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ p n k) atTop (𝓝 (q k))) :
    Tendsto (fun n : ℕ ↦
      (⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ),
        hp_prob n⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ),
          hq_prob⟩) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  let C : ℝ := M + |F 0|
  have hF_abs : ∀ x : ℝ, |F x| ≤ C := by
    intro x
    have hx := hF_bdd x 0
    rw [Real.dist_eq] at hx
    have htri : |F x| ≤ |F x - F 0| + |F 0| := by simpa using abs_add_le (F x - F 0) (F 0)
    dsimp only [C]
    linarith
  have hint_p : ∀ n : ℕ,
      (∫ x : ℝ, F x ∂(⟨Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ), hp_prob n⟩ : ProbabilityMeasure ℝ)) =
      ∑' k : ℕ, p n k * F (k : ℝ) := by
    intro n
    have : IsProbabilityMeasure
        (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ)) := hp_prob n
    change (∫ x : ℝ, F x ∂(Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ))) = _
    rw [integral_sum_measure]
    · refine tsum_congr fun k ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp_nn n k), smul_eq_mul]
    · exact Integrable.of_bound hF_lip.continuous.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hF_abs x)
  have hint_q :
      (∫ x : ℝ, F x ∂(⟨Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (q k) • Measure.dirac (k : ℝ), hq_prob⟩ : ProbabilityMeasure ℝ)) =
      ∑' k : ℕ, q k * F (k : ℝ) := by
    have : IsProbabilityMeasure
        (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ)) := hq_prob
    change (∫ x : ℝ, F x ∂(Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (q k) • Measure.dirac (k : ℝ))) = _
    rw [integral_sum_measure]
    · refine tsum_congr fun k ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq_nn k), smul_eq_mul]
    · exact Integrable.of_bound hF_lip.continuous.aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hF_abs x)
  change Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, F x ∂(⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ),
        hp_prob n⟩ : ProbabilityMeasure ℝ))
    atTop
    (𝓝 (∫ x : ℝ, F x ∂(⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ),
      hq_prob⟩ : ProbabilityMeasure ℝ)))
  rw [hint_q]
  suffices hlim : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, p n k * F (k : ℝ)) atTop
      (𝓝 (∑' k : ℕ, q k * F (k : ℝ))) from
    hlim.congr' (Eventually.of_forall fun n ↦ (hint_p n).symm)
  have hsumm_neg : ∀ n : ℕ, Summable (fun k : ℕ ↦ max 0 (q k - p n k)) := by
    intro n
    refine Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _) (fun k ↦ ?_) hq_sum.summable
    exact max_le (hq_nn k) (by linarith [hp_nn n k])
  have hscheffe_neg :
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, max 0 (q k - p n k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_lim : Tendsto (fun K : ℕ ↦ 1 - ∑ k ∈ Finset.range K, q k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq_sum.tendsto_sum_nat
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
    have hK_bound : 1 - ∑ k ∈ Finset.range K, q k < ε / 2 := by
      have h1 := hK K (le_refl K)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
      · exact h1
      · have hle : ∑ k ∈ Finset.range K, q k ≤ ∑' k : ℕ, q k :=
          hq_sum.summable.sum_le_tsum (Finset.range K) (fun k _ ↦ hq_nn k)
        linarith [hq_sum.tsum_eq]
    have hfin_lim :
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K, max 0 (q k - p n k)) atTop (𝓝 0) := by
      have hterm_lim : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ max 0 (q k - p n k)) atTop (𝓝 0) := by
        intro k
        have hsub : Tendsto (fun n : ℕ ↦ q k - p n k) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := q k)).sub (hpmf k)
        simpa [Function.comp_def] using
          ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp hsub
      induction (Finset.range K) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hterm_lim a).add ih
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfin_n : ∑ k ∈ Finset.range K, max 0 (q k - p n k) < ε / 2 := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)] at h1
      exact h1
    have htail_n :
        (∑' k : ℕ, max 0 (q (k + K) - p n (k + K))) ≤ 1 - ∑ k ∈ Finset.range K, q k := by
      have h1 : (∑' k : ℕ, max 0 (q (k + K) - p n (k + K))) ≤ ∑' k : ℕ, q (k + K) := by
        refine Summable.tsum_le_tsum (fun k ↦ max_le (hq_nn _) (by linarith [hp_nn n (k + K)]))
          ((hsumm_neg n).comp_injective (add_left_injective K))
          (hq_sum.summable.comp_injective (add_left_injective K))
      have h2 := hq_sum.summable.sum_add_tsum_nat_add K
      rw [hq_sum.tsum_eq] at h2
      linarith
    have hsplit := (hsumm_neg n).sum_add_tsum_nat_add K
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ le_max_left _ _)]
    linarith
  have hscheffe_l1 :
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, |p n k - q k|) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        (∑' k : ℕ, |p n k - q k|) = 2 * ∑' k : ℕ, max 0 (q k - p n k) := by
      intro n
      have hsumm_diff : Summable (fun k : ℕ ↦ p n k - q k) :=
        (hp_sum n).summable.sub hq_sum.summable
      have hpt : (fun k : ℕ ↦ |p n k - q k|) =
          fun k : ℕ ↦ (p n k - q k) + 2 * max 0 (q k - p n k) := by
        ext k
        rcases le_total (p n k) (q k) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_left (sub_nonpos.mpr hge)]
          ring
      rw [hpt, hsumm_diff.tsum_add ((hsumm_neg n).mul_left 2),
        (hp_sum n).summable.tsum_sub hq_sum.summable,
        (hp_sum n).tsum_eq, hq_sum.tsum_eq, sub_self, zero_add, tsum_mul_left]
    simp_rw [heq]
    simpa using hscheffe_neg.const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using hscheffe_l1.const_mul C))
  rw [Real.norm_eq_abs]
  have hsumm_pf : Summable (fun k : ℕ ↦ p n k * F (k : ℝ)) := by
    refine Summable.of_norm_bounded ((hp_sum n).summable.mul_right C) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n k)]
    exact mul_le_mul_of_nonneg_left (hF_abs _) (hp_nn n k)
  have hsumm_qf : Summable (fun k : ℕ ↦ q k * F (k : ℝ)) := by
    refine Summable.of_norm_bounded (hq_sum.summable.mul_right C) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn k)]
    exact mul_le_mul_of_nonneg_left (hF_abs _) (hq_nn k)
  have hsumm_abs : Summable (fun k : ℕ ↦ |p n k - q k|) :=
    ((hp_sum n).summable.sub hq_sum.summable).abs
  calc
    |(∑' k : ℕ, p n k * F (k : ℝ)) - ∑' k : ℕ, q k * F (k : ℝ)|
      = ‖∑' k : ℕ, (p n k * F (k : ℝ) - q k * F (k : ℝ))‖ := by
          rw [← hsumm_pf.tsum_sub hsumm_qf, Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, ‖p n k * F (k : ℝ) - q k * F (k : ℝ)‖ :=
          norm_tsum_le_tsum_norm (hsumm_pf.sub hsumm_qf).norm
    _ ≤ ∑' k : ℕ, C * |p n k - q k| := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsumm_pf.sub hsumm_qf).norm
            (hsumm_abs.mul_left C)
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hF_abs _) (abs_nonneg _)
    _ = C * ∑' k : ℕ, |p n k - q k| := tsum_mul_left

/-! ### 2. Theorem 1 (i): Positive-Regime Limits for NB-CPSM -/

/-- Pushforward of a discrete probability measure under any function is a probability measure. -/
theorem isProbabilityMeasure_map_of_discrete {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) (f : α → β) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hμ

private lemma ascPochhammer_eval_neg_alpha_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (ascPochhammer ℝ n).eval (-α) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hpos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (-α + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith)
  exact mul_ne_zero (by linarith) (hpos m).ne'

/-- Leading asymptotic of the NB-CPSM normalizing polynomial in the positive regime
$\alpha \in (0, 1),\, t > 0$ (`main.tex`, lines 250–278):
$$\lim_{n \to \infty} \frac{\sum_{j=0}^n \mathscr{C}(n, j; \alpha)\, t^j}{e^t (-\alpha)_{(n)}}
  = -t.$$ -/
theorem tendsto_nbNormalizer_div_exp_mul_ascPochhammer {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦
      nbNormalizer α t n / (Real.exp t * (ascPochhammer ℝ n).eval (-α)))
      atTop (𝓝 (-t)) := by
  have hlim1 : Tendsto (fun n : ℕ ↦ (-t) * Real.regularizedUpperGamma (n : ℝ) t)
      atTop (𝓝 (-t)) := by
    simpa using (tendsto_regularizedUpperGamma_nat_atTop ht.le).const_mul (-t)
  have hlim2 := tendsto_sum_ascPochhammer_tail_zero hα0 hα1 t
  have hsum_lim :
      Tendsto (fun n : ℕ ↦
        (-t) * Real.regularizedUpperGamma (n : ℝ) t +
          ∑ i ∈ Finset.Icc 2 n,
            (-1 : ℝ) ^ i * ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
              (ascPochhammer ℝ n).eval (-α)) *
              Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (t ^ i / (i ! : ℝ)))
        atTop (𝓝 (-t)) := by
    simpa using hlim1.add hlim2
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpoch_ne : (ascPochhammer ℝ n).eval (-α) ≠ 0 :=
    ascPochhammer_eval_neg_alpha_ne_zero hα0 hα1 hn
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  rw [nbNormalizer_eq_sum_Icc hn,
    sum_genFactCoeff_mul_pow_eq_sum_regularizedUpperGamma hn α t ht.le]
  have hico1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hico1, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
  have hico2 : Finset.Ico (1 + 1) (n + 1) = Finset.Icc 2 n := rfl
  rw [hico2]
  have hfirst :
      (-1 : ℝ) ^ 1 * (ascPochhammer ℝ n).eval (-((1 : ℕ) : ℝ) * α) * Real.exp t *
          (t ^ 1 / (1 ! : ℝ)) * Real.regularizedUpperGamma (n - 1 + 1 : ℕ) t =
        (Real.exp t * (ascPochhammer ℝ n).eval (-α)) *
          ((-t) * Real.regularizedUpperGamma (n : ℝ) t) := by
    have hn_sub : n - 1 + 1 = n := by omega
    rw [hn_sub]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    ring_nf
  have htail :
      (∑ i ∈ Finset.Icc 2 n,
        (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * Real.exp t *
          (t ^ i / (i ! : ℝ)) * Real.regularizedUpperGamma (n - i + 1 : ℕ) t) =
        (Real.exp t * (ascPochhammer ℝ n).eval (-α)) *
          ∑ i ∈ Finset.Icc 2 n,
            (-1 : ℝ) ^ i * ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
              (ascPochhammer ℝ n).eval (-α)) *
              Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (t ^ i / (i ! : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hpoch_ne]
  rw [hfirst, htail, ← mul_add, mul_div_cancel_left₀ _ (mul_ne_zero hexp_ne hpoch_ne)]

private lemma map_natCast_sum_dirac (w : ℕ → ℝ) :
    (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac k).map
        (Nat.cast : ℕ → ℝ) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (k : ℝ) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) hA,
    Measure.sum_apply _ ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) hA),
    Measure.sum_apply _ hA]
  refine tsum_congr fun k ↦ ?_
  simp only [smul_apply,
    Measure.dirac_apply' _ ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) hA),
    Measure.dirac_apply' _ hA, smul_eq_mul]
  rfl

/-- **Theorem 1 (i), block count** (`main.tex`): for $\alpha \in (0, 1)$ and
$z > 0$, the NB-CPSM block count $K(\alpha, z, n)$ converges weakly in `ProbabilityMeasure ℝ` as
$n \to \infty$ to $1 + P_z$ where $P_z \sim \mathrm{Poisson}(z)$. -/
theorem tendsto_nbBlockCount_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (⟨(nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_nbSamplingMeasure
              (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
              (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne') _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨(ProbabilityTheory.poissonMeasure (Real.toNNReal z)).map
            (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (inferInstance : IsProbabilityMeasure
              (ProbabilityTheory.poissonMeasure (Real.toNNReal z))) _⟩ :
          ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨(ProbabilityTheory.poissonMeasure (Real.toNNReal z)).map
            (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (inferInstance : IsProbabilityMeasure
              (ProbabilityTheory.poissonMeasure (Real.toNNReal z))) _⟩) := by
  let p : ℕ → ℕ → ℝ := fun n k ↦
    if 1 ≤ n then
      ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x
    else
      if k = 0 then 0 else Real.exp (-z) * (z ^ (k - 1) / (((k - 1)! : ℝ)))
  let q : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else Real.exp (-z) * (z ^ (k - 1) / (((k - 1)! : ℝ)))
  have hp_nn : ∀ n k, 0 ≤ p n k := by
    intro n k
    dsimp only [p]
    split_ifs with hn hk0
    · exact Finset.sum_nonneg fun x _ ↦ nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x
    · exact le_rfl
    · positivity
  have hq_nn : ∀ k, 0 ≤ q k := by
    intro k
    dsimp only [q]
    split_ifs <;> positivity
  have hq_sum : HasSum q 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, q, ite_true, sub_zero, Nat.add_sub_cancel]
    have hne1 : ∀ k : ℕ, k + 1 ≠ 0 := fun k ↦ Nat.succ_ne_zero k
    have hfun : (fun k : ℕ ↦ if k + 1 = 0 then (0 : ℝ) else
        Real.exp (-z) * (z ^ k / (k ! : ℝ))) =
        fun k : ℕ ↦ Real.exp (-z) * (z ^ k / (k ! : ℝ)) := by
      ext k; exact ite_eq_right (hne1 k)
    rw [hfun]
    convert (NormedSpace.expSeries_div_hasSum_exp z).mul_left (Real.exp (-z)) using 1
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp_sum : ∀ n, HasSum (p n) 1 := by
    intro n
    by_cases hn : 1 ≤ n
    · have hsupp : ∀ k : ℕ, k ∉ Finset.range (n + 1) → p n k = 0 := by
        intro k hk
        dsimp only [p]
        rw [ite_eq_left hn]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hmem := mem_freqVecsWithBlocks_iff.mp hx
        have hle := blockCount_le_of_mem_freqVecs (mem_freqVecs_iff.mpr hmem.1)
        have hnot : ¬ k < n + 1 := Finset.mem_range.not.mp hk
        omega
      have hfin_sum : ∑ k ∈ Finset.range (n + 1), p n k = 1 := by
        dsimp only [p]
        simp_rw [ite_eq_left hn]
        rw [← sum_freqVecs_eq_sum_range]
        exact sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
      rw [← hfin_sum]
      exact hasSum_sum_of_ne_finset_zero hsupp
    · have hfun : p n = q := by
        ext k; dsimp only [p, q]; rw [ite_eq_right hn]
      rwa [hfun]
  have hpgf : ∀ s : ℝ, 0 < s → s < 1 →
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, p n k * s ^ k) atTop
        (𝓝 (∑' k : ℕ, q k * s ^ k)) := by
    intro s hs0 hs1
    have hq_pgf : (∑' k : ℕ, q k * s ^ k) = s * Real.exp (z * (s - 1)) := by
      have hhs_q : HasSum (fun k : ℕ ↦ q k * s ^ k) (s * Real.exp (z * (s - 1))) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, q, ite_true, zero_mul, sub_zero, Nat.add_sub_cancel]
        have hfun : (fun k : ℕ ↦ (if k + 1 = 0 then (0 : ℝ) else
            Real.exp (-z) * (z ^ k / (k ! : ℝ))) * s ^ (k + 1)) =
            fun k : ℕ ↦ (s * Real.exp (-z)) * ((z * s) ^ k / (k ! : ℝ)) := by
          ext k
          rw [ite_eq_right (Nat.succ_ne_zero k), pow_succ', mul_pow]
          ring
        rw [hfun]
        convert (NormedSpace.expSeries_div_hasSum_exp (z * s)).mul_left (s * Real.exp (-z)) using 1
        rw [← Real.exp_eq_exp_ℝ]
        calc s * Real.exp (z * (s - 1))
          _ = s * Real.exp (-z + z * s) := by congr 2; ring
          _ = s * (Real.exp (-z) * Real.exp (z * s)) := by rw [Real.exp_add]
          _ = s * Real.exp (-z) * Real.exp (z * s) := by ring
      exact hhs_q.tsum_eq
    rw [hq_pgf]
    have hnum := tendsto_nbNormalizer_div_exp_mul_ascPochhammer hα0 hα1 (mul_pos hs0 hz)
    have hden := tendsto_nbNormalizer_div_exp_mul_ascPochhammer hα0 hα1 hz
    have hquot :
        Tendsto (fun n : ℕ ↦
          Real.exp (z * (s - 1)) *
            ((nbNormalizer α (s * z) n / (Real.exp (s * z) * (ascPochhammer ℝ n).eval (-α))) /
              (nbNormalizer α z n / (Real.exp z * (ascPochhammer ℝ n).eval (-α)))))
          atTop (𝓝 (s * Real.exp (z * (s - 1)))) := by
      have hdiv := hnum.div hden (by linarith : -z ≠ 0)
      have hmul := hdiv.const_mul (Real.exp (z * (s - 1)))
      have hval : Real.exp (z * (s - 1)) * (-(s * z) / -z) = s * Real.exp (z * (s - 1)) := by
        field_simp [hz.ne']
      rwa [hval] at hmul
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpoch_ne : (ascPochhammer ℝ n).eval (-α) ≠ 0 :=
      ascPochhammer_eval_neg_alpha_ne_zero hα0 hα1 hn
    have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
    have hn_fac_ne : (n ! : ℝ) ≠ 0 := by positivity
    have hp_tsum : (∑' k : ℕ, p n k * s ^ k) =
        nbNormalizer α (s * z) n / nbNormalizer α z n := by
      have hsupp : ∀ k : ℕ, k ∉ Finset.range (n + 1) → p n k * s ^ k = 0 := by
        intro k hk
        dsimp only [p]
        rw [ite_eq_left hn]
        have hzero : ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hmem := mem_freqVecsWithBlocks_iff.mp hx
          have hle := blockCount_le_of_mem_freqVecs (mem_freqVecs_iff.mpr hmem.1)
          have hnot : ¬ k < n + 1 := Finset.mem_range.not.mp hk
          omega
        rw [hzero, zero_mul]
      rw [tsum_eq_sum hsupp]
      dsimp only [p]
      simp_rw [ite_eq_left hn, Finset.sum_mul]
      have hre :
          (∑ k ∈ Finset.range (n + 1),
            ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x * s ^ k) =
          ∑ x ∈ freqVecs n, nbSamplingProb α z n x * s ^ (blockCount x) := by
        rw [sum_freqVecs_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(mem_freqVecsWithBlocks_iff.mp hx).2]
      rw [hre]
      have hterm :
          (∑ x ∈ freqVecs n, nbSamplingProb α z n x * s ^ (blockCount x)) =
            ((n ! : ℝ) / nbNormalizer α z n) *
              ∑ x ∈ freqVecs n, (s * z) ^ (blockCount x) * epBlockWeight α x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [nbSamplingProb_def, ite_eq_left hx, mul_pow]
        ring
      rw [hterm, sum_freqVecs_pow_mul_epBlockWeight]
      field_simp [hB_ne, hn_fac_ne]
    rw [hp_tsum]
    have hexp_ratio : Real.exp (z * (s - 1)) = Real.exp (s * z) / Real.exp z := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp_ratio]
    field_simp [Real.exp_ne_zero (s * z), Real.exp_ne_zero z, hpoch_ne, hB_ne]
  have hpmf := tendsto_pmf_of_tendsto_pgf_Ioo hp_nn hp_sum hq_nn hq_sum hpgf
  have htend_sum := tendsto_map_natCast_of_tendsto_pmf hp_nn hp_sum hq_nn hq_sum
    (fun n ↦ isProbabilityMeasure_sum_dirac_natCast (hp_nn n) (hp_sum n))
    (isProbabilityMeasure_sum_dirac_natCast hq_nn hq_sum) hpmf
  have hmeas_q :
      (⟨(ProbabilityTheory.poissonMeasure (Real.toNNReal z)).map
          (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)),
        isProbabilityMeasure_map_of_discrete _
          (inferInstance : IsProbabilityMeasure
            (ProbabilityTheory.poissonMeasure (Real.toNNReal z))) _⟩ : ProbabilityMeasure ℝ) =
      ⟨Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ),
        isProbabilityMeasure_sum_dirac_natCast hq_nn hq_sum⟩ := by
    apply Subtype.ext
    change (ProbabilityTheory.poissonMeasure (Real.toNNReal z)).map
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac (k : ℝ)
    have hcomp : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ (fun k : ℕ ↦ k + 1) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hnat :
        (ProbabilityTheory.poissonMeasure (Real.toNNReal z)).map (fun k : ℕ ↦ k + 1) =
          Measure.sum fun k : ℕ ↦ ENNReal.ofReal (q k) • Measure.dirac k := by
      refine Measure.ext_of_singleton fun k ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
      · simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
          indicator_singleton, Pi.one_apply, smul_eq_mul]
        cases k with
        | zero =>
          have hemp : (fun m : ℕ ↦ m + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by ext m; simp
          simp [hemp, q]
        | succ k =>
          have hpre : (fun m : ℕ ↦ m + 1) ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext m; simp
          rw [hpre, ProbabilityTheory.poissonMeasure_singleton]
          simp [q, Real.coe_toNNReal z hz.le, div_eq_mul_inv, mul_assoc]
      · intro j hj
        simp [hj]
    rw [hnat, map_natCast_sum_dirac q]
  rw [← hmeas_q] at htend_sum
  refine htend_sum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [dite_eq_left hn]
  apply Subtype.ext
  symm
  change (nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)) =
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac (k : ℝ)
  have hcomp : (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ blockCount := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hnat :
      (nbSamplingMeasure α z n).map blockCount =
        Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p n k) • Measure.dirac k := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
      Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
        indicator_singleton, Pi.one_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      rw [nbSamplingMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
      have hsupp :
          (∑' x : Fin n → ℕ, (ENNReal.ofReal (nbSamplingProb α z n x) • Measure.dirac x)
            (blockCount ⁻¹' {k})) =
          ∑ x ∈ freqVecsWithBlocks n k, ENNReal.ofReal (nbSamplingProb α z n x) := by
        rw [tsum_eq_sum (s := freqVecsWithBlocks n k)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hbc : blockCount x = k := (mem_freqVecsWithBlocks_iff.mp hx).2
          simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hbc]
        · intro x hx
          simp only [mem_freqVecsWithBlocks_iff, not_and] at hx
          by_cases hxf : x ∈ freqVecs n
          · have hbc : blockCount x ≠ k := hx (mem_freqVecs_iff.mp hxf)
            simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hbc]
          · rw [nbSamplingProb_of_not_mem hxf, ENNReal.ofReal_zero, zero_smul, FunLike.coe_zero,
              Pi.zero_apply]
      rw [hsupp, ← ENNReal.ofReal_sum_of_nonneg
        (fun x _ ↦ nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x)]
      dsimp only [p]
      rw [ite_eq_left hn]
    · intro j hj
      simp [hj]
  rw [hnat, map_natCast_sum_dirac (p n)]

/-- Carleman moment determinacy of the real-valued Poisson law `(poissonMeasure r).map Nat.cast`
for every rate `r : ℝ≥0`. -/
theorem isMomentDeterminate_poissonMeasure_map_natCast (r : ℝ≥0) :
    ProbabilityTheory.IsMomentDeterminate
      (⟨(ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ),
        isProbabilityMeasure_map_of_discrete _ inferInstance _⟩ : ProbabilityMeasure ℝ) := by
  let μ : ProbabilityMeasure ℝ :=
    ⟨(ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ),
      isProbabilityMeasure_map_of_discrete _ inferInstance _⟩
  let C : ℝ := Real.exp ((r : ℝ) * (Real.exp 1 - 1)) + Real.exp ((r : ℝ) * (Real.exp (-1) - 1))
  have hC_pos : 0 < C := by positivity
  let A : ℝ := 2 * max C 1
  have hA_pos : 0 < A := by positivity
  refine ProbabilityTheory.isMomentDeterminate_of_carleman
    (fun k ↦ by
      have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg k)
      have h1 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (ProbabilityTheory.poissonMeasure r) := by
        simpa only [Real.rpow_natCast] using h
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2 h1)
    (ProbabilityTheory.satisfiesCarlemanSeries_of_le_pow
      (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) hA_pos fun n hn ↦ ?_)
  have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ) :=
    integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
  refine ⟨hnn, ?_⟩
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (μ : Measure ℝ) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r 1
  have hint2 : Integrable (fun x : ℝ ↦ Real.exp (-1 * x)) (μ : Measure ℝ) :=
    TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (-1)
  have hint_sum : Integrable
      (fun x : ℝ ↦ (((2 * n)! : ℝ)) * (Real.exp (1 * x) + Real.exp (-1 * x)))
      (μ : Measure ℝ) :=
    (hint1.add hint2).const_mul (((2 * n)! : ℝ))
  have hint_pow : Integrable (fun x : ℝ ↦ x ^ (2 * n)) (μ : Measure ℝ) := by
    have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (Nat.cast_nonneg (2 * n))
    have h1 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ (2 * n)) (ProbabilityTheory.poissonMeasure r) := by
      simpa only [Real.rpow_natCast] using h
    exact (integrable_map_measure
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * n)) _)
      Measurable.of_discrete.aemeasurable).2 h1
  have hpt : ∀ x : ℝ, x ^ (2 * n) ≤ (((2 * n)! : ℝ)) * (Real.exp (1 * x) + Real.exp (-1 * x)) := by
    intro x
    have hy : 0 ≤ |x| := abs_nonneg x
    have hterm : |x| ^ (2 * n) / (((2 * n)! : ℝ)) ≤ Real.exp |x| := by
      have hsum_le := Real.sum_le_exp_of_nonneg hy (2 * n + 1)
      have h_idx : 2 * n ∈ Finset.range (2 * n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self (2 * n))
      have hsingle : |x| ^ (2 * n) / (((2 * n)! : ℝ)) ≤
          ∑ i ∈ Finset.range (2 * n + 1), |x| ^ i / (i ! : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ |x| ^ i / (i ! : ℝ))
          (fun i _ ↦ by positivity) h_idx
      exact hsingle.trans hsum_le
    have hexp_abs : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, one_mul]
        linarith [Real.exp_pos (-1 * x)]
      · rw [abs_of_nonpos hx, neg_one_mul]
        linarith [Real.exp_pos (1 * x)]
    have h1 : x ^ (2 * n) ≤ (((2 * n)! : ℝ)) * Real.exp |x| := by
      rw [← (even_two_mul n).pow_abs]
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < (((2 * n)! : ℝ)))).mp hterm
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_abs (by positivity))
  have hval1 : ∫ x : ℝ, Real.exp (1 * x) ∂(μ : Measure ℝ) =
      Real.exp ((r : ℝ) * (Real.exp 1 - 1)) := by
    have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) 1
    simpa [ProbabilityTheory.mgf, μ] using h
  have hval2 : ∫ x : ℝ, Real.exp (-1 * x) ∂(μ : Measure ℝ) =
      Real.exp ((r : ℝ) * (Real.exp (-1) - 1)) := by
    have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) (-1)
    simpa [ProbabilityTheory.mgf, μ] using h
  have hfac_le : (((2 * n)! : ℝ)) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
    exact_mod_cast Nat.factorial_le_pow (2 * n)
  have hC_le : C ≤ (max C 1) ^ (2 * n) :=
    (le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) (by omega))
  calc
    ∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ)
      ≤ ∫ x : ℝ, (((2 * n)! : ℝ)) * (Real.exp (1 * x) + Real.exp (-1 * x)) ∂(μ : Measure ℝ) :=
        integral_mono hint_pow hint_sum hpt
    _ = (((2 * n)! : ℝ)) * C := by
        rw [integral_const_mul, integral_add hint1 hint2, hval1, hval2]
    _ ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) * (max C 1) ^ (2 * n) :=
        mul_le_mul hfac_le hC_le hC_pos.le (by positivity)
    _ = (A * (n : ℝ)) ^ (2 * n) := by
        dsimp only [A]
        push_cast
        rw [← mul_pow]
        congr 1
        ring

theorem measure_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      ih, Finset.sum_insert ha]

theorem eq_finset_sum_dirac_of_finset_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset α) (hsum : ∑ x ∈ s, μ.real {x} = 1) :
    μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
  classical
  have hs_meas : μ (s : Set α) = 1 := by
    rw [measure_finset_eq_sum]
    have h1 : ∀ x ∈ s, μ {x} = ENNReal.ofReal (μ.real {x}) := fun x _ ↦
      (ENNReal.ofReal_toReal (measure_ne_top μ {x})).symm
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg),
      hsum, ENNReal.ofReal_one]
  have hcompl : μ (s : Set α)ᶜ = 0 := by
    rw [measure_compl (Finset.measurableSet s) (measure_ne_top μ _), measure_univ, hs_meas,
      tsub_self]
  have hsum_apply : ∀ (t : Finset α) (A : Set α),
      (∑ x ∈ t, μ {x} • Measure.dirac x) A = ∑ x ∈ t, (μ {x} • Measure.dirac x) A := by
    intro t A
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [hsum_apply]
  by_cases hxs : x ∈ s
  · rw [Finset.sum_eq_single x]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton x)]
    · intro y _ hyx
      simp [Measure.dirac_apply' _ (measurableSet_singleton x), hyx.symm]
    · intro hx_not
      exact False.elim (hx_not hxs)
  · have hzero_x : μ {x} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (Finset.mem_coe.not.mpr hxs)) hcompl
    rw [hzero_x]
    symm
    refine Finset.sum_eq_zero fun y hys ↦ ?_
    have hyx : y ≠ x := fun h ↦ hxs (h ▸ hys)
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hyx]

private lemma integrable_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Finset α) (f : α → ℝ) :
    Integrable f (∑ x ∈ s, μ {x} • Measure.dirac x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Integrable.smul_measure (integrable_dirac eNorm_lt_top)
      (measure_ne_top μ _)).add_measure ih

theorem integrable_of_finset_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset α) (hsum : ∑ x ∈ s, μ.real {x} = 1) (f : α → ℝ) :
    Integrable f μ := by
  rw [eq_finset_sum_dirac_of_finset_support μ s hsum]
  exact integrable_finset_sum_dirac μ s f

theorem integral_eq_sum_of_finset_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset α) (hsum : ∑ x ∈ s, μ.real {x} = 1) (f : α → ℝ) :
    (∫ x : α, f x ∂μ) = ∑ x ∈ s, μ.real {x} * f x := by
  classical
  have hfin : ∀ t : Finset α,
      (∫ x : α, f x ∂(∑ x ∈ t, μ {x} • Measure.dirac x)) =
        ∑ x ∈ t, μ.real {x} * f x := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, integral_add_measure
        (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (measure_ne_top μ _))
        (integrable_finset_sum_dirac μ t f),
        integral_smul_measure, integral_dirac, Finset.sum_insert ha,
        measureReal_def, smul_eq_mul, ih]
  rw [← hfin s, ← eq_finset_sum_dirac_of_finset_support μ s hsum]

theorem integrable_nbSamplingMeasure_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ℕ) → ℝ) :
    Integrable f (nbSamplingMeasure α z n) := by
  have : IsProbabilityMeasure (nbSamplingMeasure α z n) :=
    isProbabilityMeasure_nbSamplingMeasure
      (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
      (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
  refine integrable_of_finset_support (nbSamplingMeasure α z n) (freqVecs n) ?_ f
  have h1 : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} =
      ∑ x ∈ freqVecs n, nbSamplingProb α z n x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
      (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x)]
  rw [h1]
  exact sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'

theorem integrable_epSamplingMeasure_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ℕ) → ℝ) :
    Integrable f (epSamplingMeasure α θ n) := by
  have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
  have : IsProbabilityMeasure (epSamplingMeasure α θ n) :=
    isProbabilityMeasure_epSamplingMeasure hn
      (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n) (hpos (n - 1)).ne'
  refine integrable_of_finset_support (epSamplingMeasure α θ n) (freqVecs n) ?_ f
  have h1 : ∑ x ∈ freqVecs n, (epSamplingMeasure α θ n).real {x} =
      ∑ x ∈ freqVecs n, epSamplingProb α θ n x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, epSamplingMeasure_singleton, ENNReal.toReal_ofReal
      (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n x)]
  rw [h1]
  exact sum_freqVecs_epSamplingProb hn (hpos (n - 1)).ne'

end

end Papers.arxiv_2111_02731
