module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.Defs
import Papers.arxiv_2102_10256.SensitivityBound
import Papers.arxiv_2102_10256.DecodingError
import Papers.arxiv_2102_10256.SensitivityExistence
import Papers.arxiv_2102_10256.Converse
import TauCeti.Probability.Distributions.Hypergeometric.Moments

/-!
# Generalized Group Testing: Optimal Sample-Complexity Conjecture and Non-Vacuity

States Conjecture `conj:optimal` (`OptimalSampleComplexityConjecture`) as an explicit `Prop`
predicate on `infReqTests` (`inf_{q ∈ (0, 1)} Γ(q)`) under standard Lean axioms, proves the
universal sparse-regime lower bound (`le_infReqTests_universal`) from Bernoulli achievability
and the information-theoretic converse, proves unconditional verification for classical,
arbitrary-threshold, linear, and classical noisy test-function families, and exhibits joint
intended-domain non-vacuity witnesses across all standing hypotheses.

## Main declarations

- **Infimum Bernoulli sample complexity**: `infReqTests`, `infReqTests_def`, `infReqTests_le`,
  `le_infReqTests`.
- **Open conjecture (`conj:optimal`)**: `OptimalSampleComplexityConjecture`,
  `optimalSampleComplexityConjecture_def`.
- **Universal lower bound**: `le_infReqTests_converse`, `le_infReqTests_universal`.
- **Unconditional special-case verifications**: `optimalSampleComplexity_classicalTestFn`,
  `optimalSampleComplexity_thresholdTestFn`, `optimalSampleComplexity_linearTestFn`,
  `optimalSampleComplexity_classicalNoisyTestFn`.
- **Intended-domain non-vacuity**: `exists_joint_nonvacuity_witness`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{conj:optimal}` (`main_results.tex:216-218`): `infReqTests`,
  `OptimalSampleComplexityConjecture`, `optimalSampleComplexityConjecture_def`,
  `le_infReqTests_converse`, `le_infReqTests_universal`, and unconditional verifications
  `optimalSampleComplexity_classicalTestFn`, `optimalSampleComplexity_thresholdTestFn`,
  `optimalSampleComplexity_linearTestFn`, `optimalSampleComplexity_classicalNoisyTestFn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal

/-! ### Elementary lower and sparse-regime bounds -/

private lemma one_le_reqTests {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ reqTests f n d ε q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hq0 : 0 < q := hq.1
  have hΔ_pos := itemInclSensitivity_pos hd hf_mono hf_lt hq
  have hp_le1 := minTestSensitivity_le_one hd hf_mono hf_mem hq
  have hmax := max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq
  have hΔ_le1 : itemInclSensitivity f d q ≤ 1 := (le_max_left _ _).trans (hmax.trans hp_le1)
  have hExcl_le : itemExclSensitivity f d q ≤ minTestSensitivity f d q :=
    (le_max_right _ _).trans hmax
  rw [itemExclSensitivity_eq hd hq.2.ne] at hExcl_le
  have hqΔ_le : q * itemInclSensitivity f d q ≤ minTestSensitivity f d q * (1 - q) := by
    have hmul := mul_le_mul_of_nonneg_right hExcl_le h1q.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ h1q.ne'] at hmul
  have hqΔ2_le : q * (itemInclSensitivity f d q) ^ 2 ≤ minTestSensitivity f d q * (1 - q) := by
    calc q * (itemInclSensitivity f d q) ^ 2
        = (q * itemInclSensitivity f d q) * itemInclSensitivity f d q := by ring
      _ ≤ (q * itemInclSensitivity f d q) * 1 :=
          mul_le_mul_of_nonneg_left hΔ_le1 (mul_nonneg hq0.le hΔ_pos.le)
      _ = q * itemInclSensitivity f d q := mul_one _
      _ ≤ minTestSensitivity f d q * (1 - q) := hqΔ_le
  have hratio : 1 ≤ minTestSensitivity f d q * (1 - q) /
      (q * (itemInclSensitivity f d q) ^ 2) :=
    (one_le_div (mul_pos hq0 (sq_pos_of_pos hΔ_pos))).mpr hqΔ2_le
  have hlog_ge1 : 1 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
    rw [le_div_iff₀ hε.1]
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith [hε.2]
  rw [reqTests_eq_minTestSensitivity_mul_reqTestsUpper n ε hd hf_mono hf_mem hf_lt hq,
    reqTestsUpper_eq n ε hd hf_mono hf_mem hf_lt hq]
  have hid : minTestSensitivity f d q *
      ((2704 / 75) * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2) *
        Real.logb 2 (2 * (n : ℝ) / ε)) =
      (2704 / 75 : ℝ) *
        (minTestSensitivity f d q * (1 - q) / (q * (itemInclSensitivity f d q) ^ 2)) *
        Real.logb 2 (2 * (n : ℝ) / ε) := by ring
  rw [hid]
  nlinarith

private lemma nonAdaptiveTrialMeasure_bernoulli_error_eq {f : ℕ → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ} (hdn : d ≤ n) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (dec : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → Finset (Fin n)) :
    (nonAdaptiveTrialMeasure f hf_mem n d T hdn (bernoulliMatrixPMF T n q hq)
      (fun M Y ↦ PMF.pure (dec M Y))).real {ω | ω.2.2.2 ≠ ω.1} =
    (bernoulliDesignMeasure f hf_mem n d T hdn q hq).real
      {ω | dec ω.2.1 ω.2.2 ≠ ω.1} := by
  classical
  rw [Measure.real, Measure.real, nonAdaptiveTrialMeasure_def, bernoulliDesignMeasure_def,
    PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun M _ ↦
    Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [Finset.sum_eq_single (dec M Y)]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, nonAdaptiveTrialPMF_apply,
      bernoulliDesignPMF_apply, PMF.pure_apply_self, mul_one]
  · intro Dhat _ hne
    simp [Set.indicator_apply, nonAdaptiveTrialPMF_apply, PMF.pure_apply, hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma div_pow_le_choose {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) ^ d ≤ (n.choose d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hprod : ∏ _i ∈ Finset.range d, ((n : ℝ) / (d : ℝ)) ≤
      ∏ i ∈ Finset.range d, (((n - i : ℕ) : ℝ) / ((d - i : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hdi_pos : (0 : ℝ) < ((d - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hd_pos hdi_pos, Nat.cast_sub (by omega : i ≤ n),
      Nat.cast_sub (by omega : i ≤ d)]
    have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  have hnum : ∏ i ∈ Finset.range d, ((n - i : ℕ) : ℝ) = (n.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range n d).symm
  have hden : ∏ i ∈ Finset.range d, ((d - i : ℕ) : ℝ) = (d.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range d d).symm
  have hden_pos : (0 : ℝ) < (d.descFactorial d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
  rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib, hnum, hden,
    le_div_iff₀ hden_pos] at hprod
  have hch : (n.descFactorial d : ℝ) = (n.choose d : ℝ) * (d.descFactorial d : ℝ) := by
    rw [Nat.descFactorial_self, mul_comm]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
  rw [hch] at hprod
  exact le_of_mul_le_mul_right hprod hden_pos

private lemma logb_choose_ge_mul_logb_div {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤ Real.logb 2 (n.choose d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc (d : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ))
      = Real.logb 2 (((n : ℝ) / (d : ℝ)) ^ d) := (Real.logb_pow 2 ((n : ℝ) / (d : ℝ)) d).symm
    _ ≤ Real.logb 2 (n.choose d) :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos (div_pos hn_pos hd_pos) d)
          (div_pow_le_choose hd1 hdn)

private lemma sparse_regime_logb_bounds {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let d := Nat.floor ((n : ℝ) ^ θ)
      1 ≤ d →
        d < n ∧
        (1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n ≤
          (1 - ε) * Real.logb 2 (n.choose d) - 1 ∧
        Real.logb 2 (2 * (n : ℝ) / ε) ≤ (Real.logb 2 (2 / ε) + 1) * Real.logb 2 n := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hprod_pos : 0 < (1 - ε) * (1 - θ) := mul_pos h1ε h1θ
  let B : ℝ := (2 : ℝ) ^ (2 / ((1 - ε) * (1 - θ)))
  refine ⟨max 4 (Nat.ceil B + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  dsimp only; intro hd1
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hd_pos : (0 : ℝ) < Nat.floor ((n : ℝ) ^ θ) := Nat.cast_pos.mpr hd1
  have hd_le_rpow : (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ (n : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le θ)
  have hdn : Nat.floor ((n : ℝ) ^ θ) < n := Nat.cast_lt.mp
    (hd_le_rpow.trans_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hθ.2))
  have hlogn_ge1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog_div : (1 - θ) * Real.logb 2 n ≤
      Real.logb 2 ((n : ℝ) / (Nat.floor ((n : ℝ) ^ θ) : ℝ)) := by
    rw [Real.logb_div hn_pos.ne' hd_pos.ne']
    have hlogd_le : Real.logb 2 (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ θ * Real.logb 2 n :=
      (Real.logb_le_logb_of_le (by norm_num) hd_pos hd_le_rpow).trans_eq
        (Real.logb_rpow_eq_mul_logb_of_pos hn_pos)
    linarith
  have hlogn_large : 2 ≤ (1 - ε) * (1 - θ) * Real.logb 2 n := by
    have hB_le_n : B ≤ (n : ℝ) := by
      have : (Nat.ceil B : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil B]
    have hlogB : 2 / ((1 - ε) * (1 - θ)) ≤ Real.logb 2 n :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) hB_le_n)
    have := mul_le_mul_of_nonneg_left hlogB hprod_pos.le
    rwa [mul_div_cancel₀ _ hprod_pos.ne'] at this
  have hd_ge1 : (1 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ θ) : ℝ) := Nat.one_le_cast.mpr hd1
  refine ⟨hdn, ?_, ?_⟩
  · have hch := logb_choose_ge_mul_logb_div hd1 hdn.le
    have h1 : (1 - ε) * (1 - θ) * (Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.logb 2 n ≤
        (1 - ε) * Real.logb 2 (n.choose (Nat.floor ((n : ℝ) ^ θ))) := by
      calc (1 - ε) * (1 - θ) * (Nat.floor ((n : ℝ) ^ θ) : ℝ) * Real.logb 2 n
          = (1 - ε) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) * ((1 - θ) * Real.logb 2 n)) := by ring
        _ ≤ (1 - ε) * ((Nat.floor ((n : ℝ) ^ θ) : ℝ) *
              Real.logb 2 ((n : ℝ) / (Nat.floor ((n : ℝ) ^ θ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div hd_pos.le) h1ε.le
        _ ≤ (1 - ε) * Real.logb 2 (n.choose (Nat.floor ((n : ℝ) ^ θ))) :=
            mul_le_mul_of_nonneg_left hch h1ε.le
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd_ge1 (by positivity : 0 ≤ (1 / 2) * (1 - ε) * (1 - θ)))
      (by linarith : 0 ≤ Real.logb 2 n)
    linarith [show (1 / 2) * (1 - ε) * (1 - θ) * 1 * Real.logb 2 n =
      (1 / 2) * (1 - ε) * (1 - θ) * Real.logb 2 n by ring]
  · rw [show 2 * (n : ℝ) / ε = (2 / ε) * (n : ℝ) by ring,
      Real.logb_mul (div_ne_zero (by norm_num) hε.1.ne') hn_pos.ne']
    have hlog2e_pos : 0 ≤ Real.logb 2 (2 / ε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε.1]; linarith [hε.2])
    nlinarith

/-! ### Infimum Bernoulli test count and Conjecture `conj:optimal` -/

/-- Infimum of the Bernoulli test count `Γ(q)` over `q ∈ (0, 1)`. -/
def infReqTests (f : ℕ → ℝ) (n d : ℕ) (ε : ℝ) : ℝ :=
  sInf (reqTests f n d ε '' Set.Ioo (0 : ℝ) 1)

lemma infReqTests_def (f : ℕ → ℝ) (n d : ℕ) (ε : ℝ) :
    infReqTests f n d ε = sInf (reqTests f n d ε '' Set.Ioo (0 : ℝ) 1) := by rfl

/-- The infimum `infReqTests f n d ε` is bounded above by `reqTests f n d ε q` for every
`q ∈ (0, 1)`. -/
lemma infReqTests_le {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    infReqTests f n d ε ≤ reqTests f n d ε q := by
  rw [infReqTests_def]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  exact zero_le_one.trans (one_le_reqTests hd hn hf_mono hf_mem hf_lt hε hq')

/-- Any uniform lower bound on `reqTests f n d ε q` over `q ∈ (0, 1)` bounds
`infReqTests f n d ε` from below. -/
lemma le_infReqTests {f : ℕ → ℝ} {n d : ℕ} {ε c : ℝ}
    (h : ∀ q ∈ Set.Ioo (0 : ℝ) 1, c ≤ reqTests f n d ε q) :
    c ≤ infReqTests f n d ε := by
  rw [infReqTests_def]
  exact le_csInf ⟨reqTests f n d ε (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)

/-- Optimal sample-complexity conjecture: for every sparse regime `d = ⌊n^θ⌋` with
`θ ∈ [0, 1)`, target error `ε ∈ (0, 1)`, and monotone measurement family `F : ℕ → ℕ → [0, 1]`
with `F d 0 < F d d`, the optimal Bernoulli test count `inf_{q ∈ (0, 1)} Γ(q)` scales as
`Θ(h(F_d) · d · log₂ n)`. -/
@[expose] def OptimalSampleComplexityConjecture : Prop :=
  ∀ (θ ε : ℝ), θ ∈ Set.Ico (0 : ℝ) 1 → ε ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (F : ℕ → ℕ → ℝ),
      (∀ d, 1 ≤ d → Monotone (F d)) →
      (∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) →
      (∀ d, 1 ≤ d → F d 0 < F d d) →
      ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ n : ℕ, N₀ ≤ n →
          let d := Nat.floor ((n : ℝ) ^ θ)
          1 ≤ d →
            c₁ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤
              infReqTests (F d) n d ε ∧
            infReqTests (F d) n d ε ≤
              c₂ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n

lemma optimalSampleComplexityConjecture_def : OptimalSampleComplexityConjecture =
    (∀ (θ ε : ℝ), θ ∈ Set.Ico (0 : ℝ) 1 → ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (F : ℕ → ℕ → ℝ),
        (∀ d, 1 ≤ d → Monotone (F d)) →
        (∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) →
        (∀ d, 1 ≤ d → F d 0 < F d d) →
        ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ n : ℕ, N₀ ≤ n →
            let d := Nat.floor ((n : ℝ) ^ θ)
            1 ≤ d →
              c₁ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤
                infReqTests (F d) n d ε ∧
              infReqTests (F d) n d ε ≤
                c₂ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n) := rfl

/-! ### Universal information-theoretic lower bound on `infReqTests` -/

/-- Finite-sample universal lower bound on `infReqTests` obtained by combining the Bernoulli
achievability guarantee (`bernoulliDecode_error_le`) with the information-theoretic converse
(`converse_num_tests_ge`). -/
theorem le_infReqTests_converse {f : ℕ → ℝ} {n d : ℕ} {ε : ℝ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (2 * Real.logb 2 (Real.exp 1))) * concentrationParam f n d *
      ((1 - ε) * Real.logb 2 (n.choose d) - 1) ≤ infReqTests f n d ε := by
  refine le_infReqTests fun q hq ↦ ?_
  set T := Nat.ceil (reqTests f n d ε q)
  have hΓ1 : 1 ≤ reqTests f n d ε q :=
    one_le_reqTests hd1 (by omega) hf_mono hf_mem hf_lt hε hq
  have hT_ge : reqTests f n d ε q ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 2 * reqTests f n d ε q := by
    have hlt := Nat.ceil_lt_add_one (a := reqTests f n d ε q) (by linarith)
    linarith
  have herr_bern := bernoulliDecode_error_le hd1 hdn.le hf_mono hf_mem hf_lt hε hq hT_ge
  have herr_trial : (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le
      (bernoulliMatrixPMF T n q (Ioo_subset_Icc_self hq))
      (fun M Y ↦ PMF.pure (bernoulliDecode f d q M Y))).real {ω | ω.2.2.2 ≠ ω.1} ≤ ε := by
    rw [nonAdaptiveTrialMeasure_bernoulli_error_eq]
    exact herr_bern
  have hconv := converse_num_tests_ge f hf_mono hf_mem hd1 hdn hf_lt
    (bernoulliMatrixPMF T n q (Ioo_subset_Icc_self hq))
    (fun M Y ↦ PMF.pure (bernoulliDecode f d q M Y)) herr_trial
  have h2 : (1 / Real.logb 2 (Real.exp 1)) * concentrationParam f n d *
      ((1 - ε) * Real.logb 2 (n.choose d) - 1) ≤ 2 * reqTests f n d ε q :=
    hconv.trans hT_le
  have hid : (1 / (2 * Real.logb 2 (Real.exp 1))) * concentrationParam f n d *
      ((1 - ε) * Real.logb 2 (n.choose d) - 1) =
      ((1 / Real.logb 2 (Real.exp 1)) * concentrationParam f n d *
        ((1 - ε) * Real.logb 2 (n.choose d) - 1)) / 2 := by ring
  rw [hid]
  linarith

/-- Universal sparse-regime lower bound for the optimal sample-complexity conjecture: for every
`θ ∈ [0, 1)` and `ε ∈ (0, 1)`, there exist `c₁ > 0` and `N₀` (independent of `F`) such that
`infReqTests (F d) n d ε ≥ c₁ * h(F d) * d * log₂ n` for every monotone measurement family
`F : ℕ → ℕ → [0, 1]` with `F d 0 < F d d`. -/
theorem le_infReqTests_universal {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ : ℝ) (N₀ : ℕ), 0 < c₁ ∧
      ∀ (F : ℕ → ℕ → ℝ),
        (∀ d, 1 ≤ d → Monotone (F d)) →
        (∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1) →
        (∀ d, 1 ≤ d → F d 0 < F d d) →
        ∀ n : ℕ, N₀ ≤ n →
          let d := Nat.floor ((n : ℝ) ^ θ)
          1 ≤ d →
            c₁ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤
              infReqTests (F d) n d ε := by
  obtain ⟨N₀, _, hsp⟩ := sparse_regime_logb_bounds hθ hε
  have hloge : 0 < Real.logb 2 (Real.exp 1) := by
    simp only [Real.logb, Real.log_exp]
    exact div_pos zero_lt_one (Real.log_pos (by norm_num))
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  refine ⟨(1 / (2 * Real.logb 2 (Real.exp 1))) * ((1 / 2) * (1 - ε) * (1 - θ)), N₀,
    by positivity, fun F hF_mono hF_mem hF_lt n hn ↦ ?_⟩
  dsimp only; intro hd1
  obtain ⟨hdn, hlb_log, _⟩ := hsp n hn hd1
  set d := Nat.floor ((n : ℝ) ^ θ)
  have hconc_nn : 0 ≤ concentrationParam (F d) n d :=
    zero_le_one.trans (one_le_concentrationParam hd1 hdn (hF_mono d hd1) (hF_mem d · hd1)
      (hF_lt d hd1))
  have hconv := le_infReqTests_converse hd1 hdn (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1) hε
  have hstep : ((1 / (2 * Real.logb 2 (Real.exp 1))) * ((1 / 2) * (1 - ε) * (1 - θ))) *
      concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤
      (1 / (2 * Real.logb 2 (Real.exp 1))) * concentrationParam (F d) n d *
        ((1 - ε) * Real.logb 2 (n.choose d) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hlb_log
      (mul_nonneg (by positivity : 0 ≤ 1 / (2 * Real.logb 2 (Real.exp 1))) hconc_nn)
    linarith [show ((1 / (2 * Real.logb 2 (Real.exp 1))) * ((1 / 2) * (1 - ε) * (1 - θ))) *
        concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n =
        (1 / (2 * Real.logb 2 (Real.exp 1))) * concentrationParam (F d) n d *
          ((1 / 2) * (1 - ε) * (1 - θ) * (d : ℝ) * Real.logb 2 n) by ring]
  exact hstep.trans hconv

/-! ### Unconditional verifications for special measurement families -/

private lemma optimalSampleComplexity_of_ratio_le {F : ℕ → ℕ → ℝ} {θ ε C : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hC : 1 ≤ C)
    (hF_mono : ∀ d, 1 ≤ d → Monotone (F d))
    (hF_mem : ∀ d x, 1 ≤ d → F d x ∈ Set.Icc 0 1)
    (hF_lt : ∀ d, 1 ≤ d → F d 0 < F d d)
    (hratio : ∀ n d, 1 ≤ d → d < n →
      sensitivityParam (F d) d ≤ C * concentrationParam (F d) n d) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n ≤
            infReqTests (F d) n d ε ∧
          infReqTests (F d) n d ε ≤
            c₂ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n := by
  obtain ⟨c₁, N₁, hc₁, hlb⟩ := le_infReqTests_universal hθ hε
  obtain ⟨N₂, hN₂4, hsp⟩ := sparse_regime_logb_bounds hθ hε
  let c₂ : ℝ := max c₁ (376017 * C * (Real.logb 2 (2 / ε) + 1))
  refine ⟨c₁, c₂, max N₁ N₂, hc₁, le_max_left _ _, fun n hn ↦ ?_⟩
  dsimp only; intro hd1
  obtain ⟨hdn, _, hub_log⟩ := hsp n (le_trans (le_max_right _ _) hn) hd1
  set d := Nat.floor ((n : ℝ) ^ θ)
  have hn1 : 1 ≤ n := by omega
  refine ⟨hlb F hF_mono hF_mem hF_lt n (le_trans (le_max_left _ _) hn) hd1, ?_⟩
  have hq := optDesignProb_mem_Ioo (F d) d
  have hinf_le := infReqTests_le hd1 hn1 (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1) hε hq
  have hreq_le := reqTests_le_reqTestsUpper hd1 hn1 (hF_mono d hd1) (hF_mem d · hd1)
    (hF_lt d hd1) hε hq
  obtain ⟨qStar, hqStar_mem, hqStar_ub⟩ := exists_reqTestsUpper_le_sensitivityParam hd1 hn1
    (hF_mono d hd1) (hF_mem d · hd1) (hF_lt d hd1) hε
  have hup := (reqTestsUpper_optDesignProb_le hd1 hn1 (hF_mono d hd1) (hF_mem d · hd1)
    (hF_lt d hd1) hε hqStar_mem).trans hqStar_ub
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ) / ε) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ hε.1]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    linarith [hε.2])
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hconc_nn : 0 ≤ concentrationParam (F d) n d :=
    zero_le_one.trans (one_le_concentrationParam hd1 hdn (hF_mono d hd1) (hF_mem d · hd1)
      (hF_lt d hd1))
  have hc₂_ge : 376017 * C * (Real.logb 2 (2 / ε) + 1) ≤ c₂ := le_max_right _ _
  calc infReqTests (F d) n d ε
      ≤ reqTests (F d) n d ε (optDesignProb (F d) d) := hinf_le
    _ ≤ reqTestsUpper (F d) n d ε (optDesignProb (F d) d) := hreq_le
    _ ≤ 376017 * sensitivityParam (F d) d * (d : ℝ) * Real.logb 2 (2 * (n : ℝ) / ε) := hup
    _ ≤ 376017 * (C * concentrationParam (F d) n d) * (d : ℝ) *
          Real.logb 2 (2 * (n : ℝ) / ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hratio n d hd1 hdn) (by norm_num)) (Nat.cast_nonneg d))
          hlog_nn
    _ ≤ 376017 * (C * concentrationParam (F d) n d) * (d : ℝ) *
          ((Real.logb 2 (2 / ε) + 1) * Real.logb 2 n) :=
        mul_le_mul_of_nonneg_left hub_log (by positivity)
    _ = (376017 * C * (Real.logb 2 (2 / ε) + 1)) *
          concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n := by ring
    _ ≤ c₂ * concentrationParam (F d) n d * (d : ℝ) * Real.logb 2 n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc₂_ge hconc_nn) (Nat.cast_nonneg d)) hlogn_nn

private lemma linearTestFn_eq_powerLinearTestFn_one (d : ℕ) :
    linearTestFn d = powerLinearTestFn d 1 := by
  ext x; simp [linearTestFn_apply, powerLinearTestFn_apply]

private lemma le_concentrationParam_linearTestFn_aux {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (d : ℝ) ≤ concentrationParam (linearTestFn d) n d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_id : ∀ χ : ℕ, χ ≤ n →
      ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (a : ℝ) =
        (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
    intro χ hχ
    have h1 := hypergeomTestMean_eq_integral (fun a : ℕ ↦ (a : ℝ)) χ hdn.le
    rw [hypergeomTestMean_def] at h1; rw [h1]
    have hdesc : (fun a : ℕ ↦ (a : ℝ)) = fun a : ℕ ↦ (a.descFactorial 1 : ℝ) := by ext a; simp
    rw [hdesc, TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hdn.le hχ 1]; simp
  have hvar_id : ∀ χ : ℕ, χ ≤ n →
      ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χ a).toReal *
            ((a : ℝ) - (χ : ℝ) * (d : ℝ) / (n : ℝ)) ^ 2 =
        (χ : ℝ) * (d : ℝ) / (n : ℝ) * (((n - d : ℕ) : ℝ) / (n : ℝ)) *
          (((n - χ : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    intro χ hχ
    have hm_eq : hypergeomTestMean (fun a : ℕ ↦ (a : ℝ)) n d χ = (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
      rw [hypergeomTestMean_def]; exact hmean_id χ hχ
    have hvar_eq := hypergeomTestVar_eq_sum_sq_sub (f := fun a : ℕ ↦ (a : ℝ)) hdn.le hχ
    rw [hypergeomTestVar_def, hm_eq] at hvar_eq; rw [hvar_eq]
    have hsq_int : ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χ a).toReal * (a : ℝ) ^ 2 =
        (χ : ℝ) * ((χ : ℝ) - 1) * ((d : ℝ) * ((d : ℝ) - 1)) /
          ((n : ℝ) * ((n : ℝ) - 1)) + (χ : ℝ) * (d : ℝ) / (n : ℝ) := by
      have h2 := hypergeomTestMean_eq_integral (fun a : ℕ ↦ (a : ℝ) ^ 2) χ hdn.le
      rw [hypergeomTestMean_def] at h2; rw [h2]
      have hpoly : (fun a : ℕ ↦ (a : ℝ) ^ 2) =
          fun a : ℕ ↦ (a.descFactorial 2 : ℝ) + (a.descFactorial 1 : ℝ) := by
        ext a; cases a with | zero => simp | succ k => simp [Nat.descFactorial_succ]; ring
      rw [hpoly, integral_add (TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ)
          (TauCeti.Probability.integrable_hypergeometricMeasure _ n d χ),
        TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hdn.le hχ 2,
        TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hdn.le hχ 1]
      have hdesc2 : ∀ m : ℕ, (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        intro m; cases m with | zero => simp | succ k => simp [Nat.descFactorial_succ]; ring
      rw [hdesc2 χ, hdesc2 d, hdesc2 n, Nat.descFactorial_one, Nat.descFactorial_one,
        Nat.descFactorial_one]
    rw [hsq_int, Nat.cast_sub hdn.le, Nat.cast_sub hχ, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    field_simp [hn_pos.ne', hn1_ne]; ring
  set χStar := optPoolSize (linearTestFn d) n d
  obtain ⟨hχ1, hχn1⟩ :=
    Finset.mem_Icc.mp (optPoolSize_mem_Icc (linearTestFn d) d (by omega : 1 < n))
  have hχn : χStar ≤ n := by omega
  have hχ_pos : (0 : ℝ) < χStar := Nat.cast_pos.mpr hχ1
  have hnχ_pos : (0 : ℝ) < ((n - χStar : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean : hypergeomTestMean (linearTestFn d) n d χStar = (χStar : ℝ) / (n : ℝ) := by
    rw [hypergeomTestMean_def]
    have hcongr : ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χStar a).toReal * linearTestFn d a =
        (1 / (d : ℝ)) * ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χStar a).toReal * (a : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [linearTestFn_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]; ring
    rw [hcongr, hmean_id χStar hχn]; field_simp [hd_pos.ne', hn_pos.ne']
  have hvar : hypergeomTestVar (linearTestFn d) n d χStar =
      (χStar : ℝ) * ((n - χStar : ℕ) : ℝ) / (n : ℝ) ^ 2 *
        (((n - d : ℕ) : ℝ) / ((d : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    rw [hypergeomTestVar_def, hmean]
    have hcongr : ∑ a ∈ Finset.range (d + 1),
        (TauCeti.Probability.hypergeometricWeight n d χStar a).toReal *
          (linearTestFn d a - (χStar : ℝ) / (n : ℝ)) ^ 2 =
        (1 / (d : ℝ) ^ 2) * ∑ a ∈ Finset.range (d + 1),
          (TauCeti.Probability.hypergeometricWeight n d χStar a).toReal *
            ((a : ℝ) - (χStar : ℝ) * (d : ℝ) / (n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [linearTestFn_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
      have : (a : ℝ) / (d : ℝ) - (χStar : ℝ) / (n : ℝ) =
          ((a : ℝ) - (χStar : ℝ) * (d : ℝ) / (n : ℝ)) / (d : ℝ) := by field_simp [hd_pos.ne']
      rw [this]; ring
    rw [hcongr, hvar_id χStar hχn]; field_simp [hd_pos.ne', hn_pos.ne', hn1_pos.ne']
  have h1_sub : 1 - (χStar : ℝ) / (n : ℝ) = ((n - χStar : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hχn]; field_simp [hn_pos.ne']
  have hconc_eq : concentrationParam (linearTestFn d) n d =
      (d : ℝ) * (((n - 1 : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) := by
    rw [concentrationParam_eq_optPoolSize, hmean, hvar, h1_sub]
    field_simp [hd_pos.ne', hn_pos.ne', hn1_pos.ne', hnd_pos.ne', hχ_pos.ne', hnχ_pos.ne']
  rw [hconc_eq]
  exact le_mul_of_one_le_right (Nat.cast_nonneg d)
    ((one_le_div hnd_pos).mpr (Nat.cast_le.mpr (by omega)))

/-- Unconditional verification of the optimal sample-complexity conjecture for
`classicalTestFn`. -/
theorem optimalSampleComplexity_classicalTestFn {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * concentrationParam classicalTestFn n d * (d : ℝ) * Real.logb 2 n ≤
            infReqTests classicalTestFn n d ε ∧
          infReqTests classicalTestFn n d ε ≤
            c₂ * concentrationParam classicalTestFn n d * (d : ℝ) * Real.logb 2 n :=
  optimalSampleComplexity_of_ratio_le (F := fun _ ↦ classicalTestFn) (C := 1) hθ hε le_rfl
    (fun _ _ ↦ monotone_classicalTestFn) (fun _ x _ ↦ classicalTestFn_mem_Icc x)
    (fun d hd1 ↦ by simp [classicalTestFn_of_one_le hd1]) fun n d hd1 hdn ↦ by
      have hH0 := sensitivityParam_le_of_lt (f := classicalTestFn) (d := d) (L := 0) (U := 1)
        zero_lt_one hd1 (by simp)
      have hβ : intervalBeta d 0 1 = 1 := by simp [intervalBeta_def]
      rw [hβ] at hH0
      have hH_le : sensitivityParam classicalTestFn d ≤ 1 := by simpa using hH0
      have hh := one_le_concentrationParam hd1 hdn monotone_classicalTestFn classicalTestFn_mem_Icc
        (by simp [classicalTestFn_of_one_le hd1])
      linarith

/-- Unconditional verification of the optimal sample-complexity conjecture for any
threshold family `thresholdTestFn (l d)` with `l d < d`. -/
theorem optimalSampleComplexity_thresholdTestFn {l : ℕ → ℕ} {θ ε : ℝ}
    (hl : ∀ d, 1 ≤ d → l d < d) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * concentrationParam (thresholdTestFn (l d)) n d * (d : ℝ) * Real.logb 2 n ≤
            infReqTests (thresholdTestFn (l d)) n d ε ∧
          infReqTests (thresholdTestFn (l d)) n d ε ≤
            c₂ * concentrationParam (thresholdTestFn (l d)) n d * (d : ℝ) * Real.logb 2 n :=
  optimalSampleComplexity_of_ratio_le (F := fun d ↦ thresholdTestFn (l d)) (C := 1) hθ hε le_rfl
    (fun d _ ↦ monotone_thresholdTestFn (l d)) (fun d x _ ↦ thresholdTestFn_mem_Icc (l d) x)
    (fun d hd1 ↦ by simp [hl d hd1]) fun n d hd1 hdn ↦ by
      have hld := hl d hd1
      have hH0 := sensitivityParam_le_of_lt (f := thresholdTestFn (l d)) (d := d)
        (L := l d) (U := l d + 1) (Nat.lt_succ_self _) hld (by simp)
      have hβ : intervalBeta d (l d) (l d + 1) = 1 := by
        rw [intervalBeta_def]
        have h1 : ((l d + 1 : ℕ) : ℝ) - (l d : ℝ) = 1 := by push_cast; ring
        have h2 : 1 ≤ Real.sqrt ((l d : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (l d)])
        have h3 : 1 ≤ Real.sqrt (((d - (l d + 1) : ℕ) : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (d - (l d + 1))])
        rw [h1, min_eq_left (le_min h2 h3)]
      rw [hβ] at hH0
      have hH_le : sensitivityParam (thresholdTestFn (l d)) d ≤ 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hH0
      have hh := one_le_concentrationParam hd1 hdn (monotone_thresholdTestFn (l d))
        (thresholdTestFn_mem_Icc (l d)) (by simp [hld])
      linarith

/-- Unconditional verification of the optimal sample-complexity conjecture for
`linearTestFn d`. -/
theorem optimalSampleComplexity_linearTestFn {θ ε : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * concentrationParam (linearTestFn d) n d * (d : ℝ) * Real.logb 2 n ≤
            infReqTests (linearTestFn d) n d ε ∧
          infReqTests (linearTestFn d) n d ε ≤
            c₂ * concentrationParam (linearTestFn d) n d * (d : ℝ) * Real.logb 2 n :=
  optimalSampleComplexity_of_ratio_le (F := linearTestFn) (C := 27) hθ hε (by norm_num)
    (fun d hd1 ↦ monotone_linearTestFn hd1) (fun d x hd1 ↦ linearTestFn_mem_Icc hd1 x)
    (fun d hd1 ↦ by
      rw [linearTestFn_of_le (Nat.zero_le d), linearTestFn_of_le le_rfl,
        Nat.cast_zero, zero_div]
      positivity)
    fun n d hd1 hdn ↦ by
      have hH : sensitivityParam (linearTestFn d) d ≤ 27 * (d : ℝ) := by
        rw [linearTestFn_eq_powerLinearTestFn_one]
        simpa using sensitivityParam_powerLinearTestFn_le_general hd1 ⟨zero_le_one, le_rfl⟩
      exact hH.trans (mul_le_mul_of_nonneg_left
        (le_concentrationParam_linearTestFn_aux hd1 hdn) (by norm_num))

/-- Unconditional verification of the optimal sample-complexity conjecture for
`classicalNoisyTestFn a b` (`0 < a < b < 1`). -/
theorem optimalSampleComplexity_classicalNoisyTestFn {a b θ ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let d := Nat.floor ((n : ℝ) ^ θ)
        1 ≤ d →
          c₁ * concentrationParam (classicalNoisyTestFn a b) n d * (d : ℝ) * Real.logb 2 n ≤
            infReqTests (classicalNoisyTestFn a b) n d ε ∧
          infReqTests (classicalNoisyTestFn a b) n d ε ≤
            c₂ * concentrationParam (classicalNoisyTestFn a b) n d * (d : ℝ) * Real.logb 2 n := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hinv_ge : 1 ≤ 1 / (b - a) ^ 2 := (one_le_div (sq_pos_of_pos hba)).mpr (by nlinarith)
  have hf_lt : ∀ d, 1 ≤ d → classicalNoisyTestFn a b 0 < classicalNoisyTestFn a b d :=
    fun d hd1 ↦ by
      rw [classicalNoisyTestFn_zero, classicalNoisyTestFn_of_ne_zero a b (by omega : d ≠ 0)]
      exact hab
  refine optimalSampleComplexity_of_ratio_le (F := fun _ ↦ classicalNoisyTestFn a b)
    (C := 1 / (b - a) ^ 2) hθ hε hinv_ge
    (fun _ _ ↦ monotone_classicalNoisyTestFn hab.le)
    (fun _ x _ ↦ classicalNoisyTestFn_mem_Icc ha.le hab.le hb.le x) hf_lt fun n d hd1 hdn ↦ ?_
  have hH0 := sensitivityParam_le_of_lt (f := classicalNoisyTestFn a b) (d := d)
    (L := 0) (U := 1) zero_lt_one hd1 (by simp [hab])
  have hβ : intervalBeta d 0 1 = 1 := by simp [intervalBeta_def]
  rw [hβ] at hH0
  have hH_le : sensitivityParam (classicalNoisyTestFn a b) d ≤ 1 / (b - a) ^ 2 := by
    simpa [one_div, inv_pow] using hH0
  have hconc_lb := one_le_concentrationParam hd1 hdn (monotone_classicalNoisyTestFn hab.le)
    (classicalNoisyTestFn_mem_Icc ha.le hab.le hb.le) (hf_lt d hd1)
  exact hH_le.trans (le_mul_of_one_le_right (by positivity) hconc_lb)

/-! ### Joint intended-domain non-vacuity witness -/

/-- Concrete joint intended-domain non-vacuity witness (`n = 1000`, `d = 10`, `ε = 1 / 100`)
simultaneously satisfying all standing hypotheses for classical, threshold, linear, and noisy
measurement models. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (n d : ℕ) (ε : ℝ),
      n = 1000 ∧ d = 10 ∧ ε = 1 / 100 ∧
      1 ≤ d ∧ d < n ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Monotone classicalTestFn ∧ (∀ x, classicalTestFn x ∈ Set.Icc 0 1) ∧
        IsNoiselessTestFn classicalTestFn d ∧ classicalTestFn 0 < classicalTestFn d ∧
        0 < sensitivityParam classicalTestFn d ∧ 1 ≤ concentrationParam classicalTestFn n d ∧
        0 < infReqTests classicalTestFn n d ε ∧
        0 < reqTests classicalTestFn n d ε (optDesignProb classicalTestFn d)) ∧
      (Monotone (thresholdTestFn 3) ∧ (∀ x, thresholdTestFn 3 x ∈ Set.Icc 0 1) ∧
        IsNoiselessTestFn (thresholdTestFn 3) d ∧ thresholdTestFn 3 0 < thresholdTestFn 3 d ∧
        0 < sensitivityParam (thresholdTestFn 3) d ∧
        1 ≤ concentrationParam (thresholdTestFn 3) n d ∧
        0 < infReqTests (thresholdTestFn 3) n d ε ∧
        0 < reqTests (thresholdTestFn 3) n d ε (optDesignProb (thresholdTestFn 3) d)) ∧
      (Monotone (linearTestFn d) ∧ (∀ x, linearTestFn d x ∈ Set.Icc 0 1) ∧
        IsNoiselessTestFn (linearTestFn d) d ∧ linearTestFn d 0 < linearTestFn d d ∧
        0 < sensitivityParam (linearTestFn d) d ∧
        1 ≤ concentrationParam (linearTestFn d) n d ∧
        0 < infReqTests (linearTestFn d) n d ε ∧
        0 < reqTests (linearTestFn d) n d ε (optDesignProb (linearTestFn d) d)) ∧
      (Monotone (classicalNoisyTestFn (1 / 10) (9 / 10)) ∧
        (∀ x, classicalNoisyTestFn (1 / 10) (9 / 10) x ∈ Set.Icc 0 1) ∧
        IsNoisyTestFn (classicalNoisyTestFn (1 / 10) (9 / 10)) d ∧
        classicalNoisyTestFn (1 / 10) (9 / 10) 0 < classicalNoisyTestFn (1 / 10) (9 / 10) d ∧
        0 < sensitivityParam (classicalNoisyTestFn (1 / 10) (9 / 10)) d ∧
        1 ≤ concentrationParam (classicalNoisyTestFn (1 / 10) (9 / 10)) n d ∧
        0 < infReqTests (classicalNoisyTestFn (1 / 10) (9 / 10)) n d ε ∧
        0 < reqTests (classicalNoisyTestFn (1 / 10) (9 / 10)) n d ε
          (optDesignProb (classicalNoisyTestFn (1 / 10) (9 / 10)) d)) := by
  have hd1 : (1 : ℕ) ≤ 10 := by norm_num
  have hdn : (10 : ℕ) < 1000 := by norm_num
  have hn1 : (1 : ℕ) ≤ 1000 := by norm_num
  have hε : (1 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hbundle : ∀ {f : ℕ → ℝ} {P : Prop}, Monotone f → (∀ x, f x ∈ Set.Icc 0 1) → P →
      f 0 < f 10 → Monotone f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ P ∧ f 0 < f 10 ∧
        0 < sensitivityParam f 10 ∧ 1 ≤ concentrationParam f 1000 10 ∧
        0 < infReqTests f 1000 10 (1 / 100) ∧
        0 < reqTests f 1000 10 (1 / 100) (optDesignProb f 10) := by
    intro f P hm hmem hP hlt
    have hq := optDesignProb_mem_Ioo f 10
    have hinf_pos : 0 < infReqTests f 1000 10 (1 / 100) :=
      zero_lt_one.trans_le (le_infReqTests fun q hq' ↦ one_le_reqTests hd1 hn1 hm hmem hlt hε hq')
    have hreq_pos : 0 < reqTests f 1000 10 (1 / 100) (optDesignProb f 10) :=
      zero_lt_one.trans_le (one_le_reqTests hd1 hn1 hm hmem hlt hε hq)
    exact ⟨hm, hmem, hP, hlt, sensitivityParam_pos hd1 hm hlt,
      one_le_concentrationParam hd1 hdn hm hmem hlt, hinf_pos, hreq_pos⟩
  refine ⟨1000, 10, 1 / 100, rfl, rfl, rfl, hd1, hdn, hε,
    hbundle monotone_classicalTestFn classicalTestFn_mem_Icc ⟨rfl, rfl⟩ (by norm_num),
    hbundle (monotone_thresholdTestFn 3) (thresholdTestFn_mem_Icc 3) ⟨by simp, by simp⟩ (by simp),
    hbundle (monotone_linearTestFn hd1) (linearTestFn_mem_Icc hd1) ⟨by simp, by simp⟩ (by simp),
    hbundle (monotone_classicalNoisyTestFn (by norm_num))
      (classicalNoisyTestFn_mem_Icc (by norm_num) (by norm_num) (by norm_num))
      ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)⟩

end Papers.arxiv_2102_10256
