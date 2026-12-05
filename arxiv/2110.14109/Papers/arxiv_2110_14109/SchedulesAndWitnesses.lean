module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.EigencurveMain
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Practical Schedules, EMA Equivalence, Bin Counterexamples, and Joint Witnesses

Formalizes the closed-form / recursive EMA equivalence (`main.tex:1230-1235`), properties of
`elasticStepDecaySchedule` and `cosinePowerSchedule` (`sec:eigencurve_derivatives`,
`main.tex:902-914`), half-open spectral bin counterexamples (`main.tex:544-565`), and joint
non-degenerate `2 × 2` and `3 × 3` Rademacher SGD witnesses for `thm:main_1`, `cor:main`, and
`cor:optimal`.

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `emaIterate_eq_sum`, `emaIterate_eq_sum_iff`: equivalence of closed-form and recursive EMA.
* `elasticStepDecaySchedule_pos`, `elasticStepDecaySchedule_eq_of_mem`: stage positivity and
  exact piecewise formula for Elastic Step Decay.
* `cosinePowerSchedule_zero`, `cosinePowerSchedule_end`, `cosinePowerSchedule_mem_Icc`:
  endpoints and range bounds for Cosine-power Decay.
* `eigencurveBinRaw`, `halfOpenBin_counterexample_kappa_four`,
  `halfOpenBin_counterexample_kappa_one`: refutations of unguarded half-open spectral bins.
* `eigencurve_main_witness_two`, `eigencurve_optimal_witness_three`: joint non-degenerate `2 × 2`
  and `3 × 3` Rademacher SGD witnesses.

## Source correspondence

* Section 3 (`main.tex:544-565`): half-open dyadic spectral bin boundary cases.
* Section 4.3 (`main.tex:902-914`) and Appendix A.4 (`main.tex:1230-1235`): inspired practical
  schedules and EMA equivalence.
-/

public section

namespace Papers.arxiv_2110_14109

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Practical schedules, EMA equivalence, and half-open bin counterexamples -/

section PracticalSchedulesAndBinCounterexample

/-- Closed-form sum formula for Exponential Moving Average `emaIterate` (`main.tex:1232`). -/
theorem emaIterate_eq_sum {d : ℕ} (α : ℝ) (w : ℕ → Fin d → ℝ) (t : ℕ) :
    emaIterate α w t = ∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • w k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [emaIterate_succ, ih, Finset.smul_sum, add_comm]
    conv_rhs => rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) (by simp)
    · have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [smul_smul, show t + 1 - k = (t - k) + 1 by omega, pow_succ']
      congr 1
      ring

/-- Equivalence between the closed-form and recursive EMA formulations (`main.tex:1230-1235`). -/
theorem emaIterate_eq_sum_iff {d : ℕ} (α : ℝ) (w u : ℕ → Fin d → ℝ) (hu0 : u 0 = α • w 0) :
    (∀ t, u (t + 1) = α • w (t + 1) + (1 - α) • u t) ↔
      (∀ t, u t = ∑ k ∈ Finset.range (t + 1), (α * (1 - α) ^ (t - k)) • w k) := by
  constructor
  · intro hrec t
    have hu_eq : u t = emaIterate α w t := by
      induction t with
      | zero => simpa using hu0
      | succ t ih => rw [hrec t, emaIterate_succ, ih]
    rw [hu_eq, emaIterate_eq_sum]
  · intro hsum t
    have hrec_ema := emaIterate_succ α w t
    rw [emaIterate_eq_sum, emaIterate_eq_sum] at hrec_ema
    rw [hsum (t + 1), hsum t, hrec_ema]

/-- Positivity of `elasticStepDecaySchedule` (`sec:eigencurve_derivatives`, `main.tex:907-909`). -/
theorem elasticStepDecaySchedule_pos {η₀ r : ℝ} (hη₀ : 0 < η₀) (hr0 : 0 < r) (hr1 : r < 1)
    {T t : ℕ} (ht : t < T) :
    0 < elasticStepDecaySchedule η₀ r T t := by
  have hcond : 0 < r ∧ r < 1 ∧ (t : ℝ) < (T : ℝ) := ⟨hr0, hr1, by exact_mod_cast ht⟩
  rw [elasticStepDecaySchedule_def, dite_eq_left hcond]
  positivity

/-- Exact piecewise evaluation of `elasticStepDecaySchedule` on
`[(1 - r^k) T, (1 - r^{k+1}) T)`. -/
theorem elasticStepDecaySchedule_eq_of_mem {η₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {T t k : ℕ} (ht : t < T) (hlo : (1 - r ^ k) * (T : ℝ) ≤ (t : ℝ))
    (hhi : (t : ℝ) < (1 - r ^ (k + 1)) * (T : ℝ)) :
    elasticStepDecaySchedule η₀ r T t = η₀ / (2 : ℝ) ^ k := by
  have hcond : 0 < r ∧ r < 1 ∧ (t : ℝ) < (T : ℝ) := ⟨hr0, hr1, by exact_mod_cast ht⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le t) ht
  let P : ℕ → Prop := fun m ↦ r ^ m < 1 - (t : ℝ) / (T : ℝ)
  have hk_mem : r ^ (k + 1) < 1 - (t : ℝ) / (T : ℝ) := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    exact (div_lt_iff₀ hT_pos).mpr hhi
  have hk_not : ∀ m ≤ k, ¬ (r ^ m < 1 - (t : ℝ) / (T : ℝ)) := by
    intro m hm hlt
    have hrpow : r ^ k ≤ r ^ m := pow_le_pow_of_le_one hr0.le hr1.le hm
    have hlt' : r ^ k < 1 - (t : ℝ) / (T : ℝ) := lt_of_le_of_lt hrpow hlt
    have h1 : (t : ℝ) / (T : ℝ) < 1 - r ^ k := by linarith
    have h2 : (t : ℝ) < (1 - r ^ k) * (T : ℝ) := (div_lt_iff₀ hT_pos).mp h1
    linarith
  have hfind : @Nat.find P (Classical.decPred P) (⟨k + 1, hk_mem⟩) = k + 1 := by
    rw [Nat.find_eq_iff]
    exact ⟨hk_mem, fun m hm ↦ hk_not m (Nat.lt_succ_iff.mp hm)⟩
  rw [elasticStepDecaySchedule_def, dite_eq_left hcond]
  dsimp only
  exact (congrArg (fun n : ℕ ↦ η₀ / (2 : ℝ) ^ (n - 1)) hfind).trans (by simp)

@[simp]
theorem cosinePowerSchedule_zero (η₀ η_min α : ℝ) (t_max : ℕ) :
    cosinePowerSchedule η₀ η_min α t_max 0 = η₀ := by
  rw [cosinePowerSchedule_def]
  simp
  norm_num

theorem cosinePowerSchedule_end (η₀ η_min : ℝ) {α : ℝ} (hα : 0 < α)
    {t_max : ℕ} (ht : 0 < t_max) :
    cosinePowerSchedule η₀ η_min α t_max t_max = η_min := by
  have ht_ne : (t_max : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [cosinePowerSchedule_def, div_self ht_ne, one_mul, Real.cos_pi, add_neg_cancel, mul_zero,
    Real.zero_rpow hα.ne', mul_zero, add_zero]

theorem cosinePowerSchedule_mem_Icc {η₀ η_min α : ℝ} (hη : η_min ≤ η₀) (hα : 0 ≤ α)
    (t_max t : ℕ) :
    cosinePowerSchedule η₀ η_min α t_max t ∈ Set.Icc η_min η₀ := by
  rw [cosinePowerSchedule_def]
  set u := (1 / 2 : ℝ) * (1 + Real.cos ((t : ℝ) / (t_max : ℝ) * Real.pi))
  have hcos_lo : -1 ≤ Real.cos ((t : ℝ) / (t_max : ℝ) * Real.pi) := Real.neg_one_le_cos _
  have hcos_hi : Real.cos ((t : ℝ) / (t_max : ℝ) * Real.pi) ≤ 1 := Real.cos_le_one _
  have hu_nn : 0 ≤ u := by dsimp only [u]; linarith
  have hu_le1 : u ≤ 1 := by dsimp only [u]; linarith
  have hpow_nn : 0 ≤ u ^ α := Real.rpow_nonneg hu_nn α
  have hpow_le1 : u ^ α ≤ 1 := Real.rpow_le_one hu_nn hu_le1 hα
  exact ⟨by nlinarith, by nlinarith⟩

/-- Raw half-open spectral bin `[μ * 2^i, μ * 2^{i+1})` from `main.tex:544-548`
before closing the top bin. -/
def eigencurveBinRaw (μ : ℝ) (i : ℕ) (x : ℝ) : Prop :=
  μ * (2 : ℝ) ^ i ≤ x ∧ x < μ * (2 : ℝ) ^ (i + 1)

private lemma spectrum_diagonal_eq_range {d : ℕ} (lam : Fin d → ℝ) :
    spectrum ℝ (Matrix.diagonal lam) = Set.range lam := by
  ext x
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal,
    Matrix.diagonal_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  simp only [isUnit_iff_ne_zero, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Set.mem_range]
  push Not
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, sub_self _⟩

private lemma eigenvalues_diagonal_mem_range {d : ℕ} (lam : Fin d → ℝ) (j : Fin d) :
    (Matrix.isHermitian_diagonal lam).eigenvalues j ∈ Set.range lam := by
  have hmem : (Matrix.isHermitian_diagonal lam).eigenvalues j ∈
      spectrum ℝ (Matrix.diagonal lam) := by
    rw [(Matrix.isHermitian_diagonal lam).spectrum_eq_image_range]
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  rwa [spectrum_diagonal_eq_range] at hmem

private lemma diagonal_mem_range_eigenvalues {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) :
    lam i ∈ Set.range (Matrix.isHermitian_diagonal lam).eigenvalues := by
  have hmem : lam i ∈ spectrum ℝ (Matrix.diagonal lam) := by
    rw [spectrum_diagonal_eq_range]
    exact ⟨i, rfl⟩
  rw [(Matrix.isHermitian_diagonal lam).spectrum_eq_image_range] at hmem
  simpa using hmem

/-- Counterexample showing raw half-open bins `[μ * 2^i, μ * 2^{i+1})` with `I_max = ⌈log_2 κ⌉₊`
miss the top eigenvalue `L = 4` when `κ = 4` (`H = diag(1, 4)`). -/
theorem halfOpenBin_counterexample_kappa_four :
    let lam : Fin 2 → ℝ := ![1, 4]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [lam]
    let μ := hessianMinEig hH.1
    let L := hessianMaxEig hH.1
    let rawCount := fun i : ℕ ↦
      let _ := Classical.propDecidable
      (Finset.univ.filter (fun j : Fin 2 ↦ eigencurveBinRaw μ i (hH.1.eigenvalues j))).card
    μ = 1 ∧ L = 4 ∧ ⌈Real.logb 2 (hessianCondNum hH.1)⌉₊ = 2 ∧
      ∑ i ∈ Finset.range 2, rawCount i ≠ 2 := by
  intro lam H hH μ L rawCount
  have heig_mem : ∀ j : Fin 2, hH.1.eigenvalues j = 1 ∨ hH.1.eigenvalues j = 4 := by
    intro j
    rcases eigenvalues_diagonal_mem_range lam j with ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have hex1 : ∃ j : Fin 2, hH.1.eigenvalues j = 1 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 0
    exact ⟨j, by simpa [lam] using hj⟩
  have hex4 : ∃ j : Fin 2, hH.1.eigenvalues j = 4 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 1
    exact ⟨j, by simpa [lam] using hj⟩
  have hμ1 : μ = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := hex1
      exact (hessianMinEig_le_eigenvalues hH.1 j).trans_eq hj
    · obtain ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMinEig hH.1
      dsimp only [μ]
      rw [← hj]
      rcases heig_mem j with h1 | h4 <;> linarith
  have hL4 : L = 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMaxEig hH.1
      dsimp only [L]
      rw [← hj]
      rcases heig_mem j with h1 | h4 <;> linarith
    · obtain ⟨j, hj⟩ := hex4
      exact hj.symm.trans_le (eigenvalues_le_hessianMaxEig hH.1 j)
  have hκ4 : hessianCondNum hH.1 = 4 := by
    rw [hessianCondNum_def, show hessianMaxEig hH.1 = 4 from hL4,
      show hessianMinEig hH.1 = 1 from hμ1, div_one]
  have hlog2 : ⌈Real.logb 2 (hessianCondNum hH.1)⌉₊ = 2 := by
    rw [hκ4, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]
  have hnot_raw : ∀ j : Fin 2, hH.1.eigenvalues j = 4 →
      ∀ i < 2, ¬ eigencurveBinRaw μ i (hH.1.eigenvalues j) := by
    intro j hj i hi hraw
    rw [eigencurveBinRaw, hμ1, hj, one_mul] at hraw
    interval_cases i <;> norm_num at hraw
  have hsum_ne : ∑ i ∈ Finset.range 2, rawCount i ≠ 2 := by
    classical
    intro heq
    have hdisj : (Finset.range 2 : Set ℕ).PairwiseDisjoint
        (fun i ↦ Finset.univ.filter
          (fun j : Fin 2 ↦ eigencurveBinRaw μ i (hH.1.eigenvalues j))) := by
      intro i₁ hi₁ i₂ hi₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      rw [Finset.mem_filter] at hj₁ hj₂
      have hb₁ := hj₁.2
      have hb₂ := hj₂.2
      rw [eigencurveBinRaw] at hb₁ hb₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (2 : ℝ) ^ (i₁ + 1) ≤ (2 : ℝ) ^ i₂ :=
          pow_le_pow_right₀ (by norm_num) hlt
        nlinarith [hμ1]
      · have hpow : (2 : ℝ) ^ (i₂ + 1) ≤ (2 : ℝ) ^ i₁ :=
          pow_le_pow_right₀ (by norm_num) hgt
        nlinarith [hμ1]
    let U := (Finset.range 2).biUnion
      (fun i ↦ Finset.univ.filter (fun j : Fin 2 ↦ eigencurveBinRaw μ i (hH.1.eigenvalues j)))
    have hcard : U.card = 2 := by
      rw [Finset.card_biUnion hdisj]
      exact heq
    have hU_univ : U = Finset.univ :=
      Finset.eq_univ_of_card U (by simpa [Fintype.card_fin] using hcard)
    obtain ⟨j4, hj4⟩ := hex4
    have hj4_mem : j4 ∈ U := by rw [hU_univ]; exact Finset.mem_univ _
    rw [Finset.mem_biUnion] at hj4_mem
    obtain ⟨i, hi_mem, hi_filt⟩ := hj4_mem
    exact hnot_raw j4 hj4 i (Finset.mem_range.mp hi_mem) (Finset.mem_filter.mp hi_filt).2
  exact ⟨hμ1, hL4, hlog2, hsum_ne⟩

/-- Counterexample showing `⌈log_2 κ⌉₊ = 0` collapses to an empty partition at `κ = 1`. -/
theorem halfOpenBin_counterexample_kappa_one :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal lam
    have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr (by intro _; norm_num [lam])
    ⌈Real.logb 2 (hessianCondNum hH.1)⌉₊ = 0 ∧
      ∑ i ∈ Finset.range ⌈Real.logb 2 (hessianCondNum hH.1)⌉₊,
        (let _ := Classical.propDecidable
        (Finset.univ.filter (fun j : Fin 1 ↦
          eigencurveBinRaw (hessianMinEig hH.1) i (hH.1.eigenvalues j))).card) ≠ 1 := by
  intro lam H hH
  have heig0 : hH.1.eigenvalues 0 = 1 := by
    have ht := hH.1.trace_eq_sum_eigenvalues
    simpa [H, lam] using ht.symm
  have hμ1 : hessianMinEig hH.1 = 1 := by
    simp [hessianMinEig_def, Finset.univ_unique, Fin.default_eq_zero, heig0]
  have hL1 : hessianMaxEig hH.1 = 1 := by
    simp [hessianMaxEig_def, Finset.univ_unique, Fin.default_eq_zero, heig0]
  have hκ1 : hessianCondNum hH.1 = 1 := by
    rw [hessianCondNum_def, hL1, hμ1, div_one]
  have hceil0 : ⌈Real.logb 2 (hessianCondNum hH.1)⌉₊ = 0 := by
    rw [hκ1, Real.logb_one, Nat.ceil_zero]
  refine ⟨hceil0, ?_⟩
  rw [hceil0, Finset.range_zero, Finset.sum_empty]
  norm_num

end PracticalSchedulesAndBinCounterexample

/-! ### Joint non-degenerate Rademacher SGD witnesses -/

section JointWitnesses

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private structure RademacherCovWitness (d : ℕ) (lam b w₀ : Fin d → ℝ) (η : ℕ → ℝ) : Prop where
  indep : iIndepFun (fun t (ω : ℕ → Fin d → ℝ) ↦
    (Matrix.diagonal lam, fun j ↦ Real.sqrt (lam j) * ω t j))
    (Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)
  hHm : ∀ (_t : ℕ) i j, Measurable (fun _ : ℕ → Fin d → ℝ ↦ Matrix.diagonal lam i j)
  hbm : ∀ t i, Measurable (fun ω : ℕ → Fin d → ℝ ↦ Real.sqrt (lam i) * ω t i)
  hHL2 : ∀ (_t : ℕ) i j, MemLp (fun _ : ℕ → Fin d → ℝ ↦ Matrix.diagonal lam i j) 2
    (Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)
  hbL2 : ∀ t i, MemLp (fun ω : ℕ → Fin d → ℝ ↦ Real.sqrt (lam i) * ω t i) 2
    (Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)
  hH_mean : ∀ (_t : ℕ) i j, ∫ _ : ℕ → Fin d → ℝ, Matrix.diagonal lam i j
    ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) = Matrix.diagonal lam i j
  hb_mean : ∀ t i, ∫ ω : ℕ → Fin d → ℝ, Real.sqrt (lam i) * ω t i
    ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) = b i
  hvar : ∀ τ, ((1 : ℝ) ^ 2 • Matrix.diagonal lam - noiseCov
    (Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦
      bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)
    (Matrix.diagonal lam) b (fun _ ↦ Matrix.diagonal lam)
    (fun ω j ↦ Real.sqrt (lam j) * ω τ j)
    (fun ω ↦ sgdIterate (fun _ ↦ Matrix.diagonal lam)
      (fun t j ↦ Real.sqrt (lam j) * ω t j) η w₀ τ)).PosSemidef

private lemma rademacher_diag_noise_cov {d : ℕ} (lam b w₀ : Fin d → ℝ) (η : ℕ → ℝ)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hb0 : b = 0) :
    RademacherCovWitness d lam b w₀ η := by
  let Ω := ℕ → Fin d → ℝ
  let p_half : unitInterval := ⟨1 / 2, by norm_num⟩
  let rad : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) p_half
  let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ rad
  let H : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ H
  let b_samp : Ω → ℕ → Fin d → ℝ := fun ω τ j ↦ Real.sqrt (lam j) * ω τ j
  let w : Ω → ℕ → Fin d → ℝ := fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀
  have hP : IsProbabilityMeasure P := inferInstance
  have hrad_mean : ∫ x : ℝ, x ∂rad = 0 := by
    rw [show rad = bernoulliMeasure (1 : ℝ) (-1) p_half from rfl, integral_bernoulliMeasure]
    norm_num [p_half]
  have hrad_sq : ∫ x : ℝ, x ^ 2 ∂rad = 1 := by
    rw [show rad = bernoulliMeasure (1 : ℝ) (-1) p_half from rfl, integral_bernoulliMeasure]
    norm_num [p_half]
  have hrad_memLp : MemLp (id : ℝ → ℝ) 2 rad := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact integrable_bernoulliMeasure (1 : ℝ) (-1) p_half (fun x ↦ x ^ 2)
  have hmp_coord : ∀ t (j : Fin d), MeasurePreserving (fun ω : Ω ↦ ω t j) P rad :=
    fun t j ↦ (measurePreserving_eval (fun _ : Fin d ↦ rad) j).comp
      (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦ rad) t)
  have hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P := by
    have hmX : ∀ _t : ℕ, Measurable (fun x : Fin d → ℝ ↦
        (H, fun j ↦ Real.sqrt (lam j) * x j)) :=
      fun _ ↦ measurable_const.prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j))
    simpa [H_samp, b_samp] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦ rad) hmX
  have hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j) :=
    fun _ _ _ ↦ measurable_const
  have hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i) :=
    fun t i ↦ measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P :=
    fun _ _ _ ↦ memLp_const _
  have hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P := fun t i ↦
    (hrad_memLp.comp_measurePreserving (hmp_coord t i)).const_mul _
  have hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j := fun _ i j ↦ by
    simp [H_samp]
  have hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i := fun t i ↦ by
    change ∫ ω, Real.sqrt (lam i) * ω t i ∂P = b i
    rw [integral_const_mul]
    have hint : ∫ ω : Ω, ω t i ∂P = ∫ x : ℝ, x ∂rad :=
      integral_comp_mp (hmp_coord t i) (g := id) stronglyMeasurable_id
    rw [hint, hrad_mean, mul_zero, hb0]
    rfl
  have hvar : ∀ τ, ((1 : ℝ) ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
      (fun ω ↦ w ω τ)).PosSemidef := by
    intro τ
    have hcov : noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ) (fun ω ↦ w ω τ) = H := by
      ext i j
      have hnv : ∀ ω, noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ) = b_samp ω τ := by
        intro ω; ext k; simp [H_samp, hb0]
      simp only [noiseCov_apply, hnv]
      by_cases hij : i = j
      · subst hij
        have hsq : ∫ ω, b_samp ω τ i * b_samp ω τ i ∂P =
            lam i * ∫ ω : Ω, (ω τ i) ^ 2 ∂P := by
          rw [show (fun ω : Ω ↦ b_samp ω τ i * b_samp ω τ i) =
              fun ω ↦ lam i * (ω τ i) ^ 2 from funext fun ω ↦ by
                simp only [b_samp]
                calc (Real.sqrt (lam i) * ω τ i) * (Real.sqrt (lam i) * ω τ i)
                    = (Real.sqrt (lam i) * Real.sqrt (lam i)) * (ω τ i) ^ 2 := by ring
                  _ = lam i * (ω τ i) ^ 2 := by rw [Real.mul_self_sqrt (hlam_nn i)],
            integral_const_mul]
        have hint_sq : ∫ ω : Ω, (ω τ i) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂rad :=
          integral_comp_mp (hmp_coord τ i) (g := fun x : ℝ ↦ x ^ 2)
            (continuous_pow 2).stronglyMeasurable
        rw [hsq, hint_sq, hrad_sq, mul_one]
        simp [H]
      · have hprod : ∫ ω, b_samp ω τ i * b_samp ω τ j ∂P =
            (Real.sqrt (lam i) * Real.sqrt (lam j)) * ∫ ω : Ω, ω τ i * ω τ j ∂P := by
          rw [show (fun ω : Ω ↦ b_samp ω τ i * b_samp ω τ j) =
              fun ω ↦ (Real.sqrt (lam i) * Real.sqrt (lam j)) * (ω τ i * ω τ j) from
                funext fun ω ↦ by simp only [b_samp]; ring,
            integral_const_mul]
        have hmp_tau : MeasurePreserving (fun ω : Ω ↦ ω τ) P (Measure.pi fun _ : Fin d ↦ rad) :=
          _root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦ rad) τ
        have hint_pi : ∫ ω : Ω, ω τ i * ω τ j ∂P =
            ∫ v : Fin d → ℝ, v i * v j ∂(Measure.pi fun _ : Fin d ↦ rad) :=
          integral_comp_mp hmp_tau (g := fun v : Fin d → ℝ ↦ v i * v j)
            ((continuous_apply i).mul (continuous_apply j)).stronglyMeasurable
        have hind_pi : iIndepFun (fun k (v : Fin d → ℝ) ↦ v k)
            (Measure.pi fun _ : Fin d ↦ rad) :=
          iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
        have hij_ind : (fun v : Fin d → ℝ ↦ v i) ⟂ᵢ[Measure.pi fun _ : Fin d ↦ rad]
            (fun v : Fin d → ℝ ↦ v j) := hind_pi.indepFun hij
        have hint_ind := hij_ind.integral_fun_mul_eq_mul_integral
          (measurable_pi_apply i).aestronglyMeasurable
          (measurable_pi_apply j).aestronglyMeasurable
        have hcoord_mean : ∀ k : Fin d,
            ∫ v : Fin d → ℝ, v k ∂(Measure.pi fun _ : Fin d ↦ rad) = 0 := fun k ↦ by
          have hmp_k : MeasurePreserving (fun v : Fin d → ℝ ↦ v k)
              (Measure.pi fun _ : Fin d ↦ rad) rad :=
            measurePreserving_eval (fun _ : Fin d ↦ rad) k
          simpa [id] using
            (integral_comp_mp hmp_k (g := id) stronglyMeasurable_id).trans hrad_mean
        rw [hprod, hint_pi, hint_ind, hcoord_mean i, zero_mul, mul_zero]
        simp [H, Matrix.diagonal_apply_ne _ hij]
    rw [hcov, one_pow, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  exact ⟨hindep, hHm, hbm, hHL2, hbL2, hH_mean, hb_mean, hvar⟩

/-- Concrete `2 × 2` skewed-spectrum (`H = diag(1, 4)`, `T = 2`, `bp = ![0, 1, 2]`, `σ = 1`)
Rademacher SGD witness jointly satisfying every hypothesis of
`expectedExcessRisk_eigencurve_main_le` and `expectedExcessRisk_eigencurve_worstCase_logb_le`. -/
theorem eigencurve_main_witness_two :
    let Ω := ℕ → Fin 2 → ℝ
    let rad : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
    let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ rad
    let lam : Fin 2 → ℝ := ![1, 4]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let H_samp : Ω → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ H
    let b_samp : Ω → ℕ → Fin 2 → ℝ := fun ω τ j ↦ Real.sqrt (lam j) * ω τ j
    let b : Fin 2 → ℝ := 0
    let w₀ : Fin 2 → ℝ := ![1, 1]
    let w_star : Fin 2 → ℝ := 0
    let bp : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2
    let T : ℕ := 2
    let m : ℕ := 2
    ∃ (hP : IsProbabilityMeasure P) (hH : H.PosDef),
      H *ᵥ w_star = b ∧
      iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P ∧
      (∀ t i j, Measurable (fun ω ↦ H_samp ω t i j)) ∧
      (∀ t i, Measurable (fun ω ↦ b_samp ω t i)) ∧
      (∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P) ∧
      (∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) ∧
      (∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j) ∧
      (∀ t i, ∫ ω, b_samp ω t i ∂P = b i) ∧
      bp 0 = 0 ∧ Monotone bp ∧ 0 < T ∧
      bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1 ∧
      (∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
        eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)))
          (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
          ((bp (i + 1) - bp i : ℕ) : ℝ)) ∧
      (∀ τ ≤ T, ((1 : ℝ) ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
        (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
          (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
            (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) ∧
      1 ≤ m ∧ hessianCondNum hH.1 = (2 : ℝ) ^ m ∧
      (∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
        (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) =
          (2 : ℝ) / Real.logb 2 (hessianCondNum hH.1)) ∧
      ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
          (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
            (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
          expectedQuadraticObj H b w_star) ∂P ≤
        (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
          (hessianCondNum hH.1 ^ 2 * Real.logb 2 (hessianCondNum hH.1) ^ 2 / (T : ℝ) ^ 2) +
        15 * (2 : ℝ) * Real.logb 2 (hessianCondNum hH.1) / (T : ℝ) * 1 ^ 2 := by
  intro Ω rad P lam H H_samp b_samp b w₀ w_star bp T m
  have hP : IsProbabilityMeasure P := inferInstance
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun j ↦ by
    fin_cases j <;> norm_num [lam]
  have hw : H *ᵥ w_star = b := by simp [w_star, b]
  have heig_mem : ∀ j : Fin 2, hH.1.eigenvalues j = 1 ∨ hH.1.eigenvalues j = 4 := by
    intro j
    rcases eigenvalues_diagonal_mem_range lam j with ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have hex1 : ∃ j : Fin 2, hH.1.eigenvalues j = 1 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 0
    exact ⟨j, by simpa [lam] using hj⟩
  have hex4 : ∃ j : Fin 2, hH.1.eigenvalues j = 4 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 1
    exact ⟨j, by simpa [lam] using hj⟩
  have hμ1 : hessianMinEig hH.1 = 1 := le_antisymm
    (let ⟨j, hj⟩ := hex1; (hessianMinEig_le_eigenvalues hH.1 j).trans_eq hj)
    (let ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMinEig hH.1
      by rw [← hj]; rcases heig_mem j with h1 | h4 <;> linarith)
  have hL4 : hessianMaxEig hH.1 = 4 := le_antisymm
    (let ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMaxEig hH.1
      by rw [← hj]; rcases heig_mem j with h1 | h4 <;> linarith)
    (let ⟨j, hj⟩ := hex4; hj.symm.trans_le (eigenvalues_le_hessianMaxEig hH.1 j))
  have hκ4 : hessianCondNum hH.1 = 4 := by
    rw [hessianCondNum_def, hL4, hμ1, div_one]
  have hI2 : eigencurveIntervalCount (hessianCondNum hH.1) = 2 := by
    rw [eigencurveIntervalCount_def, hκ4, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]
    norm_num
  have htrace : hH.1.eigenvalues 0 + hH.1.eigenvalues 1 = 5 := by
    have ht := hH.1.trace_eq_sum_eigenvalues
    simp only [H, Matrix.trace_diagonal, Fin.sum_univ_two, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ht
    norm_num at ht
    linarith
  have hs_vals : ∀ i < 2, eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 i = 1 := by
    classical
    intro i hi
    have hsum1 : ∀ j : Fin 2, eigencurveBin 1 2 0 (hH.1.eigenvalues j) ↔
        hH.1.eigenvalues j = 1 := fun j ↦ by
      rw [eigencurveBin_def]
      rcases heig_mem j with h | h <;> simp [h]; norm_num
    have hsum2 : ∀ j : Fin 2, eigencurveBin 1 2 1 (hH.1.eigenvalues j) ↔
        hH.1.eigenvalues j = 4 := fun j ↦ by
      rw [eigencurveBin_def]
      rcases heig_mem j with h | h <;> simp [h]; norm_num
    interval_cases i
    · rw [eigencurveBinCount_def, hμ1]
      simp_rw [hsum1]
      rcases heig_mem 0 with h0 | h0 <;> rcases heig_mem 1 with h1 | h1
      · linarith
      · rw [Finset.card_eq_one]
        exact ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩, fun k hk ↦ by
            fin_cases k
            · rfl
            · exact absurd ((Finset.mem_filter.mp hk).2.symm.trans h1) (by norm_num)⟩⟩
      · rw [Finset.card_eq_one]
        exact ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩, fun k hk ↦ by
            fin_cases k
            · exact absurd ((Finset.mem_filter.mp hk).2.symm.trans h0) (by norm_num)
            · rfl⟩⟩
      · linarith
    · rw [eigencurveBinCount_def, hμ1]
      simp_rw [hsum2]
      rcases heig_mem 0 with h0 | h0 <;> rcases heig_mem 1 with h1 | h1
      · linarith
      · rw [Finset.card_eq_one]
        exact ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩, fun k hk ↦ by
            fin_cases k
            · exact absurd ((Finset.mem_filter.mp hk).2.symm.trans h0) (by norm_num)
            · rfl⟩⟩
      · rw [Finset.card_eq_one]
        exact ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩, fun k hk ↦ by
            fin_cases k
            · rfl
            · exact absurd ((Finset.mem_filter.mp hk).2.symm.trans h1) (by norm_num)⟩⟩
      · linarith
  have hmono : Monotone bp := by
    intro a b hab
    dsimp only [bp]
    split_ifs <;> omega
  have hbp0 : bp 0 = 0 := rfl
  have hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1 := by
    rw [hI2]
    norm_num [bp, T]
  have hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ) := by
    intro i hi
    rw [hI2] at hi ⊢
    rw [eigencurveIdealDelta_def]
    have hs0' : eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 0 = 1 :=
      hs_vals 0 (by decide)
    have hs1' : eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 1 = 1 :=
      hs_vals 1 (by decide)
    have hsi' : eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 i = 1 := hs_vals i hi
    rw [hsi', Finset.sum_range_succ, Finset.sum_range_one, hs0', hs1']
    interval_cases i <;> norm_num [bp, T]
  have heq_bins : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) =
        (2 : ℝ) / Real.logb 2 (hessianCondNum hH.1) := by
    intro i hi
    rw [hI2] at hi ⊢
    rw [hs_vals i hi, hκ4, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hnoise := rademacher_diag_noise_cov lam b w₀
    (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
      (eigencurveIntervalCount (hessianCondNum hH.1)))
    (fun j ↦ by fin_cases j <;> norm_num [lam]) rfl
  have hbound := expectedExcessRisk_eigencurve_worstCase_logb_le P hH hw H_samp b_samp bp w₀
    hnoise.indep hnoise.hHm hnoise.hbm hnoise.hHL2 hnoise.hbL2 hnoise.hH_mean hnoise.hb_mean
    hbp0 hmono 1 T (by norm_num [T]) hbpT hdelta (fun τ _ ↦ hnoise.hvar τ)
    (m := m) (by norm_num [m]) (by rw [hκ4]; norm_num [m]) heq_bins
  exact ⟨hP, hH, hw, hnoise.indep, hnoise.hHm, hnoise.hbm, hnoise.hHL2, hnoise.hbL2,
    hnoise.hH_mean, hnoise.hb_mean, hbp0, hmono, by norm_num [T], hbpT, hdelta,
    fun τ _ ↦ hnoise.hvar τ, by norm_num [m], by rw [hκ4]; norm_num [m], heq_bins, hbound⟩

/-- Concrete `3 × 3` skewed-spectrum (`H = diag(1, 1, 4)`, `α = 2`, `T = 2`, `bp = ![0, 2, 3]`,
`σ = 1`) Rademacher SGD witness jointly satisfying every hypothesis of
`expectedExcessRisk_eigencurve_main_le` and `expectedExcessRisk_eigencurve_optimal_powerLaw`. -/
theorem eigencurve_optimal_witness_three :
    let Ω := ℕ → Fin 3 → ℝ
    let rad : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
    let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ rad
    let lam : Fin 3 → ℝ := ![1, 1, 4]
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal lam
    let H_samp : Ω → ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ H
    let b_samp : Ω → ℕ → Fin 3 → ℝ := fun ω τ j ↦ Real.sqrt (lam j) * ω τ j
    let b : Fin 3 → ℝ := 0
    let w₀ : Fin 3 → ℝ := ![1, 1, 1]
    let w_star : Fin 3 → ℝ := 0
    let bp : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 3
    let T : ℕ := 2
    let α : ℝ := 2
    ∃ (hP : IsProbabilityMeasure P) (hH : H.PosDef),
      H *ᵥ w_star = b ∧
      iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P ∧
      (∀ t i j, Measurable (fun ω ↦ H_samp ω t i j)) ∧
      (∀ t i, Measurable (fun ω ↦ b_samp ω t i)) ∧
      (∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P) ∧
      (∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) ∧
      (∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j) ∧
      (∀ t i, ∫ ω, b_samp ω t i ∂P = b i) ∧
      bp 0 = 0 ∧ Monotone bp ∧ 0 < T ∧
      bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1 ∧
      (∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
        eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)))
          (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
          ((bp (i + 1) - bp i : ℕ) : ℝ)) ∧
      (∀ τ ≤ T, ((1 : ℝ) ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
        (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
          (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
            (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) ∧
      1 < α ∧ hessianMinEig hH.1 < hessianMaxEig hH.1 ∧
      (∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
        (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
          (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) / (3 : ℝ) =
          ∫ lam in
            (hessianMinEig hH.1 * (2 : ℝ) ^ i)..(min (hessianMaxEig hH.1)
              (hessianMinEig hH.1 * (2 : ℝ) ^ (i + 1))),
            powerLawDensity (hessianMinEig hH.1) (hessianMaxEig hH.1) α lam) ∧
      ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
          (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
            (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
          expectedQuadraticObj H b w_star) ∂P ≤
        ((expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
            (hessianCondNum hH.1 ^ 2 / (T : ℝ) ^ 2) +
          (3 : ℝ) * 1 ^ 2 / (T : ℝ)) *
          (15 / (1 - (2 : ℝ) ^ ((1 - α) / 2)) ^ 2) := by
  intro Ω rad P lam H H_samp b_samp b w₀ w_star bp T α
  have hP : IsProbabilityMeasure P := inferInstance
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun j ↦ by
    fin_cases j <;> norm_num [lam]
  have hw : H *ᵥ w_star = b := by simp [w_star, b]
  have heig_mem : ∀ j : Fin 3, hH.1.eigenvalues j = 1 ∨ hH.1.eigenvalues j = 4 := by
    intro j
    rcases eigenvalues_diagonal_mem_range lam j with ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have hex1 : ∃ j : Fin 3, hH.1.eigenvalues j = 1 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 0
    exact ⟨j, by simpa [lam] using hj⟩
  have hex4 : ∃ j : Fin 3, hH.1.eigenvalues j = 4 := by
    obtain ⟨j, hj⟩ := diagonal_mem_range_eigenvalues lam 2
    exact ⟨j, by simpa [lam] using hj⟩
  have hμ1 : hessianMinEig hH.1 = 1 := le_antisymm
    (let ⟨j, hj⟩ := hex1; (hessianMinEig_le_eigenvalues hH.1 j).trans_eq hj)
    (let ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMinEig hH.1
      by rw [← hj]; rcases heig_mem j with h1 | h4 <;> linarith)
  have hL4 : hessianMaxEig hH.1 = 4 := le_antisymm
    (let ⟨j, hj⟩ := exists_eigenvalues_eq_hessianMaxEig hH.1
      by rw [← hj]; rcases heig_mem j with h1 | h4 <;> linarith)
    (let ⟨j, hj⟩ := hex4; hj.symm.trans_le (eigenvalues_le_hessianMaxEig hH.1 j))
  have hκ4 : hessianCondNum hH.1 = 4 := by
    rw [hessianCondNum_def, hL4, hμ1, div_one]
  have hI2 : eigencurveIntervalCount (hessianCondNum hH.1) = 2 := by
    rw [eigencurveIntervalCount_def, hκ4, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.ceil_natCast]
    norm_num
  have htrace : hH.1.eigenvalues 0 + hH.1.eigenvalues 1 + hH.1.eigenvalues 2 = 6 := by
    have ht := hH.1.trace_eq_sum_eigenvalues
    simp only [H, Matrix.trace_diagonal, Fin.sum_univ_three, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons] at ht
    norm_num at ht
    linarith
  have hs_vals :
      eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 0 = 2 ∧
      eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues 2 1 = 1 := by
    classical
    let A0 := Finset.univ.filter (fun j : Fin 3 ↦ eigencurveBin 1 2 0 (hH.1.eigenvalues j))
    let A1 := Finset.univ.filter (fun j : Fin 3 ↦ eigencurveBin 1 2 1 (hH.1.eigenvalues j))
    have hA0_mem : ∀ j : Fin 3, j ∈ A0 ↔ hH.1.eigenvalues j = 1 := fun j ↦ by
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, eigencurveBin_def]
      rcases heig_mem j with h | h <;> simp [h]; norm_num
    have hA1_mem : ∀ j : Fin 3, j ∈ A1 ↔ hH.1.eigenvalues j = 4 := fun j ↦ by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, eigencurveBin_def]
      rcases heig_mem j with h | h <;> simp [h]; norm_num
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro j hj0 hj1
      rw [hA0_mem] at hj0
      rw [hA1_mem] at hj1
      linarith
    have hunion : A0 ∪ A1 = Finset.univ := by
      ext j
      simp only [Finset.mem_union, hA0_mem, hA1_mem, Finset.mem_univ, iff_true]
      exact heig_mem j
    have hcard_sum : A0.card + A1.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum_val : (A0.card : ℝ) * 1 + (A1.card : ℝ) * 4 = 6 := by
      have h0 : ∑ j ∈ A0, hH.1.eigenvalues j = (A0.card : ℝ) * 1 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j hj ↦ (hA0_mem j).mp hj
      have h1 : ∑ j ∈ A1, hH.1.eigenvalues j = (A1.card : ℝ) * 4 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j hj ↦ (hA1_mem j).mp hj
      rw [← h0, ← h1, ← Finset.sum_union hdisj, hunion, Fin.sum_univ_three]
      exact htrace
    have hcards : A0.card = 2 ∧ A1.card = 1 := by
      have h0r : (A0.card : ℝ) = 2 := by
        have hcr : (A0.card : ℝ) + (A1.card : ℝ) = 3 := by exact_mod_cast hcard_sum
        linarith
      have h0n : A0.card = 2 := by exact_mod_cast h0r
      exact ⟨h0n, by omega⟩
    rw [eigencurveBinCount_def, eigencurveBinCount_def, hμ1]
    exact hcards
  have hmono : Monotone bp := by
    intro a b hab
    dsimp only [bp]
    split_ifs <;> omega
  have hbp0 : bp 0 = 0 := rfl
  have hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1 := by
    rw [hI2]
    norm_num [bp, T]
  have hdelta : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      eigencurveIdealDelta (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)))
        (eigencurveIntervalCount (hessianCondNum hH.1)) T i ≤
        ((bp (i + 1) - bp i : ℕ) : ℝ) := by
    intro i hi
    rw [hI2] at hi ⊢
    rw [eigencurveIdealDelta_def, Finset.sum_range_succ, Finset.sum_range_one, hs_vals.1,
      hs_vals.2]
    have hsq2_lo : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq2_hi : Real.sqrt 2 < (1.5 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_pos : 0 < Real.sqrt 2 + 1 := by positivity
    interval_cases i
    · rw [hs_vals.1]
      norm_num [bp, T]
      rw [div_le_iff₀ hden_pos]
      nlinarith
    · rw [hs_vals.2]
      norm_num [bp, T]
      rw [inv_mul_le_iff₀ hden_pos]
      nlinarith
  have hpower : ∀ i < eigencurveIntervalCount (hessianCondNum hH.1),
      (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
        (eigencurveIntervalCount (hessianCondNum hH.1)) i : ℝ) / (3 : ℝ) =
        ∫ x in
          (hessianMinEig hH.1 * (2 : ℝ) ^ i)..(min (hessianMaxEig hH.1)
            (hessianMinEig hH.1 * (2 : ℝ) ^ (i + 1))),
          powerLawDensity (hessianMinEig hH.1) (hessianMaxEig hH.1) α x := by
    intro i hi
    rw [hI2] at hi ⊢
    interval_cases i
    · rw [hs_vals.1, hμ1, hL4]
      have hmin : min (4 : ℝ) (1 * (2 : ℝ) ^ (0 + 1)) = 2 := by norm_num
      rw [pow_zero, mul_one, hmin,
        powerLawDensity_integral_eq (by norm_num) (by norm_num) le_rfl (by norm_num)
          (by norm_num [α])]
      norm_num [α]
    · rw [hs_vals.2, hμ1, hL4]
      have hmin : min (4 : ℝ) (1 * (2 : ℝ) ^ (1 + 1)) = 4 := by norm_num
      rw [pow_one, one_mul, hmin,
        powerLawDensity_integral_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [α])]
      norm_num [α]
  have hnoise := rademacher_diag_noise_cov lam b w₀
    (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
      (eigencurveIntervalCount (hessianCondNum hH.1)))
    (fun j ↦ by fin_cases j <;> norm_num [lam]) rfl
  have hμL : hessianMinEig hH.1 < hessianMaxEig hH.1 := by linarith [hμ1, hL4]
  have hbound := expectedExcessRisk_eigencurve_optimal_powerLaw P hH hw H_samp b_samp bp w₀
    hnoise.indep hnoise.hHm hnoise.hbm hnoise.hHL2 hnoise.hbL2 hnoise.hH_mean hnoise.hb_mean
    hbp0 hmono 1 T (by norm_num [T]) hbpT hdelta (fun τ _ ↦ hnoise.hvar τ)
    (α := α) (by norm_num [α]) hpower
  exact ⟨hP, hH, hw, hnoise.indep, hnoise.hHm, hnoise.hbm, hnoise.hHL2, hnoise.hbL2,
    hnoise.hH_mean, hnoise.hb_mean, hbp0, hmono, by norm_num [T], hbpT, hdelta,
    fun τ _ ↦ hnoise.hvar τ, by norm_num [α], hμL, hpower, hbound⟩

end JointWitnesses

end Papers.arxiv_2110_14109
