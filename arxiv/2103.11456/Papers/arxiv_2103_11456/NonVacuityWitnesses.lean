module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2103_11456.LikelihoodProximity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Measure

/-!
# Joint Non-Vacuity Witnesses for Set-Theoretic C-RAN Likelihood Estimation

Constructs explicit, non-degenerate, multi-center (`N = 2`, `Q = 2`) and multi-RRH (`R = 2`,
`M = 1`) joint-hypothesis witnesses for all headline feasibility, projection, priority-weighting,
and central-unit maximum-likelihood consistency theorems in `Papers.arxiv_2103_11456`.

## Main declarations

- `Papers.arxiv_2103_11456.exists_nonzero_mem_iInter_likelihoodConstraintFamily_fin2`:
  joint feasibility witness for Problem 1 with `N = 2` distinct centers `![-1, 1]`, `Q = 2`
  disjoint sample intervals, and priority weights `![1 / 6, 1 / 6, 1 / 3, 1 / 3]`.
- `Papers.arxiv_2103_11456.exists_empty_iInter_nonempty_likelihoodConstraintFamily_fin2`:
  joint inconsistent-feasibility witness (Remark 1) for `N = 2`, `Q = 2` where every individual
  constraint set is nonempty while their intersection is empty.
- `Papers.arxiv_2103_11456.exists_nonneg_proj_nonnegConeSet_witness`:
  strictly nontrivial quadratic-program and KKT projection witness onto `C_{Q+2}` (Proposition 1)
  for `N = 2` distinct centers `![-1, 1]` and mixed-sign weights `![1, -1]`.
- `Papers.arxiv_2103_11456.exists_likelihood_priority_tradeoff_witness`:
  strict priority-weighting trade-off witness for `likelihood_priority_tradeoff` (Remark 1).
- `Papers.arxiv_2103_11456.exists_likelihood_pair_priority_monotone_witness`:
  strict pairwise comparative-statics witness for `likelihood_pair_priority_monotone` (Remark 1).
- `Papers.arxiv_2103_11456.exists_centralUnitMlDecision_eventually_eq_witness`:
  end-to-end multi-RRH (`R = 2`, `M = 1`) witness satisfying all hypotheses (including
  `hMinNondeg`) of `centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq`.

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):

- Problem 1 (``):
  `Papers.arxiv_2103_11456.exists_nonzero_mem_iInter_likelihoodConstraintFamily_fin2`.
- Proposition 1 (``):
  `Papers.arxiv_2103_11456.exists_nonneg_proj_nonnegConeSet_witness`.
- Remark 1 (Empty intersection and priority weights):
  `Papers.arxiv_2103_11456.exists_empty_iInter_nonempty_likelihoodConstraintFamily_fin2`,
  `Papers.arxiv_2103_11456.exists_likelihood_priority_tradeoff_witness`,
  `Papers.arxiv_2103_11456.exists_likelihood_pair_priority_monotone_witness`.
- Central-unit ML decision consistency (``):
  `Papers.arxiv_2103_11456.exists_centralUnitMlDecision_eventually_eq_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11456

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real Set
open scoped InnerProductSpace NNReal Topology

private lemma setIntegral_gaussianPDFReal_pos {S : Set ℝ} (hS : 0 < volume S)
    (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < ∫ t in S, gaussianPDFReal c (gaussianVar σ) t := by
  have hsupp : Function.support (gaussianPDFReal c (gaussianVar σ)) = Set.univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (gaussianPDFReal_pos c (gaussianVar σ) t (gaussianVar_ne_zero hσ)).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg c (gaussianVar σ) t)
    (integrable_gaussianPDFReal c (gaussianVar σ)).integrableOn, hsupp, univ_inter]
  exact hS

private lemma setIntegral_gaussianPDFReal_le_one (S : Set ℝ) (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in S, gaussianPDFReal c (gaussianVar σ) t ≤ 1 := by
  calc ∫ t in S, gaussianPDFReal c (gaussianVar σ) t
      ≤ ∫ t : ℝ, gaussianPDFReal c (gaussianVar σ) t :=
        setIntegral_le_integral (integrable_gaussianPDFReal c (gaussianVar σ))
          (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg c (gaussianVar σ) t)
    _ = 1 := integral_gaussianPDFReal_eq_one c (gaussianVar_ne_zero hσ)

/-! ### Witness 1: Multi-Center Joint Feasibility of Problem 1 -/

/-- Joint non-vacuity witness for Problem 1 (`likelihoodConstraintFamily`) with `N = 2` distinct
centers `![-1, 1]`, `Q = 2` disjoint sample intervals `[-2, 0]` and `[0, 2]`, bounded support
`[-3, 3]`, and priority weights `![1 / 6, 1 / 6, 1 / 3, 1 / 3]`. -/
theorem exists_nonzero_mem_iInter_likelihoodConstraintFamily_fin2 :
    let x : Fin 2 → ℝ := ![-1, 1]
    let a : Fin 2 → ℝ := ![-2, 0]
    let b : Fin 2 → ℝ := ![0, 2]
    let pL : Fin 2 → ℝ := ![0, 0]
    let pH : Fin 2 → ℝ := ![1, 1]
    let S : Set ℝ := Set.Icc (-3 : ℝ) 3
    let β : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    (∀ q : Fin 4, 0 < β q) ∧
    (∑ q : Fin 4, β q = 1) ∧
    β 2 = β 3 ∧
    (∀ q : Fin 2, β (Fin.castSucc (Fin.castSucc q)) < β 3) ∧
    ∃ φ : gaussianSubspace 1 x,
      φ ≠ 0 ∧
      φ ∈ ⋂ q : Fin 4,
        likelihoodConstraintFamily 1 x (a := a) (b := b) (pL := pL) (pH := pH)
          S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) q := by
  intro x a b pL pH S β
  refine ⟨fun q ↦ by fin_cases q <;> norm_num [β],
    by simp [β, Fin.sum_univ_four]; norm_num,
    by norm_num [β],
    fun q ↦ by fin_cases q <;> norm_num [β], ?_⟩
  have hS_vol : 0 < volume S := by rw [Real.volume_Icc]; norm_num
  have hI_pos : 0 < ∫ t in S, gaussianPDFReal (-1) (gaussianVar 1) t :=
    setIntegral_gaussianPDFReal_pos hS_vol (-1) zero_lt_one
  let I : ℝ := ∫ t in S, gaussianPDFReal (-1) (gaussianVar 1) t
  let w : Fin 2 → ℝ := ![1 / I, 0]
  let φ : gaussianSubspace 1 x := weightSynthMap 1 x w
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · exact div_nonneg zero_le_one hI_pos.le
    · exact le_rfl
  have heval : ∀ t : ℝ,
      gaussianSubspaceEval 1 x φ t = (1 / I) * gaussianPDFReal (-1) (gaussianVar 1) t := by
    intro t
    simp [φ, w, x, gaussianSubspaceEval_weightSynthMap, gaussianKernelVal_def, Fin.sum_univ_two]
  have hφ_cone : φ ∈ nonnegConeSet 1 x :=
    mem_nonnegConeSet_iff_exists_weightSynthMap.mpr ⟨w, hw_nn, rfl⟩
  have hφ_norm :
      φ ∈ normalizationSet 1 x S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) := by
    rw [mem_normalizationSet_iff,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval
        1 x S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) φ]
    simp_rw [heval]
    rw [integral_const_mul, one_div_mul_cancel hI_pos.ne']
  have hφ_sample : ∀ q₀ : Fin 2,
      φ ∈ sampleIntervalSet 1 x (a q₀) (b q₀) (pL q₀) (pH q₀) := by
    intro q₀
    have hab : a q₀ ≤ b q₀ := by fin_cases q₀ <;> norm_num [a, b]
    have hsub : Set.Icc (a q₀) (b q₀) ⊆ S := by
      fin_cases q₀ <;> exact Set.Icc_subset_Icc (by norm_num [a, b]) (by norm_num [a, b])
    have hpL : pL q₀ = 0 := by fin_cases q₀ <;> rfl
    have hpH : pH q₀ = 1 := by fin_cases q₀ <;> rfl
    rw [mem_sampleIntervalSet_iff,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x hab φ,
      intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc, hpL, hpH]
    simp_rw [heval]
    have hpt_nn : ∀ t : ℝ, 0 ≤ (1 / I) * gaussianPDFReal (-1) (gaussianVar 1) t := fun t ↦
      mul_nonneg (div_nonneg zero_le_one hI_pos.le) (gaussianPDFReal_nonneg (-1) (gaussianVar 1) t)
    refine ⟨integral_nonneg hpt_nn, ?_⟩
    exact (setIntegral_mono_set
      ((integrable_gaussianPDFReal (-1) (gaussianVar 1)).const_mul (1 / I)).integrableOn
      (ae_of_all _ hpt_nn) (ae_of_all _ fun t ht ↦ hsub ht)).trans_eq
      (by rw [integral_const_mul, one_div_mul_cancel hI_pos.ne'])
  have hφ_ne : φ ≠ 0 := fun hzero ↦ by
    have h0 : gaussianSubspaceEval 1 x φ 0 = 0 := by simp [hzero]
    have hpos : 0 < gaussianSubspaceEval 1 x φ 0 := by
      rw [heval 0]
      exact mul_pos (div_pos zero_lt_one hI_pos)
        (gaussianPDFReal_pos (-1) (gaussianVar 1) 0 (gaussianVar_ne_zero zero_lt_one))
    linarith
  refine ⟨φ, hφ_ne, mem_iInter.mpr fun q ↦ ?_⟩
  refine Fin.lastCases hφ_cone (Fin.lastCases hφ_norm fun q₀ ↦ ?_) q
  simpa [likelihoodConstraintFamily] using hφ_sample q₀

/-! ### Witness 2: Multi-Center Inconsistent Feasibility (Remark 1) -/

/-- Joint non-vacuity witness for inconsistent feasibility (Remark 1) with `N = 2` distinct
centers `![-1, 1]`, `Q = 2` disjoint intervals `[-2, 0]` and `[0, 2]`, lower probability
thresholds `![2, 2]`, and bounded support `[-3, 3]`: every individual constraint set `C_q`
(`q : Fin 4`) is nonempty while `⋂ q : Fin 4, C_q = ∅`. -/
theorem exists_empty_iInter_nonempty_likelihoodConstraintFamily_fin2 :
    let x : Fin 2 → ℝ := ![-1, 1]
    let a : Fin 2 → ℝ := ![-2, 0]
    let b : Fin 2 → ℝ := ![0, 2]
    let pL : Fin 2 → ℝ := ![2, 2]
    let pH : Fin 2 → ℝ := ![3, 3]
    let S : Set ℝ := Set.Icc (-3 : ℝ) 3
    (∀ q : Fin 4,
      (likelihoodConstraintFamily 1 x (a := a) (b := b) (pL := pL) (pH := pH)
        S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) q).Nonempty) ∧
    (⋂ q : Fin 4,
      likelihoodConstraintFamily 1 x (a := a) (b := b) (pL := pL) (pH := pH)
        S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) q) = ∅ := by
  intro x a b pL pH S
  refine ⟨nonempty_likelihoodConstraintFamily (by norm_num) zero_lt_one x a b pL pH
    (fun q ↦ by fin_cases q <;> norm_num [a, b])
    (fun q ↦ by fin_cases q <;> norm_num [pL, pH])
    S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) (by rw [Real.volume_Icc]; norm_num), ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro φ hφ
  rw [mem_iInter] at hφ
  have h0 := hφ 0
  change φ ∈ sampleIntervalSet 1 x (a 0) (b 0) (pL 0) (pH 0) at h0
  have h2 := hφ 2
  change φ ∈ normalizationSet 1 x S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) at h2
  have h3 := hφ 3
  change φ ∈ nonnegConeSet 1 x at h3
  have ha0 : a 0 = -2 := rfl
  have hb0 : b 0 = 0 := rfl
  have hpL0 : pL 0 = 2 := rfl
  have hint_ge : (2 : ℝ) ≤ ∫ t in Set.Icc (-2 : ℝ) 0, gaussianSubspaceEval 1 x φ t := by
    rw [mem_sampleIntervalSet_iff, ha0, hb0, hpL0,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval
        1 x (by norm_num : (-2 : ℝ) ≤ 0) φ,
      intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 0),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at h0
    exact h0.1
  have hint_eq : ∫ t in S, gaussianSubspaceEval 1 x φ t = 1 := by
    rw [mem_normalizationSet_iff,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval
        1 x S measurableSet_Icc (Metric.isBounded_Icc (-3) 3) φ] at h2
    exact h2
  have hsub : Set.Icc (-2 : ℝ) 0 ⊆ S := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hint_le :
      ∫ t in Set.Icc (-2 : ℝ) 0, gaussianSubspaceEval 1 x φ t ≤
        ∫ t in S, gaussianSubspaceEval 1 x φ t :=
    setIntegral_mono_set
      (continuous_gaussianSubspaceEval 1 x φ).continuousOn.integrableOn_Icc
      (ae_of_all _ (gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet 1 h3))
      (ae_of_all _ fun t ht ↦ hsub ht)
  linarith

/-! ### Witness 3: Non-Trivial Quadratic-Program Projection onto `C_{Q+2}` (Proposition 1) -/

/-- Joint non-vacuity witness for Proposition 1 (`exists_nonneg_proj_nonnegConeSet`,
`isMinOn_nonnegGramQuadratic_iff_exists_isQPKKT`) with `N = 2` distinct centers `x = ![-1, 1]` and
mixed-sign weights `v = ![1, -1]`: `φ = weightSynthMap 1 x v` lies outside `nonnegConeSet 1 x`,
and its orthogonal projection onto `nonnegConeSet 1 x` is realized by a QP/KKT minimizer
`wStar ≥ 0` with `Metric.nearestPointProj (nonnegConeSet 1 x) φ ≠ φ`. -/
theorem exists_nonneg_proj_nonnegConeSet_witness :
    let x : Fin 2 → ℝ := ![-1, 1]
    let v : Fin 2 → ℝ := ![1, -1]
    let φ : gaussianSubspace 1 x := weightSynthMap 1 x v
    φ ∉ nonnegConeSet 1 x ∧
    ∃ wStar lam : Fin 2 → ℝ,
      (∀ i : Fin 2, 0 ≤ wStar i) ∧
      IsMinOn (nonnegGramQuadratic 1 x v) {w : Fin 2 → ℝ | ∀ i : Fin 2, 0 ≤ w i} wStar ∧
      Optimization.IsQPKKT (gramMatrix 1 x) (-(Matrix.mulVec (gramMatrix 1 x) v))
        (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 wStar lam ∧
      ((Metric.nearestPointProj (nonnegConeSet 1 x) φ : gaussianSubspace 1 x) : L2Real) =
        ∑ i : Fin 2, wStar i • gaussianAtom 1 (x i) ∧
      Metric.nearestPointProj (nonnegConeSet 1 x) φ ≠ φ := by
  intro x v φ
  have hnot_mem : φ ∉ nonnegConeSet 1 x := by
    intro hmem
    have hnonneg : 0 ≤ gaussianSubspaceEval 1 x φ 10 :=
      gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet 1 hmem 10
    have heval :
        gaussianSubspaceEval 1 x φ 10 =
          (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ *
            (Real.exp (-(10 - (-1 : ℝ)) ^ 2 / (2 * 1 ^ 2)) -
              Real.exp (-(10 - (1 : ℝ)) ^ 2 / (2 * 1 ^ 2))) := by
      simp only [φ, gaussianSubspaceEval_weightSynthMap, Fin.sum_univ_two,
        gaussianKernelVal_eq zero_lt_one]
      simp [v, x]
      ring
    have hexp_lt :
        Real.exp (-(10 - (-1 : ℝ)) ^ 2 / (2 * 1 ^ 2)) <
          Real.exp (-(10 - (1 : ℝ)) ^ 2 / (2 * 1 ^ 2)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpref_pos : 0 < (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hneg : gaussianSubspaceEval 1 x φ 10 < 0 := by
      rw [heval]
      exact mul_neg_of_pos_of_neg hpref_pos (sub_neg.mpr hexp_lt)
    linarith
  obtain ⟨wStar, hwStar_nn, hwStar_min⟩ := exists_isMinOn_nonnegGramQuadratic zero_lt_one x v
  obtain ⟨lam, hkkt⟩ :=
    (isMinOn_nonnegGramQuadratic_iff_exists_isQPKKT 1 x v wStar hwStar_nn).mp hwStar_min
  have hφ_eq : (φ : L2Real) = ∑ i : Fin 2, v i • gaussianAtom 1 (x i) := by
    simp [φ, weightSynthMap, gaussianSubspaceGenerator]
  have hproj_eq :
      ((Metric.nearestPointProj (nonnegConeSet 1 x) φ : gaussianSubspace 1 x) : L2Real) =
        ∑ i : Fin 2, wStar i • gaussianAtom 1 (x i) :=
    nearestPointProj_nonnegConeSet_of_isMinOn zero_lt_one x v wStar φ hφ_eq hwStar_nn hwStar_min
  have hproj_ne : Metric.nearestPointProj (nonnegConeSet 1 x) φ ≠ φ := by
    intro hsame
    have hmem : φ ∈ nonnegConeSet 1 x :=
      hsame ▸ Metric.nearestPointProj_mem_of_isClosed_convex
        (nonempty_nonnegConeSet 1 x) (isClosed_nonnegConeSet zero_lt_one x)
        (convex_nonnegConeSet 1 x) φ
    exact hnot_mem hmem
  exact ⟨hnot_mem, wStar, lam, hwStar_nn, hwStar_min, hkkt, hproj_eq, hproj_ne⟩

/-! ### Witness 4 & 4b: Priority-Weighting Trade-Off and Comparative Statics (Remark 1) -/

private lemma gaussianPDFReal_symm_neg (c : ℝ) (v : ℝ≥0) (t : ℝ) :
    gaussianPDFReal (-c) v (-t) = gaussianPDFReal c v t := by
  simp only [gaussianPDFReal_def, show (-t - -c) ^ 2 = (t - c) ^ 2 by ring]

private lemma intervalIntegral_gaussianPDFReal_neg_Icc (c : ℝ) {σ : ℝ} (a b : ℝ) :
    ∫ t in (-b)..(-a), gaussianPDFReal (-c) (gaussianVar σ) t =
      ∫ t in a..b, gaussianPDFReal c (gaussianVar σ) t := by
  rw [← intervalIntegral.integral_comp_neg fun t ↦ gaussianPDFReal (-c) (gaussianVar σ) t]
  exact intervalIntegral.integral_congr fun t _ ↦ gaussianPDFReal_symm_neg c (gaussianVar σ) t

private lemma intervalIntegral_Icc_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, f t = ∫ t in Set.Icc a b, f t := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma setIntegral_gaussianPDFReal_ge_const {a b k c : ℝ} (hab : a ≤ b)
    (hk : ∀ t ∈ Set.Icc a b, k ≤ gaussianPDFReal c (gaussianVar 1) t) :
    k * (b - a) ≤ ∫ t in Set.Icc a b, gaussianPDFReal c (gaussianVar 1) t := by
  have hc : ∫ _t in Set.Icc a b, k = k * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]; ring
  rw [← hc]
  exact setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
    (integrable_gaussianPDFReal c (gaussianVar 1)).integrableOn measurableSet_Icc hk

private lemma setIntegral_gaussianPDFReal_le_const {a b k c : ℝ} (hab : a ≤ b)
    (hk : ∀ t ∈ Set.Icc a b, gaussianPDFReal c (gaussianVar 1) t ≤ k) :
    ∫ t in Set.Icc a b, gaussianPDFReal c (gaussianVar 1) t ≤ k * (b - a) := by
  have hc : ∫ _t in Set.Icc a b, k = k * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]; ring
  rw [← hc]
  exact setIntegral_mono_on (integrable_gaussianPDFReal c (gaussianVar 1)).integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hk

private lemma inner_intervalIndicatorL2_gaussianAtom (a b : ℝ) (hab : a ≤ b) (μ : ℝ) :
    ⟪intervalIndicatorL2 a b, gaussianAtom 1 μ⟫_ℝ =
      ∫ t in a..b, gaussianPDFReal μ (gaussianVar 1) t := by
  rw [L2.inner_def]
  have hae :
      (fun t : ℝ ↦ ⟪(intervalIndicatorL2 a b : ℝ → ℝ) t, (gaussianAtom 1 μ : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume]
        (Set.Icc a b).indicator (gaussianPDFReal μ (gaussianVar 1)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_indicator_const 2
      measurableSet_Icc.nullMeasurableSet (1 : ℝ) (Or.inr measure_Icc_lt_top.ne)),
      coeFn_gaussianAtom 1 μ] with t ht₁ ht₂
    simp only [intervalIndicatorL2]; rw [ht₁, ht₂, RCLike.inner_apply, conj_trivial]
    by_cases htIcc : t ∈ Set.Icc a b <;> simp [htIcc]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, ← intervalIntegral_Icc_eq hab]

private lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma proj_fin2_symm_add_eq_support (L c : ℝ) (hL : 0 < L) :
    let x : Fin 2 → ℝ := ![-c, c]
    let u0 := projGaussianSubspace 1 x (intervalIndicatorL2 (-L) 0)
    let u1 := projGaussianSubspace 1 x (intervalIndicatorL2 0 L)
    let uS := projGaussianSubspace 1 x (supportIndicatorL2 (Set.Icc (-L) L)
      measurableSet_Icc (Metric.isBounded_Icc (-L) L))
    u0 + u1 = uS ∧ ‖u0‖ ^ 2 = ‖u1‖ ^ 2 := by
  intro x u0 u1 uS
  have hadd : u0 + u1 = uS := by
    refine ext_inner_right ℝ fun φ ↦ ?_
    rw [inner_add_left,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by linarith) φ,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by linarith) φ,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval 1 x
        (Set.Icc (-L) L) measurableSet_Icc (Metric.isBounded_Icc (-L) L) φ,
      ← intervalIntegral_Icc_eq (by linarith : -L ≤ L)]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gaussianSubspaceEval 1 x φ).intervalIntegrable (-L) 0)
      ((continuous_gaussianSubspaceEval 1 x φ).intervalIntegrable 0 L)
  refine ⟨hadd, ?_⟩
  obtain ⟨ζ, hζ_mul, hζ_eq⟩ := exists_gramMatrix_mulVec_eq_projGaussianSubspace 1 x
    (intervalIndicatorL2 (-L) 0)
  let ζ' : Fin 2 → ℝ := ![ζ 1, ζ 0]
  have hG : ∀ i j : Fin 2, gramMatrix 1 x i j = gramMatrix 1 x (1 - i) (1 - j) := fun i j ↦ by
    have hx : ∀ k : Fin 2, x (1 - k) = -x k := fun k ↦ by fin_cases k <;> simp [x]
    rw [gramMatrix_eq_gaussianPDFReal zero_lt_one, gramMatrix_eq_gaussianPDFReal zero_lt_one,
      hx i, hx j, gaussianPDFReal_symm_neg]
  have h00 : gramMatrix 1 x 0 0 = gramMatrix 1 x 1 1 := hG 0 0
  have h10 : gramMatrix 1 x 1 0 = gramMatrix 1 x 0 1 := hG 1 0
  have hζ'_mul : Matrix.mulVec (gramMatrix 1 x) ζ' =
      fun i : Fin 2 ↦ ⟪intervalIndicatorL2 0 L, gaussianAtom 1 (x i)⟫_ℝ := by
    ext i
    rw [inner_intervalIndicatorL2_gaussianAtom 0 L (by linarith) (x i)]
    have hsw : ∫ t in 0..L, gaussianPDFReal (x i) (gaussianVar 1) t =
        ⟪intervalIndicatorL2 (-L) 0, gaussianAtom 1 (x (1 - i))⟫_ℝ := by
      rw [inner_intervalIndicatorL2_gaussianAtom (-L) 0 (by linarith) (x (1 - i))]
      fin_cases i
      · simpa [x] using intervalIntegral_gaussianPDFReal_neg_Icc c (σ := 1) (-L) 0
      · simpa [x] using intervalIntegral_gaussianPDFReal_neg_Icc (-c) (σ := 1) (-L) 0
    rw [hsw]; have hi0 := congr_fun hζ_mul 0; have hi1 := congr_fun hζ_mul 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi0 hi1 ⊢
    fin_cases i
    · change gramMatrix 1 x 0 0 * ζ 1 + gramMatrix 1 x 0 1 * ζ 0 =
        ⟪intervalIndicatorL2 (-L) 0, gaussianAtom 1 (x 1)⟫_ℝ
      rw [h00, ← h10]; linarith
    · change gramMatrix 1 x 1 0 * ζ 1 + gramMatrix 1 x 1 1 * ζ 0 =
        ⟪intervalIndicatorL2 (-L) 0, gaussianAtom 1 (x 0)⟫_ℝ
      rw [h10, ← h00]; linarith
  have hu1_eq := projGaussianSubspace_eq_sum_of_gramMatrix_mulVec 1 x (intervalIndicatorL2 0 L)
    ζ' hζ'_mul
  have hn0 : ‖u0‖ ^ 2 = dotProduct ζ (Matrix.mulVec (gramMatrix 1 x) ζ) := by
    change ‖(u0 : L2Real)‖ ^ 2 = _; rw [hζ_eq, dotProduct_gramMatrix_mulVec]
  have hn1 : ‖u1‖ ^ 2 = dotProduct ζ' (Matrix.mulVec (gramMatrix 1 x) ζ') := by
    change ‖(u1 : L2Real)‖ ^ 2 = _; rw [hu1_eq, dotProduct_gramMatrix_mulVec]
  rw [hn0, hn1]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  change ζ 0 * (gramMatrix 1 x 0 0 * ζ 0 + gramMatrix 1 x 0 1 * ζ 1) +
      ζ 1 * (gramMatrix 1 x 1 0 * ζ 0 + gramMatrix 1 x 1 1 * ζ 1) =
    ζ 1 * (gramMatrix 1 x 0 0 * ζ 1 + gramMatrix 1 x 0 1 * ζ 0) +
      ζ 0 * (gramMatrix 1 x 1 0 * ζ 1 + gramMatrix 1 x 1 1 * ζ 0)
  rw [h00, h10]; ring

private lemma fin2_symm_params_bounds :
    let α : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal (-3) (gaussianVar 1) t
    let γ : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal 3 (gaussianVar 1) t
    0 < α ∧ 0 ≤ γ ∧ 4 * γ < α ∧ α + γ ≤ 1 := by
  intro α γ
  have hα_eq : α = ∫ t in Set.Icc (-5 : ℝ) 0, gaussianPDFReal (-3) (gaussianVar 1) t :=
    intervalIntegral_Icc_eq (by norm_num)
  have hγ_eq : γ = ∫ t in Set.Icc (-5 : ℝ) 0, gaussianPDFReal 3 (gaussianVar 1) t :=
    intervalIntegral_Icc_eq (by norm_num)
  let p : ℝ := (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹
  have hp_pos : 0 < p := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hα_lb : p * Real.exp (-(1 / 2 : ℝ)) * (-2 - (-4)) ≤ α := by
    rw [hα_eq]
    have hsub_lb :
        p * Real.exp (-(1 / 2 : ℝ)) * (-2 - (-4)) ≤
          ∫ t in Set.Icc (-4 : ℝ) (-2), gaussianPDFReal (-3) (gaussianVar 1) t := by
      refine setIntegral_gaussianPDFReal_ge_const (a := -4) (b := -2) (by norm_num) fun t ht ↦ ?_
      rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp_pos.le
      have hsq : (t - (-3 : ℝ)) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      linarith
    have hsub_le :
        ∫ t in Set.Icc (-4 : ℝ) (-2), gaussianPDFReal (-3) (gaussianVar 1) t ≤
          ∫ t in Set.Icc (-5 : ℝ) 0, gaussianPDFReal (-3) (gaussianVar 1) t :=
      setIntegral_mono_set (integrable_gaussianPDFReal (-3) (gaussianVar 1)).integrableOn
        (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg (-3) (gaussianVar 1) t)
        (ae_of_all _ fun t ht ↦ Set.Icc_subset_Icc (by norm_num) (by norm_num) ht)
    exact hsub_lb.trans hsub_le
  have hγ_ub : γ ≤ p * Real.exp (-(9 / 2 : ℝ)) * (0 - (-5)) := by
    rw [hγ_eq]
    refine setIntegral_gaussianPDFReal_le_const (by norm_num) fun t ht ↦ ?_
    rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp_pos.le
    have h1 : (3 : ℝ) ≤ 3 - t := by linarith [ht.2]
    nlinarith [show (9 : ℝ) ≤ (t - 3) ^ 2 by nlinarith]
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_ge_two 4
    have h2 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hgap : 4 * (p * Real.exp (-(9 / 2 : ℝ)) * (0 - (-5))) <
      p * Real.exp (-(1 / 2 : ℝ)) * (-2 - (-4)) := by
    rw [show Real.exp (-(1 / 2 : ℝ)) = Real.exp 4 * Real.exp (-(9 / 2 : ℝ)) by
      rw [← Real.exp_add]; norm_num]
    calc 4 * (p * Real.exp (-(9 / 2 : ℝ)) * (0 - (-5))) = 20 * (p * Real.exp (-(9 / 2 : ℝ))) := by
          ring
      _ < (2 * Real.exp 4) * (p * Real.exp (-(9 / 2 : ℝ))) :=
          mul_lt_mul_of_pos_right (by linarith) (mul_pos hp_pos (Real.exp_pos _))
      _ = p * (Real.exp 4 * Real.exp (-(9 / 2 : ℝ))) * (-2 - (-4)) := by ring
  have hsum_le : α + γ ≤ 1 := by
    have hsymm : γ = ∫ t in (0 : ℝ)..5, gaussianPDFReal (-3) (gaussianVar 1) t := by
      simpa [γ] using (intervalIntegral_gaussianPDFReal_neg_Icc 3 (σ := 1) (-5) 0).symm
    have hcomb : α + γ = ∫ t in (-5 : ℝ)..5, gaussianPDFReal (-3) (gaussianVar 1) t := by
      rw [show α = ∫ t in (-5 : ℝ)..0, gaussianPDFReal (-3) (gaussianVar 1) t from rfl, hsymm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((continuous_gaussianKernelVal 1 (-3)).intervalIntegrable (-5) 0)
        ((continuous_gaussianKernelVal 1 (-3)).intervalIntegrable 0 5)
    rw [hcomb, intervalIntegral_Icc_eq (by norm_num)]
    exact setIntegral_gaussianPDFReal_le_one (Set.Icc (-5) 5) (-3) zero_lt_one
  refine ⟨hα_eq ▸ setIntegral_gaussianPDFReal_pos (by rw [Real.volume_Icc]; norm_num) (-3)
      zero_lt_one,
    hγ_eq ▸ setIntegral_nonneg measurableSet_Icc
      fun t _ ↦ gaussianPDFReal_nonneg 3 (gaussianVar 1) t,
    by linarith, hsum_le⟩

private lemma fin2_symm_inner_formula (w : Fin 2 → ℝ) :
    let x : Fin 2 → ℝ := ![-3, 3]
    let α : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal (-3) (gaussianVar 1) t
    let γ : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal 3 (gaussianVar 1) t
    ⟪projGaussianSubspace 1 x (intervalIndicatorL2 (-5) 0), weightSynthMap 1 x w⟫_ℝ =
      α * w 0 + γ * w 1 ∧
    ⟪projGaussianSubspace 1 x (intervalIndicatorL2 0 5), weightSynthMap 1 x w⟫_ℝ =
      γ * w 0 + α * w 1 := by
  intro x α γ
  have hint_ab : ∀ (lo hi : ℝ) (hlo : lo ≤ hi),
      ⟪projGaussianSubspace 1 x (intervalIndicatorL2 lo hi), weightSynthMap 1 x w⟫_ℝ =
        w 0 * (∫ t in lo..hi, gaussianPDFReal (-3) (gaussianVar 1) t) +
          w 1 * (∫ t in lo..hi, gaussianPDFReal 3 (gaussianVar 1) t) := fun lo hi hlo ↦ by
    rw [inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x hlo]
    simp_rw [show ∀ t : ℝ, gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t =
      w 0 * gaussianPDFReal (-3) (gaussianVar 1) t +
        w 1 * gaussianPDFReal 3 (gaussianVar 1) t from fun t ↦ by
      simp [x, gaussianSubspaceEval_weightSynthMap, gaussianKernelVal_def, Fin.sum_univ_two]]
    have hadd := intervalIntegral.integral_add (μ := volume)
      (((continuous_gaussianKernelVal 1 (-3)).const_mul (w 0)).intervalIntegrable lo hi)
      (((continuous_gaussianKernelVal 1 3).const_mul (w 1)).intervalIntegrable lo hi)
    simp only [gaussianKernelVal_def] at hadd
    rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨by rw [hint_ab (-5) 0 (by norm_num)]; simp only [α, γ]; ring, ?_⟩
  rw [hint_ab 0 5 (by norm_num),
    show ∫ t in (0 : ℝ)..5, gaussianPDFReal (-3) (gaussianVar 1) t = γ by
      simpa [γ] using intervalIntegral_gaussianPDFReal_neg_Icc 3 (σ := 1) (-5) 0,
    show ∫ t in (0 : ℝ)..5, gaussianPDFReal 3 (gaussianVar 1) t = α by
      simpa [α] using intervalIntegral_gaussianPDFReal_neg_Icc (-3) (σ := 1) (-5) 0]
  ring

private lemma dist_sq_normalizationSet (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {x : Fin 2 → ℝ}
    (huS : projGaussianSubspace 1 x (supportIndicatorL2 S hS_meas hS_bdd) ≠ 0)
    (φ : gaussianSubspace 1 x) :
    ‖φ - Metric.nearestPointProj (normalizationSet 1 x S hS_meas hS_bdd) φ‖ ^ 2 =
      (⟪projGaussianSubspace 1 x (supportIndicatorL2 S hS_meas hS_bdd), φ⟫_ℝ - 1) ^ 2 /
        ‖projGaussianSubspace 1 x (supportIndicatorL2 S hS_meas hS_bdd)‖ ^ 2 := by
  let uS := projGaussianSubspace 1 x (supportIndicatorL2 S hS_meas hS_bdd)
  have haS_pos : 0 < ‖uS‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huS)
  rw [nearestPointProj_normalizationSet huS φ]; dsimp only
  change ‖φ - (φ - ((⟪uS, φ⟫_ℝ - 1) / ‖uS‖ ^ 2) • uS)‖ ^ 2 = (⟪uS, φ⟫_ℝ - 1) ^ 2 / ‖uS‖ ^ 2
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  field_simp [haS_pos.ne']

private lemma dist_sq_sampleIntervalSet_of_lt {x : Fin 2 → ℝ} (a b lo hi : ℝ) (hlo : lo ≤ hi)
    (hu : projGaussianSubspace 1 x (intervalIndicatorL2 a b) ≠ 0) (φ : gaussianSubspace 1 x)
    (hlt : ⟪projGaussianSubspace 1 x (intervalIndicatorL2 a b), φ⟫_ℝ < lo) :
    ‖φ - Metric.nearestPointProj (sampleIntervalSet 1 x a b lo hi) φ‖ ^ 2 =
      (lo - ⟪projGaussianSubspace 1 x (intervalIndicatorL2 a b), φ⟫_ℝ) ^ 2 /
        ‖projGaussianSubspace 1 x (intervalIndicatorL2 a b)‖ ^ 2 := by
  let u := projGaussianSubspace 1 x (intervalIndicatorL2 a b)
  have ha_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [nearestPointProj_sampleIntervalSet hlo hu φ]; dsimp only
  change ‖φ - (if 0 < ⟪u, φ⟫_ℝ - hi then φ - ((⟪u, φ⟫_ℝ - hi) / ‖u‖ ^ 2) • u
    else if ⟪u, φ⟫_ℝ - lo < 0 then φ - ((⟪u, φ⟫_ℝ - lo) / ‖u‖ ^ 2) • u else φ)‖ ^ 2 =
    (lo - ⟪u, φ⟫_ℝ) ^ 2 / ‖u‖ ^ 2
  rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith),
    sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  field_simp [ha_pos.ne']; ring

private lemma fin2_symm_fixedPoint_of_ratio (r β₀ βS : ℝ) (hr : 0 < r)
    (hβ₀ : 0 < β₀) (hβS : 0 < βS) (hr_eq : βS / β₀ = r) (hβ_sum : 2 * β₀ + 2 * βS = 1) :
    let x : Fin 2 → ℝ := ![-3, 3]
    let Cfam := likelihoodConstraintFamily 1 x (a := ![-5, 0]) (b := ![0, 5]) (pL := ![2, 2])
      (pH := ![3, 3]) (Set.Icc (-5 : ℝ) 5) measurableSet_Icc (Metric.isBounded_Icc (-5) 5)
    let α : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal (-3) (gaussianVar 1) t
    let γ : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal 3 (gaussianVar 1) t
    let u0 := projGaussianSubspace 1 x (intervalIndicatorL2 (-5) 0)
    let uS := projGaussianSubspace 1 x (supportIndicatorL2 (Set.Icc (-5 : ℝ) 5)
      measurableSet_Icc (Metric.isBounded_Icc (-5) 5))
    let a0 : ℝ := ‖u0‖ ^ 2; let aS : ℝ := ‖uS‖ ^ 2
    let s : ℝ := (2 * aS + r * a0) / (aS + 2 * r * a0)
    let φ : gaussianSubspace 1 x := weightSynthMap 1 x ![s / (α + γ), s / (α + γ)]
    (1 / 2 : ℝ) < s ∧ s < 2 ∧ φ ≠ 0 ∧ φ ∈ nonnegConeSet 1 x ∧ ⟪u0, φ⟫_ℝ = s ∧
    IsMinOn (weightedSqDistObj Cfam ![β₀, β₀, βS, βS]) Set.univ φ ∧
    ‖φ - Metric.nearestPointProj (Cfam 0) φ‖ ^ 2 = (2 - s) ^ 2 / a0 ∧
    ‖φ - Metric.nearestPointProj (Cfam 1) φ‖ ^ 2 = (2 - s) ^ 2 / a0 ∧
    ‖φ - Metric.nearestPointProj (Cfam 2) φ‖ ^ 2 = (2 * s - 1) ^ 2 / aS ∧
    ‖φ - Metric.nearestPointProj (Cfam 3) φ‖ ^ 2 = 0 := by
  intro x Cfam α γ u0 uS a0 aS s φ
  obtain ⟨hadd, hnorm⟩ := proj_fin2_symm_add_eq_support 5 3 (by norm_num)
  obtain ⟨hα_pos, hγ_nn, _, _⟩ := fin2_symm_params_bounds
  let u1 := projGaussianSubspace 1 x (intervalIndicatorL2 0 5)
  change u0 + u1 = uS at hadd; change ‖u0‖ ^ 2 = ‖u1‖ ^ 2 at hnorm
  have hu0_ne : u0 ≠ 0 :=
    projGaussianSubspace_intervalIndicatorL2_ne_zero (by norm_num) zero_lt_one x (by norm_num)
  have hu1_ne : u1 ≠ 0 :=
    projGaussianSubspace_intervalIndicatorL2_ne_zero (by norm_num) zero_lt_one x (by norm_num)
  have huS_ne : uS ≠ 0 :=
    projGaussianSubspace_supportIndicatorL2_ne_zero (by norm_num) zero_lt_one x (Set.Icc (-5) 5)
      measurableSet_Icc (Metric.isBounded_Icc (-5) 5) (by rw [Real.volume_Icc]; norm_num)
  have ha0_pos : 0 < a0 := sq_pos_of_pos (norm_pos_iff.mpr hu0_ne)
  have haS_pos : 0 < aS := sq_pos_of_pos (norm_pos_iff.mpr huS_ne)
  have hden_pos : 0 < aS + 2 * r * a0 := by positivity
  have hs_gt : (1 / 2 : ℝ) < s := by rw [lt_div_iff₀ hden_pos]; nlinarith
  have hs_lt : s < 2 := by rw [div_lt_iff₀ hden_pos]; nlinarith
  have hI_pos : 0 < α + γ := by linarith
  have hu0_in : ⟪u0, φ⟫_ℝ = s := by
    rw [(fin2_symm_inner_formula ![s / (α + γ), s / (α + γ)]).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hI_pos.ne']; ring
  have hu1_in : ⟪u1, φ⟫_ℝ = s := by
    rw [(fin2_symm_inner_formula ![s / (α + γ), s / (α + γ)]).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hI_pos.ne']; ring
  have huS_in : ⟪uS, φ⟫_ℝ = 2 * s := by rw [← hadd, inner_add_left, hu0_in, hu1_in]; ring
  have hφ_cone : φ ∈ nonnegConeSet 1 x := mem_nonnegConeSet_iff_exists_weightSynthMap.mpr
    ⟨![s / (α + γ), s / (α + γ)], fun i ↦ by
      fin_cases i <;> exact (div_pos (by linarith) hI_pos).le, rfl⟩
  have hφ_ne : φ ≠ 0 := fun hz ↦ by rw [hz, inner_zero_right] at hu0_in; linarith
  let β : Fin 4 → ℝ := ![β₀, β₀, βS, βS]
  have hmin : IsMinOn (weightedSqDistObj Cfam β) Set.univ φ := by
    rw [← parallelProjOp_eq_self_iff_isMinOn_weightedSqDistObj
      (nonempty_likelihoodConstraintFamily (by norm_num) zero_lt_one x _ _ _ _
        (fun q ↦ by fin_cases q <;> norm_num) (fun q ↦ by fin_cases q <;> norm_num)
        _ measurableSet_Icc (Metric.isBounded_Icc (-5) 5) (by rw [Real.volume_Icc]; norm_num))
      (isClosed_likelihoodConstraintFamily zero_lt_one x _ _ _ _ _ measurableSet_Icc
        (Metric.isBounded_Icc (-5) 5))
      (convex_likelihoodConstraintFamily 1 x _ _ _ _ _ measurableSet_Icc
        (Metric.isBounded_Icc (-5) 5))
      (fun q ↦ by fin_cases q <;> simp [β, hβ₀.le, hβS.le])
      (by simp [β, Fin.sum_univ_four]; linarith)]
    have hp0 : Metric.nearestPointProj (Cfam 0) φ = φ - ((s - 2) / a0) • u0 := by
      rw [show Cfam 0 = sampleIntervalSet 1 x (-5) 0 2 3 from rfl,
        nearestPointProj_sampleIntervalSet (by norm_num) hu0_ne φ]; dsimp only
      change (if 0 < ⟪u0, φ⟫_ℝ - 3 then φ - ((⟪u0, φ⟫_ℝ - 3) / ‖u0‖ ^ 2) • u0
        else if ⟪u0, φ⟫_ℝ - 2 < 0 then φ - ((⟪u0, φ⟫_ℝ - 2) / ‖u0‖ ^ 2) • u0 else φ) = _
      rw [hu0_in, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_left_iff.mpr (fun h ↦ by linarith)]
    have hp1 : Metric.nearestPointProj (Cfam 1) φ = φ - ((s - 2) / a0) • u1 := by
      rw [show Cfam 1 = sampleIntervalSet 1 x 0 5 2 3 from rfl,
        nearestPointProj_sampleIntervalSet (by norm_num) hu1_ne φ]; dsimp only
      change (if 0 < ⟪u1, φ⟫_ℝ - 3 then φ - ((⟪u1, φ⟫_ℝ - 3) / ‖u1‖ ^ 2) • u1
        else if ⟪u1, φ⟫_ℝ - 2 < 0 then φ - ((⟪u1, φ⟫_ℝ - 2) / ‖u1‖ ^ 2) • u1 else φ) = _
      rw [hu1_in, ← hnorm, ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_left_iff.mpr (fun h ↦ by linarith)]
    have hp2 : Metric.nearestPointProj (Cfam 2) φ = φ - ((2 * s - 1) / aS) • uS := by
      rw [show Cfam 2 = normalizationSet 1 x (Set.Icc (-5) 5) measurableSet_Icc
        (Metric.isBounded_Icc (-5) 5) from rfl, nearestPointProj_normalizationSet huS_ne φ]
      dsimp only; change φ - ((⟪uS, φ⟫_ℝ - 1) / ‖uS‖ ^ 2) • uS = _; rw [huS_in]
    have hp3 : Metric.nearestPointProj (Cfam 3) φ = φ :=
      Metric.nearestPointProj_of_mem (show φ ∈ Cfam 3 from hφ_cone)
    have hcoeff : β₀ * ((s - 2) / a0) + βS * ((2 * s - 1) / aS) = 0 := by
      have hs_eq : s * (aS + 2 * r * a0) = 2 * aS + r * a0 := div_mul_cancel₀ _ hden_pos.ne'
      have hcomb : ((s - 2) / a0) + r * ((2 * s - 1) / aS) = 0 := by
        field_simp [ha0_pos.ne', haS_pos.ne']; linarith
      rw [show βS = r * β₀ by rw [← hr_eq, div_mul_cancel₀ _ hβ₀.ne'],
        show β₀ * ((s - 2) / a0) + r * β₀ * ((2 * s - 1) / aS) =
          β₀ * (((s - 2) / a0) + r * ((2 * s - 1) / aS)) by ring, hcomb, mul_zero]
    rw [parallelProjOp_def, Fin.sum_univ_four, show β 0 = β₀ from rfl, show β 1 = β₀ from rfl,
      show β 2 = βS from rfl, show β 3 = βS from rfl, hp0, hp1, hp2, hp3]
    simp only [smul_sub, smul_smul]
    have hφ_tot : (β₀ • φ + β₀ • φ) + (βS • φ + βS • φ) = (2 * β₀ + 2 * βS) • φ := by
      rw [← add_smul, ← add_smul, ← add_smul]; congr 1; ring
    have hu_tot : ((β₀ * ((s - 2) / a0)) • u0 + (β₀ * ((s - 2) / a0)) • u1) +
        (βS * ((2 * s - 1) / aS)) • uS =
        (β₀ * ((s - 2) / a0) + βS * ((2 * s - 1) / aS)) • uS := by
      rw [← smul_add, hadd, ← add_smul]
    calc (β₀ • φ - (β₀ * ((s - 2) / a0)) • u0 + (β₀ • φ - (β₀ * ((s - 2) / a0)) • u1) +
          (βS • φ - (βS * ((2 * s - 1) / aS)) • uS) + βS • φ)
        = ((β₀ • φ + β₀ • φ) + (βS • φ + βS • φ)) -
            (((β₀ * ((s - 2) / a0)) • u0 + (β₀ * ((s - 2) / a0)) • u1) +
              (βS * ((2 * s - 1) / aS)) • uS) := by abel
      _ = (2 * β₀ + 2 * βS) • φ -
            (β₀ * ((s - 2) / a0) + βS * ((2 * s - 1) / aS)) • uS := by rw [hφ_tot, hu_tot]
      _ = φ := by rw [hβ_sum, one_smul, hcoeff, zero_smul, sub_zero]
  refine ⟨hs_gt, hs_lt, hφ_ne, hφ_cone, hu0_in, hmin, ?_, ?_, ?_, ?_⟩
  · change ‖φ - Metric.nearestPointProj (sampleIntervalSet 1 x (-5) 0 2 3) φ‖ ^ 2 = _
    rw [dist_sq_sampleIntervalSet_of_lt (-5) 0 2 3 (by norm_num) hu0_ne φ
      (by change ⟪u0, φ⟫_ℝ < 2; rw [hu0_in]; exact hs_lt)]
    change (2 - ⟪u0, φ⟫_ℝ) ^ 2 / a0 = _; rw [hu0_in]
  · change ‖φ - Metric.nearestPointProj (sampleIntervalSet 1 x 0 5 2 3) φ‖ ^ 2 = _
    rw [dist_sq_sampleIntervalSet_of_lt 0 5 2 3 (by norm_num) hu1_ne φ
      (by change ⟪u1, φ⟫_ℝ < 2; rw [hu1_in]; exact hs_lt)]
    change (2 - ⟪u1, φ⟫_ℝ) ^ 2 / ‖u1‖ ^ 2 = _; rw [hu1_in, ← hnorm]
  · change ‖φ - Metric.nearestPointProj (normalizationSet 1 x (Set.Icc (-5) 5) measurableSet_Icc
      (Metric.isBounded_Icc (-5) 5)) φ‖ ^ 2 = _
    rw [dist_sq_normalizationSet _ measurableSet_Icc (Metric.isBounded_Icc (-5) 5) huS_ne φ]
    change (⟪uS, φ⟫_ℝ - 1) ^ 2 / aS = _; rw [huS_in]
  · rw [Metric.nearestPointProj_of_mem (show φ ∈ Cfam 3 from hφ_cone), sub_self, norm_zero,
      zero_pow two_ne_zero]

private lemma fin2_symm_tradeoff_alg (a0 aS α γ : ℝ)
    (ha0 : 0 < a0) (haS : 0 < aS) (hα : 0 < α) (hγ : 0 ≤ γ) (h4γ : 4 * γ < α) :
    let sStar : ℝ := (2 * aS + 2 * a0) / (aS + 2 * 2 * a0)
    let t1 : ℝ := sStar + 2 * a0 * (2 * sStar - 1) / (a0 + aS)
    let w0 : ℝ := (α * t1 - γ * sStar) / (α ^ 2 - γ ^ 2)
    let w1 : ℝ := (α * sStar - γ * t1) / (α ^ 2 - γ ^ 2)
    (1 / 2 : ℝ) < sStar ∧ sStar < 2 ∧ sStar < t1 ∧ t1 < 2 ∧ 0 < w0 ∧ 0 < w1 ∧
    ((2 * sStar - 1) ^ 2 / aS + (2 - sStar) ^ 2 / a0 =
      (t1 + sStar - 1) ^ 2 / aS + (2 - t1) ^ 2 / a0) ∧
    (2 * sStar - 1) ^ 2 / aS < (t1 + sStar - 1) ^ 2 / aS := by
  intro sStar t1 w0 w1
  have hden_pos : 0 < aS + 2 * 2 * a0 := by positivity
  have hs_gt : (1 / 2 : ℝ) < sStar := by rw [lt_div_iff₀ hden_pos]; nlinarith
  have hs_lt : sStar < 2 := by rw [div_lt_iff₀ hden_pos]; nlinarith
  have hs_eq : sStar * (aS + 2 * 2 * a0) = 2 * aS + 2 * a0 := div_mul_cancel₀ _ hden_pos.ne'
  have ht1_gt : sStar < t1 := by
    linarith [div_pos (mul_pos (by positivity) (by linarith) : 0 < 2 * a0 * (2 * sStar - 1))
      (by positivity : 0 < a0 + aS)]
  have ht1_lt : t1 < 2 := by
    have hsub : 2 - t1 = (6 * a0 ^ 2) / ((aS + 2 * 2 * a0) * (a0 + aS)) := by
      have ht1_def : t1 = sStar + 2 * a0 * (2 * sStar - 1) / (a0 + aS) := rfl
      rw [ht1_def]; field_simp [hden_pos.ne', (by positivity : 0 < a0 + aS).ne']; nlinarith [hs_eq]
    have hpos : 0 < 6 * a0 ^ 2 / ((aS + 2 * 2 * a0) * (a0 + aS)) := by positivity
    linarith [hsub, hpos]
  have hα_sq_gt : 0 < α ^ 2 - γ ^ 2 := by nlinarith
  have hw0_pos : 0 < w0 := div_pos (by
    nlinarith [mul_le_mul_of_nonneg_left ht1_gt.le hγ,
      mul_lt_mul_of_pos_right (by linarith : γ < α) (by linarith : 0 < sStar)]) hα_sq_gt
  have hw1_pos : 0 < w1 := div_pos (by
    nlinarith [mul_le_mul_of_nonneg_left ht1_lt.le hγ]) hα_sq_gt
  have hsum : (2 * sStar - 1) ^ 2 / aS + (2 - sStar) ^ 2 / a0 =
      (t1 + sStar - 1) ^ 2 / aS + (2 - t1) ^ 2 / a0 := by
    have hδ : t1 - sStar = 2 * a0 * (2 * sStar - 1) / (a0 + aS) := by simp [t1]
    have hlin : (t1 - sStar) * (a0 + aS) + 2 * a0 * (2 * sStar - 1) - 2 * aS * (2 - sStar) = 0 := by
      rw [hδ, div_mul_cancel₀ _ (by positivity : (a0 + aS) ≠ 0)]; linarith [hs_eq]
    have hdiff_id : ((t1 + sStar - 1) ^ 2 - (2 * sStar - 1) ^ 2) * a0 +
        ((2 - t1) ^ 2 - (2 - sStar) ^ 2) * aS = 0 := by
      have hfac : ((t1 + sStar - 1) ^ 2 - (2 * sStar - 1) ^ 2) * a0 +
            ((2 - t1) ^ 2 - (2 - sStar) ^ 2) * aS =
          (t1 - sStar) * ((t1 - sStar) * (a0 + aS) + 2 * a0 * (2 * sStar - 1) -
            2 * aS * (2 - sStar)) := by ring
      rw [hfac, hlin, mul_zero]
    field_simp [ha0.ne', haS.ne']; linarith
  exact ⟨hs_gt, hs_lt, ht1_gt, ht1_lt, hw0_pos, hw1_pos, hsum,
    div_lt_div_of_pos_right (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero) haS⟩

/-- Joint non-vacuity witness for the fixed-weight priority trade-off
(`likelihood_priority_tradeoff`, Remark 1) with `N = 2` (`x = ![-3, 3]`), `Q = 2`
disjoint sample intervals `[-5, 0]` and `[0, 5]`, `pL = ![2, 2]`, `pH = ![3, 3]`,
`S = [-5, 5]`, and priority weights `β = ![1 / 6, 1 / 6, 1 / 3, 1 / 3]`. -/
theorem exists_likelihood_priority_tradeoff_witness :
    let x : Fin 2 → ℝ := ![-3, 3]
    let a : Fin 2 → ℝ := ![-5, 0]
    let b : Fin 2 → ℝ := ![0, 5]
    let pL : Fin 2 → ℝ := ![2, 2]
    let pH : Fin 2 → ℝ := ![3, 3]
    let S : Set ℝ := Set.Icc (-5 : ℝ) 5
    let β : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    let Cfam := likelihoodConstraintFamily 1 x (a := a) (b := b) (pL := pL) (pH := pH)
      S measurableSet_Icc (Metric.isBounded_Icc (-5) 5)
    (∀ q : Fin 4, 0 < β q) ∧ (∑ q : Fin 4, β q = 1) ∧ β 2 = β 3 ∧
    (∀ q : Fin 2, β (Fin.castSucc (Fin.castSucc q)) < β 3) ∧
    (⋂ q : Fin 4, Cfam q) = ∅ ∧
    ∃ φStar ψ : gaussianSubspace 1 x,
      φStar ≠ 0 ∧ ψ ≠ 0 ∧ φStar ≠ ψ ∧
      φStar ∈ nonnegConeSet 1 x ∧ ψ ∈ nonnegConeSet 1 x ∧
      IsMinOn (weightedSqDistObj Cfam β) Set.univ φStar ∧
      ‖φStar - Metric.nearestPointProj (Cfam 2) φStar‖ ^ 2 +
        ‖φStar - Metric.nearestPointProj (Cfam 0) φStar‖ ^ 2 =
      ‖ψ - Metric.nearestPointProj (Cfam 2) ψ‖ ^ 2 +
        ‖ψ - Metric.nearestPointProj (Cfam 0) ψ‖ ^ 2 ∧
      (∀ q : Fin 4, q ≠ 2 → q ≠ 0 →
        ‖φStar - Metric.nearestPointProj (Cfam q) φStar‖ ^ 2 =
          ‖ψ - Metric.nearestPointProj (Cfam q) ψ‖ ^ 2) ∧
      ‖φStar - Metric.nearestPointProj (Cfam 2) φStar‖ ^ 2 <
        ‖ψ - Metric.nearestPointProj (Cfam 2) ψ‖ ^ 2 := by
  intro x a b pL pH S β Cfam
  have hEmpty : (⋂ q : Fin 4, Cfam q) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro φ hφ; rw [mem_iInter] at hφ
    have h0 := hφ 0; change φ ∈ sampleIntervalSet 1 x (-5) 0 2 3 at h0
    have h2 := hφ 2; change φ ∈ normalizationSet 1 x S measurableSet_Icc
      (Metric.isBounded_Icc (-5) 5) at h2
    have h3 := hφ 3; change φ ∈ nonnegConeSet 1 x at h3
    rw [mem_sampleIntervalSet_iff,
      inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval
        1 x (by norm_num : (-5 : ℝ) ≤ 0) φ, intervalIntegral_Icc_eq (by norm_num)] at h0
    rw [mem_normalizationSet_iff,
      inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval
        1 x S measurableSet_Icc (Metric.isBounded_Icc (-5) 5) φ] at h2
    have hle :
        ∫ t in Set.Icc (-5 : ℝ) 0, gaussianSubspaceEval 1 x φ t ≤
          ∫ t in S, gaussianSubspaceEval 1 x φ t :=
      setIntegral_mono_set
        (continuous_gaussianSubspaceEval 1 x φ).continuousOn.integrableOn_Icc
        (ae_of_all _ (gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet 1 h3))
        (ae_of_all _ fun t ht ↦
          Set.Icc_subset_Icc (by norm_num : (-5 : ℝ) ≤ -5) (by norm_num : (0 : ℝ) ≤ 5) ht)
    linarith [h0.1]
  obtain ⟨hadd, hnorm⟩ := proj_fin2_symm_add_eq_support 5 3 (by norm_num)
  obtain ⟨hα_pos, hγ_nn, h4γ_lt_α, _⟩ := fin2_symm_params_bounds
  let α : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal (-3) (gaussianVar 1) t
  let γ : ℝ := ∫ t in (-5 : ℝ)..0, gaussianPDFReal 3 (gaussianVar 1) t
  let u0 := projGaussianSubspace 1 x (intervalIndicatorL2 (-5) 0)
  let u1 := projGaussianSubspace 1 x (intervalIndicatorL2 0 5)
  let uS := projGaussianSubspace 1 x (supportIndicatorL2 S measurableSet_Icc
    (Metric.isBounded_Icc (-5) 5))
  have hu0_ne : u0 ≠ 0 :=
    projGaussianSubspace_intervalIndicatorL2_ne_zero (by norm_num) zero_lt_one x (by norm_num)
  have hu1_ne : u1 ≠ 0 :=
    projGaussianSubspace_intervalIndicatorL2_ne_zero (by norm_num) zero_lt_one x (by norm_num)
  have huS_ne : uS ≠ 0 :=
    projGaussianSubspace_supportIndicatorL2_ne_zero (by norm_num) zero_lt_one x S
      measurableSet_Icc (Metric.isBounded_Icc (-5) 5) (by rw [Real.volume_Icc]; norm_num)
  let a0 : ℝ := ‖u0‖ ^ 2; let aS : ℝ := ‖uS‖ ^ 2
  have ha0_pos : 0 < a0 := sq_pos_of_pos (norm_pos_iff.mpr hu0_ne)
  have haS_pos : 0 < aS := sq_pos_of_pos (norm_pos_iff.mpr huS_ne)
  obtain ⟨_, _, hφStar_ne, hφStar_cone, hφ0, hφStar_min, hd0_φ, hd1_φ, hd2_φ, hd3_φ⟩ :=
    fin2_symm_fixedPoint_of_ratio 2 (1 / 6) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  let sStar : ℝ := (2 * aS + 2 * a0) / (aS + 2 * 2 * a0)
  let cStar : ℝ := sStar / (α + γ)
  let φStar : gaussianSubspace 1 x := weightSynthMap 1 x ![cStar, cStar]
  let t1 : ℝ := sStar + 2 * a0 * (2 * sStar - 1) / (a0 + aS)
  let w0 : ℝ := (α * t1 - γ * sStar) / (α ^ 2 - γ ^ 2)
  let w1 : ℝ := (α * sStar - γ * t1) / (α ^ 2 - γ ^ 2)
  obtain ⟨hs_gt, hs_lt, ht1_gt, ht1_lt, hw0_pos, hw1_pos, halg_sum, halg_lt⟩ :=
    fin2_symm_tradeoff_alg a0 aS α γ ha0_pos haS_pos hα_pos hγ_nn h4γ_lt_α
  have hα_sq_gt : 0 < α ^ 2 - γ ^ 2 := by nlinarith
  let ψ : gaussianSubspace 1 x := weightSynthMap 1 x ![w0, w1]
  have hψ0 : ⟪u0, ψ⟫_ℝ = t1 := by
    rw [(fin2_symm_inner_formula ![w0, w1]).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w0, w1]; field_simp [hα_sq_gt.ne']; ring
  have hψ1 : ⟪u1, ψ⟫_ℝ = sStar := by
    rw [(fin2_symm_inner_formula ![w0, w1]).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w0, w1]; field_simp [hα_sq_gt.ne']; ring
  have hψS : ⟪uS, ψ⟫_ℝ = t1 + sStar := by
    change u0 + u1 = uS at hadd; rw [← hadd, inner_add_left, hψ0, hψ1]
  have hψ_cone : ψ ∈ nonnegConeSet 1 x :=
    mem_nonnegConeSet_iff_exists_weightSynthMap.mpr
      ⟨![w0, w1], fun i ↦ by fin_cases i <;> [exact hw0_pos.le; exact hw1_pos.le], rfl⟩
  have hψ_ne : ψ ≠ 0 := fun hzero ↦ by
    have hz : ⟪u1, ψ⟫_ℝ = 0 := by rw [hzero, inner_zero_right]
    rw [hψ1] at hz
    have hgt : (1 / 2 : ℝ) < sStar := hs_gt
    linarith
  have hφ_ne_ψ : φStar ≠ ψ := fun hsame ↦ by
    have h0 := congr_arg (fun z : gaussianSubspace 1 x ↦ ⟪u0, z⟫_ℝ) hsame
    change ⟪u0, φStar⟫_ℝ = ⟪u0, ψ⟫_ℝ at h0
    rw [hφ0, hψ0] at h0
    change sStar = t1 at h0
    have hlt : sStar < t1 := ht1_gt
    linarith
  have hd_C0_ψ : ‖ψ - Metric.nearestPointProj (Cfam 0) ψ‖ ^ 2 = (2 - t1) ^ 2 / a0 := by
    change ‖ψ - Metric.nearestPointProj (sampleIntervalSet 1 x (-5) 0 2 3) ψ‖ ^ 2 = _
    rw [dist_sq_sampleIntervalSet_of_lt (-5) 0 2 3 (by norm_num) hu0_ne ψ
      (by change ⟪u0, ψ⟫_ℝ < 2; rw [hψ0]; exact ht1_lt)]
    change (2 - ⟪u0, ψ⟫_ℝ) ^ 2 / a0 = _; rw [hψ0]
  have hd_C1_ψ : ‖ψ - Metric.nearestPointProj (Cfam 1) ψ‖ ^ 2 = (2 - sStar) ^ 2 / a0 := by
    change ‖ψ - Metric.nearestPointProj (sampleIntervalSet 1 x 0 5 2 3) ψ‖ ^ 2 = _
    rw [dist_sq_sampleIntervalSet_of_lt 0 5 2 3 (by norm_num) hu1_ne ψ
      (by change ⟪u1, ψ⟫_ℝ < 2; rw [hψ1]; exact hs_lt)]
    change (2 - ⟪u1, ψ⟫_ℝ) ^ 2 / ‖u1‖ ^ 2 = _; rw [hψ1, ← hnorm]
  have hd_C2_ψ : ‖ψ - Metric.nearestPointProj (Cfam 2) ψ‖ ^ 2 = (t1 + sStar - 1) ^ 2 / aS := by
    change ‖ψ - Metric.nearestPointProj (normalizationSet 1 x S measurableSet_Icc
      (Metric.isBounded_Icc (-5) 5)) ψ‖ ^ 2 = _
    rw [dist_sq_normalizationSet S measurableSet_Icc (Metric.isBounded_Icc (-5) 5) huS_ne ψ]
    change (⟪uS, ψ⟫_ℝ - 1) ^ 2 / aS = _; rw [hψS]
  have hd_C3_ψ : ‖ψ - Metric.nearestPointProj (Cfam 3) ψ‖ ^ 2 = 0 := by
    rw [Metric.nearestPointProj_of_mem (show ψ ∈ Cfam 3 from hψ_cone), sub_self, norm_zero,
      zero_pow two_ne_zero]
  refine ⟨fun q ↦ by fin_cases q <;> norm_num [β], by simp [β, Fin.sum_univ_four]; norm_num,
    by norm_num [β], fun q ↦ by fin_cases q <;> norm_num [β], hEmpty, φStar, ψ,
    hφStar_ne, hψ_ne, hφ_ne_ψ, hφStar_cone, hψ_cone, hφStar_min,
    by rw [hd2_φ, hd0_φ, hd_C2_ψ, hd_C0_ψ]; exact halg_sum, ?_,
    by rw [hd2_φ, hd_C2_ψ]; exact halg_lt⟩
  intro q hq2 hq0; fin_cases q
  · exact False.elim (hq0 rfl)
  · change ‖φStar - Metric.nearestPointProj (Cfam 1) φStar‖ ^ 2 =
      ‖ψ - Metric.nearestPointProj (Cfam 1) ψ‖ ^ 2
    rw [hd1_φ, hd_C1_ψ]
  · exact False.elim (hq2 rfl)
  · change ‖φStar - Metric.nearestPointProj (Cfam 3) φStar‖ ^ 2 =
      ‖ψ - Metric.nearestPointProj (Cfam 3) ψ‖ ^ 2
    rw [hd3_φ, hd_C3_ψ]

/-- Joint non-vacuity witness for pairwise comparative statics of priority weights
(`likelihood_pair_priority_monotone`, Remark 1) with `N = 2` (`x = ![-3, 3]`), `Q = 2`
(`a = ![-5, 0]`, `b = ![0, 5]`, `pL = ![2, 2]`, `pH = ![3, 3]`, `S = [-5, 5]`),
rescaling factor `c = 2 / 3`, shift `δ = 1 / 6`, baseline weights
`β₁ = ![1 / 4, 1 / 4, 1 / 4, 1 / 4]`, and shifted weights `β₂ = ![1 / 6, 1 / 6, 1 / 3, 1 / 3]`. -/
theorem exists_likelihood_pair_priority_monotone_witness :
    let x : Fin 2 → ℝ := ![-3, 3]
    let a : Fin 2 → ℝ := ![-5, 0]
    let b : Fin 2 → ℝ := ![0, 5]
    let pL : Fin 2 → ℝ := ![2, 2]
    let pH : Fin 2 → ℝ := ![3, 3]
    let S : Set ℝ := Set.Icc (-5 : ℝ) 5
    let Cfam := likelihoodConstraintFamily 1 x (a := a) (b := b) (pL := pL) (pH := pH)
      S measurableSet_Icc (Metric.isBounded_Icc (-5) 5)
    let β₁ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let β₂ : Fin 4 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    (∀ q : Fin 4, 0 < β₁ q) ∧ (∑ q : Fin 4, β₁ q = 1) ∧
    (∀ q : Fin 4, 0 < β₂ q) ∧ (∑ q : Fin 4, β₂ q = 1) ∧
    (∀ q : Fin 2,
      β₂ (Fin.castSucc (Fin.castSucc q)) = (2 / 3 : ℝ) * β₁ (Fin.castSucc (Fin.castSucc q))) ∧
    β₂ 2 = (2 / 3 : ℝ) * β₁ 2 + (1 / 6 : ℝ) ∧
    β₂ 3 = (2 / 3 : ℝ) * β₁ 3 + (1 / 6 : ℝ) ∧
    ∃ φ₁ φ₂ : gaussianSubspace 1 x,
      IsMinOn (weightedSqDistObj Cfam β₁) Set.univ φ₁ ∧
      IsMinOn (weightedSqDistObj Cfam β₂) Set.univ φ₂ ∧
      ‖φ₂ - Metric.nearestPointProj (Cfam 2) φ₂‖ ^ 2 <
        ‖φ₁ - Metric.nearestPointProj (Cfam 2) φ₁‖ ^ 2 ∧
      ‖φ₂ - Metric.nearestPointProj (Cfam 2) φ₂‖ ^ 2 +
          ‖φ₂ - Metric.nearestPointProj (Cfam 3) φ₂‖ ^ 2 <
        ‖φ₁ - Metric.nearestPointProj (Cfam 2) φ₁‖ ^ 2 +
          ‖φ₁ - Metric.nearestPointProj (Cfam 3) φ₁‖ ^ 2 := by
  intro x a b pL pH S Cfam β₁ β₂
  refine ⟨fun q ↦ by fin_cases q <;> norm_num [β₁], by simp [β₁, Fin.sum_univ_four]; norm_num,
    fun q ↦ by fin_cases q <;> norm_num [β₂], by simp [β₂, Fin.sum_univ_four]; norm_num,
    fun q ↦ by fin_cases q <;> norm_num [β₁, β₂], by norm_num [β₁, β₂], by norm_num [β₁, β₂], ?_⟩
  let u0 := projGaussianSubspace 1 x (intervalIndicatorL2 (-5) 0)
  let uS := projGaussianSubspace 1 x (supportIndicatorL2 S measurableSet_Icc
    (Metric.isBounded_Icc (-5) 5))
  have ha0_pos : 0 < ‖u0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (projGaussianSubspace_intervalIndicatorL2_ne_zero (by norm_num) zero_lt_one x (by norm_num)))
  have haS_pos : 0 < ‖uS‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (projGaussianSubspace_supportIndicatorL2_ne_zero (by norm_num) zero_lt_one x S
      measurableSet_Icc (Metric.isBounded_Icc (-5) 5) (by rw [Real.volume_Icc]; norm_num)))
  obtain ⟨_, _, _, _, _, hmin1, _, _, hd2_1, hd3_1⟩ :=
    fin2_symm_fixedPoint_of_ratio 1 (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨hs2_gt, _, _, _, _, hmin2, _, _, hd2_2, hd3_2⟩ :=
    fin2_symm_fixedPoint_of_ratio 2 (1 / 6) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  let a0 := ‖u0‖ ^ 2; let aS := ‖uS‖ ^ 2
  let s₁ := (2 * aS + 1 * a0) / (aS + 2 * 1 * a0)
  let s₂ := (2 * aS + 2 * a0) / (aS + 2 * 2 * a0)
  change (1 / 2 : ℝ) < s₂ at hs2_gt
  change _ = (2 * s₁ - 1) ^ 2 / aS at hd2_1
  change _ = (2 * s₂ - 1) ^ 2 / aS at hd2_2
  have hs_lt : s₂ < s₁ := by
    have hdiff : s₁ - s₂ = 3 * a0 * aS / ((aS + 2 * a0) * (aS + 4 * a0)) := by
      dsimp only [s₁, s₂]
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    linarith [show 0 < 3 * a0 * aS / ((aS + 2 * a0) * (aS + 4 * a0)) by positivity]
  have hd2_lt : (2 * s₂ - 1) ^ 2 / aS < (2 * s₁ - 1) ^ 2 / aS :=
    div_lt_div_of_pos_right
      (pow_lt_pow_left₀ (by linarith) (by linarith [hs2_gt]) two_ne_zero) haS_pos
  exact ⟨_, _, hmin1, hmin2, by rw [hd2_2, hd2_1]; exact hd2_lt,
    by rw [hd2_2, hd2_1, hd3_2, hd3_1]; linarith⟩

/-! ### Witness 5: End-to-End Multi-RRH Central-Unit ML Consistency -/

private lemma mem_iInter_of_isMinOn_weightedSqDistObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {Cfam : ι → Set H} (hC_ne : ∀ q, (Cfam q).Nonempty)
    (hC_closed : ∀ q, IsClosed (Cfam q)) (hC_conv : ∀ q, Convex ℝ (Cfam q))
    {β : ι → ℝ} (hβ_pos : ∀ q, 0 < β q) (hInter : (⋂ q, Cfam q).Nonempty)
    {φ : H} (hmin : IsMinOn (weightedSqDistObj Cfam β) Set.univ φ) :
    φ ∈ ⋂ q, Cfam q := by
  obtain ⟨φ₀, hφ₀⟩ := hInter; rw [mem_iInter] at hφ₀ ⊢
  have hobj₀ : weightedSqDistObj Cfam β φ₀ = 0 := by
    rw [weightedSqDistObj_def]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [Metric.nearestPointProj_of_mem (hφ₀ q), sub_self, norm_zero, zero_pow two_ne_zero,
        mul_zero]
  have hsum0 : ∑ q : ι, β q * ‖φ - Metric.nearestPointProj (Cfam q) φ‖ ^ 2 = 0 :=
    le_antisymm ((hmin (mem_univ φ₀)).trans_eq hobj₀)
      (weightedSqDistObj_nonneg Cfam (fun q ↦ (hβ_pos q).le) φ)
  intro q
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
    mul_nonneg (hβ_pos q').le (sq_nonneg _)).mp hsum0 q (Finset.mem_univ q)
  have heq : φ = Metric.nearestPointProj (Cfam q) φ := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hβ_pos q).ne')))
  exact heq ▸ Metric.nearestPointProj_mem_of_isClosed_convex (hC_ne q) (hC_closed q) (hC_conv q) φ

private lemma ten_symm_gaussian_bounds :
    let I : ℝ := ∫ t in Set.Icc (-15 : ℝ) 15, gaussianPDFReal 10 (gaussianVar 1) t
    let τ : ℝ := ∫ t in Set.Icc (-15 : ℝ) 0, gaussianPDFReal 10 (gaussianVar 1) t
    let α₁ : ℝ := ∫ t in Set.Icc (-15 : ℝ) 0, gaussianPDFReal (-10) (gaussianVar 1) t
    (∫ t in Set.Icc (-15 : ℝ) 15, gaussianPDFReal (-10) (gaussianVar 1) t = I) ∧
    (∫ t in Set.Icc (0 : ℝ) 15, gaussianPDFReal (-10) (gaussianVar 1) t = τ) ∧
    (∫ t in Set.Icc (0 : ℝ) 15, gaussianPDFReal 10 (gaussianVar 1) t = α₁) ∧
    α₁ + τ = I ∧ 2 / 9 < I ∧ I ≤ 1 ∧ 0 ≤ τ ∧ τ ≤ 15 / 1000000 ∧
    1 / 3 < gaussianPDFReal 10 (gaussianVar 1) 10 ∧
    gaussianPDFReal 10 (gaussianVar 1) 10 ≤ 1 / 2 ∧
    0 < gaussianPDFReal (-10) (gaussianVar 1) 10 ∧
    gaussianPDFReal (-10) (gaussianVar 1) 10 ≤ 1 / 1000000 := by
  intro I τ α₁
  have hsymm_I : ∫ t in Set.Icc (-15 : ℝ) 15, gaussianPDFReal (-10) (gaussianVar 1) t = I := by
    rw [← intervalIntegral_Icc_eq (by norm_num : (-15 : ℝ) ≤ 15)]
    simpa [I, intervalIntegral_Icc_eq (by norm_num : (-15 : ℝ) ≤ 15)] using
      intervalIntegral_gaussianPDFReal_neg_Icc 10 (σ := 1) (-15) 15
  have hsymm_τ : ∫ t in Set.Icc (0 : ℝ) 15, gaussianPDFReal (-10) (gaussianVar 1) t = τ := by
    rw [← intervalIntegral_Icc_eq (by norm_num : (0 : ℝ) ≤ 15)]
    simpa [τ, intervalIntegral_Icc_eq (by norm_num : (-15 : ℝ) ≤ 0)] using
      intervalIntegral_gaussianPDFReal_neg_Icc 10 (σ := 1) (-15) 0
  have hsymm_α : ∫ t in Set.Icc (0 : ℝ) 15, gaussianPDFReal 10 (gaussianVar 1) t = α₁ := by
    rw [← intervalIntegral_Icc_eq (by norm_num : (0 : ℝ) ≤ 15)]
    simpa [α₁, intervalIntegral_Icc_eq (by norm_num : (-15 : ℝ) ≤ 0)] using
      intervalIntegral_gaussianPDFReal_neg_Icc (-10) (σ := 1) (-15) 0
  have hadd : α₁ + τ = I := by
    have hcont : Continuous fun t : ℝ ↦ gaussianPDFReal 10 (gaussianVar 1) t := by
      rw [show (fun t : ℝ ↦ gaussianPDFReal 10 (gaussianVar 1) t) = gaussianKernelVal 1 10 from
        funext fun t ↦ (gaussianKernelVal_def 1 10 t).symm]
      exact continuous_gaussianKernelVal 1 10
    rw [← hsymm_α, ← intervalIntegral_Icc_eq (by norm_num : (0 : ℝ) ≤ 15),
      show τ = ∫ t in (-15 : ℝ)..0, gaussianPDFReal 10 (gaussianVar 1) t from
        (intervalIntegral_Icc_eq (by norm_num)).symm, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-15) 0)
        (hcont.intervalIntegrable 0 15),
      intervalIntegral_Icc_eq (by norm_num : (-15 : ℝ) ≤ 15)]
  have hs_gt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * 1 ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.two_le_pi]
  have hs_lt3 : Real.sqrt (2 * Real.pi * 1 ^ 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hpref_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
    exact hs_lt3
  have hpref_le : (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    exact hs_gt2
  have hexp50 : (1000000 : ℝ) ≤ Real.exp 50 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_ge_two 50
    have h2 : Real.exp 1 ^ 50 = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (1000000 : ℝ) ≤ 2 ^ 50 by norm_num]
  have hI_lb : 2 / 9 < I := by
    have h720 : (7 / 20 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    have hc : ∫ _t in Set.Icc (9 : ℝ) 11, (7 / 60 : ℝ) = 7 / 30 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    have hint1 : (7 / 30 : ℝ) ≤
      ∫ t in Set.Icc (9 : ℝ) 11, gaussianPDFReal 10 (gaussianVar 1) t := by
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (integrable_gaussianPDFReal 10 (gaussianVar 1)).integrableOn measurableSet_Icc
        fun t ht ↦ ?_
      rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]
      have hsq : (t - 10) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hexp : (7 / 20 : ℝ) ≤ Real.exp (-(t - 10) ^ 2 / (2 * 1 ^ 2)) :=
        h720.le.trans (Real.exp_le_exp.mpr (by linarith))
      calc (7 / 60 : ℝ) = (1 / 3) * (7 / 20) := by norm_num
        _ ≤ (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ * Real.exp (-(t - 10) ^ 2 / (2 * 1 ^ 2)) :=
          mul_le_mul hpref_gt.le hexp (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hint2 : ∫ t in Set.Icc (9 : ℝ) 11, gaussianPDFReal 10 (gaussianVar 1) t ≤ I :=
      setIntegral_mono_set (integrable_gaussianPDFReal 10 (gaussianVar 1)).integrableOn
        (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 10 (gaussianVar 1) t)
        (ae_of_all _ fun t ht ↦ Set.Icc_subset_Icc (by norm_num) (by norm_num) ht)
    linarith
  have hτ_nn : 0 ≤ τ :=
    setIntegral_nonneg measurableSet_Icc fun t _ ↦ gaussianPDFReal_nonneg 10 (gaussianVar 1) t
  have hτ_ub : τ ≤ 15 / 1000000 := by
    have hc : ∫ _t in Set.Icc (-15 : ℝ) 0, (1 / 1000000 : ℝ) = 15 / 1000000 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    rw [show τ = ∫ t in Set.Icc (-15 : ℝ) 0, gaussianPDFReal 10 (gaussianVar 1) t from rfl, ← hc]
    refine setIntegral_mono_on (integrable_gaussianPDFReal 10 (gaussianVar 1)).integrableOn
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun t ht ↦ ?_
    rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]
    have h1 : (10 : ℝ) ≤ 10 - t := by linarith [ht.2]
    have hsq : (100 : ℝ) ≤ (t - 10) ^ 2 := by nlinarith
    have hexp : Real.exp (-(t - 10) ^ 2 / (2 * 1 ^ 2)) ≤ 1 / 1000000 := by
      have hle50 : Real.exp (-(t - 10) ^ 2 / (2 * 1 ^ 2)) ≤ Real.exp (-50 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      refine hle50.trans ?_
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp50
    calc (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ * Real.exp (-(t - 10) ^ 2 / (2 * 1 ^ 2))
        ≤ 1 * (1 / 1000000) := mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by norm_num)
      _ = 1 / 1000000 := one_mul _
  have hκ_10 : gaussianPDFReal 10 (gaussianVar 1) 10 = (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ := by
    rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]; simp
  have hκ_neg10_ub : gaussianPDFReal (-10) (gaussianVar 1) 10 ≤ 1 / 1000000 := by
    rw [← gaussianKernelVal_def, gaussianKernelVal_eq zero_lt_one]
    have hexp : Real.exp (-(10 - (-10 : ℝ)) ^ 2 / (2 * 1 ^ 2)) ≤ 1 / 1000000 := by
      have hle50 : Real.exp (-(10 - (-10 : ℝ)) ^ 2 / (2 * 1 ^ 2)) ≤ Real.exp (-50 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      refine hle50.trans ?_
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp50
    calc (Real.sqrt (2 * Real.pi * 1 ^ 2))⁻¹ * Real.exp (-(10 - (-10 : ℝ)) ^ 2 / (2 * 1 ^ 2))
        ≤ 1 * (1 / 1000000) := mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by norm_num)
      _ = 1 / 1000000 := one_mul _
  exact ⟨hsymm_I, hsymm_τ, hsymm_α, hadd, hI_lb,
    setIntegral_gaussianPDFReal_le_one (Set.Icc (-15) 15) 10 zero_lt_one, hτ_nn, hτ_ub,
    hκ_10 ▸ hpref_gt, hκ_10 ▸ hpref_le,
    gaussianPDFReal_pos (-10) (gaussianVar 1) 10 (gaussianVar_ne_zero zero_lt_one), hκ_neg10_ub⟩

private lemma cfam_ten_feas_and_eval_bounds :
    let x : Fin 2 → ℝ := ![-10, 10]
    let S : Set ℝ := Set.Icc (-15 : ℝ) 15
    let CfamPos := likelihoodConstraintFamily 1 x (a := ![-15, 0]) (b := ![0, 15])
      (pL := ![0, 99 / 100]) (pH := ![1 / 100, 1]) S measurableSet_Icc
      (Metric.isBounded_Icc (-15) 15)
    let CfamNeg := likelihoodConstraintFamily 1 x (a := ![-15, 0]) (b := ![0, 15])
      (pL := ![99 / 100, 0]) (pH := ![1, 1 / 100]) S measurableSet_Icc
      (Metric.isBounded_Icc (-15) 15)
    (⋂ q : Fin 4, CfamPos q).Nonempty ∧ (⋂ q : Fin 4, CfamNeg q).Nonempty ∧
    (∀ φ ∈ ⋂ q : Fin 4, CfamPos q, (3 / 10 : ℝ) < gaussianSubspaceEval 1 x φ 10) ∧
    (∀ ψ ∈ ⋂ q : Fin 4, CfamNeg q,
      0 < gaussianSubspaceEval 1 x ψ 10 ∧ gaussianSubspaceEval 1 x ψ 10 < 1 / 20) := by
  intro x S CfamPos CfamNeg
  obtain ⟨hsymm_I, hsymm_τ, hsymm_α, hadd, hI_lb, hI_le, hτ_nn, hτ_ub, hκ10_gt, hκ10_le,
    hκn10_pos, hκn10_le⟩ := ten_symm_gaussian_bounds
  let I : ℝ := ∫ t in Set.Icc (-15 : ℝ) 15, gaussianPDFReal 10 (gaussianVar 1) t
  let τ : ℝ := ∫ t in Set.Icc (-15 : ℝ) 0, gaussianPDFReal 10 (gaussianVar 1) t
  let α₁ : ℝ := ∫ t in Set.Icc (-15 : ℝ) 0, gaussianPDFReal (-10) (gaussianVar 1) t
  have hI_pos : 0 < I := by linarith
  have hα₁_lb : 1 / 5 < α₁ := by linarith
  have heval_w : ∀ (w : Fin 2 → ℝ) (t : ℝ),
      gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t =
        w 0 * gaussianPDFReal (-10) (gaussianVar 1) t +
          w 1 * gaussianPDFReal 10 (gaussianVar 1) t := fun w t ↦ by
    simp [x, gaussianSubspaceEval_weightSynthMap, gaussianKernelVal_def, Fin.sum_univ_two]
  have hint_fn : ∀ (w : Fin 2 → ℝ),
      (∫ t in Set.Icc (-15 : ℝ) 0, gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t =
        w 0 * α₁ + w 1 * τ) ∧
      (∫ t in Set.Icc (0 : ℝ) 15, gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t =
        w 0 * τ + w 1 * α₁) ∧
      (∫ t in S, gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t = (w 0 + w 1) * I) := fun w ↦ by
    have hadd_int : ∀ (A : Set ℝ),
        ∫ t in A, gaussianSubspaceEval 1 x (weightSynthMap 1 x w) t =
          w 0 * (∫ t in A, gaussianPDFReal (-10) (gaussianVar 1) t) +
            w 1 * (∫ t in A, gaussianPDFReal 10 (gaussianVar 1) t) := fun A ↦ by
      simp_rw [heval_w w]
      rw [integral_add
        (((integrable_gaussianPDFReal (-10) (gaussianVar 1)).const_mul (w 0)).integrableOn)
        (((integrable_gaussianPDFReal 10 (gaussianVar 1)).const_mul (w 1)).integrableOn),
        integral_const_mul, integral_const_mul]
    exact ⟨hadd_int (Set.Icc (-15) 0),
      by rw [hadd_int (Set.Icc 0 15), hsymm_τ, hsymm_α],
      by rw [hadd_int S, hsymm_I]; ring⟩
  have hτI_le : (1 / I) * τ ≤ 1 / 100 := by
    have h1 : 1 / I ≤ 9 / 2 := by rw [div_le_iff₀ hI_pos]; linarith
    linarith [mul_le_mul h1 hτ_ub hτ_nn (by norm_num)]
  have hτI_nn : 0 ≤ (1 / I) * τ := mul_nonneg (div_nonneg zero_le_one hI_pos.le) hτ_nn
  have hαI_eq : (1 / I) * α₁ = 1 - (1 / I) * τ := by
    rw [show α₁ = I - τ by linarith]; field_simp [hI_pos.ne']
  have hPos_ne : (⋂ q : Fin 4, CfamPos q).Nonempty := by
    refine ⟨weightSynthMap 1 x ![0, 1 / I], mem_iInter.mpr fun q ↦ ?_⟩
    have hmem_nn : weightSynthMap 1 x ![0, 1 / I] ∈ nonnegConeSet 1 x :=
      mem_nonnegConeSet_iff_exists_weightSynthMap.mpr
        ⟨![0, 1 / I],
          fun i ↦ by fin_cases i <;> [exact le_rfl; exact div_nonneg zero_le_one hI_pos.le], rfl⟩
    fin_cases q
    · change weightSynthMap 1 x ![0, 1 / I] ∈ sampleIntervalSet 1 x (-15) 0 0 (1 / 100)
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn ![0, 1 / I]).1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
      exact ⟨hτI_nn, hτI_le⟩
    · change weightSynthMap 1 x ![0, 1 / I] ∈ sampleIntervalSet 1 x 0 15 (99 / 100) 1
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn ![0, 1 / I]).2.1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, hαI_eq]
      exact ⟨by linarith, by linarith⟩
    · change weightSynthMap 1 x ![0, 1 / I] ∈
        normalizationSet 1 x S measurableSet_Icc (Metric.isBounded_Icc (-15) 15)
      rw [mem_normalizationSet_iff,
        inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval 1 x S
          measurableSet_Icc (Metric.isBounded_Icc (-15) 15), (hint_fn ![0, 1 / I]).2.2]
      simp [inv_mul_cancel₀ hI_pos.ne']
    · exact hmem_nn
  have hNeg_ne : (⋂ q : Fin 4, CfamNeg q).Nonempty := by
    refine ⟨weightSynthMap 1 x ![1 / I, 0], mem_iInter.mpr fun q ↦ ?_⟩
    have hmem_nn : weightSynthMap 1 x ![1 / I, 0] ∈ nonnegConeSet 1 x :=
      mem_nonnegConeSet_iff_exists_weightSynthMap.mpr
        ⟨![1 / I, 0],
          fun i ↦ by fin_cases i <;> [exact div_nonneg zero_le_one hI_pos.le; exact le_rfl], rfl⟩
    fin_cases q
    · change weightSynthMap 1 x ![1 / I, 0] ∈ sampleIntervalSet 1 x (-15) 0 (99 / 100) 1
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn ![1 / I, 0]).1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, hαI_eq]
      exact ⟨by linarith, by linarith⟩
    · change weightSynthMap 1 x ![1 / I, 0] ∈ sampleIntervalSet 1 x 0 15 0 (1 / 100)
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn ![1 / I, 0]).2.1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
      exact ⟨hτI_nn, hτI_le⟩
    · change weightSynthMap 1 x ![1 / I, 0] ∈
        normalizationSet 1 x S measurableSet_Icc (Metric.isBounded_Icc (-15) 15)
      rw [mem_normalizationSet_iff,
        inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval 1 x S
          measurableSet_Icc (Metric.isBounded_Icc (-15) 15), (hint_fn ![1 / I, 0]).2.2]
      simp [inv_mul_cancel₀ hI_pos.ne']
    · exact hmem_nn
  refine ⟨hPos_ne, hNeg_ne, ?_, ?_⟩
  · intro φ hφ; rw [mem_iInter] at hφ
    obtain ⟨w, hw_nn, rfl⟩ :=
      mem_nonnegConeSet_iff_exists_weightSynthMap.mp (show φ ∈ CfamPos 3 from hφ 3)
    have h2 : (w 0 + w 1) * I = 1 := by
      have h := hφ 2
      change weightSynthMap 1 x w ∈ normalizationSet 1 x S measurableSet_Icc
        (Metric.isBounded_Icc (-15) 15) at h
      rw [mem_normalizationSet_iff,
        inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval 1 x S
          measurableSet_Icc (Metric.isBounded_Icc (-15) 15), (hint_fn w).2.2] at h
      exact h
    have h0 : w 0 * α₁ + w 1 * τ ≤ 1 / 100 := by
      have h := hφ 0; change weightSynthMap 1 x w ∈ sampleIntervalSet 1 x (-15) 0 0 (1 / 100) at h
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn w).1] at h
      exact h.2
    have hsum_ge : 1 ≤ w 0 + w 1 := by nlinarith [hw_nn 0, hw_nn 1]
    have hw0_le : w 0 ≤ 1 / 20 := by
      nlinarith [mul_nonneg (hw_nn 1) hτ_nn, mul_le_mul_of_nonneg_left hα₁_lb.le (hw_nn 0)]
    have hw1_ge : 19 / 20 ≤ w 1 := by linarith
    rw [heval_w w 10]
    have ht1 : 0 ≤ w 0 * gaussianPDFReal (-10) (gaussianVar 1) 10 :=
      mul_nonneg (hw_nn 0) hκn10_pos.le
    have hprod_le : (19 / 20 : ℝ) * (1 / 3) ≤ w 1 * gaussianPDFReal 10 (gaussianVar 1) 10 :=
      mul_le_mul hw1_ge hκ10_gt.le (by norm_num) (by linarith)
    linarith [ht1, hprod_le]
  · intro ψ hψ; rw [mem_iInter] at hψ
    obtain ⟨u, hu_nn, rfl⟩ :=
      mem_nonnegConeSet_iff_exists_weightSynthMap.mp (show ψ ∈ CfamNeg 3 from hψ 3)
    have h2 : (u 0 + u 1) * I = 1 := by
      have h := hψ 2
      change weightSynthMap 1 x u ∈ normalizationSet 1 x S measurableSet_Icc
        (Metric.isBounded_Icc (-15) 15) at h
      rw [mem_normalizationSet_iff,
        inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval 1 x S
          measurableSet_Icc (Metric.isBounded_Icc (-15) 15), (hint_fn u).2.2] at h
      exact h
    have hsum_ge : 1 ≤ u 0 + u 1 := by nlinarith [hu_nn 0, hu_nn 1]
    have hsum_lt : u 0 + u 1 < 9 / 2 := by nlinarith
    have h1 : u 0 * τ + u 1 * α₁ ≤ 1 / 100 := by
      have h := hψ 1; change weightSynthMap 1 x u ∈ sampleIntervalSet 1 x 0 15 0 (1 / 100) at h
      rw [mem_sampleIntervalSet_iff,
        inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval 1 x (by norm_num),
        intervalIntegral_Icc_eq (by norm_num), (hint_fn u).2.1] at h
      exact h.2
    have hu1_le : u 1 ≤ 1 / 20 := by
      nlinarith [mul_nonneg (hu_nn 0) hτ_nn, mul_le_mul_of_nonneg_left hα₁_lb.le (hu_nn 1)]
    rw [heval_w u 10]
    refine ⟨?_, ?_⟩
    · have hκ10_pos : 0 < gaussianPDFReal 10 (gaussianVar 1) 10 := by linarith
      by_cases hu0 : 0 < u 0
      · linarith [mul_pos hu0 hκn10_pos, mul_nonneg (hu_nn 1) hκ10_pos.le]
      · have hu1_pos : 0 < u 1 := by linarith [hu_nn 0]
        linarith [mul_nonneg (hu_nn 0) hκn10_pos.le, mul_pos hu1_pos hκ10_pos]
    · have hu0_lt : u 0 ≤ 9 / 2 := by linarith [hu_nn 1]
      have ht1 : u 0 * gaussianPDFReal (-10) (gaussianVar 1) 10 ≤ (9 / 2) * (1 / 1000000) :=
        mul_le_mul hu0_lt hκn10_le hκn10_pos.le (by norm_num)
      have ht2 : u 1 * gaussianPDFReal 10 (gaussianVar 1) 10 ≤ (1 / 20) * (1 / 2) :=
        mul_le_mul hu1_le hκ10_le (by linarith) (by norm_num)
      linarith

/-- End-to-end joint non-vacuity witness for central-unit ML decision consistency
(`centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq`) with `R = 2` RRHs, `M = 1`
complex antenna (`2M = 2`), `N = 2` distinct centers `![-10, 10]`, `Q = 2` intervals, and
universal non-degeneracy `hMinNondeg` over all global minimizers yielding limit decision `+1`. -/
theorem exists_centralUnitMlDecision_eventually_eq_witness :
    let NPos : Fin 2 → ℕ := fun _ ↦ 2
    let NNeg : Fin 2 → ℕ := fun _ ↦ 2
    let σPos : Fin 2 → ℝ := fun _ ↦ 1
    let σNeg : Fin 2 → ℝ := fun _ ↦ 1
    let xPos : ∀ l : Fin 2, Fin (NPos l) → ℝ := fun _ ↦ ![-10, 10]
    let xNeg : ∀ l : Fin 2, Fin (NNeg l) → ℝ := fun _ ↦ ![-10, 10]
    let QPos : Fin 2 → ℕ := fun _ ↦ 2
    let QNeg : Fin 2 → ℕ := fun _ ↦ 2
    let aPos : ∀ l : Fin 2, Fin (QPos l) → ℝ := fun _ ↦ ![-15, 0]
    let bPos : ∀ l : Fin 2, Fin (QPos l) → ℝ := fun _ ↦ ![0, 15]
    let pLPos : ∀ l : Fin 2, Fin (QPos l) → ℝ := fun _ ↦ ![0, 99 / 100]
    let pHPos : ∀ l : Fin 2, Fin (QPos l) → ℝ := fun _ ↦ ![1 / 100, 1]
    let aNeg : ∀ l : Fin 2, Fin (QNeg l) → ℝ := fun _ ↦ ![-15, 0]
    let bNeg : ∀ l : Fin 2, Fin (QNeg l) → ℝ := fun _ ↦ ![0, 15]
    let pLNeg : ∀ l : Fin 2, Fin (QNeg l) → ℝ := fun _ ↦ ![99 / 100, 0]
    let pHNeg : ∀ l : Fin 2, Fin (QNeg l) → ℝ := fun _ ↦ ![1, 1 / 100]
    let SPos : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-15 : ℝ) 15
    let SNeg : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-15 : ℝ) 15
    let βPos : ∀ l : Fin 2, Fin (QPos l + 2) → ℝ := fun _ ↦ ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    let βNeg : ∀ l : Fin 2, Fin (QNeg l + 2) → ℝ := fun _ ↦ ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
    let φPos0 : ∀ l : Fin 2, gaussianSubspace (σPos l) (xPos l) := fun _ ↦ 0
    let φNeg0 : ∀ l : Fin 2, gaussianSubspace (σNeg l) (xNeg l) := fun _ ↦ 0
    let f : Fin 2 → EuclideanSpace ℝ (Fin (2 * 1)) → ℝ := fun _ v ↦ v 0
    let r : Fin 2 → EuclideanSpace ℝ (Fin (2 * 1)) := fun _ ↦ WithLp.toLp 2 ![10, 0]
    let CfamPos := fun l : Fin 2 ↦ likelihoodConstraintFamily (σPos l) (xPos l)
      (a := aPos l) (b := bPos l) (pL := pLPos l) (pH := pHPos l)
      (SPos l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15)
    let CfamNeg := fun l : Fin 2 ↦ likelihoodConstraintFamily (σNeg l) (xNeg l)
      (a := aNeg l) (b := bNeg l) (pL := pLNeg l) (pH := pHNeg l)
      (SNeg l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15)
    (∀ l, 0 < NPos l) ∧ (∀ l, 0 < NNeg l) ∧ (∀ l, 0 < σPos l) ∧ (∀ l, 0 < σNeg l) ∧
    (∀ l q, aPos l q < bPos l q) ∧ (∀ l q, pLPos l q ≤ pHPos l q) ∧
    (∀ l q, aNeg l q < bNeg l q) ∧ (∀ l q, pLNeg l q ≤ pHNeg l q) ∧
    (∀ l, 0 < volume (SPos l)) ∧ (∀ l, 0 < volume (SNeg l)) ∧
    (∀ l q, 0 < βPos l q) ∧ (∀ l, ∑ q, βPos l q = 1) ∧
    (∀ l q, 0 < βNeg l q) ∧ (∀ l, ∑ q, βNeg l q = 1) ∧
    (∀ l, (⋂ q, CfamPos l q).Nonempty) ∧ (∀ l, (⋂ q, CfamNeg l q).Nonempty) ∧
    (∀ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
      (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
      (∀ l, IsMinOn (weightedSqDistObj (CfamPos l) (βPos l)) Set.univ (φPosStar l)) →
      (∀ l, IsMinOn (weightedSqDistObj (CfamNeg l) (βNeg l)) Set.univ (φNegStar l)) →
      (∀ l, 0 < gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l))) ∧
      (∀ l, 0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l))) ∧
      centralUnitLogLikelihoodRatio f
        (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
        (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r ≠ 0) ∧
    ∃ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
      (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
      (∀ l, IsMinOn (weightedSqDistObj (CfamPos l) (βPos l)) Set.univ (φPosStar l)) ∧
      (∀ l, IsMinOn (weightedSqDistObj (CfamNeg l) (βNeg l)) Set.univ (φNegStar l)) ∧
      centralUnitMlDecision f
        (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
        (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r = 1 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (∀ l, 0 < localLikelihoodPos (f l) (gaussianSubspaceEval (σPos l) (xPos l)
          (parallelProjSeq (CfamPos l) (βPos l) (φPos0 l) n)) (r l)) ∧
        (∀ l, 0 < localLikelihoodNeg (f l) (gaussianSubspaceEval (σNeg l) (xNeg l)
          (parallelProjSeq (CfamNeg l) (βNeg l) (φNeg0 l) n)) (r l)) ∧
        centralUnitMlDecision f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l)
            (parallelProjSeq (CfamPos l) (βPos l) (φPos0 l) n))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l)
            (parallelProjSeq (CfamNeg l) (βNeg l) (φNeg0 l) n)) r =
        centralUnitMlDecision f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r ∧
        centralUnitMlDecision f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l)
            (parallelProjSeq (CfamPos l) (βPos l) (φPos0 l) n))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l)
            (parallelProjSeq (CfamNeg l) (βNeg l) (φNeg0 l) n)) r = 1 := by
  intro NPos NNeg σPos σNeg xPos xNeg QPos QNeg aPos bPos pLPos pHPos aNeg bNeg pLNeg pHNeg
    SPos SNeg βPos βNeg φPos0 φNeg0 f r CfamPos CfamNeg
  obtain ⟨hPos_inter, hNeg_inter, hPos_eval, hNeg_eval⟩ := cfam_ten_feas_and_eval_bounds
  have hNPos : ∀ l : Fin 2, 0 < NPos l := fun _ ↦ by norm_num
  have hNNeg : ∀ l : Fin 2, 0 < NNeg l := fun _ ↦ by norm_num
  have hσPos : ∀ l : Fin 2, 0 < σPos l := fun _ ↦ by norm_num
  have hσNeg : ∀ l : Fin 2, 0 < σNeg l := fun _ ↦ by norm_num
  have habPos : ∀ l q, aPos l q < bPos l q := fun _ q ↦ by fin_cases q <;> norm_num [aPos, bPos]
  have hpPos : ∀ l q, pLPos l q ≤ pHPos l q := fun _ q ↦ by fin_cases q <;> norm_num [pLPos, pHPos]
  have habNeg : ∀ l q, aNeg l q < bNeg l q := fun _ q ↦ by fin_cases q <;> norm_num [aNeg, bNeg]
  have hpNeg : ∀ l q, pLNeg l q ≤ pHNeg l q := fun _ q ↦ by fin_cases q <;> norm_num [pLNeg, pHNeg]
  have hSPos_vol : ∀ l : Fin 2, 0 < volume (SPos l) := fun _ ↦ by
    change 0 < volume (Set.Icc (-15 : ℝ) 15); rw [Real.volume_Icc]; norm_num
  have hSNeg_vol : ∀ l : Fin 2, 0 < volume (SNeg l) := hSPos_vol
  have hβPos_pos : ∀ l q, 0 < βPos l q := fun _ q ↦ by fin_cases q <;> norm_num [βPos]
  have hβPos_sum : ∀ l, ∑ q, βPos l q = 1 := fun _ ↦ by
    change ∑ q : Fin 4, (![1 / 6, 1 / 6, 1 / 3, 1 / 3] : Fin 4 → ℝ) q = 1
    simp [Fin.sum_univ_four]; norm_num
  have hβNeg_pos : ∀ l q, 0 < βNeg l q := hβPos_pos
  have hβNeg_sum : ∀ l, ∑ q, βNeg l q = 1 := hβPos_sum
  have hfr : ∀ l : Fin 2, f l (r l) = 10 := fun l ↦ by
    change (WithLp.toLp 2 (![10, 0] : Fin 2 → ℝ)) 0 = 10; rfl
  have hMinLlr :
      ∀ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
        (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
        (∀ l, IsMinOn (weightedSqDistObj (CfamPos l) (βPos l)) Set.univ (φPosStar l)) →
        (∀ l, IsMinOn (weightedSqDistObj (CfamNeg l) (βNeg l)) Set.univ (φNegStar l)) →
        (∀ l, 0 < gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l))) ∧
        (∀ l, 0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l))) ∧
        0 < centralUnitLogLikelihoodRatio f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r := by
    intro φPosStar φNegStar hPosMin hNegMin
    have hPosMem : ∀ l, φPosStar l ∈ ⋂ q, CfamPos l q := fun l ↦
      mem_iInter_of_isMinOn_weightedSqDistObj
        (nonempty_likelihoodConstraintFamily (hNPos l) (hσPos l) (xPos l) (aPos l) (bPos l)
          (pLPos l) (pHPos l) (habPos l) (hpPos l) (SPos l) measurableSet_Icc
          (Metric.isBounded_Icc (-15) 15) (hSPos_vol l))
        (isClosed_likelihoodConstraintFamily (hσPos l) (xPos l) (aPos l) (bPos l)
          (pLPos l) (pHPos l) (SPos l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15))
        (convex_likelihoodConstraintFamily (σPos l) (xPos l) (aPos l) (bPos l)
          (pLPos l) (pHPos l) (SPos l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15))
        (hβPos_pos l) hPos_inter (hPosMin l)
    have hNegMem : ∀ l, φNegStar l ∈ ⋂ q, CfamNeg l q := fun l ↦
      mem_iInter_of_isMinOn_weightedSqDistObj
        (nonempty_likelihoodConstraintFamily (hNNeg l) (hσNeg l) (xNeg l) (aNeg l) (bNeg l)
          (pLNeg l) (pHNeg l) (habNeg l) (hpNeg l) (SNeg l) measurableSet_Icc
          (Metric.isBounded_Icc (-15) 15) (hSNeg_vol l))
        (isClosed_likelihoodConstraintFamily (hσNeg l) (xNeg l) (aNeg l) (bNeg l)
          (pLNeg l) (pHNeg l) (SNeg l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15))
        (convex_likelihoodConstraintFamily (σNeg l) (xNeg l) (aNeg l) (bNeg l)
          (pLNeg l) (pHNeg l) (SNeg l) measurableSet_Icc (Metric.isBounded_Icc (-15) 15))
        (hβNeg_pos l) hNeg_inter (hNegMin l)
    have hpos_val : ∀ l, (3 / 10 : ℝ) <
        gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l)) := fun l ↦
      (hfr l).symm ▸ hPos_eval (φPosStar l) (hPosMem l)
    have hneg_val : ∀ l, 0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l)) ∧
        gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l)) < 1 / 20 := fun l ↦
      (hfr l).symm ▸ hNeg_eval (φNegStar l) (hNegMem l)
    refine ⟨fun l ↦ by linarith [hpos_val l], fun l ↦ (hneg_val l).1, ?_⟩
    rw [centralUnitLogLikelihoodRatio_def, Fin.sum_univ_two]
    have hlog_pos : ∀ l : Fin 2, 0 < Real.log
        (localLikelihoodPos (f l) (gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l)) (r l) /
          localLikelihoodNeg (f l) (gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) (r l)) :=
      fun l ↦ Real.log_pos (by
        rw [localLikelihoodPos_def, localLikelihoodNeg_def, one_lt_div (hneg_val l).1]
        linarith [hpos_val l, (hneg_val l).2])
    exact add_pos (hlog_pos 0) (hlog_pos 1)
  have hMinNondeg :
      ∀ (φPosStar : ∀ l, gaussianSubspace (σPos l) (xPos l))
        (φNegStar : ∀ l, gaussianSubspace (σNeg l) (xNeg l)),
        (∀ l, IsMinOn (weightedSqDistObj (CfamPos l) (βPos l)) Set.univ (φPosStar l)) →
        (∀ l, IsMinOn (weightedSqDistObj (CfamNeg l) (βNeg l)) Set.univ (φNegStar l)) →
        (∀ l, 0 < gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l) (f l (r l))) ∧
        (∀ l, 0 < gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l) (f l (r l))) ∧
        centralUnitLogLikelihoodRatio f
          (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
          (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r ≠ 0 :=
    fun φPosStar φNegStar hp hn ↦
      let ⟨h1, h2, h3⟩ := hMinLlr φPosStar φNegStar hp hn
      ⟨h1, h2, h3.ne'⟩
  obtain ⟨φPosStar, φNegStar, hPosMin, hNegMin, hev⟩ :=
    centralUnitMlDecision_eventually_eq_of_likelihoodParallelProjSeq NPos NNeg hNPos hNNeg σPos σNeg
      hσPos hσNeg xPos xNeg QPos QNeg aPos bPos pLPos pHPos aNeg bNeg pLNeg pHNeg habPos hpPos
      habNeg hpNeg SPos SNeg (fun _ ↦ measurableSet_Icc) (fun _ ↦ Metric.isBounded_Icc (-15) 15)
      hSPos_vol (fun _ ↦ measurableSet_Icc) (fun _ ↦ Metric.isBounded_Icc (-15) 15) hSNeg_vol
      βPos hβPos_pos hβPos_sum βNeg hβNeg_pos hβNeg_sum φPos0 φNeg0 f r hMinNondeg
  have hLimOne : centralUnitMlDecision f
      (fun l ↦ gaussianSubspaceEval (σPos l) (xPos l) (φPosStar l))
      (fun l ↦ gaussianSubspaceEval (σNeg l) (xNeg l) (φNegStar l)) r = 1 := by
    rw [centralUnitMlDecision_def, bpskSgn_eq_one_iff]
    exact (hMinLlr φPosStar φNegStar hPosMin hNegMin).2.2.le
  refine ⟨hNPos, hNNeg, hσPos, hσNeg, habPos, hpPos, habNeg, hpNeg, hSPos_vol, hSNeg_vol,
    hβPos_pos, hβPos_sum, hβNeg_pos, hβNeg_sum, fun _ ↦ hPos_inter, fun _ ↦ hNeg_inter,
    hMinNondeg, φPosStar, φNegStar, hPosMin, hNegMin, hLimOne, ?_⟩
  filter_upwards [hev] with n ⟨hn1, hn2, hnEq⟩
  exact ⟨hn1, hn2, hnEq, hnEq.trans hLimOne⟩

end Papers.arxiv_2103_11456
