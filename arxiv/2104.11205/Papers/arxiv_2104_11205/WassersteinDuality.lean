module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.WassersteinDefs

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Section 2.1 (Part II): Separable Kantorovich–Rubinstein Duality and $W_1$-Metrization

Proves the remaining results of Section 2.1 of Ok & Weaver (`arXiv:2104.11205`) for arbitrary
**separable Borel metric spaces** `[MetricSpace X] [SecondCountableTopology X]
[MeasurableSpace X] [BorelSpace X]` without Polishness (`CompleteSpace` / `StandardBorelSpace`):

1. `wassersteinEDist_one_eq_iSup_separable`, `w1Dist_eq_iSup_abs`, `w1Dist_eq_iSup_lipZero`:
   Kantorovich–Rubinstein duality (eq. (4)).
2. `w1Dist_triangle`, `eq_of_w1Dist_eq_zero`, and non-instance `w1MetricSpace`: $W_1$ is a genuine
   metric on $\Delta_1(X)$.
3. `w1Dist_mix_le`, `w1Dist_mix_left`: affine contraction and homogeneity of $W_1$ under `mix`.
4. `tendsto_toProbabilityMeasure_of_tendsto_w1Dist` and
   `tendsto_w1Dist_iff_weak_and_uniformlyIntegrable`: $W_1$-convergence iff weak convergence plus
   uniform integrability (`main.tex:307-315`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2104_11205

/-! ### 1. Separable Kantorovich–Rubinstein duality (eq. (4)) -/

section SeparableDuality

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem sum_restrict_eq_measure {μ : Measure X} {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {f : X → ι} (hf : Measurable f)
    (E : Set X) (hE : MeasurableSet E) :
    ∑ a : ι, μ (E ∩ f ⁻¹' {a}) = μ E := by
  classical
  have hdisj : Pairwise fun a b : ι ↦ Disjoint (f ⁻¹' {a}) (f ⁻¹' {b}) := fun a b hab ↦
    disjoint_left.2 fun x (hxa : f x = a) (hxb : f x = b) ↦ hab (hxa.symm.trans hxb)
  have hmem : ∀ a ∈ (Finset.univ : Finset ι), MeasurableSet (E ∩ f ⁻¹' {a}) := fun a _ ↦
    hE.inter (hf (measurableSet_singleton a))
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι)
      (fun a ↦ E ∩ f ⁻¹' {a}) :=
    fun a _ b _ hab ↦ (hdisj hab).mono inter_subset_right inter_subset_right
  rw [← measure_biUnion_finset hpair hmem]
  congr 1
  ext x
  simp only [Finset.mem_univ, mem_iUnion, mem_inter_iff, mem_preimage,
    mem_singleton_iff, exists_true_left]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hx, rfl⟩⟩

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private theorem lintegral_indicator_partition {μ : Measure X} {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {f : X → ι} (hf : Measurable f)
    {g : X → ℝ≥0∞} (_hg : Measurable g) :
    ∑ a : ι, ∫⁻ x in f ⁻¹' {a}, g x ∂μ = ∫⁻ x, g x ∂μ := by
  classical
  have hmem : ∀ a ∈ (Finset.univ : Finset ι), MeasurableSet (f ⁻¹' {a}) := fun a _ ↦
    hf (measurableSet_singleton a)
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) (fun a ↦ f ⁻¹' {a}) :=
    fun a _ b _ hab ↦ disjoint_left.2 fun x (hxa : f x = a) (hxb : f x = b) ↦
      hab (hxa.symm.trans hxb)
  rw [← lintegral_biUnion_finset hpair hmem]
  have hunion : (⋃ a ∈ (Finset.univ : Finset ι), f ⁻¹' {a}) = Set.univ := by
    ext x
    simp
  rw [hunion, Measure.restrict_univ]

private theorem lintegral_quantizer_le_add
    (p q : TauCeti.WassersteinSpace 1 X) {ε : ℝ≥0} (hε : 0 < ε) :
    TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) ≤
      (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q))) +
        (ε : ℝ≥0∞) := by
  classical
  set μ : Measure X := deltaOneMeasure p
  set ν : Measure X := deltaOneMeasure q
  set R : ℝ≥0∞ := ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 4 with hδ_def
  have hδ0 : δ ≠ 0 := by simp [hδ_def, ENNReal.div_eq_zero_iff, hε.ne']
  have h4δ : δ + (δ + δ) + δ = (ε : ℝ≥0∞) := by
    rw [hδ_def]
    calc (ε : ℝ≥0∞) / 4 + ((ε : ℝ≥0∞) / 4 + (ε : ℝ≥0∞) / 4) + (ε : ℝ≥0∞) / 4
        = ((ε : ℝ≥0∞) / 4) * 4 := by ring
      _ = (ε : ℝ≥0∞) := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨s, T, hT, hTs, hμT⟩ := TauCeti.exists_eLpNorm_edist_le le_rfl ENNReal.one_ne_top
    p.hasFiniteMoment hδ0
  obtain ⟨s', T', hT', hT's, hνT⟩ := TauCeti.exists_eLpNorm_edist_le le_rfl ENNReal.one_ne_top
    q.hasFiniteMoment hδ0
  have hμT_int : ∫⁻ x, edist x (T x) ∂μ ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ edist x (T x))
      (measurable_edist.comp (measurable_id.prodMk hT)).aestronglyMeasurable] at hμT
    simp_rw [eNorm_eq_self] at hμT
    exact hμT
  have hνT_int : ∫⁻ y, edist y (T' y) ∂ν ≤ δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ edist y (T' y))
      (measurable_edist.comp (measurable_id.prodMk hT')).aestronglyMeasurable] at hνT
    simp_rw [eNorm_eq_self] at hνT
    exact hνT
  let t : Finset X := s ∪ s'
  let ι := {a : X // a ∈ t}
  let Td : X → ι := fun x ↦ ⟨T x, Finset.mem_union_left _ (hTs x)⟩
  let T'd : X → ι := fun y ↦ ⟨T' y, Finset.mem_union_right _ (hT's y)⟩
  have hTd : Measurable Td := hT.subtype_mk
  have hT'd : Measurable T'd := hT'.subtype_mk
  let pw : ι → ℝ≥0∞ := fun a ↦ μ (Td ⁻¹' {a})
  let qw : ι → ℝ≥0∞ := fun b ↦ ν (T'd ⁻¹' {b})
  have hpw_sum : ∑ a : ι, pw a = 1 := by
    simpa [pw] using (sum_restrict_eq_measure hTd Set.univ MeasurableSet.univ (μ := μ)).trans
      measure_univ
  have hqw_sum : ∑ b : ι, qw b = 1 := by
    simpa [qw] using (sum_restrict_eq_measure hT'd Set.univ MeasurableSet.univ (μ := ν)).trans
      measure_univ
  let P : PMF ι := PMF.ofFintype pw hpw_sum
  let Q : PMF ι := PMF.ofFintype qw hqw_sum
  let c : ι × ι → ℝ := fun z ↦ dist z.1.1 z.2.1
  obtain ⟨A, φ, ψ, -, hfeas, hdual_eq⟩ := TauCeti.exists_cost_eq_finiteDualValue c P Q
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty ι := ⟨Td x₀⟩
  let g : ι → ℝ := fun a ↦ ⨅ b : ι, (dist a.1 b.1 - ψ b)
  have hbdd (a : ι) : BddBelow (range fun b : ι ↦ dist a.1 b.1 - ψ b) := Finite.bddBelow_range _
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_le_add fun a a' ↦ by
    rw [← sub_le_iff_le_add, Subtype.dist_eq]
    exact le_ciInf fun b ↦ by linarith [ciInf_le (hbdd a) b, dist_triangle a.1 a'.1 b.1]
  let gRaw : X → ℝ := fun x ↦ if hx : x ∈ (t : Set X) then g ⟨x, hx⟩ else 0
  have hrestrict : (t : Set X).domRestrict gRaw = g := funext fun y ↦ dite_eq_left y.2
  obtain ⟨G, hG_lip, hGg⟩ := LipschitzOnWith.extend_real (lipschitzOnWith_iff_restrict.2
    (hrestrict ▸ hg_lip))
  have hGt (a : ι) : G a.1 = g a := by
    simpa [gRaw, a.2] using (hGg a.2).symm
  have hpw_real_sum : ∑ a : ι, (P a).toReal * g a = ∫ x, G (T x) ∂μ := by
    have hG_int (a : ι) : Integrable ((Td ⁻¹' {a}).indicator fun _ ↦ g a) μ :=
      (integrable_const (g a)).indicator (hTd (measurableSet_singleton a))
    have hfun : (fun x ↦ G (T x)) = fun x ↦ ∑ a : ι, (Td ⁻¹' {a}).indicator (fun _ ↦ g a) x := by
      ext x
      rw [Finset.sum_eq_single (Td x)
        (fun a _ ha ↦ indicator_of_notMem (by simp [ha.symm]) _)
        (fun h ↦ absurd (Finset.mem_univ _) h),
        indicator_of_mem (by simp), hGt (Td x)]
    rw [hfun, integral_finsetSum _ fun a _ ↦ hG_int a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_indicator (hTd (measurableSet_singleton a)), setIntegral_const, smul_eq_mul,
      measureReal_def]
    simp [P, pw]
  have hqw_real_sum : ∑ b : ι, (Q b).toReal * g b = ∫ y, G (T' y) ∂ν := by
    have hG_int (b : ι) : Integrable ((T'd ⁻¹' {b}).indicator fun _ ↦ g b) ν :=
      (integrable_const (g b)).indicator (hT'd (measurableSet_singleton b))
    have hfun : (fun y ↦ G (T' y)) =
        fun y ↦ ∑ b : ι, (T'd ⁻¹' {b}).indicator (fun _ ↦ g b) y := by
      ext y
      rw [Finset.sum_eq_single (T'd y)
        (fun b _ hb ↦ indicator_of_notMem (by simp [hb.symm]) _)
        (fun h ↦ absurd (Finset.mem_univ _) h),
        indicator_of_mem (by simp), hGt (T'd y)]
    rw [hfun, integral_finsetSum _ fun b _ ↦ hG_int b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_indicator (hT'd (measurableSet_singleton b)), setIntegral_const, smul_eq_mul,
      measureReal_def]
    simp [Q, qw]
  have hAcost_le : A.cost c ≤ ∫ x, G (T x) ∂μ - ∫ y, G (T' y) ∂ν := by
    rw [← hpw_real_sum, ← hqw_real_sum, hdual_eq, TauCeti.finiteDualValue_def]
    have h1 : ∑ a : ι, (P a).toReal * φ a ≤ ∑ a : ι, (P a).toReal * g a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (le_ciInf fun b ↦ by linarith [hfeas a b]) ENNReal.toReal_nonneg
    have h2 : ∑ b : ι, (Q b).toReal * ψ b ≤ -∑ b : ι, (Q b).toReal * g b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hb := ciInf_le (hbdd b) b
      rw [dist_self, zero_sub] at hb
      linarith
    linarith
  have hGT_int : Integrable (fun x ↦ G (T x)) μ :=
    (integrable_const (∑ a : ι, |g a|)).mono'
      (hG_lip.continuous.measurable.comp hT).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, show G (T x) = g (Td x) from hGt (Td x)]
        exact Finset.single_le_sum (f := fun a : ι ↦ |g a|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Td x)))
  have hGT'_int : Integrable (fun y ↦ G (T' y)) ν :=
    (integrable_const (∑ b : ι, |g b|)).mono'
      (hG_lip.continuous.measurable.comp hT').aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, show G (T' y) = g (T'd y) from hGt (T'd y)]
        exact Finset.single_le_sum (f := fun b : ι ↦ |g b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (T'd y)))
  have hG_int_p := integrable_of_lipschitzWith p hG_lip
  have hG_int_q := integrable_of_lipschitzWith q hG_lip
  have hT_dist_int : Integrable (fun x ↦ dist x (T x)) μ := by
    have hC : ∀ x, ‖dist x (T x)‖ ≤ dist x x₀ + ∑ a : ι, dist a.1 x₀ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      have hTd_le : dist (T x) x₀ ≤ ∑ a : ι, dist a.1 x₀ :=
        show dist (Td x).1 x₀ ≤ ∑ a : ι, dist a.1 x₀ from
          Finset.single_le_sum (f := fun a : ι ↦ dist a.1 x₀)
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (Td x))
      linarith [dist_triangle x x₀ (T x), dist_comm x₀ (T x)]
    exact ((integrable_dist p x₀).add (integrable_const _)).mono'
      (measurable_dist.comp (measurable_id.prodMk hT)).aestronglyMeasurable (.of_forall hC)
  have hT'_dist_int : Integrable (fun y ↦ dist y (T' y)) ν := by
    have hC : ∀ y, ‖dist y (T' y)‖ ≤ dist y x₀ + ∑ b : ι, dist b.1 x₀ := fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      have hTd_le : dist (T' y) x₀ ≤ ∑ b : ι, dist b.1 x₀ :=
        show dist (T'd y).1 x₀ ≤ ∑ b : ι, dist b.1 x₀ from
          Finset.single_le_sum (f := fun b : ι ↦ dist b.1 x₀)
            (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (T'd y))
      linarith [dist_triangle y x₀ (T' y), dist_comm x₀ (T' y)]
    exact ((integrable_dist q x₀).add (integrable_const _)).mono'
      (measurable_dist.comp (measurable_id.prodMk hT')).aestronglyMeasurable (.of_forall hC)
  have hdiff_p : ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) ≤ δ := by
    have h1 : ∫ x, G (T x) ∂μ - ∫ x, G x ∂μ ≤ ∫ x, dist x (T x) ∂μ := by
      rw [← integral_sub hGT_int hG_int_p]
      refine integral_mono (hGT_int.sub hG_int_p) hT_dist_int fun x ↦ ?_
      have h := hG_lip.dist_le_mul (T x) x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm (T x) x] at h
      exact (le_abs_self _).trans h
    calc ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ)
        ≤ ENNReal.ofReal (∫ x, dist x (T x) ∂μ) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ x, edist x (T x) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hT_dist_int (.of_forall fun _ ↦ dist_nonneg)]
          exact lintegral_congr fun x ↦ edist_dist x (T x) |>.symm
      _ ≤ δ := hμT_int
  have hdiff_q : ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν) ≤ δ := by
    have h1 : ∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν ≤ ∫ y, dist y (T' y) ∂ν := by
      rw [← integral_sub hG_int_q hGT'_int]
      refine integral_mono (hG_int_q.sub hGT'_int) hT'_dist_int fun y ↦ ?_
      have h := hG_lip.dist_le_mul y (T' y)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
      exact (le_abs_self _).trans h
    calc ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν)
        ≤ ENNReal.ofReal (∫ y, dist y (T' y) ∂ν) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ y, edist y (T' y) ∂ν := by
          rw [ofReal_integral_eq_lintegral_ofReal hT'_dist_int (.of_forall fun _ ↦ dist_nonneg)]
          exact lintegral_congr fun y ↦ edist_dist y (T' y) |>.symm
      _ ≤ δ := hνT_int
  have hAcost_R : ENNReal.ofReal (A.cost c) ≤ R + (δ + δ) := by
    have hG_R : ENNReal.ofReal (∫ x, G x ∂μ - ∫ y, G y ∂ν) ≤ R :=
      le_iSup₂ (f := fun (f : X → ℝ) (_ : LipschitzWith 1 f) ↦
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, f y ∂ν)) G hG_lip
    calc ENNReal.ofReal (A.cost c)
        ≤ ENNReal.ofReal ((∫ x, G x ∂μ - ∫ y, G y ∂ν) +
            ((∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) + (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ x, G x ∂μ - ∫ y, G y ∂ν) +
            (ENNReal.ofReal (∫ x, G (T x) ∂μ - ∫ x, G x ∂μ) +
              ENNReal.ofReal (∫ y, G y ∂ν - ∫ y, G (T' y) ∂ν)) :=
          ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le)
      _ ≤ R + (δ + δ) := by gcongr
  -- Explicit finite-partition product coupling on `X × X`
  let w : ι → ι → ℝ≥0∞ := fun a b ↦
    if pw a = 0 ∨ qw b = 0 then 0 else ENNReal.ofReal (A.toRealFun (a, b)) / (pw a * qw b)
  let μa : ι → Measure X := fun a ↦ μ.restrict (Td ⁻¹' {a})
  let νb : ι → Measure X := fun b ↦ ν.restrict (T'd ⁻¹' {b})
  have hμa_fin (a : ι) : IsFiniteMeasure (μa a) := inferInstance
  have hνb_fin (b : ι) : IsFiniteMeasure (νb b) := inferInstance
  have hpw_ne_top (a : ι) : pw a ≠ ∞ := measure_ne_top μ _
  have hqw_ne_top (b : ι) : qw b ≠ ∞ := measure_ne_top ν _
  have hA_row (a : ι) : ∑ b : ι, ENNReal.ofReal (A.toRealFun (a, b)) = pw a := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ A.toRealFun_nonneg (a, b)), A.sum_toRealFun_row a]
    exact ENNReal.ofReal_toReal (hpw_ne_top a)
  have hA_col (b : ι) : ∑ a : ι, ENNReal.ofReal (A.toRealFun (a, b)) = qw b := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ A.toRealFun_nonneg (a, b)), A.sum_toRealFun_col b]
    exact ENNReal.ofReal_toReal (hqw_ne_top b)
  have hA_zero_left {a b : ι} (ha : pw a = 0) : A.toRealFun (a, b) = 0 := by
    have hle : A.toRealFun (a, b) ≤ (P a).toReal := by
      rw [← A.sum_toRealFun_row a]
      exact Finset.single_le_sum (f := fun j : ι ↦ A.toRealFun (a, j))
        (fun _ _ ↦ A.toRealFun_nonneg _) (Finset.mem_univ b)
    have hP0 : (P a).toReal = 0 := by simp [P, pw, ha]
    linarith [A.toRealFun_nonneg (a, b)]
  have hA_zero_right {a b : ι} (hb : qw b = 0) : A.toRealFun (a, b) = 0 := by
    have hle : A.toRealFun (a, b) ≤ (Q b).toReal := by
      rw [← A.sum_toRealFun_col b]
      exact Finset.single_le_sum (f := fun i : ι ↦ A.toRealFun (i, b))
        (fun _ _ ↦ A.toRealFun_nonneg _) (Finset.mem_univ a)
    have hQ0 : (Q b).toReal = 0 := by simp [Q, qw, hb]
    linarith [A.toRealFun_nonneg (a, b)]
  have hw_mul_qw (a b : ι) :
      w a b * qw b = if pw a = 0 then 0 else ENNReal.ofReal (A.toRealFun (a, b)) / pw a := by
    by_cases ha : pw a = 0 <;> by_cases hb : qw b = 0
    · simp [w, ha, hb]
    · simp [w, ha, hb]
    · simp only [w, ha, hb, or_true, ↓reduceIte, zero_mul]
      rw [hA_zero_right hb]
      simp
    · simp only [w, ha, hb, or_self, ↓reduceIte]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha) (Or.inl (hpw_ne_top a)),
        mul_assoc, mul_assoc, ENNReal.inv_mul_cancel hb (hqw_ne_top b), mul_one, ← div_eq_mul_inv]
  have hw_mul_pw (a b : ι) :
      w a b * pw a = if qw b = 0 then 0 else ENNReal.ofReal (A.toRealFun (a, b)) / qw b := by
    by_cases ha : pw a = 0 <;> by_cases hb : qw b = 0
    · simp [w, ha, hb]
    · simp only [w, ha, hb, true_or, ↓reduceIte, zero_mul]
      rw [hA_zero_left ha]
      simp
    · simp [w, ha, hb]
    · simp only [w, ha, hb, or_self, ↓reduceIte]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha) (Or.inl (hpw_ne_top a)),
        mul_assoc, mul_right_comm (pw a)⁻¹ (qw b)⁻¹ (pw a),
        ENNReal.inv_mul_cancel ha (hpw_ne_top a), one_mul, ← div_eq_mul_inv]
  have hw_mul_both (a b : ι) : w a b * (pw a * qw b) = ENNReal.ofReal (A.toRealFun (a, b)) := by
    by_cases ha : pw a = 0 <;> by_cases hb : qw b = 0
    · simp only [w, ha, hb, or_self, ↓reduceIte, zero_mul, hA_zero_left ha, ENNReal.ofReal_zero]
    · simp only [w, ha, hb, true_or, ↓reduceIte, zero_mul, hA_zero_left ha, ENNReal.ofReal_zero]
    · simp only [w, ha, hb, or_true, ↓reduceIte, zero_mul, hA_zero_right hb, ENNReal.ofReal_zero]
    · simp only [w, ha, hb, or_self, ↓reduceIte]
      exact ENNReal.div_mul_cancel (mul_ne_zero ha hb)
        (ENNReal.mul_ne_top (hpw_ne_top a) (hqw_ne_top b))
  have hsum_w_qw (a : ι) : ∑ b : ι, w a b * qw b = if pw a = 0 then 0 else 1 := by
    simp_rw [hw_mul_qw]
    split_ifs with ha
    · simp
    · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hA_row a]
      exact ENNReal.mul_inv_cancel ha (hpw_ne_top a)
  have hsum_w_pw (b : ι) : ∑ a : ι, w a b * pw a = if qw b = 0 then 0 else 1 := by
    simp_rw [hw_mul_pw]
    split_ifs with hb
    · simp
    · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hA_col b]
      exact ENNReal.mul_inv_cancel hb (hqw_ne_top b)
  let π : Measure (X × X) := ∑ a : ι, ∑ b : ι, w a b • ((μa a).prod (νb b))
  have hπ_cpl : TauCeti.IsCoupling π μ ν := by
    constructor
    · ext E hE
      rw [Measure.fst_apply hE, ← Set.prod_univ]
      simp only [π, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.prod_prod]
      have h_b (a : ι) :
          ∑ b : ι, w a b * (μa a E * νb b Set.univ) = μ (E ∩ Td ⁻¹' {a}) := by
        have hμa_E : μa a E = μ (E ∩ Td ⁻¹' {a}) := by
          rw [Measure.restrict_apply hE]
        have hνb_univ (b : ι) : νb b Set.univ = qw b := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        simp_rw [hμa_E, hνb_univ, mul_left_comm (w a _), ← Finset.mul_sum, hsum_w_qw a]
        split_ifs with ha
        · simp [measure_mono_null inter_subset_right ha]
        · simp
      simp_rw [h_b]
      exact sum_restrict_eq_measure hTd E hE
    · ext E hE
      rw [Measure.snd_apply hE, ← Set.univ_prod]
      simp only [π, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.prod_prod]
      rw [Finset.sum_comm]
      have h_a (b : ι) :
          ∑ a : ι, w a b * (μa a Set.univ * νb b E) = ν (E ∩ T'd ⁻¹' {b}) := by
        have hνb_E : νb b E = ν (E ∩ T'd ⁻¹' {b}) := by
          rw [Measure.restrict_apply hE]
        have hμa_univ (a : ι) : μa a Set.univ = pw a := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        simp_rw [hνb_E, hμa_univ, ← mul_assoc, ← Finset.sum_mul, hsum_w_pw b]
        split_ifs with hb
        · simp [measure_mono_null inter_subset_right hb]
        · simp
      simp_rw [h_a]
      exact sum_restrict_eq_measure hT'd E hE
  have hπ_cost :
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π ≤ R + (ε : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [eNorm_eq_self, π, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
    have hterm (a b : ι) :
        w a b * ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b)) ≤
          (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) +
            ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1 +
            (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b) := by
      have hle_prod :
          ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b)) ≤
            (∫⁻ x, edist x a.1 ∂(μa a)) * qw b +
              edist a.1 b.1 * (pw a * qw b) +
              pw a * (∫⁻ y, edist y b.1 ∂(νb b)) := by
        have htri : ∀ z : X × X, edist z.1 z.2 ≤
            edist z.1 a.1 + edist a.1 b.1 + edist z.2 b.1 := fun z ↦ by
          calc edist z.1 z.2 ≤ edist z.1 a.1 + edist a.1 z.2 := edist_triangle _ _ _
            _ ≤ edist z.1 a.1 + (edist a.1 b.1 + edist b.1 z.2) :=
              add_le_add le_rfl (edist_triangle a.1 b.1 z.2)
            _ = edist z.1 a.1 + edist a.1 b.1 + edist z.2 b.1 := by
              rw [add_assoc, edist_comm b.1 z.2]
        have hm2 : Measurable (fun _ : X × X ↦ edist a.1 b.1) := measurable_const
        have hm3 : Measurable (fun z : X × X ↦ edist z.2 b.1) :=
          measurable_edist.comp (measurable_snd.prodMk measurable_const)
        calc ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b))
            ≤ ∫⁻ z : X × X, edist z.1 a.1 + edist a.1 b.1 + edist z.2 b.1 ∂((μa a).prod (νb b)) :=
              lintegral_mono htri
          _ = ∫⁻ z, edist z.1 a.1 ∂((μa a).prod (νb b)) +
                ∫⁻ _ : X × X, edist a.1 b.1 ∂((μa a).prod (νb b)) +
                ∫⁻ z, edist z.2 b.1 ∂((μa a).prod (νb b)) := by
              rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2]
          _ = (∫⁻ x, edist x a.1 ∂(μa a)) * qw b +
                edist a.1 b.1 * (pw a * qw b) +
                pw a * (∫⁻ y, edist y b.1 ∂(νb b)) := by
              have hA1 : ∫⁻ z, edist z.1 a.1 ∂((μa a).prod (νb b)) =
                  (∫⁻ x, edist x a.1 ∂(μa a)) * qw b := by
                have h := lintegral_prod_mul (μ := μa a) (ν := νb b)
                  (f := fun x ↦ edist x a.1) (g := fun _ ↦ (1 : ℝ≥0∞))
                  measurable_edist_left.aemeasurable aemeasurable_const
                simpa [νb, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
              have hA2 : ∫⁻ _ : X × X, edist a.1 b.1 ∂((μa a).prod (νb b)) =
                  edist a.1 b.1 * (pw a * qw b) := by
                rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
                simp [μa, νb, Measure.restrict_apply MeasurableSet.univ]
                rfl
              have hA3 : ∫⁻ z, edist z.2 b.1 ∂((μa a).prod (νb b)) =
                  pw a * (∫⁻ y, edist y b.1 ∂(νb b)) := by
                have h := lintegral_prod_mul (μ := μa a) (ν := νb b)
                  (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun y ↦ edist y b.1)
                  aemeasurable_const measurable_edist_left.aemeasurable
                simpa [μa, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
              rw [hA1, hA2, hA3]
      calc w a b * ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b))
          ≤ w a b * ((∫⁻ x, edist x a.1 ∂(μa a)) * qw b +
              edist a.1 b.1 * (pw a * qw b) + pw a * (∫⁻ y, edist y b.1 ∂(νb b))) := by gcongr
        _ = (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) +
              (w a b * (pw a * qw b)) * edist a.1 b.1 +
              (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b) := by ring
        _ = (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) +
              ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1 +
              (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b) := by rw [hw_mul_both a b]
    have hsum_all :
        ∑ a : ι, ∑ b : ι, w a b * ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b)) ≤
          (∑ a : ι, ∑ b : ι, (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a)) +
            (∑ a : ι, ∑ b : ι, ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1) +
            (∑ a : ι, ∑ b : ι, (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b)) := by
      calc ∑ a : ι, ∑ b : ι, w a b * ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b))
          ≤ ∑ a : ι, ∑ b : ι, ((w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) +
              ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1 +
              (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b)) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hpart1 :
        ∑ a : ι, ∑ b : ι, (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) ≤ δ := by
      have h_inner (a : ι) :
          ∑ b : ι, (w a b * qw b) * ∫⁻ x, edist x a.1 ∂(μa a) =
            ∫⁻ x in Td ⁻¹' {a}, edist x (T x) ∂μ := by
        rw [← Finset.sum_mul, hsum_w_qw a]
        have heq : ∫⁻ x, edist x a.1 ∂(μa a) = ∫⁻ x in Td ⁻¹' {a}, edist x (T x) ∂μ := by
          refine setLIntegral_congr_fun (hTd (measurableSet_singleton a)) fun x hx ↦ ?_
          have hTx : T x = a.1 := congrArg Subtype.val hx
          rw [hTx]
        rw [heq]
        split_ifs with ha
        · simp [Measure.restrict_eq_zero.2 ha]
        · simp
      simp_rw [h_inner]
      exact (lintegral_indicator_partition hTd (g := fun x ↦ edist x (T x))
        (measurable_edist.comp (measurable_id.prodMk hT))).le.trans hμT_int
    have hpart2 :
        ∑ a : ι, ∑ b : ι, ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1 ≤ R + (δ + δ) := by
      have h_eq : ∑ a : ι, ∑ b : ι, ENNReal.ofReal (A.toRealFun (a, b)) * edist a.1 b.1 =
          ENNReal.ofReal (A.cost c) := by
        simp_rw [edist_dist, ← ENNReal.ofReal_mul (A.toRealFun_nonneg _)]
        simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦
          mul_nonneg (A.toRealFun_nonneg _) dist_nonneg)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (A.toRealFun_nonneg (a, b)) dist_nonneg)]
        rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
        simp only [c, mul_comm]
      rw [h_eq]
      exact hAcost_R
    have hpart3 :
        ∑ a : ι, ∑ b : ι, (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b) ≤ δ := by
      rw [Finset.sum_comm]
      have h_inner (b : ι) :
          ∑ a : ι, (w a b * pw a) * ∫⁻ y, edist y b.1 ∂(νb b) =
            ∫⁻ y in T'd ⁻¹' {b}, edist y (T' y) ∂ν := by
        rw [← Finset.sum_mul, hsum_w_pw b]
        have heq : ∫⁻ y, edist y b.1 ∂(νb b) = ∫⁻ y in T'd ⁻¹' {b}, edist y (T' y) ∂ν := by
          refine setLIntegral_congr_fun (hT'd (measurableSet_singleton b)) fun y hy ↦ ?_
          have hTy : T' y = b.1 := congrArg Subtype.val hy
          rw [hTy]
        rw [heq]
        split_ifs with hb
        · simp [Measure.restrict_eq_zero.2 hb]
        · simp
      simp_rw [h_inner]
      exact (lintegral_indicator_partition hT'd (g := fun y ↦ edist y (T' y))
        (measurable_edist.comp (measurable_id.prodMk hT'))).le.trans hνT_int
    calc ∑ a : ι, ∑ b : ι, w a b * ∫⁻ z : X × X, edist z.1 z.2 ∂((μa a).prod (νb b))
        ≤ δ + (R + (δ + δ)) + δ := hsum_all.trans (add_le_add (add_le_add hpart1 hpart2) hpart3)
      _ = R + (δ + (δ + δ) + δ) := by ring
      _ = R + ε := by rw [h4δ]
  exact (TauCeti.wassersteinEDist_le hπ_cpl 1).trans hπ_cost

/-- **Kantorovich–Rubinstein duality on arbitrary separable Borel metric spaces**, without
requiring completeness or `StandardBorelSpace`. -/
theorem wassersteinEDist_one_eq_iSup_separable (p q : TauCeti.WassersteinSpace 1 X) :
    TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (iSup₂_le fun f hf ↦ TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hf (integrable_of_lipschitzWith p hf) (integrable_of_lipschitzWith q hf))
  exact lintegral_quantizer_le_add p q hε

/-- **Basepointed Kantorovich–Rubinstein duality** over `OptimalTransport.LipZero X e`. -/
theorem wassersteinEDist_one_eq_iSup_lipZero (e : X) (p q : TauCeti.WassersteinSpace 1 X) :
    TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) =
      ⨆ (f : OptimalTransport.LipZero X e) (_ : ‖f‖ ≤ 1),
        ENNReal.ofReal (∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)) := by
  rw [wassersteinEDist_one_eq_iSup_separable p q]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun f hf ↦ ?_)
  · have hglip : LipschitzWith 1 (fun x ↦ f x - f e) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
    let g : OptimalTransport.LipZero X e := ⟨fun x ↦ f x - f e, ⟨1, hglip⟩, sub_self (f e)⟩
    have hg_coe (x : X) : g x = f x - f e := rfl
    have hg1 : ‖g‖ ≤ 1 := (OptimalTransport.LipZero.norm_le_one_iff_lipschitzWith g).2
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [Real.dist_eq, hg_coe, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
          hf.dist_le_mul x y)
    refine le_iSup₂_of_le g hg1 (le_of_eq ?_)
    have hfp := integrable_of_lipschitzWith p hf
    have hfq := integrable_of_lipschitzWith q hf
    simp_rw [hg_coe]
    rw [integral_sub hfp (integrable_const _), integral_sub hfq (integrable_const _),
      integral_const, integral_const, probReal_univ, probReal_univ, one_smul,
      sub_sub_sub_cancel_right]
  · have hflip := (OptimalTransport.LipZero.norm_le_one_iff_lipschitzWith f).1 hf
    exact le_iSup₂_of_le (⇑f) hflip le_rfl

/-- Real-valued Kantorovich–Rubinstein formula:
$W_1(p, q) = \sup \{ |\int f\,dp - \int f\,dq| : \mathrm{Lip}(f) \le 1 \}$. -/
theorem w1Dist_eq_iSup_abs (p q : TauCeti.WassersteinSpace 1 X) :
    w1Dist p q =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| = r} := by
  let S : Set ℝ := {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
    |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| = r}
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
  have hS_bdd : BddAbove S := ⟨w1Dist p q, by
    rintro _ ⟨f, hf, rfl⟩; exact abs_integral_sub_le_w1Dist p q hf⟩
  refine le_antisymm ?_
    (csSup_le hS_ne fun _ ⟨f, hf, hr⟩ ↦ hr ▸ abs_integral_sub_le_w1Dist p q hf)
  have hle : ENNReal.ofReal (w1Dist p q) ≤ ENNReal.ofReal (sSup S) := by
    rw [ofReal_w1Dist, wassersteinEDist_one_eq_iSup_separable]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (le_csSup hS_bdd ⟨f, hf, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (le_trans (abs_nonneg _)
    (le_csSup hS_bdd ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩))).1 hle

/-- Real-valued basepointed Kantorovich–Rubinstein formula over `OptimalTransport.LipZero X e`. -/
theorem w1Dist_eq_iSup_lipZero (e : X) (p q : TauCeti.WassersteinSpace 1 X) :
    w1Dist p q =
      sSup {r : ℝ | ∃ f : OptimalTransport.LipZero X e, ‖f‖ ≤ 1 ∧
        |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| = r} := by
  let S : Set ℝ := {r : ℝ | ∃ f : OptimalTransport.LipZero X e, ‖f‖ ≤ 1 ∧
    |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| = r}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hS_bdd : BddAbove S := ⟨w1Dist p q, by
    rintro _ ⟨f, hf, rfl⟩
    have hflip := (OptimalTransport.LipZero.norm_le_one_iff_lipschitzWith f).1 hf
    exact abs_integral_sub_le_w1Dist p q hflip⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨f, hf, hr⟩ ↦ hr ▸
    abs_integral_sub_le_w1Dist p q
      ((OptimalTransport.LipZero.norm_le_one_iff_lipschitzWith f).1 hf))
  have hle : ENNReal.ofReal (w1Dist p q) ≤ ENNReal.ofReal (sSup S) := by
    rw [ofReal_w1Dist, wassersteinEDist_one_eq_iSup_lipZero e]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (le_csSup hS_bdd ⟨f, hf, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (le_trans (abs_nonneg _)
    (le_csSup hS_bdd ⟨0, by simp, rfl⟩))).1 hle

end SeparableDuality

/-! ### 2. $W_1$-metric structure on $\Delta_1(X)$ and mixture bounds -/

section W1Metric

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Triangle inequality for `w1Dist` on arbitrary separable Borel metric spaces. -/
theorem w1Dist_triangle (p q r : TauCeti.WassersteinSpace 1 X) :
    w1Dist p r ≤ w1Dist p q + w1Dist q r := by
  rw [w1Dist_eq_iSup_abs]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have htri : |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure r)| ≤
      |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| +
        |∫ x, f x ∂(deltaOneMeasure q) - ∫ x, f x ∂(deltaOneMeasure r)| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le
      (∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q))
      (∫ x, f x ∂(deltaOneMeasure q) - ∫ x, f x ∂(deltaOneMeasure r))
  exact htri.trans (add_le_add (abs_integral_sub_le_w1Dist p q hf)
    (abs_integral_sub_le_w1Dist q r hf))

omit [SecondCountableTopology X] in
/-- Two laws in $\Delta_1(X)$ agree on all bounded Lipschitz functions iff they agree. -/
theorem eq_of_forall_lipschitzWith_integral_eq
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ {K : ℝ≥0} (f : X → ℝ), LipschitzWith K f → (∀ x, |f x| ≤ 1) →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion {s : Set X | IsClosed s} (fun _ ↦ Set.univ)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (iUnion_const _) (fun _ ↦ isClosed_univ) (fun _ ↦ measure_ne_top μ _) fun C hC ↦ ?_
  by_cases hC_ne : C.Nonempty
  · let f : ℕ → X → ℝ := fun n x ↦ max (1 - (n : ℝ) * Metric.infDist x C) 0
    have hf_lip (n : ℕ) : LipschitzWith n (f n) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq]
      have h1 := abs_max_sub_max_le_abs (1 - (n : ℝ) * Metric.infDist x C)
        (1 - (n : ℝ) * Metric.infDist y C) 0
      have hdist := (Metric.lipschitz_infDist_pt C).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
      calc |f n x - f n y|
          ≤ |(1 - (n : ℝ) * Metric.infDist x C) - (1 - (n : ℝ) * Metric.infDist y C)| := h1
        _ = (n : ℝ) * |Metric.infDist x C - Metric.infDist y C| := by
            rw [show (1 - (n : ℝ) * Metric.infDist x C) - (1 - (n : ℝ) * Metric.infDist y C) =
              -(n : ℝ) * (Metric.infDist x C - Metric.infDist y C) by ring,
              abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n)
    have hf_bnd (n : ℕ) (x : X) : |f n x| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        zero_le_one
    have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) μ :=
      (hf_lip n).continuous.aestronglyMeasurable
    have hf_meas_ν (n : ℕ) : AEStronglyMeasurable (f n) ν :=
      (hf_lip n).continuous.aestronglyMeasurable
    have hf_lim (x : X) :
        Tendsto (fun n ↦ f n x) atTop (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      by_cases hx : x ∈ C
      · have h0 : Metric.infDist x C = 0 := Metric.infDist_zero_of_mem hx
        simp [f, h0, hx]
      · have hpos : 0 < Metric.infDist x C :=
          lt_of_le_of_ne Metric.infDist_nonneg
            (Ne.symm ((hC.mem_iff_infDist_zero hC_ne).not.1 hx))
        have hev : ∀ᶠ n : ℕ in atTop, f n x = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x C)
          refine eventually_atTop.2 ⟨N, fun n hn ↦ max_eq_right ?_⟩
          have hn1 : 1 < (n : ℝ) * Metric.infDist x C := by
            have hn' : 1 / Metric.infDist x C < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
            exact (div_lt_iff₀ hpos).1 hn'
          linarith
        rw [indicator_of_notMem hx]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
    have htμ : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop
        (𝓝 (∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hf_meas (integrable_const 1)
        (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bnd n x)
        (.of_forall hf_lim)
    have htν : Tendsto (fun n ↦ ∫ x, f n x ∂ν) atTop
        (𝓝 (∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hf_meas_ν (integrable_const 1)
        (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bnd n x)
        (.of_forall hf_lim)
    have heq : ∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
        ∫ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂ν :=
      tendsto_nhds_unique htμ (htν.congr fun n ↦ (h (f n) (hf_lip n) (hf_bnd n)).symm)
    rw [integral_indicator hC.measurableSet, integral_indicator hC.measurableSet,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      measureReal_def, measureReal_def] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ C) (measure_ne_top ν C)).1 heq
  · rw [Set.not_nonempty_iff_eq_empty.1 hC_ne, measure_empty, measure_empty]

/-- Separation for `w1Dist` on arbitrary separable Borel metric spaces (no `CompleteSpace`
required). -/
theorem eq_of_w1Dist_eq_zero {p q : TauCeti.WassersteinSpace 1 X} (h : w1Dist p q = 0) :
    p = q := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  refine eq_of_forall_lipschitzWith_integral_eq fun {K} f hf _ ↦ ?_
  have hle := abs_integral_sub_le_mul_w1Dist p q hf
  rw [h, mul_zero, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

end W1Metric

/-- Non-instance `MetricSpace` structure on `TauCeti.WassersteinSpace 1 X` induced by `w1Dist`
for arbitrary separable Borel metric spaces. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def w1MetricSpace (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : MetricSpace (TauCeti.WassersteinSpace 1 X) where
  dist := w1Dist
  dist_self := w1Dist_self
  dist_comm := w1Dist_comm
  dist_triangle := w1Dist_triangle
  eq_of_dist_eq_zero := eq_of_w1Dist_eq_zero

section W1MetricMix

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem dist_w1MetricSpace_eq (p q : TauCeti.WassersteinSpace 1 X) :
    @dist _ (w1MetricSpace X).toPseudoMetricSpace.toDist p q = w1Dist p q :=
  rfl

theorem w1Dist_mix_le (p p' q q' : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    w1Dist (mix p p' ht0 ht1) (mix q q' ht0 ht1) ≤ (1 - t) * w1Dist p q + t * w1Dist p' q' := by
  rw [w1Dist_eq_iSup_abs]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have h1 := integrable_of_lipschitzWith p hf
  have h2 := integrable_of_lipschitzWith p' hf
  have h3 := integrable_of_lipschitzWith q hf
  have h4 := integrable_of_lipschitzWith q' hf
  rw [integral_mix p p' ht0 ht1 h1 h2, integral_mix q q' ht0 ht1 h3 h4]
  have hrew :
      ((1 - t) * ∫ x, f x ∂deltaOneMeasure p + t * ∫ x, f x ∂deltaOneMeasure p') -
        ((1 - t) * ∫ x, f x ∂deltaOneMeasure q + t * ∫ x, f x ∂deltaOneMeasure q') =
        (1 - t) * (∫ x, f x ∂deltaOneMeasure p - ∫ x, f x ∂deltaOneMeasure q) +
          t * (∫ x, f x ∂deltaOneMeasure p' - ∫ x, f x ∂deltaOneMeasure q') := by ring
  rw [hrew]
  calc |(1 - t) * (∫ x, f x ∂deltaOneMeasure p - ∫ x, f x ∂deltaOneMeasure q) +
        t * (∫ x, f x ∂deltaOneMeasure p' - ∫ x, f x ∂deltaOneMeasure q')|
      ≤ |(1 - t) * (∫ x, f x ∂deltaOneMeasure p - ∫ x, f x ∂deltaOneMeasure q)| +
          |t * (∫ x, f x ∂deltaOneMeasure p' - ∫ x, f x ∂deltaOneMeasure q')| := abs_add_le _ _
    _ = (1 - t) * |∫ x, f x ∂deltaOneMeasure p - ∫ x, f x ∂deltaOneMeasure q| +
          t * |∫ x, f x ∂deltaOneMeasure p' - ∫ x, f x ∂deltaOneMeasure q'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * w1Dist p q + t * w1Dist p' q' := by
        gcongr
        · exact abs_integral_sub_le_w1Dist p q hf
        · exact abs_integral_sub_le_w1Dist p' q' hf

/-- Exact homogeneity of the 1-Wasserstein distance under convex mixtures with a fixed lottery:
$W_1(p \oplus_\lambda r, q \oplus_\lambda r) = (1 - \lambda) W_1(p, q)$. -/
theorem w1Dist_mix_left (p q r : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    w1Dist (mix p r ht0 ht1) (mix q r ht0 ht1) = (1 - t) * w1Dist p q := by
  refine le_antisymm ?_ ?_
  · simpa using w1Dist_mix_le p r q r ht0 ht1
  · let S : Set ℝ := {u : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      |∫ x, f x ∂(deltaOneMeasure (mix p r ht0 ht1)) -
        ∫ x, f x ∂(deltaOneMeasure (mix q r ht0 ht1))| = u}
    have hS_bdd : BddAbove S := ⟨w1Dist (mix p r ht0 ht1) (mix q r ht0 ht1), by
      rintro _ ⟨f, hf, rfl⟩; exact abs_integral_sub_le_w1Dist _ _ hf⟩
    by_cases ht_one : 1 - t = 0
    · rw [ht_one, zero_mul]
      exact w1Dist_nonneg _ _
    · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.2 ht1) (Ne.symm ht_one)
      rw [w1Dist_eq_iSup_abs p q, ← le_div_iff₀' h1t_pos]
      refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
        fun u ⟨f, hf, hu⟩ ↦ ?_
      rw [← hu, le_div_iff₀' h1t_pos]
      have h_eq : ∫ x, f x ∂(deltaOneMeasure (mix p r ht0 ht1)) -
          ∫ x, f x ∂(deltaOneMeasure (mix q r ht0 ht1)) =
          (1 - t) * (∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)) := by
        rw [integral_mix p r ht0 ht1 (integrable_of_lipschitzWith p hf)
            (integrable_of_lipschitzWith r hf),
          integral_mix q r ht0 ht1 (integrable_of_lipschitzWith q hf)
            (integrable_of_lipschitzWith r hf)]
        ring
      have h_abs :
          (1 - t) * |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| =
            |∫ x, f x ∂(deltaOneMeasure (mix p r ht0 ht1)) -
              ∫ x, f x ∂(deltaOneMeasure (mix q r ht0 ht1))| := by
        rw [h_eq, abs_mul, abs_of_nonneg h1t_pos.le]
      rw [h_abs, w1Dist_eq_iSup_abs (mix p r ht0 ht1) (mix q r ht0 ht1)]
      exact le_csSup hS_bdd ⟨f, hf, rfl⟩

theorem w1Dist_mix_zero_left (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    w1Dist (mix p q ht0 ht1) p = t * w1Dist q p := by
  rw [mix_comm p q ht0 ht1]
  have h1 := w1Dist_mix_left q p p (sub_nonneg.2 ht1) (sub_le_self 1 ht0)
  rw [mix_self] at h1
  simpa [sub_sub_cancel] using h1

end W1MetricMix

/-! ### 3. $W_1$-convergence vs weak convergence and uniform integrability (`main.tex:307-315`) -/

section WeakConvergence

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def infConv (f : X →ᵇ ℝ) (k : ℕ) (x : X) : ℝ :=
  ⨅ y : X, (f y + (k : ℝ) * dist x y)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem infConv_bddBelow (f : X →ᵇ ℝ) (k : ℕ) (x : X) :
    BddBelow (range fun y : X ↦ f y + (k : ℝ) * dist x y) :=
  ⟨-‖f‖, by
    rintro _ ⟨y, rfl⟩
    have hfy : -‖f‖ ≤ f y := by
      have h := BoundedContinuousFunction.norm_coe_le_norm f y
      rw [Real.norm_eq_abs, abs_le] at h
      exact h.1
    linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (dist_nonneg (x := x) (y := y))]⟩

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem infConv_le (f : X →ᵇ ℝ) (k : ℕ) (x : X) :
    infConv f k x ≤ f x := by
  have h := ciInf_le (infConv_bddBelow f k x) x
  simpa [infConv] using h

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem neg_norm_le_infConv [Nonempty X] (f : X →ᵇ ℝ) (k : ℕ) (x : X) :
    -‖f‖ ≤ infConv f k x := by
  refine le_ciInf fun y ↦ ?_
  have hfy : -‖f‖ ≤ f y := by
    have h := BoundedContinuousFunction.norm_coe_le_norm f y
    rw [Real.norm_eq_abs, abs_le] at h
    exact h.1
  linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (dist_nonneg (x := x) (y := y))]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem infConv_lipschitzWith [Nonempty X] (f : X →ᵇ ℝ) (k : ℕ) :
    LipschitzWith k (infConv f k) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  have h_one (u v : X) : infConv f k u - infConv f k v ≤ (k : ℝ) * dist u v := by
    rw [sub_le_comm]
    dsimp only [infConv]
    refine le_ciInf fun y ↦ ?_
    have h := ciInf_le (infConv_bddBelow f k u) y
    have htri : dist u y ≤ dist u v + dist v y := dist_triangle u v y
    have hmul : (k : ℝ) * dist u y ≤ (k : ℝ) * dist u v + (k : ℝ) * dist v y := by
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  exact ⟨h_one x x', by rw [dist_comm x x']; exact h_one x' x⟩

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem infConv_tendsto [Nonempty X] (f : X →ᵇ ℝ) (x : X) :
    Tendsto (fun k : ℕ ↦ infConv f k x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖f‖ + f x) / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle := infConv_le f k x
  constructor
  · have hkδ : ‖f‖ + f x < (k : ℝ) * δ := by
      have hk' : (‖f‖ + f x) / δ < k := lt_of_lt_of_le hN (by exact_mod_cast hk)
      exact (div_lt_iff₀ hδ).1 hk'
    have hge : f x - ε / 2 ≤ infConv f k x := by
      refine le_ciInf fun y ↦ ?_
      by_cases hy : dist y x < δ
      · have hfy := hcont hy
        rw [Real.dist_eq, abs_lt] at hfy
        linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (dist_nonneg (x := x) (y := y))]
      · have hy' : δ ≤ dist x y := by rw [dist_comm]; exact not_lt.1 hy
        have hfy : -‖f‖ ≤ f y := by
          have h := BoundedContinuousFunction.norm_coe_le_norm f y
          rw [Real.norm_eq_abs, abs_le] at h
          exact h.1
        have hkdist : (k : ℝ) * δ ≤ (k : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg k)
        linarith
    linarith
  · linarith

/-- Convergence in $W_1$ implies weak convergence in `ProbabilityMeasure X`. -/
theorem tendsto_toProbabilityMeasure_of_tendsto_w1Dist {ι : Type*} {L : Filter ι}
    {ps : ι → TauCeti.WassersteinSpace 1 X} {p : TauCeti.WassersteinSpace 1 X}
    (hw : Tendsto (fun i ↦ w1Dist (ps i) p) L (𝓝 0)) :
    Tendsto (fun i ↦ (ps i : ProbabilityMeasure X)) L (𝓝 (p : ProbabilityMeasure X)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (deltaOneMeasure p)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds] at hw ⊢
  intro ε hε
  have hf_int (q : TauCeti.WassersteinSpace 1 X) : Integrable f (deltaOneMeasure q) :=
    f.integrable (deltaOneMeasure q)
  have ht_k : Tendsto (fun k : ℕ ↦ ∫ x, infConv f k x ∂(deltaOneMeasure p)) atTop
      (𝓝 (∫ x, f x ∂(deltaOneMeasure p))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (infConv_lipschitzWith f k).continuous.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall (infConv_tendsto f))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_norm_le_infConv f k x, (infConv_le f k x).trans (by
      have h := BoundedContinuousFunction.norm_coe_le_norm f x
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h)⟩
  have ht_neg_k : Tendsto (fun k : ℕ ↦ ∫ x, infConv (-f) k x ∂(deltaOneMeasure p)) atTop
      (𝓝 (∫ x, (-f) x ∂(deltaOneMeasure p))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖-f‖)
      (fun k ↦ (infConv_lipschitzWith (-f) k).continuous.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall (infConv_tendsto (-f)))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_norm_le_infConv (-f) k x, (infConv_le (-f) k x).trans (by
      have h := BoundedContinuousFunction.norm_coe_le_norm (-f) x
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h)⟩
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.1 ht_k) (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.1 ht_neg_k) (ε / 2) (half_pos hε)
  set k := max k₁ k₂ + 1
  have hkpos : (0 : ℝ) < k := by positivity
  have hw_ev := hw ((ε / 2) / k) (div_pos (half_pos hε) hkpos)
  filter_upwards [hw_ev] with i hi
  have h1_le : ∫ x, f x ∂(deltaOneMeasure p) -
      ∫ x, infConv f k x ∂(deltaOneMeasure p) < ε / 2 := by
    have h := hk₁ k (le_trans (le_max_left _ _) (Nat.le_succ _))
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have h2_le : ∫ x, (-f) x ∂(deltaOneMeasure p) -
      ∫ x, infConv (-f) k x ∂(deltaOneMeasure p) < ε / 2 := by
    have h := hk₂ k (le_trans (le_max_right _ _) (Nat.le_succ _))
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hlip1 := abs_integral_sub_le_mul_w1Dist (ps i) p (infConv_lipschitzWith f k)
  have hlip2 := abs_integral_sub_le_mul_w1Dist (ps i) p (infConv_lipschitzWith (-f) k)
  have hkw : (k : ℝ) * w1Dist (ps i) p < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (w1Dist_nonneg _ _)] at hi
    exact (lt_div_iff₀' hkpos).1 hi
  have h_lower :
      ∫ x, f x ∂(deltaOneMeasure p) - ε < ∫ x, f x ∂(deltaOneMeasure (ps i)) := by
    have h_mono : ∫ x, infConv f k x ∂(deltaOneMeasure (ps i)) ≤
        ∫ x, f x ∂(deltaOneMeasure (ps i)) :=
      integral_mono (integrable_of_lipschitzWith (ps i) (infConv_lipschitzWith f k)) (hf_int _)
        (infConv_le f k)
    rw [NNReal.coe_natCast, abs_le] at hlip1
    linarith
  have h_upper :
      ∫ x, f x ∂(deltaOneMeasure (ps i)) < ∫ x, f x ∂(deltaOneMeasure p) + ε := by
    have h_mono : ∫ x, infConv (-f) k x ∂(deltaOneMeasure (ps i)) ≤
        ∫ x, (-f) x ∂(deltaOneMeasure (ps i)) :=
      integral_mono (integrable_of_lipschitzWith (ps i) (infConv_lipschitzWith (-f) k))
        ((-f).integrable _) (infConv_le (-f) k)
    have hneg_p : ∫ x, (-f) x ∂(deltaOneMeasure p) = -∫ x, f x ∂(deltaOneMeasure p) := by
      simp [integral_neg]
    have hneg_pi : ∫ x, (-f) x ∂(deltaOneMeasure (ps i)) =
        -∫ x, f x ∂(deltaOneMeasure (ps i)) := by
      simp [integral_neg]
    rw [hneg_p] at h2_le
    rw [hneg_pi] at h_mono
    rw [NNReal.coe_natCast, abs_le] at hlip2
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuous inclusion from `(Δ₁(X), W₁)` into `ProbabilityMeasure X` with the weak
convergence topology. -/
theorem continuous_toProbabilityMeasure_w1 :
    @Continuous (TauCeti.WassersteinSpace 1 X) (ProbabilityMeasure X)
      (w1MetricSpace X).toUniformSpace.toTopologicalSpace inferInstance
      (TauCeti.WassersteinSpace.toProbabilityMeasure (p := 1)) := by
  let _inst := w1MetricSpace X
  rw [@continuous_iff_continuousAt _ _ (w1MetricSpace X).toUniformSpace.toTopologicalSpace _ _]
  intro p
  refine tendsto_toProbabilityMeasure_of_tendsto_w1Dist ?_
  exact (@tendsto_iff_dist_tendsto_zero (TauCeti.WassersteinSpace 1 X)
    (TauCeti.WassersteinSpace 1 X) (w1MetricSpace X).toPseudoMetricSpace id
    (@nhds _ (w1MetricSpace X).toUniformSpace.toTopologicalSpace p) p).1
    (@tendsto_id _ (@nhds _ (w1MetricSpace X).toUniformSpace.toTopologicalSpace p))

/-- Uniform integrability of distances to a basepoint `e`:
`limsup_{m} ∫_{{d(·, e) ≥ K}} d(·, e) d(p_m) → 0` as `K → ∞`. -/
@[nolint defsWithUnderscore]
def UniformlyIntegrableDist (e : X) (ps : ℕ → TauCeti.WassersteinSpace 1 X) : Prop :=
  ∀ ε > 0, ∃ K : ℝ, 0 < K ∧
    ∀ᶠ m in atTop, ∫ x in {y : X | K ≤ dist y e}, dist x e ∂(deltaOneMeasure (ps m)) < ε

omit [SecondCountableTopology X] [BorelSpace X] in
theorem uniformlyIntegrableDist_def (e : X) (ps : ℕ → TauCeti.WassersteinSpace 1 X) :
    UniformlyIntegrableDist e ps =
      (∀ ε > 0, ∃ K : ℝ, 0 < K ∧
        ∀ᶠ m in atTop,
          ∫ x in {y : X | K ≤ dist y e}, dist x e ∂(deltaOneMeasure (ps m)) < ε) := by
  rw [UniformlyIntegrableDist]

omit [SecondCountableTopology X] [BorelSpace X] in
@[simp]
theorem uniformlyIntegrableDist_iff (e : X) (ps : ℕ → TauCeti.WassersteinSpace 1 X) :
    UniformlyIntegrableDist e ps ↔
      ∀ ε > 0, ∃ K : ℝ, 0 < K ∧
        ∀ᶠ m in atTop,
          ∫ x in {y : X | K ≤ dist y e}, dist x e ∂(deltaOneMeasure (ps m)) < ε := by
  rw [UniformlyIntegrableDist]

omit [SecondCountableTopology X] in
private theorem measurableSet_le_dist (e : X) (K : ℝ) :
    MeasurableSet {y : X | K ≤ dist y e} :=
  isClosed_le continuous_const (continuous_id.dist continuous_const) |>.measurableSet

omit [SecondCountableTopology X] in
private theorem integrableOn_dist_tail (q : TauCeti.WassersteinSpace 1 X) (e : X) (K : ℝ) :
    IntegrableOn (fun x ↦ dist x e) {y : X | K ≤ dist y e} (deltaOneMeasure q) :=
  (integrable_dist q e).integrableOn

omit [SecondCountableTopology X] in
private theorem integral_tail_dist_tendsto_zero (p : TauCeti.WassersteinSpace 1 X) (e : X) :
    Tendsto (fun K : ℕ ↦
      ∫ x in {y : X | (K : ℝ) ≤ dist y e}, dist x e ∂(deltaOneMeasure p))
      atTop (𝓝 0) := by
  let g : ℕ → X → ℝ := fun K x ↦ ({y : X | (K : ℝ) ≤ dist y e}).indicator (fun y ↦ dist y e) x
  have hg_meas (K : ℕ) : AEStronglyMeasurable (g K) (deltaOneMeasure p) :=
    (continuous_id.dist continuous_const).aestronglyMeasurable.indicator
      (measurableSet_le_dist e K)
  have hg_bnd (K : ℕ) (x : X) : ‖g K x‖ ≤ dist x e := by
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ dist_nonneg) x)]
    by_cases hx : (K : ℝ) ≤ dist x e
    · simp [hx]
    · simp [hx, dist_nonneg]
  have hg_lim (x : X) : Tendsto (fun K : ℕ ↦ g K x) atTop (𝓝 0) := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (dist x e)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K₀, fun K hK ↦ ?_⟩)
    have hlt : dist x e < K := hK₀.trans_le (by exact_mod_cast hK)
    simp [g, not_le.2 hlt]
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ dist x e) hg_meas
    (integrable_dist p e) (fun K ↦ .of_forall (hg_bnd K)) (.of_forall hg_lim)
  simpa [g, integral_indicator (measurableSet_le_dist e _)] using ht

omit [SecondCountableTopology X] in
private theorem exists_lipschitz_truncation_bound {e : X} (R : ℝ) (hR : 0 < R)
    (f : OptimalTransport.LipZero X e) (hf : ‖f‖ ≤ 1) :
    let g : X → ℝ := fun x ↦ max (-R) (min R (f x))
    LipschitzWith 1 g ∧ (∀ x, |g x| ≤ R) ∧
      ∀ (q : TauCeti.WassersteinSpace 1 X),
        |∫ x, f x ∂(deltaOneMeasure q) - ∫ x, g x ∂(deltaOneMeasure q)| ≤
          ∫ x in {y : X | R ≤ dist y e}, dist x e ∂(deltaOneMeasure q) := by
  intro g
  have hflip : LipschitzWith 1 (⇑f) :=
    (OptimalTransport.LipZero.norm_le_one_iff_lipschitzWith f).1 hf
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hclamp (a b : ℝ) :
        |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := by
      have h1 : |max (-R) (min R a) - max (-R) (min R b)| ≤ |min R a - min R b| := by
        simpa [max_comm] using abs_max_sub_max_le_abs (min R a) (min R b) (-R)
      have h2 : |min R a - min R b| ≤ |a - b| := by
        rcases le_total a R with ha | ha <;> rcases le_total b R with hb | hb
        · simp [min_eq_right ha, min_eq_right hb]
        · simp only [min_eq_right ha, min_eq_left hb]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · simp only [min_eq_left ha, min_eq_right hb]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · simp [min_eq_left ha, min_eq_left hb]
      exact h1.trans h2
    have hfd := hflip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hfd
    exact (hclamp (f x) (f y)).trans hfd
  have hg_bnd (x : X) : |g x| ≤ R := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨hg_lip, hg_bnd, fun q ↦ ?_⟩
  have hfq := integrable_of_lipschitzWith q hflip
  have hgq := integrable_of_lipschitzWith q hg_lip
  rw [← integral_sub hfq hgq]
  have hfe : f e = 0 := f.map_zero_pt
  have h_pt (x : X) :
      |f x - g x| ≤ ({y : X | R ≤ dist y e}).indicator (fun y ↦ dist y e) x := by
    have hfx : |f x| ≤ dist x e := by
      have h := hflip.dist_le_mul x e
      rw [NNReal.coe_one, one_mul, Real.dist_eq, hfe, sub_zero] at h
      exact h
    by_cases hx : R ≤ dist x e
    · rw [indicator_of_mem hx]
      have hsub : |f x - g x| ≤ |f x| := by
        rcases le_total (f x) (-R) with hlo | hlo
        · have hmin : min R (f x) = f x := min_eq_right (by linarith [hR.le])
          have hmax : max (-R) (min R (f x)) = -R := by
            rw [hmin]
            exact max_eq_left hlo
          rw [show g x = -R from hmax, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith [hR.le])]
          linarith
        · rcases le_total (f x) R with hhi | hhi
          · have hg_eq : g x = f x := by
              rw [show g x = max (-R) (min R (f x)) from rfl, min_eq_right hhi,
                max_eq_right hlo]
            rw [hg_eq, sub_self, abs_zero]
            exact abs_nonneg _
          · have hmin : min R (f x) = R := min_eq_left hhi
            have hmax : max (-R) (min R (f x)) = R := by
              rw [hmin]
              exact max_eq_right (by linarith [hR.le])
            rw [show g x = R from hmax, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith [hR.le])]
            linarith
      exact hsub.trans hfx
    · rw [indicator_of_notMem hx]
      have hlt : |f x| < R := hfx.trans_lt (lt_of_not_ge hx)
      rw [abs_lt] at hlt
      have hg_eq : g x = f x := by
        rw [show g x = max (-R) (min R (f x)) from rfl, min_eq_right hlt.2.le,
          max_eq_right hlt.1.le]
      rw [hg_eq, sub_self, abs_zero]
  have hint_ind : Integrable
      (fun x ↦ ({y : X | R ≤ dist y e}).indicator (fun y ↦ dist y e) x)
      (deltaOneMeasure q) :=
    (integrable_dist q e).indicator (measurableSet_le_dist e R)
  calc |∫ x, (f x - g x) ∂(deltaOneMeasure q)|
      ≤ ∫ x, ‖f x - g x‖ ∂(deltaOneMeasure q) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, ({y : X | R ≤ dist y e}).indicator (fun y ↦ dist y e) x ∂(deltaOneMeasure q) := by
        refine integral_mono (hfq.sub hgq).norm hint_ind fun x ↦ ?_
        simpa [Real.norm_eq_abs] using h_pt x
    _ = ∫ x in {y : X | R ≤ dist y e}, dist x e ∂(deltaOneMeasure q) :=
        integral_indicator (measurableSet_le_dist e R)

/-- `W₁(p_n, p) → 0` iff `{p_n}` is uniformly integrable in the sense of
`UniformlyIntegrableDist e ps` and converges weakly to `p`. -/
theorem tendsto_w1Dist_iff_weak_and_uniformlyIntegrable [Nonempty X] (e : X)
    (ps : ℕ → TauCeti.WassersteinSpace 1 X) (p : TauCeti.WassersteinSpace 1 X) :
    Tendsto (fun n ↦ w1Dist (ps n) p) atTop (𝓝 0) ↔
      UniformlyIntegrableDist e ps ∧
        Tendsto (fun n ↦ (ps n : ProbabilityMeasure X)) atTop (𝓝 (p : ProbabilityMeasure X)) := by
  constructor
  · intro hw
    refine ⟨fun ε hε ↦ ?_, tendsto_toProbabilityMeasure_of_tendsto_w1Dist hw⟩
    let ψ : ℕ → X → ℝ := fun K x ↦ min (dist x e) (max 0 (2 * (dist x e - (K : ℝ))))
    have hp_tail : Tendsto (fun K : ℕ ↦ ∫ x, ψ K x ∂(deltaOneMeasure p)) atTop (𝓝 0) := by
      have hg_meas (K : ℕ) : AEStronglyMeasurable (ψ K) (deltaOneMeasure p) :=
        ((continuous_id.dist continuous_const).min (continuous_const.max
          (continuous_const.mul ((continuous_id.dist continuous_const).sub
            continuous_const)))).aestronglyMeasurable
      have hg_bnd (K : ℕ) (x : X) : ‖ψ K x‖ ≤ dist x e := by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg (le_max_left _ _))]
        exact min_le_left _ _
      have hg_lim (x : X) : Tendsto (fun K : ℕ ↦ ψ K x) atTop (𝓝 0) := by
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (dist x e)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K₀, fun K hK ↦ ?_⟩)
        have hle : dist x e ≤ K := hK₀.le.trans (by exact_mod_cast hK)
        have hmax : max 0 (2 * (dist x e - (K : ℝ))) = 0 := max_eq_left (by linarith)
        dsimp only [ψ]
        rw [hmax, min_eq_right dist_nonneg]
      simpa using tendsto_integral_of_dominated_convergence (fun x ↦ dist x e) hg_meas
        (integrable_dist p e) (fun K ↦ .of_forall (hg_bnd K)) (.of_forall hg_lim)
    obtain ⟨K, hK_lt⟩ := (Metric.tendsto_atTop.1 hp_tail) (ε / 2) (half_pos hε)
    have hψ_lip : LipschitzWith 2 (ψ K) := by
      have hmax_lip : LipschitzWith 2 (fun x : X ↦ max 0 (2 * (dist x e - (K : ℝ)))) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        have hd := (LipschitzWith.dist_left e).dist_le_mul x y
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
        rw [Real.dist_eq, NNReal.coe_ofNat]
        have hm := abs_max_sub_max_le_abs (2 * (dist x e - (K : ℝ)))
          (2 * (dist y e - (K : ℝ))) 0
        rw [max_comm (2 * (dist x e - (K : ℝ))) 0,
          max_comm (2 * (dist y e - (K : ℝ))) 0] at hm
        calc |max 0 (2 * (dist x e - (K : ℝ))) - max 0 (2 * (dist y e - (K : ℝ)))|
            ≤ |2 * (dist x e - (K : ℝ)) - 2 * (dist y e - (K : ℝ))| := hm
          _ = 2 * |dist x e - dist y e| := by
              rw [show 2 * (dist x e - (K : ℝ)) - 2 * (dist y e - (K : ℝ)) =
                2 * (dist x e - dist y e) by ring, abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ 2 * dist x y := mul_le_mul_of_nonneg_left hd (by norm_num)
      convert (LipschitzWith.dist_left e).min hmax_lip
      norm_num
    have hψ_nonneg (x : X) : 0 ≤ ψ K x := le_min dist_nonneg (le_max_left _ _)
    have hp_val : ∫ x, ψ K x ∂(deltaOneMeasure p) < ε / 2 := by
      have h := hK_lt K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hψ_nonneg)] at h
      exact h
    refine ⟨2 * (K : ℝ) + 1, by positivity, ?_⟩
    have hw_ev := (Metric.tendsto_nhds.1 hw) (ε / 4) (by linarith)
    filter_upwards [hw_ev] with m hm
    have hw_bound : w1Dist (ps m) p < ε / 4 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (w1Dist_nonneg (ps m) p)] using hm
    have hlip := abs_integral_sub_le_mul_w1Dist (ps m) p hψ_lip
    rw [NNReal.coe_ofNat, abs_le] at hlip
    have hm_int : ∫ x, ψ K x ∂(deltaOneMeasure (ps m)) < ε := by linarith
    have hcongr : ∫ x in {y : X | 2 * (K : ℝ) + 1 ≤ dist y e}, dist x e ∂(deltaOneMeasure (ps m)) =
        ∫ x in {y : X | 2 * (K : ℝ) + 1 ≤ dist y e}, ψ K x ∂(deltaOneMeasure (ps m)) := by
      refine setIntegral_congr_fun (measurableSet_le_dist e _) fun x hx ↦ ?_
      have hx' : 2 * (K : ℝ) + 1 ≤ dist x e := hx
      have hge : dist x e ≤ max 0 (2 * (dist x e - (K : ℝ))) :=
        le_max_of_le_right (by linarith)
      exact (min_eq_left hge).symm
    have hle_full :
        ∫ x in {y : X | 2 * (K : ℝ) + 1 ≤ dist y e}, ψ K x ∂(deltaOneMeasure (ps m)) ≤
          ∫ x, ψ K x ∂(deltaOneMeasure (ps m)) :=
      setIntegral_le_integral (integrable_of_lipschitzWith (ps m) hψ_lip) (.of_forall hψ_nonneg)
    linarith
  · intro ⟨hui, hweak⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ₁ : ℝ := ε / 8
    have hδ₁_pos : 0 < δ₁ := by positivity
    obtain ⟨K₁, hK₁_lt⟩ :=
      (Metric.tendsto_atTop.1 (integral_tail_dist_tendsto_zero p e)) δ₁ hδ₁_pos
    have hp_tail_K₁ :
        ∫ x in {y : X | (K₁ : ℝ) ≤ dist y e}, dist x e ∂(deltaOneMeasure p) < δ₁ := by
      have h0 : 0 ≤ ∫ x in {y : X | (K₁ : ℝ) ≤ dist y e}, dist x e ∂(deltaOneMeasure p) :=
        setIntegral_nonneg (measurableSet_le_dist e _) fun _ _ ↦ dist_nonneg
      simpa [Real.dist_eq, abs_of_nonneg h0] using hK₁_lt K₁ le_rfl
    obtain ⟨K₂, -, hps_tail⟩ := hui δ₁ hδ₁_pos
    set R : ℝ := max (K₁ : ℝ) K₂ + 1
    have hR_pos : 0 < R := by positivity
    have hp_tail_R : ∫ x in {y : X | R ≤ dist y e}, dist x e ∂(deltaOneMeasure p) < δ₁ := by
      have hsub : {y : X | R ≤ dist y e} ⊆ {y : X | (K₁ : ℝ) ≤ dist y e} := fun y hy ↦ by
        have h1 : (K₁ : ℝ) ≤ R := by dsimp [R]; linarith [le_max_left (K₁ : ℝ) K₂]
        exact h1.trans hy
      have hmono := setIntegral_mono_set (integrableOn_dist_tail p e K₁)
        (.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall hsub)
      linarith
    have hps_tail_R : ∀ᶠ m in atTop,
        ∫ x in {y : X | R ≤ dist y e}, dist x e ∂(deltaOneMeasure (ps m)) < δ₁ := by
      filter_upwards [hps_tail] with m hm
      have hsub : {y : X | R ≤ dist y e} ⊆ {y : X | K₂ ≤ dist y e} := fun y hy ↦ by
        have h2 : K₂ ≤ R := by dsimp [R]; linarith [le_max_right (K₁ : ℝ) K₂]
        exact h2.trans hy
      have hmono := setIntegral_mono_set (integrableOn_dist_tail (ps m) e K₂)
        (.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall hsub)
      linarith
    set η : ℝ := ε / 8
    have hη_pos : 0 < η := by positivity
    set δ₂ : ℝ := (ε / 8) / R
    have hδ₂_pos : 0 < δ₂ := by positivity
    let a : ℕ → X := TopologicalSpace.denseSeq X
    let B : ℕ → Set X := fun N ↦ ⋃ k ∈ Finset.range N, Metric.ball (a k) (η / 2)
    have hB_mono : Monotone B := fun m n hmn ↦
      iUnion₂_mono' fun k hk ↦ ⟨k, Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hmn),
        Subset.rfl⟩
    have hB_union : (⋃ N : ℕ, B N) = Set.univ := by
      ext x
      simp only [B, mem_iUnion, mem_univ, iff_true, exists_prop]
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x (half_pos hη_pos)
      exact ⟨k + 1, k, Finset.mem_range.2 (Nat.lt_succ_self k),
        by simpa [Metric.mem_ball, dist_comm] using hk⟩
    have ht_meas : Tendsto (fun N : ℕ ↦ (deltaOneMeasure p).real (B N)) atTop (𝓝 1) := by
      have ht_enn := tendsto_measure_iUnion_atTop (μ := deltaOneMeasure p) hB_mono
      rw [hB_union, measure_univ] at ht_enn
      have ht_real := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht_enn
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using ht_real
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 ht_meas) δ₂ hδ₂_pos
    set N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hB_meas : MeasurableSet (B N) :=
      MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun _ _ ↦
        measurableSet_ball
    have hp_Bc : (deltaOneMeasure p).real (B N)ᶜ < δ₂ := by
      have hN' := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hN'
      rw [measureReal_compl hB_meas]
      have huniv : (deltaOneMeasure p).real Set.univ = 1 := by simp [Measure.real]
      linarith
    let u : ℕ → X → ℝ := fun k x ↦ max 0 (η - dist x (a k))
    let S : X → ℝ := fun x ↦ ∑ k ∈ Finset.range N, u k x
    let uInf : X → ℝ := fun x ↦ max 0 (η / 2 - S x)
    let T : X → ℝ := fun x ↦ S x + uInf x
    have hu_nonneg (k : ℕ) (x : X) : 0 ≤ u k x := le_max_left _ _
    have hS_nonneg (x : X) : 0 ≤ S x := Finset.sum_nonneg fun k _ ↦ hu_nonneg k x
    have huInf_nonneg (x : X) : 0 ≤ uInf x := le_max_left _ _
    have hT_ge (x : X) : η / 2 ≤ T x := by
      rcases le_total (S x) (η / 2) with hle | _
      · have huInf_eq : uInf x = η / 2 - S x := max_eq_right (sub_nonneg.2 hle)
        dsimp [T]; linarith
      · have : 0 ≤ uInf x := huInf_nonneg x
        dsimp [T]; linarith
    have hT_pos (x : X) : 0 < T x := lt_of_lt_of_le (half_pos hη_pos) (hT_ge x)
    have hT_cont : Continuous T := by
      refine Continuous.add (continuous_finsetSum _ fun k _ ↦ continuous_const.max
        (continuous_const.sub (continuous_id.dist continuous_const))) ?_
      exact continuous_const.max (continuous_const.sub (continuous_finsetSum _ fun k _ ↦
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))))
    let φ : Fin N → (X →ᵇ ℝ) := fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ u k.1 x / T x)
      ((continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).div
        hT_cont fun x ↦ (hT_pos x).ne')
      1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hu_nonneg k.1 x) (hT_pos x).le)]
        refine div_le_one_of_le₀ ?_ (hT_pos x).le
        have hleS : u k.1 x ≤ S x :=
          Finset.single_le_sum (fun j _ ↦ hu_nonneg j x) (Finset.mem_range.2 k.2)
        linarith [huInf_nonneg x])
    let φInf : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ uInf x / T x)
      ((continuous_const.max (continuous_const.sub (continuous_finsetSum _ fun k _ ↦
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))))).div
        hT_cont fun x ↦ (hT_pos x).ne')
      1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (huInf_nonneg x) (hT_pos x).le)]
        refine div_le_one_of_le₀ ?_ (hT_pos x).le
        linarith [hS_nonneg x])
    have hφ_nonneg (k : Fin N) (x : X) : 0 ≤ φ k x :=
      div_nonneg (hu_nonneg k.1 x) (hT_pos x).le
    have hφInf_nonneg (x : X) : 0 ≤ φInf x := div_nonneg (huInf_nonneg x) (hT_pos x).le
    have hφ_sum (x : X) : (∑ k : Fin N, φ k x) + φInf x = 1 := by
      simp only [φ, φInf, BoundedContinuousFunction.coe_ofNormedAddCommGroup, ← Finset.sum_div,
        ← add_div]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ u k x) N]
      exact div_self (hT_pos x).ne'
    have hφInf_on_B {x : X} (hx : x ∈ B N) : φInf x = 0 := by
      simp only [B, mem_iUnion, exists_prop] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      have hdist : dist x (a k) < η / 2 := Metric.mem_ball.1 hxk
      have huk : η / 2 ≤ u k x := le_max_of_le_right (by linarith)
      have hSk : η / 2 ≤ S x := huk.trans (Finset.single_le_sum (fun j _ ↦ hu_nonneg j x) hk)
      have hu0 : uInf x = 0 := max_eq_left (sub_nonpos.2 hSk)
      simp [φInf, hu0]
    have hφInf_p : R * ∫ x, φInf x ∂(deltaOneMeasure p) < ε / 8 := by
      have hle_ind : ∫ x, φInf x ∂(deltaOneMeasure p) ≤ (deltaOneMeasure p).real (B N)ᶜ := by
        have h_pt (x : X) : φInf x ≤ (B N)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx : x ∈ B N
          · simp [hφInf_on_B hx, hx]
          · have hle1 : φInf x ≤ 1 := by
              change uInf x / T x ≤ 1
              exact div_le_one_of_le₀ (by linarith [hS_nonneg x]) (hT_pos x).le
            simp [hx, hle1]
        have hint1 : Integrable φInf (deltaOneMeasure p) := φInf.integrable _
        have hint2 : Integrable ((B N)ᶜ.indicator (fun _ ↦ (1 : ℝ))) (deltaOneMeasure p) :=
          (integrable_const (1 : ℝ)).indicator hB_meas.compl
        calc ∫ x, φInf x ∂(deltaOneMeasure p)
            ≤ ∫ x, (B N)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂(deltaOneMeasure p) :=
              integral_mono hint1 hint2 h_pt
          _ = (deltaOneMeasure p).real (B N)ᶜ := by
              rw [integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real]
      have hlt : ∫ x, φInf x ∂(deltaOneMeasure p) < δ₂ := hle_ind.trans_lt hp_Bc
      calc R * ∫ x, φInf x ∂(deltaOneMeasure p)
          < R * δ₂ := mul_lt_mul_of_pos_left hlt hR_pos
        _ = ε / 8 := by dsimp [δ₂]; field_simp [hR_pos.ne']
    have hweak_all := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
    have hweak_inf : ∀ᶠ m in atTop,
        R * ∫ x, φInf x ∂(deltaOneMeasure (ps m)) < ε / 8 := by
      have ht := hweak_all φInf
      set g_gap : ℝ := (ε / 8 - R * ∫ x, φInf x ∂(deltaOneMeasure p)) / R
      have hg_pos : 0 < g_gap := div_pos (sub_pos.2 hφInf_p) hR_pos
      have hev := eventually_atTop.2 ((Metric.tendsto_atTop.1 ht) g_gap hg_pos)
      refine Eventually.mono hev fun m hm ↦ ?_
      rw [Real.dist_eq, abs_lt] at hm
      have h1 : R * (∫ x, φInf x ∂(deltaOneMeasure (ps m)) -
          ∫ x, φInf x ∂(deltaOneMeasure p)) < R * g_gap :=
        mul_lt_mul_of_pos_left hm.2 hR_pos
      have h2 : R * g_gap = ε / 8 - R * ∫ x, φInf x ∂(deltaOneMeasure p) := by
        dsimp [g_gap]; field_simp [hR_pos.ne']
      linarith
    have hNR_pos : 0 < R * (N : ℝ) := mul_pos hR_pos (Nat.cast_pos.2 hN_pos)
    have hweak_k (k : Fin N) : ∀ᶠ m in atTop,
        |∫ x, φ k x ∂(deltaOneMeasure (ps m)) - ∫ x, φ k x ∂(deltaOneMeasure p)| <
          (ε / 8) / (R * (N : ℝ)) := by
      have ht := hweak_all (φ k)
      exact eventually_atTop.2
        ((Metric.tendsto_atTop.1 ht) ((ε / 8) / (R * (N : ℝ))) (div_pos hδ₁_pos hNR_pos))
    have hweak_fin : ∀ᶠ m in atTop, ∀ k : Fin N,
        |∫ x, φ k x ∂(deltaOneMeasure (ps m)) - ∫ x, φ k x ∂(deltaOneMeasure p)| <
          (ε / 8) / (R * (N : ℝ)) :=
      Filter.eventually_all.2 hweak_k
    filter_upwards [hps_tail_R, hweak_inf, hweak_fin] with m hm_tail hm_inf hm_k
    have hw_le : w1Dist (ps m) p ≤ 7 * ε / 8 := by
      rw [w1Dist_eq_iSup_lipZero e]
      refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨hg_lip, hg_bnd, hg_trunc⟩ := exists_lipschitz_truncation_bound R hR_pos f hf
      set g : X → ℝ := fun x ↦ max (-R) (min R (f x))
      let gApp : X → ℝ := fun x ↦ ∑ k : Fin N, g (a k.1) * φ k x
      have hg_int (q : TauCeti.WassersteinSpace 1 X) : Integrable g (deltaOneMeasure q) :=
        integrable_of_lipschitzWith q hg_lip
      have hgApp_int (q : TauCeti.WassersteinSpace 1 X) : Integrable gApp (deltaOneMeasure q) :=
        integrable_finsetSum _ fun k _ ↦ ((φ k).integrable _).const_mul (g (a k.1))
      have hgApp_eq (q : TauCeti.WassersteinSpace 1 X) :
          ∫ x, gApp x ∂(deltaOneMeasure q) =
            ∑ k : Fin N, g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure q) := by
        dsimp [gApp]
        rw [integral_finsetSum _ fun k _ ↦ ((φ k).integrable _).const_mul (g (a k.1))]
        refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      have hg_approx (q : TauCeti.WassersteinSpace 1 X) :
          |∫ x, g x ∂(deltaOneMeasure q) - ∫ x, gApp x ∂(deltaOneMeasure q)| ≤
            η + R * ∫ x, φInf x ∂(deltaOneMeasure q) := by
        rw [← integral_sub (hg_int q) (hgApp_int q)]
        have h_pt (x : X) : |g x - gApp x| ≤ η + R * φInf x := by
          have hid : g x - gApp x =
              (∑ k : Fin N, (g x - g (a k.1)) * φ k x) + g x * φInf x := by
            have hs : (∑ k : Fin N, (g x - g (a k.1)) * φ k x) + g x * φInf x =
                g x * ((∑ k : Fin N, φ k x) + φInf x) - gApp x := by
              simp only [gApp, sub_mul, Finset.sum_sub_distrib]
              rw [← Finset.mul_sum]
              ring
            rw [hs, hφ_sum x, mul_one]
          have hterm (k : Fin N) : |(g x - g (a k.1)) * φ k x| ≤ η * φ k x := by
            rw [abs_mul, abs_of_nonneg (hφ_nonneg k x)]
            by_cases hdx : dist x (a k.1) < η
            · have hgl : |g x - g (a k.1)| ≤ η := by
                have h := hg_lip.dist_le_mul x (a k.1)
                rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
                exact h.trans hdx.le
              exact mul_le_mul_of_nonneg_right hgl (hφ_nonneg k x)
            · have hu0 : u k.1 x = 0 := max_eq_left (sub_nonpos.2 (not_lt.1 hdx))
              have hφ0 : φ k x = 0 := by simp [φ, hu0]
              simp [hφ0]
          have hsum_le : ∑ k : Fin N, |(g x - g (a k.1)) * φ k x| ≤ η := by
            calc ∑ k : Fin N, |(g x - g (a k.1)) * φ k x|
                ≤ ∑ k : Fin N, η * φ k x := Finset.sum_le_sum fun k _ ↦ hterm k
              _ = η * ∑ k : Fin N, φ k x := (Finset.mul_sum _ _ _).symm
              _ ≤ η * 1 := mul_le_mul_of_nonneg_left
                  (by linarith [hφInf_nonneg x, hφ_sum x]) hη_pos.le
              _ = η := mul_one η
          have htail_le : |g x * φInf x| ≤ R * φInf x := by
            rw [abs_mul, abs_of_nonneg (hφInf_nonneg x)]
            exact mul_le_mul_of_nonneg_right (hg_bnd x) (hφInf_nonneg x)
          calc |g x - gApp x|
              = |(∑ k : Fin N, (g x - g (a k.1)) * φ k x) + g x * φInf x| := by rw [hid]
            _ ≤ |∑ k : Fin N, (g x - g (a k.1)) * φ k x| + |g x * φInf x| := abs_add_le _ _
            _ ≤ (∑ k : Fin N, |(g x - g (a k.1)) * φ k x|) + |g x * φInf x| :=
                add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
            _ ≤ η + R * φInf x := add_le_add hsum_le htail_le
        have hint_rhs : Integrable (fun x ↦ η + R * φInf x) (deltaOneMeasure q) :=
          (integrable_const η).add ((φInf.integrable _).const_mul R)
        calc |∫ x, (g x - gApp x) ∂(deltaOneMeasure q)|
            ≤ ∫ x, ‖g x - gApp x‖ ∂(deltaOneMeasure q) := by
              rw [← Real.norm_eq_abs]
              exact norm_integral_le_integral_norm _
          _ ≤ ∫ x, (η + R * φInf x) ∂(deltaOneMeasure q) := by
              refine integral_mono ((hg_int q).sub (hgApp_int q)).norm hint_rhs fun x ↦ ?_
              simpa [Real.norm_eq_abs] using h_pt x
          _ = η + R * ∫ x, φInf x ∂(deltaOneMeasure q) := by
              rw [integral_add (integrable_const η) ((φInf.integrable _).const_mul R),
                integral_const, probReal_univ, one_smul, integral_const_mul]
      have h_app_diff :
          |∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)| <
            ε / 8 := by
        rw [hgApp_eq (ps m), hgApp_eq p, ← Finset.sum_sub_distrib]
        have hterm (k : Fin N) :
            |g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure (ps m)) -
              g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure p)| < (ε / 8) / (N : ℝ) := by
          rw [← mul_sub, abs_mul]
          calc |g (a k.1)| * |∫ x, φ k x ∂(deltaOneMeasure (ps m)) -
                  ∫ x, φ k x ∂(deltaOneMeasure p)|
              ≤ R * |∫ x, φ k x ∂(deltaOneMeasure (ps m)) -
                  ∫ x, φ k x ∂(deltaOneMeasure p)| :=
                mul_le_mul_of_nonneg_right (hg_bnd (a k.1)) (abs_nonneg _)
            _ < R * ((ε / 8) / (R * (N : ℝ))) := mul_lt_mul_of_pos_left (hm_k k) hR_pos
            _ = (ε / 8) / (N : ℝ) := by field_simp [hR_pos.ne']
        calc |∑ k : Fin N, (g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure (ps m)) -
                g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure p))|
            ≤ ∑ k : Fin N, |g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure (ps m)) -
                g (a k.1) * ∫ x, φ k x ∂(deltaOneMeasure p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _k : Fin N, (ε / 8) / (N : ℝ) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ fun k _ ↦ hterm k
          _ = ε / 8 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [Nat.cast_ne_zero.2 hN_pos.ne']
      have hη_eq : η = ε / 8 := rfl
      have hδ₁_eq : δ₁ = ε / 8 := rfl
      have h1 := (hg_trunc (ps m)).trans_lt hm_tail
      have h2 : |∫ x, g x ∂(deltaOneMeasure (ps m)) -
          ∫ x, gApp x ∂(deltaOneMeasure (ps m))| < ε / 4 :=
        (hg_approx (ps m)).trans_lt (by linarith [hη_eq, hm_inf])
      have h3 := h_app_diff
      have h4 : |∫ x, g x ∂(deltaOneMeasure p) - ∫ x, gApp x ∂(deltaOneMeasure p)| < ε / 4 :=
        (hg_approx p).trans_lt (by linarith [hη_eq, hφInf_p])
      have h5 := (hg_trunc p).trans_lt hp_tail_R
      have hsplit : ∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, f x ∂(deltaOneMeasure p) =
          (∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))) +
          (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))) +
          (∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)) +
          (∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)) +
          (∫ x, g x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure p)) := by ring
      rw [hsplit]
      have h4' : |∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)| < ε / 4 := by
        simpa [abs_sub_comm] using h4
      have h5' : |∫ x, g x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure p)| < δ₁ := by
        simpa [abs_sub_comm] using h5
      calc |(∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))) +
              (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))) +
              (∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)) +
              (∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)) +
              (∫ x, g x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure p))|
          ≤ |∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))| +
            |∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))| +
            |∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)| +
            |∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)| +
            |∫ x, g x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure p)| := by
              linarith [abs_add_le
                ((∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))) +
                  (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))) +
                  (∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)) +
                  (∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)))
                (∫ x, g x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure p)),
                abs_add_le
                  ((∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))) +
                    (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))) +
                    (∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)))
                  (∫ x, gApp x ∂(deltaOneMeasure p) - ∫ x, g x ∂(deltaOneMeasure p)),
                abs_add_le
                  ((∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m))) +
                    (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m))))
                  (∫ x, gApp x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure p)),
                abs_add_le
                  (∫ x, f x ∂(deltaOneMeasure (ps m)) - ∫ x, g x ∂(deltaOneMeasure (ps m)))
                  (∫ x, g x ∂(deltaOneMeasure (ps m)) - ∫ x, gApp x ∂(deltaOneMeasure (ps m)))]
        _ ≤ 7 * ε / 8 := by linarith [hδ₁_eq, h1, h2, h3, h4', h5']
    simpa [Real.dist_eq, abs_of_nonneg (w1Dist_nonneg (ps m) p)] using
      hw_le.trans_lt (by linarith : 7 * ε / 8 < ε)

end WeakConvergence

end Papers.arxiv_2104_11205
