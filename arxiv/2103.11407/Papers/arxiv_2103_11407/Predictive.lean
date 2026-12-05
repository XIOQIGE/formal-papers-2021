module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.HierarchicalPosterior

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# IBP Base Additivity and Single-Group Predictive Coupling (Section 3.5)

Formalizes CRM-base additivity for IBP laws and kernels (`ibpLaw_add_base`, `ibpKernel_add_base`),
the compound-Poisson univariate post-thinned IBP representation
(`ibpLaw_one_eq_poisson_sum_univariateTruncMarkMeasure`), the James (2017, Proposition 3.2)
single-group predictive laws and Giry-measurable Markov kernels (`singleGroupPredictiveLaw`,
`singleGroupPredictiveKernel`, `singleGroupPredictiveSeqKernel`), and the `(M + 1)`-customer
predictive split identity (`ibpLaw_succ_split`) under standard Lean axioms.

## Source correspondence

Formalizes CRM-base additivity and the James (2017, Proposition 3.2) single-group predictive
coupling used in Section 3.5 (``) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

attribute [local fun_prop] ENNReal.measurable_expNeg measurable_fixedAtomMeasureENNReal
  TauCeti.Probability.measurable_poissonMeasure

/-! ### Shared Private Helpers -/

private lemma measurable_smul_dirac_pred {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma lintegral_finset_sum_measure_pred {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_prod_infinitePi_pred {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma lintegral_pow_poissonMeasure_pred (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∫⁻ k : ℕ, q ^ k ∂poissonMeasure r =
      (ENNReal.expNeg ((r : ℝ≥0∞) * (1 - q)) : ℝ≥0∞) := by
  set z : ℝ := q.toReal
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  have hz1 : z ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  have hq_eq : q = ENNReal.ofReal z :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hq)).symm
  simp_rw [show ∀ k : ℕ, q ^ k = ENNReal.ofReal (z ^ k) from fun k ↦ by
    rw [hq_eq, ENNReal.ofReal_pow hz0]]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg hz0 k) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r z)]
  have hexp : (r : ℝ≥0∞) * (1 - q) = (((r : ℝ) * (1 - z)).toNNReal : ℝ≥0∞) := by
    rw [hq_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hz0, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]; rfl
  rw [hexp, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
    Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg r) (sub_nonneg.mpr hz1))]
  congr 2; ring

private lemma measurable_sum_dirac_range_fn_pred {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (r : Ω → ℕ) (hr : Measurable r) (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ k, Measurable (c k)) (y : ℕ → Ω → X) (hy : ∀ k, Measurable (y k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (r ω), c k ω • Measure.dirac (y k ω) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, c k p.2 • Measure.dirac (y k p.2))
    fun m ↦ Finset.measurable_sum (Finset.range m) fun k _ ↦
      measurable_smul_dirac_pred (hc k) (hy k)).comp (hr.prodMk measurable_id)

private lemma measurable_prod_range_pair_pred {X : Type*} [MeasurableSpace X] {M : ℕ}
    (w : X → (Fin M → ℝ≥0) → ℝ≥0∞)
    (hw : Measurable fun p : X × (Fin M → ℝ≥0) ↦ w p.1 p.2) :
    Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
      ∏ ℓ ∈ Finset.range p.1, w (p.2.1 ℓ) (p.2.2 ℓ).1 :=
  measurable_from_prod_countable_right
    (f := fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
      ∏ ℓ ∈ Finset.range p.1, w (p.2.1 ℓ) (p.2.2 ℓ).1) fun n ↦ by
    dsimp only
    exact Finset.measurable_prod (Finset.range n) fun ℓ _ ↦
      hw.comp ((((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        (measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_snd)) :
        Measurable fun y : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦ (y.1 ℓ, (y.2 ℓ).1)))

private lemma lintegral_poisson_prod_infinitePi_mark {X : Type*} [MeasurableSpace X]
    (B : Measure X) [IsFiniteMeasure B] (hB : B Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞)
    (w_next : X → (Fin M → ℝ≥0) → ℝ≥0∞)
    (hm_w : Measurable fun p : X × (Fin M → ℝ≥0) ↦ w_next p.1 p.2)
    (hw_le : ∀ x a, w_next x a ≤ 1)
    (g_joint : X → (Fin M → ℝ≥0) × ℝ≥0 → ℝ≥0∞)
    (hm_gjoint : Measurable fun q : X × ((Fin M → ℝ≥0) × ℝ≥0) ↦ g_joint q.1 q.2)
    (hg_le : ∀ x p, g_joint x p ≤ 1)
    (hw_int : ∀ x a,
      w_next x a = ∫⁻ s : ℝ≥0, g_joint x (a, s) ∂groupJumpPosteriorKernel ν G M a) :
    let _ : IsProbabilityMeasure ((B Set.univ)⁻¹ • B) :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB (measure_ne_top B Set.univ)]⟩
    let _ : IsProbabilityMeasure ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) :=
      ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩
    ∫⁻ p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)),
        ∏ ℓ ∈ Finset.range p.1, w_next (p.2.1 ℓ) (p.2.2 ℓ).1
        ∂((poissonMeasure (ibpRate ν G M * B Set.univ).toNNReal).prod
          ((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
            (Measure.infinitePi fun _ : ℕ ↦
              (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M))) =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ p, (1 - g_joint x p) ∂activeMarkJumpJoint ν G M ∂B) :
        ℝ≥0∞) := by
  intro _ _
  have _ : IsProbabilityMeasure (jointTruncMarkMeasure ν G M) :=
    isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  have _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) :=
    ⟨by rw [activeMarkJumpJoint_univ]; exact htop⟩
  let W (x : X) : ℝ≥0∞ := ∫⁻ a : Fin M → ℝ≥0, w_next x a ∂jointTruncMarkMeasure ν G M
  have hm_W : Measurable W := hm_w.lintegral_prod_right'
  have hW_eq (x : X) :
      W x = ∫⁻ p : (Fin M → ℝ≥0) × ℝ≥0, g_joint x p
        ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) := by
    have hm_gx : Measurable fun p : (Fin M → ℝ≥0) × ℝ≥0 ↦ g_joint x p :=
      hm_gjoint.comp (measurable_const.prodMk measurable_id)
    dsimp only [W]
    simp_rw [hw_int x]
    rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel ν G htop]
    exact (Measure.lintegral_compProd hm_gx).symm
  have hW_le (x : X) : W x ≤ 1 := (lintegral_mono (hw_le x)).trans (by simp)
  have hAJ_step (n : ℕ) (Y : ℕ → X) :
      ∫⁻ seq : ℕ → (Fin M → ℝ≥0) × ℝ≥0,
          ∏ ℓ ∈ Finset.range n, w_next (Y ℓ) (seq ℓ).1
          ∂(Measure.infinitePi fun _ : ℕ ↦ (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) =
        ∏ ℓ ∈ Finset.range n, W (Y ℓ) := by
    rw [lintegral_finset_prod_infinitePi_pred
      (g := fun ℓ (p : (Fin M → ℝ≥0) × ℝ≥0) ↦ w_next (Y ℓ) p.1)
      _ (Finset.range n) (fun ℓ ↦ hm_w.comp (measurable_const.prodMk measurable_fst))]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    have hfst : ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M).fst =
        jointTruncMarkMeasure ν G M := by
      rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel ν G htop,
        Measure.fst_compProd]
    have hm_wy : Measurable fun a : Fin M → ℝ≥0 ↦ w_next (Y ℓ) a :=
      hm_w.comp (measurable_const.prodMk measurable_id)
    dsimp only [W]
    rw [← hfst, Measure.fst]
    exact (lintegral_map hm_wy measurable_fst).symm
  have hm_n : Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
      ∏ ℓ ∈ Finset.range p.1, w_next (p.2.1 ℓ) (p.2.2 ℓ).1 :=
    measurable_prod_range_pair_pred w_next hm_w
  rw [lintegral_prod _ hm_n.aemeasurable]
  have h_inner (n : ℕ) :
      ∫⁻ q : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0),
          ∏ ℓ ∈ Finset.range n, w_next (q.1 ℓ) (q.2 ℓ).1
          ∂((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
            (Measure.infinitePi fun _ : ℕ ↦
              (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M)) =
        (∫⁻ x, W x ∂((B Set.univ)⁻¹ • B)) ^ n := by
    have hm_q : Measurable fun q : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦
        ∏ ℓ ∈ Finset.range n, w_next (q.1 ℓ) (q.2 ℓ).1 :=
      Finset.measurable_prod (Finset.range n) fun ℓ _ ↦
        hm_w.comp ((((measurable_pi_apply ℓ).comp measurable_fst).prodMk
          (measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_snd)) :
          Measurable fun q : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦ (q.1 ℓ, (q.2 ℓ).1)))
    rw [lintegral_prod _ hm_q.aemeasurable]
    simp_rw [hAJ_step]
    rw [lintegral_finset_prod_infinitePi_pred _ (Finset.range n) fun _ ↦ hm_W,
      Finset.prod_const, Finset.card_range]
  refine (lintegral_congr h_inner).trans ?_
  have hWbar_le : ∫⁻ x, W x ∂((B Set.univ)⁻¹ • B) ≤ 1 :=
    (lintegral_mono hW_le).trans (by simp)
  rw [lintegral_pow_poissonMeasure_pred _ hWbar_le]
  congr 2
  have h1_W (x : X) : 1 - W x = (ibpRate ν G M)⁻¹ *
      ∫⁻ p, (1 - g_joint x p) ∂activeMarkJumpJoint ν G M := by
    rw [hW_eq]
    have hm_gx : Measurable fun p : (Fin M → ℝ≥0) × ℝ≥0 ↦ g_joint x p :=
      hm_gjoint.comp (measurable_const.prodMk measurable_id)
    have h1_sub : 1 - ∫⁻ p, g_joint x p ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) =
        ∫⁻ p, (1 - g_joint x p) ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) := by
      rw [lintegral_sub hm_gx
        (ne_top_of_le_ne_top ENNReal.one_ne_top
          ((lintegral_mono (μ := (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M)
            (hg_le x)).trans (by
              rw [lintegral_one, smul_apply, smul_eq_mul, activeMarkJumpJoint_univ,
                ENNReal.inv_mul_cancel h0 htop.ne])))
        (ae_of_all _ (hg_le x)), lintegral_const, measure_univ, mul_one]
    rw [h1_sub, lintegral_smul_measure, smul_eq_mul]
  have h1_sub_bar : 1 - ∫⁻ x, W x ∂((B Set.univ)⁻¹ • B) =
      (B Set.univ)⁻¹ * ∫⁻ x, (1 - W x) ∂B := by
    have h1 : ∫⁻ x, (1 - W x) ∂((B Set.univ)⁻¹ • B) =
        1 - ∫⁻ x, W x ∂((B Set.univ)⁻¹ • B) := by
      rw [lintegral_sub hm_W (ne_top_of_le_ne_top ENNReal.one_ne_top hWbar_le)
        (ae_of_all _ hW_le), lintegral_const, measure_univ, mul_one]
    rw [← h1, lintegral_smul_measure, smul_eq_mul]
  have hm_aj : Measurable fun x : X ↦
      ∫⁻ p, (1 - g_joint x p) ∂activeMarkJumpJoint ν G M :=
    (measurable_const.sub hm_gjoint).lintegral_prod_right'
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top htop.ne (measure_ne_top B Set.univ)),
    h1_sub_bar]
  simp_rw [h1_W]
  rw [lintegral_const_mul _ hm_aj]
  calc (ibpRate ν G M * B Set.univ) *
        ((B Set.univ)⁻¹ * ((ibpRate ν G M)⁻¹ *
          ∫⁻ x, ∫⁻ p, (1 - g_joint x p) ∂activeMarkJumpJoint ν G M ∂B))
      = (ibpRate ν G M * (ibpRate ν G M)⁻¹) *
          ((B Set.univ * (B Set.univ)⁻¹) *
            ∫⁻ x, ∫⁻ p, (1 - g_joint x p) ∂activeMarkJumpJoint ν G M ∂B) := by ring
    _ = _ := by
        rw [ENNReal.mul_inv_cancel h0 htop.ne,
          ENNReal.mul_inv_cancel hB (measure_ne_top B Set.univ), one_mul, one_mul]

private lemma lintegral_activeMarkJumpJoint_one_sub_expNeg_next {M : ℕ}
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (u : Fin M → ℝ≥0∞) (v : ℝ≥0∞) :
    ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * 0) : ℝ≥0∞)) * 0 ∂postThinnedLevyMeasure ν G M = 0 ∧
    ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s)
        ∂postThinnedLevyMeasure ν G M +
      ∫⁻ p : (Fin M → ℝ≥0) × ℝ≥0,
        (1 - (ENNReal.expNeg (∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞) *
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G p.2)
        ∂activeMarkJumpJoint ν G M =
      ∫⁻ s, (1 - (∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s) ∂ν := by
  refine ⟨by simp, ?_⟩
  let h (s : ℝ≥0) : ℝ≥0∞ := ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * v) : ℝ≥0∞) ∂G s
  have hm_h : Measurable h :=
    (show Measurable fun q : ℝ≥0 × ℝ≥0 ↦ (ENNReal.expNeg ((q.2 : ℝ≥0∞) * v) : ℝ≥0∞) by
      fun_prop).lintegral_kernel_prod_right' (κ := G)
  have hh_le (s : ℝ≥0) : h s ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans (by simp)
  have hm0 : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ M :=
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M
  have hm_1h : Measurable fun s : ℝ≥0 ↦ 1 - h s := measurable_const.sub hm_h
  have h1 : ∫⁻ s, (1 - h s) ∂postThinnedLevyMeasure ν G M =
      ∫⁻ s, ∫⁻ a in (activeMarkEvent M)ᶜ,
        (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s)
          ∂piMarkKernel G M s ∂ν := by
    rw [postThinnedLevyMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hm0.aemeasurable hm_1h.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    rw [compl_activeMarkEvent_eq_singleton_zero, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' 0 (by fun_prop), piMarkKernel_singleton_zero,
      smul_eq_mul]
    simp [h]
  have hm_g : Measurable fun q : ℝ≥0 × (Fin M → ℝ≥0) ↦
      1 - (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * u i) : ℝ≥0∞) * h q.1 :=
    measurable_const.sub ((by fun_prop : Measurable fun q : ℝ≥0 × (Fin M → ℝ≥0) ↦
      (ENNReal.expNeg (∑ i, (q.2 i : ℝ≥0∞) * u i) : ℝ≥0∞)).mul (hm_h.comp measurable_fst))
  have h2 : ∫⁻ p : (Fin M → ℝ≥0) × ℝ≥0,
        (1 - (ENNReal.expNeg (∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞) * h p.2)
        ∂activeMarkJumpJoint ν G M =
      ∫⁻ s, ∫⁻ a in activeMarkEvent M,
        (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s)
          ∂piMarkKernel G M s ∂ν := by
    rw [activeMarkJumpJoint_def, lintegral_map (by
      exact measurable_const.sub ((by fun_prop : Measurable fun p : (Fin M → ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg (∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞)).mul (hm_h.comp measurable_snd)))
        measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← lintegral_indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)),
      Measure.lintegral_compProd
        (hm_g.indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
    refine lintegral_congr fun s ↦ ?_
    rw [← lintegral_indicator (measurableSet_activeMarkEvent M)]
    exact lintegral_congr fun a ↦ by by_cases ha : a ∈ activeMarkEvent M <;> simp [ha]
  have hm_compl : Measurable fun s : ℝ≥0 ↦ ∫⁻ a in (activeMarkEvent M)ᶜ,
      (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s)
        ∂piMarkKernel G M s := by
    have heq (s : ℝ≥0) : ∫⁻ a in (activeMarkEvent M)ᶜ,
        (1 - (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s)
          ∂piMarkKernel G M s = (G s {0}) ^ M * (1 - h s) := by
      rw [compl_activeMarkEvent_eq_singleton_zero, Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac' 0 (by fun_prop), piMarkKernel_singleton_zero,
        smul_eq_mul]
      simp
    simp_rw [heq]; exact hm0.mul hm_1h
  rw [h1, h2, ← lintegral_add_left hm_compl]
  refine lintegral_congr fun s ↦ ?_
  rw [add_comm, lintegral_add_compl _ (measurableSet_activeMarkEvent M), piMarkKernel_apply]
  have hmE : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s := by fun_prop
  have hle (a : Fin M → ℝ≥0) :
      (ENNReal.expNeg (∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) * h s ≤ 1 :=
    mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)) (hh_le s)
  rw [lintegral_sub hmE (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
    lintegral_const, measure_univ, mul_one]
  congr 1
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
      fun i ↦ measurable_expNeg_mul_nnreal (u i)]

/-! ### Section 1: IBP Base Additivity and Single-Group James (2017) Proposition 3.2 -/

/-- **Base additivity for `ibpLaw`**: for independent base components `B₁, B₂`,
`ibpLaw (B₁ + B₂) ν G M` equals the convolution of `ibpLaw B₁ ν G M` and `ibpLaw B₂ ν G M`. -/
theorem ibpLaw_add_base {X : Type*} [MeasurableSpace X]
    (B₁ B₂ : Measure X) [SigmaFinite B₁] [SigmaFinite B₂] [SigmaFinite (B₁ + B₂)]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    ibpLaw (B₁ + B₂) ν G M =
      ((ibpLaw B₁ ν G M).prod (ibpLaw B₂ ν G M)).map (fun p i ↦ p.1 i + p.2 i) := by
  have hmAdd : Measurable fun p : (Fin M → Measure X) × (Fin M → Measure X) ↦
      fun i : Fin M ↦ p.1 i + p.2 i :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
  let _ : IsProbabilityMeasure
      (((ibpLaw B₁ ν G M).prod (ibpLaw B₂ ν G M)).map (fun p i ↦ p.1 i + p.2 i)) :=
    (Measure.isProbabilityMeasure_map_iff hmAdd.aemeasurable).mpr inferInstance
  refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
  have hmZ : Measurable fun Z : Fin M → Measure X ↦
      (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) := by fun_prop
  rw [laplaceFunctional_ibpLaw (B₁ + B₂) ν G M hf, lintegral_map hmZ hmAdd]
  simp_rw [lintegral_add_measure, Finset.sum_add_distrib, ENNReal.expNeg_add, ENNReal.coe_mul]
  rw [lintegral_prod_mul hmZ.aemeasurable hmZ.aemeasurable,
    laplaceFunctional_ibpLaw B₁ ν G M hf, laplaceFunctional_ibpLaw B₂ ν G M hf,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add]

/-- Finite-base `ibpKernel` additivity. -/
theorem ibpKernel_add_base {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (B₁ B₂ : Measure X) [IsFiniteMeasure B₁] [IsFiniteMeasure B₂] :
    ibpKernel ν G M (B₁ + B₂) =
      ((ibpKernel ν G M B₁).prod (ibpKernel ν G M B₂)).map (fun p i ↦ p.1 i + p.2 i) := by
  rw [ibpKernel_apply_of_isFiniteMeasure, ibpKernel_apply_of_isFiniteMeasure,
    ibpKernel_apply_of_isFiniteMeasure]
  exact ibpLaw_add_base B₁ B₂ ν G M

/-- Compound-Poisson sum representation of the single-customer post-thinned IBP process
`(ibpLaw B₀ (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)` using
`univariateTruncMarkMeasure ν G M` and `ibpRateStep ν G M`. -/
theorem ibpLaw_one_eq_poisson_sum_univariateTruncMarkMeasure {X : Type*} [MeasurableSpace X]
    (B₀ : Measure X) [IsFiniteMeasure B₀] (hB₀ : B₀ Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRateStep ν G M ≠ 0) (htop : ibpRateStep ν G M < ∞) :
    (ibpLaw B₀ (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0) =
      ((poissonMeasure (ibpRateStep ν G M * B₀ Set.univ).toNNReal).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν G M))).map
        (fun q ↦ ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ)) := by
  have h1_0 : ibpRate (postThinnedLevyMeasure ν G M) G 1 ≠ 0 := by
    rwa [ibpRate_postThinnedLevyMeasure_one]
  have h1_top : ibpRate (postThinnedLevyMeasure ν G M) G 1 < ∞ := by
    rwa [ibpRate_postThinnedLevyMeasure_one]
  rw [ibpLaw_eq_poisson_sum_jointTruncMarkMeasure B₀ hB₀ h1_0 h1_top,
    ibpRate_postThinnedLevyMeasure_one,
    Measure.map_map (measurable_pi_apply 0) (by
      exact measurable_pi_iff.mpr fun i ↦ measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun k _ ↦
          measurable_smul_dirac_pred (by fun_prop) (by fun_prop))]
  let _ : IsProbabilityMeasure ((B₀ Set.univ)⁻¹ • B₀) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB₀ (measure_ne_top B₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure (jointTruncMarkMeasure (postThinnedLevyMeasure ν G M) G 1) :=
    isProbabilityMeasure_jointTruncMarkMeasure h1_0 h1_top
  let _ : IsProbabilityMeasure (univariateTruncMarkMeasure ν G M) := by
    rw [univariateTruncMarkMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr
      inferInstance
  let f_mark : (ℕ → Fin 1 → ℝ≥0) → (ℕ → ℝ≥0) := fun seq ℓ ↦ seq ℓ 0
  have hf_mark : Measurable f_mark := by fun_prop
  have hpi_mark : (Measure.infinitePi fun _ : ℕ ↦
        jointTruncMarkMeasure (postThinnedLevyMeasure ν G M) G 1).map f_mark =
      Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν G M := by
    rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_pi_apply 0]
    simp_rw [← univariateTruncMarkMeasure_def]
  have hm_sum : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → ℝ≥0)) ↦
      ∑ ℓ ∈ Finset.range q.1, (q.2.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n) fun ℓ _ ↦
      measurable_smul_dirac_pred (by fun_prop) (by fun_prop)
  rw [← hpi_mark, ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ (B₀ Set.univ)⁻¹ • B₀),
    Measure.map_prod_map _ _ measurable_id hf_mark,
    ← Measure.map_id (μ := poissonMeasure (ibpRateStep ν G M * B₀ Set.univ).toNNReal),
    Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hf_mark),
    Measure.map_map hm_sum (measurable_id.prodMap (measurable_id.prodMap hf_mark))]
  simp only [Measure.map_id]; rfl

/-- Single-group predictive law of `Z^{(M + 1)} | (B₀, ω, a)` for `d` observed features at
locations `ω : Fin d → X` and marks `a : Fin d → Fin M → ℝ≥0`:
convolves a fresh `ibpLaw B (postThinnedLevyMeasure ν G M) G 1` draw with independent
`(groupJumpPosteriorKernel ν G M (a ℓ)).bind G` draws at `ω ℓ` (James 2017, Proposition 3.2). -/
def singleGroupPredictiveLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) : Measure (Measure X) :=
  (((ibpLaw B (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)).prod
    (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (a ℓ)).bind G)).map
    (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ))

/-- Defining equation for `singleGroupPredictiveLaw`. -/
theorem singleGroupPredictiveLaw_def {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) :
    singleGroupPredictiveLaw B ν G ω a =
      (((ibpLaw B (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)).prod
        (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (a ℓ)).bind G)).map
        (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ)) := (rfl)

/-- Every `singleGroupPredictiveLaw` is a probability measure. -/
instance isProbabilityMeasure_singleGroupPredictiveLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) :
    IsProbabilityMeasure (singleGroupPredictiveLaw B ν G ω a) := by
  have hm : Measurable fun q : Measure X × (Fin d → ℝ≥0) ↦
      q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      measurable_smul_dirac_pred (by fun_prop) measurable_const)
  rw [singleGroupPredictiveLaw_def]
  have _ : IsProbabilityMeasure
      ((ibpLaw B (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  have _ (ℓ : Fin d) : IsProbabilityMeasure ((groupJumpPosteriorKernel ν G M (a ℓ)).bind G) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ G.measurable.aemeasurable]
        simp⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Giry-measurable Markov kernel sending `(B, ℓ ↦ (ω ℓ, a ℓ))` to `singleGroupPredictiveLaw`. -/
def singleGroupPredictiveKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M d : ℕ) : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Measure X) where
  toFun p :=
    ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
      (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (p.2 ℓ).2).bind G)).map
      (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2 ℓ).1))
  measurable' := by
    let K₁ : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Measure X) :=
      ((ibpKernel (X := X) (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)).comap
        Prod.fst measurable_fst
    let K_post : Kernel (Fin M → ℝ≥0) ℝ≥0 :=
      (G.comp (groupJumpPosteriorKernel ν G M))
    let K₂ : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Fin d → ℝ≥0) :=
      (piMarkovKernel fun ℓ : Fin d ↦ K_post.comap
        (fun p : Fin d → X × (Fin M → ℝ≥0) ↦ (p ℓ).2)
        (measurable_snd.comp (measurable_pi_apply ℓ))).comap Prod.snd measurable_snd
    let f : (Measure X × (Fin d → X × (Fin M → ℝ≥0))) × (Measure X × (Fin d → ℝ≥0)) →
        Measure X :=
      fun r ↦ r.2.1 + ∑ ℓ : Fin d, (r.2.2 ℓ : ℝ≥0∞) • Measure.dirac (r.1.2 ℓ).1
    have hf : Measurable f :=
      (measurable_fst.comp measurable_snd).add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        measurable_smul_dirac_pred (by fun_prop)
          (measurable_fst.comp ((measurable_pi_apply ℓ).comp
            (measurable_snd.comp measurable_fst))))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (p : Measure X × (Fin d → X × (Fin M → ℝ≥0))) :
        ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
          (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (p.2 ℓ).2).bind G)).map
          (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2 ℓ).1)) S =
          ∫⁻ q, S.indicator 1 (f (p, q)) ∂((K₁ ×ₖ K₂) p) := by
      have hfp : Measurable (f ∘ Prod.mk p) := hf.comp measurable_prodMk_left
      have hK : (K₁ ×ₖ K₂) p =
          ((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
            (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (p.2 ℓ).2).bind G) := by
        simp only [K₁, K₂, K_post, Kernel.prod_apply, Kernel.comap_apply, piMarkovKernel_apply,
          Kernel.comp_apply]
        rw [Kernel.map_apply _ (measurable_pi_apply 0)]
      rw [← hK]
      change (Measure.map (f ∘ Prod.mk p) ((K₁ ×ₖ K₂) p)) S = _
      rw [Measure.map_apply hfp hS, ← lintegral_indicator_one (hfp hS)]; rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hS).comp hf).lintegral_kernel_prod_right'

/-- Evaluation of `singleGroupPredictiveKernel`. -/
@[simp, grind =] theorem singleGroupPredictiveKernel_apply {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M d : ℕ) (p : Measure X × (Fin d → X × (Fin M → ℝ≥0))) :
    singleGroupPredictiveKernel ν G M d p =
      ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
        (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M (p.2 ℓ).2).bind G)).map
        (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2 ℓ).1)) := (rfl)

/-- On finite base `B`, `singleGroupPredictiveKernel` evaluates to `singleGroupPredictiveLaw`. -/
theorem singleGroupPredictiveKernel_apply_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M d : ℕ) (B : Measure X) [IsFiniteMeasure B] (p : Fin d → X × (Fin M → ℝ≥0)) :
    singleGroupPredictiveKernel ν G M d (B, p) =
      singleGroupPredictiveLaw B ν G (fun ℓ ↦ (p ℓ).1) (fun ℓ ↦ (p ℓ).2) := by
  rw [singleGroupPredictiveKernel_apply, ibpKernel_apply_of_isFiniteMeasure,
    singleGroupPredictiveLaw_def]

/-- `singleGroupPredictiveKernel` is a Markov kernel. -/
instance isMarkovKernel_singleGroupPredictiveKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M d : ℕ) :
    IsMarkovKernel (singleGroupPredictiveKernel (X := X) ν G M d) := by
  classical
  refine ⟨fun p ↦ ?_⟩
  dsimp only [singleGroupPredictiveKernel, Kernel.coe_mk]
  have hm : Measurable fun q : Measure X × (Fin d → ℝ≥0) ↦
      q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2 ℓ).1 :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      measurable_smul_dirac_pred (by fun_prop) measurable_const)
  have _ : IsProbabilityMeasure
      ((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  have _ (ℓ : Fin d) : IsProbabilityMeasure ((groupJumpPosteriorKernel ν G M (p.2 ℓ).2).bind G) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ G.measurable.aemeasurable]; simp⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Sequence-indexed Giry-measurable Markov kernel drawing `Z^{(M+1)}` given
`(B, d, ω, â)`. -/
def singleGroupPredictiveSeqKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Kernel (Measure X × (ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0)))) (Measure X) where
  toFun p :=
    ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
      (Measure.infinitePi fun ℓ : ℕ ↦ (groupJumpPosteriorKernel ν G M (p.2.2.2 ℓ)).bind G)).map
      (fun q ↦ q.1 + ∑ ℓ ∈ Finset.range p.2.1, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2.2.1 ℓ)))
  measurable' := by
    let P_in := Measure X × (ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0)))
    let K₁ : Kernel P_in (Measure X) :=
      ((ibpKernel (X := X) (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0)).comap
        Prod.fst measurable_fst
    let K_post : Kernel (Fin M → ℝ≥0) ℝ≥0 := G.comp (groupJumpPosteriorKernel ν G M)
    let K₂ : Kernel P_in (ℕ → ℝ≥0) :=
      { toFun := fun p ↦ Measure.infinitePi fun ℓ : ℕ ↦ K_post (p.2.2.2 ℓ)
        measurable' := by
          let q (ℓ : ℕ) (p : P_in) : ProbabilityMeasure ℝ≥0 :=
            ⟨K_post (p.2.2.2 ℓ), inferInstance⟩
          have hq (ℓ : ℕ) : Measurable (q ℓ) :=
            (K_post.measurable.comp ((measurable_pi_apply ℓ).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))).subtype_mk
          exact TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hq) }
    have _ : IsMarkovKernel K₂ := ⟨fun p ↦ by
      change IsProbabilityMeasure (Measure.infinitePi fun ℓ : ℕ ↦ K_post (p.2.2.2 ℓ))
      infer_instance⟩
    let f : P_in × (Measure X × (ℕ → ℝ≥0)) → Measure X :=
      fun r ↦ r.2.1 + ∑ ℓ ∈ Finset.range r.1.2.1, (r.2.2 ℓ : ℝ≥0∞) • Measure.dirac (r.1.2.2.1 ℓ)
    have hf : Measurable f :=
      (measurable_fst.comp measurable_snd).add (measurable_sum_dirac_range_fn_pred
        (fun r : P_in × (Measure X × (ℕ → ℝ≥0)) ↦ r.1.2.1)
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (fun ℓ r ↦ (r.2.2 ℓ : ℝ≥0∞))
        (fun ℓ ↦ measurable_coe_nnreal_ennreal.comp
          ((measurable_pi_apply ℓ).comp (measurable_snd.comp measurable_snd)))
        (fun ℓ r ↦ r.1.2.2.1 ℓ)
        (fun ℓ ↦ (measurable_pi_apply ℓ).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (p : P_in) :
        ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
          (Measure.infinitePi fun ℓ : ℕ ↦
            (groupJumpPosteriorKernel ν G M (p.2.2.2 ℓ)).bind G)).map
          (fun q ↦ q.1 +
            ∑ ℓ ∈ Finset.range p.2.1, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2.2.1 ℓ))) S =
          ∫⁻ q, S.indicator 1 (f (p, q)) ∂((K₁ ×ₖ K₂) p) := by
      have hfp : Measurable (f ∘ Prod.mk p) := hf.comp measurable_prodMk_left
      have hK : (K₁ ×ₖ K₂) p =
          ((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
            (Measure.infinitePi fun ℓ : ℕ ↦
              (groupJumpPosteriorKernel ν G M (p.2.2.2 ℓ)).bind G) := by
        rw [Kernel.prod_apply]
        dsimp only [K₁, K₂, K_post]
        rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply 0)]
        change ((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
            (Measure.infinitePi fun ℓ : ℕ ↦
              (G.comp (groupJumpPosteriorKernel ν G M)) (p.2.2.2 ℓ)) = _
        congr 2
      rw [← hK]
      change (Measure.map (f ∘ Prod.mk p) ((K₁ ×ₖ K₂) p)) S = _
      rw [Measure.map_apply hfp hS, ← lintegral_indicator_one (hfp hS)]; rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hS).comp hf).lintegral_kernel_prod_right'

/-- Evaluation of `singleGroupPredictiveSeqKernel`. -/
@[simp, grind =] theorem singleGroupPredictiveSeqKernel_apply {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (p : Measure X × (ℕ × ((ℕ → X) × (ℕ → Fin M → ℝ≥0)))) :
    singleGroupPredictiveSeqKernel ν G M p =
      ((((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)).prod
        (Measure.infinitePi fun ℓ : ℕ ↦ (groupJumpPosteriorKernel ν G M (p.2.2.2 ℓ)).bind G)).map
        (fun q ↦ q.1 + ∑ ℓ ∈ Finset.range p.2.1, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2.2.1 ℓ))) :=
  (rfl)

/-- `singleGroupPredictiveSeqKernel` is a Markov kernel. -/
instance isMarkovKernel_singleGroupPredictiveSeqKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsMarkovKernel (singleGroupPredictiveSeqKernel (X := X) ν G M) := by
  refine ⟨fun p ↦ ?_⟩
  rw [singleGroupPredictiveSeqKernel_apply]
  have hm : Measurable fun q : Measure X × (ℕ → ℝ≥0) ↦
      q.1 + ∑ ℓ ∈ Finset.range p.2.1, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (p.2.2.1 ℓ) :=
    measurable_fst.add (Finset.measurable_sum (Finset.range p.2.1) fun ℓ _ ↦
      measurable_smul_dirac_pred (by fun_prop) measurable_const)
  have _ : IsProbabilityMeasure
      ((ibpKernel (postThinnedLevyMeasure ν G M) G 1 p.1).map (fun z ↦ z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  have _ (ℓ : ℕ) : IsProbabilityMeasure ((groupJumpPosteriorKernel ν G M (p.2.2.2 ℓ)).bind G) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ G.measurable.aemeasurable]; simp⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- **James (2017, Proposition 3.2) `(M + 1)`-customer IBP predictive split**: coupling
`coupledSingleGroupLaw B ν G M` with `singleGroupPredictiveSeqKernel ν G M` and pushing forward
to `(Z^{(1..M)}, Z^{(M+1)})` yields the `(M + 1)`-customer law `ibpLaw B ν G (M + 1)` split along
the first `M` and last coordinates. -/
theorem ibpLaw_succ_split {X : Type*} [MeasurableSpace X]
    (B : Measure X) [IsFiniteMeasure B] (hB : B Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    let K_pred : Kernel (Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)))) (Measure X) :=
      (singleGroupPredictiveSeqKernel ν G M).comap
        (fun q ↦ (B, (q.2.1, (q.2.2.1, fun ℓ ↦ (q.2.2.2 ℓ).1))))
        (measurable_const.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_pi_iff.mpr fun ℓ ↦ measurable_fst.comp ((measurable_pi_apply ℓ).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
    (((coupledSingleGroupLaw B ν G M) ⊗ₘ K_pred).map
        (fun r ↦ (fun i : Fin M ↦ ∑ ℓ ∈ Finset.range r.1.2.1,
            ((r.1.2.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (r.1.2.2.1 ℓ), r.2))) =
      (ibpLaw B ν G (M + 1)).map (fun Z ↦ (fun i : Fin M ↦ Z i.castSucc, Z (Fin.last M))) := by
  intro K_pred
  let _ := isProbabilityMeasure_coupledSingleGroupLaw B hB ν G M h0 htop
  let _ : IsProbabilityMeasure ((B Set.univ)⁻¹ • B) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB (measure_ne_top B Set.univ)]⟩
  let _ : IsProbabilityMeasure ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) :=
    ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let Ω₁ := Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)))
  let Φ₁ : Ω₁ → Fin M → Measure X := fun q i ↦
    ∑ ℓ ∈ Finset.range q.2.1, ((q.2.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ)
  have hm_Φ₁ : Measurable Φ₁ := measurable_pi_iff.mpr fun i ↦
    measurable_from_prod_countable_right (f := fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
      ∑ ℓ ∈ Finset.range p.1, ((p.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (p.2.1 ℓ))
      (fun n ↦ Finset.measurable_sum (Finset.range n) fun ℓ _ ↦
        measurable_smul_dirac_pred (by fun_prop) (by fun_prop)) |>.comp measurable_snd
  have hm_L : Measurable fun r : Ω₁ × Measure X ↦ (Φ₁ r.1, r.2) :=
    (hm_Φ₁.comp measurable_fst).prodMk measurable_snd
  have hm_R : Measurable fun Z : Fin (M + 1) → Measure X ↦
      (fun i : Fin M ↦ Z i.castSucc, Z (Fin.last M)) := by fun_prop
  let snocM : (Fin M → Measure X) × Measure X → Fin (M + 1) → Measure X :=
    fun p i ↦ Fin.snoc (α := fun _ ↦ Measure X) p.1 p.2 i
  have hm_snoc : Measurable snocM := measurable_pi_iff.mpr fun i ↦ by
    dsimp [snocM]; induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_snd
    | cast j => simp_rw [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
  let _ : IsProbabilityMeasure (((coupledSingleGroupLaw B ν G M) ⊗ₘ K_pred).map
      (fun r ↦ (Φ₁ r.1, r.2))) :=
    (Measure.isProbabilityMeasure_map_iff hm_L.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure
      ((ibpLaw B ν G (M + 1)).map (fun Z ↦ (fun i : Fin M ↦ Z i.castSucc, Z (Fin.last M)))) :=
    (Measure.isProbabilityMeasure_map_iff hm_R.aemeasurable).mpr inferInstance
  have hsnoc_eq : (((coupledSingleGroupLaw B ν G M) ⊗ₘ K_pred).map
        (fun r ↦ (Φ₁ r.1, r.2))).map snocM = ibpLaw B ν G (M + 1) := by
    refine measure_pi_eq_of_joint_laplaceFunctional_eq fun f hf ↦ ?_
    have hm_exp : Measurable fun Z : Fin (M + 1) → Measure X ↦
        (ENNReal.expNeg (∑ i, ∫⁻ x, f i x ∂Z i) : ℝ≥0∞) := by fun_prop
    rw [Measure.map_map hm_snoc hm_L, lintegral_map hm_exp (hm_snoc.comp hm_L),
      laplaceFunctional_ibpLaw B ν G (M + 1) hf]
    have hsum_fn (r : Ω₁ × Measure X) :
        ∑ i : Fin (M + 1), ∫⁻ x, f i x ∂snocM (Φ₁ r.1, r.2) i =
          (∑ i : Fin M, ∫⁻ x, f i.castSucc x ∂Φ₁ r.1 i) + ∫⁻ x, f (Fin.last M) x ∂r.2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [snocM]; rw [Fin.snoc_castSucc]
      · dsimp [snocM]; rw [Fin.snoc_last]
    dsimp only [Function.comp_apply]
    simp_rw [hsum_fn]
    have hm_prod_fn : Measurable fun r : Ω₁ × Measure X ↦ (ENNReal.expNeg
        ((∑ i : Fin M, ∫⁻ x, f i.castSucc x ∂Φ₁ r.1 i) +
          ∫⁻ x, f (Fin.last M) x ∂r.2) : ℝ≥0∞) := by fun_prop
    rw [Measure.lintegral_compProd hm_prod_fn]
    let f' : Fin M → X → ℝ≥0∞ := fun i ↦ f i.castSucc
    let g : X → ℝ≥0∞ := f (Fin.last M)
    have hinner (q : Ω₁) :
        ∫⁻ z : Measure X, (ENNReal.expNeg
            ((∑ i : Fin M, ∫⁻ x, f' i x ∂Φ₁ q i) + ∫⁻ x, g x ∂z) : ℝ≥0∞) ∂K_pred q =
          (ENNReal.expNeg (∑ ℓ ∈ Finset.range q.2.1,
              (∑ i : Fin M, ((q.2.2.2 ℓ).1 i : ℝ≥0∞) * f' i (q.2.2.1 ℓ))) : ℝ≥0∞) *
            ((ENNReal.expNeg (∫⁻ x, ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞)
              ∂G s) ∂postThinnedLevyMeasure ν G M ∂B) : ℝ≥0∞) *
              ∏ ℓ ∈ Finset.range q.2.1, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (q.2.2.1 ℓ)) :
                ℝ≥0∞) ∂((groupJumpPosteriorKernel ν G M (q.2.2.2 ℓ).1).bind G)) := by
      dsimp only [K_pred]
      rw [Kernel.comap_apply, singleGroupPredictiveSeqKernel_apply,
        ibpKernel_apply_of_isFiniteMeasure]
      have hm_sumM : Measurable fun z : Measure X ↦
          (ENNReal.expNeg ((∑ i : Fin M, ∫⁻ x, f' i x ∂Φ₁ q i) + ∫⁻ x, g x ∂z) : ℝ≥0∞) := by
        fun_prop
      have hm_add_z : Measurable fun p : Measure X × (ℕ → ℝ≥0) ↦
          p.1 + ∑ ℓ ∈ Finset.range q.2.1, (p.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ) :=
        measurable_fst.add (Finset.measurable_sum (Finset.range q.2.1) fun ℓ _ ↦
          measurable_smul_dirac_pred (by fun_prop) measurable_const)
      rw [lintegral_map hm_sumM hm_add_z]
      have h_z_split (p : Measure X × (ℕ → ℝ≥0)) :
          (ENNReal.expNeg ((∑ i : Fin M, ∫⁻ x, f' i x ∂Φ₁ q i) + ∫⁻ x, g x
              ∂(p.1 + ∑ ℓ ∈ Finset.range q.2.1,
                (p.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ))) : ℝ≥0∞) =
            (ENNReal.expNeg (∑ ℓ ∈ Finset.range q.2.1,
                ∑ i : Fin M, ((q.2.2.2 ℓ).1 i : ℝ≥0∞) * f' i (q.2.2.1 ℓ)) : ℝ≥0∞) *
              ((ENNReal.expNeg (∫⁻ x, g x ∂p.1) : ℝ≥0∞) *
                ∏ ℓ ∈ Finset.range q.2.1,
                  (ENNReal.expNeg ((p.2 ℓ : ℝ≥0∞) * g (q.2.2.1 ℓ)) : ℝ≥0∞)) := by
        dsimp only [Φ₁, g, f']
        rw [lintegral_add_measure, lintegral_finset_sum_measure_pred]
        simp_rw [lintegral_finset_sum_measure_pred, lintegral_smul_measure,
          lintegral_dirac' _ (hf _), smul_eq_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range q.2.1),
          ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_add, ENNReal.coe_mul]
        simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      simp_rw [h_z_split]
      have hm_1 : Measurable fun z : Measure X ↦ (ENNReal.expNeg (∫⁻ x, g x ∂z) : ℝ≥0∞) := by
        fun_prop
      have hm_2 : Measurable fun a : ℕ → ℝ≥0 ↦ ∏ ℓ ∈ Finset.range q.2.1,
          (ENNReal.expNeg ((a ℓ : ℝ≥0∞) * g (q.2.2.1 ℓ)) : ℝ≥0∞) := by fun_prop
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_prod_mul hm_1.aemeasurable hm_2.aemeasurable]
      congr 2
      · have hL1 := laplaceFunctional_ibpLaw B (postThinnedLevyMeasure ν G M) G 1
          (f := fun _ ↦ g) (fun _ ↦ hf (Fin.last M))
        rw [lintegral_map hm_1 (measurable_pi_apply 0)]
        simpa only [Fin.sum_univ_one, Fin.prod_univ_one] using hL1
      · have _ (ℓ : ℕ) : IsProbabilityMeasure
            ((groupJumpPosteriorKernel ν G M (q.2.2.2 ℓ).1).bind G) :=
          ⟨by rw [Measure.bind_apply MeasurableSet.univ G.measurable.aemeasurable]; simp⟩
        exact lintegral_finset_prod_infinitePi_pred
          (fun ℓ : ℕ ↦ (groupJumpPosteriorKernel ν G M (q.2.2.2 ℓ).1).bind G)
          (Finset.range q.2.1)
          (g := fun ℓ (b : ℝ≥0) ↦ (ENNReal.expNeg ((b : ℝ≥0∞) * g (q.2.2.1 ℓ)) : ℝ≥0∞))
          fun ℓ ↦ by fun_prop
    change ∫⁻ q, ∫⁻ z, (ENNReal.expNeg
        ((∑ i : Fin M, ∫⁻ x, f' i x ∂Φ₁ q i) + ∫⁻ x, g x ∂z) : ℝ≥0∞) ∂K_pred q
        ∂coupledSingleGroupLaw B ν G M = _
    simp_rw [hinner]
    let w_next (x : X) (a : Fin M → ℝ≥0) : ℝ≥0∞ :=
      (ENNReal.expNeg (∑ i : Fin M, (a i : ℝ≥0∞) * f' i x) : ℝ≥0∞) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞)
          ∂((groupJumpPosteriorKernel ν G M a).bind G)
    have hm_w : Measurable fun p : X × (Fin M → ℝ≥0) ↦ w_next p.1 p.2 := by
      have hm1 : Measurable fun p : X × (Fin M → ℝ≥0) ↦
          (ENNReal.expNeg (∑ i : Fin M, (p.2 i : ℝ≥0∞) * f' i p.1) : ℝ≥0∞) := by fun_prop
      have hm2 : Measurable fun p : X × (Fin M → ℝ≥0) ↦
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g p.1) : ℝ≥0∞)
            ∂((groupJumpPosteriorKernel ν G M p.2).bind G) :=
        (show Measurable fun r : (X × (Fin M → ℝ≥0)) × ℝ≥0 ↦
          (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g r.1.1) : ℝ≥0∞) by
          fun_prop).lintegral_kernel_prod_right'
          (κ := (G.comp (groupJumpPosteriorKernel ν G M)).comap Prod.snd measurable_snd)
      exact hm1.mul hm2
    have hq_rew (q : Ω₁) : (ENNReal.expNeg (∑ ℓ ∈ Finset.range q.2.1,
            (∑ i : Fin M, ((q.2.2.2 ℓ).1 i : ℝ≥0∞) * f' i (q.2.2.1 ℓ))) : ℝ≥0∞) *
          ((ENNReal.expNeg (∫⁻ x, ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞)
            ∂G s) ∂postThinnedLevyMeasure ν G M ∂B) : ℝ≥0∞) *
            ∏ ℓ ∈ Finset.range q.2.1, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g (q.2.2.1 ℓ)) :
              ℝ≥0∞) ∂((groupJumpPosteriorKernel ν G M (q.2.2.2 ℓ).1).bind G)) =
        (ENNReal.expNeg (∫⁻ x, ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞)
            ∂G s) ∂postThinnedLevyMeasure ν G M ∂B) : ℝ≥0∞) *
          ∏ ℓ ∈ Finset.range q.2.1, w_next (q.2.2.1 ℓ) (q.2.2.2 ℓ).1 := by
      rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, mul_left_comm,
        ← Finset.prod_mul_distrib]
    simp_rw [hq_rew]
    have hm_tail_q : Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
        ∏ ℓ ∈ Finset.range p.1, w_next (p.2.1 ℓ) (p.2.2 ℓ).1 :=
      measurable_prod_range_pair_pred w_next hm_w
    have hm_prod_q : Measurable fun q : Ω₁ ↦
        ∏ ℓ ∈ Finset.range q.2.1, w_next (q.2.2.1 ℓ) (q.2.2.2 ℓ).1 :=
      hm_tail_q.comp measurable_snd
    rw [lintegral_const_mul _ hm_prod_q, coupledSingleGroupLaw_def]
    rw [lintegral_prod (fun q : Ω₁ ↦ ∏ ℓ ∈ Finset.range q.2.1, w_next (q.2.2.1 ℓ) (q.2.2.2 ℓ).1)
      hm_prod_q.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    let g_joint (x : X) (p : (Fin M → ℝ≥0) × ℝ≥0) : ℝ≥0∞ :=
      (ENNReal.expNeg (∑ i : Fin M, (p.1 i : ℝ≥0∞) * f' i x) : ℝ≥0∞) *
        ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞) ∂G p.2
    have hm_gjoint : Measurable fun q : X × ((Fin M → ℝ≥0) × ℝ≥0) ↦ g_joint q.1 q.2 := by
      have hm1 : Measurable fun q : X × ((Fin M → ℝ≥0) × ℝ≥0) ↦
          (ENNReal.expNeg (∑ i, (q.2.1 i : ℝ≥0∞) * f' i q.1) : ℝ≥0∞) := by fun_prop
      have hm2 : Measurable fun q : X × ((Fin M → ℝ≥0) × ℝ≥0) ↦
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g q.1) : ℝ≥0∞) ∂G q.2.2 := by
        have hm_base : Measurable fun r : X × ℝ≥0 ↦
            ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g r.1) : ℝ≥0∞) ∂G r.2 :=
          (show Measurable fun p : (X × ℝ≥0) × ℝ≥0 ↦
            (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g p.1.1) : ℝ≥0∞) by
            fun_prop).lintegral_kernel_prod_right' (κ := G.comap Prod.snd measurable_snd)
        exact hm_base.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact hm1.mul hm2
    have hw_le (x : X) (a : Fin M → ℝ≥0) : w_next x a ≤ 1 := by
      dsimp only [w_next]
      exact mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
        ((lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
          (by simp))
    have hg_le (x : X) (p : (Fin M → ℝ≥0) × ℝ≥0) : g_joint x p ≤ 1 := by
      dsimp only [g_joint]
      exact mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
        ((lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
          (by simp))
    have hw_int (x : X) (a : Fin M → ℝ≥0) :
        w_next x a = ∫⁻ s : ℝ≥0, g_joint x (a, s) ∂groupJumpPosteriorKernel ν G M a := by
      dsimp only [w_next, g_joint]
      have hm_b : Measurable fun b : ℝ≥0 ↦
          (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞) := by fun_prop
      have hm_gs : Measurable fun s : ℝ≥0 ↦
          ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞) ∂G s :=
        (show Measurable fun r : ℝ≥0 × ℝ≥0 ↦
          (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g x) : ℝ≥0∞) by
          fun_prop).lintegral_kernel_prod_right' (κ := G)
      rw [Measure.lintegral_bind G.measurable.aemeasurable hm_b.aemeasurable,
        ← lintegral_const_mul _ hm_gs]
    rw [lintegral_poisson_prod_infinitePi_mark B hB ν G M h0 htop w_next hm_w hw_le g_joint
      hm_gjoint hg_le hw_int, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
    congr 2
    have hm_post : Measurable fun x : X ↦
        ∫⁻ s, (1 - ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞) ∂G s)
          ∂postThinnedLevyMeasure ν G M :=
      (measurable_const.sub ((show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g r.1.1) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right'
        (κ := G.comap Prod.snd measurable_snd))).lintegral_prod_right'
    rw [← lintegral_add_left hm_post]
    refine lintegral_congr fun x ↦ ?_
    have hstep := (lintegral_activeMarkJumpJoint_one_sub_expNeg_next ν G
      (fun i ↦ f' i x) (g x)).2
    have hprod_fin (s : ℝ≥0) :
        (∏ i : Fin (M + 1), ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i x) : ℝ≥0∞) ∂G s) =
          (∏ i : Fin M, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f' i x) : ℝ≥0∞) ∂G s) *
            ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * g x) : ℝ≥0∞) ∂G s :=
      Fin.prod_univ_castSucc _
    simp_rw [hprod_fin]
    dsimp only [g_joint]
    exact hstep
  let splitM : (Fin (M + 1) → Measure X) → (Fin M → Measure X) × Measure X :=
    fun Z ↦ (fun i : Fin M ↦ Z i.castSucc, Z (Fin.last M))
  have hm_split : Measurable splitM := hm_R
  have hcomp_id : splitM ∘ snocM = id := by
    funext p
    ext1
    · funext i; dsimp [splitM, snocM]; rw [Fin.snoc_castSucc]
    · dsimp [splitM, snocM]; rw [Fin.snoc_last]
  have hres := congrArg (Measure.map splitM) hsnoc_eq
  rwa [Measure.map_map hm_split hm_snoc, hcomp_id, Measure.map_id] at hres

end Papers.arxiv_2103_11407
