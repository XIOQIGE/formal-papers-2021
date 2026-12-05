module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.HierarchicalJoint

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Coupled Hierarchical Bayes Representation of `(B₀, μ, Z)`

Formalizes the conditional decomposition kernel `groupCRMDecompositionKernel`, the coupled
hierarchical probability measure `coupledHierarchicalLaw`, the coupled group CRM map
`coupledGroupCRM`, and the full coupled hierarchical Bayes identity
`hibpFullJointLaw_eq_coupled_hierarchical` under standard Lean axioms.

## Main declarations

- `groupCRMDecompositionKernel`, `groupCRMDecompositionKernel_apply`,
  `isMarkovKernel_groupCRMDecompositionKernel`, `coupledHierarchicalLaw`,
  `coupledHierarchicalLaw_def`, `coupledGroupCRM`, `coupledGroupCRM_def`,
  `measurable_coupledGroupCRM`, `measurable_coupledFull_map`,
  `hibpFullJointLaw_eq_coupled_hierarchical`.

## Source correspondence

Formalizes the full joint `(B₀, (μ, Z))` coupling step in the proof of Section 3.4 Proposition 3.4
(``, ``, `arXiv:2103.11407v1`, `HIBPslabposteriorSubmit.tex`)
under standard Lean axioms.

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

private lemma measurable_smul_dirac {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma lintegral_finset_sum_measure {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_prod_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma lintegral_pow_poissonMeasure (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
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

private lemma measurable_sum_range_fn {α : Type*} [MeasurableSpace α]
    (n : α → ℕ) (hn : Measurable n) (g : ℕ → α → ℝ≥0∞) (hg : ∀ l, Measurable (g l)) :
    Measurable fun a ↦ ∑ l ∈ Finset.range (n a), g l a :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × α ↦ ∑ l ∈ Finset.range p.1, g l p.2) fun m ↦
    Finset.measurable_sum (Finset.range m) fun l _ ↦ hg l).comp (hn.prodMk measurable_id)

private lemma measurable_prod_range_fn {α : Type*} [MeasurableSpace α]
    (n : α → ℕ) (hn : Measurable n) (g : ℕ → α → ℝ≥0∞) (hg : ∀ l, Measurable (g l)) :
    Measurable fun a ↦ ∏ l ∈ Finset.range (n a), g l a :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × α ↦ ∏ l ∈ Finset.range p.1, g l p.2) fun m ↦
    Finset.measurable_prod (Finset.range m) fun l _ ↦ hg l).comp (hn.prodMk measurable_id)

private lemma measurable_sum_dirac_range_fn {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (r : Ω → ℕ) (hr : Measurable r) (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ k, Measurable (c k))
    (y : ℕ → Ω → X) (hy : ∀ k, Measurable (y k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (r ω), c k ω • Measure.dirac (y k ω) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, c k p.2 • Measure.dirac (y k p.2))
    fun m ↦ Finset.measurable_sum (Finset.range m) fun k _ ↦
      measurable_smul_dirac (hc k) (hy k)).comp (hr.prodMk measurable_id)

/-! ### Coupled Hierarchical Bayes Representation (Proposition 3.4) -/

private lemma lintegral_activeMarkJumpJoint_add_postThinned_hp {M : ℕ}
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (u₀ : ℝ≥0∞) (u : Fin M → ℝ≥0∞) :
    ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀) : ℝ≥0∞)) ∂postThinnedLevyMeasure ν G M +
        ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * u₀ + ∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞))
          ∂activeMarkJumpJoint ν G M =
      ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀) : ℝ≥0∞) *
        ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * u i) : ℝ≥0∞) ∂G s) ∂ν := by
  have hm0 : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ M :=
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M
  have hm_f0 : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀) : ℝ≥0∞) := by
    fun_prop
  have hm_g : Measurable fun q : ℝ≥0 × (Fin M → ℝ≥0) ↦
      1 - (ENNReal.expNeg ((q.1 : ℝ≥0∞) * u₀ + ∑ i, (q.2 i : ℝ≥0∞) * u i) : ℝ≥0∞) := by
    fun_prop
  have hzero_int (s : ℝ≥0) :
      ∫⁻ a in (activeMarkEvent M)ᶜ,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
          ∂piMarkKernel G M s =
        (G s {0}) ^ M * (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀) : ℝ≥0∞)) := by
    have hm_sa : Measurable fun a : Fin M → ℝ≥0 ↦
        1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by
      fun_prop
    rw [compl_activeMarkEvent_eq_singleton_zero, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' 0 hm_sa, piMarkKernel_singleton_zero, smul_eq_mul]
    simp [mul_comm]
  have h1 : ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀) : ℝ≥0∞)) ∂postThinnedLevyMeasure ν G M =
      ∫⁻ s, ∫⁻ a in (activeMarkEvent M)ᶜ,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
          ∂piMarkKernel G M s ∂ν := by
    rw [postThinnedLevyMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hm0.aemeasurable hm_f0.aemeasurable]
    exact lintegral_congr fun s ↦ (hzero_int s).symm
  have h2 : ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * u₀ +
        ∑ i, (p.1 i : ℝ≥0∞) * u i) : ℝ≥0∞)) ∂activeMarkJumpJoint ν G M =
      ∫⁻ s, ∫⁻ a in activeMarkEvent M,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
          ∂piMarkKernel G M s ∂ν := by
    rw [activeMarkJumpJoint_def, lintegral_map (by fun_prop) measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← lintegral_indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)),
      Measure.lintegral_compProd
        (hm_g.indicator (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
    refine lintegral_congr fun s ↦ ?_
    rw [← lintegral_indicator (measurableSet_activeMarkEvent M)]
    exact lintegral_congr fun a ↦ by by_cases ha : a ∈ activeMarkEvent M <;> simp [ha]
  have hm_compl : Measurable fun s : ℝ≥0 ↦ ∫⁻ a in (activeMarkEvent M)ᶜ,
      (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞))
        ∂piMarkKernel G M s := by
    simp_rw [hzero_int]; exact hm0.mul hm_f0
  rw [h1, h2, ← lintegral_add_left hm_compl]
  refine lintegral_congr fun s ↦ ?_
  rw [add_comm, lintegral_add_compl _ (measurableSet_activeMarkEvent M), piMarkKernel_apply]
  have hmE : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by fun_prop
  have hle (a : Fin M → ℝ≥0) :
      (ENNReal.expNeg ((s : ℝ≥0∞) * u₀ + ∑ i, (a i : ℝ≥0∞) * u i) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [lintegral_sub hmE (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
    lintegral_const, measure_univ, mul_one]
  congr 1
  simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hm_prod : Measurable fun a : Fin M → ℝ≥0 ↦
      ∏ i : Fin M, (ENNReal.expNeg ((a i : ℝ≥0∞) * u i) : ℝ≥0∞) := by fun_prop
  rw [lintegral_const_mul _ hm_prod,
    lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G s)
      fun i ↦ measurable_expNeg_mul_nnreal (u i)]

private lemma piPoissonKernel_singleton_zero_hp {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (lam : ℝ≥0) :
    piPoissonKernel w lam {0} =
      (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [piPoissonKernel_apply, Measure.pi_singleton]; simp only [Pi.zero_apply]
  have hpt (i : ι) : poissonMeasure (w i * lam) {(0 : ℕ)} =
      (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
  simp_rw [hpt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul]
  push_cast; rfl

private lemma lintegral_one_sub_expNeg_tiltedLevyMeasure_lt_top (τ₀ : Measure ℝ≥0)
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞) (κ : ℝ≥0) :
    ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂tiltedLevyMeasure τ₀ κ < ∞ := by
  rw [tiltedLevyMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop : Measurable fun s : ℝ≥0 ↦
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)).aemeasurable
    (by fun_prop : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)).aemeasurable]
  refine (lintegral_mono fun s ↦ ?_).trans_lt hτ₀
  exact mul_le_of_le_one_left bot_le (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))

/-- Conditional kernel drawing `(μ̃_{j,M_j}, s̃_{j,k}, S_{j,k,l})` given the latent subcluster
configuration `(B̃_{0,J}, ξ, Ỹ, (X, L̃), Â)` of `coupledSubclusterLaw`. -/
def groupCRMDecompositionKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Kernel (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0)))))
      ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))) where
  toFun ω :=
    (Measure.pi fun j : Fin J ↦
        crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).prod
      ((Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2).prod
        (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)))
  measurable' := by
    let Ω := Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))
    let K_mu : Kernel Ω (Fin J → Measure X) :=
      { toFun := fun ω ↦
          Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1
        measurable' := by
          let p (j : Fin J) (ω : Ω) : ProbabilityMeasure (Measure X) :=
            ⟨crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1, inferInstance⟩
          have hp (j : Fin J) : Measurable (p j) :=
            ((crmKernel (X := X) (postThinnedLevyMeasure (ν j) (G j) (M j))).measurable.comp
              measurable_fst).subtype_mk
          have heq : (fun ω : Ω ↦ Measure.pi fun j : Fin J ↦
                crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1) =
              fun ω ↦ (ProbabilityMeasure.pi fun j ↦ p j ω).toMeasure := by
            funext ω; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
          rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp }
    let K_s : Kernel Ω (Fin J → ℕ → Measure ℝ≥0) :=
      { toFun := fun ω ↦ Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2
        measurable' := by
          let p (j : Fin J) (ω : Ω) : ProbabilityMeasure (ℕ → Measure ℝ≥0) :=
            ⟨Measure.infinitePi fun k : ℕ ↦ scaledPoissonLawKernel
              (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2, inferInstance⟩
          have hp (j : Fin J) : Measurable (p j) := by
            let q (k : ℕ) (ω : Ω) : ProbabilityMeasure (Measure ℝ≥0) :=
              ⟨scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
                (ω.2.2.2.1 k).2, inferInstance⟩
            have hq (k : ℕ) : Measurable (q k) :=
              ((scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))).measurable.comp
                (measurable_snd.comp ((measurable_pi_apply k).comp
                  (measurable_fst.comp (measurable_snd.comp
                    (measurable_snd.comp measurable_snd)))))).subtype_mk
            have hpi : Measurable fun ω : Ω ↦
                Measure.infinitePi fun k : ℕ ↦ (q k ω : Measure (Measure ℝ≥0)) :=
              TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hq)
            exact hpi.subtype_mk
          have heq : (fun ω : Ω ↦ Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
                scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j))
                  (ω.2.2.2.1 k).2) =
              fun ω ↦ (ProbabilityMeasure.pi fun j ↦ p j ω).toMeasure := by
            funext ω; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
          rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp }
    let K_S : Kernel Ω (Fin J → ℕ × ℕ → ℝ≥0) :=
      { toFun := fun ω ↦ Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)
        measurable' := by
          let p (j : Fin J) (ω : Ω) : ProbabilityMeasure (ℕ × ℕ → ℝ≥0) :=
            ⟨Measure.infinitePi fun kl : ℕ × ℕ ↦
              groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl), inferInstance⟩
          have hp (j : Fin J) : Measurable (p j) := by
            let q (kl : ℕ × ℕ) (ω : Ω) : ProbabilityMeasure ℝ≥0 :=
              ⟨groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl), inferInstance⟩
            have hq (kl : ℕ × ℕ) : Measurable (q kl) :=
              ((groupJumpPosteriorKernel (ν j) (G j) (M j)).measurable.comp
                ((measurable_pi_apply kl).comp ((measurable_pi_apply j).comp
                  (measurable_snd.comp (measurable_snd.comp
                    (measurable_snd.comp measurable_snd)))))).subtype_mk
            have hpi : Measurable fun ω : Ω ↦
                Measure.infinitePi fun kl : ℕ × ℕ ↦ (q kl ω : Measure ℝ≥0) :=
              TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hq)
            exact hpi.subtype_mk
          have heq : (fun ω : Ω ↦ Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
                groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)) =
              fun ω ↦ (ProbabilityMeasure.pi fun j ↦ p j ω).toMeasure := by
            funext ω; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
          rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp }
    let _ : IsMarkovKernel K_mu := ⟨fun ω ↦ by dsimp [K_mu]; infer_instance⟩
    let _ : IsMarkovKernel K_s := ⟨fun ω ↦ by dsimp [K_s]; infer_instance⟩
    let _ : IsMarkovKernel K_S := ⟨fun ω ↦ by dsimp [K_S]; infer_instance⟩
    rw [show (fun ω : Ω ↦ (Measure.pi fun j : Fin J ↦
          crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).prod
        ((Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)))) =
        (K_mu ×ₖ (K_s ×ₖ K_S)) from funext fun ω ↦ by
      simp only [Kernel.prod_apply]; rfl]
    exact (K_mu ×ₖ (K_s ×ₖ K_S)).measurable

/-- Evaluation of `groupCRMDecompositionKernel`. -/
@[simp, grind =] theorem groupCRMDecompositionKernel_apply {X : Type*} [MeasurableSpace X]
    {J : ℕ} (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) :
    groupCRMDecompositionKernel ν G M ω =
      (Measure.pi fun j : Fin J ↦
          crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).prod
        ((Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2).prod
          (Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl))) := (rfl)

/-- `groupCRMDecompositionKernel ν G M` is a Markov kernel. -/
instance isMarkovKernel_groupCRMDecompositionKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    IsMarkovKernel (groupCRMDecompositionKernel (X := X) ν G M) :=
  ⟨fun ω ↦ by rw [groupCRMDecompositionKernel_apply]; infer_instance⟩

/-- Coupled hierarchical probability law coupling `(B̃_{0,J}, ξ, Ỹ, (X, L̃), Â)` from
`coupledSubclusterLaw` with `(μ̃, s̃, S)` from `groupCRMDecompositionKernel`. -/
def coupledHierarchicalLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    Measure ((Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) ×
      ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0)))) :=
  (coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ groupCRMDecompositionKernel ν G M

/-- Defining equation for `coupledHierarchicalLaw`. -/
theorem coupledHierarchicalLaw_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ) :
    coupledHierarchicalLaw G₀ τ₀ ν G M =
      (coupledSubclusterLaw G₀ τ₀ ν G M) ⊗ₘ groupCRMDecompositionKernel ν G M := (rfl)

/-- Reconstruction of the group CRM `μ_j` from the coupled hierarchical components
(Equation `(3.17)` `mureppost`). -/
def coupledGroupCRM {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ξ : ℕ) (Y_tilde : ℕ → X) (X_cnt : ℕ → Fin J → ℕ)
    (mu_tilde : Fin J → Measure X) (s_tilde : Fin J → ℕ → Measure ℝ≥0)
    (S_jump : Fin J → ℕ × ℕ → ℝ≥0) (j : Fin J) : Measure X :=
  mu_tilde j +
    ∑ k ∈ Finset.range ξ, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂s_tilde j k) • Measure.dirac (Y_tilde k) +
    ∑ k ∈ Finset.range ξ,
      (∑ l ∈ Finset.range (X_cnt k j), (S_jump j (k, l) : ℝ≥0∞)) • Measure.dirac (Y_tilde k)

/-- Defining equation for `coupledGroupCRM`. -/
theorem coupledGroupCRM_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ξ : ℕ) (Y_tilde : ℕ → X) (X_cnt : ℕ → Fin J → ℕ)
    (mu_tilde : Fin J → Measure X) (s_tilde : Fin J → ℕ → Measure ℝ≥0)
    (S_jump : Fin J → ℕ × ℕ → ℝ≥0) (j : Fin J) :
    coupledGroupCRM ξ Y_tilde X_cnt mu_tilde s_tilde S_jump j =
      mu_tilde j +
        ∑ k ∈ Finset.range ξ, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂s_tilde j k) • Measure.dirac (Y_tilde k) +
        ∑ k ∈ Finset.range ξ,
          (∑ l ∈ Finset.range (X_cnt k j), (S_jump j (k, l) : ℝ≥0∞)) •
            Measure.dirac (Y_tilde k) := (rfl)

private lemma measurable_coupledGroupCRM_of_args {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {J : ℕ}
    {ξ : Ω → ℕ} (hξ : Measurable ξ)
    {Y : Ω → ℕ → X} (hY : ∀ k, Measurable fun ω ↦ Y ω k)
    {Xcnt : Ω → ℕ → Fin J → ℕ} (hX : ∀ k j, Measurable fun ω ↦ Xcnt ω k j)
    {μt : Ω → Fin J → Measure X} (hμ : ∀ j, Measurable fun ω ↦ μt ω j)
    {st : Ω → Fin J → ℕ → Measure ℝ≥0} (hs : ∀ j k, Measurable fun ω ↦ st ω j k)
    {Sj : Ω → Fin J → ℕ × ℕ → ℝ≥0} (hS : ∀ j k l, Measurable fun ω ↦ Sj ω j (k, l)) :
    Measurable fun ω ↦ coupledGroupCRM (ξ ω) (Y ω) (Xcnt ω) (μt ω) (st ω) (Sj ω) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp_rw [coupledGroupCRM_def]
  have hm1 : Measurable fun ω ↦ ∑ k ∈ Finset.range (ξ ω),
      (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂st ω j k) • Measure.dirac (Y ω k) :=
    measurable_sum_dirac_range_fn ξ hξ
      (fun k ω ↦ ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂st ω j k)
      (fun k ↦ (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp (hs j k))
      (fun k ω ↦ Y ω k) hY
  have hm2 : Measurable fun ω ↦ ∑ k ∈ Finset.range (ξ ω),
      (∑ l ∈ Finset.range (Xcnt ω k j), (Sj ω j (k, l) : ℝ≥0∞)) • Measure.dirac (Y ω k) :=
    measurable_sum_dirac_range_fn ξ hξ
      (fun k ω ↦ ∑ l ∈ Finset.range (Xcnt ω k j), (Sj ω j (k, l) : ℝ≥0∞))
      (fun k ↦ measurable_sum_range_fn (fun ω ↦ Xcnt ω k j) (hX k j)
        (fun l ω ↦ (Sj ω j (k, l) : ℝ≥0∞)) fun l ↦
        measurable_coe_nnreal_ennreal.comp (hS j k l))
      (fun k ω ↦ Y ω k) hY
  exact ((hμ j).add hm1).add hm2

/-- Measurability of `coupledGroupCRM` under the coupled hierarchical space. -/
theorem measurable_coupledGroupCRM {X : Type*} [MeasurableSpace X] {J : ℕ} {M : Fin J → ℕ} :
    Measurable fun q : (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) ×
      ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))) ↦
      coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
        q.2.1 q.2.2.1 q.2.2.2 := by
  let Ω := (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) ×
    ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0)))
  have hξ : Measurable fun q : Ω ↦ q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hY (k : ℕ) : Measurable fun q : Ω ↦ q.1.2.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_fst)))
  have hX (k : ℕ) (j : Fin J) : Measurable fun q : Ω ↦ (q.1.2.2.2.1 k).1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst))))))
  have hμ (j : Fin J) : Measurable fun q : Ω ↦ q.2.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hs (j : Fin J) (k : ℕ) : Measurable fun q : Ω ↦ q.2.2.1 j k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hS (j : Fin J) (k l : ℕ) : Measurable fun q : Ω ↦ q.2.2.2 j (k, l) :=
    (measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact measurable_coupledGroupCRM_of_args hξ hY hX hμ hs hS

/-- Measurability of the projection from `coupledHierarchicalLaw` to `(B₀, (μ, Z))`. -/
theorem measurable_coupledFull_map {X : Type*} [MeasurableSpace X] {J : ℕ} {M : Fin J → ℕ} :
    Measurable fun q : (Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
        (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) ×
      ((Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))) ↦
      (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
        (coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
          q.2.1 q.2.2.1 q.2.2.2,
         coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2)) := by
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  let Ω₁ := ℕ × Ω₂
  have hmY (k : ℕ) : Measurable fun w : Ω₂ ↦ w.1 k := (measurable_pi_apply k).comp measurable_fst
  have hmL (k : ℕ) : Measurable fun w : Ω₂ ↦ ((w.2.1 k).2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_snd.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmX (k : ℕ) (j : Fin J) : Measurable fun w : Ω₂ ↦ (w.2.1 k).1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  have hmA (j : Fin J) (k l : ℕ) (i : Fin (M j)) :
      Measurable fun w : Ω₂ ↦ (w.2.2 j (k, l) i : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_snd))))
  let sumB (r : ℕ) (w : Ω₂) : Measure X :=
    ∑ k ∈ Finset.range r, ((w.2.1 k).2 : ℝ≥0∞) • Measure.dirac (w.1 k)
  have hm_sumB (r : ℕ) : Measurable (sumB r) :=
    Finset.measurable_sum (Finset.range r) fun k _ ↦ measurable_smul_dirac (hmL k) (hmY k)
  have hm_base_tail : Measurable fun p : Ω₁ ↦ sumB p.1 p.2 :=
    measurable_from_prod_countable_right hm_sumB
  have hm_base : Measurable fun w : Measure X × Ω₁ ↦
      coupledBaseCRM w.1 w.2.1 w.2.2.1 (fun k ↦ (w.2.2.2.1 k).2) := by
    simp_rw [coupledBaseCRM_def]
    exact measurable_fst.add (hm_base_tail.comp measurable_snd)
  let sumI (j : Fin J) (i : Fin (M j)) (r : ℕ) (w : Ω₂) : Measure X :=
    ∑ k ∈ Finset.range r,
      (∑ l ∈ Finset.range ((w.2.1 k).1 j), (w.2.2 j (k, l) i : ℝ≥0∞)) • Measure.dirac (w.1 k)
  have hm_sumI (j : Fin J) (i : Fin (M j)) (r : ℕ) : Measurable (sumI j i r) :=
    Finset.measurable_sum (Finset.range r) fun k _ ↦
      measurable_smul_dirac (measurable_sum_range_fn _ (hmX k j)
        (fun l w ↦ (w.2.2 j (k, l) i : ℝ≥0∞)) fun l ↦ hmA j k l i) (hmY k)
  have hm_ibp : Measurable fun p : Ω₁ ↦
      coupledIBP p.1 p.2.1 (fun k ↦ (p.2.2.1 k).1) p.2.2.2 := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
    simp_rw [coupledIBP_def]
    exact measurable_from_prod_countable_right (hm_sumI j i)
  exact (hm_base.comp measurable_fst).prodMk
    (measurable_coupledGroupCRM.prodMk ((hm_ibp.comp measurable_snd).comp measurable_fst))

private lemma lintegral_activeBase_one_sub_expNeg_full {X : Type*} {J : ℕ}
    {M : Fin J → ℕ} (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0)
    [∀ j, SigmaFinite (ν j)] (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)]
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞)
    (f₀ : X → ℝ≥0∞) (g : Fin J → X → ℝ≥0∞) (f : ∀ j : Fin J, Fin (M j) → X → ℝ≥0∞) (y : X) :
    let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
    let κ : ℝ≥0 := ∑ j, ψ j
    let φ : Fin J → X → ℝ≥0∞ := fun j y ↦
      ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞))
        ∂postThinnedLevyMeasure (ν j) (G j) (M j)
    let u : Fin J → X → ℝ≥0∞ := fun j y ↦
      ∫⁻ p : (Fin (M j) → ℝ≥0) × ℝ≥0,
        (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y + ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
        ∂((ibpRate (ν j) (G j) (M j))⁻¹ • activeMarkJumpJoint (ν j) (G j) (M j))
    let V : X → ℝ≥0∞ := fun y ↦ ∫⁻ p : (Fin J → ℕ) × ℝ≥0,
      (ENNReal.expNeg ((p.2 : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞) *
        (∏ j : Fin J, (u j y) ^ (p.1 j))
        ∂((mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ)
    ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞)) ∂τ₀ +
      mtpTotalRate τ₀ κ * (1 - V y) =
      ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y +
        ∑ j : Fin J, ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞) *
          ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f j i y) : ℝ≥0∞) ∂G j s) ∂ν j)) : ℝ≥0∞))
        ∂τ₀ := by
  intro ψ κ φ u V
  let J_law := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  have hu_le (j : Fin J) : u j y ≤ 1 := by
    let _ : IsProbabilityMeasure
        ((ibpRate (ν j) (G j) (M j))⁻¹ • activeMarkJumpJoint (ν j) (G j) (M j)) :=
      ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ,
        ENNReal.inv_mul_cancel (hψ j).1 (hψ j).2.ne]⟩
    exact (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
      (by rw [lintegral_one, measure_univ])
  have hV_le : V y ≤ 1 := by
    have huniv : J_law Set.univ = 1 := measure_univ
    calc V y ≤ ∫⁻ _ : (Fin J → ℕ) × ℝ≥0, 1 ∂J_law :=
          lintegral_mono fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))
      _ = 1 := by simp [huniv]
  let qf (lam : ℝ≥0) (n : Fin J → ℕ) : ℝ≥0∞ :=
    1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞) *
      ∏ j : Fin J, (u j y) ^ (n j)
  have hqf_m : Measurable (Function.uncurry qf) :=
    measurable_const.sub
      (((measurable_expNeg_mul_nnreal (f₀ y + ∑ j, φ j y)).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          Measurable.pow measurable_const ((measurable_pi_apply j).comp measurable_snd)))
  have hslice0 (lam : ℝ≥0) :
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
          (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞)) =
        ∫⁻ n in ({0} : Set (Fin J → ℕ)), qf lam n ∂piPoissonKernel ψ lam := by
    rw [← lintegral_indicator .of_discrete, show ({0} : Set (Fin J → ℕ)).indicator (qf lam) =
      ({0} : Set (Fin J → ℕ)).indicator (fun _ ↦ qf lam 0) by
      ext n; by_cases hn : n = 0 <;> simp [hn],
      lintegral_indicator_const .of_discrete, piPoissonKernel_singleton_zero_hp]
    dsimp [qf, κ]; simp [mul_comm]
  have hV_diff : mtpTotalRate τ₀ κ * (1 - V y) =
      ∫⁻ lam, ∫⁻ n in ({0} : Set (Fin J → ℕ))ᶜ, qf lam n ∂piPoissonKernel ψ lam ∂τ₀ := by
    have h1 : 1 - V y = ∫⁻ p, qf p.2 p.1 ∂J_law := by
      rw [← show ∫⁻ p, qf p.2 p.1 ∂J_law = 1 - V y by
        rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hV_le)
          (ae_of_all _ fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))),
          lintegral_const, measure_univ, mul_one]]
    rw [h1, show J_law = (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ from rfl,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hmtp0 hmtptop.ne, one_mul, activeBaseClusterJoint_def,
      show (fun p : (Fin J → ℕ) × ℝ≥0 ↦ qf p.2 p.1) = Function.uncurry qf ∘ Prod.swap from rfl,
      lintegral_map (hqf_m.comp measurable_swap) measurable_swap,
      show (fun a : ℝ≥0 × (Fin J → ℕ) ↦ (Function.uncurry qf ∘ Prod.swap) a.swap) =
        Function.uncurry qf from rfl,
      ← lintegral_indicator (MeasurableSet.univ.prod .of_discrete),
      Measure.lintegral_compProd (hqf_m.indicator (MeasurableSet.univ.prod .of_discrete))]
    refine lintegral_congr fun lam ↦ ?_; rw [← lintegral_indicator .of_discrete]
    refine lintegral_congr fun n ↦ ?_
    have hpos_iff : (0 < ∑ j, n j) ↔ n ≠ 0 := by
      simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
        forall_true_left, funext_iff, Pi.zero_apply, not_forall]
    by_cases hn : n = 0 <;> simp [hn, hpos_iff, Function.uncurry]
  have hm_0 : Measurable fun lam : ℝ≥0 ↦
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞)) := by fun_prop
  rw [hV_diff]; simp_rw [hslice0]; rw [← lintegral_add_left (by simp_rw [← hslice0]; exact hm_0)]
  refine lintegral_congr fun lam ↦ ?_
  rw [lintegral_add_compl (qf lam) .of_discrete]
  have hprod_le (n : Fin J → ℕ) :
      (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + ∑ j, φ j y)) : ℝ≥0∞) *
        ∏ j : Fin J, (u j y) ^ (n j) ≤ 1 :=
    mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j))
  rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hprod_le).trans (by rw [lintegral_one, measure_univ])))
      (ae_of_all _ hprod_le),
    lintegral_const, measure_univ, mul_one, lintegral_const_mul _ .of_discrete,
    piPoissonKernel_apply,
    lintegral_pi_prod_of_isProbabilityMeasure (fun j ↦ poissonMeasure (ψ j * lam))
      (g := fun j m ↦ (u j y) ^ m) fun _ ↦ .of_discrete]
  simp_rw [lintegral_pow_poissonMeasure _ (hu_le _), ← ENNReal.ofNNReal_finsetProd,
    ← ENNReal.expNeg_sum, ENNReal.coe_mul, mul_comm _ (lam : ℝ≥0∞), mul_assoc (lam : ℝ≥0∞),
    ← Finset.mul_sum]
  have hterm (j : Fin J) : (ψ j : ℝ≥0∞) * (1 - u j y) =
      ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y + ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞))
        ∂activeMarkJumpJoint (ν j) (G j) (M j) := by
    let μj := (ibpRate (ν j) (G j) (M j))⁻¹ • activeMarkJumpJoint (ν j) (G j) (M j)
    let _ : IsProbabilityMeasure μj :=
      ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ,
        ENNReal.inv_mul_cancel (hψ j).1 (hψ j).2.ne]⟩
    have hm_aj : Measurable fun p : (Fin (M j) → ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y + ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞) := by
      fun_prop
    have hle_aj (p : (Fin (M j) → ℝ≥0) × ℝ≥0) :
        (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y + ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞) ≤ 1 :=
      ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    have h1sub : 1 - u j y = ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y +
        ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞)) ∂μj := by
      dsimp only [u, μj]
      rw [lintegral_sub hm_aj (ne_top_of_le_ne_top ENNReal.one_ne_top (hu_le j))
        (ae_of_all _ hle_aj), lintegral_const, measure_univ, mul_one]
    rw [h1sub]; dsimp only [μj, ψ]
    rw [ENNReal.coe_toNNReal (hψ j).2.ne, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hψ j).1 (hψ j).2.ne, one_mul]
  rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← mul_add]
  simp_rw [hterm]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (fun z ↦ 1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * (f₀ y + z)) : ℝ≥0∞))
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact lintegral_activeMarkJumpJoint_add_postThinned_hp (ν j) (G j) (g j y) (fun i ↦ f j i y)

/-- **Full coupled hierarchical Bayes representation** (Proposition 3.4): pushing
`coupledHierarchicalLaw` forward to `(B₀, (μ, Z))` via
`(coupledBaseCRM, (coupledGroupCRM, coupledIBP))` recovers `hibpFullJointLaw G₀ τ₀ ν G M`. -/
theorem hibpFullJointLaw_eq_coupled_hierarchical {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (hψ : ∀ j, ibpRate (ν j) (G j) (M j) ≠ 0 ∧ ibpRate (ν j) (G j) (M j) < ∞)
    (hmtp0 : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) ≠ 0)
    (hmtptop : mtpTotalRate τ₀ (∑ j, (ibpRate (ν j) (G j) (M j)).toNNReal) < ∞) :
    (coupledHierarchicalLaw G₀ τ₀ ν G M).map (fun q ↦
        (coupledBaseCRM q.1.1 q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).2),
          (coupledGroupCRM q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1)
            q.2.1 q.2.2.1 q.2.2.2,
           coupledIBP q.1.2.1 q.1.2.2.1 (fun k ↦ (q.1.2.2.2.1 k).1) q.1.2.2.2.2))) =
      hibpFullJointLaw G₀ τ₀ ν G M := by
  let ψ : Fin J → ℝ≥0 := fun j ↦ (ibpRate (ν j) (G j) (M j)).toNNReal
  let κ : ℝ≥0 := ∑ j, ψ j
  let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
  let rate : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ₀ κ).toNNReal
  let J_law : Measure ((Fin J → ℕ) × ℝ≥0) := (mtpTotalRate τ₀ κ)⁻¹ • activeBaseClusterJoint τ₀ ψ
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  let _ : IsProbabilityMeasure J_law :=
    isProbabilityMeasure_smul_activeBaseClusterJoint τ₀ ψ hmtp0 hmtptop
  let _ (j : Fin J) : IsProbabilityMeasure
      ((ibpRate (ν j) (G j) (M j))⁻¹ • activeMarkJumpJoint (ν j) (G j) (M j)) :=
    ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ,
      ENNReal.inv_mul_cancel (hψ j).1 (hψ j).2.ne]⟩
  let _ (j : Fin J) : IsProbabilityMeasure (jointTruncMarkMeasure (ν j) (G j) (M j)) :=
    isProbabilityMeasure_jointTruncMarkMeasure (hψ j).1 (hψ j).2
  let _ : IsProbabilityMeasure (coupledMarkArrayLaw ν G M) := by
    rw [coupledMarkArrayLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledSubclusterLaw G₀ τ₀ ν G M) := by
    rw [coupledSubclusterLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (coupledHierarchicalLaw G₀ τ₀ ν G M) := by
    rw [coupledHierarchicalLaw_def]; infer_instance
  have hm_pair := measurable_coupledFull_map (X := X) (J := J) (M := M)
  let _ : IsProbabilityMeasure ((coupledHierarchicalLaw G₀ τ₀ ν G M).map _) :=
    (Measure.isProbabilityMeasure_map_iff hm_pair.aemeasurable).mpr inferInstance
  refine measure_hibpFull_eq_of_joint_laplaceFunctional_eq fun f₀ g f hf₀ hg hf ↦ ?_
  have hm_lap : Measurable fun q : Measure X ×
      ((Fin J → Measure X) × (∀ j : Fin J, Fin (M j) → Measure X)) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂q.1 + ∑ j, ∫⁻ x, g j x ∂q.2.1 j +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂q.2.2 j i) : ℝ≥0∞) := by fun_prop
  have hcp := Measure.lintegral_compProd (μ := coupledSubclusterLaw G₀ τ₀ ν G M)
    (κ := groupCRMDecompositionKernel ν G M) (hm_lap.comp hm_pair)
  dsimp only [Function.comp_apply] at hcp
  rw [lintegral_map hm_lap hm_pair, laplaceFunctional_hibpFullJointLaw G₀ τ₀ hτ₀ ν G hf₀ hg hf,
    coupledHierarchicalLaw_def, hcp]
  let φ (j : Fin J) (y : X) : ℝ≥0∞ :=
    ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * g j y) : ℝ≥0∞))
      ∂postThinnedLevyMeasure (ν j) (G j) (M j)
  have hφ_m (j : Fin J) : Measurable (φ j) :=
    (measurable_one_sub_expNeg_mul (hg j)).lintegral_prod_right'
  let u_full (j : Fin J) (y : X) : ℝ≥0∞ :=
    ∫⁻ p : (Fin (M j) → ℝ≥0) × ℝ≥0,
      (ENNReal.expNeg ((p.2 : ℝ≥0∞) * g j y + ∑ i, (p.1 i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
      ∂((ibpRate (ν j) (G j) (M j))⁻¹ • activeMarkJumpJoint (ν j) (G j) (M j))
  have hu_le (j : Fin J) (y : X) : u_full j y ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans
      (by rw [lintegral_one, measure_univ])
  let h0 : X → ℝ≥0∞ := fun y ↦ f₀ y + ∑ j, φ j y
  have hh0 : Measurable h0 := hf₀.add (Finset.measurable_sum Finset.univ fun j _ ↦ hφ_m j)
  let w_full (j : Fin J) (y : X) (a : Fin (M j) → ℝ≥0) : ℝ≥0∞ :=
    ∫⁻ s : ℝ≥0, (ENNReal.expNeg ((s : ℝ≥0∞) * g j y + ∑ i, (a i : ℝ≥0∞) * f j i y) : ℝ≥0∞)
      ∂groupJumpPosteriorKernel (ν j) (G j) (M j) a
  have hw_m (j : Fin J) : Measurable (fun p : X × (Fin (M j) → ℝ≥0) ↦ w_full j p.1 p.2) := by
    have hm_in : Measurable fun r : (X × (Fin (M j) → ℝ≥0)) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * g j r.1.1 +
          ∑ i, (r.1.2 i : ℝ≥0∞) * f j i r.1.1) : ℝ≥0∞) := by fun_prop
    exact hm_in.lintegral_kernel_prod_right'
      (κ := (groupJumpPosteriorKernel (ν j) (G j) (M j)).comap Prod.snd measurable_snd)
  have hinner_prod (ω : Measure X × (ℕ × ((ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) ×
      (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))))) :
      (∫⁻ η, (ENNReal.expNeg (∫⁻ x, f₀ x ∂coupledBaseCRM ω.1 ω.2.1 ω.2.2.1
          (fun k ↦ (ω.2.2.2.1 k).2) +
        ∑ j, ∫⁻ x, g j x ∂coupledGroupCRM ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1)
          η.1 η.2.1 η.2.2 j +
        ∑ j, ∑ i, ∫⁻ x, f j i x ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1)
          ω.2.2.2.2 j i) : ℝ≥0∞) ∂groupCRMDecompositionKernel ν G M ω) =
      ((ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) *
          ∏ j : Fin J, (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).laplaceFunctional
            id (g j)) *
        ((∏ k ∈ Finset.range ω.2.1, (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) *
            h0 (ω.2.2.1 k)) : ℝ≥0∞)) *
          ∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            w_full j (ω.2.2.1 k) (ω.2.2.2.2 j (k, l))) := by
    let Ω_tail := (Fin J → Measure X) × ((Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0))
    have hpt (η : Ω_tail) :
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂coupledBaseCRM ω.1 ω.2.1 ω.2.2.1
            (fun k ↦ (ω.2.2.2.1 k).2) +
          ∑ j, ∫⁻ x, g j x ∂coupledGroupCRM ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1)
            η.1 η.2.1 η.2.2 j +
          ∑ j, ∑ i, ∫⁻ x, f j i x ∂coupledIBP ω.2.1 ω.2.2.1 (fun k ↦ (ω.2.2.2.1 k).1)
            ω.2.2.2.2 j i) : ℝ≥0∞) =
        ((ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) *
          ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k)) : ℝ≥0∞)) *
        ((∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, g j x ∂η.1 j) : ℝ≥0∞)) *
          ((∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂η.2.1 j k) *
              g j (ω.2.2.1 k)) : ℝ≥0∞)) *
           (∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            (ENNReal.expNeg ((η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
              ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)))) := by
      rw [coupledBaseCRM_def, lintegral_add_measure, lintegral_finset_sum_measure]
      simp_rw [coupledGroupCRM_def, coupledIBP_def, lintegral_add_measure,
        lintegral_finset_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hf₀,
        lintegral_dirac' _ (hg _), lintegral_dirac' _ (hf _ _), smul_eq_mul, Finset.sum_mul]
      have hreorg : ∫⁻ x, f₀ x ∂ω.1 + ∑ k ∈ Finset.range ω.2.1,
            ((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k) +
          ∑ j : Fin J, (∫⁻ x, g j x ∂η.1 j +
            ∑ k ∈ Finset.range ω.2.1, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂η.2.1 j k) * g j (ω.2.2.1 k) +
            ∑ k ∈ Finset.range ω.2.1, ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              (η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k)) +
          ∑ j : Fin J, ∑ i : Fin (M j), ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k) =
        (∫⁻ x, f₀ x ∂ω.1 + ∑ k ∈ Finset.range ω.2.1,
            ((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k)) +
          ((∑ j : Fin J, ∫⁻ x, g j x ∂η.1 j) +
            ((∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
                (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂η.2.1 j k) * g j (ω.2.2.1 k)) +
              (∑ k ∈ Finset.range ω.2.1, ∑ j : Fin J, ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                ((η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
                  ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k))))) := by
        simp_rw [Finset.sum_add_distrib]
        have hswap1 : (∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              (η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k)) =
            ∑ k ∈ Finset.range ω.2.1, ∑ j : Fin J,
              ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                (η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) := Finset.sum_comm
        have hswap2' : (∑ j : Fin J, ∑ i : Fin (M j), ∑ k ∈ Finset.range ω.2.1,
            ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) =
            ∑ k ∈ Finset.range ω.2.1, ∑ j : Fin J,
              ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                ∑ i : Fin (M j), (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k) := by
          calc (∑ j : Fin J, ∑ i : Fin (M j), ∑ k ∈ Finset.range ω.2.1,
                ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                  (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k))
              = ∑ j : Fin J, ∑ k ∈ Finset.range ω.2.1, ∑ i : Fin (M j),
                  ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                    (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k) :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
            _ = ∑ k ∈ Finset.range ω.2.1, ∑ j : Fin J, ∑ i : Fin (M j),
                  ∑ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
                    (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        rw [hswap1, hswap2']; ring
      rw [hreorg]
      simp only [ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_sum,
        ENNReal.ofNNReal_finsetProd]
    simp_rw [hpt]
    have hm1 : Measurable fun μt : Fin J → Measure X ↦
        ∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, g j x ∂μt j) : ℝ≥0∞) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        Measure.measurable_expNeg_lintegral (measurable_pi_apply j) (hg j)
    have hm2 : Measurable fun st : Fin J → ℕ → Measure ℝ≥0 ↦
        ∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1,
          (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂st j k) * g j (ω.2.2.1 k)) : ℝ≥0∞) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        Finset.measurable_prod (Finset.range ω.2.1) fun k _ ↦
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (((Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
              ((measurable_pi_apply k).comp (measurable_pi_apply j))).mul_const _))
    have hm3 : Measurable fun St : Fin J → ℕ × ℕ → ℝ≥0 ↦
        ∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
          (ENNReal.expNeg ((St j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
            ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) :=
      Finset.measurable_prod (Finset.range ω.2.1) fun k _ ↦
        Finset.measurable_prod Finset.univ fun j _ ↦
          Finset.measurable_prod (Finset.range ((ω.2.2.2.1 k).1 j)) fun l _ ↦ by fun_prop
    have hm_tail2 : Measurable fun p : (Fin J → ℕ → Measure ℝ≥0) × (Fin J → ℕ × ℕ → ℝ≥0) ↦
        (∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1,
          (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.1 j k) * g j (ω.2.2.1 k)) : ℝ≥0∞)) *
        (∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
          (ENNReal.expNeg ((p.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
            ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)) :=
      (hm2.comp measurable_fst).mul (hm3.comp measurable_snd)
    have hm_η : Measurable fun η : Ω_tail ↦
        (∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, g j x ∂η.1 j) : ℝ≥0∞)) *
        ((∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1,
          (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂η.2.1 j k) * g j (ω.2.2.1 k)) : ℝ≥0∞)) *
         (∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
          (ENNReal.expNeg ((η.2.2 j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
            ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞))) :=
      (hm1.comp measurable_fst).mul (hm_tail2.comp measurable_snd)
    rw [groupCRMDecompositionKernel_apply, lintegral_const_mul _ hm_η,
      lintegral_prod_mul hm1.aemeasurable hm_tail2.aemeasurable,
      lintegral_prod_mul hm2.aemeasurable hm3.aemeasurable]
    have hI1 : ∫⁻ μt : Fin J → Measure X,
        (∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, g j x ∂μt j) : ℝ≥0∞))
        ∂(Measure.pi fun j : Fin J ↦ crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1) =
        ∏ j : Fin J, (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).laplaceFunctional
          id (g j) := by
      have hm_g (j : Fin J) : Measurable fun μ : Measure X ↦
          (ENNReal.expNeg (∫⁻ x, g j x ∂μ) : ℝ≥0∞) :=
        Measure.measurable_expNeg_lintegral measurable_id (hg j)
      rw [lintegral_pi_prod_of_isProbabilityMeasure _ hm_g]
      simp only [Measure.laplaceFunctional_def, id_eq]
    have hI2 : ∫⁻ st : Fin J → ℕ → Measure ℝ≥0,
        (∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1,
          (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂st j k) * g j (ω.2.2.1 k)) : ℝ≥0∞))
        ∂(Measure.pi fun j : Fin J ↦ Measure.infinitePi fun k : ℕ ↦
          scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2) =
        ∏ k ∈ Finset.range ω.2.1,
          (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * ∑ j, φ j (ω.2.2.1 k)) : ℝ≥0∞) := by
      have hm_stj (j : Fin J) : Measurable fun stj : ℕ → Measure ℝ≥0 ↦
          ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂stj k) * g j (ω.2.2.1 k)) : ℝ≥0∞) :=
        Finset.measurable_prod (Finset.range ω.2.1) fun k _ ↦
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (((Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
              (measurable_pi_apply k)).mul_const _))
      rw [lintegral_pi_prod_of_isProbabilityMeasure _ hm_stj]
      have hj_eq (j : Fin J) : ∫⁻ stj : ℕ → Measure ℝ≥0,
          (∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂stj k) * g j (ω.2.2.1 k)) : ℝ≥0∞))
          ∂Measure.infinitePi (fun k : ℕ ↦
            scaledPoissonLawKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) (ω.2.2.2.1 k).2) =
          ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * φ j (ω.2.2.1 k)) : ℝ≥0∞) := by
        have hm_st_k (k : ℕ) : Measurable fun μ : Measure ℝ≥0 ↦
            (ENNReal.expNeg ((∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂μ) * g j (ω.2.2.1 k)) : ℝ≥0∞) :=
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            ((Measure.measurable_lintegral measurable_coe_nnreal_ennreal).mul_const _))
        rw [lintegral_finset_prod_infinitePi _ (Finset.range ω.2.1) hm_st_k]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [scaledPoissonLawKernel_apply,
          ← lintegral_map (f := fun v : ℝ≥0∞ ↦ (ENNReal.expNeg (v * g j (ω.2.2.1 k)) : ℝ≥0∞))
            (by fun_prop) (Measure.measurable_lintegral measurable_coe_nnreal_ennreal),
          ← subordinatorLaw_eq_map_lintegral_poissonLaw]
        simp_rw [mul_comm _ (g j (ω.2.2.1 k))]
        rw [laplace_subordinatorLaw]
      simp_rw [hj_eq, Finset.prod_comm (s := Finset.univ) (t := Finset.range ω.2.1)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.mul_sum]
    have hI3 : ∫⁻ St : Fin J → ℕ × ℕ → ℝ≥0,
        (∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
          (ENNReal.expNeg ((St j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
            ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞))
        ∂(Measure.pi fun j : Fin J ↦ Measure.infinitePi fun kl : ℕ × ℕ ↦
          groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)) =
        ∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
          w_full j (ω.2.2.1 k) (ω.2.2.2.2 j (k, l)) := by
      have hrew (St : Fin J → ℕ × ℕ → ℝ≥0) :
          (∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            (ENNReal.expNeg ((St j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
              ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)) =
          ∏ j : Fin J, ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            (ENNReal.expNeg ((St j (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
              ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) :=
        Finset.prod_comm
      simp_rw [hrew]
      have hm_Stj (j : Fin J) : Measurable fun Stj : ℕ × ℕ → ℝ≥0 ↦
          ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            (ENNReal.expNeg ((Stj (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
              ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞) :=
        Finset.measurable_prod (Finset.range ω.2.1) fun k _ ↦
          Finset.measurable_prod (Finset.range ((ω.2.2.2.1 k).1 j)) fun l _ ↦
            measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (((measurable_coe_nnreal_ennreal.comp (measurable_pi_apply (k, l))).mul_const
                _).add measurable_const))
      rw [lintegral_pi_prod_of_isProbabilityMeasure _ hm_Stj]
      have hj_eq (j : Fin J) : ∫⁻ Stj : ℕ × ℕ → ℝ≥0,
          (∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            (ENNReal.expNeg ((Stj (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
              ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞))
          ∂Measure.infinitePi (fun kl : ℕ × ℕ ↦
            groupJumpPosteriorKernel (ν j) (G j) (M j) (ω.2.2.2.2 j kl)) =
          ∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
            w_full j (ω.2.2.1 k) (ω.2.2.2.2 j (k, l)) := by
        let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        let Sj : Finset (ℕ × ℕ) :=
          (Finset.range ω.2.1).biUnion fun k ↦
            (Finset.range ((ω.2.2.2.1 k).1 j)).map (emb k)
        have hdisj : ∀ k₁ ∈ Finset.range ω.2.1, ∀ k₂ ∈ Finset.range ω.2.1, k₁ ≠ k₂ →
            Disjoint ((Finset.range ((ω.2.2.2.1 k₁).1 j)).map (emb k₁))
              ((Finset.range ((ω.2.2.2.1 k₂).1 j)).map (emb k₂)) := by
          intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
          rcases Finset.mem_map.mp hp₁ with ⟨l₁, _, rfl⟩
          rcases Finset.mem_map.mp hp₂ with ⟨l₂, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
        have hprod_S (Stj : ℕ × ℕ → ℝ≥0) :
            (∏ k ∈ Finset.range ω.2.1, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              (ENNReal.expNeg ((Stj (k, l) : ℝ≥0∞) * g j (ω.2.2.1 k) +
                ∑ i, (ω.2.2.2.2 j (k, l) i : ℝ≥0∞) * f j i (ω.2.2.1 k)) : ℝ≥0∞)) =
              ∏ p ∈ Sj, (ENNReal.expNeg ((Stj p : ℝ≥0∞) * g j (ω.2.2.1 p.1) +
                ∑ i, (ω.2.2.2.2 j p i : ℝ≥0∞) * f j i (ω.2.2.1 p.1)) : ℝ≥0∞) := by
          dsimp [Sj]; rw [Finset.prod_biUnion hdisj]
          refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]; rfl
        simp_rw [hprod_S]
        have hm_p (p : ℕ × ℕ) : Measurable fun x : ℝ≥0 ↦
            (ENNReal.expNeg ((x : ℝ≥0∞) * g j (ω.2.2.1 p.1) +
              ∑ i, (ω.2.2.2.2 j p i : ℝ≥0∞) * f j i (ω.2.2.1 p.1)) : ℝ≥0∞) :=
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (((measurable_coe_nnreal_ennreal.comp measurable_id).mul_const _).add
              measurable_const))
        rw [lintegral_finset_prod_infinitePi _ Sj hm_p]
        dsimp [Sj]; rw [Finset.prod_biUnion hdisj]
        refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]; rfl
      simp_rw [hj_eq]; exact Finset.prod_comm
    rw [hI1, hI2, hI3]
    calc ((ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) *
          ∏ k ∈ Finset.range ω.2.1,
            (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k)) : ℝ≥0∞)) *
        ((∏ j : Fin J, (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).laplaceFunctional
            id (g j)) *
          ((∏ k ∈ Finset.range ω.2.1,
              (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * ∑ j, φ j (ω.2.2.1 k)) : ℝ≥0∞)) *
            ∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              w_full j (ω.2.2.1 k) (ω.2.2.2.2 j (k, l))))
        = ((ENNReal.expNeg (∫⁻ x, f₀ x ∂ω.1) : ℝ≥0∞) *
            ∏ j : Fin J,
              (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) ω.1).laplaceFunctional
                id (g j)) *
          ((∏ k ∈ Finset.range ω.2.1,
              ((ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * f₀ (ω.2.2.1 k)) : ℝ≥0∞) *
               (ENNReal.expNeg (((ω.2.2.2.1 k).2 : ℝ≥0∞) * ∑ j, φ j (ω.2.2.1 k)) : ℝ≥0∞))) *
            ∏ k ∈ Finset.range ω.2.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((ω.2.2.2.1 k).1 j),
              w_full j (ω.2.2.1 k) (ω.2.2.2.2 j (k, l))) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
          congr 2; refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← mul_add]
  simp_rw [hinner_prod]
  let Ω₂ := (ℕ → X) × ((ℕ → (Fin J → ℕ) × ℝ≥0) × (∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0))
  let F_act : ℕ × Ω₂ → ℝ≥0∞ := fun p ↦
    (∏ k ∈ Finset.range p.1, (ENNReal.expNeg (((p.2.2.1 k).2 : ℝ≥0∞) * h0 (p.2.1 k)) : ℝ≥0∞)) *
      ∏ k ∈ Finset.range p.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((p.2.2.1 k).1 j),
        w_full j (p.2.1 k) (p.2.2.2 j (k, l))
  have hm_B : Measurable fun B_tilde : Measure X ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂B_tilde) : ℝ≥0∞) *
        ∏ j : Fin J,
          (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).laplaceFunctional
            id (g j) := by
    simp_rw [Measure.laplaceFunctional_def, id_eq]
    refine (Measure.measurable_expNeg_lintegral measurable_id hf₀).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ ?_)
    exact ((Measure.measurable_lintegral (Measure.measurable_expNeg_lintegral measurable_id
      (hg j))).comp (crmKernel _).measurable)
  have hm_Fact : Measurable F_act := by
    have hm_F1 (k : ℕ) : Measurable fun y : Ω₂ ↦
        (ENNReal.expNeg (((y.2.1 k).2 : ℝ≥0∞) * h0 (y.1 k)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp (measurable_snd.comp
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))).mul
          (hh0.comp ((measurable_pi_apply k).comp measurable_fst))))
    have hm_Fact1 : Measurable fun p : ℕ × Ω₂ ↦
        ∏ k ∈ Finset.range p.1,
          (ENNReal.expNeg (((p.2.2.1 k).2 : ℝ≥0∞) * h0 (p.2.1 k)) : ℝ≥0∞) :=
      measurable_from_prod_countable_right fun r ↦
        Finset.measurable_prod (Finset.range r) fun k _ ↦ hm_F1 k
    have hm_lprod (j : Fin J) (k : ℕ) : Measurable fun y : Ω₂ ↦
        ∏ l ∈ Finset.range ((y.2.1 k).1 j), w_full j (y.1 k) (y.2.2 j (k, l)) := by
      have hm_arg (l : ℕ) : Measurable fun y : Ω₂ ↦ (y.1 k, y.2.2 j (k, l)) :=
        ((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply (k, l)).comp ((measurable_pi_apply j).comp
            (measurable_snd.comp measurable_snd)))
      exact measurable_prod_range_fn (fun y : Ω₂ ↦ (y.2.1 k).1 j) (by fun_prop)
        (fun l (y : Ω₂) ↦ w_full j (y.1 k) (y.2.2 j (k, l)))
        fun l ↦ (hw_m j).comp (hm_arg l)
    have hm_Fact2 : Measurable fun p : ℕ × Ω₂ ↦
        ∏ k ∈ Finset.range p.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((p.2.2.1 k).1 j),
          w_full j (p.2.1 k) (p.2.2.2 j (k, l)) :=
      measurable_from_prod_countable_right
        (f := fun p : ℕ × Ω₂ ↦
          ∏ k ∈ Finset.range p.1, ∏ j : Fin J, ∏ l ∈ Finset.range ((p.2.2.1 k).1 j),
            w_full j (p.2.1 k) (p.2.2.2 j (k, l)))
        fun r ↦
        Finset.measurable_prod (Finset.range r) fun k _ ↦
          Finset.measurable_prod Finset.univ fun j _ ↦ hm_lprod j k
    exact hm_Fact1.mul hm_Fact2
  let P_act : Measure (ℕ × Ω₂) := (poissonMeasure rate).prod
    ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
      ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)))
  rw [coupledSubclusterLaw_def, lintegral_prod_mul hm_B.aemeasurable hm_Fact.aemeasurable]
  have hB_ae : (fun B_tilde : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f₀ x ∂B_tilde) : ℝ≥0∞) *
        ∏ j : Fin J,
          (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).laplaceFunctional
            id (g j)) =ᵐ[crmLaw (tiltedLevyMeasure τ₀ κ) G₀]
      fun B_tilde ↦ (ENNReal.expNeg (∫⁻ x, h0 x ∂B_tilde) : ℝ≥0∞) := by
    filter_upwards [ae_isFiniteMeasure_crmLaw (tiltedLevyMeasure τ₀ κ) G₀
      (lintegral_one_sub_expNeg_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ)] with B_tilde hBt
    let _ : IsFiniteMeasure B_tilde := hBt
    have hprod_Bt : (∏ j : Fin J,
          (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).laplaceFunctional
            id (g j)) =
        ∏ j : Fin J, (ENNReal.expNeg (∫⁻ x, φ j x ∂B_tilde) : ℝ≥0∞) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [crmKernel_apply_of_isFiniteMeasure,
          laplaceFunctional_crmLaw (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde (hg j)]
    rw [hprod_Bt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← ENNReal.coe_mul,
      ← ENNReal.expNeg_add]
    congr 2; dsimp only [h0]
    rw [lintegral_add_left hf₀, lintegral_finsetSum Finset.univ fun j _ ↦ hφ_m j]
  have hB_eq : (∫⁻ B_tilde, (ENNReal.expNeg (∫⁻ x, f₀ x ∂B_tilde) : ℝ≥0∞) *
        ∏ j : Fin J,
          (crmKernel (postThinnedLevyMeasure (ν j) (G j) (M j)) B_tilde).laplaceFunctional
            id (g j) ∂crmLaw (tiltedLevyMeasure τ₀ κ) G₀) =
      (ENNReal.expNeg (∫⁻ y, ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * h0 y) : ℝ≥0∞))
        ∂tiltedLevyMeasure τ₀ κ ∂G₀) : ℝ≥0∞) := by
    rw [lintegral_congr_ae hB_ae]
    have hL := laplaceFunctional_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ hh0
    rw [Measure.laplaceFunctional_def] at hL; simpa only [id_eq] using hL
  let V : X → ℝ≥0∞ := fun y ↦ ∫⁻ p : (Fin J → ℕ) × ℝ≥0,
    (ENNReal.expNeg ((p.2 : ℝ≥0∞) * h0 y) : ℝ≥0∞) * (∏ j : Fin J, (u_full j y) ^ (p.1 j))
    ∂J_law
  have hm_Vp : Measurable fun q : X × ((Fin J → ℕ) × ℝ≥0) ↦
      (ENNReal.expNeg ((q.2.2 : ℝ≥0∞) * h0 q.1) : ℝ≥0∞) *
        (∏ j : Fin J, (u_full j q.1) ^ (q.2.1 j)) := by
    have hu_m (j : Fin J) : Measurable (u_full j) :=
      (show Measurable fun q : X × ((Fin (M j) → ℝ≥0) × ℝ≥0) ↦
        (ENNReal.expNeg ((q.2.2 : ℝ≥0∞) * g j q.1 +
          ∑ i, (q.2.1 i : ℝ≥0∞) * f j i q.1) : ℝ≥0∞) by fun_prop).lintegral_prod_right'
    exact (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)).mul
        (hh0.comp measurable_fst)))).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ Measurable.pow ((hu_m j).comp measurable_fst)
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
  have hV_m : Measurable V := hm_Vp.lintegral_prod_right'
  have hV_le (y : X) : V y ≤ 1 :=
    (lintegral_mono fun p ↦ mul_le_one' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (Finset.prod_le_one fun j _ ↦ pow_le_one₀ bot_le (hu_le j y))).trans
      (by rw [lintegral_one, measure_univ])
  have hact : ∫⁻ q : ℕ × Ω₂, F_act q ∂P_act =
      (ENNReal.expNeg (∫⁻ y, mtpTotalRate τ₀ κ * (1 - V y) ∂G₀) : ℝ≥0∞) := by
    dsimp only [P_act]
    rw [lintegral_prod _ hm_Fact.aemeasurable]
    have hxi (r : ℕ) : ∫⁻ w : Ω₂, F_act (r, w) ∂((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          ((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M))) =
        (∫⁻ y, V y ∂G0_bar) ^ r := by
      rw [show (fun w : Ω₂ ↦ F_act (r, w)) = F_act ∘ Prod.mk r from rfl,
        lintegral_prod _ (hm_Fact.comp measurable_prodMk_left).aemeasurable]
      have hy (Y_t : ℕ → X) : ∫⁻ z, F_act (r, (Y_t, z))
            ∂((Measure.infinitePi fun _ : ℕ ↦ J_law).prod (coupledMarkArrayLaw ν G M)) =
          ∏ k ∈ Finset.range r, V (Y_t k) := by
        rw [show (fun z ↦ F_act (r, (Y_t, z))) = (F_act ∘ Prod.mk r) ∘ Prod.mk Y_t from rfl,
          lintegral_prod _ ((hm_Fact.comp measurable_prodMk_left).comp
            measurable_prodMk_left).aemeasurable]
        have hxl (XL : ℕ → (Fin J → ℕ) × ℝ≥0) :
            ∫⁻ A_hat, F_act (r, (Y_t, (XL, A_hat))) ∂coupledMarkArrayLaw ν G M =
              ∏ k ∈ Finset.range r, ((ENNReal.expNeg (((XL k).2 : ℝ≥0∞) * h0 (Y_t k)) : ℝ≥0∞) *
                ∏ j : Fin J, (u_full j (Y_t k)) ^ ((XL k).1 j)) := by
          dsimp only [F_act]
          have hm_wA : Measurable fun A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0 ↦
              ∏ k ∈ Finset.range r, ∏ j : Fin J, ∏ l ∈ Finset.range ((XL k).1 j),
                w_full j (Y_t k) (A_hat j (k, l)) :=
            Finset.measurable_prod (Finset.range r) fun k _ ↦
              Finset.measurable_prod Finset.univ fun j _ ↦
                Finset.measurable_prod (Finset.range ((XL k).1 j)) fun l _ ↦
                  (hw_m j).comp (measurable_const.prodMk ((measurable_pi_apply (k, l)).comp
                    (measurable_pi_apply j)))
          rw [lintegral_const_mul _ hm_wA]
          have hA_int : ∫⁻ A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0,
              (∏ k ∈ Finset.range r, ∏ j : Fin J, ∏ l ∈ Finset.range ((XL k).1 j),
                w_full j (Y_t k) (A_hat j (k, l))) ∂coupledMarkArrayLaw ν G M =
              ∏ k ∈ Finset.range r, ∏ j : Fin J, (u_full j (Y_t k)) ^ ((XL k).1 j) := by
            have hswap (A_hat : ∀ j : Fin J, ℕ × ℕ → Fin (M j) → ℝ≥0) :
                (∏ k ∈ Finset.range r, ∏ j : Fin J, ∏ l ∈ Finset.range ((XL k).1 j),
                  w_full j (Y_t k) (A_hat j (k, l))) =
                ∏ j : Fin J, ∏ k ∈ Finset.range r, ∏ l ∈ Finset.range ((XL k).1 j),
                  w_full j (Y_t k) (A_hat j (k, l)) := Finset.prod_comm
            simp_rw [hswap]
            have hm_Aj (j : Fin J) : Measurable fun Aj : ℕ × ℕ → Fin (M j) → ℝ≥0 ↦
                ∏ k ∈ Finset.range r, ∏ l ∈ Finset.range ((XL k).1 j),
                  w_full j (Y_t k) (Aj (k, l)) :=
              Finset.measurable_prod (Finset.range r) fun k _ ↦
                Finset.measurable_prod (Finset.range ((XL k).1 j)) fun l _ ↦
                  (hw_m j).comp (measurable_const.prodMk (measurable_pi_apply (k, l)))
            rw [coupledMarkArrayLaw_def, lintegral_pi_prod_of_isProbabilityMeasure _ hm_Aj]
            have hj_eq (j : Fin J) :
                ∫⁻ A_j : ℕ × ℕ → Fin (M j) → ℝ≥0,
                  (∏ k ∈ Finset.range r, ∏ l ∈ Finset.range ((XL k).1 j),
                    w_full j (Y_t k) (A_j (k, l)))
                  ∂Measure.infinitePi (fun _ : ℕ × ℕ ↦ jointTruncMarkMeasure (ν j) (G j) (M j)) =
                ∏ k ∈ Finset.range r, (u_full j (Y_t k)) ^ ((XL k).1 j) := by
              let emb (k : ℕ) : ℕ ↪ ℕ × ℕ := ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
              let Sj : Finset (ℕ × ℕ) :=
                (Finset.range r).biUnion fun k ↦ (Finset.range ((XL k).1 j)).map (emb k)
              have hdisj : ∀ k₁ ∈ Finset.range r, ∀ k₂ ∈ Finset.range r, k₁ ≠ k₂ →
                  Disjoint ((Finset.range ((XL k₁).1 j)).map (emb k₁))
                    ((Finset.range ((XL k₂).1 j)).map (emb k₂)) := by
                intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
                rcases Finset.mem_map.mp hp₁ with ⟨l₁, _, rfl⟩
                rcases Finset.mem_map.mp hp₂ with ⟨l₂, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
              have hS_prod (A_j : ℕ × ℕ → Fin (M j) → ℝ≥0) :
                  (∏ k ∈ Finset.range r, ∏ l ∈ Finset.range ((XL k).1 j),
                    w_full j (Y_t k) (A_j (k, l))) =
                    ∏ p ∈ Sj, w_full j (Y_t p.1) (A_j p) := by
                dsimp [Sj]; rw [Finset.prod_biUnion hdisj]
                refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]; rfl
              simp_rw [hS_prod]
              have hm_wp (p : ℕ × ℕ) : Measurable fun a : Fin (M j) → ℝ≥0 ↦
                  w_full j (Y_t p.1) a :=
                (hw_m j).comp (measurable_const.prodMk measurable_id)
              rw [lintegral_finset_prod_infinitePi _ Sj hm_wp]
              dsimp [Sj]; rw [Finset.prod_biUnion hdisj]
              refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_map]
              have hcell : ∀ l ∈ Finset.range ((XL k).1 j),
                  ∫⁻ a, w_full j (Y_t (emb k l).1) a ∂jointTruncMarkMeasure (ν j) (G j) (M j) =
                  u_full j (Y_t k) := fun l _ ↦ by
                dsimp only [w_full, u_full, emb, Function.Embedding.coeFn_mk]
                rw [← compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel (ν j) (G j)
                  (hψ j).2, Measure.lintegral_compProd (by fun_prop)]
                rfl
              rw [Finset.prod_congr rfl hcell, Finset.prod_const, Finset.card_range]
            simp_rw [hj_eq]; exact Finset.prod_comm
          rw [hA_int, Finset.prod_mul_distrib]
        refine Eq.trans (lintegral_congr fun XL ↦ hxl XL) ?_
        exact lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ J_law) (Finset.range r) fun k ↦
          hm_Vp.comp (measurable_prodMk_left (x := Y_t k))
      refine Eq.trans (lintegral_congr fun Y_t ↦ hy Y_t) ?_
      rw [lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ G0_bar) (Finset.range r)
        fun _ ↦ hV_m, Finset.prod_const, Finset.card_range]
    refine Eq.trans (lintegral_congr fun r ↦ hxi r) ?_
    have hVbar_le : ∫⁻ y, V y ∂G0_bar ≤ 1 :=
      (lintegral_mono hV_le).trans (by rw [lintegral_one, measure_univ])
    rw [lintegral_pow_poissonMeasure rate hVbar_le]; congr 2
    have h1sub : 1 - ∫⁻ y, V y ∂G0_bar = (G₀ Set.univ)⁻¹ * ∫⁻ y, (1 - V y) ∂G₀ := by
      have h1eq : ∫⁻ y, (1 - V y) ∂G0_bar = 1 - ∫⁻ y, V y ∂G0_bar := by
        rw [lintegral_sub hV_m (ne_top_of_le_ne_top ENNReal.one_ne_top hVbar_le)
            (ae_of_all _ hV_le), lintegral_one (μ := G0_bar), measure_univ]
      rw [← h1eq, lintegral_smul_measure, smul_eq_mul]
    rw [show (rate : ℝ≥0∞) = G₀ Set.univ * mtpTotalRate τ₀ κ from
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top (measure_ne_top G₀ _) hmtptop.ne),
      h1sub, mul_comm (G₀ Set.univ), mul_assoc, ← mul_assoc (G₀ Set.univ),
      ENNReal.mul_inv_cancel hG₀ (measure_ne_top G₀ _), one_mul]
    exact (lintegral_const_mul _ (measurable_const.sub hV_m)).symm
  rw [hB_eq, hact, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]; congr 2
  have hwt (y : X) : ∫⁻ lam, (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * h0 y) : ℝ≥0∞))
        ∂(τ₀.withDensity fun s : ℝ≥0 ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) =
      ∫⁻ lam, (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * h0 y) : ℝ≥0∞)) ∂τ₀ :=
    lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun s : ℝ≥0 ↦
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)).aemeasurable
      (by fun_prop : Measurable fun s : ℝ≥0 ↦
        1 - (ENNReal.expNeg ((s : ℝ≥0∞) * h0 y) : ℝ≥0∞)).aemeasurable
  have hm_wt : Measurable fun y : X ↦ ∫⁻ lam,
      (ENNReal.expNeg ((κ : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) *
        (1 - (ENNReal.expNeg ((lam : ℝ≥0∞) * h0 y) : ℝ≥0∞)) ∂τ₀ :=
    ((measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_coe_nnreal_ennreal.comp measurable_snd)))).mul
      (measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
          (hh0.comp measurable_fst)))))).lintegral_prod_right'
  rw [tiltedLevyMeasure_def]; simp_rw [hwt]; rw [← lintegral_add_left hm_wt]
  exact lintegral_congr fun y ↦
    lintegral_activeBase_one_sub_expNeg_full τ₀ ν G hψ hmtp0 hmtptop f₀ g f y

end Papers.arxiv_2103_11407
