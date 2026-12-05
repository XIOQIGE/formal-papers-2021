module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.BasePosterior

import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Single-Group Coupled Posterior and CRM Subordinator Decompositions

Formalizes the single-group coupled CRM+IBP Bayes theorem (James 2017, Theorem 3.1) and CRM
base additivity and finite fixed-atom subordinator decompositions under standard Lean axioms.

## Main declarations

- Single-group James (2017) Theorem 3.1: `laplaceFunctional_crmIBPJointLaw`,
  `measure_prod_crm_ibp_eq_of_joint_laplaceFunctional_eq`, `coupledSingleGroupLaw`,
  `crmIBPJointLaw_eq_coupled_posterior`, `posteriorSingleGroupCRMLaw`,
  `posteriorSingleGroupCRMKernel`, `coupledSingleGroupLaw_slice_eq_compProd`.
- CRM additivity and subordinator decompositions: `crmLaw_add_base`, `crmKernel_add_base`,
  `crmKernel_finset_dirac`, `crmKernel_add_finset_dirac_ennreal`,
  `crmKernel_add_finset_dirac`, `crmKernel_add_finset_dirac_eq_map_poissonLaw`.

## Source correspondence

Formalizes the James (2017, Theorem 3.1) single-group CRM+IBP coupled Bayes disintegration and
the CRM additivity / finite fixed-atom subordinator identities used in Section 3.4 Proposition 3.4
(``) of `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`) under standard
Lean axioms.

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

private lemma lintegral_finset_prod_infinitePi {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma laplace_poisson_prod_infinitePi_prod {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] (r : ℝ≥0) (μX : Measure X) [IsProbabilityMeasure μX]
    (μA : Measure α) [IsProbabilityMeasure μA] {g : X × α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : ℕ × ((ℕ → X) × (ℕ → α)),
        (ENNReal.expNeg (∑ k ∈ Finset.range q.1, g (q.2.1 k, q.2.2 k)) : ℝ≥0∞)
        ∂((poissonMeasure r).prod
          ((Measure.infinitePi fun _ : ℕ ↦ μX).prod (Measure.infinitePi fun _ : ℕ ↦ μA))) =
      (ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ x, ∫⁻ a, (1 - (ENNReal.expNeg (g (x, a)) : ℝ≥0∞)) ∂μA ∂μX) : ℝ≥0∞) := by
  let H : X × α → ℝ≥0∞ := fun p ↦ ENNReal.expNeg (g p)
  have hH : Measurable H := by fun_prop
  have hle (p : X × α) : H p ≤ 1 := ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hmInt : Measurable fun q : ℕ × ((ℕ → X) × (ℕ → α)) ↦
      ∏ k ∈ Finset.range q.1, H (q.2.1 k, q.2.2 k) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_prod (Finset.range n)
      fun k _ ↦ hH.comp (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  rw [lintegral_prod _ hmInt.aemeasurable]
  have hinner (n : ℕ) : ∫⁻ p : (ℕ → X) × (ℕ → α), (∏ k ∈ Finset.range n, H (p.1 k, p.2 k))
      ∂((Measure.infinitePi fun _ : ℕ ↦ μX).prod (Measure.infinitePi fun _ : ℕ ↦ μA)) =
        (∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX) ^ n := by
    have hmP : Measurable fun p : (ℕ → X) × (ℕ → α) ↦ ∏ k ∈ Finset.range n, H (p.1 k, p.2 k) := by
      simpa only [Function.comp_def, id_eq] using
        hmInt.comp (measurable_const (a := n).prodMk measurable_id)
    rw [lintegral_prod _ hmP.aemeasurable]
    simp_rw [show ∀ ω : ℕ → X, ∫⁻ y : ℕ → α, (∏ k ∈ Finset.range n, H (ω k, y k))
      ∂Measure.infinitePi (fun _ : ℕ ↦ μA) = ∏ k ∈ Finset.range n, ∫⁻ a, H (ω k, a) ∂μA from
        fun ω ↦ lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ μA) (Finset.range n)
          fun _ ↦ hH.comp (measurable_const.prodMk measurable_id)]
    simpa only [Finset.prod_const, Finset.card_range] using
      lintegral_finset_prod_infinitePi (fun _ : ℕ ↦ μX) (Finset.range n)
        (fun _ ↦ hH.lintegral_prod_right' (ν := μA))
  simp_rw [hinner]
  have hleI : ∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX ≤ 1 :=
    (lintegral_mono fun x ↦ lintegral_mono fun a ↦ hle (x, a)).trans (by simp)
  have h1sub : 1 - ∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX = ∫⁻ x, ∫⁻ a, (1 - H (x, a)) ∂μA ∂μX := by
    calc 1 - ∫⁻ x, ∫⁻ a, H (x, a) ∂μA ∂μX
        = 1 - ∫⁻ p, H p ∂(μX.prod μA) := by rw [lintegral_prod _ hH.aemeasurable]
      _ = ∫⁻ p, (1 - H p) ∂(μX.prod μA) := by
          rw [lintegral_sub hH (ne_top_of_le_ne_top ENNReal.one_ne_top
            ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
            lintegral_const, measure_univ, mul_one]
      _ = _ := lintegral_prod _ (measurable_const.sub hH).aemeasurable
  rw [lintegral_pow_poissonMeasure r hleI]; congr 3

private lemma lintegral_activeMarkJumpJoint_add_postThinned {M : ℕ}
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

private lemma map_prod_compProd_eq_compProd {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μB : Measure β) [IsProbabilityMeasure μB] (μP : Measure α) [IsProbabilityMeasure μP]
    (κS : Kernel α γ) [IsMarkovKernel κS] (κOut : Kernel α δ) [IsMarkovKernel κOut]
    (Φ : β → α → γ → δ)
    (hΦ : Measurable fun q : β × (α × γ) ↦ Φ q.1 q.2.1 q.2.2)
    (hκ : ∀ p : α, κOut p = (μB.prod (κS p)).map (fun q : β × γ ↦ Φ q.1 p q.2)) :
    (μB.prod (μP ⊗ₘ κS)).map (fun q : β × (α × γ) ↦ (q.2.1, Φ q.1 q.2.1 q.2.2)) =
      μP ⊗ₘ κOut := by
  have hm_map : Measurable fun q : β × (α × γ) ↦ (q.2.1, Φ q.1 q.2.1 q.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk hΦ
  let _ : IsProbabilityMeasure
      ((μB.prod (μP ⊗ₘ κS)).map fun q : β × (α × γ) ↦ (q.2.1, Φ q.1 q.2.1 q.2.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  have h1 : Measurable fun q : β × (α × γ) ↦
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2.1 *
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ q.1 q.2.1 q.2.2) :=
    ((measurable_const.indicator hE).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_const.indicator hF).comp hΦ)
  rw [Measure.map_apply hm_map (hE.prod hF), ← lintegral_indicator_one (hm_map (hE.prod hF))]
  have hind (q : β × (α × γ)) :
      ((fun r : β × (α × γ) ↦ (r.2.1, Φ r.1 r.2.1 r.2.2)) ⁻¹' (E ×ˢ F)).indicator 1 q =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2.1 *
          F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ q.1 q.2.1 q.2.2) := by
    by_cases hq1 : q.2.1 ∈ E <;> by_cases hq2 : Φ q.1 q.2.1 q.2.2 ∈ F <;>
      simp [hq1, hq2]
  simp_rw [hind]
  rw [lintegral_prod _ h1.aemeasurable]
  have hinner (b : β) : ∫⁻ r : α × γ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1 *
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ b r.1 r.2) ∂(μP ⊗ₘ κS) =
      ∫⁻ p : α, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        ∫⁻ s : γ, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ b p s) ∂κS p ∂μP := by
    have hm_b : Measurable fun r : α × γ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1 *
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ b r.1 r.2) :=
      h1.comp (measurable_const.prodMk measurable_id)
    rw [Measure.lintegral_compProd hm_b]
    refine lintegral_congr fun p ↦ ?_
    dsimp only
    exact lintegral_const_mul _
      ((measurable_const.indicator hF).comp
        (hΦ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  simp_rw [hinner]
  have hm_bp : Measurable fun q : β × α ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 *
      ∫⁻ s : γ, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ q.1 q.2 s) ∂κS q.2 := by
    refine ((measurable_const.indicator hE).comp measurable_snd).mul ?_
    have hm_bps : Measurable fun r : (β × α) × γ ↦
        F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ r.1.1 r.1.2 r.2) :=
      (measurable_const.indicator hF).comp
        (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm_bps.lintegral_kernel_prod_right' (κ := κS.comap Prod.snd measurable_snd)
  rw [lintegral_lintegral_swap hm_bp.aemeasurable]
  have hswap (p : α) : ∫⁻ b : β, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        ∫⁻ s : γ, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ b p s) ∂κS p ∂μB =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p * κOut p F := by
    have hm_bs : Measurable fun b : β ↦
        ∫⁻ s : γ, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ b p s) ∂κS p :=
      ((measurable_const.indicator hF).comp
        (hΦ.comp (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd)))).lintegral_prod_right'
    rw [lintegral_const_mul _ hm_bs]; congr 1
    let pairFn : β × γ → δ := fun q ↦ Φ q.1 p q.2
    have hm_pair : Measurable pairFn :=
      hΦ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hm_ind : Measurable fun q : β × γ ↦ F.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ q.1 p q.2) :=
      (measurable_const.indicator hF).comp hm_pair
    rw [hκ p, Measure.map_apply hm_pair hF, ← lintegral_indicator_one (hm_pair hF),
      ← lintegral_prod _ hm_ind.aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : Φ q.1 p q.2 ∈ F
    · have hq' : q ∈ pairFn ⁻¹' F := hq
      rw [indicator_of_mem hq, indicator_of_mem hq', Pi.one_apply]
    · have hq' : q ∉ pairFn ⁻¹' F := hq
      rw [indicator_of_notMem hq, indicator_of_notMem hq']
  simp_rw [hswap]
  symm
  rw [Measure.compProd_apply_prod hE hF, ← lintegral_indicator hE]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp, indicator_of_mem hp, one_mul]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]

private lemma prod_pi_map_eq_pi_prod_map {ι : Type*} [Fintype ι] {α β γ : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSpace (γ i)]
    (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    (Q : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (Q i)]
    (f : ∀ i, α i × β i → γ i) (hf : ∀ i, Measurable (f i)) :
    ((Measure.pi P).prod (Measure.pi Q)).map (fun (pq : (∀ i, α i) × (∀ i, β i)) i ↦
        f i (pq.1 i, pq.2 i)) =
      Measure.pi fun i ↦ ((P i).prod (Q i)).map (f i) := by
  have hm : Measurable fun (pq : (∀ i, α i) × (∀ i, β i)) i ↦ f i (pq.1 i, pq.2 i) :=
    measurable_pi_iff.mpr fun i ↦ (hf i).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  symm
  refine Measure.pi_eq fun T hT ↦ ?_
  have hpre : (fun (pq : (∀ i, α i) × (∀ i, β i)) i ↦ f i (pq.1 i, pq.2 i)) ⁻¹'
      (Set.univ.pi T) = {pq | ∀ i, (pq.1 i, pq.2 i) ∈ f i ⁻¹' T i} := by
    ext pq; simp
  rw [Measure.map_apply hm (.univ_pi hT), Measure.prod_apply (hm (.univ_pi hT))]
  simp_rw [hpre]
  have hsec (p : ∀ i, α i) :
      Measure.pi Q (Prod.mk p ⁻¹' {pq | ∀ i, (pq.1 i, pq.2 i) ∈ f i ⁻¹' T i}) =
        ∏ i, Q i (Prod.mk (p i) ⁻¹' (f i ⁻¹' T i)) := by
    rw [show Prod.mk p ⁻¹'
          {pq : (∀ i, α i) × (∀ i, β i) | ∀ i, (pq.1 i, pq.2 i) ∈ f i ⁻¹' T i} =
        Set.univ.pi fun i ↦ Prod.mk (p i) ⁻¹' (f i ⁻¹' T i) by ext q; simp,
      Measure.pi_pi]
  simp_rw [hsec]
  have hmQ (i : ι) : Measurable fun a : α i ↦ Q i (Prod.mk a ⁻¹' (f i ⁻¹' T i)) := by
    simpa using Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (α i) (Q i)) (hf i (hT i))
  rw [lintegral_pi_prod_of_isProbabilityMeasure P hmQ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hf i) (hT i), Measure.prod_apply ((hf i) (hT i))]

/-! ### Section 1: Single-Group James (2017) Theorem 3.1 (`crmIBPJointLaw`) -/

/-- **Joint Laplace functional** of `crmIBPJointLaw B ν G M` for measurable test functions
`f₀ : X → ℝ≥0∞` and `f : Fin M → X → ℝ≥0∞`. -/
theorem laplaceFunctional_crmIBPJointLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    {f₀ : X → ℝ≥0∞} (hf₀ : Measurable f₀) {f : Fin M → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ i, ∫⁻ x, f i x ∂p.2 i) : ℝ≥0∞)
        ∂crmIBPJointLaw B ν G M =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f₀ x) : ℝ≥0∞) *
        ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i x) : ℝ≥0∞) ∂G s) ∂ν ∂B) : ℝ≥0∞) := by
  have hmP : Measurable fun p : Measure X × (Fin M → Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ i, ∫⁻ x, f i x ∂p.2 i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_lintegral hf₀).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf i)).comp
            ((measurable_pi_apply i).comp measurable_snd))))
  rw [crmIBPJointLaw_def,
    lintegral_map hmP (measurable_crmFromMarkedPRM.prodMk measurable_ibpMeasureFromPRM)]
  let F : (X × ℝ≥0) × (Fin M → ℝ≥0) → ℝ≥0∞ :=
    fun p ↦ (p.1.2 : ℝ≥0∞) * f₀ p.1.1 + ∑ i, (p.2 i : ℝ≥0∞) * f i p.1.1
  have hF : Measurable F := by fun_prop
  have hlin (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
      ∫⁻ x, f₀ x ∂crmFromMarkedPRM N + ∑ i, ∫⁻ x, f i x ∂ibpMeasureFromPRM N i =
        ∫⁻ p, F p ∂N := by
    have h0 : ∫⁻ x, f₀ x ∂crmFromMarkedPRM N = ∫⁻ p, (p.1.2 : ℝ≥0∞) * f₀ p.1.1 ∂N := by
      rw [crmFromMarkedPRM_def, Measure.lintegral_levyItoJumpMeasure _ _ hf₀,
        lintegral_zero_measure, zero_add, lintegral_map (by fun_prop) measurable_fst]
    have hsum : ∑ i, ∫⁻ x, f i x ∂ibpMeasureFromPRM N i =
        ∫⁻ p, ∑ i, (p.2 i : ℝ≥0∞) * f i p.1.1 ∂N := by
      simp_rw [lintegral_ibpMeasureFromPRM N _ (hf _)]
      exact (lintegral_finsetSum Finset.univ fun i _ ↦ by fun_prop).symm
    rw [h0, hsum, ← lintegral_add_left (by fun_prop)]
  simp_rw [hlin]
  have hPL := Measure.laplaceFunctional_poissonLaw (markedIBPIntensity B ν G M) hF
  rw [Measure.laplaceFunctional_def] at hPL; simp only [id_eq] at hPL
  have hm1 : Measurable fun p : (X × ℝ≥0) × (Fin M → ℝ≥0) ↦ 1 - (ENNReal.expNeg (F p) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF))
  have hmQ : Measurable fun q : X × ℝ≥0 ↦
      1 - (ENNReal.expNeg ((q.2 : ℝ≥0∞) * f₀ q.1) : ℝ≥0∞) *
        ∏ i, ∫⁻ b, (ENNReal.expNeg ((b : ℝ≥0∞) * f i q.1) : ℝ≥0∞) ∂G q.2 := by
    refine measurable_const.sub ((measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        (hf₀.comp measurable_fst)))).mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_))
    exact (show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
      (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f i r.1.1) : ℝ≥0∞) by fun_prop).lintegral_kernel_prod_right'
        (κ := G.comap Prod.snd measurable_snd)
  rw [hPL, markedIBPIntensity_def, Measure.lintegral_compProd hm1,
    ← lintegral_prod _ hmQ.aemeasurable]
  congr 2; refine lintegral_congr fun q ↦ ?_
  rw [Kernel.comap_apply, piMarkKernel_apply]
  have hmE : Measurable fun a : Fin M → ℝ≥0 ↦
      (ENNReal.expNeg ((q.2 : ℝ≥0∞) * f₀ q.1 + ∑ i, (a i : ℝ≥0∞) * f i q.1) : ℝ≥0∞) := by
    fun_prop
  have hle (a : Fin M → ℝ≥0) :
      (ENNReal.expNeg ((q.2 : ℝ≥0∞) * f₀ q.1 + ∑ i, (a i : ℝ≥0∞) * f i q.1) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  dsimp only [F]
  rw [lintegral_sub hmE (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
    lintegral_const, measure_univ, mul_one]
  congr 1
  simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hm_prod : Measurable fun a : Fin M → ℝ≥0 ↦
      ∏ i : Fin M, (ENNReal.expNeg ((a i : ℝ≥0∞) * f i q.1) : ℝ≥0∞) := by fun_prop
  rw [lintegral_const_mul _ hm_prod,
    lintegral_pi_prod_of_isProbabilityMeasure (fun _ : Fin M ↦ G q.2)
      fun i ↦ measurable_expNeg_mul_nnreal (f i q.1)]

/-- Two laws on `Measure X × (Fin M → Measure X)` (with the first finite) coincide if their joint
Laplace functionals agree on all measurable `(f₀, f)`. -/
theorem measure_prod_crm_ibp_eq_of_joint_laplaceFunctional_eq {X : Type*} [MeasurableSpace X]
    {M : ℕ} {P Q : Measure (Measure X × (Fin M → Measure X))} [IsFiniteMeasure P]
    (h : ∀ (f₀ : X → ℝ≥0∞) (f : Fin M → X → ℝ≥0∞), Measurable f₀ → (∀ i, Measurable (f i)) →
      ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ i, ∫⁻ x, f i x ∂p.2 i) : ℝ≥0∞) ∂P =
        ∫⁻ p, (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ i, ∫⁻ x, f i x ∂p.2 i) : ℝ≥0∞) ∂Q) :
    P = Q := by
  let toOpt : Measure X × (Fin M → Measure X) → Option (Fin M) → Measure X :=
    fun p o ↦ match o with | none => p.1 | some i => p.2 i
  let fromOpt : (Option (Fin M) → Measure X) → Measure X × (Fin M → Measure X) :=
    fun W ↦ (W none, fun i ↦ W (some i))
  have hto : Measurable toOpt := measurable_pi_iff.mpr fun o ↦ by
    cases o with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd
  have hfrom : Measurable fromOpt := by fun_prop
  have hinv : fromOpt ∘ toOpt = id := rfl
  let e := Fintype.equivFin (Option (Fin M))
  have hmap : P.map toOpt = Q.map toOpt := by
    let toF (W : Option (Fin M) → Measure X) k := W (e.symm k)
    let fromF (U : Fin (Fintype.card (Option (Fin M))) → Measure X) o := U (e o)
    have htF : Measurable toF := by fun_prop
    have hfF : Measurable fromF := by fun_prop
    have hlF : fromF ∘ toF = id := by funext W o; dsimp [fromF, toF]; rw [e.symm_apply_apply]
    have hF : (P.map toOpt).map toF = (Q.map toOpt).map toF :=
      map_pi_eq_of_joint_laplaceFunctional_eq htF.aemeasurable htF.aemeasurable fun g hg ↦ by
        have hsum (p : Measure X × (Fin M → Measure X)) :
            (∑ k, ∫⁻ x, g k x ∂toOpt p (e.symm k)) =
              ∫⁻ x, g (e none) x ∂p.1 + ∑ i, ∫⁻ x, g (e (some i)) x ∂p.2 i := by
          rw [← Equiv.sum_comp e fun k ↦ ∫⁻ x, g k x ∂toOpt p (e.symm k), Fintype.sum_option]
          simp only [Equiv.symm_apply_apply]; rfl
        rw [lintegral_map (by fun_prop) hto, lintegral_map (by fun_prop) hto]
        simpa only [toF, Function.comp_apply, hsum] using
          h (g (e none)) (fun i ↦ g (e (some i))) (hg _) (fun i ↦ hg _)
    rw [← Measure.map_id (μ := P.map toOpt), ← Measure.map_id (μ := Q.map toOpt), ← hlF,
      ← Measure.map_map hfF htF, ← Measure.map_map hfF htF, hF]
  rw [← Measure.map_id (μ := P), ← Measure.map_id (μ := Q), ← hinv,
    ← Measure.map_map hfrom hto, ← Measure.map_map hfrom hto, hmap]

/-- Single-group coupled probability law drawing `(μ̂, ξ, ω, (Â, S))` independently from the
post-thinned CRM, Poisson atom count, normalized base locations, and normalized active
`(mark, jump)` pairs. -/
def coupledSingleGroupLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Measure (Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)))) :=
  (crmLaw (postThinnedLevyMeasure ν G M) B).prod
    ((poissonMeasure (ibpRate ν G M * B Set.univ).toNNReal).prod
      ((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
        (Measure.infinitePi fun _ : ℕ ↦ (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M)))

/-- Defining equation for `coupledSingleGroupLaw`. -/
theorem coupledSingleGroupLaw_def {X : Type*} [MeasurableSpace X]
    (B : Measure X) [SigmaFinite B] (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    coupledSingleGroupLaw B ν G M =
      (crmLaw (postThinnedLevyMeasure ν G M) B).prod
        ((poissonMeasure (ibpRate ν G M * B Set.univ).toNNReal).prod
          ((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
            (Measure.infinitePi fun _ : ℕ ↦
              (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M))) := (rfl)

/-- `coupledSingleGroupLaw B ν G M` is a probability measure whenever `B` is nonzero finite and
`0 < ibpRate ν G M < ∞`. -/
theorem isProbabilityMeasure_coupledSingleGroupLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) [IsFiniteMeasure B] (hB : B Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    IsProbabilityMeasure (coupledSingleGroupLaw B ν G M) := by
  let _ : IsProbabilityMeasure ((B Set.univ)⁻¹ • B) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB (measure_ne_top B Set.univ)]⟩
  let _ : IsProbabilityMeasure ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) :=
    ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩
  rw [coupledSingleGroupLaw_def]; infer_instance

/-- **James (2017, Theorem 3.1) single-group coupled Bayes representation**: pushing
`coupledSingleGroupLaw B ν G M` forward by `(μ̂ + ∑ S_ℓ δ_{ω_ℓ}, i ↦ ∑ Â_ℓ^{(i)} δ_{ω_ℓ})`
recovers `crmIBPJointLaw B ν G M`. -/
theorem crmIBPJointLaw_eq_coupled_posterior {X : Type*} [MeasurableSpace X]
    (B : Measure X) [IsFiniteMeasure B] (hB : B Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    (coupledSingleGroupLaw B ν G M).map (fun q ↦
        (q.1 + ∑ ℓ ∈ Finset.range q.2.1, ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ),
         fun i ↦ ∑ ℓ ∈ Finset.range q.2.1,
           ((q.2.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ))) =
      crmIBPJointLaw B ν G M := by
  let _ := isProbabilityMeasure_coupledSingleGroupLaw B hB ν G M h0 htop
  let _ : IsProbabilityMeasure ((B Set.univ)⁻¹ • B) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB (measure_ne_top B Set.univ)]⟩
  let _ : IsProbabilityMeasure ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) :=
    ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩
  let Φ : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) →
      Measure X × (Fin M → Measure X) := fun q ↦
    (q.1 + ∑ ℓ ∈ Finset.range q.2.1, ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ),
     fun i ↦ ∑ ℓ ∈ Finset.range q.2.1, ((q.2.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ))
  have hΦ : Measurable Φ := by
    have hm1 : Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
        ∑ ℓ ∈ Finset.range p.1, ((p.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (p.2.1 ℓ) :=
      measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n)
        fun ℓ _ ↦ measurable_smul_dirac (by fun_prop) (by fun_prop)
    have hm2 : Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
        fun i : Fin M ↦ ∑ ℓ ∈ Finset.range p.1, ((p.2.2 ℓ).1 i : ℝ≥0∞) • Measure.dirac (p.2.1 ℓ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun ℓ _ ↦
          measurable_smul_dirac (by fun_prop) (by fun_prop)
    exact (measurable_fst.add (hm1.comp measurable_snd)).prodMk (hm2.comp measurable_snd)
  let _ : IsProbabilityMeasure ((coupledSingleGroupLaw B ν G M).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  refine measure_prod_crm_ibp_eq_of_joint_laplaceFunctional_eq fun f₀ f hf₀ hf ↦ ?_
  have hmP : Measurable fun p : Measure X × (Fin M → Measure X) ↦
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂p.1 + ∑ i, ∫⁻ x, f i x ∂p.2 i) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (((Measure.measurable_lintegral hf₀).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Measure.measurable_lintegral (hf i)).comp
            ((measurable_pi_apply i).comp measurable_snd))))
  rw [laplaceFunctional_crmIBPJointLaw B ν G M hf₀ hf, lintegral_map hmP hΦ]
  let g : X × ((Fin M → ℝ≥0) × ℝ≥0) → ℝ≥0∞ :=
    fun r ↦ (r.2.2 : ℝ≥0∞) * f₀ r.1 + ∑ i, (r.2.1 i : ℝ≥0∞) * f i r.1
  have hg : Measurable g := by fun_prop
  have hsplit (q : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)))) :
      (ENNReal.expNeg (∫⁻ x, f₀ x ∂(Φ q).1 + ∑ i, ∫⁻ x, f i x ∂(Φ q).2 i) : ℝ≥0∞) =
        (ENNReal.expNeg (∫⁻ x, f₀ x ∂q.1) : ℝ≥0∞) *
          (ENNReal.expNeg (∑ ℓ ∈ Finset.range q.2.1, g (q.2.2.1 ℓ, q.2.2.2 ℓ)) : ℝ≥0∞) := by
    dsimp only [Φ]
    rw [lintegral_add_measure, lintegral_finset_sum_measure]
    simp_rw [lintegral_finset_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hf₀,
      lintegral_dirac' _ (hf _), smul_eq_mul]
    rw [add_assoc, ENNReal.expNeg_add, ENNReal.coe_mul, Finset.sum_comm, ← Finset.sum_add_distrib]
  simp_rw [hsplit]
  have hm_r : Measurable fun p : ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0)) ↦
      (ENNReal.expNeg (∑ ℓ ∈ Finset.range p.1, g (p.2.1 ℓ, p.2.2 ℓ)) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun ℓ _ ↦ by fun_prop))
  have hm_b : Measurable fun μ : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f₀ x ∂μ) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hf₀
  rw [coupledSingleGroupLaw_def, lintegral_prod_mul hm_b.aemeasurable hm_r.aemeasurable]
  have hL1 := laplaceFunctional_crmLaw (postThinnedLevyMeasure ν G M) B hf₀
  rw [Measure.laplaceFunctional_def] at hL1; simp only [id_eq] at hL1
  rw [hL1, laplace_poisson_prod_infinitePi_prod _ _ _ hg, ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
  congr 2
  have hm_post : Measurable fun x : X ↦
      ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f₀ x) : ℝ≥0∞)) ∂postThinnedLevyMeasure ν G M :=
    (measurable_one_sub_expNeg_mul hf₀).lintegral_prod_right'
  let _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) :=
    ⟨by rw [activeMarkJumpJoint_univ]; exact htop⟩
  have hact_eq : (ibpRate ν G M * B Set.univ).toNNReal *
        ∫⁻ x, ∫⁻ a, (1 - (ENNReal.expNeg (g (x, a)) : ℝ≥0∞))
          ∂((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) ∂((B Set.univ)⁻¹ • B) =
      ∫⁻ x, ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀ x +
        ∑ i, (p.1 i : ℝ≥0∞) * f i x) : ℝ≥0∞)) ∂activeMarkJumpJoint ν G M ∂B := by
    have hm_inner : Measurable fun x : X ↦ ∫⁻ p : (Fin M → ℝ≥0) × ℝ≥0,
        (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f₀ x + ∑ i, (p.1 i : ℝ≥0∞) * f i x) : ℝ≥0∞))
          ∂activeMarkJumpJoint ν G M :=
      (show Measurable fun q : X × ((Fin M → ℝ≥0) × ℝ≥0) ↦
        1 - (ENNReal.expNeg ((q.2.2 : ℝ≥0∞) * f₀ q.1 + ∑ i, (q.2.1 i : ℝ≥0∞) * f i q.1) : ℝ≥0∞)
        by fun_prop).lintegral_prod_right'
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_const_mul _ hm_inner,
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top htop.ne (measure_ne_top B Set.univ))]
    calc (ibpRate ν G M * B Set.univ) *
          ((B Set.univ)⁻¹ * ((ibpRate ν G M)⁻¹ * ∫⁻ x, ∫⁻ p, _ ∂activeMarkJumpJoint ν G M ∂B))
        = (ibpRate ν G M * (ibpRate ν G M)⁻¹) *
            ((B Set.univ * (B Set.univ)⁻¹) * ∫⁻ x, ∫⁻ p, _ ∂activeMarkJumpJoint ν G M ∂B) := by
          ring
      _ = _ := by
          rw [ENNReal.mul_inv_cancel h0 htop.ne,
            ENNReal.mul_inv_cancel hB (measure_ne_top B Set.univ), one_mul, one_mul]
  rw [hact_eq, ← lintegral_add_left hm_post]
  exact lintegral_congr fun x ↦
    lintegral_activeMarkJumpJoint_add_postThinned ν G (f₀ x) (fun i ↦ f i x)

/-- Single-group posterior law of `μ | (B₀, ω, a)` given `d` active features at `(ω, a)`:
convolves `crmKernel (postThinnedLevyMeasure ν G M) B` with independent `groupJumpPosteriorKernel`
jumps at `(ω ℓ, a ℓ)`. -/
def posteriorSingleGroupCRMLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) : Measure (Measure X) :=
  ((crmKernel (postThinnedLevyMeasure ν G M) B).prod
    (Measure.pi fun ℓ : Fin d ↦ groupJumpPosteriorKernel ν G M (a ℓ))).map
    (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ))

/-- Defining equation for `posteriorSingleGroupCRMLaw`. -/
theorem posteriorSingleGroupCRMLaw_def {X : Type*} [MeasurableSpace X]
    (B : Measure X) (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) :
    posteriorSingleGroupCRMLaw B ν G ω a =
      ((crmKernel (postThinnedLevyMeasure ν G M) B).prod
        (Measure.pi fun ℓ : Fin d ↦ groupJumpPosteriorKernel ν G M (a ℓ))).map
        (fun q ↦ q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ)) := (rfl)

/-- Every `posteriorSingleGroupCRMLaw B ν G ω a` is a probability measure. -/
instance isProbabilityMeasure_posteriorSingleGroupCRMLaw {X : Type*} [MeasurableSpace X]
    (B : Measure X) (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M d : ℕ}
    (ω : Fin d → X) (a : Fin d → Fin M → ℝ≥0) :
    IsProbabilityMeasure (posteriorSingleGroupCRMLaw B ν G ω a) := by
  have hm : Measurable fun q : Measure X × (Fin d → ℝ≥0) ↦
      q.1 + ∑ ℓ : Fin d, (q.2 ℓ : ℝ≥0∞) • Measure.dirac (ω ℓ) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      measurable_smul_dirac (by fun_prop) measurable_const)
  rw [posteriorSingleGroupCRMLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Giry-measurable Markov kernel sending `(B, ℓ ↦ (ω ℓ, a ℓ))` to
`posteriorSingleGroupCRMLaw B ν G ω a`. -/
def posteriorSingleGroupCRMKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M d : ℕ) : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Measure X) where
  toFun p := posteriorSingleGroupCRMLaw p.1 ν G (fun ℓ ↦ (p.2 ℓ).1) (fun ℓ ↦ (p.2 ℓ).2)
  measurable' := by
    let K₁ : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Measure X) :=
      (crmKernel (postThinnedLevyMeasure ν G M)).comap Prod.fst measurable_fst
    let K₂ : Kernel (Measure X × (Fin d → X × (Fin M → ℝ≥0))) (Fin d → ℝ≥0) :=
      (piMarkovKernel fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M).comap
        (fun p : Fin d → X × (Fin M → ℝ≥0) ↦ (p ℓ).2)
        (measurable_snd.comp (measurable_pi_apply ℓ))).comap Prod.snd measurable_snd
    let f : (Measure X × (Fin d → X × (Fin M → ℝ≥0))) × (Measure X × (Fin d → ℝ≥0)) →
        Measure X :=
      fun r ↦ r.2.1 + ∑ ℓ : Fin d, (r.2.2 ℓ : ℝ≥0∞) • Measure.dirac (r.1.2 ℓ).1
    have hf : Measurable f :=
      (measurable_fst.comp measurable_snd).add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        measurable_smul_dirac (by fun_prop)
          (measurable_fst.comp ((measurable_pi_apply ℓ).comp
            (measurable_snd.comp measurable_fst))))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (p : Measure X × (Fin d → X × (Fin M → ℝ≥0))) :
        posteriorSingleGroupCRMLaw p.1 ν G (fun ℓ ↦ (p.2 ℓ).1) (fun ℓ ↦ (p.2 ℓ).2) S =
          ∫⁻ q, S.indicator 1 (f (p, q)) ∂((K₁ ×ₖ K₂) p) := by
      have hfp : Measurable (f ∘ Prod.mk p) := hf.comp measurable_prodMk_left
      have hK : (K₁ ×ₖ K₂) p = ((crmKernel (postThinnedLevyMeasure ν G M)) p.1).prod
          (Measure.pi fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M) (p.2 ℓ).2) := by
        simp only [K₁, K₂, Kernel.prod_apply, Kernel.comap_apply, piMarkovKernel_apply]
      rw [posteriorSingleGroupCRMLaw_def, ← hK]
      change (Measure.map (f ∘ Prod.mk p) ((K₁ ×ₖ K₂) p)) S = _
      rw [Measure.map_apply hfp hS, ← lintegral_indicator_one (hfp hS)]
      rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hS).comp hf).lintegral_kernel_prod_right'

/-- Evaluation of `posteriorSingleGroupCRMKernel`. -/
@[simp, grind =] theorem posteriorSingleGroupCRMKernel_apply {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M d : ℕ) (p : Measure X × (Fin d → X × (Fin M → ℝ≥0))) :
    posteriorSingleGroupCRMKernel ν G M d p =
      posteriorSingleGroupCRMLaw p.1 ν G (fun ℓ ↦ (p.2 ℓ).1) (fun ℓ ↦ (p.2 ℓ).2) := (rfl)

/-- `posteriorSingleGroupCRMKernel ν G M d` is a Markov kernel. -/
instance isMarkovKernel_posteriorSingleGroupCRMKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M d : ℕ) :
    IsMarkovKernel (posteriorSingleGroupCRMKernel (X := X) ν G M d) :=
  ⟨fun p ↦ by rw [posteriorSingleGroupCRMKernel_apply]; infer_instance⟩

/-- **Single-group Bayes slice disintegration**: restricting `coupledSingleGroupLaw B ν G M` to
`{q | q.2.1 = d}` and pushing forward to `((ω, a), μ)` disintegrates through
`posteriorSingleGroupCRMKernel ν G M d`. -/
theorem coupledSingleGroupLaw_slice_eq_compProd {X : Type*} [MeasurableSpace X]
    (B : Measure X) [IsFiniteMeasure B] (hB : B Set.univ ≠ 0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) (d : ℕ) :
    (((coupledSingleGroupLaw B ν G M).restrict {q | q.2.1 = d}).map
        (fun q ↦ (fun ℓ : Fin d ↦ (q.2.2.1 ℓ, (q.2.2.2 ℓ).1),
          q.1 + ∑ ℓ ∈ Finset.range q.2.1,
            ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ)))) =
      ((poissonMeasure (ibpRate ν G M * B Set.univ).toNNReal {d}) •
        (Measure.pi fun _ : Fin d ↦
          ((B Set.univ)⁻¹ • B).prod (jointTruncMarkMeasure ν G M))) ⊗ₘ
        ((posteriorSingleGroupCRMKernel ν G M d).comap (fun p ↦ (B, p))
          (measurable_const.prodMk measurable_id)) := by
  let _ : IsProbabilityMeasure ((B Set.univ)⁻¹ • B) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hB (measure_ne_top B Set.univ)]⟩
  let _ : IsProbabilityMeasure ((ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) :=
    ⟨by rw [smul_apply, smul_eq_mul, activeMarkJumpJoint_univ, ENNReal.inv_mul_cancel h0 htop.ne]⟩
  let _ := isProbabilityMeasure_jointTruncMarkMeasure h0 htop
  let Bbar : ProbabilityMeasure X := ⟨(B Set.univ)⁻¹ • B, inferInstance⟩
  let AJbar : ProbabilityMeasure ((Fin M → ℝ≥0) × ℝ≥0) :=
    ⟨(ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M, inferInstance⟩
  let r : ℝ≥0 := (ibpRate ν G M * B Set.univ).toNNReal
  let c_d : ℝ≥0∞ := poissonMeasure r {d}
  let μB := crmLaw (postThinnedLevyMeasure ν G M) B
  let μP : Measure (Fin d → X × (Fin M → ℝ≥0)) :=
    Measure.pi fun _ : Fin d ↦ ((B Set.univ)⁻¹ • B).prod (jointTruncMarkMeasure ν G M)
  let κS : Kernel (Fin d → X × (Fin M → ℝ≥0)) (Fin d → ℝ≥0) :=
    piMarkovKernel fun ℓ : Fin d ↦ (groupJumpPosteriorKernel ν G M).comap
      (fun p : Fin d → X × (Fin M → ℝ≥0) ↦ (p ℓ).2)
      (measurable_snd.comp (measurable_pi_apply ℓ))
  have hpi_d : ((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
        (Measure.infinitePi fun _ : ℕ ↦
          (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M)).map
        (fun p : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦
          (fun ℓ : Fin d ↦ (p.1 ℓ, (p.2 ℓ).1), fun ℓ : Fin d ↦ (p.2 ℓ).2)) =
      μP ⊗ₘ κS := by
    let projX : (ℕ → X) → Fin d → X := fun ω ℓ ↦ ω ℓ
    let projAJ : (ℕ → (Fin M → ℝ≥0) × ℝ≥0) → Fin d → (Fin M → ℝ≥0) × ℝ≥0 := fun aj ℓ ↦ aj ℓ
    let zip : (Fin d → X) × (Fin d → (Fin M → ℝ≥0) × ℝ≥0) →
        Fin d → X × ((Fin M → ℝ≥0) × ℝ≥0) := fun p ℓ ↦ (p.1 ℓ, p.2 ℓ)
    let split : (Fin d → X × ((Fin M → ℝ≥0) × ℝ≥0)) →
        (Fin d → X × (Fin M → ℝ≥0)) × (Fin d → ℝ≥0) :=
      fun t ↦ (fun ℓ ↦ ((t ℓ).1, (t ℓ).2.1), fun ℓ ↦ (t ℓ).2.2)
    have hcomp : (fun p : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦
        (fun ℓ : Fin d ↦ (p.1 ℓ, (p.2 ℓ).1), fun ℓ : Fin d ↦ (p.2 ℓ).2)) =
        split ∘ zip ∘ Prod.map projX projAJ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop : Measurable projX)
        (by fun_prop : Measurable projAJ),
      show (Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B) =
        Measure.infinitePi fun _ : ℕ ↦ (Bbar : Measure X) from rfl,
      show (Measure.infinitePi fun _ : ℕ ↦ (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) =
        Measure.infinitePi fun _ : ℕ ↦ (AJbar : Measure _) from rfl,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const Bbar d,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const AJbar d,
      show zip = fun pq i ↦ id (pq.1 i, pq.2 i) from rfl,
      prod_pi_map_eq_pi_prod_map _ _ (fun _ ↦ id) (fun _ ↦ measurable_id)]
    simp only [Measure.map_id]
    exact map_pi_pairedJumps_eq_compProd_groupJumpPosteriorKernel B hB ν G h0 htop d
  have hm_sl : MeasurableSet
      {q : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) | q.2.1 = d} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton d)
  have hae : (fun q : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) ↦
        (fun ℓ : Fin d ↦ (q.2.2.1 ℓ, (q.2.2.2 ℓ).1),
          q.1 + ∑ ℓ ∈ Finset.range q.2.1,
            ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ))) =ᵐ[
      (coupledSingleGroupLaw B ν G M).restrict {q | q.2.1 = d}]
      fun q ↦ (fun ℓ : Fin d ↦ (q.2.2.1 ℓ, (q.2.2.2 ℓ).1),
        q.1 + ∑ ℓ : Fin d, ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ)) := by
    filter_upwards [ae_restrict_mem hm_sl] with q hq
    rw [hq]; congr 2
    exact (Fin.sum_univ_eq_sum_range
      (fun ℓ ↦ ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ)) d).symm
  let step1 : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) →
      Measure X × ((Fin d → X × (Fin M → ℝ≥0)) × (Fin d → ℝ≥0)) :=
    fun q ↦ (q.1, (fun ℓ : Fin d ↦ (q.2.2.1 ℓ, (q.2.2.2 ℓ).1), fun ℓ : Fin d ↦ (q.2.2.2 ℓ).2))
  let step2 : Measure X × ((Fin d → X × (Fin M → ℝ≥0)) × (Fin d → ℝ≥0)) →
      (Fin d → X × (Fin M → ℝ≥0)) × Measure X :=
    fun q ↦ (q.2.1, q.1 + ∑ ℓ : Fin d, (q.2.2 ℓ : ℝ≥0∞) • Measure.dirac (q.2.1 ℓ).1)
  have hm_step1 : Measurable step1 := by fun_prop
  have hm_step2 : Measurable step2 :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
        measurable_smul_dirac (by fun_prop)
          (measurable_fst.comp ((measurable_pi_apply ℓ).comp
            (measurable_fst.comp measurable_snd)))))
  have hS1 : ((coupledSingleGroupLaw B ν G M).restrict {q | q.2.1 = d}).map step1 =
      c_d • μB.prod (μP ⊗ₘ κS) := by
    have hsnd : ((Measure.dirac d).prod
        ((Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M))).map Prod.snd =
        (Measure.infinitePi fun _ : ℕ ↦ (B Set.univ)⁻¹ • B).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M) := Measure.snd_prod
    rw [show {q : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) | q.2.1 = d} =
        Set.univ ×ˢ ({d} ×ˢ Set.univ) by ext q; simp,
      coupledSingleGroupLaw_def, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_singleton,
      Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_smul _ hm_step1.aemeasurable,
      show step1 = (Prod.map id (fun p : (ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0) ↦
        (fun ℓ : Fin d ↦ (p.1 ℓ, (p.2 ℓ).1), fun ℓ : Fin d ↦ (p.2 ℓ).2))) ∘
        (Prod.map id Prod.snd) from rfl,
      ← Measure.map_map (measurable_id.prodMap (by fun_prop))
        (measurable_id.prodMap measurable_snd),
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, hsnd,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hpi_d]
  rw [Measure.map_congr hae,
    show (fun q : Measure X × (ℕ × ((ℕ → X) × (ℕ → (Fin M → ℝ≥0) × ℝ≥0))) ↦
      (fun ℓ : Fin d ↦ (q.2.2.1 ℓ, (q.2.2.2 ℓ).1),
        q.1 + ∑ ℓ : Fin d, ((q.2.2.2 ℓ).2 : ℝ≥0∞) • Measure.dirac (q.2.2.1 ℓ))) =
      step2 ∘ step1 from rfl,
    ← Measure.map_map hm_step2 hm_step1, hS1, Measure.map_smul _ hm_step2.aemeasurable,
    Measure.compProd_smul_left]
  congr 1
  refine map_prod_compProd_eq_compProd μB μP κS _
    (fun b p s ↦ b + ∑ ℓ : Fin d, (s ℓ : ℝ≥0∞) • Measure.dirac (p ℓ).1)
    (measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      measurable_smul_dirac (by fun_prop)
        (measurable_fst.comp ((measurable_pi_apply ℓ).comp
          (measurable_fst.comp measurable_snd)))))
    fun p ↦ ?_
  rw [Kernel.comap_apply, posteriorSingleGroupCRMKernel_apply, posteriorSingleGroupCRMLaw_def,
    crmKernel_apply_of_isFiniteMeasure]
  dsimp only [μB, κS]; rw [piMarkovKernel_apply]; rfl

/-! ### Section 2: CRM Base Additivity and Subordinator Decompositions -/

private lemma isFiniteMeasure_finset_dirac {X : Type*} [MeasurableSpace X] {r : ℕ}
    (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    IsFiniteMeasure (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) :=
  ⟨by
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.coe_lt_top⟩

/-- **CRM base additivity**: for any `σ`-finite Lévy measure `ρ`, `crmLaw ρ (B₁ + B₂)` equals the
convolution of independent draws from `crmLaw ρ B₁` and `crmLaw ρ B₂`. -/
theorem crmLaw_add_base {X : Type*} [MeasurableSpace X]
    (ρ : Measure ℝ≥0) [SigmaFinite ρ]
    (B₁ B₂ : Measure X) [SigmaFinite B₁] [SigmaFinite B₂] [SigmaFinite (B₁ + B₂)] :
    crmLaw ρ (B₁ + B₂) =
      ((crmLaw ρ B₁).prod (crmLaw ρ B₂)).map (fun p ↦ p.1 + p.2) := by
  rw [← Measure.map_id (μ := crmLaw ρ (B₁ + B₂))]
  refine Measure.map_eq_of_laplaceFunctional_eq aemeasurable_id measurable_add.aemeasurable
    fun f hf ↦ ?_
  have hL := laplaceFunctional_crmLaw ρ (B₁ + B₂) hf
  have hL1 := laplaceFunctional_crmLaw ρ B₁ hf
  have hL2 := laplaceFunctional_crmLaw ρ B₂ hf
  simp_rw [Measure.laplaceFunctional_def] at hL hL1 hL2 ⊢
  simp only [id_eq] at hL hL1 hL2 ⊢
  have hmE : Measurable fun μ : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂μ) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hf
  rw [hL, lintegral_add_measure _ B₁ B₂]
  simp_rw [lintegral_add_measure, ENNReal.expNeg_add, ENNReal.coe_mul]
  rw [lintegral_prod_mul hmE.aemeasurable hmE.aemeasurable, hL1, hL2,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add]

/-- Finite-base `crmKernel` additivity. -/
theorem crmKernel_add_base {X : Type*} [MeasurableSpace X]
    (ρ : Measure ℝ≥0) [SigmaFinite ρ]
    (B₁ B₂ : Measure X) [IsFiniteMeasure B₁] [IsFiniteMeasure B₂] :
    crmKernel ρ (B₁ + B₂) =
      ((crmKernel ρ B₁).prod (crmKernel ρ B₂)).map (fun p ↦ p.1 + p.2) := by
  rw [crmKernel_apply_of_isFiniteMeasure, crmKernel_apply_of_isFiniteMeasure,
    crmKernel_apply_of_isFiniteMeasure]
  exact crmLaw_add_base ρ B₁ B₂

/-- **Finite fixed-atom subordinator decomposition**: on `∑ k : Fin r, (L k : ℝ≥0∞) • δ_{Y k}`,
`crmKernel ρ` equals the law of `∑ k : Fin r, s k • δ_{Y k}` with independent
`s k ~ subordinatorLaw ρ (L k)`. -/
theorem crmKernel_finset_dirac {X : Type*} [MeasurableSpace X] {r : ℕ}
    (ρ : Measure ℝ≥0) [SigmaFinite ρ] (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    crmKernel ρ (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) =
      (Measure.pi fun k : Fin r ↦ subordinatorLaw ρ (L k)).map
        (fun s ↦ ∑ k : Fin r, s k • Measure.dirac (Y k)) := by
  let B_dir : Measure X := ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)
  let _ : IsFiniteMeasure B_dir := isFiniteMeasure_finset_dirac Y L
  rw [crmKernel_apply_of_isFiniteMeasure]
  have hm : Measurable fun s : Fin r → ℝ≥0∞ ↦ ∑ k : Fin r, s k • Measure.dirac (Y k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac (measurable_pi_apply k) measurable_const
  rw [← Measure.map_id (μ := crmLaw ρ B_dir)]
  refine Measure.map_eq_of_laplaceFunctional_eq aemeasurable_id hm.aemeasurable fun f hf ↦ ?_
  have hL := laplaceFunctional_crmLaw ρ B_dir hf
  simp_rw [Measure.laplaceFunctional_def] at hL ⊢
  simp only [id_eq] at hL ⊢
  rw [hL, lintegral_finset_sum_measure]
  simp_rw [lintegral_smul_measure,
    lintegral_dirac' _ ((measurable_one_sub_expNeg_mul hf).lintegral_prod_right'),
    smul_eq_mul, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  simp_rw [lintegral_finset_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul,
    ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hmE (k : Fin r) : Measurable fun x : ℝ≥0∞ ↦ (ENNReal.expNeg (x * f (Y k)) : ℝ≥0∞) := by
    fun_prop
  rw [lintegral_pi_prod_of_isProbabilityMeasure (fun k ↦ subordinatorLaw ρ (L k)) hmE]
  exact Finset.prod_congr rfl fun k _ ↦ by
    simpa only [mul_comm _ (f (Y k))] using (laplace_subordinatorLaw ρ (L k) (f (Y k))).symm

/-- Unconditional `ℝ≥0∞`-valued decomposition of
`crmKernel ρ (B_tilde + ∑ k, (L k : ℝ≥0∞) • δ_{Y k})` into `crmKernel ρ B_tilde` plus
independent `subordinatorLaw ρ (L k)` jumps at `Y k`. -/
theorem crmKernel_add_finset_dirac_ennreal {X : Type*} [MeasurableSpace X] {r : ℕ}
    (ρ : Measure ℝ≥0) [SigmaFinite ρ] (B_tilde : Measure X) [IsFiniteMeasure B_tilde]
    (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    crmKernel ρ (B_tilde + ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) =
      ((crmKernel ρ B_tilde).prod (Measure.pi fun k : Fin r ↦ subordinatorLaw ρ (L k))).map
        (fun p ↦ p.1 + ∑ k : Fin r, p.2 k • Measure.dirac (Y k)) := by
  let B_dir : Measure X := ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)
  let _ : IsFiniteMeasure B_dir := isFiniteMeasure_finset_dirac Y L
  have hmS : Measurable fun s : Fin r → ℝ≥0∞ ↦ ∑ k : Fin r, s k • Measure.dirac (Y k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac (measurable_pi_apply k) measurable_const
  rw [crmKernel_add_base ρ B_tilde B_dir, crmKernel_finset_dirac ρ Y L,
    ← Measure.map_id (μ := crmKernel ρ B_tilde),
    Measure.map_prod_map _ _ measurable_id hmS,
    Measure.map_map measurable_add (measurable_id.prodMap hmS)]
  simp only [Measure.map_id]
  rfl

/-- Under Lévy integrability `∫⁻ s, (1 - exp (-s)) ∂ρ < ∞`,
`crmKernel ρ (B_tilde + ∑ k, (L k : ℝ≥0∞) • δ_{Y k})` splits into `crmKernel ρ B_tilde` plus
independent `ℝ≥0`-valued subordinator jumps `subordinatorLawNNReal ρ (L k)` at `Y k`. -/
theorem crmKernel_add_finset_dirac {X : Type*} [MeasurableSpace X] {r : ℕ}
    (ρ : Measure ℝ≥0) [SigmaFinite ρ]
    (hρ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ρ < ∞)
    (B_tilde : Measure X) [IsFiniteMeasure B_tilde] (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    crmKernel ρ (B_tilde + ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) =
      ((crmKernel ρ B_tilde).prod (Measure.pi fun k : Fin r ↦ subordinatorLawNNReal ρ (L k))).map
        (fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)) := by
  rw [crmKernel_add_finset_dirac_ennreal ρ B_tilde Y L]
  have hmCast : Measurable fun (v : Fin r → ℝ≥0) (k : Fin r) ↦ (v k : ℝ≥0∞) := by fun_prop
  have hmAdd : Measurable fun p : Measure X × (Fin r → ℝ≥0∞) ↦
      p.1 + ∑ k : Fin r, p.2 k • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac ((measurable_pi_apply k).comp measurable_snd) measurable_const)
  have hpi : (Measure.pi fun k : Fin r ↦ subordinatorLaw ρ (L k)) =
      (Measure.pi fun k : Fin r ↦ subordinatorLawNNReal ρ (L k)).map
        (fun v k ↦ (v k : ℝ≥0∞)) := by
    rw [Measure.pi_map_pi fun _ ↦ measurable_coe_nnreal_ennreal.aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ (map_coe_subordinatorLawNNReal ρ (L k) hρ).symm)
  rw [hpi, ← Measure.map_id (μ := crmKernel ρ B_tilde),
    Measure.map_prod_map _ _ measurable_id hmCast,
    Measure.map_map hmAdd (measurable_id.prodMap hmCast)]
  simp only [Measure.map_id]
  rfl

/-- Poisson random measure representation of
`crmKernel ρ (B_tilde + ∑ k, (L k : ℝ≥0∞) • δ_{Y k})` with `s̃_k ~ (L k • ρ).poissonLaw` and
jump sums `∫⁻ s, (s : ℝ≥0∞) ∂s̃_k`. -/
theorem crmKernel_add_finset_dirac_eq_map_poissonLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (ρ : Measure ℝ≥0) [SigmaFinite ρ] (B_tilde : Measure X) [IsFiniteMeasure B_tilde]
    (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    crmKernel ρ (B_tilde + ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) =
      ((crmKernel ρ B_tilde).prod (Measure.pi fun k : Fin r ↦ (L k • ρ).poissonLaw)).map
        (fun p ↦ p.1 + ∑ k : Fin r, (∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂p.2 k) • Measure.dirac (Y k)) := by
  rw [crmKernel_add_finset_dirac_ennreal ρ B_tilde Y L]
  have hmSum : Measurable fun N : Measure ℝ≥0 ↦ ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂N :=
    Measure.measurable_lintegral measurable_coe_nnreal_ennreal
  have hmLift : Measurable fun (N : Fin r → Measure ℝ≥0) (k : Fin r) ↦
      ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂N k :=
    measurable_pi_iff.mpr fun k ↦ hmSum.comp (measurable_pi_apply k)
  have hmAdd : Measurable fun p : Measure X × (Fin r → ℝ≥0∞) ↦
      p.1 + ∑ k : Fin r, p.2 k • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac ((measurable_pi_apply k).comp measurable_snd) measurable_const)
  have hpi : (Measure.pi fun k : Fin r ↦ subordinatorLaw ρ (L k)) =
      (Measure.pi fun k : Fin r ↦ (L k • ρ).poissonLaw).map
        (fun N k ↦ ∫⁻ s : ℝ≥0, (s : ℝ≥0∞) ∂N k) := by
    rw [Measure.pi_map_pi fun _ ↦ hmSum.aemeasurable]
    exact congrArg Measure.pi (funext fun k ↦ subordinatorLaw_eq_map_lintegral_poissonLaw ρ (L k))
  rw [hpi, ← Measure.map_id (μ := crmKernel ρ B_tilde),
    Measure.map_prod_map _ _ measurable_id hmLift,
    Measure.map_map hmAdd (measurable_id.prodMap hmLift)]
  simp only [Measure.map_id]
  rfl

end Papers.arxiv_2103_11407
