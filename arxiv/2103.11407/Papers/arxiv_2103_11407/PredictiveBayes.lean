module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.Predictive

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Hierarchical HIBP Posterior Predictive Laws (Proposition 3.5)

Formalizes Section 3.5 (``, Proposition 3.5 equations `(3.19)`--`(3.21)`)
of `arXiv:2103.11407v1` under standard Lean axioms. Unseen-group prediction (Corollary 3.3),
Section 3.5.1 generalized Gamma calculations, and multi-group `(M_{j₀} + 1)` / `(J + 1)` Bayes
couplings live in `PredictiveCoupling`.

## Main declarations

- Univariate mark & tilting API: `isProbabilityMeasure_univariateTruncMarkMeasure`,
  `univariateTruncMarkMeasure_singleton_of_ne_zero`, `ibpRateStep_eq_tsub`, `tiltedLevyMeasure_add`,
  `mtpTotalRate_lt_top_of_integrable`, `mtpTotalRate_tiltedLevyMeasure_lt_top`,
  `ae_isFiniteMeasure_posteriorBaseCRMLaw`, `ibpKernel_finset_dirac_one_eq`,
  `ibpLaw_finset_dirac_one_eq`, `infinitePi_split_add`.
- Posterior predictive laws & Proposition 3.5: `hatZPredictiveLaw`,
  `posteriorGroupPredictiveLaw`, `posteriorGroupPredictiveKernel`,
  `posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveKernel`,
  `posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveLaw`,
  `hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs`.

## Source correspondence

Formalizes Section 3.5 (``, ``,
``, ``) of `arXiv:2103.11407v1`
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

private lemma measurable_smul_dirac_pb {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {c : Ω → ℝ≥0∞} {y : Ω → X} (hc : Measurable c) (hy : Measurable y) :
    Measurable fun ω ↦ c ω • Measure.dirac (y ω) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [smul_apply, smul_eq_mul]
    exact hc.mul ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hy))

private lemma measurable_sum_range_fun_pb {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    [AddCommMonoid G] [MeasurableAdd₂ G] {N : Ω → ℕ} (hN : Measurable N)
    {g : ℕ → Ω → G} (hg : ∀ k, Measurable (g k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω), g k ω :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × Ω ↦ ∑ k ∈ Finset.range p.1, g k p.2) fun n ↦ by
    dsimp only; exact Finset.measurable_sum (Finset.range n) fun k _ ↦ hg k).comp
    (hN.prodMk measurable_id)

private lemma measurable_sum_range_dirac_pb {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {N : Ω → ℕ} (hN : Measurable N) {M : Ω → ℕ → ℕ} (hM : ∀ k, Measurable (M · k))
    {A : Ω → ℕ → ℕ → ℝ≥0} (hA : ∀ k l, Measurable (A · k l))
    {Y : Ω → ℕ → X} (hY : ∀ k, Measurable (Y · k)) :
    Measurable fun ω ↦ ∑ k ∈ Finset.range (N ω),
      (∑ l ∈ Finset.range (M ω k), (A ω k l : ℝ≥0∞)) • Measure.dirac (Y ω k) :=
  measurable_sum_range_fun_pb hN fun k ↦ measurable_smul_dirac_pb
    (measurable_sum_range_fun_pb (hM k) fun l ↦ measurable_coe_nnreal_ennreal.comp (hA k l))
    (hY k)

private lemma measurable_fin_sum_range_dirac_pb {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {r : ℕ} {M : Ω → Fin r → ℕ} (hM : ∀ k, Measurable (M · k))
    {A : Ω → Fin r → ℕ → ℝ≥0} (hA : ∀ k l, Measurable (A · k l))
    {Y : Fin r → X} :
    Measurable fun ω ↦ ∑ k : Fin r,
      (∑ l ∈ Finset.range (M ω k), (A ω k l : ℝ≥0∞)) • Measure.dirac (Y k) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_smul_dirac_pb
      ((measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω ↦ ∑ l ∈ Finset.range q.1, (A q.2 k l : ℝ≥0∞))
        fun m ↦ Finset.measurable_sum (Finset.range m) fun l _ ↦
          measurable_coe_nnreal_ennreal.comp (hA k l)).comp
        ((hM k).prodMk measurable_id))
      measurable_const

private lemma lintegral_finset_sum_measure_pb {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (ν : ι → Measure X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_pow_poissonMeasure_pb (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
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

private lemma lintegral_finset_prod_infinitePi_pb {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ι) {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ z, (∏ i ∈ s, g i (z i)) ∂Measure.infinitePi ν = ∏ i ∈ s, ∫⁻ y, g i y ∂ν i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ (iIndepFun_infinitePi hg)
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hg i)

private lemma lintegral_infinitePi_prod_range_pb {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) {h : ℕ → α → ℝ≥0∞}
    (hh : ∀ l, Measurable (h l)) :
    ∫⁻ z : ℕ → α, (∏ l ∈ Finset.range n, h l (z l)) ∂Measure.infinitePi (fun _ ↦ ν) =
      ∏ l ∈ Finset.range n, ∫⁻ a, h l a ∂ν := by
  simpa using lintegral_finset_prod_infinitePi_pb (fun _ : ℕ ↦ ν) (Finset.range n) hh

private lemma isFiniteMeasure_finset_dirac_pb {X : Type*} [MeasurableSpace X] {r : ℕ}
    (Y : Fin r → X) (L : Fin r → ℝ≥0) :
    IsFiniteMeasure (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) :=
  ⟨by
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.coe_lt_top⟩

private lemma lintegral_univariateTruncMarkMeasure_one_sub_expNeg
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRateStep ν G M ≠ 0) (htop : ibpRateStep ν G M < ∞) (u : ℝ≥0∞) :
    ibpRateStep ν G M * ∫⁻ a : ℝ≥0, (1 - (ENNReal.expNeg ((a : ℝ≥0∞) * u) : ℝ≥0∞))
        ∂univariateTruncMarkMeasure ν G M =
      ∫⁻ s, (1 - ∫⁻ a : ℝ≥0, (ENNReal.expNeg ((a : ℝ≥0∞) * u) : ℝ≥0∞) ∂G s)
        ∂postThinnedLevyMeasure ν G M := by
  let φ : (Fin 1 → ℝ≥0) → ℝ≥0∞ := fun a ↦ 1 - (ENNReal.expNeg ((a 0 : ℝ≥0∞) * u) : ℝ≥0∞)
  have hφ_m : Measurable φ := by fun_prop
  rw [univariateTruncMarkMeasure_def, lintegral_map (by fun_prop) (measurable_pi_apply 0),
    jointTruncMarkMeasure_def, ibpRate_postThinnedLevyMeasure_one, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop.ne, one_mul, activeMarkMeasure_def]
  change (∫⁻ a in activeMarkEvent 1, φ a
    ∂((postThinnedLevyMeasure ν G M).bind (piMarkKernel G 1))) = _
  have hzero : ∫⁻ a in (activeMarkEvent 1)ᶜ, φ a
      ∂((postThinnedLevyMeasure ν G M).bind (piMarkKernel G 1)) = 0 := by
    rw [compl_activeMarkEvent_eq_singleton_zero]
    exact setLIntegral_eq_zero (measurableSet_singleton 0) fun a ha ↦ by
      simp [φ, mem_singleton_iff.mp ha]
  rw [← add_zero (∫⁻ a in activeMarkEvent 1, φ a ∂_), ← hzero,
    lintegral_add_compl φ (measurableSet_activeMarkEvent 1),
    Measure.lintegral_bind (piMarkKernel G 1).measurable.aemeasurable hφ_m.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [piMarkKernel_apply]
  have hle (a : Fin 1 → ℝ≥0) : (ENNReal.expNeg ((a 0 : ℝ≥0∞) * u) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans (by simp))) (ae_of_all _ hle),
    lintegral_const, measure_univ, mul_one]
  congr 1
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ G s) 0).lintegral_comp
    (f := fun b : ℝ≥0 ↦ (ENNReal.expNeg ((b : ℝ≥0∞) * u) : ℝ≥0∞)) (by fun_prop)

/-! ### Section 1: Univariate Mark API, Tilting Identities, and Finite-Atom IBP -/

/-- Whenever `0 < ibpRateStep ν G M < ∞`, `univariateTruncMarkMeasure ν G M` is a probability
measure. -/
theorem isProbabilityMeasure_univariateTruncMarkMeasure
    (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRateStep ν G M ≠ 0) (htop : ibpRateStep ν G M < ∞) :
    IsProbabilityMeasure (univariateTruncMarkMeasure ν G M) := by
  let _ : IsProbabilityMeasure (jointTruncMarkMeasure (postThinnedLevyMeasure ν G M) G 1) :=
    isProbabilityMeasure_jointTruncMarkMeasure
      (by rwa [ibpRate_postThinnedLevyMeasure_one]) (by rwa [ibpRate_postThinnedLevyMeasure_one])
  rw [univariateTruncMarkMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr
    inferInstance

/-- Singleton mass of `univariateTruncMarkMeasure ν G M` at any nonzero mark `a ≠ 0`
(Equation `(3.19)` `generalunivariatetrunc`). -/
theorem univariateTruncMarkMeasure_singleton_of_ne_zero (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) {a : ℝ≥0} (ha : a ≠ 0) :
    univariateTruncMarkMeasure ν G M {a} =
      (ibpRateStep ν G M)⁻¹ * ∫⁻ s, G s {a} ∂postThinnedLevyMeasure ν G M :=
  univariateTruncMarkMeasure_apply_of_notMem_zero ν G M (measurableSet_singleton a) ha.symm

/-- Increment expression `ibpRateStep ν G M = ibpRate ν G (M + 1) - ibpRate ν G M` when
`ibpRate ν G M < ∞`. -/
theorem ibpRateStep_eq_tsub (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (hM : ibpRate ν G M < ∞) :
    ibpRateStep ν G M = ibpRate ν G (M + 1) - ibpRate ν G M := by
  rw [ibpRate_succ, ENNReal.add_sub_cancel_left hM.ne]

/-- Composition of exponential tilting: `tiltedLevyMeasure (tiltedLevyMeasure τ₀ κ) γ =
tiltedLevyMeasure τ₀ (κ + γ)`. -/
theorem tiltedLevyMeasure_add (τ₀ : Measure ℝ≥0) (κ γ : ℝ≥0) :
    tiltedLevyMeasure (tiltedLevyMeasure τ₀ κ) γ = tiltedLevyMeasure τ₀ (κ + γ) := by
  rw [tiltedLevyMeasure_def, tiltedLevyMeasure_def, tiltedLevyMeasure_def,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; funext s; dsimp only [Pi.mul_apply]
  rw [← ENNReal.coe_mul, ← ENNReal.expNeg_add]
  congr 2; push_cast; ring

/-- Finiteness of `mtpTotalRate τ₀ γ` for any `γ : ℝ≥0` from the standard Lévy integrability
condition `∫⁻ s, (1 - exp (-s)) ∂τ₀ < ∞`. -/
theorem mtpTotalRate_lt_top_of_integrable (τ₀ : Measure ℝ≥0)
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞) (γ : ℝ≥0) :
    mtpTotalRate τ₀ γ < ∞ := by
  let n : ℕ := Nat.ceil (γ : ℝ)
  have hle (s : ℝ≥0) : 1 - (ENNReal.expNeg ((γ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) ≤
      (n : ℝ≥0∞) * (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) := by
    have hγn : (γ : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
    have hreal : 1 - Real.exp (-((γ : ℝ) * (s : ℝ))) ≤
        (n : ℝ) * (1 - Real.exp (-(s : ℝ))) := by
      have hexp : Real.exp (-((n : ℝ) * (s : ℝ))) ≤ Real.exp (-((γ : ℝ) * (s : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith [s.coe_nonneg])
      have hgeom : 1 - (Real.exp (-(s : ℝ))) ^ n ≤ (n : ℝ) * (1 - Real.exp (-(s : ℝ))) := by
        rw [← geom_sum_mul_neg (Real.exp (-(s : ℝ))) n]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          linarith [s.coe_nonneg])))
        calc ∑ k ∈ Finset.range n, (Real.exp (-(s : ℝ))) ^ k
            ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
              pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg]))
          _ = (n : ℝ) := by simp
      rw [← Real.exp_nat_mul] at hgeom
      have hmn : (n : ℝ) * -(s : ℝ) = -((n : ℝ) * (s : ℝ)) := by ring
      rw [hmn] at hgeom
      linarith
    have hL : 1 - (ENNReal.expNeg ((γ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-((γ : ℝ) * (s : ℝ)))) := by
      rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    have hR : (n : ℝ≥0∞) * (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) =
        ENNReal.ofReal ((n : ℝ) * (1 - Real.exp (-(s : ℝ)))) := by
      rw [ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [hL, hR]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [mtpTotalRate_def]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hτ₀

/-- Finiteness of `mtpTotalRate (tiltedLevyMeasure τ₀ κ) γ` under standard Lévy integrability
of `τ₀`. -/
theorem mtpTotalRate_tiltedLevyMeasure_lt_top (τ₀ : Measure ℝ≥0)
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞) (κ γ : ℝ≥0) :
    mtpTotalRate (tiltedLevyMeasure τ₀ κ) γ < ∞ := by
  have hle : mtpTotalRate (tiltedLevyMeasure τ₀ κ) γ ≤ mtpTotalRate τ₀ γ := by
    rw [mtpTotalRate_def, mtpTotalRate_def, tiltedLevyMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    exact lintegral_mono fun s ↦ mul_le_of_le_one_left bot_le
      (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
  exact hle.trans_lt (mtpTotalRate_lt_top_of_integrable τ₀ hτ₀ γ)

/-- Almost surely under `posteriorBaseCRMLaw G₀ τ₀ κ Y counts`, the posterior base CRM `B₀` is
a finite measure. -/
theorem ae_isFiniteMeasure_posteriorBaseCRMLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (κ : ℝ≥0) (Y : Fin r → X) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    ∀ᵐ B₀ ∂posteriorBaseCRMLaw G₀ τ₀ κ Y counts, IsFiniteMeasure B₀ := by
  have h_tau : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂tiltedLevyMeasure τ₀ κ < ∞ := by
    simpa [mtpTotalRate_def] using mtpTotalRate_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ 1
  have hm : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
      p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac_pb (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply k).comp measurable_snd)) measurable_const)
  have hmSet : MeasurableSet {B : Measure X | IsFiniteMeasure B} := by
    rw [show {B : Measure X | IsFiniteMeasure B} =
      (fun B : Measure X ↦ B Set.univ) ⁻¹' Iio ∞ from Set.ext fun B ↦ isFiniteMeasure_iff B]
    exact (Measure.measurable_coe MeasurableSet.univ) measurableSet_Iio
  rw [posteriorBaseCRMLaw_def, ae_map_iff hm.aemeasurable hmSet]
  have hfst : ∀ᵐ p : Measure X × (Fin r → ℝ≥0) ∂((crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
      (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k))),
      IsFiniteMeasure p.1 := by
    rw [← ae_map_iff measurable_fst.aemeasurable hmSet]
    change ∀ᵐ B ∂((crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
      (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k))).fst,
      IsFiniteMeasure B
    rw [Measure.fst_prod]
    exact ae_isFiniteMeasure_crmLaw (tiltedLevyMeasure τ₀ κ) G₀ h_tau
  refine hfst.mono fun p hp ↦ ?_
  let _ : IsFiniteMeasure p.1 := hp
  let _ : IsFiniteMeasure (∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)) :=
    isFiniteMeasure_finset_dirac_pb Y p.2
  infer_instance

/-- **Finite-atom single-customer post-thinned IBP representation** (`ibpLaw` form): without
injectivity assumptions on `Y`, drawing a single post-thinned IBP customer over
`∑ k : Fin r, (L k : ℝ≥0∞) • δ_{Y k}` equals summing independent `Poisson(γ * L k)` batches
of i.i.d. `univariateTruncMarkMeasure ν G M` marks at `Y k` (`γ = (ibpRateStep ν G M).toNNReal`).
-/
theorem ibpLaw_finset_dirac_one_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    (Y : Fin r → X) (L : Fin r → ℝ≥0)
    [SigmaFinite (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k))]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRateStep ν G M ≠ 0) (htop : ibpRateStep ν G M < ∞) :
    let γ : ℝ≥0 := (ibpRateStep ν G M).toNNReal
    (ibpLaw (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k))
        (postThinnedLevyMeasure ν G M) G 1).map (fun z ↦ z 0) =
      (Measure.pi fun k : Fin r ↦ (poissonMeasure (γ * L k)).prod
          (Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν G M)).map
        (fun p ↦ ∑ k : Fin r,
          (∑ l ∈ Finset.range (p k).1, ((p k).2 l : ℝ≥0∞)) • Measure.dirac (Y k)) := by
  intro γ
  let B_dir : Measure X := ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)
  let _ : IsFiniteMeasure B_dir := isFiniteMeasure_finset_dirac_pb Y L
  let S := univariateTruncMarkMeasure ν G M
  let _ : IsProbabilityMeasure S := isProbabilityMeasure_univariateTruncMarkMeasure ν G M h0 htop
  let Φ : (Fin r → ℕ × (ℕ → ℝ≥0)) → Measure X := fun p ↦
    ∑ k : Fin r, (∑ l ∈ Finset.range (p k).1, ((p k).2 l : ℝ≥0∞)) • Measure.dirac (Y k)
  have hm_sum (k : Fin r) : Measurable fun q : ℕ × (ℕ → ℝ≥0) ↦
      ∑ l ∈ Finset.range q.1, (q.2 l : ℝ≥0∞) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun l _ ↦ by fun_prop
  have hm_Φ : Measurable Φ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac_pb ((hm_sum k).comp (measurable_pi_apply k)) measurable_const
  let _ : IsProbabilityMeasure ((ibpLaw B_dir (postThinnedLevyMeasure ν G M) G 1).map
      (fun z ↦ z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance
  let _ : IsProbabilityMeasure ((Measure.pi fun k : Fin r ↦ (poissonMeasure (γ * L k)).prod
      (Measure.infinitePi fun _ : ℕ ↦ S)).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hm_Φ.aemeasurable).mpr inferInstance
  refine Measure.map_eq_of_laplaceFunctional_eq
    (measurable_pi_apply (0 : Fin 1)).aemeasurable hm_Φ.aemeasurable fun f hf ↦ ?_
  have hLHS : (ibpLaw B_dir (postThinnedLevyMeasure ν G M) G 1).laplaceFunctional
      (fun z ↦ z 0) f =
      (ENNReal.expNeg (∑ k : Fin r, (L k : ℝ≥0∞) * ∫⁻ s,
        (1 - ∫⁻ b : ℝ≥0, (ENNReal.expNeg ((b : ℝ≥0∞) * f (Y k)) : ℝ≥0∞) ∂G s)
          ∂postThinnedLevyMeasure ν G M) : ℝ≥0∞) := by
    rw [Measure.laplaceFunctional_def]
    have hL := laplaceFunctional_ibpLaw B_dir (postThinnedLevyMeasure ν G M) G 1
      (f := fun _ ↦ f) (fun _ ↦ hf)
    simp only [Fin.sum_univ_one, Fin.prod_univ_one] at hL
    rw [hL, lintegral_finset_sum_measure_pb]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm_x : Measurable fun x : X ↦
        ∫⁻ s, (1 - ∫⁻ b : ℝ≥0, (ENNReal.expNeg ((b : ℝ≥0∞) * f x) : ℝ≥0∞) ∂G s)
          ∂postThinnedLevyMeasure ν G M :=
      (measurable_const.sub ((show Measurable fun r : (X × ℝ≥0) × ℝ≥0 ↦
        (ENNReal.expNeg ((r.2 : ℝ≥0∞) * f r.1.1) : ℝ≥0∞) by
        fun_prop).lintegral_kernel_prod_right'
        (κ := G.comap Prod.snd measurable_snd))).lintegral_prod_right'
    rw [lintegral_smul_measure, lintegral_dirac' _ hm_x, smul_eq_mul]
  have hRHS : (Measure.pi fun k : Fin r ↦ (poissonMeasure (γ * L k)).prod
      (Measure.infinitePi fun _ : ℕ ↦ S)).laplaceFunctional Φ f =
      (ENNReal.expNeg (∑ k : Fin r, (L k : ℝ≥0∞) * ∫⁻ s,
        (1 - ∫⁻ b : ℝ≥0, (ENNReal.expNeg ((b : ℝ≥0∞) * f (Y k)) : ℝ≥0∞) ∂G s)
          ∂postThinnedLevyMeasure ν G M) : ℝ≥0∞) := by
    rw [Measure.laplaceFunctional_def]
    have hlin (p : Fin r → ℕ × (ℕ → ℝ≥0)) : (ENNReal.expNeg (∫⁻ x, f x ∂Φ p) : ℝ≥0∞) =
        ∏ k : Fin r, (ENNReal.expNeg
          ((∑ l ∈ Finset.range (p k).1, ((p k).2 l : ℝ≥0∞)) * f (Y k)) : ℝ≥0∞) := by
      dsimp only [Φ]
      rw [lintegral_finset_sum_measure_pb]
      simp_rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]
      rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hlin]
    have hm_k (k : Fin r) : Measurable fun q : ℕ × (ℕ → ℝ≥0) ↦
        (ENNReal.expNeg ((∑ l ∈ Finset.range q.1, (q.2 l : ℝ≥0∞)) * f (Y k)) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((hm_sum k).mul_const _))
    rw [lintegral_pi_prod_of_isProbabilityMeasure _ hm_k]
    conv_rhs => rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    let u_k : ℝ≥0∞ := ∫⁻ b : ℝ≥0, (ENNReal.expNeg ((b : ℝ≥0∞) * f (Y k)) : ℝ≥0∞) ∂S
    have hu_le : u_k ≤ 1 :=
      (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans (by simp)
    have hm_n (q : ℕ × (ℕ → ℝ≥0)) :
        (ENNReal.expNeg ((∑ l ∈ Finset.range q.1, (q.2 l : ℝ≥0∞)) * f (Y k)) : ℝ≥0∞) =
          ∏ l ∈ Finset.range q.1, (ENNReal.expNeg ((q.2 l : ℝ≥0∞) * f (Y k)) : ℝ≥0∞) := by
      rw [Finset.sum_mul, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    simp_rw [hm_n]
    have hm_n_prod : Measurable fun q : ℕ × (ℕ → ℝ≥0) ↦
        ∏ l ∈ Finset.range q.1, (ENNReal.expNeg ((q.2 l : ℝ≥0∞) * f (Y k)) : ℝ≥0∞) :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_prod (Finset.range n) fun l _ ↦ by fun_prop
    rw [lintegral_prod _ hm_n_prod.aemeasurable]
    have hinner (n : ℕ) :
        ∫⁻ a : ℕ → ℝ≥0, ∏ l ∈ Finset.range n, (ENNReal.expNeg ((a l : ℝ≥0∞) * f (Y k)) : ℝ≥0∞)
          ∂Measure.infinitePi (fun _ : ℕ ↦ S) = u_k ^ n := by
      rw [lintegral_infinitePi_prod_range_pb S n
        (h := fun _ (b : ℝ≥0) ↦ (ENNReal.expNeg ((b : ℝ≥0∞) * f (Y k)) : ℝ≥0∞))
        fun _ ↦ by fun_prop, Finset.prod_const, Finset.card_range]
    simp_rw [hinner]
    rw [lintegral_pow_poissonMeasure_pb (γ * L k) hu_le]
    congr 2
    have h1u : 1 - u_k = ∫⁻ b : ℝ≥0, (1 - (ENNReal.expNeg ((b : ℝ≥0∞) * f (Y k)) : ℝ≥0∞)) ∂S := by
      dsimp only [u_k]
      rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hu_le)
        (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
        lintegral_const, measure_univ, mul_one]
    rw [ENNReal.coe_mul, h1u, mul_comm (γ : ℝ≥0∞), mul_assoc, ENNReal.coe_toNNReal htop.ne,
      lintegral_univariateTruncMarkMeasure_one_sub_expNeg ν G M h0 htop (f (Y k))]
  rw [hLHS, hRHS]

/-- Kernel-form counterpart of `ibpLaw_finset_dirac_one_eq` avoiding `[SigmaFinite]` on the
finite atom sum. -/
theorem ibpKernel_finset_dirac_one_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    (Y : Fin r → X) (L : Fin r → ℝ≥0)
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ)
    (h0 : ibpRateStep ν G M ≠ 0) (htop : ibpRateStep ν G M < ∞) :
    let γ : ℝ≥0 := (ibpRateStep ν G M).toNNReal
    (ibpKernel (postThinnedLevyMeasure ν G M) G 1
        (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k))).map (fun z ↦ z 0) =
      (Measure.pi fun k : Fin r ↦ (poissonMeasure (γ * L k)).prod
          (Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν G M)).map
        (fun p ↦ ∑ k : Fin r,
          (∑ l ∈ Finset.range (p k).1, ((p k).2 l : ℝ≥0∞)) • Measure.dirac (Y k)) := by
  let _ : IsFiniteMeasure (∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)) :=
    isFiniteMeasure_finset_dirac_pb Y L
  rw [ibpKernel_apply_of_isFiniteMeasure]
  exact ibpLaw_finset_dirac_one_eq Y L ν G M h0 htop

private def splitNatEquiv (r : ℕ) : Fin r ⊕ ℕ ≃ ℕ where
  toFun s := match s with
    | .inl k => k.val
    | .inr k => k + r
  invFun n := if h : n < r then .inl ⟨n, h⟩ else .inr (n - r)
  left_inv s := by
    rcases s with k | k
    · simp [k.isLt]
    · simp [show ¬(k + r < r) by omega]
  right_inv n := by
    by_cases h : n < r
    · simp [h]
    · simp [h]; omega

private def sumArrowMeasEquiv (r : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin r ⊕ ℕ → α) ≃ᵐ (Fin r → α) × (ℕ → α) where
  toFun f := (fun k ↦ f (.inl k), fun k ↦ f (.inr k))
  invFun p := Sum.elim p.1 p.2
  left_inv f := by funext x; rcases x with k | k <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl k)).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inr k))
  measurable_invFun := measurable_pi_iff.mpr fun x ↦ by
    rcases x with k | k
    · exact (measurable_pi_apply k).comp measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd

/-- Splitting an i.i.d. sequence `ℕ → α` into `(fun k : Fin r ↦ A k.val, fun k : ℕ ↦ A (k + r))`
is measure-preserving onto `(Measure.pi fun _ : Fin r ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)`.
-/
theorem infinitePi_split_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (r : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun A ↦ (fun k : Fin r ↦ A k.val, fun k : ℕ ↦ A (k + r))) =
      (Measure.pi fun _ : Fin r ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  classical
  let e : Fin r ⊕ ℕ ≃ ℕ := splitNatEquiv r
  let P : Measure ((Fin r → α) × (ℕ → α)) :=
    (Measure.pi fun _ : Fin r ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)
  let sA := sumArrowMeasEquiv r α
  have hP_map : P.map sA.symm = Measure.infinitePi fun _ : Fin r ⊕ ℕ ↦ μ := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hsA_symm (p : (Fin r → α) × (ℕ → α)) : sA.symm p = Sum.elim p.1 p.2 := rfl
    let s1 : Finset (Fin r) := Finset.univ.filter (fun k ↦ Sum.inl k ∈ s)
    let s2 : Finset ℕ := s.preimage Sum.inr (fun a _ b _ h ↦ Sum.inr.inj h)
    have hpre : sA.symm ⁻¹' Set.pi (s : Set (Fin r ⊕ ℕ)) t =
        (Set.pi (s1 : Set (Fin r)) (fun k ↦ t (.inl k))) ×ˢ
          (Set.pi (s2 : Set ℕ) (fun k ↦ t (.inr k))) := by
      ext p
      simp only [mem_preimage, hsA_symm, mem_prod, Set.mem_pi, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, s1, s2]
      constructor
      · intro hp
        exact ⟨fun k hk ↦ hp (.inl k) hk, fun k hk ↦ hp (.inr k) (Finset.mem_preimage.mp hk)⟩
      · intro ⟨h1, h2⟩ x hx
        rcases x with k | k
        · exact h1 k hx
        · exact h2 k (Finset.mem_preimage.mpr hx)
    have heval1 : (Measure.pi fun _ : Fin r ↦ μ)
        (Set.pi (s1 : Set (Fin r)) (fun k ↦ t (.inl k))) =
        ∏ k ∈ s1, μ (t (.inl k)) := by
      rw [← Measure.infinitePi_eq_pi (fun _ : Fin r ↦ μ),
        Measure.infinitePi_pi (fun _ : Fin r ↦ μ) (fun k _ ↦ ht (.inl k))]
    have heval2 : (Measure.infinitePi fun _ : ℕ ↦ μ)
        (Set.pi (s2 : Set ℕ) (fun k ↦ t (.inr k))) =
        ∏ k ∈ s2, μ (t (.inr k)) :=
      Measure.infinitePi_pi (fun _ : ℕ ↦ μ) fun k _ ↦ ht (.inr k)
    have hsplit_s : s = s1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        s2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; rcases x with k | k
      · simp [s1]
      · simp [s2]
    have hdisj_s : Disjoint (s1.map ⟨Sum.inl, Sum.inl_injective⟩)
        (s2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨k2, _, h⟩
      simp at h
    rw [Measure.map_apply sA.symm.measurable (MeasurableSet.pi (Finset.countable_toSet s)
      fun i _ ↦ ht i), hpre, Measure.prod_prod, heval1, heval2]
    conv_rhs => rw [hsplit_s, Finset.prod_union hdisj_s, Finset.prod_map, Finset.prod_map]
    rfl
  have hreidx : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun A (x : Fin r ⊕ ℕ) ↦ A (e x)) =
      Measure.infinitePi fun _ : Fin r ⊕ ℕ ↦ μ := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hm_re : Measurable fun (A : ℕ → α) (x : Fin r ⊕ ℕ) ↦ A (e x) :=
      measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (e x)
    let t' : ℕ → Set α := fun n ↦ t (e.symm n)
    have hpre : (fun (A : ℕ → α) (x : Fin r ⊕ ℕ) ↦ A (e x)) ⁻¹' Set.pi (s : Set (Fin r ⊕ ℕ)) t =
        Set.pi ((s.map e.toEmbedding : Finset ℕ) : Set ℕ) t' := by
      ext A
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
        Equiv.toEmbedding_apply, forall_exists_index, and_imp, t']
      exact ⟨fun h _ x hx he ↦ he ▸ by simpa using h x hx,
        fun h x hx ↦ by simpa using h (e x) x hx rfl⟩
    rw [Measure.map_apply hm_re (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i),
      hpre, Measure.infinitePi_pi _ fun n _ ↦ ht (e.symm n), Finset.prod_map]
    exact Finset.prod_congr rfl fun x _ ↦ by dsimp [t']; simp only [Equiv.symm_apply_apply]
  have hcomp : (fun A : ℕ → α ↦ (fun k : Fin r ↦ A k.val, fun k : ℕ ↦ A (k + r))) =
      (sA : (Fin r ⊕ ℕ → α) → (Fin r → α) × (ℕ → α)) ∘
        (fun A (x : Fin r ⊕ ℕ) ↦ A (e x)) := rfl
  have hm_re : Measurable fun (A : ℕ → α) (x : Fin r ⊕ ℕ) ↦ A (e x) :=
    measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (e x)
  rw [hcomp, ← Measure.map_map sA.measurable hm_re, hreidx, ← hP_map,
    Measure.map_map sA.measurable sA.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  rfl

/-! ### Section 2: Posterior Predictive Distributions (Proposition 3.5 & Corollary 3.3) -/

/-- Predictive law of the novel + unobserved-jump component `\hat{Z}_j | obs` in Proposition 3.5
(`(3.21)` ``). -/
def hatZPredictiveLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j]
    (G_j : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_j] (M_j : ℕ)
    (counts : Fin r → ℕ) (Y : Fin r → X) : Measure (Measure X) :=
  (posteriorBaseCRMLaw G₀ τ₀ κ Y counts).bind
    (fun B₀ ↦ (ibpKernel (postThinnedLevyMeasure ν_j G_j M_j) G_j 1 B₀).map (fun z ↦ z 0))

/-- Defining equation for `hatZPredictiveLaw`. -/
theorem hatZPredictiveLaw_def {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j]
    (G_j : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_j] (M_j : ℕ)
    (counts : Fin r → ℕ) (Y : Fin r → X) :
    hatZPredictiveLaw G₀ τ₀ κ ν_j G_j M_j counts Y =
      (posteriorBaseCRMLaw G₀ τ₀ κ Y counts).bind
        (fun B₀ ↦ (ibpKernel (postThinnedLevyMeasure ν_j G_j M_j) G_j 1 B₀).map
          (fun z ↦ z 0)) := (rfl)

/-- Every `hatZPredictiveLaw` is a probability measure whenever each active base jump posterior
measure is a probability measure. -/
instance isProbabilityMeasure_hatZPredictiveLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j]
    (G_j : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_j] (M_j : ℕ)
    (counts : Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    IsProbabilityMeasure (hatZPredictiveLaw G₀ τ₀ κ ν_j G_j M_j counts Y) := by
  have _ := isProbabilityMeasure_posteriorBaseCRMLaw G₀ τ₀ κ Y counts
  have hm : Measurable fun B₀ : Measure X ↦
      (ibpKernel (postThinnedLevyMeasure ν_j G_j M_j) G_j 1 B₀).map (fun z ↦ z 0) :=
    (Measure.measurable_map _ (measurable_pi_apply (0 : Fin 1))).comp
      (ibpKernel (X := X) (postThinnedLevyMeasure ν_j G_j M_j) G_j 1).measurable
  have hprob : ∀ᵐ B₀ ∂posteriorBaseCRMLaw G₀ τ₀ κ Y counts, IsProbabilityMeasure
      ((ibpKernel (postThinnedLevyMeasure ν_j G_j M_j) G_j 1 B₀).map (fun z ↦ z 0)) :=
    ae_of_all _ fun _ ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
        inferInstance
  rw [hatZPredictiveLaw_def]
  exact isProbabilityMeasure_bind hm.aemeasurable hprob

/-- Posterior predictive law of `Z_{j₀}^{(M_{j₀} + 1)} | (Y, n, a)` (Proposition 3.5, Equation
`(3.20)` ``). -/
def posteriorGroupPredictiveLaw {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) : Measure (Measure X) :=
  let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
  let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
  ((hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (G j₀) (M j₀) counts Y).prod
    (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦
      (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀))).map
    fun q ↦ q.1 + ∑ k : Fin r, (∑ l : Fin (n j₀ k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k)

/-- Defining equation for `posteriorGroupPredictiveLaw`. -/
theorem posteriorGroupPredictiveLaw_def {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y a =
      let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
      let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
      ((hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (G j₀) (M j₀) counts Y).prod
        (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦
          (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀))).map
        fun q ↦ q.1 + ∑ k : Fin r,
          (∑ l : Fin (n j₀ k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k) := (rfl)

/-- Every `posteriorGroupPredictiveLaw` is a probability measure whenever each active base jump
posterior measure is a probability measure. -/
instance isProbabilityMeasure_posteriorGroupPredictiveLaw {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    IsProbabilityMeasure (posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y a) := by
  have hm : Measurable fun q : Measure X × (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0) ↦
      q.1 + ∑ k : Fin r, (∑ l : Fin (n j₀ k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac_pb (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply l).comp
          ((measurable_pi_apply k).comp measurable_snd))) measurable_const)
  rw [posteriorGroupPredictiveLaw_def]
  have _ (k : Fin r) (l : Fin (n j₀ k)) : IsProbabilityMeasure
      ((groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀)) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (G j₀).measurable.aemeasurable]; simp⟩
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Giry-measurable Markov kernel mapping `(Y, a)` to `posteriorGroupPredictiveLaw`. -/
def posteriorGroupPredictiveKernel {X : Type*} [MeasurableSpace X] {J r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    Kernel ((Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0))
      (Measure X) where
  toFun p := posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n p.1 p.2
  measurable' := by
    let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
    let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
    let Obs := (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    let Lat := Measure X × (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0)
    let K_ibp : Kernel (Measure X) (Measure X) :=
      (ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1).map (fun z ↦ z 0)
    let K_hat : Kernel Obs (Measure X) :=
      (K_ibp.comp (posteriorBaseCRMKernel G₀ τ₀ κ counts)).comap Prod.fst measurable_fst
    let K_A : Kernel Obs (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0) :=
      (piMarkovKernel fun k : Fin r ↦ piMarkovKernel fun l : Fin (n j₀ k) ↦
        ((G j₀).comp (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀))).comap
          (fun a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0 ↦ a j₀ k l)
          ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
            (measurable_pi_apply j₀)))).comap Prod.snd measurable_snd
    let Φ : Obs × Lat → Measure X := fun q ↦
      q.2.1 + ∑ k : Fin r, (∑ l : Fin (n j₀ k), (q.2.2 k l : ℝ≥0∞)) • Measure.dirac (q.1.1 k)
    have hΦ : Measurable Φ :=
      (measurable_fst.comp measurable_snd).add (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_smul_dirac_pb (Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply l).comp
            ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (p : Obs) : posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n p.1 p.2 S =
        ∫⁻ q, S.indicator 1 (Φ (p, q)) ∂((K_hat ×ₖ K_A) p) := by
      have hK : (K_hat ×ₖ K_A) p =
          (hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (G j₀) (M j₀) counts p.1).prod
            (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦
              (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (p.2 j₀ k l)).bind (G j₀)) := by
        rw [Kernel.prod_apply]
        congr 1
        · dsimp only [K_hat, K_ibp]
          rw [Kernel.comap_apply, Kernel.comp_apply, posteriorBaseCRMKernel_apply,
            hatZPredictiveLaw_def]
          refine Measure.bind_congr_right (ae_of_all _ fun B₀ ↦ ?_)
          exact Kernel.map_apply (ibpKernel (X := X) (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀))
            (G j₀) 1) (measurable_pi_apply (0 : Fin 1)) B₀
        · dsimp only [K_A]
          rw [Kernel.comap_apply]
          simp [piMarkovKernel_apply, Kernel.comp_apply]
      have hfp : Measurable (Φ ∘ Prod.mk p) := hΦ.comp measurable_prodMk_left
      change ((hatZPredictiveLaw G₀ τ₀ κ (ν j₀) (G j₀) (M j₀) counts p.1).prod
        (Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦
          (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (p.2 j₀ k l)).bind (G j₀))).map
        (Φ ∘ Prod.mk p) S = _
      rw [← hK, Measure.map_apply hfp hS, ← lintegral_indicator_one (hfp hS)]
      rfl
    simp_rw [heq]
    exact ((measurable_const.indicator hS).comp hΦ).lintegral_kernel_prod_right'

/-- Evaluation of `posteriorGroupPredictiveKernel`. -/
@[simp, grind =] theorem posteriorGroupPredictiveKernel_apply {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))]
    (p : (Fin r → X) × (∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)) :
    posteriorGroupPredictiveKernel G₀ τ₀ ν G M j₀ n p =
      posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n p.1 p.2 := (rfl)

/-- `posteriorGroupPredictiveKernel` is a Markov kernel. -/
instance isMarkovKernel_posteriorGroupPredictiveKernel {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ)
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    IsMarkovKernel (posteriorGroupPredictiveKernel G₀ τ₀ ν G M j₀ n) :=
  ⟨fun p ↦ by rw [posteriorGroupPredictiveKernel_apply]; infer_instance⟩

private lemma bind_prod_const_pb {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ] (K : Kernel α β)
    [IsMarkovKernel K] (ν : Measure γ) [IsProbabilityMeasure ν] :
    (μ.bind K).prod ν = μ.bind fun b ↦ (K b).prod ν := by
  let K_prod : Kernel α (β × γ) := K ×ₖ Kernel.const α ν
  have hK (b : α) : K_prod b = (K b).prod ν := Kernel.prod_apply K (Kernel.const α ν) b
  have hbind : μ.bind (fun b ↦ (K b).prod ν) = μ.bind K_prod := by
    congr 1; funext b; exact (hK b).symm
  rw [hbind]
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) K_prod.measurable.aemeasurable,
    Measure.bind_apply hs K.measurable.aemeasurable]
  simp_rw [hK, Measure.prod_prod]
  have hmK : Measurable fun a ↦ K a s := (Measure.measurable_coe hs).comp K.measurable
  exact lintegral_mul_const (μ := μ) (ν t) hmK

private lemma bind_prod_kernel_map_pb {α₁ α₂ β₁ β₂ δ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂] [MeasurableSpace δ]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (K₁ : Kernel α₁ β₁) (K₂ : Kernel α₂ β₂) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {Φ : β₁ × β₂ → δ} (hΦ : Measurable Φ) :
    ((μ₁.bind K₁).prod (μ₂.bind K₂)).map Φ =
      (μ₁.prod μ₂).bind fun p ↦ ((K₁ p.1).prod (K₂ p.2)).map Φ := by
  let K_pair : Kernel (α₁ × α₂) (β₁ × β₂) :=
    (K₁.comap Prod.fst measurable_fst) ×ₖ (K₂.comap Prod.snd measurable_snd)
  have hK (p : α₁ × α₂) : K_pair p = (K₁ p.1).prod (K₂ p.2) := by
    simp [K_pair, Kernel.prod_apply]
  have hprod : (μ₁.bind K₁).prod (μ₂.bind K₂) = (μ₁.prod μ₂).bind K_pair := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) K_pair.measurable.aemeasurable,
      Measure.bind_apply hs K₁.measurable.aemeasurable,
      Measure.bind_apply ht K₂.measurable.aemeasurable]
    simp_rw [hK, Measure.prod_prod]
    exact lintegral_prod_mul (μ := μ₁) (ν := μ₂) (f := fun x₁ ↦ K₁ x₁ s) (g := fun x₂ ↦ K₂ x₂ t)
      ((Measure.measurable_coe hs).comp K₁.measurable).aemeasurable
      ((Measure.measurable_coe ht).comp K₂.measurable).aemeasurable
  rw [hprod, Measure.map_bind K_pair.measurable.aemeasurable hΦ.aemeasurable]
  congr 1; funext p; rw [hK]

private lemma bind_pi_eq_pi_bind_pb {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (K : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (K i)] :
    (Measure.pi μ).bind (fun x ↦ Measure.pi fun i ↦ K i (x i)) =
      Measure.pi fun i ↦ (μ i).bind (K i) := by
  let K_pi : Kernel (∀ i, α i) (∀ i, β i) :=
    piMarkovKernel fun i ↦ (K i).comap (fun x : ∀ j, α j ↦ x i) (measurable_pi_apply i)
  have hK (x : ∀ i, α i) : K_pi x = Measure.pi fun i ↦ K i (x i) := by
    simp [K_pi, piMarkovKernel_apply]
  have _ (i : ι) : IsProbabilityMeasure ((μ i).bind (K i)) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (K i).measurable.aemeasurable]; simp⟩
  rw [show (fun x ↦ Measure.pi fun i ↦ K i (x i)) = K_pi from by funext x; exact (hK x).symm]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.bind_apply (.univ_pi hs) K_pi.measurable.aemeasurable]
  simp_rw [hK, Measure.pi_pi, Measure.bind_apply (hs _) (K _).measurable.aemeasurable]
  exact lintegral_pi_prod_of_isProbabilityMeasure μ fun i ↦
    (Measure.measurable_coe (hs i)).comp (K i).measurable

private lemma pi_prod_equiv_pb {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (μ i).prod (ν i) := by
  have hm : Measurable fun (p : (∀ i, α i) × (∀ i, β i)) i ↦ (p.1 i, p.2 i) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm (.univ_pi hs)]
  have hpre : (fun (p : (∀ i, α i) × (∀ i, β i)) i ↦ (p.1 i, p.2 i)) ⁻¹' Set.univ.pi s =
      {p | ∀ i, (p.1 i, p.2 i) ∈ s i} := by
    ext p; simp
  have hs_meas : MeasurableSet {p : (∀ i, α i) × (∀ i, β i) | ∀ i, (p.1 i, p.2 i) ∈ s i} := by
    rw [show {p : (∀ i, α i) × (∀ i, β i) | ∀ i, (p.1 i, p.2 i) ∈ s i} =
        ⋂ i, (fun p : (∀ i, α i) × (∀ i, β i) ↦ (p.1 i, p.2 i)) ⁻¹' s i from by ext p; simp]
    exact MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i).comp hm) (hs i)
  rw [hpre, ← lintegral_indicator_one hs_meas]
  have hind (p : (∀ i, α i) × (∀ i, β i)) :
      ({q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ s i}.indicator
        (1 : (∀ i, α i) × (∀ i, β i) → ℝ≥0∞) p) =
        ∏ i : ι, (s i).indicator (1 : α i × β i → ℝ≥0∞) (p.1 i, p.2 i) := by
    by_cases hp : ∀ i, (p.1 i, p.2 i) ∈ s i
    · rw [indicator_of_mem hp, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by rw [indicator_of_mem (hp i), Pi.one_apply]).symm
    · rw [indicator_of_notMem hp]
      push Not at hp; rcases hp with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [indicator_of_notMem hi₀])).symm
  simp_rw [hind]
  have hm_prod : Measurable fun p : (∀ i, α i) × (∀ i, β i) ↦
      ∏ i : ι, (s i).indicator (1 : α i × β i → ℝ≥0∞) (p.1 i, p.2 i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_const.indicator (hs i)).comp ((measurable_pi_apply i).comp hm)
  rw [lintegral_prod _ hm_prod.aemeasurable]
  have hinner (x : ∀ i, α i) :
      ∫⁻ y : ∀ i, β i, ∏ i : ι, (s i).indicator (1 : α i × β i → ℝ≥0∞) (x i, y i) ∂Measure.pi ν =
        ∏ i : ι, ν i (Prod.mk (x i) ⁻¹' s i) := by
    rw [lintegral_pi_prod_of_isProbabilityMeasure ν
      (g := fun i z ↦ (s i).indicator (1 : α i × β i → ℝ≥0∞) (x i, z))
      fun i ↦ (measurable_const.indicator (hs i)).comp (measurable_const.prodMk measurable_id)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (fun z ↦ (s i).indicator (1 : α i × β i → ℝ≥0∞) (x i, z)) =
        (Prod.mk (x i) ⁻¹' s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) from funext fun z ↦ by
          by_cases hz : (x i, z) ∈ s i <;> simp [hz]]
    change ∫⁻ y, (Prod.mk (x i) ⁻¹' s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν i = _
    rw [lintegral_indicator ((hs i).preimage measurable_prodMk_left) (fun _ ↦ (1 : ℝ≥0∞)),
      setLIntegral_one]
  simp_rw [hinner]
  rw [lintegral_pi_prod_of_isProbabilityMeasure μ
    (g := fun i x ↦ ν i (Prod.mk x ⁻¹' s i))
    fun i ↦ measurable_measure_prodMk_left (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.prod_apply (hs i)]

private lemma map_prodProd_reassoc_pb {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β)
    (μc : Measure γ) (μd : Measure δ) [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    ((μa.prod μb).prod (μc.prod μd)).map (fun p ↦ (p.1.1, (p.2.1, (p.2.2, p.1.2)))) =
      μa.prod (μc.prod (μd.prod μb)) := by
  have h1 : ((μa.prod μb).prod (μc.prod μd)).map MeasurableEquiv.prodAssoc =
      μa.prod (μb.prod (μc.prod μd)) :=
    (measurePreserving_prodAssoc μa μb (μc.prod μd)).map_eq
  have h2 : (μa.prod (μb.prod (μc.prod μd))).map (Prod.map id Prod.swap) =
      μa.prod ((μc.prod μd).prod μb) := by
    rw [← Measure.map_prod_map μa (μb.prod (μc.prod μd)) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  have h3 : (μa.prod ((μc.prod μd).prod μb)).map (Prod.map id MeasurableEquiv.prodAssoc) =
      μa.prod (μc.prod (μd.prod μb)) := by
    rw [← Measure.map_prod_map μa ((μc.prod μd).prod μb) measurable_id
        MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id, (measurePreserving_prodAssoc μc μd μb).map_eq]
  have hcomp : (fun p : (α × β) × (γ × δ) ↦ (p.1.1, (p.2.1, (p.2.2, p.1.2)))) =
      (Prod.map id (⇑(MeasurableEquiv.prodAssoc : (γ × δ) × β ≃ᵐ γ × δ × β))) ∘
        ((Prod.map id Prod.swap) ∘
          (⇑(MeasurableEquiv.prodAssoc : (α × β) × (γ × δ) ≃ᵐ α × β × (γ × δ)))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable)
      ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable),
    ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
    h1, h2, h3]

/-- **Proposition 3.5 Equation `(3.20)` (``, kernel form)**: mixing
`singleGroupPredictiveKernel` against `posteriorBaseCRMLaw` yields `posteriorGroupPredictiveLaw`
for any flattening equivalence `e : (Σ k : Fin r, Fin (n j₀ k)) ≃ Fin (∑ k, n j₀ k)`. -/
theorem posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveKernel {X : Type*}
    [MeasurableSpace X] {J r : ℕ} (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0)
    [SigmaFinite τ₀] (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    (e : (Σ k : Fin r, Fin (n j₀ k)) ≃ Fin (∑ k, n j₀ k))
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y a =
      (posteriorBaseCRMLaw G₀ τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) Y
          (fun k ↦ ∑ l, n l k)).bind
        (fun B₀ ↦ singleGroupPredictiveKernel (ν j₀) (G j₀) (M j₀) (∑ k, n j₀ k)
          (B₀, fun ℓ ↦ (Y (e.symm ℓ).1, a j₀ (e.symm ℓ).1 (e.symm ℓ).2))) := by
  let κ : ℝ≥0 := ∑ l : Fin J, (ibpRate (ν l) (G l) (M l)).toNNReal
  let counts : Fin r → ℕ := fun k ↦ ∑ l : Fin J, n l k
  let K_ibp : Kernel (Measure X) (Measure X) :=
    (ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1).map (fun z ↦ z 0)
  have _ : IsMarkovKernel K_ibp := ⟨fun B₀ ↦ by
    dsimp only [K_ibp]; rw [Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1))]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance⟩
  let K_post (k : Fin r) (l : Fin (n j₀ k)) : Measure ℝ≥0 :=
    (groupJumpPosteriorKernel (ν j₀) (G j₀) (M j₀) (a j₀ k l)).bind (G j₀)
  have _ (k : Fin r) (l : Fin (n j₀ k)) : IsProbabilityMeasure (K_post k l) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (G j₀).measurable.aemeasurable]; simp⟩
  let Q_flat : Measure (Fin (∑ k, n j₀ k) → ℝ≥0) :=
    Measure.pi fun ℓ ↦ K_post (e.symm ℓ).1 (e.symm ℓ).2
  let Q_nest : Measure (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0) :=
    Measure.pi fun k : Fin r ↦ Measure.pi fun l : Fin (n j₀ k) ↦ K_post k l
  let split_e : (Fin (∑ k, n j₀ k) → ℝ≥0) → (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0) :=
    fun q k l ↦ q (e ⟨k, l⟩)
  have hm_split : Measurable split_e :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (e ⟨k, l⟩)
  have hQ_eq : Q_flat.map split_e = Q_nest := by
    have hcomp_s : split_e =
        (⇑(MeasurableEquiv.piCurry fun (k : Fin r) (_ : Fin (n j₀ k)) ↦ ℝ≥0)) ∘
          (⇑(MeasurableEquiv.piCongrLeft (fun _ : Σ k : Fin r, Fin (n j₀ k) ↦ ℝ≥0) e.symm)) := by
      funext q k l
      rw [Function.comp_apply, MeasurableEquiv.piCurry_apply, MeasurableEquiv.coe_piCongrLeft]
      dsimp only [Sigma.curry, split_e]
      rw [Equiv.piCongrLeft_apply]
      simp
    have he_map : Q_flat.map
        (⇑(MeasurableEquiv.piCongrLeft (fun _ : Σ k : Fin r, Fin (n j₀ k) ↦ ℝ≥0) e.symm)) =
        Measure.pi fun p : Σ k : Fin r, Fin (n j₀ k) ↦ K_post p.1 p.2 :=
      (measurePreserving_piCongrLeft (fun p : Σ k : Fin r, Fin (n j₀ k) ↦ K_post p.1 p.2)
        e.symm).map_eq
    rw [hcomp_s, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable
        (MeasurableEquiv.piCongrLeft _ e.symm).measurable,
      he_map, (TauCeti.measurePreserving_piCurry K_post).map_eq]
  let P_base := posteriorBaseCRMLaw G₀ τ₀ κ Y counts
  let Φ_nest : Measure X × (∀ k : Fin r, Fin (n j₀ k) → ℝ≥0) → Measure X := fun q ↦
    q.1 + ∑ k : Fin r, (∑ l : Fin (n j₀ k), (q.2 k l : ℝ≥0∞)) • Measure.dirac (Y k)
  let Φ_flat : Measure X × (Fin (∑ k, n j₀ k) → ℝ≥0) → Measure X := fun q ↦
    q.1 + ∑ ℓ : Fin (∑ k, n j₀ k), (q.2 ℓ : ℝ≥0∞) • Measure.dirac (Y (e.symm ℓ).1)
  have hm_nest : Measurable Φ_nest :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_smul_dirac_pb (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply l).comp
          ((measurable_pi_apply k).comp measurable_snd))) measurable_const)
  have hm_flat : Measurable Φ_flat :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun ℓ _ ↦
      measurable_smul_dirac_pb (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply ℓ).comp measurable_snd)) measurable_const)
  have hΦ_comp : Φ_nest ∘ Prod.map id split_e = Φ_flat := by
    funext ⟨q₁, q₂⟩
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, Φ_nest, Φ_flat, split_e]
    congr 1
    have hsmul (k : Fin r) : (∑ l : Fin (n j₀ k), (q₂ (e ⟨k, l⟩) : ℝ≥0∞)) • Measure.dirac (Y k) =
        ∑ l : Fin (n j₀ k), (q₂ (e ⟨k, l⟩) : ℝ≥0∞) • Measure.dirac (Y k) := by
      classical
      induction (Finset.univ : Finset (Fin (n j₀ k))) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact Measure.ext fun B _ ↦ by simp only [add_apply, smul_apply, smul_eq_mul, add_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ hsmul k,
      ← Fintype.sum_sigma (f := fun p : Σ k : Fin r, Fin (n j₀ k) ↦
        (q₂ (e p) : ℝ≥0∞) • Measure.dirac (Y p.1))]
    exact Fintype.sum_equiv e _ _ fun p ↦ by rw [Equiv.symm_apply_apply]
  have hsingle_eq (B₀ : Measure X) :
      ((K_ibp B₀).prod Q_nest).map Φ_nest =
        singleGroupPredictiveKernel (ν j₀) (G j₀) (M j₀) (∑ k, n j₀ k)
          (B₀, fun ℓ ↦ (Y (e.symm ℓ).1, a j₀ (e.symm ℓ).1 (e.symm ℓ).2)) := by
    rw [singleGroupPredictiveKernel_apply]
    rw [← hQ_eq, ← Measure.map_id (μ := K_ibp B₀), Measure.map_prod_map _ _ measurable_id hm_split,
      Measure.map_map hm_nest (measurable_id.prodMap hm_split), hΦ_comp]
    congr 2; dsimp only [K_ibp]
    exact Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)) B₀
  have hm_bind : Measurable fun B₀ : Measure X ↦ (K_ibp B₀).prod Q_nest := by
    rw [show (fun B₀ : Measure X ↦ (K_ibp B₀).prod Q_nest) =
        ⇑(K_ibp ×ₖ Kernel.const (Measure X) Q_nest) from
      funext fun B₀ ↦ (Kernel.prod_apply K_ibp (Kernel.const (Measure X) Q_nest) B₀).symm]
    exact Kernel.measurable _
  have hK_ibp_fn : (fun B₀ : Measure X ↦
      Measure.map (fun z ↦ z 0)
        ((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1) B₀)) = K_ibp :=
    funext fun B₀ ↦ (Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)) B₀).symm
  have _ : IsProbabilityMeasure P_base := isProbabilityMeasure_posteriorBaseCRMLaw G₀ τ₀ κ Y counts
  have _ : IsProbabilityMeasure Q_nest := inferInstance
  rw [posteriorGroupPredictiveLaw_def]
  dsimp only
  rw [hatZPredictiveLaw_def]
  change ((P_base.bind (fun B₀ ↦ Measure.map (fun z ↦ z 0)
      ((ibpKernel (postThinnedLevyMeasure (ν j₀) (G j₀) (M j₀)) (G j₀) 1) B₀))).prod
        Q_nest).map Φ_nest = _
  rw [hK_ibp_fn, bind_prod_const_pb P_base K_ibp Q_nest, Measure.map_bind hm_bind.aemeasurable
    hm_nest.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ fun B₀ ↦ hsingle_eq B₀)

/-- **Proposition 3.5 Equation `(3.20)` (``)**: mixing
`singleGroupPredictiveLaw B₀ (ν j₀) (G j₀)` against `posteriorBaseCRMLaw` yields
`posteriorGroupPredictiveLaw` for any flattening equivalence
`e : (Σ k : Fin r, Fin (n j₀ k)) ≃ Fin (∑ k, n j₀ k)`. -/
theorem posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveLaw {X : Type*} [MeasurableSpace X]
    {J r : ℕ} (G₀ : Measure X) [IsFiniteMeasure G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (ν : Fin J → Measure ℝ≥0) [∀ j, SigmaFinite (ν j)]
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (j₀ : Fin J) (n : Fin J → Fin r → ℕ) (Y : Fin r → X)
    (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0)
    (e : (Σ k : Fin r, Fin (n j₀ k)) ≃ Fin (∑ k, n j₀ k))
    [∀ k, IsProbabilityMeasure
      (baseJumpPosteriorMeasure τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) (∑ l, n l k))] :
    posteriorGroupPredictiveLaw G₀ τ₀ ν G M j₀ n Y a =
      (posteriorBaseCRMLaw G₀ τ₀ (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) Y
          (fun k ↦ ∑ l, n l k)).bind
        (fun B₀ ↦
          @dite _ (IsFiniteMeasure B₀) (Classical.propDecidable _)
            (fun hfin ↦
              let _ := hfin.toSigmaFinite
              singleGroupPredictiveLaw B₀ (ν j₀) (G j₀)
                (fun ℓ ↦ Y (e.symm ℓ).1) (fun ℓ ↦ a j₀ (e.symm ℓ).1 (e.symm ℓ).2))
            (fun _ ↦ Measure.dirac 0)) := by
  rw [posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveKernel G₀ τ₀ ν G M j₀ n Y a e]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_isFiniteMeasure_posteriorBaseCRMLaw G₀ τ₀ hτ₀
    (∑ l, (ibpRate (ν l) (G l) (M l)).toNNReal) Y (fun k ↦ ∑ l, n l k)] with B₀ hfin
  let _ : IsFiniteMeasure B₀ := hfin
  rw [dite_eq_left hfin, singleGroupPredictiveKernel_apply_of_isFiniteMeasure]

/-- **Proposition 3.5 Equation `(3.21)` (``)**: unconditional Poisson--`MtP`
and observed-jump Negative-Binomial/mixed-Poisson decomposition of `hatZPredictiveLaw` with a
single shared i.i.d. array `A_tilde : ℕ → ℕ → ℝ≥0` of `univariateTruncMarkMeasure ν_j G_j M_j`
marks (`k + r` for new clusters and `k.val` for previously observed clusters). -/
theorem hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [IsFiniteMeasure G₀] (hG₀ : G₀ Set.univ ≠ 0)
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞)
    (κ : ℝ≥0) (ν_j : Measure ℝ≥0) [SigmaFinite ν_j]
    (G_j : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G_j] (M_j : ℕ)
    (hstep0 : ibpRateStep ν_j G_j M_j ≠ 0) (hsteptop : ibpRateStep ν_j G_j M_j < ∞)
    (hmtp_post0 : mtpTotalRate (tiltedLevyMeasure τ₀ κ) (ibpRateStep ν_j G_j M_j).toNNReal ≠ 0)
    (counts : Fin r → ℕ) (Y : Fin r → X)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    let γ : ℝ≥0 := (ibpRateStep ν_j G_j M_j).toNNReal
    let τ_post : Measure ℝ≥0 := tiltedLevyMeasure τ₀ κ
    let φ : ℝ≥0 := (G₀ Set.univ * mtpTotalRate τ_post γ).toNNReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    hatZPredictiveLaw G₀ τ₀ κ ν_j G_j M_j counts Y =
      (((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦
            (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)))).prod
        ((Measure.pi fun k : Fin r ↦
            (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
              (fun L ↦ poissonMeasure (γ * L))).prod
          (Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ univariateTruncMarkMeasure ν_j G_j M_j))).map
        (fun q ↦
          (∑ k ∈ Finset.range q.1.1,
            (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2 (k + r) l : ℝ≥0∞)) •
              Measure.dirac (q.1.2.1 k)) +
          (∑ k : Fin r,
            (∑ l ∈ Finset.range (q.2.1 k), (q.2.2 k.val l : ℝ≥0∞)) • Measure.dirac (Y k))) := by
  intro γ τ_post φ G0_bar
  let ρ_j : Measure ℝ≥0 := postThinnedLevyMeasure ν_j G_j M_j
  let S : Measure ℝ≥0 := univariateTruncMarkMeasure ν_j G_j M_j
  let _ : IsProbabilityMeasure S := isProbabilityMeasure_univariateTruncMarkMeasure ν_j G_j M_j
    hstep0 hsteptop
  let _ : IsProbabilityMeasure G0_bar :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hG₀ (measure_ne_top G₀ Set.univ)]⟩
  have hmtptop : mtpTotalRate τ_post γ < ∞ := mtpTotalRate_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ γ
  have h_tau : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ_post < ∞ := by
    simpa [mtpTotalRate_def] using mtpTotalRate_tiltedLevyMeasure_lt_top τ₀ hτ₀ κ 1
  let _ : IsProbabilityMeasure (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)) :=
    isProbabilityMeasure_mtpMeasureNNReal (by simpa using hmtp_post0) (by simpa using hmtptop)
  let _ : IsProbabilityMeasure ((mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (· 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance
  let P_base : Measure (Measure X) := crmLaw τ_post G₀
  let P_jump : Measure (Fin r → ℝ≥0) := Measure.pi fun k ↦ baseJumpPosteriorMeasure τ₀ κ (counts k)
  let K₁ : Kernel (Measure X) (Measure X) := (ibpKernel ρ_j G_j 1).map (fun z ↦ z 0)
  have _ : IsMarkovKernel K₁ := ⟨fun B₀ ↦ by
    dsimp only [K₁]; rw [Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1))]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable).mpr
      inferInstance⟩
  let B_dir : (Fin r → ℝ≥0) → Measure X := fun L ↦ ∑ k : Fin r, (L k : ℝ≥0∞) • Measure.dirac (Y k)
  have hm_Bdir : Measurable B_dir := Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_smul_dirac_pb (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply k))
      measurable_const
  let K₂ : Kernel (Fin r → ℝ≥0) (Measure X) := K₁.comap B_dir hm_Bdir
  have _ : IsMarkovKernel K₂ := by dsimp only [K₂]; infer_instance
  have hm_add_Bdir : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦ p.1 + B_dir p.2 :=
    measurable_fst.add (hm_Bdir.comp measurable_snd)
  have hmSet : MeasurableSet {B : Measure X | IsFiniteMeasure B} := by
    rw [show {B : Measure X | IsFiniteMeasure B} =
      (fun B : Measure X ↦ B Set.univ) ⁻¹' Iio ∞ from Set.ext fun B ↦ isFiniteMeasure_iff B]
    exact (Measure.measurable_coe MeasurableSet.univ) measurableSet_Iio
  have hae_fin : ∀ᵐ p : Measure X × (Fin r → ℝ≥0) ∂(P_base.prod P_jump), IsFiniteMeasure p.1 := by
    rw [← ae_map_iff measurable_fst.aemeasurable hmSet]
    change ∀ᵐ B ∂(P_base.prod P_jump).fst, IsFiniteMeasure B
    rw [Measure.fst_prod]
    exact ae_isFiniteMeasure_crmLaw τ_post G₀ h_tau
  have hsplit_hat : hatZPredictiveLaw G₀ τ₀ κ ν_j G_j M_j counts Y =
      ((P_base.bind K₁).prod (P_jump.bind K₂)).map (fun q ↦ q.1 + q.2) := by
    have hK₁_fun : (fun B₀ : Measure X ↦ (ibpKernel ρ_j G_j 1 B₀).map (fun z ↦ z 0)) = K₁ :=
      funext fun B₀ ↦ (Kernel.map_apply (ibpKernel (X := X) ρ_j G_j 1)
        (measurable_pi_apply (0 : Fin 1)) B₀).symm
    rw [hatZPredictiveLaw_def]
    rw [show (fun B₀ : Measure X ↦
        (ibpKernel (postThinnedLevyMeasure ν_j G_j M_j) G_j 1 B₀).map (fun z ↦ z 0)) = K₁ from
      hK₁_fun, posteriorBaseCRMLaw_def]
    change ((P_base.prod P_jump).map (fun p ↦ p.1 + B_dir p.2)).bind K₁ = _
    rw [Measure.bind_map hm_add_Bdir.aemeasurable K₁.measurable.aemeasurable,
      bind_prod_kernel_map_pb P_base P_jump K₁ K₂ measurable_add]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae_fin] with p hp
    let _ : IsFiniteMeasure p.1 := hp
    let _ : IsFiniteMeasure (B_dir p.2) := isFiniteMeasure_finset_dirac_pb Y p.2
    have hK₁ (B : Measure X) : K₁ B = (ibpKernel ρ_j G_j 1 B).map (fun z ↦ z 0) :=
      Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)) B
    dsimp only [K₂]; rw [Kernel.comap_apply, hK₁, hK₁, hK₁, ibpKernel_add_base]
    have hm_sum1 : Measurable fun q : (Fin 1 → Measure X) × (Fin 1 → Measure X) ↦
        fun i : Fin 1 ↦ q.1 i + q.2 i :=
      measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
    have h_map_rhs := Measure.map_map
      (μ := ((ibpKernel ρ_j G_j 1 p.1).prod (ibpKernel ρ_j G_j 1 (B_dir p.2))))
      (g := fun p : Measure X × Measure X ↦ p.1 + p.2)
      (f := Prod.map (fun z : Fin 1 → Measure X ↦ z 0) (fun z : Fin 1 → Measure X ↦ z 0))
      measurable_add ((measurable_pi_apply (0 : Fin 1)).prodMap (measurable_pi_apply (0 : Fin 1)))
    rw [Measure.map_map (measurable_pi_apply (0 : Fin 1)) hm_sum1,
      Measure.map_prod_map _ _ (measurable_pi_apply (0 : Fin 1)) (measurable_pi_apply (0 : Fin 1)),
      h_map_rhs]
    rfl
  let mtp₁ : Measure ℕ := (mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x ↦ x 0)
  let P_new3 := (poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
    (Measure.infinitePi fun _ : ℕ ↦ mtp₁))
  let P_At : Measure (ℕ → ℕ → ℝ≥0) :=
    Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ S
  have hm_new_map : Measurable fun r : (ℕ × ((ℕ → X) × (ℕ → ℕ))) × (ℕ → ℕ → ℝ≥0) ↦
      ∑ k ∈ Finset.range r.1.1,
        (∑ l ∈ Finset.range (r.1.2.2 k), (r.2 k l : ℝ≥0∞)) • Measure.dirac (r.1.2.1 k) :=
    measurable_sum_range_dirac_pb (measurable_fst.comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp
        measurable_fst)))
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst)))
  have h_new : P_base.bind K₁ = (P_new3.prod P_At).map (fun r ↦
      ∑ k ∈ Finset.range r.1.1,
        (∑ l ∈ Finset.range (r.1.2.2 k), (r.2 k l : ℝ≥0∞)) • Measure.dirac (r.1.2.1 k)) := by
    let ν₁ : Fin 1 → Measure ℝ≥0 := fun _ ↦ ρ_j
    let G₁ : Fin 1 → Kernel ℝ≥0 ℝ≥0 := fun _ ↦ G_j
    let M₁ : Fin 1 → ℕ := fun _ ↦ 1
    have hhibp : P_base.bind K₁ = (hibpLaw G₀ τ_post ν₁ G₁ M₁).map (fun Z ↦ Z 0 0) := by
      have hm_ev00 : Measurable fun Z : (∀ j : Fin 1, Fin (M₁ j) → Measure X) ↦ Z 0 0 :=
        (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (0 : Fin 1))
      rw [hibpLaw_def, Measure.map_bind (hibpGroupKernel (X := X) ν₁ G₁ M₁).measurable.aemeasurable
        hm_ev00.aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun B ↦ ?_)
      dsimp only
      rw [hibpGroupKernel_apply]
      have hev1 : (Measure.pi fun j : Fin 1 ↦ ibpKernel (ν₁ j) (G₁ j) (M₁ j) B).map
          (fun Z ↦ Z 0) = ibpKernel ρ_j G_j 1 B :=
        (measurePreserving_eval (fun j : Fin 1 ↦ ibpKernel (ν₁ j) (G₁ j) (M₁ j) B) 0).map_eq
      change (K₁ B) = _
      rw [Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)), ← hev1,
        Measure.map_map (measurable_pi_apply (0 : Fin 1)) (measurable_pi_apply (0 : Fin 1))]
      rfl
    have hψ1 (j : Fin 1) : ibpRate (ν₁ j) (G₁ j) (M₁ j) ≠ 0 ∧
        ibpRate (ν₁ j) (G₁ j) (M₁ j) < ∞ := by
      dsimp only [ν₁, G₁, M₁]; rw [ibpRate_postThinnedLevyMeasure_one]; exact ⟨hstep0, hsteptop⟩
    have hrate1 : (fun j : Fin 1 ↦ (ibpRate (ν₁ j) (G₁ j) (M₁ j)).toNNReal) = fun _ ↦ γ := by
      funext _; dsimp only [ν₁, G₁, M₁, γ]; rw [ibpRate_postThinnedLevyMeasure_one]
    have hγ1 : (∑ j : Fin 1, (ibpRate (ν₁ j) (G₁ j) (M₁ j)).toNNReal) = γ := by
      rw [hrate1, Fin.sum_univ_one]
    have h_sub := hibpLaw_eq_poisson_sum_mtp_subclusters G₀ hG₀ τ_post h_tau ν₁ G₁ M₁ hψ1
      (by rwa [hγ1]) (by rwa [hγ1])
    dsimp only at h_sub
    rw [hrate1, Fin.sum_univ_one] at h_sub
    have h_sub' := congrArg (Measure.map (fun Z : ∀ j : Fin 1, Fin (M₁ j) → Measure X ↦ Z 0 0))
      h_sub
    rw [hhibp, h_sub']
    have hm_fib : Measurable fun (A : ∀ j : Fin 1, ℕ → ℕ → Fin (M₁ j) → ℝ≥0) k l ↦
        A 0 k l 0 := by fun_prop
    have hm_fib0 : Measurable fun (B : ℕ → ℕ → Fin 1 → ℝ≥0) k l ↦ B k l 0 := by fun_prop
    have hm_x0 : Measurable fun (x : ℕ → Fin 1 → ℕ) k ↦ x k 0 := by fun_prop
    have hrho0 : ibpRate ρ_j G_j 1 ≠ 0 := by
      dsimp only [ρ_j]; rw [ibpRate_postThinnedLevyMeasure_one]; exact hstep0
    have hrhotop : ibpRate ρ_j G_j 1 < ∞ := by
      dsimp only [ρ_j]; rw [ibpRate_postThinnedLevyMeasure_one]; exact hsteptop
    have _ : IsProbabilityMeasure (jointTruncMarkMeasure ρ_j G_j 1) :=
      isProbabilityMeasure_jointTruncMarkMeasure hrho0 hrhotop
    have _ : IsProbabilityMeasure
        (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ρ_j G_j 1) :=
      inferInstance
    have _ (j : Fin 1) : IsProbabilityMeasure (jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)) :=
      isProbabilityMeasure_jointTruncMarkMeasure (hψ1 j).1 (hψ1 j).2
    have _ (j : Fin 1) : IsProbabilityMeasure
        (Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)) :=
      inferInstance
    have _ (j : Fin 1) : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)) :=
      inferInstance
    have h_mapX : (Measure.infinitePi fun _ : ℕ ↦
        mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).map (fun x k ↦ x k 0) =
        Measure.infinitePi fun _ : ℕ ↦ mtp₁ :=
      Measure.infinitePi_map_pi _ fun _ ↦ measurable_pi_apply (0 : Fin 1)
    have h_mapA : (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)).map
        (fun A k l ↦ A 0 k l 0) = P_At := by
      have hev0 : (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)).map
          (fun A ↦ A 0) = Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure ρ_j G_j 1 :=
        (measurePreserving_eval _ (0 : Fin 1)).map_eq
      have hS_eq : (jointTruncMarkMeasure ρ_j G_j 1).map (fun c : Fin 1 → ℝ≥0 ↦ c 0) = S := by
        dsimp only [S, ρ_j]; exact (univariateTruncMarkMeasure_def ν_j G_j M_j).symm
      rw [show (fun (A : ∀ j : Fin 1, ℕ → ℕ → Fin (M₁ j) → ℝ≥0) k l ↦ A 0 k l 0) =
          (fun (B : ℕ → ℕ → Fin 1 → ℝ≥0) k l ↦ B k l 0) ∘ (fun A ↦ A 0) from rfl,
        ← Measure.map_map hm_fib0 (measurable_pi_apply (0 : Fin 1)), hev0,
        Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
          jointTruncMarkMeasure ρ_j G_j 1)
          (f := fun _ (b : ℕ → Fin 1 → ℝ≥0) l ↦ b l 0) (fun _ ↦ by fun_prop)]
      simp_rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ jointTruncMarkMeasure ρ_j G_j 1)
        (f := fun _ (c : Fin 1 → ℝ≥0) ↦ c 0) (fun _ ↦ measurable_pi_apply (0 : Fin 1)),
        hS_eq]
      rfl
    have h_re : ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtp₁).prod P_At))).map
        (fun q ↦ ((q.1, (q.2.1, q.2.2.1)), q.2.2.2)) = P_new3.prod P_At := by
      have hm1 : ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          ((Measure.infinitePi fun _ : ℕ ↦ mtp₁).prod P_At)).map
          MeasurableEquiv.prodAssoc.symm =
          ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
            (Measure.infinitePi fun _ : ℕ ↦ mtp₁)).prod P_At :=
        (measurePreserving_prodAssoc _ _ P_At).symm.map_eq
      have hm2 : ((poissonMeasure φ).prod (((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          (Measure.infinitePi fun _ : ℕ ↦ mtp₁)).prod P_At)).map
          MeasurableEquiv.prodAssoc.symm = P_new3.prod P_At :=
        (measurePreserving_prodAssoc (poissonMeasure φ) _ P_At).symm.map_eq
      rw [← hm2, ← hm1, ← Measure.map_id (μ := poissonMeasure φ),
        Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          (measurable_id.prodMap MeasurableEquiv.prodAssoc.symm.measurable),
        Measure.map_id]
      rfl
    have hm_orig : Measurable fun q : ℕ × ((ℕ → X) × ((ℕ → Fin 1 → ℕ) ×
        (∀ j : Fin 1, ℕ → ℕ → Fin (M₁ j) → ℝ≥0))) ↦
        fun j (i : Fin (M₁ j)) ↦ ∑ k ∈ Finset.range q.1,
          (∑ l ∈ Finset.range (q.2.2.1 k j), (q.2.2.2 j k l i : ℝ≥0∞)) •
            Measure.dirac (q.2.1 k) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
        measurable_sum_range_dirac_pb measurable_fst
          (fun k ↦ (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          (fun k l ↦ (measurable_pi_apply i).comp ((measurable_pi_apply l).comp
            ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
          (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    rw [Measure.map_map (by fun_prop) hm_orig, ← h_re,
      Measure.map_map hm_new_map (by fun_prop)]
    have _ : IsProbabilityMeasure (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
        Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)) :=
      inferInstance
    have _ : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦
        mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).prod
        (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
          Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j))) :=
      inferInstance
    have _ : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).prod
          (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j)))) :=
      inferInstance
    have _ : IsProbabilityMeasure P_At := inferInstance
    have _ : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ mtp₁).prod P_At) := inferInstance
    have _ : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtp₁).prod P_At)) := inferInstance
    have hpush_XA : ((poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
        ((Measure.infinitePi fun _ : ℕ ↦ mtpMeasureNNReal τ_post (fun _ : Fin 1 ↦ γ)).prod
          (Measure.pi fun j : Fin 1 ↦ Measure.infinitePi fun _ : ℕ ↦
            Measure.infinitePi fun _ : ℕ ↦ jointTruncMarkMeasure (ν₁ j) (G₁ j) (M₁ j))))).map
        (fun q ↦ (q.1, (q.2.1, (fun k ↦ q.2.2.1 k 0, fun k l ↦ q.2.2.2 0 k l 0)))) =
        (poissonMeasure φ).prod ((Measure.infinitePi fun _ : ℕ ↦ G0_bar).prod
          ((Measure.infinitePi fun _ : ℕ ↦ mtp₁).prod P_At)) := by
      rw [← h_mapX, ← h_mapA, Measure.map_prod_map _ _ hm_x0 hm_fib,
        ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ G0_bar),
        Measure.map_prod_map _ _ measurable_id (hm_x0.prodMap hm_fib),
        ← Measure.map_id (μ := poissonMeasure φ),
        Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (hm_x0.prodMap hm_fib))]
      simp only [Measure.map_id]
      rfl
    have hm_comp_new : Measurable
        ((fun r : (ℕ × ((ℕ → X) × (ℕ → ℕ))) × (ℕ → ℕ → ℝ≥0) ↦
          ∑ k ∈ Finset.range r.1.1,
            (∑ l ∈ Finset.range (r.1.2.2 k), (r.2 k l : ℝ≥0∞)) • Measure.dirac (r.1.2.1 k)) ∘
          fun q : ℕ × ((ℕ → X) × ((ℕ → ℕ) × (ℕ → ℕ → ℝ≥0))) ↦ ((q.1, q.2.1, q.2.2.1), q.2.2.2)) :=
      hm_new_map.comp ((measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    rw [← hpush_XA, Measure.map_map hm_comp_new (by fun_prop)]
    congr 1
  let P_Nobs : Measure (Fin r → ℕ) :=
    Measure.pi fun k : Fin r ↦ (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
      (fun L ↦ poissonMeasure (γ * L))
  let P_Ah : Measure (Fin r → ℕ → ℝ≥0) :=
    Measure.pi fun _ : Fin r ↦ Measure.infinitePi fun _ : ℕ ↦ S
  have hm_obs_map : Measurable fun p : (Fin r → ℕ) × (Fin r → ℕ → ℝ≥0) ↦
      ∑ k : Fin r, (∑ l ∈ Finset.range (p.1 k), (p.2 k l : ℝ≥0∞)) • Measure.dirac (Y k) :=
    measurable_fin_sum_range_dirac_pb (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd))
  have hm_pois : Measurable fun L : ℝ≥0 ↦ poissonMeasure (γ * L) :=
    TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id)
  have _ (k : Fin r) : IsProbabilityMeasure
      ((baseJumpPosteriorMeasure τ₀ κ (counts k)).bind (fun L ↦ poissonMeasure (γ * L))) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hm_pois.aemeasurable]; simp⟩
  have h_obs : P_jump.bind K₂ = (P_Nobs.prod P_Ah).map (fun p ↦
      ∑ k : Fin r, (∑ l ∈ Finset.range (p.1 k), (p.2 k l : ℝ≥0∞)) • Measure.dirac (Y k)) := by
    let Φ_obs : (Fin r → ℕ × (ℕ → ℝ≥0)) → Measure X := fun p ↦
      ∑ k : Fin r, (∑ l ∈ Finset.range (p k).1, ((p k).2 l : ℝ≥0∞)) • Measure.dirac (Y k)
    have hm_Φ_obs : Measurable Φ_obs :=
      measurable_fin_sum_range_dirac_pb (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
        (fun k l ↦ (measurable_pi_apply l).comp (measurable_snd.comp (measurable_pi_apply k)))
    let K_p : Kernel ℝ≥0 ℕ := ⟨fun L ↦ poissonMeasure (γ * L), hm_pois⟩
    have _ : IsMarkovKernel K_p :=
      ⟨fun L ↦ inferInstanceAs (IsProbabilityMeasure (poissonMeasure (γ * L)))⟩
    let K_pois (k : Fin r) : Kernel ℝ≥0 (ℕ × (ℕ → ℝ≥0)) :=
      K_p ×ₖ Kernel.const ℝ≥0 (Measure.infinitePi fun _ : ℕ ↦ S)
    have _ (k : Fin r) : IsMarkovKernel (K_pois k) := by dsimp only [K_pois]; infer_instance
    have hK_pois (k : Fin r) (L : ℝ≥0) : K_pois k L =
        (poissonMeasure (γ * L)).prod (Measure.infinitePi fun _ : ℕ ↦ S) := by
      dsimp only [K_pois]; rw [Kernel.prod_apply]; rfl
    have hK₂_eq : P_jump.bind K₂ =
        (P_jump.bind (fun L ↦ Measure.pi fun k : Fin r ↦ K_pois k (L k))).map Φ_obs := by
      have hpi_fn : (fun L : Fin r → ℝ≥0 ↦ Measure.pi fun k : Fin r ↦ K_pois k (L k)) =
          ⇑(piMarkovKernel fun k ↦ (K_pois k).comap (fun L : Fin r → ℝ≥0 ↦ L k)
            (measurable_pi_apply k)) :=
        funext fun L ↦ by rw [piMarkovKernel_apply]; rfl
      have hm_pi : Measurable fun L : Fin r → ℝ≥0 ↦ Measure.pi fun k : Fin r ↦ K_pois k (L k) :=
        hpi_fn ▸ (piMarkovKernel _).measurable
      rw [Measure.map_bind hm_pi.aemeasurable hm_Φ_obs.aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun L ↦ ?_)
      dsimp only [K₂, K₁, B_dir]
      rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply 0)]
      simpa only [hK_pois] using ibpKernel_finset_dirac_one_eq Y L ν_j G_j M_j hstep0 hsteptop
    have hbind_pi : P_jump.bind (fun L ↦ Measure.pi fun k : Fin r ↦ K_pois k (L k)) =
        Measure.pi fun k : Fin r ↦ (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
          fun L_k ↦ (poissonMeasure (γ * L_k)).prod (Measure.infinitePi fun _ : ℕ ↦ S) := by
      have hbp := bind_pi_eq_pi_bind_pb
        (fun k ↦ baseJumpPosteriorMeasure τ₀ κ (counts k)) K_pois
      have hK_pois_fn (k : Fin r) : (⇑(K_pois k)) = fun L ↦
          (poissonMeasure (γ * L)).prod (Measure.infinitePi fun _ : ℕ ↦ S) := funext (hK_pois k)
      simpa only [hK_pois_fn] using hbp
    have hfactor (k : Fin r) : (baseJumpPosteriorMeasure τ₀ κ (counts k)).bind
        (fun L_k ↦ (poissonMeasure (γ * L_k)).prod (Measure.infinitePi fun _ : ℕ ↦ S)) =
        ((baseJumpPosteriorMeasure τ₀ κ (counts k)).bind (fun L_k ↦ poissonMeasure (γ * L_k))).prod
          (Measure.infinitePi fun _ : ℕ ↦ S) := by
      symm
      exact bind_prod_const_pb (baseJumpPosteriorMeasure τ₀ κ (counts k)) K_p
        (Measure.infinitePi fun _ : ℕ ↦ S)
    simp_rw [hfactor] at hbind_pi
    rw [hK₂_eq, hbind_pi, ← pi_prod_equiv_pb _ _,
      Measure.map_map hm_Φ_obs (by fun_prop)]
    rfl
  rw [hsplit_hat, h_new, h_obs, Measure.map_prod_map _ _ hm_new_map hm_obs_map,
    Measure.map_map measurable_add (hm_new_map.prodMap hm_obs_map)]
  have h_re_rhs : (P_new3.prod (P_Nobs.prod P_At)).map
      (fun q ↦ (q.1, (q.2.1, (fun k : Fin r ↦ q.2.2 k.val, fun k : ℕ ↦ q.2.2 (k + r))))) =
      P_new3.prod (P_Nobs.prod (P_Ah.prod P_At)) := by
    rw [← infinitePi_split_add (Measure.infinitePi fun _ : ℕ ↦ S) r,
      ← Measure.map_id (μ := P_Nobs),
      Measure.map_prod_map _ _ measurable_id (by fun_prop),
      ← Measure.map_id (μ := P_new3),
      Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (by fun_prop))]
    simp only [Measure.map_id]
    rfl
  have _ : IsProbabilityMeasure P_new3 := inferInstance
  have _ : IsProbabilityMeasure P_Nobs := inferInstance
  have _ : IsProbabilityMeasure P_Ah := inferInstance
  have _ : IsProbabilityMeasure P_At := inferInstance
  let Φ_mid : (ℕ × ((ℕ → X) × (ℕ → ℕ))) ×
      ((Fin r → ℕ) × ((Fin r → ℕ → ℝ≥0) × (ℕ → ℕ → ℝ≥0))) → Measure X := fun q ↦
    (∑ k ∈ Finset.range q.1.1,
      (∑ l ∈ Finset.range (q.1.2.2 k), (q.2.2.2 k l : ℝ≥0∞)) • Measure.dirac (q.1.2.1 k)) +
    (∑ k : Fin r,
      (∑ l ∈ Finset.range (q.2.1 k), (q.2.2.1 k l : ℝ≥0∞)) • Measure.dirac (Y k))
  have hm_mid : Measurable Φ_mid :=
    (measurable_sum_range_dirac_pb (measurable_fst.comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp
        measurable_fst)))
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst)))).add
    (measurable_fin_sum_range_dirac_pb (fun k ↦ (measurable_pi_apply k).comp
        (measurable_fst.comp measurable_snd))
      (fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have h1 := congrArg (Measure.map Φ_mid) (map_prodProd_reassoc_pb P_new3 P_At P_Nobs P_Ah)
  have h2 := congrArg (Measure.map Φ_mid) h_re_rhs
  rw [Measure.map_map hm_mid (by fun_prop)] at h1 h2
  exact h1.trans h2.symm

end Papers.arxiv_2103_11407
