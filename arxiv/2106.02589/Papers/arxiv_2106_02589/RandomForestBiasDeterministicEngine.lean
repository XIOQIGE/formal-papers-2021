module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.RandomForestBiasSetup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Deterministic Equal-Cluster-Count Engine (`arXiv:2106.02589`)

Heterogeneous product measure `detTrainingDataMeasure K m p a b` for deterministic equal cluster
counts (`n_t = m`, `n = K * m`), Poisson--Binomial Chernoff concentration (`errChernoff`), and
diagonal/off-diagonal coordinate-wise training bounds (`det_diag_sum_theta_le`,
`det_offdiag_sum_theta_le`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Deterministic Equal-Cluster-Count Measure and Functionals -/

section DeterministicSetup

/-- Single-row distribution for cluster `t : Fin K`: deterministic cluster label `t` paired with
`p` i.i.d. `Unif(a t, b t)` coordinates. -/
@[nolint defsWithUnderscore] def detClusterRowMeasure (K p : ℕ) (a b : Fin K → ℝ) (t : Fin K) :
    Measure (Fin K × (Fin p → ℝ)) :=
  (Measure.dirac t).prod
    (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))

lemma detClusterRowMeasure_def (K p : ℕ) (a b : Fin K → ℝ) (t : Fin K) :
    detClusterRowMeasure K p a b t =
      (Measure.dirac t).prod
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := by rfl

/-- Deterministic equal-cluster-count training data measure with `m` independent uniform
observations per cluster (`n = K * m` rows total), indexed via `finProdFinEquiv.symm`. -/
@[nolint defsWithUnderscore] def detTrainingDataMeasure (K m p : ℕ) (a b : Fin K → ℝ) :
    Measure (Fin (K * m) → Fin K × (Fin p → ℝ)) :=
  Measure.pi fun i : Fin (K * m) ↦
    detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1

lemma detTrainingDataMeasure_def (K m p : ℕ) (a b : Fin K → ℝ) :
    detTrainingDataMeasure K m p a b =
      Measure.pi fun i : Fin (K * m) ↦
        detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1 := by rfl

private lemma isProbabilityMeasure_pi_uniform (p : ℕ) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure a b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  infer_instance

lemma isProbabilityMeasure_detClusterRowMeasure (K p : ℕ) {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (t : Fin K) :
    IsProbabilityMeasure (detClusterRowMeasure K p a b t) := by
  have : IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) :=
    isProbabilityMeasure_pi_uniform p (hab t)
  rw [detClusterRowMeasure_def]
  infer_instance

lemma isProbabilityMeasure_detTrainingDataMeasure (K m p : ℕ) {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    IsProbabilityMeasure (detTrainingDataMeasure K m p a b) := by
  have : ∀ i : Fin (K * m),
      IsProbabilityMeasure (detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1) :=
    fun i ↦ isProbabilityMeasure_detClusterRowMeasure K p hab _
  rw [detTrainingDataMeasure_def]
  infer_instance

lemma detClusterRowMeasure_ae_mem_Ioo {K p : ℕ} {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (t : Fin K) :
    ∀ᵐ z : Fin K × (Fin p → ℝ) ∂detClusterRowMeasure K p a b t,
      z.1 = t ∧ ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
  have hx : ∀ᵐ x : Fin p → ℝ
      ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)),
      ∀ j : Fin p, x j ∈ Set.Ioo (a t) (b t) := by
    rw [eventually_all]
    intro j
    have hev := (measurePreserving_eval
      (fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) j).quasiMeasurePreserving
    exact hev.ae (ae_mem_Ioo_uniformMeasure (a := a t) (b := b t))
  have hm : MeasurableSet {z : Fin K × (Fin p → ℝ) | z.1 = t ∧
      ∀ j : Fin p, z.2 j ∈ Set.Ioo (a t) (b t)} := by
    have hs : {z : Fin K × (Fin p → ℝ) | z.1 = t ∧ ∀ j : Fin p, z.2 j ∈ Set.Ioo (a t) (b t)} =
        {z | z.1 = t} ∩ ⋂ j : Fin p, {z | z.2 j ∈ Set.Ioo (a t) (b t)} := by
      ext z; simp
    rw [hs]
    exact ((measurableSet_singleton t).preimage measurable_fst).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_Ioo.preimage ((measurable_pi_apply j).comp measurable_snd))
  have h1 : ∀ᵐ z : Fin K × (Fin p → ℝ) ∂detClusterRowMeasure K p a b t,
      z.1 = t ∧ ∀ j : Fin p, z.2 j ∈ Set.Ioo (a t) (b t) := by
    rw [detClusterRowMeasure_def, Measure.dirac_prod,
      ae_map_iff measurable_prodMk_left.aemeasurable hm]
    exact hx.mono fun x hx' ↦ ⟨rfl, hx'⟩
  exact h1.mono fun z hz ↦ ⟨hz.1, by simpa only [hz.1] using hz.2⟩

lemma detTrainingDataMeasure_ae_mem_Ioo {K m p : ℕ} {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    ∀ᵐ D : Fin (K * m) → Fin K × (Fin p → ℝ) ∂detTrainingDataMeasure K m p a b,
      ∀ i : Fin (K * m), (D i).1 = (finProdFinEquiv.symm i).1 ∧
        ∀ j : Fin p, (D i).2 j ∈ Set.Ioo (a (D i).1) (b (D i).1) := by
  have : ∀ i : Fin (K * m),
      IsProbabilityMeasure (detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1) :=
    fun i ↦ isProbabilityMeasure_detClusterRowMeasure K p hab _
  rw [detTrainingDataMeasure_def, eventually_all]
  intro i
  have hev := (measurePreserving_eval
    (fun i' : Fin (K * m) ↦ detClusterRowMeasure K p a b (finProdFinEquiv.symm i').1)
    i).quasiMeasurePreserving
  exact hev.ae (detClusterRowMeasure_ae_mem_Ioo hab _)

/-- Almost surely under `detTrainingDataMeasure`, every cluster `t : Fin K` has exact sample count
`m` (`n_t = m`). -/
theorem detTrainingDataMeasure_ae_clusterCard {K m p : ℕ} {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    ∀ᵐ D : Fin (K * m) → Fin K × (Fin p → ℝ) ∂detTrainingDataMeasure K m p a b,
      ∀ t : Fin K, (Finset.univ.filter fun i : Fin (K * m) ↦ (D i).1 = t).card = m := by
  filter_upwards [detTrainingDataMeasure_ae_mem_Ioo hab] with D hD t
  have hfilt : (Finset.univ.filter fun i : Fin (K * m) ↦ (D i).1 = t) =
      Finset.image (fun r : Fin m ↦ finProdFinEquiv (t, r)) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨(finProdFinEquiv.symm i).2, ?_⟩
      have ht : (finProdFinEquiv.symm i).1 = t := (hD i).1.symm.trans hi
      rw [← ht]
      exact finProdFinEquiv.apply_symm_apply i
    · rintro ⟨r, rfl⟩
      rw [(hD (finProdFinEquiv (t, r))).1, finProdFinEquiv.symm_apply_apply]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦
    (Prod.mk.inj (finProdFinEquiv.injective h)).2), Finset.card_univ, Fintype.card_fin]

/-- Non-empty-cell (leading + diagonal) squared bias under `detTrainingDataMeasure`. -/
@[nolint defsWithUnderscore] def detRfNonemptySquaredBias (K m p L : ℕ) (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) : ℝ :=
  ∫ zStar : Fin K × (Fin p → ℝ),
    ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
      ∫ β : Fin p → ℝ,
        (∑ i : Fin (K * m),
          (linearRegFun S β (D i).2 - linearRegFun S β zStar.2) *
            ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) ^ 2
        ∂(betaMeasure S)
      ∂(detTrainingDataMeasure K m p a b)
    ∂(clusterPointMeasure K p a b)

lemma detRfNonemptySquaredBias_def (K m p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfNonemptySquaredBias K m p L a b prob S W =
      ∫ zStar : Fin K × (Fin p → ℝ),
        ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
          ∫ β : Fin p → ℝ,
            (∑ i : Fin (K * m),
              (linearRegFun S β (D i).2 - linearRegFun S β zStar.2) *
                ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) ^ 2
            ∂(betaMeasure S)
          ∂(detTrainingDataMeasure K m p a b)
        ∂(clusterPointMeasure K p a b) := by rfl

/-- Full squared bias under `detTrainingDataMeasure` including the empty-cell term. -/
@[nolint defsWithUnderscore] def detRfSquaredBias (K m p L : ℕ) (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) : ℝ :=
  ∫ zStar : Fin K × (Fin p → ℝ),
    ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
      ∫ β : Fin p → ℝ,
        (rfForestPrediction (forestSplitMeasure L prob) (W zStar D)
            (fun i ↦ linearRegFun S β (D i).2) -
          linearRegFun S β zStar.2) ^ 2
        ∂(betaMeasure S)
      ∂(detTrainingDataMeasure K m p a b)
    ∂(clusterPointMeasure K p a b)

lemma detRfSquaredBias_def (K m p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfSquaredBias K m p L a b prob S W =
      ∫ zStar : Fin K × (Fin p → ℝ),
        ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
          ∫ β : Fin p → ℝ,
            (rfForestPrediction (forestSplitMeasure L prob) (W zStar D)
                (fun i ↦ linearRegFun S β (D i).2) -
              linearRegFun S β zStar.2) ^ 2
            ∂(betaMeasure S)
          ∂(detTrainingDataMeasure K m p a b)
        ∂(clusterPointMeasure K p a b) := by rfl

end DeterministicSetup

/-! ### Section 2: Heterogeneous Product Measure Identities and Chernoff Inverse Moments -/

section HeteroProductAndChernoff

private lemma integral_detClusterRow_eq {K p : ℕ} {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (t : Fin K) (g : Fin K × (Fin p → ℝ) → ℝ)
    (hg : Integrable (fun x : Fin p → ℝ ↦ g (t, x))
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) :
    ∫ z, g z ∂detClusterRowMeasure K p a b t =
      ∫ x, g (t, x)
        ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
  let μt := Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)
  have haesm : AEStronglyMeasurable g (μt.map (Prod.mk t)) := by
    rcases hg.aestronglyMeasurable with ⟨g', hg'_sm, hg'_ae⟩
    refine ⟨fun z ↦ g' z.2, hg'_sm.comp_measurable measurable_snd, ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    let T := toMeasurable μt {x | g (t, x) ≠ g' x}
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
    have hsT : {x | g (t, x) ≠ g' x} ⊆ T := subset_toMeasurable _ _
    have hT0 : μt T = 0 := by rwa [measure_toMeasurable, ← ae_iff]
    let U : Set (Fin K × (Fin p → ℝ)) :=
      ({t} ×ˢ T) ∪ ({t} ×ˢ (Set.univ : Set (Fin p → ℝ)))ᶜ
    have hsub : {z : Fin K × (Fin p → ℝ) | ¬ g z = g' z.2} ⊆ U := by
      rintro ⟨s, x⟩ hx
      by_cases hst : s = t
      · subst hst; exact Or.inl ⟨rfl, hsT hx⟩
      · exact Or.inr fun h ↦ hst h.1
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply measurable_prodMk_left ((MeasurableSet.singleton t).prod hT_meas)]
      have hpre : Prod.mk t ⁻¹' ({t} ×ˢ T) = T := by ext x; simp
      rw [hpre, hT0]
    · rw [Measure.map_apply measurable_prodMk_left
        ((MeasurableSet.singleton t).prod
          (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin p → ℝ)))).compl]
      have hpre : Prod.mk t ⁻¹' ({t} ×ˢ (Set.univ : Set (Fin p → ℝ)))ᶜ = ∅ := by ext x; simp
      rw [hpre, measure_empty]
  rw [detClusterRowMeasure_def, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable haesm]

lemma sum_integral_detClusterRow_eq {K m p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (g : Fin K × (Fin p → ℝ) → ℝ)
    (hg : ∀ t : Fin K, Integrable (fun x : Fin p → ℝ ↦ g (t, x))
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) :
    ∑ i : Fin (K * m),
        ∫ z, g z ∂detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1 =
      ((K * m : ℕ) : ℝ) * ∫ z, g z ∂clusterPointMeasure K p a b := by
  have hsum_eq :
      (∑ i : Fin (K * m),
          ∫ z, g z ∂detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1) =
        ∑ q : Fin K × Fin m, ∫ z, g z ∂detClusterRowMeasure K p a b q.1 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [finProdFinEquiv.symm_apply_apply]
  have hq : ∀ q : Fin K, ∫ z, g z ∂detClusterRowMeasure K p a b q =
      ∫ x, g (q, x) ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a q) (b q)) :=
    fun q ↦ integral_detClusterRow_eq hab q g (hg q)
  rw [hsum_eq, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq, ← Finset.mul_sum]
  rw [integral_clusterPointMeasure hab g hg]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  push_cast
  field_simp [hK]

lemma sum_real_detClusterRow_eq {K m p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {A : Set (Fin K × (Fin p → ℝ))} (hA : MeasurableSet A) :
    ∑ i : Fin (K * m),
        (detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1).real A =
      ((K * m : ℕ) : ℝ) * (clusterPointMeasure K p a b).real A := by
  have h : ∀ t : Fin K,
      Integrable (fun x : Fin p → ℝ ↦ A.indicator (1 : Fin K × (Fin p → ℝ) → ℝ) (t, x))
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      isProbabilityMeasure_pi_uniform p (hab t)
    exact ((integrable_const (1 : ℝ)).indicator hA).comp_measurable measurable_prodMk_left |>.congr
      (ae_of_all _ fun _ ↦ rfl)
  have h1 : ∀ i : Fin (K * m),
      (detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1).real A =
        ∫ z, A.indicator (1 : Fin K × (Fin p → ℝ) → ℝ) z
          ∂detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1 := fun i ↦
    (integral_indicator_one hA).symm
  have h2 : (clusterPointMeasure K p a b).real A =
      ∫ z, A.indicator (1 : Fin K × (Fin p → ℝ) → ℝ) z ∂clusterPointMeasure K p a b :=
    (integral_indicator_one hA).symm
  simp_rw [h1, h2]
  exact sum_integral_detClusterRow_eq hab _ h

private lemma integral_pi_splitOne_hetero {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι)
    (F : α → ℝ) (G : (ι → α) → ℝ)
    (hG_indep : ∀ ω ω' : ι → α, (∀ i ≠ i₀, ω i = ω' i) → G ω = G ω')
    (_hF : Integrable F (μ i₀)) (_hG : Integrable G (Measure.pi μ)) :
    ∫ ω : ι → α, F (ω i₀) * G ω ∂(Measure.pi μ) =
      (∫ z : α, F z ∂(μ i₀)) * ∫ ω : ι → α, G ω ∂(Measure.pi μ) := by
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure (μ i₀)
  let z₀ : α := Classical.arbitrary α
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (fun i ↦ i = i₀)
  let _instU : Unique {i : ι // i = i₀} := ⟨⟨i₀, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  let e₂ : ({i : ι // i = i₀} → α) ≃ᵐ α := MeasurableEquiv.piUnique _
  let e : (ι → α) ≃ᵐ α × ({i : ι // i ≠ i₀} → α) :=
    e₁.trans (e₂.prodCongr (MeasurableEquiv.refl _))
  have hmp₁ : MeasurePreserving e₁ (Measure.pi μ)
      ((Measure.pi fun i : {i : ι // i = i₀} ↦ μ i.1).prod
        (Measure.pi fun i : {i : ι // i ≠ i₀} ↦ μ i.1)) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun i ↦ i = i₀)
  have hmp₂ : MeasurePreserving e₂ (Measure.pi fun i : {i : ι // i = i₀} ↦ μ i.1) (μ i₀) := by
    have hμ_eq : (fun i : {i : ι // i = i₀} ↦ μ i.1) = fun _ ↦ μ i₀ := by
      funext ⟨i, h⟩; cases h; rfl
    rw [hμ_eq]
    convert measurePreserving_piUnique (fun _ : {i : ι // i = i₀} ↦ μ i₀)
  have hmp : MeasurePreserving e (Measure.pi μ)
      ((μ i₀).prod (Measure.pi fun i : {i : ι // i ≠ i₀} ↦ μ i.1)) :=
    (hmp₂.prod (MeasurePreserving.id _)).comp hmp₁
  have he_symm_eq : ∀ (p : α × ({i : ι // i ≠ i₀} → α)) (i : ι),
      e.symm p i = if h : i = i₀ then p.1 else p.2 ⟨i, h⟩ := by
    intro p i
    change (e₁.symm ((e₂.symm p.1), p.2)) i = _
    split_ifs with h
    · have h1 : e₁.symm ((e₂.symm p.1), p.2) i = (e₂.symm p.1) ⟨i, h⟩ := by simp [e₁, h]
      rw [h1]; rfl
    · simp [e₁, h]
  let G' : ({i : ι // i ≠ i₀} → α) → ℝ := fun ω' ↦ G (e.symm (z₀, ω'))
  have hG_symm : ∀ p : α × ({i : ι // i ≠ i₀} → α), G (e.symm p) = G' p.2 := fun p ↦ by
    apply hG_indep
    intro i hi
    rw [he_symm_eq p i, he_symm_eq (z₀, p.2) i]
    split_ifs
    · contradiction
    · rfl
  have hF_symm : ∀ p : α × ({i : ι // i ≠ i₀} → α), F ((e.symm p) i₀) = F p.1 := fun p ↦ by
    rw [he_symm_eq p i₀]
    split_ifs <;> [rfl; contradiction]
  have hG_eq_prod :
      ∫ ω : ι → α, G ω ∂(Measure.pi μ) =
        ∫ ω' : {i : ι // i ≠ i₀} → α, G' ω'
          ∂(Measure.pi fun i : {i : ι // i ≠ i₀} ↦ μ i.1) := by
    rw [← hmp.symm.integral_comp' (g := G)]
    simp_rw [hG_symm]
    have hmul1 : (fun p : α × ({i : ι // i ≠ i₀} → α) ↦ G' p.2) = fun p ↦ (1 : ℝ) * G' p.2 := by
      ext p; simp
    rw [hmul1, integral_prod_mul (f := fun _ : α ↦ (1 : ℝ)) (g := G')]
    simp
  have hFG_eq_prod :
      ∫ ω : ι → α, F (ω i₀) * G ω ∂(Measure.pi μ) =
        ∫ p : α × ({i : ι // i ≠ i₀} → α), F p.1 * G' p.2
          ∂((μ i₀).prod (Measure.pi fun i : {i : ι // i ≠ i₀} ↦ μ i.1)) := by
    rw [← hmp.symm.integral_comp' (g := fun ω ↦ F (ω i₀) * G ω)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hF_symm p, hG_symm p]
  rw [hFG_eq_prod, hG_eq_prod, integral_prod_mul]

private lemma integral_pi_splitTwo_hetero {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (F₁ F₂ : α → ℝ) (G : (Fin n → α) → ℝ)
    (hG_indep : ∀ ω ω' : Fin n → α, (∀ i, i ≠ i₁ → i ≠ i₂ → ω i = ω' i) → G ω = G ω')
    (hF₁ : Integrable F₁ (μ i₁)) (hF₂ : Integrable F₂ (μ i₂))
    (hG : Integrable G (Measure.pi μ))
    (hF₂G : Integrable (fun ω : Fin n → α ↦ F₂ (ω i₂) * G ω) (Measure.pi μ)) :
    ∫ ω : Fin n → α, F₁ (ω i₁) * F₂ (ω i₂) * G ω ∂(Measure.pi μ) =
      (∫ z : α, F₁ z ∂(μ i₁)) * (∫ z : α, F₂ z ∂(μ i₂)) *
        ∫ ω : Fin n → α, G ω ∂(Measure.pi μ) := by
  have hassoc : (fun ω : Fin n → α ↦ F₁ (ω i₁) * F₂ (ω i₂) * G ω) =
      fun ω ↦ F₁ (ω i₁) * (F₂ (ω i₂) * G ω) := by ext ω; ring
  have h1 := integral_pi_splitOne_hetero μ i₁ F₁ (fun ω ↦ F₂ (ω i₂) * G ω) (fun ω ω' h ↦ by
    rw [h i₂ hne.symm, hG_indep ω ω' fun i hi1 _ ↦ h i hi1]) hF₁ hF₂G
  have h2 := integral_pi_splitOne_hetero μ i₂ F₂ G (fun ω ω' h ↦
    hG_indep ω ω' fun i _ hi2 ↦ h i hi2) hF₂ hG
  rw [hassoc, h1, h2, mul_assoc]

private lemma exp_neg_le_one_sub_add_half_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have ha := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hb := (hasDerivAt_pow 2 x).div_const 2
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + x) x := by
      have hab' := ha.add hb
      have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) - id + (fun x : ℝ ↦ x ^ 2 / 2)) =
          fun x ↦ 1 - x + x ^ 2 / 2 := by ext y; simp
      have hd : 0 - 1 + (2 : ℕ) * x ^ (2 - 1) / 2 = -1 + x := by norm_num
      rwa [hfun, hd] at hab'
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
      have hc := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hfun : (Real.exp ∘ Neg.neg) = fun y : ℝ ↦ Real.exp (-y) := rfl
      have hd : Real.exp (-x) * (-1) = -Real.exp (-x) := by ring
      rwa [hfun, hd] at hc
    have hsub := h1.sub h2
    have hfun : (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) - (fun x : ℝ ↦ Real.exp (-x)) = f := rfl
    have hd : -1 + x - (-Real.exp (-x)) = -1 + x + Real.exp (-x) := by ring
    rwa [hfun, hd] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(hderiv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  have hle : f 0 ≤ f δ := hmono (Set.mem_Ici.mpr le_rfl) hδ hδ
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Deterministic Chernoff error factor `errChernoff N₀` used in `detRfNonemptySquaredBias` and
`detRfSquaredBias` bounds; non-increasing on `[16, ∞)` and tends to `0` as `N₀ → ∞`. -/
@[nolint defsWithUnderscore] def errChernoff (N₀ : ℝ) : ℝ :=
  ((1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀))⁻¹ ^ 2 - 1 + 2949120 / N₀

lemma errChernoff_def (N₀ : ℝ) :
    errChernoff N₀ =
      ((1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀))⁻¹ ^ 2 - 1 + 2949120 / N₀ := by rfl

lemma errChernoff_nonneg {N₀ : ℝ} (hN : 16 ≤ N₀) : 0 ≤ errChernoff N₀ := by
  have hsqrt : 4 ≤ Real.sqrt N₀ := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) ^ 2 = 16 by norm_num]]
    exact Real.sqrt_le_sqrt hN
  have hssqrt : 2 ≤ Real.sqrt (Real.sqrt N₀) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]]
    exact Real.sqrt_le_sqrt hsqrt
  have hδ1 : 0 < (Real.sqrt (Real.sqrt N₀))⁻¹ := inv_pos.mpr (by linarith)
  have hδ2 : (Real.sqrt (Real.sqrt N₀))⁻¹ ≤ 1 / 2 :=
    ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hssqrt).trans_eq (by norm_num)
  have hfac_pos : 0 < (1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀) := by
    have ha : 0 < 1 - (Real.sqrt (Real.sqrt N₀))⁻¹ := by linarith
    have hb : 0 < 1 - 2 / N₀ := by
      have : 2 / N₀ ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
      linarith
    exact mul_pos ha hb
  have hfac_le1 : (1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀) ≤ 1 := by
    have ha : 1 - (Real.sqrt (Real.sqrt N₀))⁻¹ ≤ 1 := by linarith
    have hb : 1 - 2 / N₀ ≤ 1 := by
      have : 0 ≤ 2 / N₀ := by positivity
      linarith
    nlinarith
  have hinv_ge1 : 1 ≤ ((1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀))⁻¹ :=
    (one_le_inv₀ hfac_pos).mpr hfac_le1
  have hsq_ge1 : 1 ≤ ((1 - (Real.sqrt (Real.sqrt N₀))⁻¹) * (1 - 2 / N₀))⁻¹ ^ 2 := by nlinarith
  have hlast : 0 ≤ 2949120 / N₀ := by positivity
  rw [errChernoff_def]
  linarith

lemma errChernoff_antitone {a b : ℝ} (ha : 16 ≤ a) (hab : a ≤ b) :
    errChernoff b ≤ errChernoff a := by
  have hb : 16 ≤ b := ha.trans hab
  have hss_a : 2 ≤ Real.sqrt (Real.sqrt a) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num],
      show (4 : ℝ) = Real.sqrt 16 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) ^ 2 = 16 by norm_num]]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ha)
  have hss_le : Real.sqrt (Real.sqrt a) ≤ Real.sqrt (Real.sqrt b) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hab)
  have hinv_le : (Real.sqrt (Real.sqrt b))⁻¹ ≤ (Real.sqrt (Real.sqrt a))⁻¹ :=
    (inv_le_inv₀ (by linarith) (by linarith)).mpr hss_le
  have ha1 : 0 < 1 - (Real.sqrt (Real.sqrt a))⁻¹ := by
    have : (Real.sqrt (Real.sqrt a))⁻¹ ≤ 1 / 2 :=
      ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hss_a).trans_eq (by norm_num)
    linarith
  have h2a_le : 2 / b ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) (by linarith) hab
  have ha2 : 0 < 1 - 2 / a := by
    have : 2 / a ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    linarith
  have hfac_a_pos : 0 < (1 - (Real.sqrt (Real.sqrt a))⁻¹) * (1 - 2 / a) := mul_pos ha1 ha2
  have hfac_le :
      (1 - (Real.sqrt (Real.sqrt a))⁻¹) * (1 - 2 / a) ≤
        (1 - (Real.sqrt (Real.sqrt b))⁻¹) * (1 - 2 / b) :=
    mul_le_mul (by linarith) (by linarith) ha2.le (by linarith)
  have hinv_b_le :
      ((1 - (Real.sqrt (Real.sqrt b))⁻¹) * (1 - 2 / b))⁻¹ ≤
        ((1 - (Real.sqrt (Real.sqrt a))⁻¹) * (1 - 2 / a))⁻¹ :=
    (inv_le_inv₀ (hfac_a_pos.trans_le hfac_le) hfac_a_pos).mpr hfac_le
  have hsq_le :
      ((1 - (Real.sqrt (Real.sqrt b))⁻¹) * (1 - 2 / b))⁻¹ ^ 2 ≤
        ((1 - (Real.sqrt (Real.sqrt a))⁻¹) * (1 - 2 / a))⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hfac_a_pos.trans_le hfac_le).le) hinv_b_le 2
  have hdiv_le : 2949120 / b ≤ 2949120 / a :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hab
  rw [errChernoff_def, errChernoff_def]
  linarith

lemma tendsto_errChernoff_zero :
    Tendsto errChernoff atTop (nhds 0) := by
  have hsqrt1 : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hsqrt2 : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.sqrt x)) atTop atTop :=
    hsqrt1.comp hsqrt1
  have hδ : Tendsto (fun x : ℝ ↦ (Real.sqrt (Real.sqrt x))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt2
  have h2x : Tendsto (fun x : ℝ ↦ 2 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcx : Tendsto (fun x : ℝ ↦ 2949120 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hfac : Tendsto (fun x : ℝ ↦
      (1 - (Real.sqrt (Real.sqrt x))⁻¹) * (1 - 2 / x)) atTop (nhds 1) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2x)
  have hinv : Tendsto (fun x : ℝ ↦
      ((1 - (Real.sqrt (Real.sqrt x))⁻¹) * (1 - 2 / x))⁻¹) atTop (nhds 1) := by
    simpa only [inv_one] using hfac.inv₀ one_ne_zero
  have hlim : Tendsto (fun x : ℝ ↦
      ((1 - (Real.sqrt (Real.sqrt x))⁻¹) * (1 - 2 / x))⁻¹ ^ 2 - 1 + 2949120 / x)
      atTop (nhds ((1 : ℝ) ^ 2 - 1 + 0)) :=
    ((hinv.pow 2).sub tendsto_const_nhds).add hcx
  rw [funext errChernoff_def]
  simpa only [one_pow, sub_self, zero_add] using hlim

private lemma integral_inv_one_add_sq_poissonBinomial_le {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset (Fin n)) {Q : α → Prop} [DecidablePred Q] (hQ : MeasurableSet {z | Q z})
    {N₀ : ℝ} (hN : 16 ≤ N₀)
    (hM_lb : N₀ - 2 ≤ ∑ k ∈ s, (μ k).real {z | Q z}) :
    ∫ ω : Fin n → α, ((1 + ((s.filter fun k : Fin n ↦ Q (ω k)).card : ℝ)) ^ 2)⁻¹
        ∂(Measure.pi μ) ≤
      (N₀ ^ 2)⁻¹ * (1 + errChernoff N₀) := by
  classical
  let T : (Fin n → α) → ℕ := fun ω ↦ (s.filter fun k : Fin n ↦ Q (ω k)).card
  change ∫ ω : Fin n → α, ((1 + (T ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ) ≤ _
  let M : ℝ := ∑ k ∈ s, (μ k).real {z | Q z}
  let δ : ℝ := (Real.sqrt (Real.sqrt N₀))⁻¹
  have hsqrt_ge4 : 4 ≤ Real.sqrt N₀ := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) ^ 2 = 16 by norm_num]]
    exact Real.sqrt_le_sqrt hN
  have hssqrt_ge2 : 2 ≤ Real.sqrt (Real.sqrt N₀) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]]
    exact Real.sqrt_le_sqrt hsqrt_ge4
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 :=
    ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hssqrt_ge2).trans_eq (by norm_num)
  have hδ_sq : δ ^ 2 = (Real.sqrt N₀)⁻¹ := by
    dsimp only [δ]
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hM_ge : (1 - 2 / N₀) * N₀ ≤ M := by
    have h1 : (1 - 2 / N₀) * N₀ = N₀ - 2 := by
      have : N₀ ≠ 0 := by linarith
      field_simp [this]
    linarith [hM_lb]
  have hM_half : N₀ / 2 ≤ M := by linarith
  have hT_meas : Measurable T := by
    have heq : T = fun ω ↦ ∑ k ∈ s, if Q (ω k) then 1 else 0 := by
      ext ω
      dsimp only [T]
      rw [Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum s fun k _ ↦ ?_
    exact Measurable.ite (hQ.preimage (measurable_pi_apply k)) measurable_const measurable_const
  let A : Set (Fin n → α) := {ω | (T ω : ℝ) ≤ (1 - δ) * M}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (measurable_from_top.comp hT_meas) measurable_const
  have hexp_prod :
      ∫ ω : Fin n → α, Real.exp (-δ * (T ω : ℝ)) ∂(Measure.pi μ) ≤
        Real.exp (-(1 - Real.exp (-δ)) * M) := by
    have heq_prod : (fun ω : Fin n → α ↦ Real.exp (-δ * (T ω : ℝ))) =
        fun ω ↦ ∏ k : Fin n,
          (if k ∈ s then Real.exp (-δ * (if Q (ω k) then (1 : ℝ) else 0)) else 1) := by
      ext ω
      have hsum_T : (T ω : ℝ) = ∑ k ∈ s, if Q (ω k) then (1 : ℝ) else 0 := by
        dsimp only [T]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hsum_T, Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter (p := fun k ↦ k ∈ s)]
      simp
    let f_p : Fin n → α → ℝ :=
      fun k y ↦ if k ∈ s then Real.exp (-δ * (if Q y then (1 : ℝ) else 0)) else 1
    rw [heq_prod, integral_fintype_prod_eq_prod f_p]
    have hcoord_le : ∀ k : Fin n,
        ∫ z : α, f_p k z ∂(μ k) ≤
          if k ∈ s then Real.exp (-(μ k).real {z | Q z} * (1 - Real.exp (-δ))) else 1 := fun k ↦ by
      dsimp only [f_p]
      by_cases hk : k ∈ s
      · simp only [hk, ↓reduceIte]
        let qk : ℝ := (μ k).real {z | Q z}
        have hstep :
            (fun z : α ↦ Real.exp (-δ * (if Q z then (1 : ℝ) else 0))) =
              fun z ↦ (Real.exp (-δ) - 1) *
                ({z | Q z}.indicator (1 : α → ℝ) z) + 1 := by
          ext z
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          split_ifs <;> simp [Real.exp_zero]
        have hint1 : Integrable (fun z : α ↦ (Real.exp (-δ) - 1) *
            ({z | Q z}.indicator (1 : α → ℝ) z)) (μ k) :=
          ((integrable_const (1 : ℝ)).indicator hQ).const_mul _
        rw [hstep, integral_add hint1 (integrable_const 1), integral_const_mul,
          integral_indicator_one hQ, integral_const, probReal_univ, smul_eq_mul, mul_one]
        have heq_one_sub : (Real.exp (-δ) - 1) * qk + 1 =
            (-qk * (1 - Real.exp (-δ))) + 1 := by ring
        rw [heq_one_sub]
        exact Real.add_one_le_exp (-qk * (1 - Real.exp (-δ)))
      · simp only [hk, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one, le_refl]
    have hcoord_nn : ∀ k : Fin n, 0 ≤ ∫ z : α, f_p k z ∂(μ k) := fun k ↦ by
      dsimp only [f_p]
      by_cases hk : k ∈ s
      · simp only [hk, ↓reduceIte]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
      · simp only [hk, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one, zero_le_one]
    have hprod_ind : ∀ s' : Finset (Fin n),
        (∏ k ∈ s', ∫ z : α, f_p k z ∂(μ k)) ≤
          ∏ k ∈ s',
            (if k ∈ s then Real.exp (-(μ k).real {z | Q z} * (1 - Real.exp (-δ))) else 1) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert k s' hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk]
        exact mul_le_mul (hcoord_le k) ih (Finset.prod_nonneg fun i _ ↦ hcoord_nn i) (by positivity)
    have hprod_le := hprod_ind Finset.univ
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← Real.exp_sum]
    congr 1
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    simp only [M]
    ring
  have hP_le : (Measure.pi μ).real A ≤ Real.exp (-δ ^ 2 * M / 2) := by
    have hmarkov : ∀ ω : Fin n → α,
        A.indicator (1 : (Fin n → α) → ℝ) ω ≤
          Real.exp (δ * ((1 - δ) * M)) * Real.exp (-δ * (T ω : ℝ)) := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, Pi.one_apply]
        have hle : (T ω : ℝ) ≤ (1 - δ) * M := hω
        have hex : 0 ≤ δ * ((1 - δ) * M - (T ω : ℝ)) :=
          mul_nonneg hδ_pos.le (sub_nonneg.mpr hle)
        have h1 : 1 ≤ Real.exp (δ * ((1 - δ) * M - (T ω : ℝ))) := Real.one_le_exp hex
        refine h1.trans_eq ?_
        rw [mul_sub, ← Real.exp_add]
        congr 1; ring
      · simp only [Set.indicator_of_notMem hω]
        positivity
    have hint_exp : Integrable (fun ω : Fin n → α ↦ Real.exp (-δ * (T ω : ℝ)))
        (Measure.pi μ) := by
      refine Integrable.of_bound
        (((measurable_from_top.comp hT_meas).const_mul (-δ)).exp.aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ_pos.le) (Nat.cast_nonneg _)
    have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hA_meas)
      (hint_exp.const_mul _) hmarkov
    rw [show (fun x ↦ (1 : ℝ)) = (1 : (Fin n → α) → ℝ) from rfl,
      integral_indicator_one hA_meas, integral_const_mul] at hm
    have hcomb := hm.trans (mul_le_mul_of_nonneg_left hexp_prod (Real.exp_pos _).le)
    rw [← Real.exp_add] at hcomb
    refine hcomb.trans (Real.exp_le_exp.mpr ?_)
    have h_quad := exp_neg_le_one_sub_add_half_sq hδ_pos.le
    nlinarith [show 0 ≤ M by linarith]
  have hint_T : Integrable (fun ω : Fin n → α ↦ ((1 + (T ω : ℝ)) ^ 2)⁻¹) (Measure.pi μ) := by
    refine Integrable.of_bound
      (((measurable_const.add (measurable_from_top.comp hT_meas)).pow_const 2).inv
        |>.aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ 1 + (T ω : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T ω)]
      nlinarith)
  have hm_pos : 0 < (1 - δ) * M := by nlinarith
  have hsplit_int :
      ∫ ω : Fin n → α, ((1 + (T ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ) ≤
        (((1 - δ) * M) ^ 2)⁻¹ + (Measure.pi μ).real A := by
    have hpt : ∀ ω : Fin n → α,
        ((1 + (T ω : ℝ)) ^ 2)⁻¹ ≤
          (((1 - δ) * M) ^ 2)⁻¹ + A.indicator (1 : (Fin n → α) → ℝ) ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have hle1 : ((1 + (T ω : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
          have : (1 : ℝ) ≤ 1 + (T ω : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T ω)]
          nlinarith)
        have hnn : 0 ≤ (((1 - δ) * M) ^ 2)⁻¹ := by positivity
        linarith
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hgt : (1 - δ) * M < (T ω : ℝ) := lt_of_not_ge hω
        have hsq : ((1 - δ) * M) ^ 2 ≤ (1 + (T ω : ℝ)) ^ 2 := by
          have : (1 - δ) * M ≤ 1 + (T ω : ℝ) := by linarith
          exact pow_le_pow_left₀ hm_pos.le this 2
        exact (inv_le_inv₀ (by positivity) (sq_pos_of_pos hm_pos)).mpr hsq
    have hm := integral_mono hint_T
      ((integrable_const _).add ((integrable_const (1 : ℝ)).indicator hA_meas)) hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hA_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      show (fun x ↦ (1 : ℝ)) = (1 : (Fin n → α) → ℝ) from rfl,
      integral_indicator_one hA_meas] at hm
    exact hm
  have hterm1 : (((1 - δ) * M) ^ 2)⁻¹ ≤
      (N₀ ^ 2)⁻¹ * ((1 - δ) * (1 - 2 / N₀))⁻¹ ^ 2 := by
    have hfac_pos : 0 < (1 - δ) * (1 - 2 / N₀) :=
      mul_pos (by linarith) (by
        have : 2 / N₀ ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
        linarith)
    have hle_prod : (1 - δ) * (1 - 2 / N₀) * N₀ ≤ (1 - δ) * M := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hM_ge (by linarith)
    have hsq_le : ((1 - δ) * (1 - 2 / N₀) * N₀) ^ 2 ≤ ((1 - δ) * M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle_prod 2
    have hinv_le : (((1 - δ) * M) ^ 2)⁻¹ ≤ (((1 - δ) * (1 - 2 / N₀) * N₀) ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos hm_pos) (by positivity)).mpr hsq_le
    refine hinv_le.trans_eq ?_
    rw [mul_pow, mul_inv, mul_comm (N₀ ^ 2)⁻¹, inv_pow]
  have hterm2 : (Measure.pi μ).real A ≤ (N₀ ^ 2)⁻¹ * (2949120 / N₀) := by
    have h_exp_le : -δ ^ 2 * M / 2 ≤ -(Real.sqrt N₀ / 4) := by
      have h1 : Real.sqrt N₀ / 2 ≤ δ ^ 2 * M := by
        calc
          Real.sqrt N₀ / 2 = (Real.sqrt N₀)⁻¹ * (N₀ / 2) := by
              have hsq : Real.sqrt N₀ ≠ 0 := by positivity
              conv_rhs => rw [← Real.mul_self_sqrt (by linarith : 0 ≤ N₀)]
              field_simp [hsq]
              rw [Real.sqrt_sq (Real.sqrt_nonneg N₀)]
          _ ≤ (Real.sqrt N₀)⁻¹ * M := mul_le_mul_of_nonneg_left hM_half (by positivity)
          _ = δ ^ 2 * M := by rw [hδ_sq]
      linarith
    have hy : 0 ≤ Real.sqrt N₀ / 4 := by positivity
    have hfact := Real.pow_div_factorial_le_exp (Real.sqrt N₀ / 4) hy 6
    have hexp_pos : 0 < Real.exp (Real.sqrt N₀ / 4) := Real.exp_pos _
    have hpow6 : (Real.sqrt N₀ / 4) ^ 6 = N₀ ^ 3 / 4096 := by
      rw [div_pow, show (Real.sqrt N₀) ^ 6 = ((Real.sqrt N₀) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by linarith)]
      norm_num
    have hfact720 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hpow6, hfact720] at hfact
    have hlow : N₀ ^ 3 / 2949120 ≤ Real.exp (Real.sqrt N₀ / 4) := by linarith
    have hinv_exp : Real.exp (-(Real.sqrt N₀ / 4)) ≤ 2949120 / N₀ ^ 3 := by
      rw [Real.exp_neg, ← inv_div (N₀ ^ 3) 2949120]
      exact (inv_le_inv₀ hexp_pos (by positivity)).mpr hlow
    have hcomb : (Measure.pi μ).real A ≤ 2949120 / N₀ ^ 3 :=
      (hP_le.trans (Real.exp_le_exp.mpr h_exp_le)).trans hinv_exp
    refine hcomb.trans_eq ?_
    have hN0 : N₀ ≠ 0 := by linarith
    field_simp [hN0]
  calc
    ∫ ω : Fin n → α, ((1 + (T ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ)
        ≤ (((1 - δ) * M) ^ 2)⁻¹ + (Measure.pi μ).real A := hsplit_int
    _ ≤ (N₀ ^ 2)⁻¹ * ((1 - δ) * (1 - 2 / N₀))⁻¹ ^ 2 + (N₀ ^ 2)⁻¹ * (2949120 / N₀) :=
        add_le_add hterm1 hterm2
    _ = (N₀ ^ 2)⁻¹ * (1 + errChernoff N₀) := by rw [errChernoff_def]; ring

private lemma integral_inv_one_add_mul_poissonBinomial_le {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset (Fin n)) {Q₁ Q₂ : α → Prop} [DecidablePred Q₁] [DecidablePred Q₂]
    (hQ₁ : MeasurableSet {z | Q₁ z}) (hQ₂ : MeasurableSet {z | Q₂ z})
    {N₁ N₂ N₀ : ℝ} (hN₀ : 16 ≤ N₀) (hN₁ : N₀ ≤ N₁) (hN₂ : N₀ ≤ N₂)
    (hM₁ : N₁ - 2 ≤ ∑ k ∈ s, (μ k).real {z | Q₁ z})
    (hM₂ : N₂ - 2 ≤ ∑ k ∈ s, (μ k).real {z | Q₂ z}) :
    let T₁ : (Fin n → α) → ℕ := fun ω ↦ (s.filter fun k : Fin n ↦ Q₁ (ω k)).card
    let T₂ : (Fin n → α) → ℕ := fun ω ↦ (s.filter fun k : Fin n ↦ Q₂ (ω k)).card
    ∫ ω : Fin n → α, ((1 + (T₁ ω : ℝ)) * (1 + (T₂ ω : ℝ)))⁻¹ ∂(Measure.pi μ) ≤
      (N₁ * N₂)⁻¹ * (1 + errChernoff N₀) := by
  classical
  intro T₁ T₂
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  have h1 := integral_inv_one_add_sq_poissonBinomial_le μ s hQ₁ (hN₀.trans hN₁) hM₁
  have h2 := integral_inv_one_add_sq_poissonBinomial_le μ s hQ₂ (hN₀.trans hN₂) hM₂
  have h1' : ∫ ω : Fin n → α, ((1 + (T₁ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ) ≤
      (N₁ ^ 2)⁻¹ * (1 + errChernoff N₀) :=
    h1.trans (mul_le_mul_of_nonneg_left
      (by linarith [errChernoff_antitone hN₀ hN₁]) (by positivity))
  have h2' : ∫ ω : Fin n → α, ((1 + (T₂ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ) ≤
      (N₂ ^ 2)⁻¹ * (1 + errChernoff N₀) :=
    h2.trans (mul_le_mul_of_nonneg_left
      (by linarith [errChernoff_antitone hN₀ hN₂]) (by positivity))
  have hT_meas : ∀ (Q : α → Prop) [DecidablePred Q], MeasurableSet {z | Q z} →
      Measurable fun ω : Fin n → α ↦ (s.filter fun k : Fin n ↦ Q (ω k)).card :=
    fun Q _ hQ ↦ by
      have heq : (fun ω : Fin n → α ↦ (s.filter fun k : Fin n ↦ Q (ω k)).card) =
          fun ω ↦ ∑ k ∈ s, if Q (ω k) then 1 else 0 := by
        ext ω; rw [Finset.card_filter]
      rw [heq]
      exact Finset.measurable_sum s fun k _ ↦
        Measurable.ite (hQ.preimage (measurable_pi_apply k)) measurable_const measurable_const
  have hT1_m : Measurable T₁ := hT_meas Q₁ hQ₁
  have hT2_m : Measurable T₂ := hT_meas Q₂ hQ₂
  have hT_sq_int : ∀ (T : (Fin n → α) → ℕ), Measurable T →
      Integrable (fun ω ↦ (1 + (T ω : ℝ))⁻¹ ^ 2) (Measure.pi μ) := fun T hTm ↦ by
    refine Integrable.of_bound
      ((((measurable_const.add (measurable_from_top.comp hTm)).inv).pow_const
        2).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ha : (1 + (T ω : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T ω)])
    nlinarith [show (0 : ℝ) ≤ (1 + (T ω : ℝ))⁻¹ by positivity]
  have hprod_int : Integrable (fun ω ↦ (1 + (T₁ ω : ℝ))⁻¹ * (1 + (T₂ ω : ℝ))⁻¹)
      (Measure.pi μ) := by
    refine Integrable.of_bound
      ((((measurable_const.add (measurable_from_top.comp hT1_m)).inv).mul
        ((measurable_const.add (measurable_from_top.comp hT2_m)).inv)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ha : (1 + (T₁ ω : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T₁ ω)])
    have hb : (1 + (T₂ ω : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T₂ ω)])
    nlinarith [show (0 : ℝ) ≤ (1 + (T₁ ω : ℝ))⁻¹ by positivity,
      show (0 : ℝ) ≤ (1 + (T₂ ω : ℝ))⁻¹ by positivity]
  have hcs := integral_mul_le_sqrt_mul_sqrt (P := Measure.pi μ)
    (f := fun ω ↦ (1 + (T₁ ω : ℝ))⁻¹) (g := fun ω ↦ (1 + (T₂ ω : ℝ))⁻¹)
    (hT_sq_int T₁ hT1_m) (hT_sq_int T₂ hT2_m) hprod_int
  have h_eq :
      (fun ω : Fin n → α ↦ ((1 + (T₁ ω : ℝ)) * (1 + (T₂ ω : ℝ)))⁻¹) =
        fun ω ↦ (1 + (T₁ ω : ℝ))⁻¹ * (1 + (T₂ ω : ℝ))⁻¹ := by
    ext ω; rw [mul_inv]
  have hsq_eq : ∀ (T : (Fin n → α) → ℕ),
      (fun ω ↦ ((1 + (T ω : ℝ))⁻¹) ^ 2) = fun ω ↦ ((1 + (T ω : ℝ)) ^ 2)⁻¹ := fun T ↦ by
    ext ω; rw [inv_pow]
  rw [h_eq]
  rw [hsq_eq T₁, hsq_eq T₂] at hcs
  have h_err_nn : 0 ≤ 1 + errChernoff N₀ := by linarith [errChernoff_nonneg hN₀]
  have h_sqrt1 : √(∫ ω : Fin n → α, ((1 + (T₁ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ)) ≤
      N₁⁻¹ * √(1 + errChernoff N₀) := by
    refine (Real.sqrt_le_sqrt h1').trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hN₁_pos.le]
  have h_sqrt2 : √(∫ ω : Fin n → α, ((1 + (T₂ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ)) ≤
      N₂⁻¹ * √(1 + errChernoff N₀) := by
    refine (Real.sqrt_le_sqrt h2').trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hN₂_pos.le]
  calc
    ∫ ω : Fin n → α, (1 + (T₁ ω : ℝ))⁻¹ * (1 + (T₂ ω : ℝ))⁻¹ ∂(Measure.pi μ)
        ≤ √(∫ ω, ((1 + (T₁ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ)) *
            √(∫ ω, ((1 + (T₂ ω : ℝ)) ^ 2)⁻¹ ∂(Measure.pi μ)) := hcs
    _ ≤ (N₁⁻¹ * √(1 + errChernoff N₀)) * (N₂⁻¹ * √(1 + errChernoff N₀)) :=
        mul_le_mul h_sqrt1 h_sqrt2 (Real.sqrt_nonneg _) (by positivity)
    _ = (N₁ * N₂)⁻¹ * (√(1 + errChernoff N₀) * √(1 + errChernoff N₀)) := by
        rw [mul_inv]; ring
    _ = (N₁ * N₂)⁻¹ * (1 + errChernoff N₀) := by
        rw [Real.mul_self_sqrt h_err_nn]

end HeteroProductAndChernoff

/-! ### Section 3: Deterministic Engine Bounds -/

section DeterministicEngine

lemma integrable_det_outer_of_ae_le {K m p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t)
    {F : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) → ℝ} {B : ℝ}
    (hFm : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      F q.1 q.2)
    (hF0 : ∀ zStar D, 0 ≤ F zStar D)
    (hFbd : ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂detTrainingDataMeasure K m p a b, F zStar D ≤ B) :
    Integrable (fun zStar ↦ ∫ D, F zStar D ∂detTrainingDataMeasure K m p a b)
      (clusterPointMeasure K p a b) := by
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := detTrainingDataMeasure K m p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have hmeas : StronglyMeasurable (fun zStar ↦ ∫ D, F zStar D ∂DMeas) :=
    hFm.stronglyMeasurable.integral_prod_right'
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max B 0) ?_
  filter_upwards [hFbd] with zStar hzStar
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun D ↦ hF0 zStar D)]
  have hD_int : Integrable (F zStar) DMeas := by
    refine Integrable.of_bound
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max B 0) ?_
    filter_upwards [hzStar] with D hD
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 zStar D)]
    exact hD.trans (le_max_left B 0)
  have hm := integral_mono_ae hD_int (integrable_const B) hzStar
  rw [integral_const, probReal_univ, one_smul] at hm
  exact hm.trans (le_max_left B 0)

lemma measurable_det_avg_weight {K m p L : ℕ}
    {Pθ : Measure (Fin L → Fin p)} [IsFiniteMeasure Pθ]
    {W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ}
    (hW_meas : ∀ θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        W q.1 q.2 θ i) (i : Fin (K * m)) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
      ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ := by
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin (K * m) → Fin K × (Fin p → ℝ)) ↦
        ∫ θ : Fin L → Fin p, W q.1 q.2 θ i ∂Pθ) =
      fun q ↦ ∑ θ : Fin L → Fin p, Pθ.real {θ} * W q.1 q.2 θ i := by
    ext q
    rw [integral_fintype (Integrable.of_finite : Integrable _ Pθ)]
    refine Finset.sum_congr rfl fun θ _ ↦ smul_eq_mul _ _
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun θ _ ↦ (hW_meas θ i).const_mul _

lemma ae_det_Fne_le {K m p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {prob : Fin p → unitInterval}
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ}
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1) :
    ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
        (∑ j ∈ S, (∑ i : Fin (K * m),
          (∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) *
            ((D i).2 j - zStar.2 j)) ^ 2) ≤
          (S.card : ℝ) * ((K * m : ℕ) : ℝ) ^ 2 *
            (2 * (Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|)) ^ 2 := by
  have : IsProbabilityMeasure (forestSplitMeasure L prob) :=
    isProbabilityMeasure_forestSplitMeasure L prob hprob
  filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
  filter_upwards [detTrainingDataMeasure_ae_mem_Ioo (m := m) (p := p) hab] with D hD
  have hD' : ∀ i : Fin (K * m), ∀ j : Fin p, (D i).2 j ∈ Set.Ioo (a (D i).1) (b (D i).1) :=
    fun i j ↦ (hD i).2 j
  have hcoord := fun j ↦ abs_sum_weight_mul_sub_sq_le
    (Pθ := forestSplitMeasure L prob) hW_bdd hzStar hD' j
  exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring)

lemma ae_det_Ftot_le {K m p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) (prob : Fin p → unitInterval)
    (hprob : ∑ j : Fin p, (prob j : ℝ) = 1) (S : Finset (Fin p))
    {W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ}
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1) :
    let M_base := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    ∀ᵐ zStar ∂clusterPointMeasure K p a b,
      ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
        (∑ j ∈ S,
          ((∑ i : Fin (K * m),
            (∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) *
              ((D i).2 j - zStar.2 j)) -
            (1 - ∑ i : Fin (K * m),
              ∫ θ : Fin L → Fin p, W zStar D θ i ∂forestSplitMeasure L prob) *
              zStar.2 j) ^ 2) ≤
          (S.card : ℝ) * (((K * m : ℕ) : ℝ) * (2 * M_base) +
            (1 + ((K * m : ℕ) : ℝ)) * M_base) ^ 2 := by
  let Pθ := forestSplitMeasure L prob
  have : IsProbabilityMeasure Pθ := isProbabilityMeasure_forestSplitMeasure L prob hprob
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hM0 : 0 ≤ M_base := (le_max_of_le_left (abs_nonneg _)).trans
    (Finset.le_sup' (fun t : Fin K ↦ max |a t| |b t|) (Finset.mem_univ (0 : Fin K)))
  filter_upwards [clusterPointMeasure_ae_mem_Ioo (p := p) hab] with zStar hzStar
  filter_upwards [detTrainingDataMeasure_ae_mem_Ioo (m := m) (p := p) hab] with D hD
  have hD' : ∀ i : Fin (K * m), ∀ j : Fin p, (D i).2 j ∈ Set.Ioo (a (D i).1) (b (D i).1) :=
    fun i j ↦ (hD i).2 j
  have hterm : ∀ j : Fin p,
      ((∑ i : Fin (K * m), (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
        (1 - ∑ i : Fin (K * m), ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * zStar.2 j) ^ 2 ≤
        (((K * m : ℕ) : ℝ) * (2 * M_base) + (1 + ((K * m : ℕ) : ℝ)) * M_base) ^ 2 := fun j ↦ by
    have ha1 := abs_sum_weight_mul_sub_sq_le (Pθ := Pθ) hW_bdd hzStar hD' j
    have ha1_abs : |∑ i : Fin (K * m), (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)| ≤
        ((K * m : ℕ) : ℝ) * (2 * M_base) := by
      have hnM : 0 ≤ ((K * m : ℕ) : ℝ) * (2 * M_base) := by positivity
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hnM]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs, mul_pow]
      exact ha1
    have hw_abs : |1 - ∑ i : Fin (K * m), ∫ θ, W zStar D θ i ∂Pθ| ≤ 1 + ((K * m : ℕ) : ℝ) := by
      have hw_sum : ∑ i : Fin (K * m), |∫ θ, W zStar D θ i ∂Pθ| ≤ ((K * m : ℕ) : ℝ) := by
        have hpt : ∀ i : Fin (K * m), |∫ θ, W zStar D θ i ∂Pθ| ≤ 1 := fun i ↦ by
          have h0 : 0 ≤ ∫ θ, W zStar D θ i ∂Pθ := integral_nonneg fun θ ↦ (hW_bdd θ zStar D i).1
          have h1 : ∫ θ, W zStar D θ i ∂Pθ ≤ ∫ _θ : Fin L → Fin p, (1 : ℝ) ∂Pθ :=
            integral_mono (Integrable.of_finite : Integrable _ Pθ)
              (integrable_const _) fun θ ↦ (hW_bdd θ zStar D i).2
          rw [abs_of_nonneg h0]
          simpa using h1
        exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
      exact (abs_sub _ _).trans (by
        rw [abs_one]
        exact add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans hw_sum))
    have hz_abs : |zStar.2 j| ≤ M_base := abs_coord_le_sup_of_mem_Ioo hzStar j
    have ha2_abs : |(1 - ∑ i : Fin (K * m), ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 j| ≤
        (1 + ((K * m : ℕ) : ℝ)) * M_base := by
      rw [abs_mul]
      exact mul_le_mul hw_abs hz_abs (abs_nonneg _) (by positivity)
    have htot_abs :
        |(∑ i : Fin (K * m), (∫ θ, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) -
          (1 - ∑ i : Fin (K * m), ∫ θ, W zStar D θ i ∂Pθ) * zStar.2 j| ≤
          ((K * m : ℕ) : ℝ) * (2 * M_base) + (1 + ((K * m : ℕ) : ℝ)) * M_base :=
      (abs_sub _ _).trans (add_le_add ha1_abs ha2_abs)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htot_abs 2
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

lemma det_diag_sum_theta_le {K m p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (W_fn : (Fin (K * m) → Fin K × (Fin p → ℝ)) → Fin (K * m) → ℝ)
    (E_fn : (Fin K × (Fin p → ℝ)) → Prop)
    (hW_eq : ∀ D i, W_fn D i = rfIndicatorCellWeight E_fn D i)
    (hE_meas : MeasurableSet {z | E_fn z})
    {M_x pmin Cw s : ℝ} (_hM_nonneg : 0 ≤ M_x)
    (hRow_bdd : ∀ t : Fin K, ∀ᵐ z ∂detClusterRowMeasure K p a b t, |z.2 j - zStar.2 j| ≤ M_x)
    (hD_bdd : ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
      ∀ i : Fin (K * m), |(D i).2 j - zStar.2 j| ≤ M_x)
    (hW_measD : ∀ i, Measurable fun D ↦ W_fn D i)
    (hW_le1 : ∀ D i, 0 ≤ W_fn D i ∧ W_fn D i ≤ 1)
    (hpmin : 0 < pmin) (_hCw : 0 ≤ Cw) (_hs : 0 ≤ s)
    (hN : 16 ≤ ((K * m : ℕ) : ℝ) * pmin)
    (hp_lb : pmin ≤ (clusterPointMeasure K p a b).real {z | E_fn z})
    (hL2 : ∀ z, E_fn z → |z.2 j - zStar.2 j| ≤ 2 * Cw * s) :
    ∑ i₀ : Fin (K * m),
        ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ), W_fn D i₀ ^ 2 * ((D i₀).2 j - zStar.2 j) ^ 2
          ∂detTrainingDataMeasure K m p a b ≤
      (4 * (1 + errChernoff (((K * m : ℕ) : ℝ) * pmin)) / (((K * m : ℕ) : ℝ) * pmin)) *
        Cw ^ 2 * s ^ 2 := by
  classical
  let n : ℕ := K * m
  let μ : Fin n → Measure (Fin K × (Fin p → ℝ)) := fun i ↦
    detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1
  have : ∀ i : Fin n, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_detClusterRowMeasure K p hab _
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := detTrainingDataMeasure K m p a b
  have hDMeas : DMeas = Measure.pi μ := detTrainingDataMeasure_def K m p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have hW_ite : ∀ D i, W_fn D i =
      if E_fn (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E_fn (D k)).card : ℝ)⁻¹
      else 0 := fun D i ↦ (hW_eq D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  let Δ : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ z.2 j - zStar.2 j
  have hΔ_meas : Measurable Δ := (measurable_pi_apply j).comp measurable_snd |>.sub_const _
  let F : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ if E_fn z then Δ z ^ 2 else 0
  have hF_meas : Measurable F := Measurable.ite hE_meas (hΔ_meas.pow_const 2) measurable_const
  have hpE_pos : 0 < ZMeas.real {z | E_fn z} := hpmin.trans_le hp_lb
  let N₀ : ℝ := (n : ℝ) * pmin
  let N_E : ℝ := (n : ℝ) * ZMeas.real {z | E_fn z}
  have hN_le : N₀ ≤ N_E := mul_le_mul_of_nonneg_left hp_lb (Nat.cast_nonneg n)
  have hNE_16 : 16 ≤ N_E := hN.trans hN_le
  have h_err_nn : 0 ≤ 1 + errChernoff N₀ := by linarith [errChernoff_nonneg hN]
  have hM_sum : ∑ k : Fin n, (μ k).real {z | E_fn z} = N_E :=
    sum_real_detClusterRow_eq hab hE_meas
  have hterm : ∀ i₀ : Fin n,
      ∫ D : Fin n → Fin K × (Fin p → ℝ), W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas ≤
        (μ i₀).real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2) *
          ((N_E ^ 2)⁻¹ * (1 + errChernoff N₀)) := fun i₀ ↦ by
    let s₀ : Finset (Fin n) := Finset.univ.erase i₀
    let T1 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
      (s₀.filter fun k : Fin n ↦ E_fn (D k)).card
    let G : (Fin n → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦ ((1 + (T1 D : ℝ)) ^ 2)⁻¹
    have hT1_eq : ∀ D,
        (Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ E_fn (D k)).card = T1 D := fun D ↦ by
      congr 1; ext k; simp [s₀, Finset.mem_erase, and_comm]
    have hdom : ∀ D, W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ≤ F (D i₀) * G D := fun D ↦ by
      have hw := weight_le_inv_one_of_eq (hW_ite D) i₀
      rw [hT1_eq D] at hw
      have hwsq : W_fn D i₀ ^ 2 ≤
          if E_fn (D i₀) then ((1 + (T1 D : ℝ)) ^ 2)⁻¹ else 0 := by
        have h2 := pow_le_pow_left₀ (hW_le1 D i₀).1 hw 2
        by_cases hE : E_fn (D i₀)
        · simpa only [hE, ↓reduceIte, inv_pow] using h2
        · simpa only [hE, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            using h2
      refine (mul_le_mul_of_nonneg_right hwsq (sq_nonneg _)).trans_eq ?_
      dsimp only [F, G]
      by_cases hE : E_fn (D i₀)
      · simp only [hE, ↓reduceIte, mul_comm]
      · simp only [hE, ↓reduceIte, zero_mul]
    have hint_lhs : Integrable (fun D ↦ W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2) DMeas :=
      integrable_W_sq_mul_Δ_sq (hW_measD i₀) hΔ_meas (fun D ↦ hW_le1 D i₀) hD_bdd
    have hF_int : Integrable F (μ i₀) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable (M_x ^ 2) ?_
      filter_upwards [hRow_bdd (finProdFinEquiv.symm i₀).1] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; split_ifs <;> positivity)]
      dsimp only [F]; split_ifs
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      · exact sq_nonneg M_x
    have hG_le1 : ∀ D, ‖G D‖ ≤ 1 := fun D ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [G]; positivity)]
      exact inv_le_one_of_one_le₀ (by
        have : (1 : ℝ) ≤ 1 + (T1 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T1 D)]
        nlinarith)
    have hG_meas : Measurable G := by
      refine ((measurable_const.add ?_).pow_const 2).inv
      have heq : (fun D ↦ (T1 D : ℝ)) = fun D ↦ ∑ k ∈ s₀, if E_fn (D k) then (1 : ℝ) else 0 := by
        ext D; dsimp only [T1]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [heq]
      exact Finset.measurable_sum s₀ fun k _ ↦
        Measurable.ite (hE_meas.preimage (measurable_pi_apply k)) measurable_const measurable_const
    have hG_int : Integrable G DMeas :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_le1)
    have hFG_int : Integrable (fun D ↦ F (D i₀) * G D) DMeas := by
      refine Integrable.of_bound
        ((hF_meas.comp (measurable_pi_apply i₀)).mul hG_meas).aestronglyMeasurable (M_x ^ 2) ?_
      filter_upwards [hD_bdd] with D hD
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |F (D i₀)| ≤ M_x ^ 2 := by
        dsimp only [F]; split_ifs
        · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD i₀) 2
        · simpa using sq_nonneg M_x
      have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
      nlinarith [abs_nonneg (F (D i₀)), abs_nonneg (G D)]
    have hG_indep : ∀ D D' : Fin n → Fin K × (Fin p → ℝ),
        (∀ k ≠ i₀, D k = D' k) → G D = G D' := fun D D' hD' ↦ by
      have h1 : T1 D = T1 D' := congrArg Finset.card
        (Finset.filter_congr fun k hk ↦ by rw [hD' k (Finset.ne_of_mem_erase hk)])
      dsimp only [G]; rw [h1]
    have hsplit : ∫ D, F (D i₀) * G D ∂DMeas = (∫ z, F z ∂(μ i₀)) * ∫ D, G D ∂DMeas := by
      rw [hDMeas]
      exact integral_pi_splitOne_hetero μ i₀ F G hG_indep hF_int (by rwa [← hDMeas])
    have hF_le : ∫ z, F z ∂(μ i₀) ≤ (μ i₀).real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2) := by
      have hpt : ∀ z, F z ≤ (if E_fn z then (1 : ℝ) else 0) * (4 * Cw ^ 2 * s ^ 2) := fun z ↦ by
        dsimp only [F]; split_ifs with hE
        · rw [one_mul]
          calc
            Δ z ^ 2 = |Δ z| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * Cw * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hL2 z hE) 2
            _ = 4 * Cw ^ 2 * s ^ 2 := by ring
        · simp
      have hind_int : Integrable (fun z ↦ (if E_fn z then (1 : ℝ) else 0) *
          (4 * Cw ^ 2 * s ^ 2)) (μ i₀) :=
        ((Integrable.indicator (integrable_const (1 : ℝ)) hE_meas).congr
          (ae_of_all _ fun z ↦ by simp [Set.indicator])).mul_const _
      have hm := integral_mono hF_int hind_int hpt
      rw [integral_mul_const] at hm
      have hind_eq : ∫ z, (if E_fn z then (1 : ℝ) else 0) ∂(μ i₀) =
          (μ i₀).real {z | E_fn z} := by
        rw [show (fun z ↦ if E_fn z then (1 : ℝ) else 0) =
            ({z | E_fn z} : Set (Fin K × (Fin p → ℝ))).indicator 1 from by
          ext z; simp [Set.indicator], integral_indicator_one hE_meas]
      rwa [hind_eq] at hm
    have hM_s₀ : N_E - 2 ≤ ∑ k ∈ s₀, (μ k).real {z | E_fn z} := by
      have hsum_er := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ (μ k).real {z | E_fn z})
        (Finset.mem_univ i₀)
      have hle1 : (μ i₀).real {z | E_fn z} ≤ 1 := measureReal_le_one
      have hs₀_eq : ∑ k ∈ s₀, (μ k).real {z | E_fn z} = N_E - (μ i₀).real {z | E_fn z} := by
        linarith [hM_sum, hsum_er]
      linarith
    have hG_bd : ∫ D, G D ∂DMeas ≤ (N_E ^ 2)⁻¹ * (1 + errChernoff N₀) := by
      rw [hDMeas]
      have hb := integral_inv_one_add_sq_poissonBinomial_le μ s₀ hE_meas hNE_16 hM_s₀
      exact hb.trans (mul_le_mul_of_nonneg_left
        (by linarith [errChernoff_antitone hN hN_le]) (by positivity))
    have hG_nn : 0 ≤ ∫ D, G D ∂DMeas := integral_nonneg fun D ↦ by dsimp only [G]; positivity
    calc
      ∫ D, W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas
          ≤ ∫ D, F (D i₀) * G D ∂DMeas := integral_mono hint_lhs hFG_int hdom
      _ = (∫ z, F z ∂(μ i₀)) * ∫ D, G D ∂DMeas := hsplit
      _ ≤ ((μ i₀).real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2)) *
            ((N_E ^ 2)⁻¹ * (1 + errChernoff N₀)) :=
          mul_le_mul hF_le hG_bd hG_nn (by positivity)
  calc
    ∑ i₀ : Fin n, ∫ D, W_fn D i₀ ^ 2 * Δ (D i₀) ^ 2 ∂DMeas
        ≤ ∑ i₀ : Fin n, (μ i₀).real {z | E_fn z} * (4 * Cw ^ 2 * s ^ 2) *
            ((N_E ^ 2)⁻¹ * (1 + errChernoff N₀)) := Finset.sum_le_sum fun i₀ _ ↦ hterm i₀
    _ = N_E * (4 * Cw ^ 2 * s ^ 2) * ((N_E ^ 2)⁻¹ * (1 + errChernoff N₀)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hM_sum]
    _ = (4 * (1 + errChernoff N₀) / N_E) * Cw ^ 2 * s ^ 2 := by
        have hNE0 : N_E ≠ 0 := by linarith
        field_simp [hNE0]
    _ ≤ (4 * (1 + errChernoff N₀) / N₀) * Cw ^ 2 * s ^ 2 := by
        have hc : 4 * (1 + errChernoff N₀) / N_E ≤ 4 * (1 + errChernoff N₀) / N₀ :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hN_le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (sq_nonneg _)

private lemma det_abs_indicator_abs_le {α : Type*} (S : Set α) (f : α → ℝ) {z : α} {M : ℝ}
    (hM : 0 ≤ M) (hf : |f z| ≤ M) :
    |S.indicator (fun x ↦ |f x|) z| ≤ M := by
  classical
  rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z), Set.indicator_apply]
  split_ifs
  · exact hf
  · exact hM

private lemma det_integrable_prod_W_mul_Δ {n K p : ℕ}
    {DMeas : Measure (Fin n → Fin K × (Fin p → ℝ))} [IsFiniteMeasure DMeas]
    {w₁ w₂ : (Fin n → Fin K × (Fin p → ℝ)) → ℝ} {Δ : Fin K × (Fin p → ℝ) → ℝ}
    {i₁ i₂ : Fin n} {M_x : ℝ}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (hΔ : Measurable Δ)
    (hb₁ : ∀ D, 0 ≤ w₁ D ∧ w₁ D ≤ 1) (hb₂ : ∀ D, 0 ≤ w₂ D ∧ w₂ D ≤ 1)
    (hD_bdd : ∀ᵐ D ∂DMeas, ∀ i : Fin n, |Δ (D i)| ≤ M_x) :
    Integrable (fun D ↦ w₁ D * w₂ D * Δ (D i₁) * Δ (D i₂)) DMeas := by
  refine Integrable.of_bound
    ((((hw₁.mul hw₂).mul (hΔ.comp (measurable_pi_apply i₁))).mul
      (hΔ.comp (measurable_pi_apply i₂))).aestronglyMeasurable) (M_x ^ 2) ?_
  filter_upwards [hD_bdd] with D hD
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (hb₁ D).1, abs_of_nonneg (hb₂ D).1]
  have hw12 : w₁ D * w₂ D ≤ 1 :=
    (mul_le_of_le_one_left (hb₂ D).1 (hb₁ D).2).trans (hb₂ D).2
  have hM_nn : 0 ≤ M_x := (abs_nonneg _).trans (hD i₁)
  have h12 : |Δ (D i₁)| * |Δ (D i₂)| ≤ M_x ^ 2 :=
    (mul_le_mul (hD i₁) (hD i₂) (abs_nonneg _) hM_nn).trans_eq (sq M_x).symm
  calc
    w₁ D * w₂ D * |Δ (D i₁)| * |Δ (D i₂)|
        = (w₁ D * w₂ D) * (|Δ (D i₁)| * |Δ (D i₂)|) := by ring
    _ ≤ 1 * M_x ^ 2 := mul_le_mul hw12 h12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = M_x ^ 2 := one_mul _

lemma det_offdiag_sum_theta_le {K m p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t)
    (zStar : Fin K × (Fin p → ℝ)) (j : Fin p)
    (W₁ W₂ : (Fin (K * m) → Fin K × (Fin p → ℝ)) → Fin (K * m) → ℝ)
    (E₁ E₂ : (Fin K × (Fin p → ℝ)) → Prop)
    (hW₁ : ∀ D i, W₁ D i = rfIndicatorCellWeight E₁ D i)
    (hW₂ : ∀ D i, W₂ D i = rfIndicatorCellWeight E₂ D i)
    (hE₁ : MeasurableSet {z | E₁ z}) (hE₂ : MeasurableSet {z | E₂ z})
    {M_x pmin Cw s₁ s₂ : ℝ} (hM_nonneg : 0 ≤ M_x)
    (hRow_bdd : ∀ t : Fin K, ∀ᵐ z ∂detClusterRowMeasure K p a b t, |z.2 j - zStar.2 j| ≤ M_x)
    (hD_bdd : ∀ᵐ D ∂detTrainingDataMeasure K m p a b,
      ∀ i : Fin (K * m), |(D i).2 j - zStar.2 j| ≤ M_x)
    (hW₁_meas : ∀ i, Measurable fun D ↦ W₁ D i)
    (hW₂_meas : ∀ i, Measurable fun D ↦ W₂ D i)
    (hW₁_le1 : ∀ D i, 0 ≤ W₁ D i ∧ W₁ D i ≤ 1)
    (hW₂_le1 : ∀ D i, 0 ≤ W₂ D i ∧ W₂ D i ≤ 1)
    (_hpmin : 0 < pmin) (hCw : 0 ≤ Cw) (hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂)
    (hN : 16 ≤ ((K * m : ℕ) : ℝ) * pmin)
    (hp₁ : pmin ≤ (clusterPointMeasure K p a b).real {z | E₁ z})
    (hp₂ : pmin ≤ (clusterPointMeasure K p a b).real {z | E₂ z})
    (hL₁ : ∫ z, Set.indicator {z | E₁ z} (fun z ↦ |z.2 j - zStar.2 j|) z
        ∂(clusterPointMeasure K p a b) ≤
      (clusterPointMeasure K p a b).real {z | E₁ z} * Cw * s₁)
    (hL₂ : ∫ z, Set.indicator {z | E₂ z} (fun z ↦ |z.2 j - zStar.2 j|) z
        ∂(clusterPointMeasure K p a b) ≤
      (clusterPointMeasure K p a b).real {z | E₂ z} * Cw * s₂) :
    ∑ i₁ : Fin (K * m), ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ D : Fin (K * m) → Fin K × (Fin p → ℝ),
          W₁ D i₁ * W₂ D i₂ * ((D i₁).2 j - zStar.2 j) * ((D i₂).2 j - zStar.2 j)
          ∂detTrainingDataMeasure K m p a b ≤
      (1 + errChernoff (((K * m : ℕ) : ℝ) * pmin)) * Cw ^ 2 * (s₁ * s₂) := by
  classical
  let n : ℕ := K * m
  let μ : Fin n → Measure (Fin K × (Fin p → ℝ)) := fun i ↦
    detClusterRowMeasure K p a b (finProdFinEquiv.symm i).1
  have : ∀ i : Fin n, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_detClusterRowMeasure K p hab _
  let ZMeas := clusterPointMeasure K p a b
  let DMeas := detTrainingDataMeasure K m p a b
  have hDMeas : DMeas = Measure.pi μ := detTrainingDataMeasure_def K m p a b
  have : IsProbabilityMeasure ZMeas := isProbabilityMeasure_clusterPointMeasure K p hab
  have : IsProbabilityMeasure DMeas := isProbabilityMeasure_detTrainingDataMeasure K m p hab
  have hW₁_ite : ∀ D i, W₁ D i =
      if E₁ (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E₁ (D k)).card : ℝ)⁻¹
      else 0 := fun D i ↦ (hW₁ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  have hW₂_ite : ∀ D i, W₂ D i =
      if E₂ (D i)
      then ((Finset.univ.filter fun k : Fin n ↦ E₂ (D k)).card : ℝ)⁻¹
      else 0 := fun D i ↦ (hW₂ D i).trans (rfIndicatorCellWeight_eq_ite _ D i)
  let Δ : (Fin K × (Fin p → ℝ)) → ℝ := fun z ↦ z.2 j - zStar.2 j
  have hΔ_meas : Measurable Δ := (measurable_pi_apply j).comp measurable_snd |>.sub_const _
  let F1 : (Fin K × (Fin p → ℝ)) → ℝ :=
    Set.indicator {z | E₁ z} (fun z ↦ |z.2 j - zStar.2 j|)
  let F2 : (Fin K × (Fin p → ℝ)) → ℝ :=
    Set.indicator {z | E₂ z} (fun z ↦ |z.2 j - zStar.2 j|)
  have hF1_meas : Measurable F1 := (continuous_abs.measurable.comp hΔ_meas).indicator hE₁
  have hF2_meas : Measurable F2 := (continuous_abs.measurable.comp hΔ_meas).indicator hE₂
  let N₀ : ℝ := (n : ℝ) * pmin
  let N₁ : ℝ := (n : ℝ) * ZMeas.real {z | E₁ z}
  let N₂ : ℝ := (n : ℝ) * ZMeas.real {z | E₂ z}
  have hN₁ : N₀ ≤ N₁ := mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg n)
  have hN₂ : N₀ ≤ N₂ := mul_le_mul_of_nonneg_left hp₂ (Nat.cast_nonneg n)
  have hM₁_sum : ∑ k : Fin n, (μ k).real {z | E₁ z} = N₁ := sum_real_detClusterRow_eq hab hE₁
  have hM₂_sum : ∑ k : Fin n, (μ k).real {z | E₂ z} = N₂ := sum_real_detClusterRow_eq hab hE₂
  have hF_int_row : ∀ (F : (Fin K × (Fin p → ℝ)) → ℝ) (E₀ : (Fin K × (Fin p → ℝ)) → Prop),
      F = Set.indicator {z | E₀ z} (fun z ↦ |z.2 j - zStar.2 j|) →
      Measurable F → ∀ t : Fin K, Integrable F (detClusterRowMeasure K p a b t) :=
    fun F E₀ hFeq hFm t ↦ by
      have : IsProbabilityMeasure (detClusterRowMeasure K p a b t) :=
        isProbabilityMeasure_detClusterRowMeasure K p hab t
      refine Integrable.of_bound hFm.aestronglyMeasurable M_x ?_
      filter_upwards [hRow_bdd t] with z hz
      rw [hFeq, Real.norm_eq_abs]
      exact det_abs_indicator_abs_le _ _ hM_nonneg hz
  have hF_int_t : ∀ (F : (Fin K × (Fin p → ℝ)) → ℝ) (E₀ : (Fin K × (Fin p → ℝ)) → Prop),
      F = Set.indicator {z | E₀ z} (fun z ↦ |z.2 j - zStar.2 j|) →
      Measurable F → ∀ t : Fin K, Integrable (fun x : Fin p → ℝ ↦ F (t, x))
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) :=
    fun F E₀ hFeq hFm t ↦ by
      have : IsProbabilityMeasure
          (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) :=
        isProbabilityMeasure_pi_uniform p (hab t)
      have hm_set : MeasurableSet {z : Fin K × (Fin p → ℝ) | |z.2 j - zStar.2 j| ≤ M_x} :=
        measurableSet_le (continuous_abs.measurable.comp hΔ_meas) measurable_const
      have hae : ∀ᵐ x : Fin p → ℝ
          ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)),
          |(t, x).2 j - zStar.2 j| ≤ M_x := by
        have h := hRow_bdd t
        rwa [detClusterRowMeasure_def, Measure.dirac_prod,
          ae_map_iff measurable_prodMk_left.aemeasurable hm_set] at h
      refine Integrable.of_bound (hFm.comp measurable_prodMk_left).aestronglyMeasurable M_x ?_
      filter_upwards [hae] with x hx
      rw [hFeq, Real.norm_eq_abs]
      exact det_abs_indicator_abs_le _ _ hM_nonneg hx
  have hterm : ∀ (i₁ : Fin n) (i₂ : Fin n), i₁ ≠ i₂ →
      ∫ D : Fin n → Fin K × (Fin p → ℝ),
          W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas ≤
        (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂)) *
          ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) := fun i₁ i₂ hne ↦ by
    let s₁₂ : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
    let T1 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
      (s₁₂.filter fun k : Fin n ↦ E₁ (D k)).card
    let T2 : (Fin n → Fin K × (Fin p → ℝ)) → ℕ := fun D ↦
      (s₁₂.filter fun k : Fin n ↦ E₂ (D k)).card
    let G : (Fin n → Fin K × (Fin p → ℝ)) → ℝ := fun D ↦
      ((1 + (T1 D : ℝ)) * (1 + (T2 D : ℝ)))⁻¹
    have hT1_eq : ∀ D,
        (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ E₁ (D k)).card = T1 D := fun D ↦ by
      congr 1; ext k; simp only [s₁₂, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
        ne_eq, true_and]; tauto
    have hT2_eq : ∀ D,
        (Finset.univ.filter fun k : Fin n ↦ k ≠ i₂ ∧ k ≠ i₁ ∧ E₂ (D k)).card = T2 D := fun D ↦ by
      congr 1; ext k; simp only [s₁₂, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
        ne_eq, true_and]; tauto
    have hdom : ∀ D, W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ≤
        F1 (D i₁) * F2 (D i₂) * G D := fun D ↦ by
      have hw1 := weight_le_inv_two_of_eq (hW₁_ite D) (i₁ := i₁) (i₂ := i₂)
      have hw2 := weight_le_inv_two_of_eq (hW₂_ite D) (i₁ := i₂) (i₂ := i₁)
      rw [hT1_eq D] at hw1
      rw [hT2_eq D] at hw2
      have h1 : W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ≤
          W₁ D i₁ * W₂ D i₂ * |Δ (D i₁)| * |Δ (D i₂)| := by
        have hw_nn : 0 ≤ W₁ D i₁ * W₂ D i₂ := mul_nonneg (hW₁_le1 D i₁).1 (hW₂_le1 D i₂).1
        calc
          W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂)
              = (W₁ D i₁ * W₂ D i₂) * (Δ (D i₁) * Δ (D i₂)) := by ring
          _ ≤ (W₁ D i₁ * W₂ D i₂) * (|Δ (D i₁)| * |Δ (D i₂)|) :=
              mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) hw_nn
          _ = W₁ D i₁ * W₂ D i₂ * |Δ (D i₁)| * |Δ (D i₂)| := by ring
      have h2 : W₁ D i₁ * W₂ D i₂ ≤
          (if E₁ (D i₁) then (1 + (T1 D : ℝ))⁻¹ else 0) *
          (if E₂ (D i₂) then (1 + (T2 D : ℝ))⁻¹ else 0) :=
        mul_le_mul hw1 hw2 (hW₂_le1 D i₂).1 (by split_ifs <;> positivity)
      have h3 : (if E₁ (D i₁) then (1 + (T1 D : ℝ))⁻¹ else 0) *
            (if E₂ (D i₂) then (1 + (T2 D : ℝ))⁻¹ else 0) *
            |Δ (D i₁)| * |Δ (D i₂)| =
          F1 (D i₁) * F2 (D i₂) * G D := by
        dsimp only [F1, F2, G, Δ]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hA : E₁ (D i₁) <;> by_cases hB : E₂ (D i₂)
        · simp only [hA, hB, ↓reduceIte, mul_inv]; ring
        · simp only [hA, hB, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hA, hB, ↓reduceIte, zero_mul]
        · simp only [hA, hB, ↓reduceIte, zero_mul]
      exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        (abs_nonneg _)).trans_eq h3)
    have hint_lhs : Integrable (fun D ↦ W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂)) DMeas :=
      det_integrable_prod_W_mul_Δ (hW₁_meas i₁) (hW₂_meas i₂) hΔ_meas
        (fun D ↦ hW₁_le1 D i₁) (fun D ↦ hW₂_le1 D i₂) hD_bdd
    have hT_meas : ∀ (E₀ : (Fin K × (Fin p → ℝ)) → Prop), MeasurableSet {z | E₀ z} →
        Measurable fun D : Fin n → Fin K × (Fin p → ℝ) ↦
          ((s₁₂.filter fun k : Fin n ↦ E₀ (D k)).card : ℝ) := fun E₀ hE₀ ↦ by
      classical
      have heq : (fun D : Fin n → Fin K × (Fin p → ℝ) ↦
            ((s₁₂.filter fun k : Fin n ↦ E₀ (D k)).card : ℝ)) =
          fun D ↦ ∑ k ∈ s₁₂, if E₀ (D k) then (1 : ℝ) else 0 := by
        ext D; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [heq]
      exact Finset.measurable_sum s₁₂ fun k _ ↦
        Measurable.ite (hE₀.preimage (measurable_pi_apply k)) measurable_const measurable_const
    have hG_meas : Measurable G :=
      ((measurable_const.add (hT_meas E₁ hE₁)).mul
        (measurable_const.add (hT_meas E₂ hE₂))).inv
    have hG_le1 : ∀ D, ‖G D‖ ≤ 1 := fun D ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [G]; positivity)]
      exact inv_le_one_of_one_le₀ (by
        have : (1 : ℝ) ≤ 1 + (T1 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T1 D)]
        have : (1 : ℝ) ≤ 1 + (T2 D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (T2 D)]
        nlinarith)
    have hG_int : Integrable G DMeas :=
      Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_le1)
    have hF2G_int : Integrable (fun D ↦ F2 (D i₂) * G D) DMeas := by
      refine Integrable.of_bound
        ((hF2_meas.comp (measurable_pi_apply i₂)).mul hG_meas).aestronglyMeasurable M_x ?_
      filter_upwards [hD_bdd] with D hD
      rw [Real.norm_eq_abs, abs_mul]
      have h2 : |F2 (D i₂)| ≤ M_x := det_abs_indicator_abs_le _ _ hM_nonneg (hD i₂)
      have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
      exact (mul_le_mul h2 hg (abs_nonneg _) hM_nonneg).trans_eq (mul_one M_x)
    have hRHS_int : Integrable (fun D ↦ F1 (D i₁) * F2 (D i₂) * G D) DMeas := by
      refine Integrable.of_bound
        (((hF1_meas.comp (measurable_pi_apply i₁)).mul
          (hF2_meas.comp (measurable_pi_apply i₂))).mul hG_meas).aestronglyMeasurable
        (M_x ^ 2) ?_
      filter_upwards [hD_bdd] with D hD
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |F1 (D i₁)| ≤ M_x := det_abs_indicator_abs_le _ _ hM_nonneg (hD i₁)
      have h2 : |F2 (D i₂)| ≤ M_x := det_abs_indicator_abs_le _ _ hM_nonneg (hD i₂)
      have hg := hG_le1 D; rw [Real.norm_eq_abs] at hg
      have h12 : |F1 (D i₁)| * |F2 (D i₂)| ≤ M_x ^ 2 :=
        (mul_le_mul h1 h2 (abs_nonneg _) hM_nonneg).trans_eq (sq M_x).symm
      exact (mul_le_mul h12 hg (abs_nonneg _) (sq_nonneg M_x)).trans_eq (mul_one (M_x ^ 2))
    have hG_indep : ∀ D D' : Fin n → Fin K × (Fin p → ℝ),
        (∀ k, k ≠ i₁ → k ≠ i₂ → D k = D' k) → G D = G D' := fun D D' hD' ↦ by
      have h1 : T1 D = T1 D' := congrArg Finset.card (Finset.filter_congr fun k hk ↦ by
        rw [hD' k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk)])
      have h2 : T2 D = T2 D' := congrArg Finset.card (Finset.filter_congr fun k hk ↦ by
        rw [hD' k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk)])
      dsimp only [G]; rw [h1, h2]
    have hsplit : ∫ D, F1 (D i₁) * F2 (D i₂) * G D ∂DMeas =
        (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂)) * ∫ D, G D ∂DMeas := by
      rw [hDMeas]
      exact integral_pi_splitTwo_hetero μ hne F1 F2 G hG_indep
        (hF_int_row F1 E₁ rfl hF1_meas _) (hF_int_row F2 E₂ rfl hF2_meas _)
        (by rwa [← hDMeas]) (by rwa [← hDMeas])
    have hs_lb : ∀ (E₀ : (Fin K × (Fin p → ℝ)) → Prop) {N_E : ℝ},
        ∑ k : Fin n, (μ k).real {z | E₀ z} = N_E →
        N_E - 2 ≤ ∑ k ∈ s₁₂, (μ k).real {z | E₀ z} := fun E₀ {N_E} hsum ↦ by
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ (μ k).real {z | E₀ z})
        (Finset.mem_univ i₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₁)
        (fun k : Fin n ↦ (μ k).real {z | E₀ z}) hi₂_mem
      have hb₁ : (μ i₁).real {z | E₀ z} ≤ 1 := measureReal_le_one
      have hb₂ : (μ i₂).real {z | E₀ z} ≤ 1 := measureReal_le_one
      dsimp only [s₁₂]
      linarith
    have hG_bd : ∫ D, G D ∂DMeas ≤ (N₁ * N₂)⁻¹ * (1 + errChernoff N₀) := by
      rw [hDMeas]
      exact integral_inv_one_add_mul_poissonBinomial_le μ s₁₂ hE₁ hE₂ hN hN₁ hN₂
        (hs_lb E₁ hM₁_sum) (hs_lb E₂ hM₂_sum)
    have hF1_nn : 0 ≤ ∫ z, F1 z ∂(μ i₁) :=
      integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z
    have hF2_nn : 0 ≤ ∫ z, F2 z ∂(μ i₂) :=
      integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z
    calc
      ∫ D, W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas
          ≤ ∫ D, F1 (D i₁) * F2 (D i₂) * G D ∂DMeas := integral_mono hint_lhs hRHS_int hdom
      _ = (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂)) * ∫ D, G D ∂DMeas := hsplit
      _ ≤ ((∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂))) *
            ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) :=
          mul_le_mul_of_nonneg_left hG_bd (mul_nonneg hF1_nn hF2_nn)
  have hsum_er_le :
      (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂))) ≤
        (∑ i₁ : Fin n, ∫ z, F1 z ∂(μ i₁)) * (∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂)) := by
    have hrow : ∀ i₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.erase i₁, (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂))) ≤
          (∫ z, F1 z ∂(μ i₁)) * (∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂)) := fun i₁ ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i₂ _ _ ↦
          integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
        (integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
    calc
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂))
          ≤ ∑ i₁ : Fin n, (∫ z, F1 z ∂(μ i₁)) * (∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂)) :=
            Finset.sum_le_sum fun i₁ _ ↦ hrow i₁
      _ = (∑ i₁ : Fin n, ∫ z, F1 z ∂(μ i₁)) * (∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂)) :=
            (Finset.sum_mul _ _ _).symm
  have hsum1 : ∑ i₁ : Fin n, ∫ z, F1 z ∂(μ i₁) ≤ N₁ * Cw * s₁ := by
    rw [sum_integral_detClusterRow_eq hab F1 (hF_int_t F1 E₁ rfl hF1_meas)]
    exact (mul_le_mul_of_nonneg_left hL₁ (Nat.cast_nonneg n)).trans_eq (by dsimp only [N₁]; ring)
  have hsum2 : ∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂) ≤ N₂ * Cw * s₂ := by
    rw [sum_integral_detClusterRow_eq hab F2 (hF_int_t F2 E₂ rfl hF2_meas)]
    exact (mul_le_mul_of_nonneg_left hL₂ (Nat.cast_nonneg n)).trans_eq (by dsimp only [N₂]; ring)
  have hN12_pos : 0 ≤ (N₁ * N₂)⁻¹ * (1 + errChernoff N₀) := by
    have := errChernoff_nonneg hN
    positivity
  have hN1_ne : N₁ ≠ 0 := by linarith
  have hN2_ne : N₂ ≠ 0 := by linarith
  calc
    ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∫ D : Fin n → Fin K × (Fin p → ℝ), W₁ D i₁ * W₂ D i₂ * Δ (D i₁) * Δ (D i₂) ∂DMeas
        ≤ ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
            (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂)) *
              ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ hi₂ ↦
            hterm i₁ i₂ (Finset.ne_of_mem_erase hi₂).symm
    _ = (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          (∫ z, F1 z ∂(μ i₁)) * (∫ z, F2 z ∂(μ i₂))) *
          ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) := by
          simp_rw [← Finset.sum_mul]
    _ ≤ ((∑ i₁ : Fin n, ∫ z, F1 z ∂(μ i₁)) * (∑ i₂ : Fin n, ∫ z, F2 z ∂(μ i₂))) *
          ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) :=
          mul_le_mul_of_nonneg_right hsum_er_le hN12_pos
    _ ≤ ((N₁ * Cw * s₁) * (N₂ * Cw * s₂)) * ((N₁ * N₂)⁻¹ * (1 + errChernoff N₀)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦
              integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
              (mul_nonneg (mul_nonneg (by linarith) hCw) hs₁))
            hN12_pos
    _ = (1 + errChernoff N₀) * Cw ^ 2 * (s₁ * s₂) := by
          field_simp [hN1_ne, hN2_ne]

end DeterministicEngine

end Papers.arxiv_2106_02589
