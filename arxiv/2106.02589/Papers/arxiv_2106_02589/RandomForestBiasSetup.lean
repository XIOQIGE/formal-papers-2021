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

public import Papers.arxiv_2106_02589.RandomForestBiasPrelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Setup, Measurability, and Asymptotics for Random Forest Bias (`arXiv:2106.02589`)

Foundational weight constructions, squared bias functionals, support/measurability lemmas,
Gaussian `β` quadratic expansions, and asymptotic ratio convergence lemmas supporting Section 2.4
and Appendices A.6--A.8 of `arXiv:2106.02589`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Forest Squared Bias Functionals, Supports, and Joint Measurability -/

section ForestBiasSetup

/-- Cluster coordinate box `∏_{j : Fin p} (a t, b t]` for uniform cluster `t`. -/
@[nolint defsWithUnderscore]
def unifClusterBox {K p : ℕ} (a b : Fin K → ℝ) (t : Fin K) : Set (Fin p → ℝ) :=
  Set.univ.pi fun _ : Fin p ↦ Set.Ioc (a t) (b t)

lemma unifClusterBox_def {K p : ℕ} (a b : Fin K → ℝ) (t : Fin K) :
    unifClusterBox a b t = Set.univ.pi fun _ : Fin p ↦ Set.Ioc (a t) (b t) := by rfl

/-- Generic cell-count indicator weight `1_{P (x i)} / #{k : P (x k)}` (`0` when empty). -/
@[nolint defsWithUnderscore]
def rfIndicatorCellWeight {n : ℕ} {α : Type*} (P : α → Prop) (x : Fin n → α)
    (i : Fin n) : ℝ :=
  @ite ℝ (P (x i)) (Classical.propDecidable _)
    ((@Finset.filter (Fin n) (fun k : Fin n ↦ P (x k))
      (fun k ↦ Classical.propDecidable (P (x k))) Finset.univ).card : ℝ)⁻¹
    0

lemma rfIndicatorCellWeight_def {n : ℕ} {α : Type*} (P : α → Prop) (x : Fin n → α)
    (i : Fin n) :
    rfIndicatorCellWeight P x i =
      @ite ℝ (P (x i)) (Classical.propDecidable _)
        ((@Finset.filter (Fin n) (fun k : Fin n ↦ P (x k))
          (fun k ↦ Classical.propDecidable (P (x k))) Finset.univ).card : ℝ)⁻¹
        0 := by rfl

lemma rfIndicatorCellWeight_eq_ite {n : ℕ} {α : Type*} (P : α → Prop) [inst : DecidablePred P]
    (x : Fin n → α) (i : Fin n) :
    rfIndicatorCellWeight P x i =
      if P (x i) then ((Finset.univ.filter fun k : Fin n ↦ P (x k)).card : ℝ)⁻¹ else 0 := by
  rw [rfIndicatorCellWeight_def]
  by_cases h : P (x i)
  · simp only [h, ↓reduceIte]
    have hdec : (fun k ↦ Classical.propDecidable (P (x k))) = fun k ↦ inst (x k) :=
      funext fun k ↦ Subsingleton.elim _ _
    rw [hdec]
  · simp [h]

/-- Ensemble weights built from `rfEnsembleWeight` using disjoint cluster boxes `unifClusterBox`
and within-cluster dyadic cells of width `b t - a t`. -/
@[nolint defsWithUnderscore]
def rfUnifEnsembleWeight (K n p L : ℕ) (a b : Fin K → ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) : ℝ :=
  rfEnsembleWeight (fun k ↦ (D k).2) (fun k ↦ (D k).1) (unifClusterBox a b)
    (fun t ↦ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2) zStar.2 i

lemma rfUnifEnsembleWeight_def (K n p L : ℕ) (a b : Fin K → ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) :
    rfUnifEnsembleWeight K n p L a b zStar D θ i =
      rfEnsembleWeight (fun k ↦ (D k).2) (fun k ↦ (D k).1) (unifClusterBox a b)
        (fun t ↦ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2)
        zStar.2 i := by rfl

/-- Cluster-gated ensemble weights in which only the cluster learner matching the test point's
cluster `zStar.1` predicts on `(zStar.1, zStar.2)` (supporting overlapping cluster ranges). -/
@[nolint defsWithUnderscore]
def rfClusterGatedEnsembleWeight (K n p L : ℕ) (a b : Fin K → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ))
    (θ : Fin L → Fin p) (i : Fin n) : ℝ :=
  rfEnsembleWeight (fun k ↦ (D k).2) (fun k ↦ (D k).1)
    (fun t ↦ if t = zStar.1 then unifClusterBox a b t else ∅)
    (fun t ↦ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2) zStar.2 i

lemma rfClusterGatedEnsembleWeight_def (K n p L : ℕ) (a b : Fin K → ℝ)
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ))
    (θ : Fin L → Fin p) (i : Fin n) :
    rfClusterGatedEnsembleWeight K n p L a b zStar D θ i =
      rfEnsembleWeight (fun k ↦ (D k).2) (fun k ↦ (D k).1)
        (fun t ↦ if t = zStar.1 then unifClusterBox a b t else ∅)
        (fun t ↦ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2)
        zStar.2 i := by rfl

/-- Merged weights built from `rfMergedWeight` with within-cluster dyadic cells
`dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)`. -/
@[nolint defsWithUnderscore]
def rfClusterMergedWeight (K n p L : ℕ) (a b : Fin K → ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) : ℝ :=
  rfMergedWeight (fun k ↦ (D k).2)
    (dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1) (splitCount θ) zStar.2) i

lemma rfClusterMergedWeight_def (K n p L : ℕ) (a b : Fin K → ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) :
    rfClusterMergedWeight K n p L a b zStar D θ i =
      rfMergedWeight (fun k ↦ (D k).2)
        (dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2) i := by rfl

/-- Merged weights built from `rfMergedWeight` with ambient contiguous span dyadic cells
`dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot)`. -/
@[nolint defsWithUnderscore]
def rfSpanMergedWeight (K n p L : ℕ) (a₀ ω_tot : ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) : ℝ :=
  rfMergedWeight (fun k ↦ (D k).2)
    (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) (splitCount θ) zStar.2) i

lemma rfSpanMergedWeight_def (K n p L : ℕ) (a₀ ω_tot : ℝ) (zStar : Fin K × (Fin p → ℝ))
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) :
    rfSpanMergedWeight K n p L a₀ ω_tot zStar D θ i =
      rfMergedWeight (fun k ↦ (D k).2)
        (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) (splitCount θ) zStar.2) i := by rfl

/-- Non-empty-cell (leading + diagonal) squared bias
`E_{z_*, D, β}[(∑_i (f(x_i) - f(x_*)) E_θ[W_i(θ)])^2]`. -/
@[nolint defsWithUnderscore]
def rfNonemptySquaredBias (K n p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) : ℝ :=
  ∫ zStar : Fin K × (Fin p → ℝ),
    ∫ D : Fin n → Fin K × (Fin p → ℝ),
      ∫ β : Fin p → ℝ,
        (∑ i : Fin n,
          (linearRegFun S β (D i).2 - linearRegFun S β zStar.2) *
            ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) ^ 2
        ∂(betaMeasure S)
      ∂(trainingDataMeasure K n p a b)
    ∂(clusterPointMeasure K p a b)

lemma rfNonemptySquaredBias_def (K n p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfNonemptySquaredBias K n p L a b prob S W =
      ∫ zStar : Fin K × (Fin p → ℝ),
        ∫ D : Fin n → Fin K × (Fin p → ℝ),
          ∫ β : Fin p → ℝ,
            (∑ i : Fin n,
              (linearRegFun S β (D i).2 - linearRegFun S β zStar.2) *
                ∫ θ : Fin L → Fin p, W zStar D θ i ∂(forestSplitMeasure L prob)) ^ 2
            ∂(betaMeasure S)
          ∂(trainingDataMeasure K n p a b)
        ∂(clusterPointMeasure K p a b) := by rfl

/-- Full squared bias `E_{z_*, D, β}[(rfForestPrediction Pθ W f - f(x_*))^2]` including the
empty-cell term. -/
@[nolint defsWithUnderscore]
def rfSquaredBias (K n p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) : ℝ :=
  ∫ zStar : Fin K × (Fin p → ℝ),
    ∫ D : Fin n → Fin K × (Fin p → ℝ),
      ∫ β : Fin p → ℝ,
        (rfForestPrediction (forestSplitMeasure L prob) (W zStar D)
            (fun i ↦ linearRegFun S β (D i).2) -
          linearRegFun S β zStar.2) ^ 2
        ∂(betaMeasure S)
      ∂(trainingDataMeasure K n p a b)
    ∂(clusterPointMeasure K p a b)

lemma rfSquaredBias_def (K n p L : ℕ) (a b : Fin K → ℝ) (prob : Fin p → unitInterval)
    (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfSquaredBias K n p L a b prob S W =
      ∫ zStar : Fin K × (Fin p → ℝ),
        ∫ D : Fin n → Fin K × (Fin p → ℝ),
          ∫ β : Fin p → ℝ,
            (rfForestPrediction (forestSplitMeasure L prob) (W zStar D)
                (fun i ↦ linearRegFun S β (D i).2) -
              linearRegFun S β zStar.2) ^ 2
            ∂(betaMeasure S)
          ∂(trainingDataMeasure K n p a b)
        ∂(clusterPointMeasure K p a b) := by rfl

lemma rfUnifEnsembleWeight_eq_gated {K n p L : ℕ} {a b : Fin K → ℝ}
    (hdisj : Pairwise fun s t : Fin K ↦ Disjoint (unifClusterBox (p := p) a b s)
      (unifClusterBox a b t))
    {zStar : Fin K × (Fin p → ℝ)} (hz : zStar.2 ∈ unifClusterBox a b zStar.1)
    (D : Fin n → Fin K × (Fin p → ℝ)) (θ : Fin L → Fin p) (i : Fin n) :
    rfUnifEnsembleWeight K n p L a b zStar D θ i =
      rfClusterGatedEnsembleWeight K n p L a b zStar D θ i := by
  classical
  rw [rfUnifEnsembleWeight_def, rfClusterGatedEnsembleWeight_def,
    rfEnsembleWeight_def, rfEnsembleWeight_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t = zStar.1
  · subst ht; simp
  · have hnot : zStar.2 ∉ unifClusterBox (p := p) a b t :=
      Set.disjoint_right.mp (hdisj ht) hz
    rw [rfClusterWeight_def, rfClusterWeight_def]
    simp [ht, hnot]

lemma ae_mem_Ioo_uniformMeasure {a b : ℝ} :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ∈ Set.Ioo a b := by
  have hIoc := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)
  have hb0 : TauCeti.Probability.uniformMeasure a b {b} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hsub : {b} ∩ Set.Ioc a b ⊆ {b} := Set.inter_subset_left
    have hvol : volume ({b} ∩ Set.Ioc a b) = 0 :=
      measure_mono_null hsub (measure_singleton b)
    rw [hvol, mul_zero]
  have hne : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ≠ b :=
    ae_iff.mpr (by simpa [Set.compl_ofPred] using hb0)
  filter_upwards [hIoc, hne] with x hx1 hx2
  exact ⟨hx1.1, lt_of_le_of_ne hx1.2 hx2⟩

private lemma pi_uniformMeasure_ae_mem_Ioo {p : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ᵐ x : Fin p → ℝ ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure a b),
      x ∈ Set.univ.pi fun _ : Fin p ↦ Set.Ioo a b := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  simp only [Set.mem_univ_pi]
  rw [eventually_all]
  intro j
  have hev := (measurePreserving_eval
    (fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure a b) j).quasiMeasurePreserving
  simpa using hev.ae (ae_mem_Ioo_uniformMeasure (a := a) (b := b))

lemma clusterPointMeasure_ae_mem_Ioo {K p : ℕ} {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    ∀ᵐ z : Fin K × (Fin p → ℝ) ∂clusterPointMeasure K p a b,
      ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1) := by
  classical
  have hset : MeasurableSet
      {z : Fin K × (Fin p → ℝ) | ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1)}ᶜ := by
    refine MeasurableSet.compl ?_
    have heq : {z : Fin K × (Fin p → ℝ) | ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1)} =
        ⋂ j : Fin p, {z | a z.1 < z.2 j ∧ z.2 j < b z.1} := by
      ext z; simp [Set.mem_Ioo]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_lt (Measurable.comp measurable_from_top measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).inter
      (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
        (Measurable.comp measurable_from_top measurable_fst))
  rw [ae_iff, clusterPointMeasure_def]
  have hzero : ∀ t : Fin K,
      ((Measure.dirac t).prod
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)))
          {z : Fin K × (Fin p → ℝ) | ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1)}ᶜ = 0 := by
    intro t
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hset]
    have hpre : Prod.mk t ⁻¹'
        {z : Fin K × (Fin p → ℝ) | ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1)}ᶜ =
        (Set.univ.pi fun _ : Fin p ↦ Set.Ioo (a t) (b t))ᶜ := by
      ext x; simp
    rw [hpre]
    have hae := pi_uniformMeasure_ae_mem_Ioo (p := p) (hab t)
    exact ae_iff.mp (hae.mono fun x hx ↦ by simpa using hx)
  have hsum : ∀ s : Finset (Fin K),
      (∑ t ∈ s, ((K : ℝ≥0∞)⁻¹) • ((Measure.dirac t).prod
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))))
          {z : Fin K × (Fin p → ℝ) | ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1)}ᶜ = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.sum_insert ht, add_apply, ih, add_zero, smul_apply, hzero t, smul_zero]
  exact hsum Finset.univ

lemma trainingDataMeasure_ae_mem_Ioo {K n p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) :
    ∀ᵐ D : Fin n → Fin K × (Fin p → ℝ) ∂trainingDataMeasure K n p a b,
      ∀ i : Fin n, ∀ j : Fin p, (D i).2 j ∈ Set.Ioo (a (D i).1) (b (D i).1) := by
  have : IsProbabilityMeasure (clusterPointMeasure K p a b) :=
    isProbabilityMeasure_clusterPointMeasure K p hab
  rw [trainingDataMeasure_def, eventually_all]
  intro i
  have hev := (measurePreserving_eval
    (fun _ : Fin n ↦ clusterPointMeasure K p a b) i).quasiMeasurePreserving
  exact hev.ae (clusterPointMeasure_ae_mem_Ioo hab)

lemma measurable_dyadicIndex (K : ℕ) : Measurable (dyadicIndex K) := by
  rw [show dyadicIndex K = fun u ↦ min (2 ^ K - 1) (Nat.floor (u * (2 : ℝ) ^ K)) from
    funext (dyadicIndex_def K)]
  exact measurable_const.min (Nat.measurable_floor.comp (measurable_id.mul_const _))

lemma measurable_dyadicLeftEndpoint (a ω : ℝ) (K : ℕ) :
    Measurable (dyadicLeftEndpoint a ω K) := by
  rw [show dyadicLeftEndpoint a ω K =
      fun u ↦ a + ω * ((dyadicIndex K u : ℝ) / (2 : ℝ) ^ K) from
    funext (dyadicLeftEndpoint_def a ω K)]
  exact measurable_const.add (measurable_const.mul
    ((measurable_from_top.comp (measurable_dyadicIndex K)).div_const _))

lemma measurable_dyadicRightEndpoint (a ω : ℝ) (K : ℕ) :
    Measurable (dyadicRightEndpoint a ω K) := by
  rw [show dyadicRightEndpoint a ω K =
      fun u ↦ a + ω * (((dyadicIndex K u : ℝ) + 1) / (2 : ℝ) ^ K) from
    funext (dyadicRightEndpoint_def a ω K)]
  exact measurable_const.add (measurable_const.mul
    (((measurable_from_top.comp (measurable_dyadicIndex K)).add_const 1).div_const _))

lemma measurableSet_pair_mem_dyadicCell {p : ℕ} (a ω : Fin p → ℝ) (K : Fin p → ℕ) :
    MeasurableSet {q : (Fin p → ℝ) × (Fin p → ℝ) | q.2 ∈ dyadicCell a ω K q.1} := by
  have heq : {q : (Fin p → ℝ) × (Fin p → ℝ) | q.2 ∈ dyadicCell a ω K q.1} =
      ⋂ j : Fin p,
        {q | dyadicLeftEndpoint (a j) (ω j) (K j) ((q.1 j - a j) / ω j) < q.2 j ∧
          q.2 j ≤ dyadicRightEndpoint (a j) (ω j) (K j) ((q.1 j - a j) / ω j)} := by
    ext q
    simp [dyadicCell_def]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have h1 : Measurable fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦
      dyadicLeftEndpoint (a j) (ω j) (K j) ((q.1 j - a j) / ω j) :=
    (measurable_dyadicLeftEndpoint _ _ _).comp
      ((((measurable_pi_apply j).comp measurable_fst).sub_const _).div_const _)
  have h2 : Measurable fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦
      dyadicRightEndpoint (a j) (ω j) (K j) ((q.1 j - a j) / ω j) :=
    (measurable_dyadicRightEndpoint _ _ _).comp
      ((((measurable_pi_apply j).comp measurable_fst).sub_const _).div_const _)
  have hy : Measurable fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦ q.2 j :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurableSet_lt h1 hy).inter (measurableSet_le hy h2)

lemma measurableSet_dyadicCell_preimage {α : Type*} [MeasurableSpace α] {p : ℕ}
    (a ω : Fin p → ℝ) (K : Fin p → ℕ) {f g : α → Fin p → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {q : α | g q ∈ dyadicCell a ω K (f q)} := by
  have heq : {q : α | g q ∈ dyadicCell a ω K (f q)} =
      (fun q ↦ (f q, g q)) ⁻¹' {r : (Fin p → ℝ) × (Fin p → ℝ) | r.2 ∈ dyadicCell a ω K r.1} :=
    rfl
  rw [heq]
  exact (measurableSet_pair_mem_dyadicCell a ω K).preimage (hf.prodMk hg)

lemma measurableSet_unifClusterBox {K p : ℕ} (a b : Fin K → ℝ) (t : Fin K) :
    MeasurableSet (unifClusterBox (p := p) a b t) := by
  rw [unifClusterBox_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

end ForestBiasSetup

/-! ### Section 2: Weight Measurability, Quadratic Expansions, and Asymptotic Helpers -/

section WeightMeasurabilityAndHelpers

private lemma measurable_weight_of_measurableSet {K n p : ℕ}
    (E : (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hE : MeasurableSet {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2})
    (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfIndicatorCellWeight (E q.1) q.2 i := by
  classical
  have hEk : ∀ k : Fin n, MeasurableSet
      {q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) | E q.1 (q.2 k)} :=
    fun k ↦ hE.preimage (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hcard : Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      ((Finset.univ.filter fun k : Fin n ↦ E q.1 (q.2 k)).card : ℝ) := by
    have heq :
        (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
          ((Finset.univ.filter fun k : Fin n ↦ E q.1 (q.2 k)).card : ℝ)) =
        fun q ↦ ∑ k : Fin n, if E q.1 (q.2 k) then (1 : ℝ) else 0 := by
      ext q
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (hEk k) measurable_const measurable_const
  have hfn :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfIndicatorCellWeight (E q.1) q.2 i) =
      fun q ↦ if E q.1 (q.2 i)
        then ((Finset.univ.filter fun k : Fin n ↦ E q.1 (q.2 k)).card : ℝ)⁻¹
        else 0 := funext fun q ↦ rfIndicatorCellWeight_eq_ite (E q.1) q.2 i
  rw [hfn]
  exact Measurable.ite (hEk i) hcard.inv measurable_const

lemma measurable_rfSpanMergedWeight {K n p L : ℕ} (a₀ ω_tot : ℝ)
    (θ : Fin L → Fin p) (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfSpanMergedWeight K n p L a₀ ω_tot q.1 q.2 θ i := by
  classical
  let E : (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun zStar z ↦ z.2 ∈ dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) (splitCount θ) zStar.2
  have hE : MeasurableSet {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} :=
    measurableSet_dyadicCell_preimage (fun _ ↦ a₀) (fun _ ↦ ω_tot) (splitCount θ)
      (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfSpanMergedWeight K n p L a₀ ω_tot q.1 q.2 θ i) =
      fun q ↦ rfIndicatorCellWeight (E q.1) q.2 i := by
    ext q
    rw [rfSpanMergedWeight_def, rfMergedWeight_def, rfCellCount_def,
      rfIndicatorCellWeight_eq_ite (E q.1) q.2 i]
  rw [heq]
  exact measurable_weight_of_measurableSet E hE i

lemma measurable_rfClusterMergedWeight {K n p L : ℕ} (a b : Fin K → ℝ)
    (θ : Fin L → Fin p) (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfClusterMergedWeight K n p L a b q.1 q.2 θ i := by
  classical
  let E : (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
        (splitCount θ) zStar.2
  have hE : MeasurableSet {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} := by
    have heq : {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} =
        ⋃ t : Fin K,
          {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | q.1.1 = t} ∩
          {q | q.2.2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', E]
    rw [heq]
    refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton t).preimage (measurable_fst.comp measurable_fst)
    · exact measurableSet_dyadicCell_preimage (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ)
        (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfClusterMergedWeight K n p L a b q.1 q.2 θ i) =
      fun q ↦ rfIndicatorCellWeight (E q.1) q.2 i := by
    ext q
    rw [rfClusterMergedWeight_def, rfMergedWeight_def, rfCellCount_def,
      rfIndicatorCellWeight_eq_ite (E q.1) q.2 i]
  rw [heq]
  exact measurable_weight_of_measurableSet E hE i

lemma measurable_rfUnifEnsembleWeight {K n p L : ℕ} (a b : Fin K → ℝ)
    (θ : Fin L → Fin p) (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfUnifEnsembleWeight K n p L a b q.1 q.2 θ i := by
  classical
  rw [show (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfUnifEnsembleWeight K n p L a b q.1 q.2 θ i) =
      fun q ↦ ∑ t : Fin K,
        rfClusterWeight (fun k ↦ (q.2 k).2) (fun k ↦ decide ((q.2 k).1 = t))
          (unifClusterBox a b t)
          (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2) q.1.2 i from by
    ext q; rw [rfUnifEnsembleWeight_def, rfEnsembleWeight_def]]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  let E : (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun zStar z ↦
      z.1 = t ∧ zStar.2 ∈ unifClusterBox (p := p) a b t ∧ z.2 ∈ unifClusterBox (p := p) a b t ∧
        z.2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2
  have hE : MeasurableSet {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} := by
    have h1 : MeasurableSet
        {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | q.2.1 = t} :=
      (measurableSet_singleton t).preimage (measurable_fst.comp measurable_snd)
    have h2 : MeasurableSet
        {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) |
          q.1.2 ∈ unifClusterBox (p := p) a b t} :=
      (measurableSet_unifClusterBox a b t).preimage (measurable_snd.comp measurable_fst)
    have h3 : MeasurableSet
        {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) |
          q.2.2 ∈ unifClusterBox (p := p) a b t} :=
      (measurableSet_unifClusterBox a b t).preimage (measurable_snd.comp measurable_snd)
    have h4 : MeasurableSet
        {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) |
          q.2.2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2} :=
      measurableSet_dyadicCell_preimage (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ)
        (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    exact h1.inter (h2.inter (h3.inter h4))
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfClusterWeight (fun k ↦ (q.2 k).2) (fun k ↦ decide ((q.2 k).1 = t))
          (unifClusterBox a b t)
          (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2) q.1.2 i) =
      fun q ↦ rfIndicatorCellWeight (E q.1) q.2 i := by
    ext q
    rw [rfClusterWeight_def, rfClusterCellCount_def, rfIndicatorCellWeight_eq_ite (E q.1) q.2 i]
    simp only [decide_eq_true_eq]
    by_cases h : E q.1 (q.2 i)
    · have h' : (q.2 i).1 = t ∧ q.1.2 ∈ unifClusterBox (p := p) a b t ∧
          (q.2 i).2 ∈ unifClusterBox (p := p) a b t ∧
          (q.2 i).2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2 := h
      simp only [h, h', ↓reduceIte]
      exact congrArg (fun s : Finset (Fin n) ↦ (s.card : ℝ)⁻¹)
        (Finset.filter_congr fun k _ ↦ by simp [E, h'.2.1])
    · have h' : ¬ ((q.2 i).1 = t ∧ q.1.2 ∈ unifClusterBox (p := p) a b t ∧
          (q.2 i).2 ∈ unifClusterBox (p := p) a b t ∧
          (q.2 i).2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2) := h
      simp only [h, h', ↓reduceIte]
  rw [heq]
  exact measurable_weight_of_measurableSet E hE i

lemma measurable_rfClusterGatedEnsembleWeight {K n p L : ℕ} (a b : Fin K → ℝ)
    (θ : Fin L → Fin p) (i : Fin n) :
    Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
      rfClusterGatedEnsembleWeight K n p L a b q.1 q.2 θ i := by
  classical
  let E : (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun zStar z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2
  have hE : MeasurableSet {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} := by
    have heq : {q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | E q.1 q.2} =
        ⋃ t : Fin K,
          ({q : (Fin K × (Fin p → ℝ)) × (Fin K × (Fin p → ℝ)) | q.1.1 = t} ∩
            {q | q.2.1 = t} ∩ {q | q.1.2 ∈ unifClusterBox (p := p) a b t}) ∩
            ({q | q.2.2 ∈ unifClusterBox (p := p) a b t} ∩
            {q | q.2.2 ∈ dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, E]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨q.1.1, ⟨⟨⟨rfl, h1⟩, h2⟩, ⟨h3, h4⟩⟩⟩
      · rintro ⟨t, ⟨⟨⟨ht1, h1⟩, h2⟩, ⟨h3, h4⟩⟩⟩; subst ht1; exact ⟨h1, h2, h3, h4⟩
    rw [heq]
    refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
    · exact (((measurableSet_singleton t).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_singleton t).preimage (measurable_fst.comp measurable_snd))).inter
        ((measurableSet_unifClusterBox a b t).preimage (measurable_snd.comp measurable_fst))
    · exact ((measurableSet_unifClusterBox a b t).preimage
          (measurable_snd.comp measurable_snd)).inter
        (measurableSet_dyadicCell_preimage (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ)
          (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
  have heq :
      (fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        rfClusterGatedEnsembleWeight K n p L a b q.1 q.2 θ i) =
      fun q ↦ rfIndicatorCellWeight (E q.1) q.2 i := by
    ext q
    rw [rfClusterGatedEnsembleWeight_def, rfEnsembleWeight_def]
    have hsum :
        (∑ t : Fin K, rfClusterWeight (fun k ↦ (q.2 k).2) (fun k ↦ decide ((q.2 k).1 = t))
          (if t = q.1.1 then unifClusterBox a b t else ∅)
          (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) q.1.2) q.1.2 i) =
        rfClusterWeight (fun k ↦ (q.2 k).2) (fun k ↦ decide ((q.2 k).1 = q.1.1))
          (unifClusterBox a b q.1.1)
          (dyadicCell (fun _ ↦ a q.1.1) (fun _ ↦ b q.1.1 - a q.1.1)
            (splitCount θ) q.1.2) q.1.2 i := by
      rw [Finset.sum_eq_single q.1.1]
      · simp
      · intro t _ hne; rw [rfClusterWeight_def]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, rfClusterWeight_def, rfClusterCellCount_def,
      rfIndicatorCellWeight_eq_ite (E q.1) q.2 i]
    simp only [decide_eq_true_eq]
    by_cases h : E q.1 (q.2 i)
    · have h' : (q.2 i).1 = q.1.1 ∧ q.1.2 ∈ unifClusterBox (p := p) a b q.1.1 ∧
          (q.2 i).2 ∈ unifClusterBox (p := p) a b q.1.1 ∧
          (q.2 i).2 ∈ dyadicCell (fun _ ↦ a q.1.1) (fun _ ↦ b q.1.1 - a q.1.1)
            (splitCount θ) q.1.2 := h
      simp only [h, h', ↓reduceIte]
      exact congrArg (fun s : Finset (Fin n) ↦ (s.card : ℝ)⁻¹)
        (Finset.filter_congr fun k _ ↦ by simp [E, h'.2.1])
    · have h' : ¬ ((q.2 i).1 = q.1.1 ∧ q.1.2 ∈ unifClusterBox (p := p) a b q.1.1 ∧
          (q.2 i).2 ∈ unifClusterBox (p := p) a b q.1.1 ∧
          (q.2 i).2 ∈ dyadicCell (fun _ ↦ a q.1.1) (fun _ ↦ b q.1.1 - a q.1.1)
            (splitCount θ) q.1.2) := h
      simp only [h, h', ↓reduceIte]
  rw [heq]
  exact measurable_weight_of_measurableSet E hE i

lemma integral_beta_rfNonempty_eq {p n : ℕ} (S : Finset (Fin p))
    (w : Fin n → ℝ) (x : Fin n → Fin p → ℝ) (xStar : Fin p → ℝ) :
    ∫ β : Fin p → ℝ,
        (∑ i : Fin n, (linearRegFun S β (x i) - linearRegFun S β xStar) * w i) ^ 2
        ∂(betaMeasure S) =
      ∑ j ∈ S, (∑ i : Fin n, w i * (x i j - xStar j)) ^ 2 := by
  have heq : (fun β : Fin p → ℝ ↦
      (∑ i : Fin n, (linearRegFun S β (x i) - linearRegFun S β xStar) * w i) ^ 2) =
      fun β ↦ linearRegFun S β (fun j ↦ ∑ i : Fin n, w i * (x i j - xStar j)) ^ 2 := by
    ext β
    congr 1
    simp only [linearRegFun_def, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_linearRegFun_sq]

lemma integral_beta_rfTotal_eq {p n : ℕ} (S : Finset (Fin p))
    (w : Fin n → ℝ) (x : Fin n → Fin p → ℝ) (xStar : Fin p → ℝ) :
    ∫ β : Fin p → ℝ,
        ((∑ i : Fin n, linearRegFun S β (x i) * w i) - linearRegFun S β xStar) ^ 2
        ∂(betaMeasure S) =
      ∑ j ∈ S, ((∑ i : Fin n, w i * (x i j - xStar j)) -
        (1 - ∑ i : Fin n, w i) * xStar j) ^ 2 := by
  have heq : (fun β : Fin p → ℝ ↦
      ((∑ i : Fin n, linearRegFun S β (x i) * w i) - linearRegFun S β xStar) ^ 2) =
      fun β ↦ linearRegFun S β (fun j ↦
        (∑ i : Fin n, w i * (x i j - xStar j)) - (1 - ∑ i : Fin n, w i) * xStar j) ^ 2 := by
    ext β
    congr 1
    simp only [linearRegFun_def, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, Finset.mul_sum]
    have hsplit : ∑ i : Fin n, β j * (w i * (x i j - xStar j)) =
        (∑ i : Fin n, β j * x i j * w i) - (∑ i : Fin n, w i) * (β j * xStar j) := by
      calc
        ∑ i : Fin n, β j * (w i * (x i j - xStar j))
            = ∑ i : Fin n, (β j * x i j * w i - w i * (β j * xStar j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin n, β j * x i j * w i) - ∑ i : Fin n, w i * (β j * xStar j) :=
              Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin n, β j * x i j * w i) - (∑ i : Fin n, w i) * (β j * xStar j) := by
              rw [Finset.sum_mul]
    rw [hsplit]
    ring
  rw [heq, integral_linearRegFun_sq]

lemma weight_nonneg_of_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {w : Fin n → ℝ} (hw : ∀ i, w i = if P i then ((Finset.univ.filter P).card : ℝ)⁻¹ else 0)
    (i : Fin n) : 0 ≤ w i := by
  rw [hw i]
  split_ifs <;> positivity

lemma weight_sum_le_one_of_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {w : Fin n → ℝ} (hw : ∀ i, w i = if P i then ((Finset.univ.filter P).card : ℝ)⁻¹ else 0) :
    ∑ i : Fin n, w i ≤ 1 := by
  simp_rw [hw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (Finset.univ.filter P).card = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < ((Finset.univ.filter P).card : ℝ) := by positivity
    rw [mul_inv_cancel₀ hpos.ne']

lemma one_sub_weight_sum_of_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {w : Fin n → ℝ} (hw : ∀ i, w i = if P i then ((Finset.univ.filter P).card : ℝ)⁻¹ else 0) :
    1 - ∑ i : Fin n, w i = if ∀ i : Fin n, ¬ P i then 1 else 0 := by
  simp_rw [hw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : ∀ i : Fin n, ¬ P i
  · have hemp : Finset.univ.filter P = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ ↦ h i
    rw [hemp]
    simp [h]
  · push Not at h
    rcases h with ⟨i₀, hi₀⟩
    have hne : (Finset.univ.filter P).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hpos : (0 : ℝ) < ((Finset.univ.filter P).card : ℝ) := by positivity
    rw [mul_inv_cancel₀ hpos.ne', sub_self]
    symm
    rw [ite_eq_right_iff]
    intro hforall
    exact absurd hi₀ (hforall i₀)

lemma weight_le_inv_two_of_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {w : Fin n → ℝ} (hw : ∀ i, w i = if P i then ((Finset.univ.filter P).card : ℝ)⁻¹ else 0)
    {i₁ i₂ : Fin n} :
    w i₁ ≤ if P i₁ then
      (1 + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ P k).card : ℝ))⁻¹ else 0 := by
  rw [hw i₁]
  split_ifs with h1
  · have hsub :
        insert i₁ (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ P k) ⊆
          Finset.univ.filter P := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2.2⟩
    have hnot : i₁ ∉ Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ P k := by simp
    have hle :
        1 + (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ P k).card ≤
          (Finset.univ.filter P).card := by
      simpa [Finset.card_insert_of_notMem hnot, add_comm] using Finset.card_le_card hsub
    have hleR :
        (1 : ℝ) + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ P k).card : ℝ) ≤
          ((Finset.univ.filter P).card : ℝ) := by exact_mod_cast hle
    exact inv_anti₀ (by positivity) hleR
  · exact le_rfl

lemma weight_le_inv_one_of_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {w : Fin n → ℝ} (hw : ∀ i, w i = if P i then ((Finset.univ.filter P).card : ℝ)⁻¹ else 0)
    (i₀ : Fin n) :
    w i₀ ≤ if P i₀ then
      (1 + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ P k).card : ℝ))⁻¹ else 0 := by
  rw [hw i₀]
  split_ifs with h0
  · have hsub :
        insert i₀ (Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ P k) ⊆
          Finset.univ.filter P := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2⟩
    have hnot : i₀ ∉ Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ P k := by simp
    have hle :
        1 + (Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ P k).card ≤
          (Finset.univ.filter P).card := by
      simpa [Finset.card_insert_of_notMem hnot, add_comm] using Finset.card_le_card hsub
    have hleR :
        (1 : ℝ) + ((Finset.univ.filter fun k : Fin n ↦ k ≠ i₀ ∧ P k).card : ℝ) ≤
          ((Finset.univ.filter P).card : ℝ) := by exact_mod_cast hle
    exact inv_anti₀ (by positivity) hleR
  · exact le_rfl

lemma integrable_W_sq_mul_Δ_sq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {DMeas : Measure (Fin n → α)} [IsFiniteMeasure DMeas]
    {w_fn : (Fin n → α) → ℝ} {Δ : α → ℝ} {i₀ : Fin n}
    {M_x : ℝ} (hw_m : Measurable w_fn) (hΔ_m : Measurable Δ)
    (hw_b : ∀ D, 0 ≤ w_fn D ∧ w_fn D ≤ 1)
    (hD_b : ∀ᵐ D ∂DMeas, ∀ i : Fin n, |Δ (D i)| ≤ M_x) :
    Integrable (fun D ↦ w_fn D ^ 2 * Δ (D i₀) ^ 2) DMeas := by
  refine Integrable.of_bound
    ((hw_m.pow_const 2).mul ((hΔ_m.comp (measurable_pi_apply i₀)).pow_const 2)).aestronglyMeasurable
    (M_x ^ 2) ?_
  filter_upwards [hD_b] with D hD
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h1 : w_fn D ^ 2 ≤ 1 := by nlinarith [(hw_b D).1, (hw_b D).2]
  have h2 : Δ (D i₀) ^ 2 ≤ M_x ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD i₀) 2
  exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans h2

lemma filter_ne_two_congr {n : ℕ} {α : Type*} {Q : α → Prop} [DecidablePred Q]
    {i₁ i₂ : Fin n} {D D' : Fin n → α} (hD' : ∀ k, k ≠ i₁ → k ≠ i₂ → D k = D' k) :
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D k)) =
      Finset.univ.filter fun k : Fin n ↦ k ≠ i₁ ∧ k ≠ i₂ ∧ Q (D' k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hk1, hk2, hk3⟩ <;> refine ⟨hk1, hk2, ?_⟩
  · rwa [← hD' k hk1 hk2]
  · rwa [hD' k hk1 hk2]

lemma abs_coord_le_sup_of_mem_Ioo {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    {z : Fin K × (Fin p → ℝ)} (hz : ∀ j : Fin p, z.2 j ∈ Set.Ioo (a z.1) (b z.1))
    (j : Fin p) :
    |z.2 j| ≤ Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t| := by
  have hzj := hz j
  have h1 : |z.2 j| ≤ max |a z.1| |b z.1| := abs_le.mpr
    ⟨by linarith [neg_abs_le (a z.1), hzj.1, le_max_left |a z.1| |b z.1|],
     by linarith [le_abs_self (b z.1), hzj.2, le_max_right |a z.1| |b z.1|]⟩
  exact h1.trans (Finset.le_sup' (fun t : Fin K ↦ max |a t| |b t|) (Finset.mem_univ z.1))

lemma abs_sum_weight_mul_sub_sq_le {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ}
    {Pθ : Measure (Fin L → Fin p)} [IsProbabilityMeasure Pθ]
    {W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ}
    (hW_bdd : ∀ θ zStar D i, 0 ≤ W zStar D θ i ∧ W zStar D θ i ≤ 1)
    {zStar : Fin K × (Fin p → ℝ)}
    (hzStar : ∀ j : Fin p, zStar.2 j ∈ Set.Ioo (a zStar.1) (b zStar.1))
    {D : Fin n → Fin K × (Fin p → ℝ)}
    (hD : ∀ i : Fin n, ∀ j : Fin p, (D i).2 j ∈ Set.Ioo (a (D i).1) (b (D i).1))
    (j : Fin p) :
    (∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2 ≤
      (n : ℝ) ^ 2 *
        (2 * (Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|)) ^ 2 := by
  let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
  have hz_le : |zStar.2 j| ≤ M_base := abs_coord_le_sup_of_mem_Ioo hzStar j
  have hsum_abs : |∑ i : Fin n,
      (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)| ≤
      (n : ℝ) * (2 * M_base) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin n,
        |(∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)| ≤
          2 * M_base := fun i ↦ by
      rw [abs_mul]
      have hw0 : 0 ≤ ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ :=
        integral_nonneg fun θ ↦ (hW_bdd θ zStar D i).1
      have hw1 : ∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ ≤ 1 := by
        simpa using integral_mono (Integrable.of_finite : Integrable _ Pθ)
          (integrable_const (1 : ℝ)) fun θ ↦ (hW_bdd θ zStar D i).2
      have hd_le : |(D i).2 j| ≤ M_base := abs_coord_le_sup_of_mem_Ioo (hD i) j
      have hdiff : |(D i).2 j - zStar.2 j| ≤ 2 * M_base :=
        (abs_sub _ _).trans (by linarith)
      rw [abs_of_nonneg hw0]
      calc
        (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * |(D i).2 j - zStar.2 j|
            ≤ 1 * (2 * M_base) := mul_le_mul hw1 hdiff (abs_nonneg _) zero_le_one
        _ = 2 * M_base := one_mul _
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ i : Fin n, (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)) ^ 2
        = |∑ i : Fin n,
            (∫ θ : Fin L → Fin p, W zStar D θ i ∂Pθ) * ((D i).2 j - zStar.2 j)| ^ 2 :=
          (sq_abs _).symm
    _ ≤ ((n : ℝ) * (2 * M_base)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    _ = (n : ℝ) ^ 2 * (2 * M_base) ^ 2 := by ring

private lemma pmin_ge_div_two_mul {k pmin c_p : ℝ} (hc : 0 < c_p) (hk : 1 < k)
    (hpmin : c_p * (2 : ℝ) ^ (-(treeDepth k : ℤ)) ≤ pmin) :
    c_p / (2 * k) ≤ pmin := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hceil_lt : (treeDepth k : ℝ) < Real.logb 2 k + 1 := by
    rw [treeDepth_def]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hk.le)
  have hpow_lt : (2 : ℝ) ^ (treeDepth k : ℤ) < 2 * k := by
    have h1 : (2 : ℝ) ^ (treeDepth k : ℝ) < (2 : ℝ) ^ (Real.logb 2 k + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hceil_lt
    have h2 : (2 : ℝ) ^ (Real.logb 2 k + 1) = 2 * k := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos]
      ring
    rw [← Real.rpow_intCast, Int.cast_natCast]
    exact h1.trans_eq h2
  have hinv : (2 * k)⁻¹ ≤ (2 : ℝ) ^ (-(treeDepth k : ℤ)) := by
    rw [_root_.zpow_neg]
    exact inv_anti₀ (by positivity) hpow_lt.le
  calc
    c_p / (2 * k) = c_p * (2 * k)⁻¹ := div_eq_mul_inv _ _
    _ ≤ c_p * (2 : ℝ) ^ (-(treeDepth k : ℤ)) := mul_le_mul_of_nonneg_left hinv hc.le
    _ ≤ pmin := hpmin

/-- Under `k_n / n → 0` and `pmin n ≥ c_p * 2^(-treeDepth (k_n n))`, the finite-sample
`11 / ((n + 1) * pmin n)` error term vanishes asymptotically. -/
theorem tendsto_cell_err_zero {k_n pmin : ℕ → ℝ} {c_p : ℝ} (hc : 0 < c_p)
    (hk : ∀ n, 1 < k_n n)
    (hpmin : ∀ n, c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ pmin n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ 11 / (((n : ℝ) + 1) * pmin n)) atTop (nhds 0) := by
  have hupp : Tendsto (fun n : ℕ ↦ (22 / c_p) * (k_n n / (n : ℝ))) atTop (nhds 0) := by
    simpa using hlim.const_mul (22 / c_p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall fun n ↦ ?_) (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ ?_)
  · have h2L : (0 : ℝ) < c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) := by positivity
    have hp_pos : 0 < pmin n := h2L.trans_le (hpmin n)
    positivity
  · have hk_pos : 0 < k_n n := zero_lt_one.trans (hk n)
    have hp_lb : c_p / (2 * k_n n) ≤ pmin n := pmin_ge_div_two_mul hc (hk n) (hpmin n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hden_le : (n : ℝ) * (c_p / (2 * k_n n)) ≤ ((n : ℝ) + 1) * pmin n :=
      mul_le_mul (by linarith) hp_lb (by positivity) (by positivity)
    have hpos_den : 0 < (n : ℝ) * (c_p / (2 * k_n n)) := by positivity
    calc
      11 / (((n : ℝ) + 1) * pmin n)
          ≤ 11 / ((n : ℝ) * (c_p / (2 * k_n n))) :=
            div_le_div_of_nonneg_left (by norm_num) hpos_den hden_le
      _ = (22 / c_p) * (k_n n / (n : ℝ)) := by
            field_simp [hc.ne', hn_pos.ne', hk_pos.ne']
            ring

/-- Under `k_n * Real.log k_n / n → 0` and `pmin n ≥ c_p * 2^(-treeDepth (k_n n))`, the
empty-cell decay ratio `exp(-n * pmin n) / k_n^(logb 2 (1 - 3 * p_n / 4))` vanishes. -/
theorem tendsto_empty_bias_ratio_zero {k_n p_n pmin : ℕ → ℝ} {c_p : ℝ} (hc : 0 < c_p)
    (hk : ∀ n, 1 < k_n n) (_hp_pos : ∀ n, 0 < p_n n) (hp_le : ∀ n, p_n n ≤ 1)
    (hpmin : ∀ n, c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ pmin n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * pmin n) /
        k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hkn_div : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) := by
    have hupp : Tendsto (fun n : ℕ ↦
        (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)| + 2 / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)|)
          atTop (nhds 0) := by
        simpa using (hlim.abs.const_mul (Real.log 2)⁻¹)
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
      (Eventually.of_forall fun n ↦ div_nonneg (zero_lt_one.trans (hk n)).le (Nat.cast_nonneg n))
      (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ ?_)
    have hk_pos : 0 < k_n n := zero_lt_one.trans (hk n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases h2 : 2 ≤ k_n n
    · have hl : Real.log 2 ≤ Real.log (k_n n) := Real.log_le_log zero_lt_two h2
      have h1 : k_n n / (n : ℝ) ≤ (Real.log 2)⁻¹ * (k_n n * Real.log (k_n n) / (n : ℝ)) := by
        rw [inv_mul_eq_div, div_le_div_iff₀ hn_pos (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hl hk_pos.le
        calc
          k_n n * Real.log 2 ≤ k_n n * Real.log (k_n n) := hmul
          _ = k_n n * Real.log (k_n n) / (n : ℝ) * (n : ℝ) := by field_simp [hn_pos.ne']
      have h2' : (Real.log 2)⁻¹ * (k_n n * Real.log (k_n n) / (n : ℝ)) ≤
          (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hlog2.le)
      have h3 : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
      linarith
    · push Not at h2
      have h1 : k_n n / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right h2.le hn_pos.le
      have h0 : 0 ≤ (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)| := by positivity
      linarith
  have hn_div_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / k_n n) atTop atTop := by
    have hgt : ∀ᶠ n in atTop, (0 : ℝ) < k_n n / (n : ℝ) :=
      (eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦
        div_pos (zero_lt_one.trans (hk n)) (by positivity)
    have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkn_div
      hgt).inv_tendsto_nhdsGT_zero
    refine hinv.congr' (Eventually.of_forall fun n ↦ ?_)
    simp
  have hmain_exp : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) / k_n n *
      (-(c_p / 2) + 2 * (k_n n * Real.log (k_n n) / (n : ℝ))))) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun n : ℕ ↦ -(c_p / 2) + 2 * (k_n n * Real.log (k_n n) / (n : ℝ)))
        atTop (nhds (-(c_p / 2))) := by
      simpa using (tendsto_const_nhds (x := -(c_p / 2))).add (hlim.const_mul 2)
    have hev : ∀ᶠ n in atTop,
        -(c_p / 2) + 2 * (k_n n * Real.log (k_n n) / (n : ℝ)) ≤ -(c_p / 4) :=
      hneg.eventually (ge_mem_nhds (by linarith))
    have hbot : Tendsto (fun n : ℕ ↦ (n : ℝ) / k_n n * (-(c_p / 4))) atTop atBot := by
      have := hn_div_top.atTop_mul_const (by linarith : 0 < c_p / 4)
      exact (Filter.tendsto_neg_atBot_iff.mpr this).congr fun n ↦ by ring
    refine tendsto_atBot_mono' atTop ?_ hbot
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn_ineq _
    exact mul_le_mul_of_nonneg_left hn_ineq
      (div_nonneg (Nat.cast_nonneg n) (zero_lt_one.trans (hk n)).le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain_exp
    (Eventually.of_forall fun n ↦ div_nonneg (Real.exp_pos _).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le)
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦ ?_)
  have hk1 : 1 < k_n n := hk n
  have hk_pos : 0 < k_n n := zero_lt_one.trans hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_lb : c_p / (2 * k_n n) ≤ pmin n := pmin_ge_div_two_mul hc hk1 (hpmin n)
  have hexp_n : -(n : ℝ) * pmin n ≤ -(c_p / 2) * ((n : ℝ) / k_n n) := by
    have h1 : (n : ℝ) * (c_p / (2 * k_n n)) ≤ (n : ℝ) * pmin n :=
      mul_le_mul_of_nonneg_left hp_lb hn_pos.le
    linarith [show (n : ℝ) * (c_p / (2 * k_n n)) = (c_p / 2) * ((n : ℝ) / k_n n) by ring]
  have hbase_ge : (1 / 4 : ℝ) ≤ 1 - 3 * p_n n / 4 := by linarith [hp_le n]
  have hlog_ge : -2 ≤ Real.logb 2 (1 - 3 * p_n n / 4) := by
    have hl : Real.log (1 / 4 : ℝ) ≤ Real.log (1 - 3 * p_n n / 4) :=
      Real.log_le_log (by norm_num) hbase_ge
    have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
      norm_num
    rw [Real.logb, le_div_iff₀ hlog2]
    linarith
  have hrate_ge : Real.exp (-2 * Real.log (k_n n)) ≤
      k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
    rw [Real.rpow_def_of_pos hk_pos]
    exact Real.exp_le_exp.mpr (by
      have hlogk : 0 ≤ Real.log (k_n n) := (Real.log_pos hk1).le
      nlinarith)
  have hrat_le : Real.exp (-(n : ℝ) * pmin n) / k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) ≤
      Real.exp (-(n : ℝ) * pmin n) / Real.exp (-2 * Real.log (k_n n)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hrate_ge
  refine hrat_le.trans ?_
  rw [← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have heq : (n : ℝ) / k_n n * (-(c_p / 2) + 2 * (k_n n * Real.log (k_n n) / (n : ℝ))) =
      -(c_p / 2) * ((n : ℝ) / k_n n) + 2 * Real.log (k_n n) := by
    field_simp [hn_pos.ne', hk_pos.ne']
  linarith

end WeightMeasurabilityAndHelpers

end Papers.arxiv_2106_02589
