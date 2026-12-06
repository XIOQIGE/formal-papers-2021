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

public import Papers.arxiv_2106_02589.RandomForestBiasEngine

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cell-Level Bounds and Asymptotics for Centered Random Forests (`arXiv:2106.02589`)

Cell-measure, `L¹`-width, and `L^∞`-width estimates for ensemble, within-cluster merged, and
contiguous-span merged centered random forests, together with asymptotic error-vanishing wrappers
feeding `rfNonemptySquaredBias_le_of_cell_bounds` and `rfSquaredBias_le_of_cell_bounds`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Cell Geometry, Measure Identities, and Cluster Cell-Bound Builders -/

section CellBounds

private lemma dyadicCell_abs_sub_le {p : ℕ} {a ω : Fin p → ℝ} (hω : ∀ j, 0 < ω j)
    (K : Fin p → ℕ) {xStar x : Fin p → ℝ} (hxStar : ∀ j, xStar j ∈ Set.Icc (a j) (a j + ω j))
    (hx : x ∈ dyadicCell a ω K xStar) (j : Fin p) :
    |x j - xStar j| ≤ ω j * (2 : ℝ) ^ (-(K j : ℤ)) := by
  rw [dyadicCell_def] at hx
  have hxj := hx j (Set.mem_univ j)
  have hxs := mem_Icc_dyadicEndpoints_of_mem_Icc (hω j) (K j) (hxStar j)
  have hdiff : dyadicRightEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j) -
      dyadicLeftEndpoint (a j) (ω j) (K j) ((xStar j - a j) / ω j) =
      ω j * (2 : ℝ) ^ (-(K j : ℤ)) := dyadicRightEndpoint_sub_left _ _ _ _
  rw [abs_le]
  constructor <;> linarith [hxj.1, hxj.2, hxs.1, hxs.2]

private lemma zpow_neg_sum_eq_prod {ι : Type*} (s : Finset ι) (K : ι → ℕ) :
    (2 : ℝ) ^ (-(∑ j ∈ s, (K j : ℤ))) = ∏ j ∈ s, (2 : ℝ) ^ (-(K j : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, neg_add,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]

private lemma pi_uniformMeasure_dyadicCell_real {p : ℕ} (a₀ ω : ℝ) (hω : 0 < ω)
    (K : Fin p → ℕ) (xStar : Fin p → ℝ) :
    (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure a₀ (a₀ + ω)).real
        (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω) K xStar) =
      (2 : ℝ) ^ (-(∑ j : Fin p, (K j : ℤ))) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a₀ (a₀ + ω)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [dyadicCell_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, zpow_neg_sum_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Measure.real] using uniformMeasure_dyadicInterval_real hω (K j) ((xStar j - a₀) / ω)

private lemma integral_pi_uniformMeasure_dyadicCell_factor {p : ℕ} (a_t b_t a₀ ω_tot : ℝ)
    (ht : a_t < b_t) (K : Fin p → ℕ) (xStar : Fin p → ℝ) (j : Fin p) :
    let μ := TauCeti.Probability.uniformMeasure a_t b_t
    let ℓ : Fin p → ℝ := fun k ↦ dyadicLeftEndpoint a₀ ω_tot (K k) ((xStar k - a₀) / ω_tot)
    let u : Fin p → ℝ := fun k ↦ dyadicRightEndpoint a₀ ω_tot (K k) ((xStar k - a₀) / ω_tot)
    ∫ x : Fin p → ℝ,
        Set.indicator (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) K xStar)
          (fun x ↦ |x j - xStar j|) x ∂(Measure.pi fun _ : Fin p ↦ μ) =
      (∏ k ∈ Finset.univ.erase j, μ.real (Set.Ioc (ℓ k) (u k))) *
        ∫ y, (if y ∈ Set.Ioc (ℓ j) (u j) then |y - xStar j| else 0) ∂μ := by
  classical
  intro μ ℓ u
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  let f : Fin p → ℝ → ℝ := fun k y ↦
    if k = j then (if y ∈ Set.Ioc (ℓ k) (u k) then |y - xStar j| else 0)
    else (if y ∈ Set.Ioc (ℓ k) (u k) then (1 : ℝ) else 0)
  have hprod :
      (fun x : Fin p → ℝ ↦ Set.indicator (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) K xStar)
          (fun x ↦ |x j - xStar j|) x) =
        fun x ↦ ∏ k : Fin p, f k (x k) := by
    ext x
    by_cases hx : ∀ k : Fin p, x k ∈ Set.Ioc (ℓ k) (u k)
    · have hx' : x ∈ dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) K xStar := by
        rw [dyadicCell_def, Set.mem_univ_pi]; exact hx
      rw [Set.indicator_of_mem hx', Finset.prod_eq_single j]
      · dsimp only [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hx j) h)]
      · intro k _ hkj
        dsimp only [f]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hx k) h)]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hx' : x ∉ dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω_tot) K xStar := by
        rw [dyadicCell_def, Set.mem_univ_pi]; exact hx
      rw [Set.indicator_of_notMem hx']
      push Not at hx
      rcases hx with ⟨k₀, hk₀⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_).symm
      dsimp only [f]
      by_cases hkj : k₀ = j
      · subst hkj; simp [hk₀]
      · simp [hkj, hk₀]
  rw [hprod, integral_fin_nat_prod_eq_prod f,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have heq : f k = (Set.Ioc (ℓ k) (u k)).indicator 1 := by
      ext y; simp [f, hkj, Set.indicator]
    rw [heq, integral_indicator_one measurableSet_Ioc]
  · rw [show f j = fun y ↦ if y ∈ Set.Ioc (ℓ j) (u j) then |y - xStar j| else 0 from by
      ext y; simp [f]]

private lemma integral_pi_uniformMeasure_dyadicCell_abs_sub_le {p : ℕ} (a₀ ω : ℝ) (hω : 0 < ω)
    (K : Fin p → ℕ) {xStar : Fin p → ℝ} (hxStar : ∀ k : Fin p, xStar k ∈ Set.Icc a₀ (a₀ + ω))
    (j : Fin p) :
    ∫ x : Fin p → ℝ,
        Set.indicator (dyadicCell (fun _ ↦ a₀) (fun _ ↦ ω) K xStar) (fun x ↦ |x j - xStar j|) x
        ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure a₀ (a₀ + ω)) ≤
      (2 : ℝ) ^ (-(∑ k : Fin p, (K k : ℤ))) * (ω / 2) * (2 : ℝ) ^ (-(K j : ℤ)) := by
  let μ := TauCeti.Probability.uniformMeasure a₀ (a₀ + ω)
  let ℓ : Fin p → ℝ := fun k ↦ dyadicLeftEndpoint a₀ ω (K k) ((xStar k - a₀) / ω)
  let r : Fin p → ℝ := fun k ↦ dyadicRightEndpoint a₀ ω (K k) ((xStar k - a₀) / ω)
  rw [integral_pi_uniformMeasure_dyadicCell_factor a₀ (a₀ + ω) a₀ ω (by linarith) K xStar j]
  have hfac_j : ∫ y, (if y ∈ Set.Ioc (ℓ j) (r j) then |y - xStar j| else 0) ∂μ ≤
      (2 : ℝ) ^ (-(K j : ℤ)) * ((ω / 2) * (2 : ℝ) ^ (-(K j : ℤ))) := by
    have hle := integral_ite_mem_Ioc_abs_sub_le hω (dyadicLeftEndpoint_lt_right hω (K j) _)
      (dyadicInterval_subset_Ioc hω.le (K j) _) (mem_Icc_dyadicEndpoints_of_mem_Icc hω (K j)
        (hxStar j))
    have hdiff : r j - ℓ j = ω * (2 : ℝ) ^ (-(K j : ℤ)) := dyadicRightEndpoint_sub_left _ _ _ _
    refine hle.trans_eq ?_
    rw [hdiff]
    field_simp [hω.ne']
  have hfac_ne : ∀ k ∈ Finset.univ.erase j,
      μ.real (Set.Ioc (ℓ k) (r k)) = (2 : ℝ) ^ (-(K k : ℤ)) := fun k _ ↦
    uniformMeasure_dyadicInterval_real hω (K k) _
  have hprod_eq : ∏ k ∈ Finset.univ.erase j, μ.real (Set.Ioc (ℓ k) (r k)) =
      ∏ k ∈ Finset.univ.erase j, (2 : ℝ) ^ (-(K k : ℤ)) :=
    Finset.prod_congr rfl hfac_ne
  rw [hprod_eq]
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.univ.erase j, (2 : ℝ) ^ (-(K k : ℤ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_left hfac_j hprod_nn).trans_eq ?_
  rw [zpow_neg_sum_eq_prod,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ (2 : ℝ) ^ (-(K k : ℤ))) (Finset.mem_univ j)]
  ring

private lemma clusterPointMeasure_real_eq {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {A : Set (Fin K × (Fin p → ℝ))} (hA : MeasurableSet A) :
    (clusterPointMeasure K p a b).real A =
      (K : ℝ)⁻¹ * ∑ t : Fin K,
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)).real
          {x | (t, x) ∈ A} := by
  have : ∀ t : Fin K, IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    infer_instance
  rw [← integral_indicator_one hA, integral_clusterPointMeasure hab _ fun t ↦ ?_]
  · congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpre : MeasurableSet {x : Fin p → ℝ | (t, x) ∈ A} := hA.preimage measurable_prodMk_left
    rw [← integral_indicator_one hpre]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator])
  · have hpre : MeasurableSet {x : Fin p → ℝ | (t, x) ∈ A} := hA.preimage measurable_prodMk_left
    exact (Integrable.indicator (integrable_const (1 : ℝ)) hpre).congr
      (ae_of_all _ fun x ↦ by simp [Set.indicator])

private lemma integral_clusterPointMeasure_indicator_abs_sub {K p : ℕ} [NeZero K]
    {a b : Fin K → ℝ} (hab : ∀ t : Fin K, a t < b t) {A : Set (Fin K × (Fin p → ℝ))}
    (hA : MeasurableSet A) (zStar : Fin K × (Fin p → ℝ)) (j : Fin p) :
    ∫ z, Set.indicator A (fun z ↦ |z.2 j - zStar.2 j|) z ∂clusterPointMeasure K p a b =
      (K : ℝ)⁻¹ * ∑ t : Fin K,
        ∫ x, Set.indicator {x : Fin p → ℝ | (t, x) ∈ A} (fun x ↦ |x j - zStar.2 j|) x
          ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := by
  have : ∀ t : Fin K, IsProbabilityMeasure
      (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) := fun t ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
    infer_instance
  refine integral_clusterPointMeasure hab _ fun t ↦ ?_
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a t) (b t)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
  have hpre : MeasurableSet {x : Fin p → ℝ | (t, x) ∈ A} := hA.preimage measurable_prodMk_left
  have hmeas : Measurable fun x : Fin p → ℝ ↦
      Set.indicator {x : Fin p → ℝ | (t, x) ∈ A} (fun x ↦ |x j - zStar.2 j|) x :=
    ((continuous_abs.measurable.comp ((measurable_pi_apply j).sub_const _))).indicator hpre
  have hae : ∀ᵐ x : Fin p → ℝ ∂(Measure.pi fun _ : Fin p ↦
      TauCeti.Probability.uniformMeasure (a t) (b t)),
      ‖Set.indicator {x | (t, x) ∈ A} (fun x ↦ |x j - zStar.2 j|) x‖ ≤
        max |a t| |b t| + |zStar.2 j| := by
    have hae_j : ∀ᵐ x : Fin p → ℝ ∂(Measure.pi fun _ : Fin p ↦
        TauCeti.Probability.uniformMeasure (a t) (b t)), x j ∈ Set.Ioo (a t) (b t) := by
      have hev := (measurePreserving_eval
        (fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)) j).quasiMeasurePreserving
      simpa using hev.ae (ae_mem_Ioo_uniformMeasure (a := a t) (b := b t))
    filter_upwards [hae_j] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
    have hxj : |x j| ≤ max |a t| |b t| := abs_le.mpr
      ⟨by linarith [neg_abs_le (a t), hx.1, le_max_left |a t| |b t|],
       by linarith [le_abs_self (b t), hx.2, le_max_right |a t| |b t|]⟩
    have hbd : |x j - zStar.2 j| ≤ max |a t| |b t| + |zStar.2 j| := by
      linarith [abs_sub (x j) (zStar.2 j), hxj]
    by_cases hmem : (t, x) ∈ A
    · simpa [Set.indicator_of_mem, hmem] using hbd
    · have h0 : 0 ≤ max |a t| |b t| + |zStar.2 j| := by positivity
      simpa [Set.indicator_of_notMem, hmem] using h0
  exact Integrable.of_bound hmeas.aestronglyMeasurable _ hae

private lemma clusterWeight_gated_eq_indicator {K n p L : ℕ} {a b : Fin K → ℝ}
    (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ))
    (θ : Fin L → Fin p) (i : Fin n) :
    let E : (Fin K × (Fin p → ℝ)) → Prop := fun z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2
    rfClusterGatedEnsembleWeight K n p L a b zStar D θ i = rfIndicatorCellWeight E D i := by
  classical
  intro E
  rw [rfClusterGatedEnsembleWeight_def, rfEnsembleWeight_def, rfIndicatorCellWeight_eq_ite E D i]
  have hsum :
      (∑ t : Fin K, rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t))
        (if t = zStar.1 then unifClusterBox a b t else ∅)
        (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2) zStar.2 i) =
      rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = zStar.1))
        (unifClusterBox a b zStar.1)
        (dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2) zStar.2 i := by
    rw [Finset.sum_eq_single zStar.1]
    · simp
    · intro t _ hne; rw [rfClusterWeight_def]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, rfClusterWeight_def, rfClusterCellCount_def]
  simp only [decide_eq_true_eq]
  by_cases h : E (D i)
  · have h' : (D i).1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        (D i).2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        (D i).2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2 := h
    simp only [h, h', ↓reduceIte]
    exact congrArg (fun s : Finset (Fin n) ↦ (s.card : ℝ)⁻¹)
      (Finset.filter_congr fun k _ ↦ by simp [E, h'.2.1])
  · have h' : ¬ ((D i).1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        (D i).2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        (D i).2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
          (splitCount θ) zStar.2) := h
    simp only [h, h', ↓reduceIte]

lemma bdd_rfClusterGatedEnsembleWeight {K n p L : ℕ} (a b : Fin K → ℝ)
    (θ : Fin L → Fin p) (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ))
    (i : Fin n) :
    0 ≤ rfClusterGatedEnsembleWeight K n p L a b zStar D θ i ∧
      rfClusterGatedEnsembleWeight K n p L a b zStar D θ i ≤ 1 := by
  classical
  let E : (Fin K × (Fin p → ℝ)) → Prop := fun z ↦
    z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
      z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
      z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ b zStar.1 - a zStar.1)
        (splitCount θ) zStar.2
  have heq : ∀ k, rfClusterGatedEnsembleWeight K n p L a b zStar D θ k =
      if E (D k) then ((Finset.univ.filter fun m : Fin n ↦ E (D m)).card : ℝ)⁻¹ else 0 :=
    fun k ↦ (clusterWeight_gated_eq_indicator zStar D θ k).trans
      (rfIndicatorCellWeight_eq_ite E D k)
  refine ⟨weight_nonneg_of_eq heq i, ?_⟩
  exact (Finset.single_le_sum (fun k _ ↦ weight_nonneg_of_eq heq k)
    (Finset.mem_univ i)).trans (weight_sum_le_one_of_eq heq)

lemma bdd_rfUnifEnsembleWeight_of_disjoint {K n p L : ℕ} {a b : Fin K → ℝ}
    (hdisj : Pairwise fun s t : Fin K ↦ Disjoint (unifClusterBox (p := p) a b s)
      (unifClusterBox a b t))
    (θ : Fin L → Fin p) (zStar : Fin K × (Fin p → ℝ)) (D : Fin n → Fin K × (Fin p → ℝ))
    (i : Fin n) :
    0 ≤ rfUnifEnsembleWeight K n p L a b zStar D θ i ∧
      rfUnifEnsembleWeight K n p L a b zStar D θ i ≤ 1 := by
  classical
  rw [rfUnifEnsembleWeight_def, rfEnsembleWeight_def]
  by_cases hex : ∃ t₀ : Fin K, zStar.2 ∈ unifClusterBox (p := p) a b t₀
  · rcases hex with ⟨t₀, ht₀⟩
    have hsum :
        (∑ t : Fin K, rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t))
          (unifClusterBox a b t)
          (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2) zStar.2 i) =
        rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t₀))
          (unifClusterBox a b t₀)
          (dyadicCell (fun _ ↦ a t₀) (fun _ ↦ b t₀ - a t₀) (splitCount θ) zStar.2) zStar.2 i := by
      rw [Finset.sum_eq_single t₀]
      · intro t _ ht
        have hnot : zStar.2 ∉ unifClusterBox (p := p) a b t :=
          Set.disjoint_right.mp (hdisj ht) ht₀
        rw [rfClusterWeight_def]; simp [hnot]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    let E' : (Fin K × (Fin p → ℝ)) → Prop := fun z ↦
      z.1 = t₀ ∧ zStar.2 ∈ unifClusterBox (p := p) a b t₀ ∧
        z.2 ∈ unifClusterBox (p := p) a b t₀ ∧
        z.2 ∈ dyadicCell (fun _ ↦ a t₀) (fun _ ↦ b t₀ - a t₀) (splitCount θ) zStar.2
    have hEq : ∀ k,
        rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t₀))
          (unifClusterBox a b t₀)
          (dyadicCell (fun _ ↦ a t₀) (fun _ ↦ b t₀ - a t₀) (splitCount θ) zStar.2) zStar.2 k =
        if E' (D k) then ((Finset.univ.filter fun m : Fin n ↦ E' (D m)).card : ℝ)⁻¹ else 0 :=
      fun k ↦ by
        rw [rfClusterWeight_def, rfClusterCellCount_def]
        simp only [E', decide_eq_true_eq]
    rw [hsum]
    refine ⟨weight_nonneg_of_eq hEq i, ?_⟩
    exact (Finset.single_le_sum (fun k _ ↦ weight_nonneg_of_eq hEq k)
      (Finset.mem_univ i)).trans (weight_sum_le_one_of_eq hEq)
  · push Not at hex
    have hzero :
        (∑ t : Fin K, rfClusterWeight (fun k ↦ (D k).2) (fun k ↦ decide ((D k).1 = t))
          (unifClusterBox a b t)
          (dyadicCell (fun _ ↦ a t) (fun _ ↦ b t - a t) (splitCount θ) zStar.2) zStar.2 i) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [rfClusterWeight_def]; simp [hex t]
    rw [hzero]; norm_num

lemma bdd_rfMergedWeight {n p : ℕ} (x : Fin n → Fin p → ℝ) (cell : Set (Fin p → ℝ))
    (i : Fin n) :
    0 ≤ rfMergedWeight x cell i ∧ rfMergedWeight x cell i ≤ 1 := by
  classical
  have heq : ∀ k, rfMergedWeight x cell k =
      if x k ∈ cell then ((Finset.univ.filter fun m : Fin n ↦ x m ∈ cell).card : ℝ)⁻¹ else 0 :=
    fun k ↦ by rw [rfMergedWeight_def, rfCellCount_def]
  refine ⟨weight_nonneg_of_eq heq i, ?_⟩
  exact (Finset.single_le_sum (fun k _ ↦ weight_nonneg_of_eq heq k)
    (Finset.mem_univ i)).trans (weight_sum_le_one_of_eq heq)

lemma ensemble_cell_bounds {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hwidth : ∀ t : Fin K, b t - a t = ω) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ)
    (hW_gated : ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      ∀ D θ i, W zStar D θ i = rfClusterGatedEnsembleWeight K n p L a b zStar D θ i) :
    let E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
      fun θ zStar z ↦
        z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
          z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
          z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
    ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W zStar D θ i = rfIndicatorCellWeight (E θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
      (∀ θ, (K : ℝ)⁻¹ * (2 : ℝ) ^ (-(L : ℤ)) ≤
        (clusterPointMeasure K p a b).real {z | E θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E θ zStar z} * (ω / 2) *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * (ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
  intro E zStar hzStar
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by linarith [hwidth t]
  have hzBox : zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 := by
    rw [unifClusterBox_def, Set.mem_univ_pi]
    intro k; exact Set.Ioo_subset_Ioc_self (hzStar k)
  have hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z} := fun θ ↦ by
    have heq : {z : Fin K × (Fin p → ℝ) | E θ zStar z} =
        {z | z.1 = zStar.1} ∩ ({z | z.2 ∈ unifClusterBox (p := p) a b zStar.1} ∩
          {z | z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2}) := by
      ext z; simp [E, hzBox]
    rw [heq]
    exact ((measurableSet_singleton zStar.1).preimage measurable_fst).inter
      (((measurableSet_unifClusterBox a b zStar.1).preimage measurable_snd).inter
        ((measurableSet_dyadicCell_preimage (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ)
          measurable_const measurable_id).preimage measurable_snd))
  have hcell_sub : ∀ θ : Fin L → Fin p,
      dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2 ⊆
        unifClusterBox (p := p) a b zStar.1 := fun θ x hx ↦ by
    rw [unifClusterBox_def, Set.mem_univ_pi]
    rw [dyadicCell_def, Set.mem_univ_pi] at hx
    intro k
    have hsub := dyadicInterval_subset_Ioc (a := a zStar.1) hω.le (splitCount θ k)
      ((zStar.2 k - a zStar.1) / ω)
    rw [show a zStar.1 + ω = b zStar.1 by linarith [hwidth zStar.1]] at hsub
    exact hsub (hx k)
  have hreal_eq : ∀ θ,
      (clusterPointMeasure K p a b).real {z | E θ zStar z} =
        (K : ℝ)⁻¹ * (2 : ℝ) ^ (-(L : ℤ)) := fun θ ↦ by
    rw [clusterPointMeasure_real_eq hab (hE_meas θ)]
    have hsum : ∑ t : Fin K,
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)).real
          {x | (t, x) ∈ {z | E θ zStar z}} = (2 : ℝ) ^ (-(L : ℤ)) := by
      rw [Finset.sum_eq_single zStar.1]
      · have hset : {x : Fin p → ℝ | (zStar.1, x) ∈ {z | E θ zStar z}} =
            dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2 := by
          ext x
          simp only [Set.mem_ofPred_eq, E, hzBox, true_and]
          exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hcell_sub θ hx, hx⟩⟩
        rw [hset, show b zStar.1 = a zStar.1 + ω by linarith [hwidth zStar.1],
          pi_uniformMeasure_dyadicCell_real (a zStar.1) ω hω (splitCount θ) zStar.2,
          ← Nat.cast_sum, sum_splitCount]
      · intro t _ hne
        have hemp : {x : Fin p → ℝ | E θ zStar (t, x)} = ∅ := by ext x; simp [E, hne]
        rw [show {x : Fin p → ℝ | (t, x) ∈ {z | E θ zStar z}} = {x | E θ zStar (t, x)} from rfl,
          hemp, measureReal_empty]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
  refine ⟨fun θ D i ↦ ?_, hE_meas, fun θ ↦ (hreal_eq θ).ge, fun j _ θ ↦ ?_, fun j _ θ z hz ↦ ?_⟩
  · rw [hW_gated zStar hzStar D θ i, clusterWeight_gated_eq_indicator zStar D θ i,
      show b zStar.1 - a zStar.1 = ω from hwidth zStar.1]
  · rw [integral_clusterPointMeasure_indicator_abs_sub hab (hE_meas θ) zStar j, hreal_eq θ]
    have hsum :
        (∑ t : Fin K,
          ∫ x, Set.indicator {x : Fin p → ℝ | (t, x) ∈ {z | E θ zStar z}}
              (fun x ↦ |x j - zStar.2 j|) x
            ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t))) =
        ∫ x, Set.indicator (dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2)
            (fun x ↦ |x j - zStar.2 j|) x
          ∂(Measure.pi fun _ : Fin p ↦
            TauCeti.Probability.uniformMeasure (a zStar.1) (b zStar.1)) := by
      rw [Finset.sum_eq_single zStar.1]
      · have hset : {x : Fin p → ℝ | (zStar.1, x) ∈ {z | E θ zStar z}} =
            dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2 := by
          ext x; simp only [Set.mem_ofPred_eq, E, hzBox, true_and]
          exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hcell_sub θ hx, hx⟩⟩
        rw [hset]
      · intro t _ hne
        have hemp : {x : Fin p → ℝ | E θ zStar (t, x)} = ∅ := by ext x; simp [E, hne]
        rw [show {x : Fin p → ℝ | (t, x) ∈ {z | E θ zStar z}} = {x | E θ zStar (t, x)} from rfl,
          hemp]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, show b zStar.1 = a zStar.1 + ω by linarith [hwidth zStar.1]]
    have hIcc : ∀ k : Fin p, zStar.2 k ∈ Set.Icc (a zStar.1) (a zStar.1 + ω) := fun k ↦ by
      rw [show a zStar.1 + ω = b zStar.1 by linarith [hwidth zStar.1]]
      exact Set.Ioo_subset_Icc_self (hzStar k)
    have hle := integral_pi_uniformMeasure_dyadicCell_abs_sub_le (a zStar.1) ω hω
      (splitCount θ) hIcc j
    rw [← Nat.cast_sum, sum_splitCount] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  · have hIcc : ∀ k : Fin p, zStar.2 k ∈ Set.Icc (a zStar.1) (a zStar.1 + ω) := fun k ↦ by
      rw [show a zStar.1 + ω = b zStar.1 by linarith [hwidth zStar.1]]
      exact Set.Ioo_subset_Icc_self (hzStar k)
    have hle := dyadicCell_abs_sub_le (fun _ ↦ hω) (splitCount θ) hIcc hz.2.2.2 j
    exact hle.trans_eq (by ring)

lemma withinCluster_merged_cell_bounds {K n p L : ℕ} [NeZero K] {a b : Fin K → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hwidth : ∀ t : Fin K, b t - a t = ω) (S : Finset (Fin p)) :
    let E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
      fun θ zStar z ↦
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
    ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, rfClusterMergedWeight K n p L a b zStar D θ i =
        rfIndicatorCellWeight (E θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
      (∀ θ, (K : ℝ)⁻¹ * (2 : ℝ) ^ (-(L : ℤ)) ≤
        (clusterPointMeasure K p a b).real {z | E θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E θ zStar z} * ω *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
  classical
  intro E zStar hzStar
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by linarith [hwidth t]
  have hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z} := fun θ ↦
    (measurableSet_dyadicCell_preimage (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ)
      measurable_const measurable_id).preimage measurable_snd
  have hIcc : ∀ k : Fin p, zStar.2 k ∈ Set.Icc (a zStar.1) (a zStar.1 + ω) := fun k ↦ by
    rw [show a zStar.1 + ω = b zStar.1 by linarith [hwidth zStar.1]]
    exact Set.Ioo_subset_Icc_self (hzStar k)
  refine ⟨fun θ D i ↦ ?_, hE_meas, fun θ ↦ ?_, fun j _ θ ↦ ?_, fun j _ θ z hz ↦ ?_⟩
  · rw [rfClusterMergedWeight_def, rfMergedWeight_def, rfCellCount_def,
      rfIndicatorCellWeight_eq_ite (E θ zStar) D i]
    simp [E, hwidth zStar.1]
  · rw [clusterPointMeasure_real_eq hab (hE_meas θ)]
    have hterm : (2 : ℝ) ^ (-(L : ℤ)) ≤ ∑ t : Fin K,
        (Measure.pi fun _ : Fin p ↦ TauCeti.Probability.uniformMeasure (a t) (b t)).real
          {x | (t, x) ∈ {z | E θ zStar z}} := by
      have htStar :
          (Measure.pi fun _ : Fin p ↦
              TauCeti.Probability.uniformMeasure (a zStar.1) (b zStar.1)).real
            {x | (zStar.1, x) ∈ {z | E θ zStar z}} = (2 : ℝ) ^ (-(L : ℤ)) := by
        have hset : {x : Fin p → ℝ | (zStar.1, x) ∈ {z | E θ zStar z}} =
            dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2 := rfl
        rw [hset, show b zStar.1 = a zStar.1 + ω by linarith [hwidth zStar.1],
          pi_uniformMeasure_dyadicCell_real (a zStar.1) ω hω (splitCount θ) zStar.2,
          ← Nat.cast_sum, sum_splitCount]
      calc
        (2 : ℝ) ^ (-(L : ℤ))
            = (Measure.pi fun _ : Fin p ↦
                TauCeti.Probability.uniformMeasure (a zStar.1) (b zStar.1)).real
                  {x | (zStar.1, x) ∈ {z | E θ zStar z}} := htStar.symm
        _ ≤ ∑ t : Fin K, (Measure.pi fun _ : Fin p ↦
                TauCeti.Probability.uniformMeasure (a t) (b t)).real
                  {x | (t, x) ∈ {z | E θ zStar z}} :=
            Finset.single_le_sum (f := fun t ↦ (Measure.pi fun _ : Fin p ↦
                TauCeti.Probability.uniformMeasure (a t) (b t)).real
                  {x | (t, x) ∈ {z | E θ zStar z}})
              (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ zStar.1)
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  · have : IsProbabilityMeasure (clusterPointMeasure K p a b) :=
      isProbabilityMeasure_clusterPointMeasure K p hab
    have hpt : ∀ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z ≤
        Set.indicator {z | E θ zStar z}
          (fun _ ↦ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) z := fun z ↦ by
      by_cases hz : E θ zStar z
      · simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hz]
        exact dyadicCell_abs_sub_le (fun _ ↦ hω) (splitCount θ) hIcc hz j
      · simp [Set.indicator_of_notMem, hz]
    have hmeas_l : Measurable fun z : Fin K × (Fin p → ℝ) ↦
        Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z :=
      (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_snd |>.sub_const
        _)).indicator (hE_meas θ)
    have hint_r : Integrable (Set.indicator {z | E θ zStar z}
        (fun _ ↦ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) (clusterPointMeasure K p a b) :=
      (integrable_const (ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))).indicator (hE_meas θ)
    have hint_l : Integrable (Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|))
        (clusterPointMeasure K p a b) := by
      refine Integrable.of_bound hmeas_l.aestronglyMeasurable
        (ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)]
      by_cases hz : E θ zStar z
      · simpa [Set.indicator_of_mem, hz] using
          dyadicCell_abs_sub_le (fun _ ↦ hω) (splitCount θ) hIcc hz j
      · have h0 : 0 ≤ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by positivity
        simpa [Set.indicator_of_notMem, hz] using h0
    have hm := integral_mono hint_l hint_r hpt
    have hr_eq : ∫ z, Set.indicator {z | E θ zStar z}
          (fun _ ↦ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) z ∂(clusterPointMeasure K p a b) =
        (clusterPointMeasure K p a b).real {z | E θ zStar z} *
          (ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
      rw [show Set.indicator {z | E θ zStar z} (fun _ ↦ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) =
          fun z ↦ Set.indicator {z | E θ zStar z} (1 : (Fin K × (Fin p → ℝ)) → ℝ) z *
            (ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) from by
        ext z; simp [Set.indicator],
        integral_mul_const, integral_indicator_one (hE_meas θ)]
    exact hm.trans_eq (by rw [hr_eq]; ring)
  · have h1 := dyadicCell_abs_sub_le (fun _ ↦ hω) (splitCount θ) hIcc hz j
    have h2 : ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) ≤
        2 * ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
      have hpos : 0 ≤ ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by positivity
      linarith
    exact h1.trans h2

/-! #### Contiguous-Span Merged Cell Bounds (`K = 2^r`, `r ≥ 1`) -/

private lemma nat_lt_div_succ_mul (a b : ℕ) (hb : 0 < b) : a < (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  nlinarith

private lemma nat_mul_lt_of_div_lt {a q b : ℕ} (hb : 0 < b) (h : a / b < q) : a < q * b := by
  have h1 := nat_lt_div_succ_mul a b hb
  have h2 : a / b + 1 ≤ q := h
  nlinarith

private lemma dyadicIndex_contiguous_of_ge {r k tStar : ℕ} {a₀ ω x : ℝ} (hω : 0 < ω)
    (hrk : r ≤ k) (ht : tStar < 2 ^ r)
    (hx : x ∈ Set.Ioo (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω)) :
    let v := (x - a₀) / (((2 ^ r : ℕ) : ℝ) * ω)
    tStar * 2 ^ (k - r) ≤ dyadicIndex k v ∧
      dyadicIndex k v + 1 ≤ (tStar + 1) * 2 ^ (k - r) := by
  intro v
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr (by
    have h0 : (0 : ℝ) ≤ (tStar : ℝ) * ω := by positivity
    linarith [hx.1])) (by positivity)
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
    rw [← pow_add, add_tsub_cancel_of_le hrk]
  have h1 : ((tStar * 2 ^ (k - r) : ℕ) : ℝ) < v * (2 : ℝ) ^ k := by
    push_cast
    dsimp only [v]
    rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (x - a₀) / ((2 : ℝ) ^ r * ω) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (k - r)) =
        ((x - a₀) / ω) * (2 : ℝ) ^ (k - r) := by field_simp [hω.ne']
    rw [hdiv]
    have hx' : (tStar : ℝ) < (x - a₀) / ω := by rw [lt_div_iff₀ hω]; linarith [hx.1]
    exact mul_lt_mul_of_pos_right hx' (by positivity)
  have h2 : v * (2 : ℝ) ^ k < (((tStar + 1) * 2 ^ (k - r) : ℕ) : ℝ) := by
    push_cast
    dsimp only [v]
    rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : (x - a₀) / ((2 : ℝ) ^ r * ω) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (k - r)) =
        ((x - a₀) / ω) * (2 : ℝ) ^ (k - r) := by field_simp [hω.ne']
    rw [hdiv]
    have hx' : (x - a₀) / ω < (tStar : ℝ) + 1 := by rw [div_lt_iff₀ hω]; linarith [hx.2]
    exact mul_lt_mul_of_pos_right hx' (by positivity)
  have hlt_pow : v * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
    refine h2.trans_le ?_
    exact_mod_cast (by calc
      (tStar + 1) * 2 ^ (k - r) ≤ 2 ^ r * 2 ^ (k - r) := Nat.mul_le_mul_right _ ht
      _ = 2 ^ k := by rw [← pow_add, add_tsub_cancel_of_le hrk])
  have hfl_lt : Nat.floor (v * (2 : ℝ) ^ k) < 2 ^ k :=
    (Nat.floor_lt (mul_nonneg hv0 (by positivity))).mpr hlt_pow
  have hidx : dyadicIndex k v = Nat.floor (v * (2 : ℝ) ^ k) := by
    rw [dyadicIndex_def]; exact min_eq_right (Nat.le_pred_of_lt hfl_lt)
  rw [hidx]
  refine ⟨Nat.le_floor h1.le,
    Nat.succ_le_of_lt ((Nat.floor_lt (mul_nonneg hv0 (by positivity))).mpr h2)⟩

private lemma dyadicIndex_contiguous_of_lt {r k tStar : ℕ} {a₀ ω x : ℝ} (hω : 0 < ω)
    (hkr : k < r) (ht : tStar < 2 ^ r)
    (hx : x ∈ Set.Ioo (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω)) :
    dyadicIndex k ((x - a₀) / (((2 ^ r : ℕ) : ℝ) * ω)) = tStar / 2 ^ (r - k) := by
  let v := (x - a₀) / (((2 ^ r : ℕ) : ℝ) * ω)
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr (by
    have h0 : (0 : ℝ) ≤ (tStar : ℝ) * ω := by positivity
    linarith [hx.1])) (by positivity)
  have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ k * (2 : ℝ) ^ (r - k) := by
    rw [← pow_add, add_tsub_cancel_of_le hkr.le]
  have hmul_eq : v * (2 : ℝ) ^ k = ((x - a₀) / ω) / (2 : ℝ) ^ (r - k) := by
    dsimp only [v]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp [hω.ne']
  let q := tStar / 2 ^ (r - k)
  have hq1 : q * 2 ^ (r - k) ≤ tStar := Nat.div_mul_le_self tStar _
  have hq2 : tStar + 1 ≤ (q + 1) * 2 ^ (r - k) := nat_lt_div_succ_mul tStar _ (by positivity)
  have hv1 : (q : ℝ) < v * (2 : ℝ) ^ k := by
    rw [hmul_eq, lt_div_iff₀ (by positivity)]
    have hq1R : (q : ℝ) * (2 : ℝ) ^ (r - k) ≤ (tStar : ℝ) := by exact_mod_cast hq1
    have hx1 : (tStar : ℝ) < (x - a₀) / ω := by rw [lt_div_iff₀ hω]; linarith [hx.1]
    linarith
  have hv2 : v * (2 : ℝ) ^ k < (q : ℝ) + 1 := by
    rw [hmul_eq, div_lt_iff₀ (by positivity)]
    have hq2R : (tStar : ℝ) + 1 ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (r - k) := by exact_mod_cast hq2
    have hx2 : (x - a₀) / ω < (tStar : ℝ) + 1 := by rw [div_lt_iff₀ hω]; linarith [hx.2]
    linarith
  have hq_lt : q < 2 ^ k := by
    have : tStar < 2 ^ (r - k) * 2 ^ k := by
      rw [← pow_add, tsub_add_cancel_of_le hkr.le]; exact ht
    exact Nat.div_lt_of_lt_mul this
  have hfl : Nat.floor (v * (2 : ℝ) ^ k) = q :=
    Nat.floor_eq_iff (mul_nonneg hv0 (by positivity)) |>.mpr ⟨hv1.le, hv2⟩
  rw [dyadicIndex_def, hfl]
  exact min_eq_right (Nat.le_pred_of_lt hq_lt)

private lemma contiguous_dyadic_interval_cases {r k tStar : ℕ} {a₀ ω x : ℝ} (hω : 0 < ω)
    (ht : tStar < 2 ^ r)
    (hx : x ∈ Set.Ioo (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω)) :
    let K : ℕ := 2 ^ r
    let ℓ := dyadicLeftEndpoint a₀ ((K : ℝ) * ω) k ((x - a₀) / ((K : ℝ) * ω))
    let u := dyadicRightEndpoint a₀ ((K : ℝ) * ω) k ((x - a₀) / ((K : ℝ) * ω))
    (r ≤ k →
      Set.Ioc ℓ u ⊆ Set.Ioc (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω) ∧
      (TauCeti.Probability.uniformMeasure
          (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω)).real
        (Set.Ioc ℓ u) = (2 : ℝ) ^ ((r : ℤ) - (k : ℤ)) ∧
      ∀ t : ℕ, t < K → t ≠ tStar →
        (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω)).real
          (Set.Ioc ℓ u) = 0) ∧
    (k < r →
      ℓ = a₀ + (((tStar / 2 ^ (r - k)) * 2 ^ (r - k) : ℕ) : ℝ) * ω ∧
      u = a₀ + (((tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) : ℕ) : ℝ) * ω ∧
      ∀ t : ℕ, t < K →
        (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω)).real
          (Set.Ioc ℓ u) =
          if t / 2 ^ (r - k) = tStar / 2 ^ (r - k) then 1 else 0) := by
  intro K ℓ u
  have hK_nat : (K : ℝ) = ((2 ^ r : ℕ) : ℝ) := by simp [K]
  have hdiff : u - ℓ = ((K : ℝ) * ω) * (2 : ℝ) ^ (-(k : ℤ)) :=
    dyadicRightEndpoint_sub_left a₀ ((K : ℝ) * ω) k _
  constructor
  · intro hrk
    rcases dyadicIndex_contiguous_of_ge hω hrk ht hx with ⟨hi1, hi2⟩
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
      rw [← pow_add, add_tsub_cancel_of_le hrk]
    have hℓ_ge : a₀ + (tStar : ℝ) * ω ≤ ℓ := by
      dsimp only [ℓ]; rw [dyadicLeftEndpoint_def]
      have hdiv : ((tStar : ℝ) * (2 : ℝ) ^ (k - r)) / (2 : ℝ) ^ k ≤
          (dyadicIndex k ((x - a₀) / ((K : ℝ) * ω)) : ℝ) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by simpa [hK_nat] using (by exact_mod_cast hi1 :
          ((tStar * 2 ^ (k - r) : ℕ) : ℝ) ≤ (dyadicIndex k ((x - a₀) / (((2 ^ r : ℕ) : ℝ) * ω)) :
            ℝ))) (by positivity)
      have hK_eq : (K : ℝ) = (2 : ℝ) ^ r := by simp [K]
      have h1 : (K : ℝ) * ω * (((tStar : ℝ) * (2 : ℝ) ^ (k - r)) / (2 : ℝ) ^ k) =
          (tStar : ℝ) * ω := by rw [hK_eq, hpow]; field_simp
      have h2 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (K : ℝ) * ω)
      linarith
    have hu_le : u ≤ a₀ + ((tStar : ℝ) + 1) * ω := by
      dsimp only [u]; rw [dyadicRightEndpoint_def]
      have hdiv : ((dyadicIndex k ((x - a₀) / ((K : ℝ) * ω)) : ℝ) + 1) / (2 : ℝ) ^ k ≤
          (((tStar : ℝ) + 1) * (2 : ℝ) ^ (k - r)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (by simpa [hK_nat] using (by exact_mod_cast hi2 :
          ((dyadicIndex k ((x - a₀) / (((2 ^ r : ℕ) : ℝ) * ω)) + 1 : ℕ) : ℝ) ≤
            (((tStar + 1) * 2 ^ (k - r) : ℕ) : ℝ))) (by positivity)
      have hK_eq : (K : ℝ) = (2 : ℝ) ^ r := by simp [K]
      have h1 : (K : ℝ) * ω * ((((tStar : ℝ) + 1) * (2 : ℝ) ^ (k - r)) / (2 : ℝ) ^ k) =
          ((tStar : ℝ) + 1) * ω := by rw [hK_eq, hpow]; field_simp
      have h2 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (K : ℝ) * ω)
      linarith
    have hsub : Set.Ioc ℓ u ⊆ Set.Ioc (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω) :=
      fun y hy ↦ ⟨hℓ_ge.trans_lt hy.1, hy.2.trans hu_le⟩
    refine ⟨hsub, ?_, fun t _ hne ↦ ?_⟩
    · have hinter : Set.Ioc ℓ u ∩ Set.Ioc (a₀ + (tStar : ℝ) * ω) (a₀ + ((tStar : ℝ) + 1) * ω) =
          Set.Ioc ℓ u := Set.inter_eq_left.mpr hsub
      have hlt : ℓ < u := dyadicLeftEndpoint_lt_right (by positivity) k _
      have hw_nn : 0 ≤ a₀ + ((tStar : ℝ) + 1) * ω - (a₀ + (tStar : ℝ) * ω) := by linarith
      rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hw_nn,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), hdiff]
      have h1 : a₀ + ((tStar : ℝ) + 1) * ω - (a₀ + (tStar : ℝ) * ω) = ω := by ring
      have hK_eq : (K : ℝ) = (2 : ℝ) ^ (r : ℤ) := by simp [K]
      rw [h1, hK_eq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp [hω.ne']
    · have hdisj : Set.Ioc ℓ u ∩ Set.Ioc (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y ⟨hy1, hy2⟩
        have hy1' := hsub hy1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (t : ℝ) + 1 ≤ (tStar : ℝ) := by exact_mod_cast hlt
          nlinarith [hy1'.1, hy2.2]
        · have : (tStar : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
          nlinarith [hy1'.2, hy2.1]
      rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty, mul_zero,
        ENNReal.toReal_zero]
  · intro hkr
    have hidx := dyadicIndex_contiguous_of_lt hω hkr ht hx
    have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ k * (2 : ℝ) ^ (r - k) := by
      rw [← pow_add, add_tsub_cancel_of_le hkr.le]
    have hK_eq : (K : ℝ) = (2 : ℝ) ^ r := by simp [K]
    have hℓ_eq : ℓ = a₀ + (((tStar / 2 ^ (r - k)) * 2 ^ (r - k) : ℕ) : ℝ) * ω := by
      dsimp only [ℓ]; rw [dyadicLeftEndpoint_def, hK_nat, hidx, ← hK_nat, hK_eq, hpow]
      push_cast; field_simp
    have hu_eq : u = a₀ + (((tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) : ℕ) : ℝ) * ω := by
      dsimp only [u]; rw [dyadicRightEndpoint_def, hK_nat, hidx, ← hK_nat, hK_eq, hpow]
      push_cast; field_simp
    refine ⟨hℓ_eq, hu_eq, fun t _ ↦ ?_⟩
    by_cases hq : t / 2 ^ (r - k) = tStar / 2 ^ (r - k)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
      have ht1 : (tStar / 2 ^ (r - k)) * 2 ^ (r - k) ≤ t := by
        rw [← hq]; exact Nat.div_mul_le_self t _
      have ht2 : t + 1 ≤ (tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) := by
        rw [← hq]; exact nat_lt_div_succ_mul t _ (by positivity)
      have hsub : Set.Ioc (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) ⊆ Set.Ioc ℓ u := by
        intro y hy
        rw [hℓ_eq, hu_eq]
        have h1 : (((tStar / 2 ^ (r - k)) * 2 ^ (r - k) : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        have h2 : (t : ℝ) + 1 ≤ (((tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) : ℕ) : ℝ) := by
          exact_mod_cast ht2
        exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      have : IsProbabilityMeasure
          (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω)) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
      have hlen : 0 ≤ a₀ + ((t : ℝ) + 1) * ω - (a₀ + (t : ℝ) * ω) := by linarith
      rw [Measure.real, TauCeti.Probability.uniformMeasure_apply,
        Set.inter_eq_right.mpr hsub, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hlen, inv_mul_cancel₀ (by linarith)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
      have hdisj : Set.Ioc ℓ u ∩ Set.Ioc (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y ⟨hy1, hy2⟩
        rw [hℓ_eq, hu_eq] at hy1
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · have h1 : t + 1 ≤ (tStar / 2 ^ (r - k)) * 2 ^ (r - k) :=
            nat_mul_lt_of_div_lt (by positivity) hlt
          have h1R : (t : ℝ) + 1 ≤ (((tStar / 2 ^ (r - k)) * 2 ^ (r - k) : ℕ) : ℝ) := by
            exact_mod_cast h1
          nlinarith [hy1.1, hy2.2]
        · have h2 : (tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) ≤ t :=
            (Nat.mul_le_mul_right _ hgt).trans (Nat.div_mul_le_self t _)
          have h2R : (((tStar / 2 ^ (r - k) + 1) * 2 ^ (r - k) : ℕ) : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast h2
          nlinarith [hy1.2, hy2.1]
      rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty, mul_zero,
        ENNReal.toReal_zero]

private lemma sum_uniformMeasure_contiguous_abs_sub_le (a₀ ω xStar : ℝ) (hω : 0 < ω)
    (q m : ℕ) (hm : 0 < m)
    (hx : xStar ∈ Set.Icc (a₀ + (q * m : ℕ) * ω) (a₀ + ((q + 1) * m : ℕ) * ω)) :
    ∑ t ∈ Finset.filter (fun t : ℕ ↦ t / m = q) (Finset.range ((q + 1) * m)),
        ∫ u, |u - xStar|
          ∂TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) ≤
      (m : ℝ) * (((m : ℝ) * ω) / 2) := by
  have hfilt : Finset.filter (fun t : ℕ ↦ t / m = q) (Finset.range ((q + 1) * m)) =
      (Finset.range m).image (fun k ↦ q * m + k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨t % m, Nat.mod_lt _ hm, by have := Nat.div_add_mod t m; linarith⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      rw [add_comm (q * m) k, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hk, zero_add]
  rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hinter : ∀ k ∈ Finset.range m,
      ∫ u, |u - xStar|
          ∂TauCeti.Probability.uniformMeasure (a₀ + ((q * m + k : ℕ) : ℝ) * ω)
            (a₀ + (((q * m + k : ℕ) : ℝ) + 1) * ω) =
        ω⁻¹ * ∫ u in (a₀ + ((q * m : ℕ) : ℝ) * ω + (k : ℝ) * ω)..
            (a₀ + ((q * m : ℕ) : ℝ) * ω + ((k : ℝ) + 1) * ω), |u - xStar| := fun k _ ↦ by
    rw [TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul]
    have h1 : a₀ + (((q * m + k : ℕ) : ℝ) + 1) * ω - (a₀ + ((q * m + k : ℕ) : ℝ) * ω) = ω := by
      ring
    rw [h1]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hinter, ← Finset.mul_sum]
  have hsum_int : ∀ s : ℕ,
      ∑ k ∈ Finset.range s, ∫ u in (a₀ + ((q * m : ℕ) : ℝ) * ω + (k : ℝ) * ω)..
          (a₀ + ((q * m : ℕ) : ℝ) * ω + ((k : ℝ) + 1) * ω), |u - xStar| =
        ∫ u in (a₀ + ((q * m : ℕ) : ℝ) * ω)..(a₀ + ((q * m : ℕ) : ℝ) * ω + (s : ℝ) * ω),
          |u - xStar| := fun s ↦ by
    induction s with
    | zero => simp
    | @succ s ih =>
      rw [Finset.sum_range_succ, ih, show a₀ + ((q * m : ℕ) : ℝ) * ω + ((s + 1 : ℕ) : ℝ) * ω =
          a₀ + ((q * m : ℕ) : ℝ) * ω + ((s : ℝ) + 1) * ω from by push_cast; ring]
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      all_goals
        exact (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [hsum_int m]
  have hend : a₀ + ((q * m : ℕ) : ℝ) * ω + (m : ℝ) * ω = a₀ + (((q + 1) * m : ℕ) : ℝ) * ω := by
    push_cast; ring
  rw [hend]
  have hlt : a₀ + ((q * m : ℕ) : ℝ) * ω < a₀ + (((q + 1) * m : ℕ) : ℝ) * ω := by
    have hm1 : (q * m : ℕ) < (q + 1) * m := by nlinarith
    have hm1R : ((q * m : ℕ) : ℝ) < (((q + 1) * m : ℕ) : ℝ) := by exact_mod_cast hm1
    nlinarith
  have hmω : (a₀ + (((q + 1) * m : ℕ) : ℝ) * ω) - (a₀ + ((q * m : ℕ) : ℝ) * ω) = (m : ℝ) * ω := by
    push_cast; ring
  have hfull : (m : ℝ) * ∫ u, |u - xStar|
        ∂TauCeti.Probability.uniformMeasure (a₀ + ((q * m : ℕ) : ℝ) * ω)
          (a₀ + (((q + 1) * m : ℕ) : ℝ) * ω) =
      ω⁻¹ * ∫ u in (a₀ + ((q * m : ℕ) : ℝ) * ω)..(a₀ + (((q + 1) * m : ℕ) : ℝ) * ω),
        |u - xStar| := by
    rw [TauCeti.Probability.integral_uniformMeasure hlt.le, smul_eq_mul, hmω]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hω.ne', hm_ne]
  rw [← hfull]
  have hle := integral_abs_sub_uniformMeasure_le hlt hx
  rw [hmω] at hle
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)

private lemma integral_ite_Ioc_abs_sub_eq_zero_of_real_zero {a_t b_t ℓ u x₀ : ℝ}
    (ht : a_t < b_t)
    (h0 : (TauCeti.Probability.uniformMeasure a_t b_t).real (Set.Ioc ℓ u) = 0) :
    ∫ y, (if y ∈ Set.Ioc ℓ u then |y - x₀| else 0)
        ∂(TauCeti.Probability.uniformMeasure a_t b_t) = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a_t b_t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  have hnull : TauCeti.Probability.uniformMeasure a_t b_t (Set.Ioc ℓ u) = 0 :=
    (measureReal_eq_zero_iff).mp h0
  have hae : ∀ᵐ y ∂TauCeti.Probability.uniformMeasure a_t b_t,
      (if y ∈ Set.Ioc ℓ u then |y - x₀| else 0) = 0 := by
    have hnot : ∀ᵐ y ∂TauCeti.Probability.uniformMeasure a_t b_t, y ∉ Set.Ioc ℓ u :=
      ae_iff.mpr
        (by rw [show {y | ¬ y ∉ Set.Ioc ℓ u} = Set.Ioc ℓ u from by ext y; simp]; exact hnull)
    exact hnot.mono fun y hy ↦ by simp [hy]
  exact integral_eq_zero_of_ae hae

private lemma integral_ite_Ioc_abs_sub_le_full {a_t b_t ℓ u x₀ : ℝ} (_ht : a_t ≤ b_t) :
    ∫ y, (if y ∈ Set.Ioc ℓ u then |y - x₀| else 0)
        ∂(TauCeti.Probability.uniformMeasure a_t b_t) ≤
      ∫ y, |y - x₀| ∂(TauCeti.Probability.uniformMeasure a_t b_t) := by
  have hint_abs : Integrable (fun y ↦ |y - x₀|) (TauCeti.Probability.uniformMeasure a_t b_t) :=
    TauCeti.Probability.integrable_uniformMeasure
      (((continuous_abs.comp (continuous_id.sub
        continuous_const)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  have hint_ite : Integrable (fun y ↦ if y ∈ Set.Ioc ℓ u then |y - x₀| else 0)
      (TauCeti.Probability.uniformMeasure a_t b_t) :=
    (hint_abs.indicator (measurableSet_Ioc (a := ℓ) (b := u))).congr
      (ae_of_all _ fun y ↦ by simp [Set.indicator])
  exact integral_mono hint_ite hint_abs fun y ↦ by
    by_cases hy : y ∈ Set.Ioc ℓ u
    · simp [hy]
    · simp [hy]

private lemma contiguousSpan_subblock {r p L : ℕ} (hp : 0 < p) (θ : Fin L → Fin p)
    (zStar1 : Fin (2 ^ r)) (hall : ∀ k : Fin p, splitCount θ k < r) :
    let M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (splitCount θ)
    let d := r - M
    let q := zStar1.1 / 2 ^ d
    let B : Finset (Fin (2 ^ r)) := Finset.univ.filter fun t : Fin (2 ^ r) ↦ t.1 / 2 ^ d = q
    (∃ kM : Fin p, splitCount θ kM = M) ∧ M < r ∧ M ≤ L ∧ 2 ^ r = 2 ^ M * 2 ^ d ∧
      q < 2 ^ M ∧ B.card = 2 ^ d ∧
      (∀ k : Fin p, splitCount θ k ≤ M ∧
        ∀ t ∈ B, t.1 / 2 ^ (r - splitCount θ k) = zStar1.1 / 2 ^ (r - splitCount θ k)) := by
  intro M d q B
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne (splitCount θ) with ⟨kM, _, hkM⟩
  have hkM' : splitCount θ kM = M := hkM.symm
  have hMr : M < r := hkM' ▸ hall kM
  have hML : M ≤ L := by
    calc
      M = splitCount θ kM := hkM
      _ ≤ ∑ k : Fin p, splitCount θ k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ kM)
      _ = L := sum_splitCount θ
  have hK_mul : 2 ^ r = 2 ^ M * 2 ^ d := by
    dsimp only [d]; rw [← pow_add, add_tsub_cancel_of_le hMr.le]
  have hq_lt : q < 2 ^ M := by
    have hz : zStar1.1 < 2 ^ d * 2 ^ M := by rw [mul_comm, ← hK_mul]; exact zStar1.isLt
    exact Nat.div_lt_of_lt_mul hz
  have hB_card : B.card = 2 ^ d := by
    rw [← Finset.card_range (2 ^ d)]
    refine Finset.card_bij (s := B) (t := Finset.range (2 ^ d)) (fun t _ ↦ t.1 % 2 ^ d)
      (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
      (fun t₁ ht₁ t₂ ht₂ hmod ↦ Fin.ext (by
        have h1 : t₁.1 / 2 ^ d = q := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.1 / 2 ^ d = q := (Finset.mem_filter.mp ht₂).2
        have hd1 := Nat.div_add_mod t₁.1 (2 ^ d)
        have hd2 := Nat.div_add_mod t₂.1 (2 ^ d)
        rw [h1] at hd1; rw [h2] at hd2; rw [hmod] at hd1; linarith))
      (fun m hm ↦ ?_)
    have hm' : m < 2 ^ d := Finset.mem_range.mp hm
    have hlt : q * 2 ^ d + m < 2 ^ r := by
      have h1 : (q + 1) * 2 ^ d ≤ 2 ^ M * 2 ^ d := Nat.mul_le_mul_right _ hq_lt
      nlinarith [hK_mul]
    refine ⟨⟨q * 2 ^ d + m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only
      rw [add_comm (q * 2 ^ d) m, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hm', zero_add]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hm']
  refine ⟨⟨kM, hkM'⟩, hMr, hML, hK_mul, hq_lt, hB_card, fun k ↦ ?_⟩
  have hkM_le : splitCount θ k ≤ M := Finset.le_sup' (splitCount θ) (Finset.mem_univ k)
  refine ⟨hkM_le, fun t ht ↦ ?_⟩
  rcases Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left hkM_le r) with ⟨m, hm⟩
  rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (Finset.mem_filter.mp ht).2]

lemma contiguousSpan_merged_cell_bounds {r n p L : ℕ} (hr : 1 ≤ r) (a₀ ω : ℝ)
    (hω : 0 < ω) (S : Finset (Fin p)) :
    let K := 2 ^ r
    let a : Fin K → ℝ := fun t ↦ a₀ + (t : ℝ) * ω
    let b : Fin K → ℝ := fun t ↦ a₀ + ((t : ℝ) + 1) * ω
    let E : (Fin L → Fin p) → (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
      fun θ zStar z ↦
        z.2 ∈ dyadicCell (fun _ ↦ a₀) (fun _ ↦ (K : ℝ) * ω) (splitCount θ) zStar.2
    ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, rfSpanMergedWeight K n p L a₀ ((K : ℝ) * ω) zStar D θ i =
        rfIndicatorCellWeight (E θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
      (∀ θ, (2 : ℝ) ^ (-(L : ℤ)) ≤
        (clusterPointMeasure K p a b).real {z | E θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E θ zStar z} *
            ((2 : ℝ) ^ ((r : ℤ) - 1) * ω) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E θ zStar z →
        |z.2 j - zStar.2 j| ≤
          2 * ((2 : ℝ) ^ ((r : ℤ) - 1) * ω) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
  classical
  intro K a b E zStar hzStar
  let μt : Fin K → Measure ℝ := fun t ↦ TauCeti.Probability.uniformMeasure (a t) (b t)
  let μpi : Fin K → Measure (Fin p → ℝ) := fun t ↦ Measure.pi fun _ : Fin p ↦ μt t
  let slice : (Fin L → Fin p) → Fin K → Set (Fin p → ℝ) :=
    fun θ t ↦ {x | (t, x) ∈ {z | E θ zStar z}}
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by dsimp only [a, b]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) * ω := by positivity
  have hK_eq : (K : ℝ) = (2 : ℝ) ^ (r : ℤ) := by simp [K]
  have hCw_eq : (K : ℝ) * ω / 2 = (2 : ℝ) ^ ((r : ℤ) - 1) * ω := by
    rw [hK_eq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
  have hE_meas : ∀ θ, MeasurableSet {z | E θ zStar z} := fun θ ↦
    (measurableSet_dyadicCell_preimage (fun _ ↦ a₀) (fun _ ↦ (K : ℝ) * ω) (splitCount θ)
      measurable_const measurable_id).preimage measurable_snd
  have hzStar_big : ∀ k : Fin p, zStar.2 k ∈ Set.Icc a₀ (a₀ + (K : ℝ) * ω) := fun k ↦ by
    have hk := hzStar k
    have ht1 : (0 : ℝ) ≤ (zStar.1.1 : ℝ) := Nat.cast_nonneg _
    have ht2 : (zStar.1.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast zStar.1.isLt
    exact ⟨by dsimp only [a] at hk; nlinarith [hk.1], by dsimp only [b] at hk; nlinarith [hk.2]⟩
  let ℓ : (Fin L → Fin p) → Fin p → ℝ := fun θ k ↦
    dyadicLeftEndpoint a₀ ((K : ℝ) * ω) (splitCount θ k) ((zStar.2 k - a₀) / ((K : ℝ) * ω))
  let u : (Fin L → Fin p) → Fin p → ℝ := fun θ k ↦
    dyadicRightEndpoint a₀ ((K : ℝ) * ω) (splitCount θ k) ((zStar.2 k - a₀) / ((K : ℝ) * ω))
  have hIoc_meas : ∀ θ (t : Fin K) (k : Fin p),
      (μt t).real (Set.Ioc (ℓ θ k) (u θ k)) =
      (if r ≤ splitCount θ k then
          if t = zStar.1 then (2 : ℝ) ^ ((r : ℤ) - (splitCount θ k : ℤ)) else 0
       else if t.1 / 2 ^ (r - splitCount θ k) = zStar.1.1 / 2 ^ (r - splitCount θ k)
          then 1 else 0) := fun θ t k ↦ by
    have hcases := contiguous_dyadic_interval_cases (k := splitCount θ k) hω zStar.1.isLt (hzStar k)
    split_ifs with hge hteq hq
    · subst hteq; exact (hcases.1 hge).2.1
    · exact (hcases.1 hge).2.2 t.1 t.isLt (Fin.val_ne_of_ne hteq)
    · have hlt : splitCount θ k < r := Nat.lt_of_not_le hge
      rw [(hcases.2 hlt).2.2 t.1 t.isLt, ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    · have hlt : splitCount θ k < r := Nat.lt_of_not_le hge
      rw [(hcases.2 hlt).2.2 t.1 t.isLt, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
  have hpi_real : ∀ θ (t : Fin K),
      (μpi t).real (slice θ t) = ∏ k : Fin p, (μt t).real (Set.Ioc (ℓ θ k) (u θ k)) :=
    fun θ t ↦ by
      have : IsProbabilityMeasure (μt t) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab t)
      have hset : slice θ t =
          dyadicCell (fun _ ↦ a₀) (fun _ ↦ (K : ℝ) * ω) (splitCount θ) zStar.2 := rfl
      rw [hset, dyadicCell_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      dsimp only [ℓ, u]; simp only [Measure.real]
  refine ⟨fun θ D i ↦ ?_, hE_meas, fun θ ↦ ?_, fun j hj θ ↦ ?_, fun j _ θ z hz ↦ ?_⟩
  · rw [rfSpanMergedWeight_def, rfMergedWeight_def, rfCellCount_def,
      rfIndicatorCellWeight_eq_ite (E θ zStar) D i]
  · rw [clusterPointMeasure_real_eq hab (hE_meas θ)]
    by_cases hex : ∃ k₀ : Fin p, r ≤ splitCount θ k₀
    · rcases hex with ⟨k₀, hk₀⟩
      have hterm_ge : (2 : ℝ) ^ ((r : ℤ) - (L : ℤ)) ≤ (μpi zStar.1).real (slice θ zStar.1) := by
        rw [hpi_real θ zStar.1]
        have hfac : ∀ k : Fin p, (μt zStar.1).real (Set.Ioc (ℓ θ k) (u θ k)) =
            (2 : ℝ) ^ (if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) :=
          fun k ↦ by rw [hIoc_meas θ zStar.1 k]; by_cases hk : r ≤ splitCount θ k <;> simp [hk]
        simp_rw [hfac]
        have hprod_zpow : ∀ s : Finset (Fin p),
            ∏ k ∈ s, (2 : ℝ) ^
                (if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) =
              (2 : ℝ) ^
                (∑ k ∈ s, if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) :=
          fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert k s hk ih =>
              rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, zpow_add₀ (by norm_num)]
        rw [hprod_zpow Finset.univ]
        refine zpow_le_zpow_right₀ one_le_two ?_
        have hsplit : ∑ k : Fin p,
            (if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) =
            ((r : ℤ) - (splitCount θ k₀ : ℤ)) + ∑ k ∈ Finset.univ.erase k₀,
              (if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h)]
        have hsum_er : -(∑ k ∈ Finset.univ.erase k₀, (splitCount θ k : ℤ)) ≤
            ∑ k ∈ Finset.univ.erase k₀,
              (if r ≤ splitCount θ k then (r : ℤ) - (splitCount θ k : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
        have hL_eq : (L : ℤ) = (splitCount θ k₀ : ℤ) +
            ∑ k ∈ Finset.univ.erase k₀, (splitCount θ k : ℤ) := by
          have hs := sum_splitCount θ
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)] at hs
          exact_mod_cast hs.symm
        linarith
      have hsum_ge : (2 : ℝ) ^ ((r : ℤ) - (L : ℤ)) ≤ ∑ t : Fin K, (μpi t).real (slice θ t) :=
        hterm_ge.trans (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ _))
      calc
        (2 : ℝ) ^ (-(L : ℤ))
            = (K : ℝ)⁻¹ * (2 : ℝ) ^ ((r : ℤ) - (L : ℤ)) := by
              rw [hK_eq, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; field_simp
        _ ≤ (K : ℝ)⁻¹ * ∑ t : Fin K, (μpi t).real (slice θ t) :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    · push Not at hex
      have hall : ∀ k : Fin p, splitCount θ k < r := hex
      by_cases hp0 : p = 0
      · subst hp0
        have h1 : ∀ t : Fin K, (μpi t).real (slice θ t) = 1 := fun t ↦ by
          rw [hpi_real θ t]; exact Finset.prod_empty
        have hsum : ∑ t : Fin K, (μpi t).real (slice θ t) = (K : ℝ) := by
          simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        change (2 : ℝ) ^ (-(L : ℤ)) ≤ (K : ℝ)⁻¹ * ∑ t : Fin K, (μpi t).real (slice θ t)
        rw [hsum, inv_mul_cancel₀ (by positivity)]
        exact zpow_le_one_of_nonpos₀ one_le_two (by omega)
      · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
        rcases contiguousSpan_subblock hp_pos θ zStar.1 hall with
          ⟨_, _, hML, _, _, hB_card, hk_all⟩
        let M := Finset.univ.sup' ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩ (splitCount θ)
        let d := r - M
        let q := zStar.1.1 / 2 ^ d
        let B : Finset (Fin K) := Finset.univ.filter fun t : Fin K ↦ t.1 / 2 ^ d = q
        have hsub_t : ∀ t ∈ B, (μpi t).real (slice θ t) = 1 := fun t ht ↦ by
          rw [hpi_real θ t]
          exact Finset.prod_eq_one fun k _ ↦ by
            rw [hIoc_meas θ t k, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (hall k))),
              ite_eq_left_iff.mpr (fun h ↦ absurd ((hk_all k).2 t ht) h)]
        have hsum_ge : (2 : ℝ) ^ d ≤ ∑ t : Fin K, (μpi t).real (slice θ t) := by
          calc
            (2 : ℝ) ^ d = (B.card : ℝ) := by rw [hB_card]; push_cast; ring
            _ = ∑ t ∈ B, (μpi t).real (slice θ t) := by
                  rw [Finset.sum_congr rfl (fun t ht ↦ hsub_t t ht),
                    Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑ t : Fin K, (μpi t).real (slice θ t) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                    (fun _ _ _ ↦ measureReal_nonneg)
        have hpow_le : (2 : ℝ) ^ (-(L : ℤ)) ≤ (K : ℝ)⁻¹ * (2 : ℝ) ^ d := by
          rw [hK_eq, show (2 : ℝ) ^ d = (2 : ℝ) ^ (d : ℤ) from by simp, ← zpow_neg,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ one_le_two (by dsimp only [d]; omega)
        exact hpow_le.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  · rw [integral_clusterPointMeasure_indicator_abs_sub hab (hE_meas θ) zStar j,
      clusterPointMeasure_real_eq hab (hE_meas θ),
      show ((2 : ℝ) ^ ((r : ℤ) - 1) * ω) = (K : ℝ) * ω / 2 from hCw_eq.symm,
      mul_assoc ((K : ℝ)⁻¹), mul_assoc ((K : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfactor : ∀ t : Fin K,
        ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) =
          (∏ k ∈ Finset.univ.erase j, (μt t).real (Set.Ioc (ℓ θ k) (u θ k))) *
            ∫ y, (if y ∈ Set.Ioc (ℓ θ j) (u θ j) then |y - zStar.2 j| else 0) ∂(μt t) :=
      fun t ↦ integral_pi_uniformMeasure_dyadicCell_factor (a t) (b t) a₀ ((K : ℝ) * ω) (hab t)
        (splitCount θ) zStar.2 j
    have hzero_of_coord : ∀ t : Fin K, ∀ k₀ : Fin p,
        (μt t).real (Set.Ioc (ℓ θ k₀) (u θ k₀)) = 0 →
        ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) = 0 :=
      fun t k₀ h0 ↦ by
        rw [hfactor t]
        by_cases hkj : k₀ = j
        · subst hkj; rw [integral_ite_Ioc_abs_sub_eq_zero_of_real_zero (hab t) h0, mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩) h0, zero_mul]
    by_cases hex : ∃ k₀ : Fin p, r ≤ splitCount θ k₀
    · rcases hex with ⟨k₀, hk₀⟩
      have hterm_zero : ∀ t : Fin K, t ≠ zStar.1 →
          ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) = 0 :=
        fun t hne ↦ hzero_of_coord t k₀ (by
          rw [hIoc_meas θ t k₀, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne)])
      rw [Finset.sum_eq_single zStar.1 (fun t _ hne ↦ hterm_zero t hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsum_ge : (μpi zStar.1).real (slice θ zStar.1) ≤ ∑ t : Fin K, (μpi t).real (slice θ t) :=
        Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ zStar.1)
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.univ.erase j, (μt zStar.1).real (Set.Ioc (ℓ θ k) (u θ k)) :=
        Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
      have hj_le :
          ∫ y, (if y ∈ Set.Ioc (ℓ θ j) (u θ j) then |y - zStar.2 j| else 0) ∂(μt zStar.1) ≤
            (μt zStar.1).real (Set.Ioc (ℓ θ j) (u θ j)) *
              (((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
        by_cases hrj : r ≤ splitCount θ j
        · have hcases := (contiguous_dyadic_interval_cases (k := splitCount θ j) hω zStar.1.isLt
            (hzStar j)).1 hrj
          have hsub_j : Set.Ioc (ℓ θ j) (u θ j) ⊆ Set.Ioc (a zStar.1) (a zStar.1 + ω) := by
            simpa only [a, b, show a₀ + ((zStar.1 : ℝ) + 1) * ω =
              (a₀ + (zStar.1 : ℝ) * ω) + ω by ring] using hcases.1
          have hlt_j : ℓ θ j < u θ j := dyadicLeftEndpoint_lt_right hK_pos _ _
          have hIcc_j : zStar.2 j ∈ Set.Icc (ℓ θ j) (u θ j) :=
            mem_Icc_dyadicEndpoints_of_mem_Icc hK_pos (splitCount θ j) (hzStar_big j)
          have hint_j := integral_ite_mem_Ioc_abs_sub_le hω hlt_j hsub_j hIcc_j
          have hb_eq : b zStar.1 = a zStar.1 + ω := by dsimp only [a, b]; ring
          have hdiff_j : u θ j - ℓ θ j = ((K : ℝ) * ω) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) :=
            dyadicRightEndpoint_sub_left _ _ _ _
          dsimp only [μt]; rw [hb_eq]
          refine hint_j.trans_eq ?_
          rw [show (TauCeti.Probability.uniformMeasure (a zStar.1) (a zStar.1 + ω)).real
              (Set.Ioc (ℓ θ j) (u θ j)) = (2 : ℝ) ^ ((r : ℤ) - (splitCount θ j : ℤ)) from
            hb_eq ▸ hcases.2.1, hdiff_j, hK_eq, sub_eq_add_neg, zpow_add₀ (by norm_num)]
          field_simp [hω.ne']
        · have hmeas1 : (μt zStar.1).real (Set.Ioc (ℓ θ j) (u θ j)) = 1 := by
            rw [hIoc_meas θ zStar.1 j, ite_eq_right_iff.mpr (fun h ↦ absurd h hrj),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [hmeas1, one_mul]
          have hle_half := integral_abs_sub_uniformMeasure_le (hab zStar.1)
            (Set.Ioo_subset_Icc_self (hzStar j))
          rw [show b zStar.1 - a zStar.1 = ω from by dsimp only [a, b]; ring] at hle_half
          have hpow1 : (1 : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
            rw [hK_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            exact one_le_zpow₀ one_le_two (by omega)
          calc
            ∫ y, (if y ∈ Set.Ioc (ℓ θ j) (u θ j) then |y - zStar.2 j| else 0) ∂(μt zStar.1)
                ≤ ∫ y, |y - zStar.2 j| ∂(μt zStar.1) :=
                  integral_ite_Ioc_abs_sub_le_full (hab zStar.1).le
            _ ≤ ω / 2 := hle_half
            _ ≤ (K : ℝ) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) * (ω / 2) := by nlinarith [hpow1]
            _ = ((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by ring
      have hz_bound : ∫ x, Set.indicator (slice θ zStar.1) (fun x ↦ |x j - zStar.2 j|) x
            ∂(μpi zStar.1) ≤ (μpi zStar.1).real (slice θ zStar.1) *
              (((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
        rw [hfactor zStar.1, hpi_real θ zStar.1,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact (mul_le_mul_of_nonneg_left hj_le hprod_nn).trans_eq (by ring)
      have hmul_pos : (0 : ℝ) ≤ ((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
        positivity
      exact (hz_bound.trans (mul_le_mul_of_nonneg_right hsum_ge hmul_pos)).trans_eq
        (by dsimp only [μpi, slice]; ring)
    · push Not at hex
      have hall : ∀ k : Fin p, splitCount θ k < r := hex
      have hp_pos : 0 < p := Fin.pos j
      rcases contiguousSpan_subblock hp_pos θ zStar.1 hall with
        ⟨⟨kM, hkM⟩, hMr, _, hK_mul, hq_lt, hB_card, hk_all⟩
      let M := Finset.univ.sup' ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩ (splitCount θ)
      let d := r - M
      let q := zStar.1.1 / 2 ^ d
      let B : Finset (Fin K) := Finset.univ.filter fun t : Fin K ↦ t.1 / 2 ^ d = q
      have hsub_t : ∀ t ∈ B, ∀ k : Fin p, (μt t).real (Set.Ioc (ℓ θ k) (u θ k)) = 1 :=
        fun t ht k ↦ by
          rw [hIoc_meas θ t k, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (hall k))),
            ite_eq_left_iff.mpr (fun h ↦ absurd ((hk_all k).2 t ht) h)]
      have hterm_out : ∀ t : Fin K, t ∉ B →
          ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) = 0 :=
        fun t htB ↦ hzero_of_coord t kM (by
          rw [hIoc_meas θ t kM, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt (hall kM))),
            hkM]
          have hne : t.1 / 2 ^ d ≠ q := fun h ↦ htB (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      have hsum_B :
          (∑ t : Fin K, ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t)) =
          ∑ t ∈ B, ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) :=
        (Finset.sum_subset (Finset.subset_univ B) fun t _ ht ↦ hterm_out t ht).symm
      have hB_le :
          (∑ t ∈ B, ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t)) ≤
          ∑ t ∈ B, ∫ y, |y - zStar.2 j| ∂(μt t) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [hfactor t, Finset.prod_eq_one (fun k _ ↦ hsub_t t ht k), one_mul]
        exact integral_ite_Ioc_abs_sub_le_full (hab t).le
      have hB_bij :
          (∑ t ∈ B, ∫ y, |y - zStar.2 j| ∂(μt t)) =
          ∑ t ∈ Finset.filter (fun t : ℕ ↦ t / 2 ^ d = q) (Finset.range ((q + 1) * 2 ^ d)),
            ∫ y, |y - zStar.2 j|
              ∂TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) := by
        refine Finset.sum_bij (fun (t : Fin K) _ ↦ t.1) (fun t ht ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ?_) (fun t _ ↦ rfl)
        · have htq : t.1 / 2 ^ d = q := (Finset.mem_filter.mp ht).2
          have hlt : t.1 < (q + 1) * 2 ^ d := by
            rw [← htq]; exact nat_lt_div_succ_mul t.1 (2 ^ d) (by positivity)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, htq⟩
        · have htr := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have htK : t < K := htr.trans_le (by
            calc (q + 1) * 2 ^ d ≤ 2 ^ M * 2 ^ d := Nat.mul_le_mul_right _ hq_lt
              _ = K := hK_mul.symm)
          exact ⟨⟨t, htK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩,
            rfl⟩
      have hxIcc_q : zStar.2 j ∈
          Set.Icc (a₀ + (q * 2 ^ d : ℕ) * ω) (a₀ + ((q + 1) * 2 ^ d : ℕ) * ω) := by
        have h1R : ((q * 2 ^ d : ℕ) : ℝ) ≤ (zStar.1.1 : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self zStar.1.1 (2 ^ d)
        have h2R : (zStar.1.1 : ℝ) + 1 ≤ (((q + 1) * 2 ^ d : ℕ) : ℝ) := by
          exact_mod_cast nat_lt_div_succ_mul zStar.1.1 (2 ^ d) (by positivity)
        have hxj := hzStar j
        exact ⟨by dsimp only [a] at hxj; nlinarith [hxj.1],
          by dsimp only [b] at hxj; nlinarith [hxj.2]⟩
      have hcontig := sum_uniformMeasure_contiguous_abs_sub_le a₀ ω (zStar.2 j) hω q (2 ^ d)
        (by positivity) hxIcc_q
      have hjM : splitCount θ j ≤ M := (hk_all j).1
      have hwidth_le : ((2 ^ d : ℕ) : ℝ) * ω / 2 ≤
          ((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
        have hpow_le : ((2 ^ d : ℕ) : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
          rw [hK_eq, show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ (d : ℤ) from by simp,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ one_le_two (by dsimp only [d]; omega)
        nlinarith [hpow_le]
      have hsum_meas_ge : ((2 ^ d : ℕ) : ℝ) ≤ ∑ t : Fin K, (μpi t).real (slice θ t) := by
        calc
          ((2 ^ d : ℕ) : ℝ) = (B.card : ℝ) := by rw [hB_card]
          _ = ∑ t ∈ B, (μpi t).real (slice θ t) := by
                have h1 : ∀ t ∈ B, (μpi t).real (slice θ t) = 1 := fun t ht ↦ by
                  rw [hpi_real θ t]; exact Finset.prod_eq_one fun k _ ↦ hsub_t t ht k
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ t : Fin K, (μpi t).real (slice θ t) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                  (fun _ _ _ ↦ measureReal_nonneg)
      calc
        ∑ t : Fin K, ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t)
            = ∑ t ∈ B, ∫ x, Set.indicator (slice θ t) (fun x ↦ |x j - zStar.2 j|) x ∂(μpi t) :=
              hsum_B
        _ ≤ ∑ t ∈ B, ∫ y, |y - zStar.2 j| ∂(μt t) := hB_le
        _ = ∑ t ∈ Finset.filter (fun t : ℕ ↦ t / 2 ^ d = q) (Finset.range ((q + 1) * 2 ^ d)),
              ∫ y, |y - zStar.2 j|
                ∂TauCeti.Probability.uniformMeasure
                  (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω) := hB_bij
        _ ≤ ((2 ^ d : ℕ) : ℝ) * ((((2 ^ d : ℕ) : ℝ) * ω) / 2) := hcontig
        _ ≤ ((2 ^ d : ℕ) : ℝ) * (((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) :=
              mul_le_mul_of_nonneg_left (by simpa only [mul_div_assoc] using hwidth_le)
                (Nat.cast_nonneg _)
        _ ≤ (∑ t : Fin K, (μpi t).real (slice θ t)) *
              (((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) :=
              mul_le_mul_of_nonneg_right hsum_meas_ge (by positivity)
        _ = (∑ t : Fin K, (μpi t).real (slice θ t)) *
              ((K : ℝ) * ω / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
              dsimp only [μpi, slice]; ring
  · have hle := dyadicCell_abs_sub_le (fun _ ↦ hK_pos) (splitCount θ) hzStar_big hz j
    have h2 : (K : ℝ) * ω * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) =
        2 * ((2 : ℝ) ^ ((r : ℤ) - 1) * ω) * (2 : ℝ) ^ (-(splitCount θ j : ℤ)) := by
      rw [← hCw_eq]; ring
    exact hle.trans_eq h2

end CellBounds

/-! ### Section 2: Asymptotic Error Vanishing and Unified Wrappers -/

section Asymptotics

/-- Under `k_n * log k_n / n → 0` and `pmin n ≥ c_p * 2^(-treeDepth (k_n n))`, choosing
`δ n = √R(n) + (n + 1)⁻¹` drives the full-bias error factor `err_full n (δ n)` to `0`. -/
theorem tendsto_full_err_zero {k_n p_n pmin : ℕ → ℝ} {c_p Cw M_base : ℝ}
    (hc : 0 < c_p) (_hCw : 0 < Cw)
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n) (hp_le : ∀ n, p_n n ≤ 1)
    (hpmin : ∀ n, c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ pmin n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0)) :
    let R : ℕ → ℝ := fun n ↦
      Real.exp (-(n : ℝ) * pmin n) / k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
    let δ : ℕ → ℝ := fun n ↦ √(R n) + ((n : ℝ) + 1)⁻¹
    (∀ n, 0 < δ n) ∧
    Tendsto (fun n : ℕ ↦
        δ n + (1 + δ n) * (11 / (((n : ℝ) + 1) * pmin n)) +
          (1 + (δ n)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R n)
      atTop (nhds 0) := by
  intro R δ
  have hR_nn : ∀ n, 0 ≤ R n := fun n ↦
    div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    have h1 : 0 ≤ √(R n) := Real.sqrt_nonneg _
    have h2 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact add_pos_of_nonneg_of_pos h1 h2
  refine ⟨hδ_pos, ?_⟩
  have hR_lim : Tendsto R atTop (nhds 0) :=
    tendsto_empty_bias_ratio_zero hc hk hp_pos hp_le hpmin hlim
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ √(R n)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hR_lim.sqrt
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_lim : Tendsto δ atTop (nhds 0) := by
    simpa only [add_zero] using hsqrt_lim.add hinv_lim
  have hk_div : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hupp : Tendsto (fun n : ℕ ↦
        (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)| + 2 / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.log 2)⁻¹ * |k_n n * Real.log (k_n n) / (n : ℝ)|)
          atTop (nhds 0) := by simpa using hlim.abs.const_mul (Real.log 2)⁻¹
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
        calc
          k_n n * Real.log 2 ≤ k_n n * Real.log (k_n n) := mul_le_mul_of_nonneg_left hl hk_pos.le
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
  have hcell_lim : Tendsto (fun n : ℕ ↦ 11 / (((n : ℝ) + 1) * pmin n)) atTop (nhds 0) :=
    tendsto_cell_err_zero hc hk hpmin hk_div
  have hterm2_lim :
      Tendsto (fun n : ℕ ↦ (1 + δ n) * (11 / (((n : ℝ) + 1) * pmin n))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + δ n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hδ_lim
    simpa only [one_mul] using h1.mul hcell_lim
  have hratio_lim : Tendsto (fun n : ℕ ↦ (1 + (δ n)⁻¹) * R n) atTop (nhds 0) := by
    have hupp : Tendsto (fun n : ℕ ↦ R n + √(R n)) atTop (nhds 0) := by
      simpa only [add_zero] using hR_lim.add hsqrt_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
      (Eventually.of_forall fun n ↦ mul_nonneg (by linarith [hδ_pos n, inv_pos.mpr (hδ_pos n)])
        (hR_nn n))
      (Eventually.of_forall fun n ↦ ?_)
    have hdiv_le : (δ n)⁻¹ * R n ≤ √(R n) := by
      by_cases hR0 : R n = 0
      · simp [hR0]
      · have hR_pos : 0 < R n := lt_of_le_of_ne (hR_nn n) (Ne.symm hR0)
        have hsqrt_pos : 0 < √(R n) := Real.sqrt_pos.mpr hR_pos
        have hle_d : √(R n) ≤ δ n := by linarith [(show 0 < ((n : ℝ) + 1)⁻¹ by positivity)]
        rw [inv_mul_eq_div, div_le_iff₀ (hδ_pos n)]
        calc
          R n = √(R n) * √(R n) := (Real.mul_self_sqrt (hR_nn n)).symm
          _ ≤ √(R n) * δ n := mul_le_mul_of_nonneg_left hle_d hsqrt_pos.le
    calc
      (1 + (δ n)⁻¹) * R n = R n + (δ n)⁻¹ * R n := by ring
      _ ≤ R n + √(R n) := by linarith [hdiv_le]
  have hterm3_lim : Tendsto (fun n : ℕ ↦ (1 + (δ n)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R n)
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (1 + (δ n)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R n) =
        fun n ↦ (M_base ^ 2 / Cw ^ 2) * ((1 + (δ n)⁻¹) * R n) := by
      ext n; ring
    rw [heq]
    simpa only [mul_zero] using hratio_lim.const_mul (M_base ^ 2 / Cw ^ 2)
  simpa only [add_zero] using (hδ_lim.add hterm2_lim).add hterm3_lim

private lemma rfNonemptySquaredBias_empty_S {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfNonemptySquaredBias K n p L a b prob ∅ W = 0 := by
  simp [rfNonemptySquaredBias_def, linearRegFun_def]

private lemma rfSquaredBias_empty_S {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfSquaredBias K n p L a b prob ∅ W = 0 := by
  simp [rfSquaredBias_def, rfForestPrediction_def, linearRegFun_def]

/-- Asymptotic leading + diagonal non-empty-cell bound from cell-level estimates under
`k_n / n → 0`. -/
theorem rfNonempty_asymptotic_of_cell {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {k_n p_n pmin : ℕ → ℝ} {c_p Cw : ℝ}
    (hc : 0 < c_p) (hCw : 0 ≤ Cw) (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hpmin : ∀ n, c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ pmin n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ))
    (W : ∀ n, (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin (treeDepth (k_n n)) → Fin p) → Fin n → ℝ)
    (E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ n θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W n q.1 q.2 θ i)
    (hW_bdd : ∀ n θ zStar D i, 0 ≤ W n zStar D θ i ∧ W n zStar D θ i ≤ 1)
    (hcell : ∀ n, ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W n zStar D θ i = rfIndicatorCellWeight (E n θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E n θ zStar z}) ∧
      (∀ θ, pmin n ≤ (clusterPointMeasure K p a b).real {z | E n θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E n θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E n θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E n θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias K n p (treeDepth (k_n n)) a b (prob n) S (W n) ≤
          (S.card : ℝ) * Cw ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  by_cases hS : S = ∅
  · subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun n _ ↦ ?_⟩
    rw [rfNonemptySquaredBias_empty_S]
    simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
    have hp_le_one : ∀ n, p_n n ≤ 1 := fun n ↦ (hp_le n j₀ hj₀).trans (prob n j₀).2.2
    have hpmin_pos : ∀ n, 0 < pmin n := fun n ↦
      lt_of_lt_of_le (by positivity) (hpmin n)
    let ε : ℕ → ℝ := fun n ↦ 11 / (((n : ℝ) + 1) * pmin n)
    refine ⟨ε, tendsto_cell_err_zero hc hk hpmin hlim, fun n ↦ by
      dsimp only [ε]; have := hpmin_pos n; positivity, fun n hn ↦ ?_⟩
    exact rfNonemptySquaredBias_le_of_cell_bounds hab hn (hk n) (hp_pos n) (hp_le_one n) rfl
      (prob n) (hprob n) S (hp_le n) (W n) (E n) (hW_meas n) (hW_bdd n)
      (hpmin_pos n) hCw (hcell n)

/-- Asymptotic full squared bias bound from cell-level estimates under
`k_n * Real.log k_n / n → 0`. -/
theorem rfSquaredBias_asymptotic_of_cell {K p : ℕ} [NeZero K] {a b : Fin K → ℝ}
    (hab : ∀ t : Fin K, a t < b t) {k_n p_n pmin : ℕ → ℝ} {c_p Cw : ℝ}
    (hc : 0 < c_p) (hCw : 0 < Cw) (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hpmin : ∀ n, c_p * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ)) ≤ pmin n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ))
    (W : ∀ n, (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin (treeDepth (k_n n)) → Fin p) → Fin n → ℝ)
    (E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop)
    (hW_meas : ∀ n θ i,
      Measurable fun q : (Fin K × (Fin p → ℝ)) × (Fin n → Fin K × (Fin p → ℝ)) ↦
        W n q.1 q.2 θ i)
    (hW_bdd : ∀ n θ zStar D i, 0 ≤ W n zStar D θ i ∧ W n zStar D θ i ≤ 1)
    (hcell : ∀ n, ∀ zStar : Fin K × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (a zStar.1) (b zStar.1)) →
      (∀ θ D i, W n zStar D θ i = rfIndicatorCellWeight (E n θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E n θ zStar z}) ∧
      (∀ θ, pmin n ≤ (clusterPointMeasure K p a b).real {z | E n θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E n θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure K p a b) ≤
          (clusterPointMeasure K p a b).real {z | E n θ zStar z} * Cw *
            (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E n θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * Cw * (2 : ℝ) ^ (-(splitCount θ j : ℤ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias K n p (treeDepth (k_n n)) a b (prob n) S (W n) ≤
          (S.card : ℝ) * Cw ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  by_cases hS : S = ∅
  · subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun n _ ↦ by
      simp [rfSquaredBias_empty_S]⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
    have hp_le_one : ∀ n, p_n n ≤ 1 := fun n ↦ (hp_le n j₀ hj₀).trans (prob n j₀).2.2
    have hpmin_pos : ∀ n, 0 < pmin n := fun n ↦ lt_of_lt_of_le (by positivity) (hpmin n)
    let M_base : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : Fin K ↦ max |a t| |b t|
    let R : ℕ → ℝ := fun n ↦
      Real.exp (-(n : ℝ) * pmin n) / k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
    let δ : ℕ → ℝ := fun n ↦ √(R n) + ((n : ℝ) + 1)⁻¹
    let ε : ℕ → ℝ := fun n ↦ δ n + (1 + δ n) * (11 / (((n : ℝ) + 1) * pmin n)) +
      (1 + (δ n)⁻¹) * (M_base ^ 2 / Cw ^ 2) * R n
    have hfull := tendsto_full_err_zero (M_base := M_base) hc hCw hk hp_pos hp_le_one hpmin hlim
    refine ⟨ε, hfull.2, fun n ↦ ?_, fun n hn ↦ rfSquaredBias_le_of_cell_bounds hab hn (hk n)
        (hp_pos n) (hp_le_one n) rfl (prob n) (hprob n) S (hp_le n) (W n) (E n) (hW_meas n)
        (hW_bdd n) (hpmin_pos n) hCw (hfull.1 n) (hcell n)⟩
    have hδn := hfull.1 n
    have hpn := hpmin_pos n
    have hRn : 0 ≤ R n :=
      div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
    dsimp only [ε]; positivity

end Asymptotics

end Papers.arxiv_2106_02589
