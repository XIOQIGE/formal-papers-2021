module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2103_03606.Robustness

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# General Two-Sample Minibatch Kernel and Plan Concentration (`arXiv:2103.03606v1`)

This module develops the general two-sample minibatch kernel concentration, conull
support-restriction transfer, and lifted minibatch transport-plan marginal concentration API
underlying Section 4.2 and Appendix B.2.1 of Fatras, Séjourné, Courty, and Flamary,
*Unbalanced minibatch Optimal Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`),
under standard Lean axioms:

1. **Sub-Gaussian confidence tails & minibatch draw laws**:
   `one_sub_le_measureReal_abs_le_sqrt_two_mul_log`, `minibatchIndexPairLaw`, `minibatchDrawLaw`.
2. **Globally bounded two-sample kernel concentration** (Custom Lemmas 5–6, Custom Theorem 1.1):
   `hasSubgaussianMGF_completeMinibatchKernel_sub_expected`,
   `completeMinibatchKernel_concentration_bound`,
   `incompleteMinibatchKernel_sub_complete_concentration_bound`,
   `incompleteMinibatchKernel_sub_expected_concentration_bound`.
3. **Conull support-restriction transfer via clamping**:
   `minibatchTupleSupport`, `completeMinibatchKernel_concentration_of_ae_mem`,
   `incompleteMinibatchKernel_sub_complete_of_ae_mem`,
   `incompleteMinibatchKernel_sub_expected_of_ae_mem`.
4. **Conditional & joint minibatch plan marginal concentration** (Custom Theorem 1.2):
   `incompleteMinibatchPlan_marginal_concentration_bound`,
   `incompleteMinibatchPlan_marginal_joint_concentration_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Sub-Gaussian Confidence Tail, Minibatch Draw Laws, and Disjoint-Block Permutations -/

private lemma integral_comp_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β} {μ : Measure α} {ν : Measure β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν :=
  (integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)).symm.trans (by rw [hf.map_eq])

private lemma hasSubgaussianMGF_prod_of_cond {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Z : Ω₁ × Ω₂ → ℝ} {c : ℝ≥0} {B : ℝ}
    (hZ_meas : Measurable Z) (hZ_bd : ∀ q, |Z q| ≤ B)
    (hcond : ∀ ω₁, HasSubgaussianMGF (fun ω₂ ↦ Z (ω₁, ω₂)) c μ₂) :
    HasSubgaussianMGF Z c (μ₁.prod μ₂) := by
  have h_int : ∀ t : ℝ, Integrable (fun q ↦ Real.exp (t * Z q)) (μ₁.prod μ₂) :=
    fun t ↦ integrable_exp_mul_of_mem_Icc (a := -B) (b := B) hZ_meas.aemeasurable
      (ae_of_all _ fun q ↦ abs_le.mp (hZ_bd q))
  refine ⟨h_int, fun t ↦ ?_⟩
  rw [mgf, integral_prod _ (h_int t)]
  calc ∫ ω₁, ∫ ω₂, Real.exp (t * Z (ω₁, ω₂)) ∂μ₂ ∂μ₁
      ≤ ∫ _ : Ω₁, Real.exp ((c : ℝ) * t ^ 2 / 2) ∂μ₁ :=
        integral_mono (h_int t).integral_prod_left (integrable_const _) fun ω₁ ↦ (hcond ω₁).mgf_le t
    _ = Real.exp ((c : ℝ) * t ^ 2 / 2) := by simp

private lemma inv_card_mul_sum_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {B : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 B) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x ∈ Set.Icc 0 B := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun x _ ↦ (hf x).1), ?_⟩
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ (hf x).2) (inv_nonneg.mpr hpos.le)
    _ = B := by simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']

/-- General two-sided confidence-level tail bound for any `HasSubgaussianMGF` random variable $Z$
on a probability space $(\Omega, \mu)$ (valid for all $c \ge 0$ and $0 < \delta \le 2$):
$1 - \delta \le \mu^{\mathrm{real}}\{\omega \mid |Z(\omega)| \le \sqrt{2 c \log(2 / \delta)}\}$. -/
theorem one_sub_le_measureReal_abs_le_sqrt_two_mul_log
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {c : ℝ≥0} (hZ : HasSubgaussianMGF Z c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ μ.real {ω | |Z ω| ≤ Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ))} := by
  let τ : ℝ := Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ))
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hbad_le : μ.real {ω | τ < |Z ω|} ≤ δ := by
    rcases eq_zero_or_pos c with rfl | hc
    · have hnull : μ {ω | τ < |Z ω|} = 0 :=
        measure_mono_null (fun _ hω ↦ hτ0.trans_lt hω) hZ.measure_abs_pos_eq_zero_of_zero
      simp [Measure.real, hnull, hδ0.le]
    · have hc' : (0 : ℝ) < c := mod_cast hc
      have hrad : 0 ≤ 2 * (c : ℝ) * Real.log (2 / δ) :=
        mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ0).mpr hδ2))
      calc μ.real {ω | τ < |Z ω|}
          ≤ μ.real {ω | τ ≤ |Z ω|} :=
            measureReal_mono (fun _ (hω : τ < |Z _|) ↦ hω.le) (measure_ne_top μ _)
        _ ≤ 2 * Real.exp (-τ ^ 2 / (2 * c)) := hZ.measure_abs_ge_le hc hτ0
        _ = 2 * Real.exp (-Real.log (2 / δ)) := by
            congr 2; dsimp only [τ]; rw [Real.sq_sqrt hrad]; field_simp [hc'.ne']
        _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0)]; field_simp [hδ0.ne']
  have hnull_meas : NullMeasurableSet {ω | |Z ω| ≤ τ} μ :=
    hZ.aemeasurable.norm.nullMeasurable measurableSet_Iic
  have hcompl : {ω | |Z ω| ≤ τ}ᶜ = {ω | τ < |Z ω|} := by ext ω; simp [not_le]
  have hprob := measureReal_add_measureReal_compl₀ hnull_meas
  rw [hcompl, probReal_univ] at hprob
  change 1 - δ ≤ μ.real {ω | |Z ω| ≤ τ}; linarith

private lemma sqrt_two_mul_proxy_div_four_mul {M : ℝ} (hM : 0 ≤ M) (q : ℕ) (δ : ℝ) :
    Real.sqrt (2 * (((Real.toNNReal M ^ 2) / (4 * (q : ℝ≥0)) : ℝ≥0) : ℝ) * Real.log (2 / δ)) =
      M * Real.sqrt (Real.log (2 / δ) / (2 * (q : ℕ))) := by
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
    Real.coe_toNNReal M hM, show 2 * (M ^ 2 / (4 * (q : ℝ))) * Real.log (2 / δ) =
      M ^ 2 * (Real.log (2 / δ) / (2 * (q : ℝ))) by ring,
    Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

private lemma sqrt_two_mul_proxy_div_k {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (δ : ℝ) :
    Real.sqrt (2 * (((Real.toNNReal M ^ 2) / (k : ℝ≥0) : ℝ≥0) : ℝ) * Real.log (2 / δ)) =
      M * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)) := by
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_toNNReal M hM,
    show 2 * (M ^ 2 / (k : ℝ)) * Real.log (2 / δ) =
      M ^ 2 * (2 * Real.log (2 / δ) / (k : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

private lemma sqrt_two_mul_add_sqrt_proxy {M_comp M_inc : ℝ} (hMc : 0 ≤ M_comp) (hMi : 0 ≤ M_inc)
    (q k : ℕ) (δ : ℝ) :
    Real.sqrt (2 * (((((Real.toNNReal M_comp ^ 2) / (4 * (q : ℝ≥0))).sqrt +
      ((Real.toNNReal M_inc ^ 2) / (k : ℝ≥0)).sqrt) ^ 2 : ℝ≥0) : ℝ) * Real.log (2 / δ)) =
      M_comp * Real.sqrt (Real.log (2 / δ) / (2 * (q : ℕ))) +
        M_inc * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)) := by
  let c1 : ℝ≥0 := (Real.toNNReal M_comp ^ 2) / (4 * (q : ℝ≥0))
  let c2 : ℝ≥0 := (Real.toNNReal M_inc ^ 2) / (k : ℝ≥0)
  change Real.sqrt (2 * (((c1.sqrt + c2.sqrt) ^ 2 : ℝ≥0) : ℝ) * Real.log (2 / δ)) = _
  rw [show 2 * (((c1.sqrt + c2.sqrt) ^ 2 : ℝ≥0) : ℝ) * Real.log (2 / δ) =
      ((c1.sqrt : ℝ) + (c2.sqrt : ℝ)) ^ 2 * (2 * Real.log (2 / δ)) by push_cast; ring,
    Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (add_nonneg c1.sqrt.coe_nonneg c2.sqrt.coe_nonneg), add_mul]
  have hc1 : (c1.sqrt : ℝ) * Real.sqrt (2 * Real.log (2 / δ)) =
      M_comp * Real.sqrt (Real.log (2 / δ) / (2 * (q : ℕ))) := by
    rw [Real.coe_sqrt, ← Real.sqrt_mul c1.coe_nonneg, show (c1 : ℝ) * (2 * Real.log (2 / δ)) =
      2 * (c1 : ℝ) * Real.log (2 / δ) by ring]
    exact sqrt_two_mul_proxy_div_four_mul hMc q δ
  have hc2 : (c2.sqrt : ℝ) * Real.sqrt (2 * Real.log (2 / δ)) =
      M_inc * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)) := by
    rw [Real.coe_sqrt, ← Real.sqrt_mul c2.coe_nonneg, show (c2 : ℝ) * (2 * Real.log (2 / δ)) =
      2 * (c2 : ℝ) * Real.log (2 / δ) by ring]
    exact sqrt_two_mul_proxy_div_k hMi k δ
  rw [hc1, hc2]

private lemma integral_uniformOn_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) :
    (∫ x, f x ∂(uniformOn Set.univ : Measure Ω)) = (Fintype.card Ω : ℝ)⁻¹ • ∑ x : Ω, f x := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, uniformOn_univ, Measure.count_singleton, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, Finset.mul_sum]

/-- Uniform probability measure on minibatch index pairs $\Gamma$ (`minibatch.tex:49-50`). -/
noncomputable def minibatchIndexPairLaw (m n : ℕ) :
    Measure (MinibatchIndexPair m n) := uniformOn Set.univ

/-- Definitional unfolding of `minibatchIndexPairLaw`. -/
theorem minibatchIndexPairLaw_def (m n : ℕ) :
    minibatchIndexPairLaw m n = uniformOn Set.univ := by unfold minibatchIndexPairLaw; rfl

/-- Product probability law of $k$ i.i.d. uniform minibatch draws $D_k$ (`minibatch.tex:49-50`). -/
noncomputable def minibatchDrawLaw (m n k : ℕ) :
    Measure (Fin k → MinibatchIndexPair m n) :=
  Measure.pi fun _ : Fin k ↦ minibatchIndexPairLaw m n

/-- Definitional unfolding of `minibatchDrawLaw`. -/
theorem minibatchDrawLaw_def (m n k : ℕ) :
    minibatchDrawLaw m n k = Measure.pi fun _ : Fin k ↦ minibatchIndexPairLaw m n := by
  unfold minibatchDrawLaw; rfl

/-- `minibatchIndexPairLaw m n` is a probability measure when `Fin m ↪ Fin n` is nonempty. -/
instance isProbabilityMeasure_minibatchIndexPairLaw (m n : ℕ) [Nonempty (Fin m ↪ Fin n)] :
    IsProbabilityMeasure (minibatchIndexPairLaw m n) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- `minibatchDrawLaw m n k` is a probability measure when `Fin m ↪ Fin n` is nonempty. -/
instance isProbabilityMeasure_minibatchDrawLaw (m n k : ℕ) [Nonempty (Fin m ↪ Fin n)] :
    IsProbabilityMeasure (minibatchDrawLaw m n k) := by rw [minibatchDrawLaw_def]; infer_instance

private lemma integral_avg_minibatchDrawLaw {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    (f : MinibatchIndexPair m n → ℝ) :
    ∫ D, ((k : ℝ)⁻¹ * ∑ r : Fin k, f (D r)) ∂minibatchDrawLaw m n k =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, f ⟨I, J⟩ := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_int : Integrable f (minibatchIndexPairLaw m n) := Integrable.of_finite
  have hr_int : ∀ r : Fin k, Integrable (fun D : Fin k → _ ↦ f (D r)) (minibatchDrawLaw m n k) :=
    fun r ↦ by rw [minibatchDrawLaw_def]; exact (measurePreserving_eval _ r)
      |>.integrable_comp_of_integrable hf_int
  have hr_eval : ∀ r : Fin k, ∫ D : Fin k → _, f (D r) ∂minibatchDrawLaw m n k =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, f ⟨I, J⟩ := fun r ↦ by
    have hcomp : ∫ D : Fin k → _, f (D r) ∂minibatchDrawLaw m n k =
        ∫ IJ, f IJ ∂minibatchIndexPairLaw m n := by
      rw [minibatchDrawLaw_def]; exact integral_comp_of_measurePreserving
        (measurePreserving_eval (fun _ : Fin k ↦ minibatchIndexPairLaw m n) r) hf_int
    have hsum : ∑ IJ : MinibatchIndexPair m n, f IJ =
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, f ⟨I, J⟩ :=
      (Equiv.sum_comp (MinibatchIndexPair.equivProd m n)
        (fun q ↦ f ⟨q.1, q.2⟩)).trans (Fintype.sum_prod_type _)
    rw [hcomp, minibatchIndexPairLaw_def, integral_uniformOn_univ, smul_eq_mul,
      card_minibatchIndexPair m n, Nat.cast_pow, hsum]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hr_int r]
  simp_rw [hr_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hk_ne]

private def sigmaBlockEmbedding {m n : ℕ} : (_ : Fin (n / m)) × Fin m ↪ Fin n where
  toFun p := ⟨p.1.val * m + p.2.val, by
    calc p.1.val * m + p.2.val < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := (Nat.succ_mul p.1.val m).symm
      _ ≤ (n / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.1.isLt)
      _ ≤ n := Nat.div_mul_le_self n m⟩
  inj' p₁ p₂ h12 := by
    rcases p₁ with ⟨r₁, i₁⟩; rcases p₂ with ⟨r₂, i₂⟩
    have hval0 : r₁.val * m + i₁.val = r₂.val * m + i₂.val := congrArg Fin.val h12
    have hval : m * r₁.val + i₁.val = m * r₂.val + i₂.val := by linarith
    have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
    have hdiv : (m * r₁.val + i₁.val) / m = (m * r₂.val + i₂.val) / m := congrArg (· / m) hval
    rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₁.isLt,
      Nat.div_eq_of_lt i₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
    have hr : r₁ = r₂ := Fin.ext hdiv; subst hr
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval0)))

private def blockEmbedding {m n : ℕ} (r : Fin (n / m)) : Fin m ↪ Fin n where
  toFun i := sigmaBlockEmbedding ⟨r, i⟩
  inj' _ _ h12 := eq_of_heq (Sigma.ext_iff.mp (sigmaBlockEmbedding.injective h12)).2

private lemma perm_average_eq_orderedUStatistic {m n : ℕ} (hmn : m ≤ n) {α : Type*}
    (h : (Fin m → α) → ℝ) (x : Fin n → α) (e₀ : Fin m ↪ Fin n) :
    ((n.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ e₀) = orderedUStatistic h x := by
  classical
  let act : Equiv.Perm (Fin n) → (Fin m ↪ Fin n) := fun σ ↦ e₀.trans σ.toEmbedding
  let P : Fin n → Prop := fun j ↦ j ∉ Set.range e₀
  have hcard_compl : Fintype.card (Subtype P) = n - m := by
    dsimp only [P]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective e₀.injective,
      Fintype.card_fin]
  have hstab_card :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ i : Fin m, τ (e₀ i) = e₀ i).card =
        (n - m).factorial := by
    rw [← Fintype.card_coe, ← hcard_compl, ← Fintype.card_perm]
    refine Fintype.card_congr
      { toFun := fun τ ↦ τ.1.subtypePerm fun j ↦ by
          have hτ := (Finset.mem_filter.mp τ.2).2
          exact ⟨fun hj ⟨i, hi⟩ ↦ hj ⟨i, by rw [← hi, hτ i]⟩,
            fun hj ⟨i, hi⟩ ↦ hj ⟨i, τ.1.injective (by rw [hτ i, hi])⟩⟩
        invFun := fun γ ↦ ⟨Equiv.Perm.ofSubtype γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ Equiv.Perm.ofSubtype_apply_of_not_mem γ (by simp [P])⟩⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by
          by_cases hj : P j
          · exact Equiv.Perm.ofSubtype_apply_of_mem _ hj
          · dsimp only [P] at hj; push Not at hj; obtain ⟨i, rfl⟩ := hj
            exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [P])).trans
              ((Finset.mem_filter.mp hτ).2 i).symm)
        right_inv := fun γ ↦ by ext ⟨j, hj⟩; simp }
  have hfiber_eq : ∀ e : Fin m ↪ Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ act σ = e).card = (n - m).factorial := by
    intro e
    obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    rw [← hstab_card]
    refine Finset.card_bij (fun σ _ ↦ σ₀⁻¹ * σ) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have h1 : σ (e₀ i) = e i := DFunLike.congr_fun hσ.2 i
      rw [Equiv.Perm.mul_apply, h1, ← hσ₀ i]; exact σ₀.symm_apply_apply (e₀ i)
    · intro τ hτ; rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun i ↦ ?_⟩,
        by simp⟩
      change (σ₀ * τ) (e₀ i) = e i; rw [Equiv.Perm.mul_apply, hτ.2 i, hσ₀ i]
  have hsum_act : ∑ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ e₀) =
      ((n - m).factorial : ℝ) * ∑ e : Fin m ↪ Fin n, h (x ∘ e) := by
    simp_rw [show ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ ∘ e₀) = h (x ∘ act σ) from fun _ ↦ rfl]
    rw [← Finset.sum_fiberwise_of_maps_to (g := act) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc ∑ σ ∈ Finset.univ.filter (fun σ ↦ act σ = e), h (x ∘ act σ)
        = ∑ _ ∈ Finset.univ.filter (fun σ ↦ act σ = e), h (x ∘ e) :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      _ = ((n - m).factorial : ℝ) * h (x ∘ e) := by
          rw [Finset.sum_const, hfiber_eq e, nsmul_eq_mul]
  have hcard_emb : Fintype.card (Fin m ↪ Fin n) * (n - m).factorial = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_div hmn]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n m))
  have hsub_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hemb_ne : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) ≠ 0 := fun h0 ↦ hn_ne <| by
    have : ((Fintype.card (Fin m ↪ Fin n) * (n - m).factorial : ℕ) : ℝ) = 0 := by
      push_cast; rw [h0, zero_mul]
    rwa [hcard_emb] at this
  rw [orderedUStatistic_def, smul_eq_mul, hsum_act,
    ← (by exact_mod_cast hcard_emb :
      ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) * ((n - m).factorial : ℝ) = (n.factorial : ℝ))]
  field_simp [hemb_ne, hsub_ne]

private lemma convexOn_exp_mul (t : ℝ) : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (t * u)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show t * (a * x + b * y) = a • (t * x) + b • (t * y) by simp only [smul_eq_mul]; ring]
  exact convexOn_exp.2 trivial trivial ha hb hab

private lemma measurable_of_fintype_snd {Ω Γ : Type*} [MeasurableSpace Ω]
    [Finite Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {F : Ω → Γ → ℝ} (hF : ∀ γ : Γ, Measurable (fun ω ↦ F ω γ)) :
    Measurable (fun p : Ω × Γ ↦ F p.1 p.2) := by
  classical
  cases nonempty_fintype Γ
  rw [show (fun p : Ω × Γ ↦ F p.1 p.2) =
      fun p : Ω × Γ ↦ ∑ γ : Γ, if p.2 = γ then F p.1 γ else 0 by ext p; simp]
  exact Finset.measurable_fun_sum Finset.univ fun γ _ ↦
    Measurable.ite (measurable_snd (measurableSet_singleton γ))
      ((hF γ).comp measurable_fst) measurable_const

private lemma measurable_avg_draw {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {G : Ω → (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → ℝ}
    (hG : ∀ I J, Measurable (fun ω ↦ G ω I J)) :
    Measurable (fun q : Ω × (Fin k → MinibatchIndexPair m n) ↦
      (k : ℝ)⁻¹ * ∑ l : Fin k, G q.1 (q.2 l).fst (q.2 l).snd) :=
  measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun l _ ↦
    (measurable_of_fintype_snd
      (F := fun ω (IJ : MinibatchIndexPair m n) ↦ G ω IJ.fst IJ.snd)
      fun IJ ↦ hG IJ.fst IJ.snd).comp
      (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)))

private lemma measurable_extractMinibatch_pair {m n : ℕ}
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (I J : Fin m ↪ Fin n) :
    Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
      (extractMinibatch p.1 I, extractMinibatch p.2 J)) :=
  (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (I r)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (J r)).comp measurable_snd)

private lemma abs_completeMinibatchKernel_le {m n : ℕ} (hmn : m ≤ n) {α β : Type*}
    {K : (Fin m → α) → (Fin m → β) → ℝ} {X : Fin n → α} {Y : Fin n → β} {B : ℝ} (hB0 : 0 ≤ B)
    (hbd : ∀ I J : Fin m ↪ Fin n, |K (extractMinibatch X I) (extractMinibatch Y J)| ≤ B) :
    |completeMinibatchKernel K X Y| ≤ B := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hpos : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2 := by
    have : 0 < Fintype.card (Fin m ↪ Fin n) := Fintype.card_pos_iff.mpr hne; positivity
  have _ := hB0
  rw [completeMinibatchKernel_def, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        |∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          K (extractMinibatch X I) (extractMinibatch Y J)|
      ≤ ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
          ∑ _ : Fin m ↪ Fin n, ∑ _ : Fin m ↪ Fin n, B := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ hbd I J)
    _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne_sq := hpos.ne'; field_simp [hne_sq]

private lemma measurePreserving_blockExtract {m n : ℕ} {γ : Type*} [MeasurableSpace γ]
    (η : Measure γ) [IsProbabilityMeasure η] :
    MeasurePreserving
      (fun z : Fin n → γ ↦ fun r : Fin (n / m) ↦ extractMinibatch z (blockEmbedding r))
      (Measure.pi fun _ : Fin n ↦ η)
      (Measure.pi fun _ : Fin (n / m) ↦ Measure.pi fun _ : Fin m ↦ η) :=
  (TauCeti.measurePreserving_piCurry (fun _ : Fin (n / m) ↦ fun _ : Fin m ↦ η)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ η) sigmaBlockEmbedding)

private lemma measurePreserving_comp_perm {n : ℕ} {γ : Type*} [MeasurableSpace γ]
    (η : Measure γ) [IsProbabilityMeasure η] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → γ ↦ z ∘ σ)
      (Measure.pi fun _ : Fin n ↦ η) (Measure.pi fun _ : Fin n ↦ η) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ η) σ.symm
  rwa [← show (fun z : Fin n → γ ↦ z ∘ σ) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ γ) σ.symm : (Fin n → γ) → Fin n → γ) by
    ext z i; change z (σ i) = Equiv.piCongrLeft (fun _ : Fin n ↦ γ) σ.symm z i
    rw [Equiv.piCongrLeft_apply_eq_cast]; simp] at hmp

/-! ### 2. Globally Bounded Two-Sample Kernel Concentration -/

/-- Hoeffding disjoint-block sub-Gaussian MGF bound for a general two-sample complete minibatch
U-statistic (`appendix.tex:348-358`, Hoeffding 1963 Section 5.b) with variance proxy
$M_K^2 / (4 \lfloor n / m \rfloor)$ under $\mu^{\otimes n} \otimes \nu^{\otimes n}$. -/
theorem hasSubgaussianMGF_completeMinibatchKernel_sub_expected
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))
    (hosc : ∀ xm xm' ym ym', |K xm ym - K xm' ym'| ≤ M_K) :
    HasSubgaussianMGF
      (fun p : (Fin n → α) × (Fin n → β) ↦
        completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν)
      ((Real.toNNReal M_K ^ 2) / (4 * (n / m : ℕ)))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
  let q : ℕ := n / m; have hq_pos : 0 < q := Nat.div_pos hmn hm
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let μn := Measure.pi fun _ : Fin n ↦ μ; let νn := Measure.pi fun _ : Fin n ↦ ν
  let μm := Measure.pi fun _ : Fin m ↦ μ; let νm := Measure.pi fun _ : Fin m ↦ ν
  let Pn := μn.prod νn; let Pm := μm.prod νm; let Pq := Measure.pi fun _ : Fin q ↦ Pm
  let g : (Fin m → α) × (Fin m → β) → ℝ := fun p ↦ K p.1 p.2
  let A : (Fin q → (Fin m → α) × (Fin m → β)) → ℝ := fun w ↦ (q : ℝ)⁻¹ * ∑ r : Fin q, g (w r)
  have hA_meas : Measurable A := measurable_const.mul
    (Finset.measurable_fun_sum Finset.univ fun r _ ↦ hmeas.comp (measurable_pi_apply r))
  have hosc_g : ∀ p p' : (Fin m → α) × (Fin m → β), |g p - g p'| ≤ M_K :=
    fun p p' ↦ hosc p.1 p'.1 p.2 p'.2
  have hA_bd' : HasBoundedDifferences A (fun _ : Fin q ↦ M_K / (q : ℝ)) := by
    refine ((hasBoundedDifferences_sum_coord (fun _ ↦ hosc_g)).const_mul (q : ℝ)⁻¹).mono fun _ ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hq_pos)), inv_mul_eq_div]
  let p₀ : (Fin m → α) × (Fin m → β) :=
    (fun _ ↦ Classical.choice (nonempty_of_isProbabilityMeasure μ),
      fun _ ↦ Classical.choice (nonempty_of_isProbabilityMeasure ν))
  have hg_bound : ∀ p, |g p| ≤ M_K + |g p₀| := fun p ↦
    (by ring_nf : |g p| = |(g p - g p₀) + g p₀|).trans_le
      ((abs_add_le _ _).trans (by linarith [hosc_g p p₀]))
  have hg_int : Integrable g Pm := (integrable_const (M_K + |g p₀|)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hg_bound p)
  have hA_mean : ∫ w, A w ∂Pq = expectedMinibatchKernel K μ ν := by
    have hr_int : ∀ r : Fin q, Integrable (fun w : Fin q → _ ↦ g (w r)) Pq :=
      fun r ↦ (measurePreserving_eval (fun _ : Fin q ↦ Pm) r).integrable_comp_of_integrable hg_int
    have hr_eval : ∀ r : Fin q, ∫ w : Fin q → _, g (w r) ∂Pq = expectedMinibatchKernel K μ ν :=
      fun r ↦ (integral_comp_of_measurePreserving
        (measurePreserving_eval (fun _ : Fin q ↦ Pm) r) hg_int).trans
        (expectedMinibatchKernel_def K μ ν).symm
    dsimp only [A]; rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hr_int r]
    simp_rw [hr_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hq_ne _
  have hA_mgf : ∀ t : ℝ, ∫ w, Real.exp (t * (A w - expectedMinibatchKernel K μ ν)) ∂Pq ≤
      Real.exp ((((Real.toNNReal M_K ^ 2) / (4 * (q : ℝ≥0)) : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    intro t; rw [← hA_mean]
    refine (hA_bd'.integral_exp_mul_sub_integral_le (fun _ : Fin q ↦ Pm) hA_meas t).trans_eq ?_
    congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
      Real.coe_toNNReal M_K hMK]; field_simp [hq_ne]; ring
  let Φ : (Fin n → α) × (Fin n → β) → (Fin q → (Fin m → α) × (Fin m → β)) :=
    fun p r ↦ (extractMinibatch p.1 (blockEmbedding r), extractMinibatch p.2 (blockEmbedding r))
  have hmp_Φ : MeasurePreserving Φ Pn Pq :=
    ((MeasureTheory.measurePreserving_arrowProdEquivProdArrow (Fin m → α) (Fin m → β) (Fin q)
      (fun _ : Fin q ↦ μm) (fun _ : Fin q ↦ νm)).symm).comp
        ((measurePreserving_blockExtract μ).prod (measurePreserving_blockExtract ν))
  let PermPair := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
  let Φ_perm : PermPair → (Fin n → α) × (Fin n → β) → (Fin q → (Fin m → α) × (Fin m → β)) :=
    fun σ p ↦ Φ (p.1 ∘ σ.1, p.2 ∘ σ.2)
  have hmp_Φ_perm : ∀ σ : PermPair, MeasurePreserving (Φ_perm σ) Pn Pq := fun σ ↦
    hmp_Φ.comp ((measurePreserving_comp_perm μ σ.1).prod (measurePreserving_comp_perm ν σ.2))
  have hU_eq_avg : ∀ p : (Fin n → α) × (Fin n → β),
      completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν =
        ((Fintype.card PermPair : ℝ))⁻¹ *
          ∑ σ : PermPair, (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν) := by
    intro p
    have hcard_pair : (Fintype.card PermPair : ℝ) = (n.factorial : ℝ) ^ 2 := by
      dsimp only [PermPair]; rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_perm,
        Fintype.card_fin, sq]
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpair_ne : (Fintype.card PermPair : ℝ) ≠ 0 := by rw [hcard_pair]; exact pow_ne_zero 2 hn_ne
    have hblock_avg : ∀ r : Fin q,
        ((Fintype.card PermPair : ℝ))⁻¹ *
          ∑ σ : PermPair, g (Φ_perm σ p r) = completeMinibatchKernel K p.1 p.2 := by
      intro r
      rw [hcard_pair, Fintype.sum_prod_type, completeMinibatchKernel_eq_orderedUStatistic]
      have hinner : ∀ σ₁ : Equiv.Perm (Fin n),
          ∑ σ₂ : Equiv.Perm (Fin n), g (Φ_perm (σ₁, σ₂) p r) =
            (n.factorial : ℝ) * orderedUStatistic (fun ym : Fin m → β ↦
              K (extractMinibatch (p.1 ∘ σ₁) (blockEmbedding r)) ym) p.2 := fun σ₁ ↦ by
        have hp2 := perm_average_eq_orderedUStatistic hmn
          (fun ym : Fin m → β ↦ K (extractMinibatch (p.1 ∘ σ₁) (blockEmbedding r)) ym)
          p.2 (blockEmbedding r)
        simp_rw [show ∀ σ₂ : Equiv.Perm (Fin n), g (Φ_perm (σ₁, σ₂) p r) =
          K (extractMinibatch (p.1 ∘ σ₁) (blockEmbedding r))
            (p.2 ∘ σ₂ ∘ blockEmbedding r) from fun _ ↦ rfl]
        rw [← hp2]; field_simp [hn_ne]
      simp_rw [hinner, ← Finset.mul_sum]
      have houter := perm_average_eq_orderedUStatistic hmn
        (fun xm : Fin m → α ↦ orderedUStatistic (fun ym : Fin m → β ↦ K xm ym) p.2)
        p.1 (blockEmbedding r)
      simp_rw [show ∀ σ₁ : Equiv.Perm (Fin n),
        extractMinibatch (p.1 ∘ σ₁) (blockEmbedding r) = p.1 ∘ σ₁ ∘ blockEmbedding r from
        fun _ ↦ rfl]
      rw [← houter]; field_simp [hn_ne]
    have hsum_A : ((Fintype.card PermPair : ℝ))⁻¹ * ∑ σ : PermPair, A (Φ_perm σ p) =
        completeMinibatchKernel K p.1 p.2 := by
      dsimp only [A]; rw [← Finset.mul_sum, Finset.sum_comm]
      calc ((Fintype.card PermPair : ℝ))⁻¹ *
            ((q : ℝ)⁻¹ * ∑ r : Fin q, ∑ σ : PermPair, g (Φ_perm σ p r))
          = (q : ℝ)⁻¹ * ∑ r : Fin q,
              (((Fintype.card PermPair : ℝ))⁻¹ * ∑ σ : PermPair, g (Φ_perm σ p r)) := by
              rw [← mul_assoc, mul_comm ((Fintype.card PermPair : ℝ))⁻¹ (q : ℝ)⁻¹,
                mul_assoc, Finset.mul_sum]
        _ = (q : ℝ)⁻¹ * ∑ _ : Fin q, completeMinibatchKernel K p.1 p.2 := by simp_rw [hblock_avg]
        _ = completeMinibatchKernel K p.1 p.2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hq_ne]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, hsum_A, inv_mul_cancel_left₀ hpair_ne]
  have hU_meas : Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
      completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν) := by
    simp_rw [completeMinibatchKernel_def]
    exact (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun I _ ↦
      Finset.measurable_fun_sum Finset.univ fun J _ ↦
        hmeas.comp (measurable_extractMinibatch_pair I J))).sub measurable_const
  have hU_bound : ∀ p : (Fin n → α) × (Fin n → β),
      |completeMinibatchKernel K p.1 p.2| ≤ M_K + |g p₀| := fun p ↦
    abs_completeMinibatchKernel_le hmn (by positivity) fun I J ↦
      hg_bound (extractMinibatch p.1 I, extractMinibatch p.2 J)
  let K_U : ℝ := M_K + |g p₀| + |expectedMinibatchKernel K μ ν|
  have hLHS_int : ∀ t : ℝ, Integrable (fun p : (Fin n → α) × (Fin n → β) ↦
      Real.exp (t * (completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν))) Pn :=
    fun t ↦ integrable_exp_mul_of_mem_Icc (a := -K_U) (b := K_U) hU_meas.aemeasurable
      (ae_of_all _ fun p ↦ abs_le.mp ((abs_sub _ _).trans (by dsimp [K_U]; linarith [hU_bound p])))
  refine ⟨hLHS_int, fun t ↦ ?_⟩
  rw [mgf]
  have hcard_pair_pos : (0 : ℝ) < Fintype.card PermPair := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pair_ne : (Fintype.card PermPair : ℝ) ≠ 0 := hcard_pair_pos.ne'
  have hpointwise : ∀ p : (Fin n → α) × (Fin n → β),
      Real.exp (t * (completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν)) ≤
        ((Fintype.card PermPair : ℝ))⁻¹ *
          ∑ σ : PermPair, Real.exp (t * (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν)) := by
    intro p; rw [hU_eq_avg p]
    simpa only [smul_eq_mul, ← Finset.mul_sum] using (convexOn_exp_mul t).map_sum_le
      (t := Finset.univ) (w := fun _ : PermPair ↦ ((Fintype.card PermPair : ℝ))⁻¹)
      (p := fun σ : PermPair ↦ A (Φ_perm σ p) - expectedMinibatchKernel K μ ν)
      (fun _ _ ↦ (inv_pos.mpr hcard_pair_pos).le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pair_ne])
      (fun _ _ ↦ Set.mem_univ _)
  have hA_bound : ∀ w : Fin q → (Fin m → α) × (Fin m → β), |A w| ≤ M_K + |g p₀| := fun w ↦ by
    dsimp only [A]; rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hq_pos))]
    calc (q : ℝ)⁻¹ * |∑ r : Fin q, g (w r)|
        ≤ (q : ℝ)⁻¹ * ∑ _ : Fin q, (M_K + |g p₀|) := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hg_bound (w r))
      _ = M_K + |g p₀| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hq_ne]
  have hA_exp_int : Integrable (fun w ↦
      Real.exp (t * (A w - expectedMinibatchKernel K μ ν))) Pq :=
    integrable_exp_mul_of_mem_Icc (a := -K_U) (b := K_U) (hA_meas.sub_const _).aemeasurable
      (ae_of_all _ fun w ↦ abs_le.mp ((abs_sub _ _).trans (by dsimp [K_U]; linarith [hA_bound w])))
  have hσ_int : ∀ σ : PermPair, Integrable (fun p : (Fin n → α) × (Fin n → β) ↦
      Real.exp (t * (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν))) Pn :=
    fun σ ↦ (hmp_Φ_perm σ).integrable_comp_of_integrable hA_exp_int
  have hσ_le : ∀ σ : PermPair,
      ∫ p : (Fin n → α) × (Fin n → β),
        Real.exp (t * (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν)) ∂Pn ≤
      Real.exp ((((Real.toNNReal M_K ^ 2) / (4 * (q : ℝ≥0)) : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
    fun σ ↦ (integral_comp_of_measurePreserving (hmp_Φ_perm σ) hA_exp_int).trans_le (hA_mgf t)
  calc ∫ p, Real.exp (t * (completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν)) ∂Pn
      ≤ ∫ p, (((Fintype.card PermPair : ℝ))⁻¹ *
          ∑ σ : PermPair, Real.exp (t * (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν))) ∂Pn :=
        integral_mono (hLHS_int t)
          ((integrable_finsetSum Finset.univ fun σ _ ↦ hσ_int σ).const_mul _) hpointwise
    _ = ((Fintype.card PermPair : ℝ))⁻¹ * ∑ σ : PermPair,
          ∫ p, Real.exp (t * (A (Φ_perm σ p) - expectedMinibatchKernel K μ ν)) ∂Pn :=
        by rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hσ_int σ]
    _ ≤ ((Fintype.card PermPair : ℝ))⁻¹ * ∑ _ : PermPair,
          Real.exp ((((Real.toNNReal M_K ^ 2) / (4 * (q : ℝ≥0)) : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_le σ)
          (inv_pos.mpr hcard_pair_pos).le
    _ = Real.exp ((((Real.toNNReal M_K ^ 2) / (4 * (q : ℝ≥0)) : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pair_ne]

/-- **Custom Lemma 5 (General two-sample U-statistic concentration bound)**
(`\label{thm:U_to_mean}`, `appendix.tex:348-358`). -/
theorem completeMinibatchKernel_concentration_bound
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))
    (hosc : ∀ xm xm' ym ym', |K xm ym - K xm' ym'| ≤ M_K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {p : (Fin n → α) × (Fin n → β) |
        |completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν| ≤
          M_K * Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ)))} := by
  have hsub := hasSubgaussianMGF_completeMinibatchKernel_sub_expected hm hmn μ ν hMK hmeas hosc
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_four_mul hMK (n / m) δ] at htail

/-- Exact conditional unbiasedness of `incompleteMinibatchKernel` under `minibatchDrawLaw m n k`
for $k \ge 1$ and $m \le n$ (`appendix.tex:371-374`). -/
theorem integral_incompleteMinibatchKernel_minibatchDrawLaw {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} (K : (Fin m → α) → (Fin m → β) → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    ∫ D, incompleteMinibatchKernel K X Y D ∂minibatchDrawLaw m n k =
      completeMinibatchKernel K X Y := by
  simp_rw [incompleteMinibatchKernel_def, completeMinibatchKernel_def]
  exact integral_avg_minibatchDrawLaw hmn hk fun IJ ↦
    K (extractMinibatch X IJ.fst) (extractMinibatch Y IJ.snd)

/-- Bounded differences of $D \mapsto \widetilde{K}_k^m(X, Y; D)$ (`appendix.tex:374`). -/
theorem hasBoundedDifferences_incompleteMinibatchKernel {m n k : ℕ} (hk : 1 ≤ k)
    {α β : Type*} {K : (Fin m → α) → (Fin m → β) → ℝ} {X : Fin n → α} {Y : Fin n → β} {M_K : ℝ}
    (hbound : ∀ I J : Fin m ↪ Fin n, |K (extractMinibatch X I) (extractMinibatch Y J)| ≤ M_K) :
    HasBoundedDifferences (incompleteMinibatchKernel (k := k) K X Y)
      (fun _ : Fin k ↦ 2 * M_K / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [show incompleteMinibatchKernel (k := k) K X Y = fun D ↦
      (k : ℝ)⁻¹ * ∑ r : Fin k, K (extractMinibatch X (D r).fst) (extractMinibatch Y (D r).snd) from
    funext fun D ↦ incompleteMinibatchKernel_def K X Y D]
  refine ((hasBoundedDifferences_sum_coord
    (α := fun _ : Fin k ↦ MinibatchIndexPair m n)
    (g := fun _ IJ ↦ K (extractMinibatch X IJ.fst) (extractMinibatch Y IJ.snd))
    (c := fun _ : Fin k ↦ 2 * M_K)
    (fun _ IJ IJ' ↦ (abs_sub _ _).trans
      (by linarith [hbound IJ.fst IJ.snd, hbound IJ'.fst IJ'.snd]))).const_mul (k : ℝ)⁻¹).mono
    fun _ ↦ ?_
  rw [abs_of_pos (inv_pos.mpr hk_pos), inv_mul_eq_div]

/-- Conditional sub-Gaussian MGF bound for `incompleteMinibatchKernel` minus
`completeMinibatchKernel` under `minibatchDrawLaw m n k` (`appendix.tex:374-380`). -/
theorem hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_cond
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} {K : (Fin m → α) → (Fin m → β) → ℝ}
    {X : Fin n → α} {Y : Fin n → β} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hbound : ∀ I J : Fin m ↪ Fin n, |K (extractMinibatch X I) (extractMinibatch Y J)| ≤ M_K) :
    HasSubgaussianMGF
      (fun D : Fin k → MinibatchIndexPair m n ↦
        incompleteMinibatchKernel K X Y D - completeMinibatchKernel K X Y)
      ((Real.toNNReal M_K ^ 2) / (k : ℝ≥0)) (minibatchDrawLaw m n k) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : HasSubgaussianMGF
      (fun D : Fin k → MinibatchIndexPair m n ↦
        incompleteMinibatchKernel K X Y D -
          ∫ y, incompleteMinibatchKernel K X Y y ∂minibatchDrawLaw m n k)
      (∑ _ : Fin k, (2 * M_K / (k : ℝ)).toNNReal ^ 2 / 4) (minibatchDrawLaw m n k) := by
    rw [minibatchDrawLaw_def]
    exact (hasBoundedDifferences_incompleteMinibatchKernel hk hbound).hasSubgaussianMGF_sub_integral
      (fun _ : Fin k ↦ minibatchIndexPairLaw m n) (measurable_of_finite _)
  rw [integral_incompleteMinibatchKernel_minibatchDrawLaw hmn hk K X Y] at hsub
  refine hsub.mono ?_
  rw [← NNReal.coe_le_coe]; push_cast
  have hto : Real.toNNReal (2 * M_K / (k : ℝ)) = 2 * Real.toNNReal M_K / (k : ℝ≥0) := by
    ext; push_cast; rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal M_K hMK]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hto]
  push_cast; rw [Real.coe_toNNReal M_K hMK]
  exact (by field_simp [hk_ne]; ring :
    (k : ℝ) * ((2 * M_K / (k : ℝ)) ^ 2 / 4) = M_K ^ 2 / (k : ℝ)).le

/-- Joint sub-Gaussian MGF bound for `incompleteMinibatchKernel` minus `completeMinibatchKernel`
under $(\mu^{\otimes n} \otimes \nu^{\otimes n}) \otimes (\mathrm{Unif}(\Gamma))^{\otimes k}$
(`appendix.tex:375-380`). -/
theorem hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_joint
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))
    (hbound : ∀ xm ym, |K xm ym| ≤ M_K) :
    HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - completeMinibatchKernel K q.1.1 q.1.2)
      ((Real.toNNReal M_K ^ 2) / (k : ℝ≥0))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hcell_meas : ∀ I J : Fin m ↪ Fin n,
      Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
        K (extractMinibatch p.1 I) (extractMinibatch p.2 J)) :=
    fun I J ↦ hmeas.comp (measurable_extractMinibatch_pair I J)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine hasSubgaussianMGF_prod_of_cond (B := 2 * M_K) ?_ ?_ fun p ↦
    hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_cond hmn hk hMK
      (K := K) (X := p.1) (Y := p.2) fun _ _ ↦ hbound _ _
  · refine Measurable.sub ?_ ?_
    · simp_rw [incompleteMinibatchKernel_def]; exact measurable_avg_draw hcell_meas
    · simp_rw [completeMinibatchKernel_def]
      exact (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun I _ ↦
        Finset.measurable_fun_sum Finset.univ fun J _ ↦ hcell_meas I J)).comp measurable_fst
  · intro q
    have hinc_le : |incompleteMinibatchKernel K q.1.1 q.1.2 q.2| ≤ M_K := by
      rw [incompleteMinibatchKernel_def, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * |∑ r : Fin k,
            K (extractMinibatch q.1.1 (q.2 r).fst) (extractMinibatch q.1.2 (q.2 r).snd)|
          ≤ (k : ℝ)⁻¹ * ∑ _ : Fin k, M_K := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ hbound _ _)
        _ = M_K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hk_pos.ne']
    have hcomp_le := abs_completeMinibatchKernel_le hmn hMK
      (X := q.1.1) (Y := q.1.2) fun _ _ ↦ hbound _ _
    exact (abs_sub _ _).trans (by linarith)

/-- **Custom Lemma 6 (General subsampling deviation bound between $\widetilde{K}_k^m$ and
$\bar{K}^m$)** (`\label{app:inc_U_to_U}`, `appendix.tex:362-381`). -/
theorem incompleteMinibatchKernel_sub_complete_concentration_bound
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))
    (hbound : ∀ xm ym, |K xm ym| ≤ M_K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchKernel K q.1.1 q.1.2 q.2 -
              completeMinibatchKernel K q.1.1 q.1.2| ≤
            M_K * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hsub := hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_joint
    hmn hk μ ν hMK hmeas hbound
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_k hMK k δ] at htail

private lemma sub_expected_of_mgf {m n k : ℕ} (hmn : m ≤ n)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hsub1_Pn : HasSubgaussianMGF
      (fun p : (Fin n → α) × (Fin n → β) ↦
        completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν)
      ((Real.toNNReal M_K ^ 2) / (4 * (n / m : ℕ)))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)))
    (hsub2 : HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - completeMinibatchKernel K q.1.1 q.1.2)
      ((Real.toNNReal M_K ^ 2) / (k : ℝ≥0))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - expectedMinibatchKernel K μ ν| ≤
            M_K * (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
              Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  let Pn := (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)
  let Qk := minibatchDrawLaw m n k
  have hmp_fst : MeasurePreserving Prod.fst (Pn.prod Qk) Pn := measurePreserving_fst
  have hsub1 : HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        completeMinibatchKernel K q.1.1 q.1.2 - expectedMinibatchKernel K μ ν)
      ((Real.toNNReal M_K ^ 2) / (4 * (n / m : ℕ))) (Pn.prod Qk) :=
    HasSubgaussianMGF.of_map measurable_fst.aemeasurable (by rwa [hmp_fst.map_eq])
  have hsum := (hsub1.add hsub2).congr
    (Y := fun q ↦ incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - expectedMinibatchKernel K μ ν)
    (ae_of_all _ fun q ↦ by dsimp; ring)
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsum hδ0 (by linarith)
  rwa [sqrt_two_mul_add_sqrt_proxy hMK hMK (n / m) k δ, ← mul_add] at htail

/-- **Theorem 1 / Custom Theorem 1.1 (General maximal deviation bound between $\widetilde{K}_k^m$
and $E_K$)** (`\label{thm:inc_U_to_mean}`, `\label{app:inc_U_to_mean}`, `minibatch.tex:80-84`,
`appendix.tex:385-397`). -/
theorem incompleteMinibatchKernel_sub_expected_concentration_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))
    (hbound : ∀ xm ym, |K xm ym| ≤ M_K) (hosc : ∀ xm xm' ym ym', |K xm ym - K xm' ym'| ≤ M_K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - expectedMinibatchKernel K μ ν| ≤
            M_K * (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
              Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} :=
  sub_expected_of_mgf hmn μ ν hMK
    (hasSubgaussianMGF_completeMinibatchKernel_sub_expected hm hmn μ ν hMK hmeas hosc)
    (hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_joint hmn hk μ ν hMK hmeas hbound)
    hδ0 hδ1

/-! ### 3. Conull Support-Restriction Transfer via Clamping -/

/-- Set of $m$-sample pairs $(x_m, y_m)$ with all coordinates in $S_\alpha$ and $S_\beta$. -/
def minibatchTupleSupport (m : ℕ) {α β : Type*} (S_α : Set α) (S_β : Set β) :
    Set ((Fin m → α) × (Fin m → β)) :=
  {p | (∀ r, p.1 r ∈ S_α) ∧ (∀ r, p.2 r ∈ S_β)}

/-- Definitional unfolding of `minibatchTupleSupport`. -/
theorem minibatchTupleSupport_def (m : ℕ) {α β : Type*} (S_α : Set α) (S_β : Set β) :
    minibatchTupleSupport m S_α S_β = {p | (∀ r, p.1 r ∈ S_α) ∧ (∀ r, p.2 r ∈ S_β)} := by
  unfold minibatchTupleSupport; rfl

@[simp, grind =]
theorem mem_minibatchTupleSupport_iff {m : ℕ} {α β : Type*} {S_α : Set α} {S_β : Set β}
    {p : (Fin m → α) × (Fin m → β)} :
    p ∈ minibatchTupleSupport m S_α S_β ↔ (∀ r, p.1 r ∈ S_α) ∧ (∀ r, p.2 r ∈ S_β) := by
  unfold minibatchTupleSupport; rfl

/-- `minibatchTupleSupport m S_α S_β` is measurable whenever $S_\alpha, S_\beta$ are measurable. -/
theorem measurableSet_minibatchTupleSupport (m : ℕ) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {S_α : Set α} {S_β : Set β}
    (hSα : MeasurableSet S_α) (hSβ : MeasurableSet S_β) :
    MeasurableSet (minibatchTupleSupport m S_α S_β) := by
  rw [show minibatchTupleSupport m S_α S_β =
      (⋂ r : Fin m, (fun p : (Fin m → α) × (Fin m → β) ↦ p.1 r) ⁻¹' S_α) ∩
        (⋂ r : Fin m, (fun p : (Fin m → α) × (Fin m → β) ↦ p.2 r) ⁻¹' S_β) by
    ext p; simp [minibatchTupleSupport_def]]
  exact (MeasurableSet.iInter fun r ↦ hSα.preimage ((measurable_pi_apply r).comp measurable_fst))
    |>.inter
      (MeasurableSet.iInter fun r ↦ hSβ.preimage ((measurable_pi_apply r).comp measurable_snd))

private lemma nonempty_of_measure_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : μ Sᶜ = 0) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, compl_empty, measure_univ] at hS; exact one_ne_zero hS

/-- If $\mu(S_\alpha^c) = 0$ for measurable $S_\alpha$, then
$\{X \mid \forall i, X_i \in S_\alpha\}^c$ has zero $\mu^{\otimes n}$-measure. -/
theorem measure_pi_compl_forall_mem_eq_zero (n : ℕ) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S_α : Set α}
    (hSα_meas : MeasurableSet S_α) (hSα : μ S_αᶜ = 0) :
    (Measure.pi fun _ : Fin n ↦ μ) {X : Fin n → α | ∀ i, X i ∈ S_α}ᶜ = 0 := by
  have hsub : {X : Fin n → α | ∀ i, X i ∈ S_α}ᶜ ⊆ ⋃ i : Fin n, Function.eval i ⁻¹' S_αᶜ := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hX
    obtain ⟨i, hi⟩ := hX; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rwa [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
    hSα_meas.compl.nullMeasurableSet]

/-- Under $\mu^{\otimes n} \otimes \nu^{\otimes n}$, almost every sample pair $(X, Y)$ lies in
`minibatchTupleSupport n S_α S_β` when $\mu(S_\alpha^c) = \nu(S_\beta^c) = 0$. -/
theorem ae_pi_prod_forall_mem (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0) :
    ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)),
      p ∈ minibatchTupleSupport n S_α S_β := by
  rw [ae_iff]
  have hsub : {p : (Fin n → α) × (Fin n → β) | p ∉ minibatchTupleSupport n S_α S_β} ⊆
      ({X : Fin n → α | ∀ i, X i ∈ S_α}ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ {Y : Fin n → β | ∀ j, Y j ∈ S_β}ᶜ) := by
    rintro ⟨X, Y⟩ hXY
    simp only [Set.mem_ofPred_eq, mem_minibatchTupleSupport_iff, not_and_or] at hXY
    exact hXY.imp (fun hX ↦ ⟨hX, trivial⟩) (fun hY ↦ ⟨trivial, hY⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, measure_pi_compl_forall_mem_eq_zero n μ hSα_meas hSα, zero_mul]
  · rw [Measure.prod_prod, measure_pi_compl_forall_mem_eq_zero n ν hSβ_meas hSβ, mul_zero]

private noncomputable def clampMinibatchKernel {m : ℕ} {α β : Type*}
    (S_α : Set α) (S_β : Set β) (a₀ : α) (b₀ : β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) (xm : Fin m → α) (ym : Fin m → β) : ℝ :=
  @ite _ ((xm, ym) ∈ minibatchTupleSupport m S_α S_β) (Classical.propDecidable _)
    (K xm ym) (K (fun _ ↦ a₀) (fun _ ↦ b₀))

private lemma clampMinibatchKernel_eq_of_mem {m : ℕ} {α β : Type*}
    {S_α : Set α} {S_β : Set β} (a₀ : α) (b₀ : β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) {xm : Fin m → α} {ym : Fin m → β}
    (h : (xm, ym) ∈ minibatchTupleSupport m S_α S_β) :
    clampMinibatchKernel S_α S_β a₀ b₀ K xm ym = K xm ym := by
  classical simp [clampMinibatchKernel, h]

private lemma measurable_uncurry_clampMinibatchKernel {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {S_α : Set α} {S_β : Set β}
    (hSα : MeasurableSet S_α) (hSβ : MeasurableSet S_β) (a₀ : α) (b₀ : β)
    {K : (Fin m → α) → (Fin m → β) → ℝ}
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2))) :
    Measurable (fun p : (Fin m → α) × (Fin m → β) ↦
      clampMinibatchKernel S_α S_β a₀ b₀ K p.1 p.2) := by
  have hE := measurableSet_minibatchTupleSupport m hSα hSβ
  rw [show (fun p : (Fin m → α) × (Fin m → β) ↦ clampMinibatchKernel S_α S_β a₀ b₀ K p.1 p.2) =
      fun p ↦ (minibatchTupleSupport m S_α S_β).indicator (fun q ↦ K q.1 q.2) p +
        (minibatchTupleSupport m S_α S_β)ᶜ.indicator (fun _ ↦ K (fun _ ↦ a₀) (fun _ ↦ b₀)) p by
    ext p; classical by_cases hp : p ∈ minibatchTupleSupport m S_α S_β <;>
      simp [clampMinibatchKernel, hp]]
  exact hmeas.add (measurable_const.indicator hE.compl)

private lemma clampMinibatchKernel_exists_mem {m : ℕ} {α β : Type*}
    {S_α : Set α} {S_β : Set β} {a₀ : α} {b₀ : β} (ha₀ : a₀ ∈ S_α) (hb₀ : b₀ ∈ S_β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) (xm : Fin m → α) (ym : Fin m → β) :
    ∃ p ∈ minibatchTupleSupport m S_α S_β,
      clampMinibatchKernel S_α S_β a₀ b₀ K xm ym = K p.1 p.2 := by
  classical
  by_cases hp : (xm, ym) ∈ minibatchTupleSupport m S_α S_β
  · exact ⟨(xm, ym), hp, by simp [clampMinibatchKernel, hp]⟩
  · exact ⟨(fun _ ↦ a₀, fun _ ↦ b₀), mem_minibatchTupleSupport_iff.mpr
      ⟨fun _ ↦ ha₀, fun _ ↦ hb₀⟩, by simp [clampMinibatchKernel, hp]⟩

private lemma expectedMinibatchKernel_clamp_eq {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0) (a₀ : α) (b₀ : β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) :
    expectedMinibatchKernel (clampMinibatchKernel S_α S_β a₀ b₀ K) μ ν =
      expectedMinibatchKernel K μ ν := by
  rw [expectedMinibatchKernel_def, expectedMinibatchKernel_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_prod_forall_mem m μ ν hSα_meas hSβ_meas hSα hSβ] with p hp
  exact clampMinibatchKernel_eq_of_mem a₀ b₀ K hp

private lemma completeMinibatchKernel_clamp_eq_of_mem {m n : ℕ} {α β : Type*}
    {S_α : Set α} {S_β : Set β} (a₀ : α) (b₀ : β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) {p : (Fin n → α) × (Fin n → β)}
    (hp : p ∈ minibatchTupleSupport n S_α S_β) :
    completeMinibatchKernel (clampMinibatchKernel S_α S_β a₀ b₀ K) p.1 p.2 =
      completeMinibatchKernel K p.1 p.2 := by
  rw [completeMinibatchKernel_def, completeMinibatchKernel_def]
  have hp' := mem_minibatchTupleSupport_iff.mp hp
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
    clampMinibatchKernel_eq_of_mem a₀ b₀ K
      (mem_minibatchTupleSupport_iff.mpr ⟨fun r ↦ hp'.1 (I r), fun r ↦ hp'.2 (J r)⟩))

private lemma incompleteMinibatchKernel_clamp_eq_of_mem {m n k : ℕ} {α β : Type*}
    {S_α : Set α} {S_β : Set β} (a₀ : α) (b₀ : β)
    (K : (Fin m → α) → (Fin m → β) → ℝ) {p : (Fin n → α) × (Fin n → β)}
    (hp : p ∈ minibatchTupleSupport n S_α S_β)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchKernel (clampMinibatchKernel S_α S_β a₀ b₀ K) p.1 p.2 D =
      incompleteMinibatchKernel K p.1 p.2 D := by
  rw [incompleteMinibatchKernel_def, incompleteMinibatchKernel_def]
  have hp' := mem_minibatchTupleSupport_iff.mp hp
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun r _ ↦
    clampMinibatchKernel_eq_of_mem a₀ b₀ K (mem_minibatchTupleSupport_iff.mpr
      ⟨fun l ↦ hp'.1 ((D r).fst l), fun l ↦ hp'.2 ((D r).snd l)⟩))

private lemma ae_pi_prod_draw_forall_mem (m n k : ℕ)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0) :
    ∀ᵐ q ∂(((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
      (minibatchDrawLaw m n k)), q.1 ∈ minibatchTupleSupport n S_α S_β := by
  have hae := ae_pi_prod_forall_mem n μ ν hSα_meas hSβ_meas hSα hSβ
  rw [ae_iff] at hae ⊢
  rw [show {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
      q.1 ∉ minibatchTupleSupport n S_α S_β} =
      {p : (Fin n → α) × (Fin n → β) | p ∉ minibatchTupleSupport n S_α S_β} ×ˢ Set.univ by
    ext ⟨_, _⟩; simp, Measure.prod_prod, hae, zero_mul]

/-- Support-restricted Hoeffding sub-Gaussian MGF bound for `completeMinibatchKernel` on conull
measurable sets $S_\alpha, S_\beta$. -/
theorem hasSubgaussianMGF_completeMinibatchKernel_of_ae_mem
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)))
    (hosc : ∀ xm xm' ym ym', (∀ r, xm r ∈ S_α) → (∀ r, xm' r ∈ S_α) →
      (∀ r, ym r ∈ S_β) → (∀ r, ym' r ∈ S_β) → |K xm ym - K xm' ym'| ≤ M_K) :
    HasSubgaussianMGF
      (fun p : (Fin n → α) × (Fin n → β) ↦
        completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν)
      ((Real.toNNReal M_K ^ 2) / (4 * (n / m : ℕ)))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) := by
  obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_compl_eq_zero μ hSα
  obtain ⟨b₀, hb₀⟩ := nonempty_of_measure_compl_eq_zero ν hSβ
  have hKc_osc : ∀ xm xm' ym ym',
      |clampMinibatchKernel S_α S_β a₀ b₀ K xm ym -
        clampMinibatchKernel S_α S_β a₀ b₀ K xm' ym'| ≤ M_K := fun xm xm' ym ym' ↦ by
    obtain ⟨p, hp, heq⟩ := clampMinibatchKernel_exists_mem ha₀ hb₀ K xm ym
    obtain ⟨p', hp', heq'⟩ := clampMinibatchKernel_exists_mem ha₀ hb₀ K xm' ym'
    have hp_m := mem_minibatchTupleSupport_iff.mp hp
    have hp'_m := mem_minibatchTupleSupport_iff.mp hp'
    rw [heq, heq']; exact hosc p.1 p'.1 p.2 p'.2 hp_m.1 hp'_m.1 hp_m.2 hp'_m.2
  refine (hasSubgaussianMGF_completeMinibatchKernel_sub_expected hm hmn μ ν hMK
    (measurable_uncurry_clampMinibatchKernel hSα_meas hSβ_meas a₀ b₀ hmeas) hKc_osc).congr ?_
  have hexp := expectedMinibatchKernel_clamp_eq μ ν hSα_meas hSβ_meas hSα hSβ a₀ b₀ K
  filter_upwards [ae_pi_prod_forall_mem n μ ν hSα_meas hSβ_meas hSα hSβ] with p hp
  rw [completeMinibatchKernel_clamp_eq_of_mem a₀ b₀ K hp, hexp]

/-- Support-restricted Custom Lemma 5 concentration bound for `completeMinibatchKernel` on conull
measurable sets $S_\alpha, S_\beta$ (`\label{thm:U_to_mean}`, `appendix.tex:348-358`). -/
theorem completeMinibatchKernel_concentration_of_ae_mem
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)))
    (hosc : ∀ xm xm' ym ym', (∀ r, xm r ∈ S_α) → (∀ r, xm' r ∈ S_α) →
      (∀ r, ym r ∈ S_β) → (∀ r, ym' r ∈ S_β) → |K xm ym - K xm' ym'| ≤ M_K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {p : (Fin n → α) × (Fin n → β) |
        |completeMinibatchKernel K p.1 p.2 - expectedMinibatchKernel K μ ν| ≤
          M_K * Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ)))} := by
  have hsub := hasSubgaussianMGF_completeMinibatchKernel_of_ae_mem hm hmn μ ν
    hSα_meas hSβ_meas hSα hSβ hMK hmeas hosc
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_four_mul hMK (n / m) δ] at htail

/-- Support-restricted joint sub-Gaussian MGF bound for `incompleteMinibatchKernel` minus
`completeMinibatchKernel` on conull measurable sets $S_\alpha, S_\beta$ (`appendix.tex:375-380`). -/
theorem hasSubgaussianMGF_incompleteMinibatchKernel_of_ae_mem
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)))
    (hbound : ∀ xm ym, (∀ r, xm r ∈ S_α) → (∀ r, ym r ∈ S_β) → |K xm ym| ≤ M_K) :
    HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - completeMinibatchKernel K q.1.1 q.1.2)
      ((Real.toNNReal M_K ^ 2) / (k : ℝ≥0))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_compl_eq_zero μ hSα
  obtain ⟨b₀, hb₀⟩ := nonempty_of_measure_compl_eq_zero ν hSβ
  have hKc_bd : ∀ xm ym, |clampMinibatchKernel S_α S_β a₀ b₀ K xm ym| ≤ M_K := fun xm ym ↦ by
    obtain ⟨p, hp, heq⟩ := clampMinibatchKernel_exists_mem ha₀ hb₀ K xm ym
    have hp_m := mem_minibatchTupleSupport_iff.mp hp
    rw [heq]; exact hbound p.1 p.2 hp_m.1 hp_m.2
  refine (hasSubgaussianMGF_incompleteMinibatchKernel_sub_complete_joint hmn hk μ ν hMK
    (measurable_uncurry_clampMinibatchKernel hSα_meas hSβ_meas a₀ b₀ hmeas) hKc_bd).congr ?_
  filter_upwards [ae_pi_prod_draw_forall_mem m n k μ ν hSα_meas hSβ_meas hSα hSβ] with q hq
  rw [incompleteMinibatchKernel_clamp_eq_of_mem a₀ b₀ K hq,
    completeMinibatchKernel_clamp_eq_of_mem a₀ b₀ K hq]

/-- Support-restricted Custom Lemma 6 deviation bound for `incompleteMinibatchKernel` minus
`completeMinibatchKernel` on conull measurable sets $S_\alpha, S_\beta$ (`\label{app:inc_U_to_U}`,
`appendix.tex:362-381`). -/
theorem incompleteMinibatchKernel_sub_complete_of_ae_mem
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)))
    (hbound : ∀ xm ym, (∀ r, xm r ∈ S_α) → (∀ r, ym r ∈ S_β) → |K xm ym| ≤ M_K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchKernel K q.1.1 q.1.2 q.2 -
              completeMinibatchKernel K q.1.1 q.1.2| ≤
            M_K * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hsub := hasSubgaussianMGF_incompleteMinibatchKernel_of_ae_mem hmn hk μ ν
    hSα_meas hSβ_meas hSα hSβ hMK hmeas hbound
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_k hMK k δ] at htail

/-- Support-restricted Custom Theorem 1.1 maximal deviation bound between
`incompleteMinibatchKernel` and `expectedMinibatchKernel` on conull measurable sets $S_\alpha,
S_\beta$ (`\label{thm:inc_U_to_mean}`, `\label{app:inc_U_to_mean}`, `minibatch.tex:80-84`,
`appendix.tex:385-397`). -/
theorem incompleteMinibatchKernel_sub_expected_of_ae_mem
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {K : (Fin m → α) → (Fin m → β) → ℝ} {M_K : ℝ} (hMK : 0 ≤ M_K)
    (hmeas : Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦ K p.1 p.2)))
    (hbound : ∀ xm ym, (∀ r, xm r ∈ S_α) → (∀ r, ym r ∈ S_β) → |K xm ym| ≤ M_K)
    (hosc : ∀ xm xm' ym ym', (∀ r, xm r ∈ S_α) → (∀ r, xm' r ∈ S_α) →
      (∀ r, ym r ∈ S_β) → (∀ r, ym' r ∈ S_β) → |K xm ym - K xm' ym'| ≤ M_K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchKernel K q.1.1 q.1.2 q.2 - expectedMinibatchKernel K μ ν| ≤
            M_K * (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
              Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} :=
  sub_expected_of_mgf hmn μ ν hMK
    (hasSubgaussianMGF_completeMinibatchKernel_of_ae_mem hm hmn μ ν
      hSα_meas hSβ_meas hSα hSβ hMK hmeas hosc)
    (hasSubgaussianMGF_incompleteMinibatchKernel_of_ae_mem hmn hk μ ν
      hSα_meas hSβ_meas hSα hSβ hMK hmeas hbound)
    hδ0 hδ1

/-! ### 4. Conditional and Joint Minibatch Transport-Plan Marginal Concentration -/

/-- Every row sum of $Q_I^\top P^m Q_J$ lies in $[0, \mathrm{planTotalMass}\;P^m]$ for $P^m \ge 0$
(`appendix.tex:414`). -/
theorem planLeftMarginal_liftMinibatchPlan_mem_Icc {m n : ℕ}
    (I J : Fin m ↪ Fin n) {Pm : Matrix (Fin m) (Fin m) ℝ} (hPm : NonnegPlan Pm) (i : Fin n) :
    planLeftMarginal (liftMinibatchPlan I J Pm) i ∈ Set.Icc 0 (planTotalMass Pm) := by
  rw [planLeftMarginal_liftMinibatchPlan]
  simp only [Matrix.transpose_apply, selectionMatrix_apply, ite_mul, one_mul, zero_mul]
  refine ⟨Finset.sum_nonneg fun r _ ↦ ?_, ?_⟩
  · split_ifs; exacts [hPm.planLeftMarginal_nonneg r, le_rfl]
  · calc (∑ r : Fin m, if I r = i then planLeftMarginal Pm r else 0)
        ≤ ∑ r : Fin m, planLeftMarginal Pm r := Finset.sum_le_sum fun r _ ↦ by
            split_ifs; exacts [le_rfl, hPm.planLeftMarginal_nonneg r]
      _ = planTotalMass Pm := by rw [← vectorMass_planLeftMarginal, vectorMass_def]

private lemma planLeftMarginal_smul_sum {ι κ γ : Type*} [Fintype κ]
    (a : ℝ) (s : Finset γ) (F : γ → Matrix ι κ ℝ) (i : ι) :
    planLeftMarginal (a • ∑ x ∈ s, F x) i = a * ∑ x ∈ s, planLeftMarginal (F x) i := by
  simp only [planLeftMarginal_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.mul_sum]; rw [Finset.sum_comm]

private lemma planLeftMarginal_averagedMinibatchPlan_eq {m n : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ) (i : Fin n) :
    planLeftMarginal (averagedMinibatchPlan planSolver) i =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          planLeftMarginal (liftMinibatchPlan I J (planSolver I J)) i := by
  rw [averagedMinibatchPlan_def, planLeftMarginal_smul_sum]
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
  simpa only [one_smul, one_mul] using planLeftMarginal_smul_sum (1 : ℝ) Finset.univ
    (fun J : Fin m ↪ Fin n ↦ liftMinibatchPlan I J (planSolver I J)) i

/-- Bounded differences of $D \mapsto (\widetilde{\Pi}_k^m(D))_{(i)} \mathbf{1}_n$
(`appendix.tex:410-419`). -/
theorem hasBoundedDifferences_planLeftMarginal_incompleteMinibatchPlan
    {m n k : ℕ} (hk : 1 ≤ k)
    {planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ} {M_plan : ℝ}
    (hnonneg : ∀ I J, NonnegPlan (planSolver I J))
    (hmass : ∀ I J, planTotalMass (planSolver I J) ≤ M_plan) (i : Fin n) :
    HasBoundedDifferences
      (fun D : Fin k → MinibatchIndexPair m n ↦
        planLeftMarginal (incompleteMinibatchPlan planSolver D) i)
      (fun _ : Fin k ↦ M_plan / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [show (fun D : Fin k → MinibatchIndexPair m n ↦
      planLeftMarginal (incompleteMinibatchPlan planSolver D) i) =
      fun D ↦ (k : ℝ)⁻¹ * ∑ r : Fin k,
        planLeftMarginal
          (liftMinibatchPlan (D r).fst (D r).snd (planSolver (D r).fst (D r).snd)) i by
    ext D; rw [incompleteMinibatchPlan_def]; exact planLeftMarginal_smul_sum _ _ _ _]
  refine ((hasBoundedDifferences_sum_coord
    (α := fun _ : Fin k ↦ MinibatchIndexPair m n)
    (g := fun _ IJ ↦
      planLeftMarginal (liftMinibatchPlan IJ.fst IJ.snd (planSolver IJ.fst IJ.snd)) i)
    (c := fun _ : Fin k ↦ M_plan)
    (fun _ IJ IJ' ↦ by
      have h1 := planLeftMarginal_liftMinibatchPlan_mem_Icc IJ.fst IJ.snd
        (hnonneg IJ.fst IJ.snd) i
      have h2 := planLeftMarginal_liftMinibatchPlan_mem_Icc IJ'.fst IJ'.snd
        (hnonneg IJ'.fst IJ'.snd) i
      have hm1 := h1.2.trans (hmass IJ.fst IJ.snd)
      have hm2 := h2.2.trans (hmass IJ'.fst IJ'.snd)
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.1, h2.1]⟩)).const_mul
    (k : ℝ)⁻¹).mono fun _ ↦ ?_
  rw [abs_of_pos (inv_pos.mpr hk_pos), inv_mul_eq_div]

/-- Exact conditional unbiasedness of the $i$-th row sum of `incompleteMinibatchPlan` under
`minibatchDrawLaw m n k` (`appendix.tex:415`). -/
theorem integral_planLeftMarginal_incompleteMinibatchPlan_minibatchDrawLaw
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ) (i : Fin n) :
    ∫ D, planLeftMarginal (incompleteMinibatchPlan planSolver D) i ∂minibatchDrawLaw m n k =
      planLeftMarginal (averagedMinibatchPlan planSolver) i := by
  rw [show (fun D : Fin k → MinibatchIndexPair m n ↦
      planLeftMarginal (incompleteMinibatchPlan planSolver D) i) =
      fun D ↦ (k : ℝ)⁻¹ * ∑ r : Fin k,
        planLeftMarginal
          (liftMinibatchPlan (D r).fst (D r).snd (planSolver (D r).fst (D r).snd)) i by
    ext D; rw [incompleteMinibatchPlan_def]; exact planLeftMarginal_smul_sum _ _ _ _,
    planLeftMarginal_averagedMinibatchPlan_eq]
  exact integral_avg_minibatchDrawLaw hmn hk fun IJ ↦
    planLeftMarginal (liftMinibatchPlan IJ.fst IJ.snd (planSolver IJ.fst IJ.snd)) i

/-- Conditional sub-Gaussian MGF bound for the $i$-th row-sum deviation of `incompleteMinibatchPlan`
around `averagedMinibatchPlan` under `minibatchDrawLaw m n k` (`appendix.tex:416-419`). -/
theorem hasSubgaussianMGF_incompleteMinibatchPlan_marginal_cond
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {M_plan : ℝ} (hM_plan : 0 ≤ M_plan)
    (hnonneg : ∀ I J, NonnegPlan (planSolver I J))
    (hmass : ∀ I J, planTotalMass (planSolver I J) ≤ M_plan) (i : Fin n) :
    HasSubgaussianMGF
      (fun D : Fin k → MinibatchIndexPair m n ↦
        planLeftMarginal (incompleteMinibatchPlan planSolver D) i -
          planLeftMarginal (averagedMinibatchPlan planSolver) i)
      ((Real.toNNReal M_plan ^ 2) / (k : ℝ≥0)) (minibatchDrawLaw m n k) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : HasSubgaussianMGF
      (fun D : Fin k → MinibatchIndexPair m n ↦
        planLeftMarginal (incompleteMinibatchPlan planSolver D) i -
          ∫ y, planLeftMarginal (incompleteMinibatchPlan planSolver y) i ∂minibatchDrawLaw m n k)
      (∑ _ : Fin k, (M_plan / (k : ℝ)).toNNReal ^ 2 / 4) (minibatchDrawLaw m n k) := by
    rw [minibatchDrawLaw_def]
    exact (hasBoundedDifferences_planLeftMarginal_incompleteMinibatchPlan hk hnonneg hmass i)
      |>.hasSubgaussianMGF_sub_integral (fun _ : Fin k ↦ minibatchIndexPairLaw m n)
        (measurable_of_finite _)
  rw [integral_planLeftMarginal_incompleteMinibatchPlan_minibatchDrawLaw hmn hk planSolver i]
    at hsub
  refine hsub.mono ?_
  rw [← NNReal.coe_le_coe]; push_cast
  have hto : Real.toNNReal (M_plan / (k : ℝ)) = Real.toNNReal M_plan / (k : ℝ≥0) := by
    ext; push_cast; rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal M_plan hM_plan]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hto]
  push_cast; rw [Real.coe_toNNReal M_plan hM_plan]
  rw [show (k : ℝ) * ((M_plan / (k : ℝ)) ^ 2 / 4) = M_plan ^ 2 / (4 * (k : ℝ)) by
    field_simp [hk_ne]]
  exact div_le_div_of_nonneg_left (sq_nonneg M_plan) (Nat.cast_pos.mpr (by omega)) (by linarith)

/-- **Theorem 1 / Custom Theorem 1.2 (Conditional distance to marginals)**
(`\label{app:thm1_2}`, `minibatch.tex:84-90`, `appendix.tex:402-421`). -/
theorem incompleteMinibatchPlan_marginal_concentration_bound
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {M_plan : ℝ} (hM_plan : 0 ≤ M_plan)
    (hnonneg : ∀ I J, NonnegPlan (planSolver I J))
    (hmass : ∀ I J, planTotalMass (planSolver I J) ≤ M_plan)
    (i : Fin n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (minibatchDrawLaw m n k).real
      {D : Fin k → MinibatchIndexPair m n |
        |planLeftMarginal (incompleteMinibatchPlan planSolver D) i -
          planLeftMarginal (averagedMinibatchPlan planSolver) i| ≤
            M_plan * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hsub := hasSubgaussianMGF_incompleteMinibatchPlan_marginal_cond
    hmn hk hM_plan hnonneg hmass i
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_k hM_plan k δ] at htail

private noncomputable def clampPlanSolver {m n : ℕ} {α β : Type*} (S_α : Set α) (S_β : Set β)
    (planSolver : (Fin n → α) → (Fin n → β) →
      (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (X : Fin n → α) (Y : Fin n → β) (I J : Fin m ↪ Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  fun r s ↦ (minibatchTupleSupport n S_α S_β).indicator (fun p ↦ planSolver p.1 p.2 I J r s) (X, Y)

/-- Joint `(X, Y, D_k)` sub-Gaussian MGF bound for row-sum deviations of a sample-dependent
`planSolver` on conull measurable sets $S_\alpha, S_\beta$ (`appendix.tex:410-420`). -/
theorem hasSubgaussianMGF_incompleteMinibatchPlan_marginal_joint
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {planSolver : (Fin n → α) → (Fin n → β) →
      (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {M_plan : ℝ} (hM_plan : 0 ≤ M_plan)
    (hmeas : ∀ I J : Fin m ↪ Fin n, ∀ r s : Fin m,
      Measurable ((minibatchTupleSupport n S_α S_β).indicator
        (fun p : (Fin n → α) × (Fin n → β) ↦ planSolver p.1 p.2 I J r s)))
    (hnonneg : ∀ X Y, (∀ l, X l ∈ S_α) → (∀ l, Y l ∈ S_β) →
      ∀ I J, NonnegPlan (planSolver X Y I J))
    (hmass : ∀ X Y, (∀ l, X l ∈ S_α) → (∀ l, Y l ∈ S_β) →
      ∀ I J, planTotalMass (planSolver X Y I J) ≤ M_plan) (i : Fin n) :
    HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        planLeftMarginal (incompleteMinibatchPlan (planSolver q.1.1 q.1.2) q.2) i -
          planLeftMarginal (averagedMinibatchPlan (planSolver q.1.1 q.1.2)) i)
      ((Real.toNNReal M_plan ^ 2) / (k : ℝ≥0))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hPS_eq : ∀ {X Y}, (X, Y) ∈ minibatchTupleSupport n S_α S_β →
      clampPlanSolver S_α S_β planSolver X Y = planSolver X Y := fun hp ↦ by
    ext I J r s; simp [clampPlanSolver, Set.indicator_of_mem hp]
  have hPS_zero : ∀ {X Y}, (X, Y) ∉ minibatchTupleSupport n S_α S_β →
      clampPlanSolver S_α S_β planSolver X Y = fun _ _ ↦ 0 := fun hp ↦ by
    ext I J r s; simp [clampPlanSolver, Set.indicator_of_notMem hp]
  have hPS_nn : ∀ X Y I J, NonnegPlan (clampPlanSolver S_α S_β planSolver X Y I J) :=
    fun X Y I J ↦ by
      classical by_cases hp : (X, Y) ∈ minibatchTupleSupport n S_α S_β
      · rw [hPS_eq hp]
        exact hnonneg X Y (mem_minibatchTupleSupport_iff.mp hp).1
          (mem_minibatchTupleSupport_iff.mp hp).2 I J
      · rw [hPS_zero hp]; exact nonnegPlan_zero
  have hPS_mass : ∀ X Y I J, planTotalMass (clampPlanSolver S_α S_β planSolver X Y I J) ≤ M_plan :=
    fun X Y I J ↦ by
      classical by_cases hp : (X, Y) ∈ minibatchTupleSupport n S_α S_β
      · rw [hPS_eq hp]
        exact hmass X Y (mem_minibatchTupleSupport_iff.mp hp).1
          (mem_minibatchTupleSupport_iff.mp hp).2 I J
      · rw [hPS_zero hp, planTotalMass_def]; simpa using hM_plan
  have hlift_meas : ∀ I J : Fin m ↪ Fin n,
      Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
        planLeftMarginal
          (liftMinibatchPlan I J (clampPlanSolver S_α S_β planSolver p.1 p.2 I J)) i) :=
    fun I J ↦ by
      simp_rw [planLeftMarginal_liftMinibatchPlan, planLeftMarginal_apply]
      exact Finset.measurable_fun_sum Finset.univ fun r _ ↦
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun s _ ↦ hmeas I J r s)
  have hcell_Icc : ∀ X Y I J, planLeftMarginal
      (liftMinibatchPlan I J (clampPlanSolver S_α S_β planSolver X Y I J)) i ∈ Set.Icc 0 M_plan :=
    fun X Y I J ↦ ⟨(planLeftMarginal_liftMinibatchPlan_mem_Icc I J (hPS_nn X Y I J) i).1,
      (planLeftMarginal_liftMinibatchPlan_mem_Icc I J (hPS_nn X Y I J) i).2.trans
        (hPS_mass X Y I J)⟩
  have hsub_c : HasSubgaussianMGF
      (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
        planLeftMarginal
          (incompleteMinibatchPlan (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2) q.2) i -
          planLeftMarginal
            (averagedMinibatchPlan (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2)) i)
      ((Real.toNNReal M_plan ^ 2) / (k : ℝ≥0))
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)) := by
    refine hasSubgaussianMGF_prod_of_cond (B := M_plan) ?_ ?_ fun p ↦
      hasSubgaussianMGF_incompleteMinibatchPlan_marginal_cond hmn hk hM_plan
        (planSolver := clampPlanSolver S_α S_β planSolver p.1 p.2)
        (hPS_nn p.1 p.2) (hPS_mass p.1 p.2) i
    · refine Measurable.sub ?_ ?_
      · rw [show (fun q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) ↦
            planLeftMarginal
              (incompleteMinibatchPlan (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2) q.2) i) =
            fun q ↦ (k : ℝ)⁻¹ * ∑ l : Fin k, planLeftMarginal
              (liftMinibatchPlan (q.2 l).fst (q.2 l).snd
                (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2 (q.2 l).fst (q.2 l).snd)) i by
          ext q; rw [incompleteMinibatchPlan_def]; exact planLeftMarginal_smul_sum _ _ _ _]
        exact measurable_avg_draw hlift_meas
      · change Measurable ((fun p : (Fin n → α) × (Fin n → β) ↦ planLeftMarginal
          (averagedMinibatchPlan (clampPlanSolver S_α S_β planSolver p.1 p.2)) i) ∘ Prod.fst)
        rw [show (fun p : (Fin n → α) × (Fin n → β) ↦ planLeftMarginal
            (averagedMinibatchPlan (clampPlanSolver S_α S_β planSolver p.1 p.2)) i) =
            fun p ↦ ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
              ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n, planLeftMarginal
                (liftMinibatchPlan I J (clampPlanSolver S_α S_β planSolver p.1 p.2 I J)) i from
          funext fun p ↦ planLeftMarginal_averagedMinibatchPlan_eq _ i]
        exact (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun I _ ↦
          Finset.measurable_fun_sum Finset.univ fun J _ ↦ hlift_meas I J)).comp measurable_fst
    · intro q
      have hinc_mem : planLeftMarginal
          (incompleteMinibatchPlan (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2) q.2) i ∈
            Set.Icc 0 M_plan := by
        rw [incompleteMinibatchPlan_def, planLeftMarginal_smul_sum]
        simpa only [Fintype.card_fin] using inv_card_mul_sum_mem_Icc
          (f := fun l : Fin k ↦ planLeftMarginal (liftMinibatchPlan (q.2 l).fst (q.2 l).snd
            (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2 (q.2 l).fst (q.2 l).snd)) i)
          fun l ↦ hcell_Icc q.1.1 q.1.2 (q.2 l).fst (q.2 l).snd
      have havg_mem : planLeftMarginal
          (averagedMinibatchPlan (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2)) i ∈
            Set.Icc 0 M_plan := by
        rw [planLeftMarginal_averagedMinibatchPlan_eq,
          ← Fintype.sum_prod_type (f := fun IJ : (Fin m ↪ Fin n) × (Fin m ↪ Fin n) ↦
            planLeftMarginal (liftMinibatchPlan IJ.1 IJ.2
              (clampPlanSolver S_α S_β planSolver q.1.1 q.1.2 IJ.1 IJ.2)) i)]
        simpa only [Fintype.card_prod, Nat.cast_mul, ← sq, Nat.cast_pow] using
          inv_card_mul_sum_mem_Icc
            fun IJ : (Fin m ↪ Fin n) × (Fin m ↪ Fin n) ↦ hcell_Icc q.1.1 q.1.2 IJ.1 IJ.2
      exact abs_sub_le_iff.mpr ⟨by linarith [hinc_mem.2, havg_mem.1],
        by linarith [havg_mem.2, hinc_mem.1]⟩
  refine hsub_c.congr ?_
  filter_upwards [ae_pi_prod_draw_forall_mem m n k μ ν hSα_meas hSβ_meas hSα hSβ] with q hq
  rw [hPS_eq hq]

/-- **Theorem 1 / Custom Theorem 1.2 (Joint `(X, Y, D_k)` distance to marginals)**
(`\label{app:thm1_2}`, `minibatch.tex:84-90`, `appendix.tex:402-421`). -/
theorem incompleteMinibatchPlan_marginal_joint_concentration_bound
    {m n k : ℕ} (hmn : m ≤ n) (hk : 1 ≤ k)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S_α : Set α} {S_β : Set β} (hSα_meas : MeasurableSet S_α) (hSβ_meas : MeasurableSet S_β)
    (hSα : μ S_αᶜ = 0) (hSβ : ν S_βᶜ = 0)
    {planSolver : (Fin n → α) → (Fin n → β) →
      (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {M_plan : ℝ} (hM_plan : 0 ≤ M_plan)
    (hmeas : ∀ I J : Fin m ↪ Fin n, ∀ r s : Fin m,
      Measurable ((minibatchTupleSupport n S_α S_β).indicator
        (fun p : (Fin n → α) × (Fin n → β) ↦ planSolver p.1 p.2 I J r s)))
    (hnonneg : ∀ X Y, (∀ l, X l ∈ S_α) → (∀ l, Y l ∈ S_β) →
      ∀ I J, NonnegPlan (planSolver X Y I J))
    (hmass : ∀ X Y, (∀ l, X l ∈ S_α) → (∀ l, Y l ∈ S_β) →
      ∀ I J, planTotalMass (planSolver X Y I J) ≤ M_plan)
    (i : Fin n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |planLeftMarginal (incompleteMinibatchPlan (planSolver q.1.1 q.1.2) q.2) i -
            planLeftMarginal (averagedMinibatchPlan (planSolver q.1.1 q.1.2)) i| ≤
              M_plan * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hsub := hasSubgaussianMGF_incompleteMinibatchPlan_marginal_joint hmn hk μ ν
    hSα_meas hSβ_meas hSα hSβ hM_plan hmeas hnonneg hmass i
  have htail := one_sub_le_measureReal_abs_le_sqrt_two_mul_log hsub hδ0 (by linarith)
  rwa [sqrt_two_mul_proxy_div_k hM_plan k δ] at htail

end Papers.arxiv_2103_03606
