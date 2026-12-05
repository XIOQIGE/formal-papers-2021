module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.Defs

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Channel Mutual Information Invariances, Mergeability, and Simplifications

This module establishes the MISO-to-SISO channel reduction, mutual-information finiteness and
boundedness, reflection symmetry, half-intensity saturation for BC-OICs, antenna mergeability,
and unnormalized parameter scale invariance.

## Main declarations

* `channelMutualInfo_comap`, `channelMutualInfo_misoAwgnKernel_eq`: data-processing equality
  `I(X; Y) = I(S; Y)` for `S = hᵀ X`
* `channelMutualInfo_sisoAwgnKernel_le`, `channelMutualInfo_misoAwgnKernel_ne_top`:
  finiteness and boundedness on `[0, 1]`
* `ecCapacity_one_sub`: reflection symmetry `C_E(h, α, σ) = C_E(h, 1 - α, σ)` (`eq:symmetry`)
* `bcCapacity_eq_half_of_ge_half`: saturation `C_B(h, α, σ) = C_B(h, (1/2)1, σ)` when `α_k ≥ 1/2`
  (`eq:12`)
* `ecCapacity_merge`, `bcCapacity_merge`: antenna mergeability (`lemma:mergeability`)
* `unnormalized_capacity_eq`: scale invariance (`Remark`, line 381)

## Source correspondence

* Section II-B (`subsec:problem`) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

private lemma measurableSet_unitCube (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma measurableSet_box {n : ℕ} (A : Fin n → ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc 0 (A k)} := by
  have heq : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc 0 (A k)} =
      Set.pi Set.univ fun k ↦ Set.Icc 0 (A k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-! ### Channel Mutual Information Identities and Boundedness -/

/-- General invariance of `channelMutualInfo` under deterministic maps when the channel factors
through `f : α → β` via `κ.comap f hf`. -/
theorem channelMutualInfo_comap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated α γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel β γ)
    [IsMarkovKernel κ] {f : α → β} (hf : Measurable f) :
    channelMutualInfo μ (κ.comap f hf) = channelMutualInfo (μ.map f) κ := by
  have hcomp : (κ.comap f hf) ∘ₘ μ = κ ∘ₘ (μ.map f) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
      Measure.bind_apply hs κ.measurable.aemeasurable,
      lintegral_map (κ.measurable_coe hs) hf]
    rfl
  rw [channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv, hcomp]
  have hmeas : Measurable fun y : β ↦ klDiv (κ y) (κ ∘ₘ (μ.map f)) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv κ (Kernel.const β (κ ∘ₘ (μ.map f)))
  simp_rw [Kernel.comap_apply]
  exact (lintegral_map hmeas hf).symm

/-- Equivalence `I(X; Y) = I(S; Y)` for `S = hᵀ X` on the MISO AWGN channel
(`eqn:model1`, `model:siso`, `revised_version_black.tex:307,361`). -/
theorem channelMutualInfo_misoAwgnKernel_eq {n : ℕ} (h : Fin n → ℝ) (σ : ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    channelMutualInfo μ (misoAwgnKernel h σ) =
      channelMutualInfo (μ.map fun x ↦ ∑ i, h i * x i) (sisoAwgnKernel σ) := by
  have hf : Measurable fun x : Fin n → ℝ ↦ ∑ i, h i * x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hk : misoAwgnKernel h σ = (sisoAwgnKernel σ).comap (fun x ↦ ∑ i, h i * x i) hf := by
    ext x
    simp
  rw [hk]
  exact channelMutualInfo_comap μ (sisoAwgnKernel σ) hf

/-- Invariance of `channelMutualInfo` under measurable equivalences on input and output spaces. -/
theorem channelMutualInfo_map_equiv {α α' β β' : Type*} [MeasurableSpace α]
    [MeasurableSpace α'] [MeasurableSpace β] [MeasurableSpace β']
    (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (κ' : Kernel α' β') [IsMarkovKernel κ']
    (hκ : ∀ x, κ' (e₁ x) = (κ x).map e₂) :
    channelMutualInfo (μ.map e₁) κ' = channelMutualInfo μ κ := by
  have hprod : (μ.map e₁) ⊗ₘ κ' = (μ ⊗ₘ κ).map (Prod.map e₁ e₂) := by
    ext s hs
    rw [Measure.map_apply (e₁.measurable.prodMap e₂.measurable) hs,
      Measure.compProd_apply hs,
      Measure.compProd_apply ((e₁.measurable.prodMap e₂.measurable) hs),
      lintegral_map _ e₁.measurable]
    · refine lintegral_congr fun x ↦ ?_
      have hsx : MeasurableSet (Prod.mk (e₁ x) ⁻¹' s) := hs.preimage measurable_prodMk_left
      rw [hκ x, Measure.map_apply e₂.measurable hsx]
      congr 1
    · exact Kernel.measurable_kernel_prodMk_left hs
  rw [channelMutualInfo_def, channelMutualInfo_def, hprod]
  refine le_antisymm
    (mutualInfo_map_prodMap_le (μ ⊗ₘ κ) e₁.measurable e₂.measurable) ?_
  have hback : (μ ⊗ₘ κ) =
      ((μ ⊗ₘ κ).map (Prod.map e₁ e₂)).map (Prod.map e₁.symm e₂.symm) := by
    rw [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
      (e₁.measurable.prodMap e₂.measurable)]
    have hid : (Prod.map e₁.symm e₂.symm) ∘ (Prod.map e₁ e₂) = id := by
      ext ⟨x, y⟩ <;> simp
    rw [hid, Measure.map_id]
  conv_lhs => rw [hback]
  exact mutualInfo_map_prodMap_le _ e₁.symm.measurable e₂.symm.measurable

/-- Upper bound `I(S; S + Z) ≤ 1 / (2 σ²)` for any `S` supported a.e. in `[0, 1]` and `σ > 0`. -/
theorem channelMutualInfo_sisoAwgnKernel_le {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfo ν (sisoAwgnKernel σ) ≤ ENNReal.ofReal (1 / (2 * σ ^ 2)) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)
  have hv : v ≠ 0 := hv_pos.ne'
  have hv_val : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  refine channelMutualInfo_le_of_ae_klDiv_le (ν := gaussianReal 0 v) ?_
  filter_upwards [hν.ae_mem_Icc] with s hs
  rw [sisoAwgnKernel_apply, klDiv_gaussianReal_same_var s 0 hv, hv_val]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_sq : (s - 0) ^ 2 ≤ 1 := by
    rcases hs with ⟨hs0, hs1⟩
    nlinarith
  exact div_le_div_of_nonneg_right hs_sq (by positivity)

/-- Finiteness of `channelMutualInfo ν (sisoAwgnKernel σ)` on `[0, 1]` for `σ > 0`. -/
theorem channelMutualInfo_sisoAwgnKernel_ne_top {ν : Measure ℝ} (hν : IsUnitSupportLaw ν)
    {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfo ν (sisoAwgnKernel σ) ≠ ⊤ :=
  ((channelMutualInfo_sisoAwgnKernel_le hν hσ).trans_lt ENNReal.ofReal_lt_top).ne

/-- Pushforward `s = hᵀ x` of an `[0, 1]ⁿ`-supported probability law is unit-interval supported. -/
theorem isUnitSupportLaw_map_gainDot {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitSupportLaw (μ.map fun x ↦ ∑ i, h i * x i) := by
  have hf : Measurable fun x : Fin n → ℝ ↦ ∑ i, h i * x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  rw [isUnitSupportLaw_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, ?_⟩
  refine (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hsupp] with x hx
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh.pos i).le (hx i).1
  · calc ∑ i, h i * x i ≤ ∑ i, h i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hh.pos i).le
      _ = ∑ i, h i := by simp
      _ = 1 := hh.sum_eq_one

/-- Finiteness and `1 / (2 σ²)` bound for `channelMutualInfo μ (misoAwgnKernel h σ)` on
`[0, 1]ⁿ`. -/
theorem channelMutualInfo_misoAwgnKernel_le {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfo μ (misoAwgnKernel h σ) ≤ ENNReal.ofReal (1 / (2 * σ ^ 2)) := by
  rw [channelMutualInfo_misoAwgnKernel_eq]
  exact channelMutualInfo_sisoAwgnKernel_le (isUnitSupportLaw_map_gainDot hh hsupp) hσ

/-- Product Bernoulli law on `Fin n → ℝ` with coordinate means `α`, witnessing feasibility for
`IsEqualCostLaw α` and `IsBoundedCostLaw α` when `IsIntensityVector α`. -/
noncomputable def prodBernoulliLaw {n : ℕ} (α : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ ENNReal.ofReal (1 - α i) • Measure.dirac 0 +
    ENNReal.ofReal (α i) • Measure.dirac 1

private lemma isProbabilityMeasure_bern {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - a) • Measure.dirac 0 +
      ENNReal.ofReal a • Measure.dirac (1 : ℝ)) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1]
  norm_num

/-- Product Bernoulli law satisfies `IsEqualCostLaw α`. -/
theorem isEqualCostLaw_prodBernoulliLaw {n : ℕ} {α : Fin n → ℝ} (hα : IsIntensityVector α) :
    IsEqualCostLaw α (prodBernoulliLaw α) := by
  let ν : Fin n → Measure ℝ := fun i ↦
    ENNReal.ofReal (1 - α i) • Measure.dirac 0 + ENNReal.ofReal (α i) • Measure.dirac 1
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bern (hα.mem_Icc i)
  have hpi : IsProbabilityMeasure (Measure.pi ν) := inferInstance
  rw [isEqualCostLaw_iff]
  refine ⟨hpi, ?_, ?_⟩
  · have hcoord : ∀ k, ∀ᵐ x ∂Measure.pi ν, x k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      have hm : (Measure.pi ν).map (Function.eval k) = ν k :=
        (measurePreserving_eval ν k).map_eq
      have hνk : ∀ᵐ y ∂ν k, y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        simp [ν]
      rw [← hm] at hνk
      exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Icc).mp hνk
    exact eventually_all.mpr hcoord
  · intro k
    have hm : (Measure.pi ν).map (Function.eval k) = ν k :=
      (measurePreserving_eval ν k).map_eq
    have heq : ∫ x, x k ∂prodBernoulliLaw α = ∫ y : ℝ, y ∂(ν k) := by
      change ∫ x, x k ∂Measure.pi ν = ∫ y : ℝ, id y ∂(ν k)
      rw [← hm]
      exact (integral_map (μ := Measure.pi ν) (f := id)
        (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) k).aemeasurable
        aestronglyMeasurable_id).symm
    rw [heq]
    simp only [ν]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one,
      ENNReal.toReal_ofReal (hα.mem_Icc k).1]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem isBoundedCostLaw_of_isEqualCostLaw {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsEqualCostLaw α μ) : IsBoundedCostLaw α μ :=
  isBoundedCostLaw_iff.mpr ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, fun k ↦ (hμ.integral_eq k).le⟩

private lemma bddAbove_misoAwgnKernel_of_unitCube {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {S : Set (Measure (Fin n → ℝ))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) '' S) := by
  refine ⟨1 / (2 * σ ^ 2), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := (hS μ hμ).1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (channelMutualInfo_misoAwgnKernel_le hh (hS μ hμ).2 hσ)

/-- Boundedness of the image in `ecCapacity`. -/
theorem bddAbove_ecCapacity {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (α : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsEqualCostLaw α μ}) :=
  bddAbove_misoAwgnKernel_of_unitCube hh (S := {μ | IsEqualCostLaw α μ})
    (fun _ (hμ : IsEqualCostLaw α _) ↦ ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc⟩) hσ

/-- Boundedness of the image in `bcCapacity`. -/
theorem bddAbove_bcCapacity {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (α : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsBoundedCostLaw α μ}) :=
  bddAbove_misoAwgnKernel_of_unitCube hh (S := {μ | IsBoundedCostLaw α μ})
    (fun _ (hμ : IsBoundedCostLaw α _) ↦ ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc⟩) hσ

/-- Boundedness of the image in `btaCapacity`. -/
theorem bddAbove_btaCapacity {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h) (αTot : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsTotalAverageLaw n αTot μ}) :=
  bddAbove_misoAwgnKernel_of_unitCube hh (S := {μ | IsTotalAverageLaw n αTot μ})
    (fun _ (hμ : IsTotalAverageLaw n αTot _) ↦ ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc⟩) hσ

theorem ecCapacity_nonneg {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) : 0 ≤ ecCapacity h α σ := by
  rw [ecCapacity_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ ENNReal.toReal_nonneg

theorem bcCapacity_nonneg {n : ℕ} (h α : Fin n → ℝ) (σ : ℝ) : 0 ≤ bcCapacity h α σ := by
  rw [bcCapacity_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ ENNReal.toReal_nonneg

/-- `C_E(h, α, σ) ≤ C_B(h, α, σ)` since equal-cost feasibility implies bounded-cost
feasibility. -/
theorem ecCapacity_le_bcCapacity {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {α : Fin n → ℝ} (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h α σ ≤ bcCapacity h α σ := by
  rw [ecCapacity_def, bcCapacity_def]
  refine csSup_le_csSup (bddAbove_bcCapacity hh α hσ)
    ⟨_, ⟨prodBernoulliLaw α, isEqualCostLaw_prodBernoulliLaw hα, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨μ, isBoundedCostLaw_of_isEqualCostLaw hμ, rfl⟩

/-! ### Reflection Symmetry, Half-Intensity Saturation, and Mergeability -/

private noncomputable def vecOneSub {n : ℕ} : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := 1 - x i
  invFun x i := 1 - x i
  left_inv x := by ext i; ring
  right_inv x := by ext i; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)

private noncomputable def scalarOneSub : ℝ ≃ᵐ ℝ where
  toFun y := 1 - y
  invFun y := 1 - y
  left_inv y := by ring
  right_inv y := by ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma integrable_coord_of_ae_Icc {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x k) μ := by
  refine Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
  filter_upwards [hsupp] with x hx
  rw [Real.norm_of_nonneg (hx k).1]
  exact (hx k).2

private lemma isEqualCostLaw_map_one_sub {n : ℕ} {α : Fin n → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsEqualCostLaw α μ) :
    IsEqualCostLaw (fun i ↦ 1 - α i) (μ.map vecOneSub) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmeas : Measurable (vecOneSub : (Fin n → ℝ) → (Fin n → ℝ)) := vecOneSub.measurable
  rw [isEqualCostLaw_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · refine (ae_map_iff hmeas.aemeasurable (measurableSet_unitCube n)).mpr ?_
    filter_upwards [hμ.ae_mem_Icc] with x hx k
    have hkx := hx k
    exact ⟨sub_nonneg.mpr hkx.2, sub_le_self 1 hkx.1⟩
  · intro k
    rw [integral_map hmeas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
    have heq : (fun x : Fin n → ℝ ↦ vecOneSub x k) = (fun x ↦ 1 - x k) := rfl
    rw [heq, integral_sub (integrable_const 1) (integrable_coord_of_ae_Icc hμ.ae_mem_Icc k),
      integral_const, probReal_univ, smul_eq_mul, mul_one, hμ.integral_eq k]

private lemma channelMutualInfo_map_one_sub {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (σ : ℝ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    channelMutualInfo (μ.map vecOneSub) (misoAwgnKernel h σ) =
      channelMutualInfo μ (misoAwgnKernel h σ) := by
  refine channelMutualInfo_map_equiv vecOneSub scalarOneSub μ
    (misoAwgnKernel h σ) (misoAwgnKernel h σ) fun x ↦ ?_
  rw [misoAwgnKernel_apply, misoAwgnKernel_apply,
    show (scalarOneSub : ℝ → ℝ) = fun y ↦ 1 - y from rfl, gaussianReal_map_const_sub]
  congr 1
  have hsum : ∑ i, h i * (vecOneSub x i) = 1 - ∑ i, h i * x i := by
    simp only [vecOneSub, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk, mul_sub, mul_one,
      Finset.sum_sub_distrib, hh.sum_eq_one]
  exact hsum

/-- Reflection symmetry for EC-OIC: `C_E(h, α, σ) = C_E(h, 1 - α, σ)`
(`eq:symmetry`, `revised_version_black.tex:340-342`). -/
theorem ecCapacity_one_sub {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {α : Fin n → ℝ} (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h α σ = ecCapacity h (fun i ↦ 1 - α i) σ := by
  have hle : ∀ α' : Fin n → ℝ, IsIntensityVector α' →
      ecCapacity h α' σ ≤ ecCapacity h (fun i ↦ 1 - α' i) σ := by
    intro α' hα'
    have hα'' : IsIntensityVector (fun i ↦ 1 - α' i) := isIntensityVector_iff.mpr fun i ↦
      ⟨sub_nonneg.mpr (hα'.mem_Icc i).2, sub_le_self 1 (hα'.mem_Icc i).1⟩
    rw [ecCapacity_def, ecCapacity_def]
    refine csSup_le_csSup (bddAbove_ecCapacity hh _ hσ)
      ⟨_, ⟨prodBernoulliLaw α', isEqualCostLaw_prodBernoulliLaw hα', rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    refine ⟨μ.map vecOneSub, isEqualCostLaw_map_one_sub hμ, ?_⟩
    exact congrArg ENNReal.toReal (channelMutualInfo_map_one_sub hh σ μ)
  have h1 := hle α hα
  have hα_sub : IsIntensityVector (fun i ↦ 1 - α i) := isIntensityVector_iff.mpr fun i ↦
    ⟨sub_nonneg.mpr (hα.mem_Icc i).2, sub_le_self 1 (hα.mem_Icc i).1⟩
  have h2 := hle (fun i ↦ 1 - α i) hα_sub
  have hinv : (fun i ↦ 1 - (1 - α i)) = α := by ext i; ring
  rw [hinv] at h2
  exact le_antisymm h1 h2

/-- Half-intensity saturation for BC-OIC: when `α_k ≥ 1 / 2` for all `k`,
`C_B(h, α, σ) = C_B(h, (1 / 2) 1, σ)` (`eq:12`, `revised_version_black.tex:345-348`). -/
theorem bcCapacity_eq_half_of_ge_half {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {α : Fin n → ℝ} (hα : IsIntensityVector α) (hhalf : ∀ i, 1 / 2 ≤ α i)
    {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ = bcCapacity h (fun _ ↦ 1 / 2) σ := by
  have hhalf_int : IsIntensityVector (fun _ : Fin n ↦ (1 / 2 : ℝ)) :=
    isIntensityVector_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hge : bcCapacity h (fun _ ↦ 1 / 2) σ ≤ bcCapacity h α σ := by
    rw [bcCapacity_def, bcCapacity_def]
    refine csSup_le_csSup (bddAbove_bcCapacity hh α hσ)
      ⟨_, ⟨prodBernoulliLaw (fun _ ↦ 1 / 2),
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hhalf_int), rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, isBoundedCostLaw_iff.mpr
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, fun k ↦ (hμ.integral_le k).trans (hhalf k)⟩, rfl⟩
  have hle : bcCapacity h α σ ≤ bcCapacity h (fun _ ↦ 1 / 2) σ := by
    rw [bcCapacity_def, bcCapacity_def]
    refine csSup_le
      ⟨_, ⟨prodBernoulliLaw α,
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα), rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let μr : Measure (Fin n → ℝ) := μ.map vecOneSub
    have : IsProbabilityMeasure μr :=
      (Measure.isProbabilityMeasure_map_iff vecOneSub.measurable.aemeasurable).mpr inferInstance
    let a : ℝ≥0 := (2⁻¹ : ℝ≥0)
    have ha : a + a = 1 := by ext; norm_num [a]
    let μm : Measure (Fin n → ℝ) := (a : ℝ≥0∞) • μ + (a : ℝ≥0∞) • μr
    have : IsProbabilityMeasure μm := by
      refine ⟨?_⟩
      simp only [μm, add_apply, smul_apply, smul_eq_mul,
        measure_univ, mul_one, ← ENNReal.coe_add, ha, ENNReal.coe_one]
    have hsupp_r : ∀ᵐ x ∂μr, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff vecOneSub.measurable.aemeasurable (measurableSet_unitCube n)).mpr ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx k
      exact ⟨sub_nonneg.mpr (hx k).2, sub_le_self 1 (hx k).1⟩
    have hsupp_m : ∀ᵐ x ∂μm, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      simp only [μm, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
        ae_iff.mp hμ.ae_mem_Icc, ae_iff.mp hsupp_r, or_true, and_self]
    have hmean_m : ∀ k, ∫ x, x k ∂μm ≤ 1 / 2 := fun k ↦ by
      have hint1 : Integrable (fun x : Fin n → ℝ ↦ x k) μ :=
        integrable_coord_of_ae_Icc hμ.ae_mem_Icc k
      have hint2 : Integrable (fun x : Fin n → ℝ ↦ x k) μr :=
        integrable_coord_of_ae_Icc hsupp_r k
      have h1 : ∫ x, x k ∂μr = 1 - ∫ x, x k ∂μ := by
        rw [integral_map vecOneSub.measurable.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable]
        have heq : (fun x : Fin n → ℝ ↦ vecOneSub x k) = (fun x ↦ 1 - x k) := rfl
        rw [heq, integral_sub (integrable_const 1) hint1, integral_const, probReal_univ,
          smul_eq_mul, mul_one]
      have had : ∫ x, x k ∂μm = (a : ℝ) * ∫ x, x k ∂μ + (a : ℝ) * ∫ x, x k ∂μr := by
        simp only [μm]
        rw [integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
          (hint2.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure,
          smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal]
      rw [had, h1]
      have ha_val : (a : ℝ) = 1 / 2 := by norm_num [a]
      rw [ha_val]
      linarith
    have hconc := le_channelMutualInfo_smul_add_smul μ μr (misoAwgnKernel h σ) ha
    have hrefl : channelMutualInfo μr (misoAwgnKernel h σ) =
        channelMutualInfo μ (misoAwgnKernel h σ) := channelMutualInfo_map_one_sub hh σ μ
    rw [hrefl] at hconc
    have hle_mi : channelMutualInfo μ (misoAwgnKernel h σ) ≤
        channelMutualInfo μm (misoAwgnKernel h σ) := by
      calc channelMutualInfo μ (misoAwgnKernel h σ)
          = ((a : ℝ≥0∞) + (a : ℝ≥0∞)) * channelMutualInfo μ (misoAwgnKernel h σ) := by
              rw [← ENNReal.coe_add, ha, ENNReal.coe_one, one_mul]
        _ = (a : ℝ≥0∞) * channelMutualInfo μ (misoAwgnKernel h σ) +
              (a : ℝ≥0∞) * channelMutualInfo μ (misoAwgnKernel h σ) := by ring
        _ ≤ channelMutualInfo μm (misoAwgnKernel h σ) := hconc
    have hfin_m : channelMutualInfo μm (misoAwgnKernel h σ) ≠ ⊤ :=
      ((channelMutualInfo_misoAwgnKernel_le hh hsupp_m hσ).trans_lt ENNReal.ofReal_lt_top).ne
    refine (ENNReal.toReal_mono hfin_m hle_mi).trans (le_csSup
      (bddAbove_bcCapacity hh (fun _ ↦ 1 / 2) hσ) ?_)
    exact ⟨μm, isBoundedCostLaw_iff.mpr ⟨inferInstance, hsupp_m, hmean_m⟩, rfl⟩
  exact le_antisymm hle hge

private lemma isGainVector_mergeGain {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : IsGainVector h)
    (i : Fin n) : IsGainVector (mergeGain h i) := by
  rw [isGainVector_iff]
  constructor
  · intro j
    rw [mergeGain_apply]
    split_ifs
    · exact hh.pos j.castSucc
    · exact add_pos (hh.pos i.castSucc) (hh.pos i.succ)
    · exact hh.pos j.succ
  · have hsum : ∑ j : Fin n, mergeGain h i j = ∑ k : Fin (n + 1), h k := by
      have hsplit := Fin.sum_univ_succAbove h i.castSucc
      have h2 : ∑ j : Fin n, mergeGain h i j =
          h i.castSucc + ∑ j : Fin n, h (i.castSucc.succAbove j) := by
        have hdecomp : ∑ j : Fin n, mergeGain h i j =
            mergeGain h i i + ∑ j ∈ Finset.univ.erase i, mergeGain h i j :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        have hdecomp2 : ∑ j : Fin n, h (i.castSucc.succAbove j) =
            h (i.castSucc.succAbove i) +
              ∑ j ∈ Finset.univ.erase i, h (i.castSucc.succAbove j) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        rw [hdecomp, hdecomp2]
        have hi_eq : mergeGain h i i = h i.castSucc + h i.succ := by
          simp [mergeGain_apply]
        have hs_eq : i.castSucc.succAbove i = i.succ := by
          simp [Fin.succAbove]
        rw [hi_eq, hs_eq]
        have hrest : ∑ j ∈ Finset.univ.erase i, mergeGain h i j =
            ∑ j ∈ Finset.univ.erase i, h (i.castSucc.succAbove j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · have hlt' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
            simp [mergeGain_apply, hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
          · exact False.elim (hne rfl)
          · have hle' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
            have hnlt : ¬ j < i := not_lt.mpr hgt.le
            simp [mergeGain_apply, hnlt, hne, Fin.succAbove_of_le_castSucc _ _ hle']
        rw [hrest]
        ring
      rw [h2, ← hsplit]
    rw [hsum, hh.sum_eq_one]

private lemma isIntensityVector_dropCoord {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : IsIntensityVector α) (i : Fin n) : IsIntensityVector (dropCoord α i) := by
  rw [isIntensityVector_iff]
  intro j
  rw [dropCoord_apply]
  exact hα.mem_Icc _

private noncomputable def mergeMap {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Fin n)
    (x : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  if j < i then x j.castSucc
  else if j = i then (h i.castSucc * x i.castSucc + h i.succ * x i.succ) /
    (h i.castSucc + h i.succ)
  else x j.succ

private lemma measurable_mergeMap {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Fin n) :
    Measurable (mergeMap h i) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp [mergeMap]
  split_ifs
  · exact measurable_pi_apply _
  · exact ((measurable_const.mul (measurable_pi_apply i.castSucc)).add
      (measurable_const.mul (measurable_pi_apply i.succ))).div_const _
  · exact measurable_pi_apply _

private def repeatMap {n : ℕ} (i : Fin n) (y : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if hk : (k : ℕ) < (i : ℕ) then y ⟨k, lt_trans hk i.isLt⟩
  else if (k : ℕ) = (i : ℕ) ∨ (k : ℕ) = (i : ℕ) + 1 then y i
  else y ⟨(k : ℕ) - 1, by omega⟩

private lemma measurable_repeatMap {n : ℕ} (i : Fin n) : Measurable (repeatMap i) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  dsimp [repeatMap]
  split_ifs <;> exact measurable_pi_apply _

private lemma mergeMap_dot_eq {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : ∀ k, 0 < h k) (i : Fin n)
    (x : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, mergeGain h i j * mergeMap h i x j = ∑ k : Fin (n + 1), h k * x k := by
  have hsplit := Fin.sum_univ_succAbove (fun k ↦ h k * x k) i.castSucc
  rw [hsplit]
  have hdecomp : ∑ j : Fin n, mergeGain h i j * mergeMap h i x j =
      mergeGain h i i * mergeMap h i x i +
        ∑ j ∈ Finset.univ.erase i, mergeGain h i j * mergeMap h i x j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hdecomp2 : ∑ j : Fin n, h (i.castSucc.succAbove j) * x (i.castSucc.succAbove j) =
      h (i.castSucc.succAbove i) * x (i.castSucc.succAbove i) +
        ∑ j ∈ Finset.univ.erase i, h (i.castSucc.succAbove j) * x (i.castSucc.succAbove j) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hdecomp, hdecomp2]
  have hi_ne : h i.castSucc + h i.succ ≠ 0 := (add_pos (hh i.castSucc) (hh i.succ)).ne'
  have hi_term : mergeGain h i i * mergeMap h i x i =
      h i.castSucc * x i.castSucc + h i.succ * x i.succ := by
    simp [mergeGain_apply, mergeMap, mul_div_cancel₀ _ hi_ne]
  have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
  have hrest : ∑ j ∈ Finset.univ.erase i, mergeGain h i j * mergeMap h i x j =
      ∑ j ∈ Finset.univ.erase i, h (i.castSucc.succAbove j) * x (i.castSucc.succAbove j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hlt' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      simp [mergeGain_apply, mergeMap, hlt, Fin.succAbove_of_castSucc_lt _ _ hlt']
    · exact False.elim (hne rfl)
    · have hle' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
      have hnlt : ¬ j < i := not_lt.mpr hgt.le
      simp [mergeGain_apply, mergeMap, hne, hnlt, Fin.succAbove_of_le_castSucc _ _ hle']
  rw [hi_term, hs_eq, hrest]
  ring

private lemma repeatMap_coord_lt {n : ℕ} (i j : Fin n) (hji : j < i) (y : Fin n → ℝ) :
    repeatMap i y j.castSucc = y j := by
  unfold repeatMap
  split_ifs with h1 <;> [rfl; exact False.elim (h1 hji); exact False.elim (h1 hji)]

private lemma repeatMap_coord_eq_cast {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    repeatMap i y i.castSucc = y i := by
  simp [repeatMap]

private lemma repeatMap_coord_eq_succ {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    repeatMap i y i.succ = y i := by
  simp [repeatMap]

private lemma repeatMap_coord_gt {n : ℕ} (i j : Fin n) (hij : i < j) (y : Fin n → ℝ) :
    repeatMap i y j.succ = y j := by
  have hij' : (i : ℕ) < (j : ℕ) := hij
  unfold repeatMap
  split_ifs with h1 h2
  · exfalso; simp only [Fin.val_succ] at h1; omega
  · exfalso; simp only [Fin.val_succ] at h2; omega
  · rfl

private lemma repeatMap_dot_eq {n : ℕ} (h : Fin (n + 1) → ℝ) (i : Fin n) (y : Fin n → ℝ) :
    ∑ k : Fin (n + 1), h k * repeatMap i y k = ∑ j : Fin n, mergeGain h i j * y j := by
  have hsplit := Fin.sum_univ_succAbove (fun k ↦ h k * repeatMap i y k) i.castSucc
  rw [hsplit]
  have hdecomp : ∑ j : Fin n, mergeGain h i j * y j =
      mergeGain h i i * y i + ∑ j ∈ Finset.univ.erase i, mergeGain h i j * y j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hdecomp2 : ∑ j : Fin n, h (i.castSucc.succAbove j) *
        repeatMap i y (i.castSucc.succAbove j) =
      h (i.castSucc.succAbove i) * repeatMap i y (i.castSucc.succAbove i) +
        ∑ j ∈ Finset.univ.erase i,
          h (i.castSucc.succAbove j) * repeatMap i y (i.castSucc.succAbove j) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hdecomp, hdecomp2]
  have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
  have hrest : ∑ j ∈ Finset.univ.erase i,
        h (i.castSucc.succAbove j) * repeatMap i y (i.castSucc.succAbove j) =
      ∑ j ∈ Finset.univ.erase i, mergeGain h i j * y j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hlt' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt', repeatMap_coord_lt i j hlt]
      simp [mergeGain_apply, hlt]
    · exact False.elim (hne rfl)
    · have hle' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
      have hnlt : ¬ j < i := not_lt.mpr hgt.le
      rw [Fin.succAbove_of_le_castSucc _ _ hle', repeatMap_coord_gt i j hgt]
      simp [mergeGain_apply, hne, hnlt]
  rw [hs_eq, repeatMap_coord_eq_cast, repeatMap_coord_eq_succ, hrest]
  simp only [mergeGain_apply, lt_self_iff_false, ↓reduceIte]
  ring

/-- Antenna mergeability for the EC-OIC: if `α_i = α_{i+1}`, merging transmitters `i` and `i+1`
leaves `C_E` unchanged (`lemma:mergeability`, `revised_version_black.tex:351-359`). -/
theorem ecCapacity_merge {n : ℕ} {h α : Fin (n + 1) → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) (i : Fin n)
    (heq : α i.castSucc = α i.succ) :
    ecCapacity h α σ = ecCapacity (mergeGain h i) (dropCoord α i) σ := by
  have hh' := isGainVector_mergeGain hh i
  have hα' := isIntensityVector_dropCoord hα i
  rw [ecCapacity_def, ecCapacity_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le_csSup (bddAbove_ecCapacity hh' _ hσ)
      ⟨_, ⟨prodBernoulliLaw α, isEqualCostLaw_prodBernoulliLaw hα, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let μ' : Measure (Fin n → ℝ) := μ.map (mergeMap h i)
    have hmeas : Measurable (mergeMap h i) := measurable_mergeMap h i
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hsupp' : ∀ᵐ y ∂μ', ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas.aemeasurable (measurableSet_unitCube n)).mpr ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx j
      dsimp [mergeMap]
      split_ifs
      · exact hx j.castSucc
      · have hpos : 0 < h i.castSucc + h i.succ := add_pos (hh.pos i.castSucc) (hh.pos i.succ)
        constructor
        · exact div_nonneg (add_nonneg (mul_nonneg (hh.pos i.castSucc).le (hx i.castSucc).1)
            (mul_nonneg (hh.pos i.succ).le (hx i.succ).1)) hpos.le
        · rw [div_le_one hpos]
          linarith [mul_le_mul_of_nonneg_left (hx i.castSucc).2 (hh.pos i.castSucc).le,
            mul_le_mul_of_nonneg_left (hx i.succ).2 (hh.pos i.succ).le]
      · exact hx j.succ
    have hmean' : ∀ j, ∫ y, y j ∂μ' = dropCoord α i j := fun j ↦ by
      rw [integral_map hmeas.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
      have hint_cast := integrable_coord_of_ae_Icc hμ.ae_mem_Icc i.castSucc
      have hint_succ := integrable_coord_of_ae_Icc hμ.ae_mem_Icc i.succ
      dsimp [mergeMap]
      rcases lt_trichotomy j i with hlt | hji | hgt
      · simp only [hlt, ↓reduceIte, dropCoord_apply,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
          hμ.integral_eq]
      · simp only [hji, lt_self_iff_false, ↓reduceIte, dropCoord_apply]
        have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
        rw [hs_eq]
        have heq_fn : (fun x : Fin (n + 1) → ℝ ↦
            (h i.castSucc * x i.castSucc + h i.succ * x i.succ) /
              (h i.castSucc + h i.succ)) =
            fun x ↦ (h i.castSucc / (h i.castSucc + h i.succ)) * x i.castSucc +
              (h i.succ / (h i.castSucc + h i.succ)) * x i.succ := by
          ext x; ring
        rw [heq_fn, integral_add (hint_cast.const_mul _) (hint_succ.const_mul _),
          integral_const_mul, integral_const_mul, hμ.integral_eq, hμ.integral_eq, ← heq]
        have hpos : h i.castSucc + h i.succ ≠ 0 := (add_pos (hh.pos i.castSucc) (hh.pos i.succ)).ne'
        field_simp [hpos]
      · have hne : j ≠ i := hgt.ne'
        have hnlt : ¬ j < i := not_lt.mpr hgt.le
        have hle' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
        simp only [hnlt, hne, ↓reduceIte, dropCoord_apply,
          Fin.succAbove_of_le_castSucc _ _ hle', hμ.integral_eq]
    have hmi : channelMutualInfo μ' (misoAwgnKernel (mergeGain h i) σ) =
        channelMutualInfo μ (misoAwgnKernel h σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      have hdot : Measurable fun y : Fin n → ℝ ↦ ∑ j, mergeGain h i j * y j :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hmap : μ'.map (fun y ↦ ∑ j, mergeGain h i j * y j) =
          μ.map (fun x ↦ ∑ k, h k * x k) := by
        change (μ.map (mergeMap h i)).map (fun y ↦ ∑ j, mergeGain h i j * y j) = _
        rw [Measure.map_map hdot hmeas]
        congr 1; ext x; exact mergeMap_dot_eq hh.pos i x
      rw [hmap]
    exact ⟨μ', isEqualCostLaw_iff.mpr ⟨inferInstance, hsupp', hmean'⟩,
      congrArg ENNReal.toReal hmi⟩
  · refine csSup_le_csSup (bddAbove_ecCapacity hh α hσ)
      ⟨_, ⟨prodBernoulliLaw (dropCoord α i), isEqualCostLaw_prodBernoulliLaw hα', rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ : Measure (Fin (n + 1) → ℝ) := ν.map (repeatMap i)
    have hmeas : Measurable (repeatMap i) := measurable_repeatMap i
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas.aemeasurable (measurableSet_unitCube (n + 1))).mpr ?_
      filter_upwards [hν.ae_mem_Icc] with y hy k
      dsimp [repeatMap]
      split_ifs <;> exact hy _
    have hmean : ∀ k, ∫ x, x k ∂μ = α k := fun k ↦ by
      rw [integral_map hmeas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      by_cases hlt : (k : ℕ) < (i : ℕ)
      · have hk_eq : (⟨(k : ℕ), lt_trans hlt i.isLt⟩ : Fin n).castSucc = k := by
          ext; rfl
        have h1 := hν.integral_eq ⟨(k : ℕ), lt_trans hlt i.isLt⟩
        rw [dropCoord_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_castSucc_iff.mpr hlt), hk_eq] at h1
        dsimp [repeatMap]
        simpa [hlt] using h1
      · by_cases h0 : (k : ℕ) = (i : ℕ)
        · have hk_eq : k = i.castSucc := by ext; exact h0
          have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
          have h1 := hν.integral_eq i
          rw [dropCoord_apply, hs_eq, ← heq, ← hk_eq] at h1
          dsimp [repeatMap]
          simpa [hlt, h0] using h1
        · by_cases h1 : (k : ℕ) = (i : ℕ) + 1
          · have hk_eq : k = i.succ := by ext; exact h1
            have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
            have h2 := hν.integral_eq i
            rw [dropCoord_apply, hs_eq, ← hk_eq] at h2
            dsimp [repeatMap]
            simpa [hlt, h0, h1] using h2
          · have hgt : i < ⟨(k : ℕ) - 1, by omega⟩ := by simp [Fin.lt_def]; omega
            have hle' : i.castSucc ≤ (⟨(k : ℕ) - 1, by omega⟩ : Fin n).castSucc :=
              Fin.castSucc_le_castSucc_iff.mpr hgt.le
            have hk_eq : (⟨(k : ℕ) - 1, by omega⟩ : Fin n).succ = k := by ext; simp; omega
            have h2 := hν.integral_eq ⟨(k : ℕ) - 1, by omega⟩
            rw [dropCoord_apply, Fin.succAbove_of_le_castSucc _ _ hle', hk_eq] at h2
            dsimp [repeatMap]
            simpa [hlt, h0, h1] using h2
    have hmi : channelMutualInfo μ (misoAwgnKernel h σ) =
        channelMutualInfo ν (misoAwgnKernel (mergeGain h i) σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      have hdot : Measurable fun x : Fin (n + 1) → ℝ ↦ ∑ k, h k * x k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      have hmap : μ.map (fun x ↦ ∑ k, h k * x k) =
          ν.map (fun y ↦ ∑ j, mergeGain h i j * y j) := by
        change (ν.map (repeatMap i)).map (fun x ↦ ∑ k, h k * x k) = _
        rw [Measure.map_map hdot hmeas]
        congr 1; ext y; exact repeatMap_dot_eq h i y
      rw [hmap]
    exact ⟨μ, isEqualCostLaw_iff.mpr ⟨inferInstance, hsupp, hmean⟩,
      congrArg ENNReal.toReal hmi⟩

/-- Antenna mergeability for the BC-OIC (`lemma:mergeability`,
`revised_version_black.tex:351-359`). -/
theorem bcCapacity_merge {n : ℕ} {h α : Fin (n + 1) → ℝ} (hh : IsGainVector h)
    (hα : IsIntensityVector α) {σ : ℝ} (hσ : 0 < σ) (i : Fin n)
    (heq : α i.castSucc = α i.succ) :
    bcCapacity h α σ = bcCapacity (mergeGain h i) (dropCoord α i) σ := by
  have hh' := isGainVector_mergeGain hh i
  have hα' := isIntensityVector_dropCoord hα i
  rw [bcCapacity_def, bcCapacity_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le_csSup (bddAbove_bcCapacity hh' _ hσ)
      ⟨_, ⟨prodBernoulliLaw α,
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα), rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let μ' : Measure (Fin n → ℝ) := μ.map (mergeMap h i)
    have hmeas : Measurable (mergeMap h i) := measurable_mergeMap h i
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hsupp' : ∀ᵐ y ∂μ', ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas.aemeasurable (measurableSet_unitCube n)).mpr ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx j
      dsimp [mergeMap]
      split_ifs
      · exact hx j.castSucc
      · have hpos : 0 < h i.castSucc + h i.succ := add_pos (hh.pos i.castSucc) (hh.pos i.succ)
        constructor
        · exact div_nonneg (add_nonneg (mul_nonneg (hh.pos i.castSucc).le (hx i.castSucc).1)
            (mul_nonneg (hh.pos i.succ).le (hx i.succ).1)) hpos.le
        · rw [div_le_one hpos]
          linarith [mul_le_mul_of_nonneg_left (hx i.castSucc).2 (hh.pos i.castSucc).le,
            mul_le_mul_of_nonneg_left (hx i.succ).2 (hh.pos i.succ).le]
      · exact hx j.succ
    have hmean' : ∀ j, ∫ y, y j ∂μ' ≤ dropCoord α i j := fun j ↦ by
      rw [integral_map hmeas.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
      have hint_cast := integrable_coord_of_ae_Icc hμ.ae_mem_Icc i.castSucc
      have hint_succ := integrable_coord_of_ae_Icc hμ.ae_mem_Icc i.succ
      dsimp [mergeMap]
      rcases lt_trichotomy j i with hlt | hji | hgt
      · simp only [hlt, ↓reduceIte, dropCoord_apply,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
        exact hμ.integral_le j.castSucc
      · simp only [hji, lt_self_iff_false, ↓reduceIte, dropCoord_apply]
        have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
        rw [hs_eq]
        have heq_fn : (fun x : Fin (n + 1) → ℝ ↦
            (h i.castSucc * x i.castSucc + h i.succ * x i.succ) /
              (h i.castSucc + h i.succ)) =
            fun x ↦ (h i.castSucc / (h i.castSucc + h i.succ)) * x i.castSucc +
              (h i.succ / (h i.castSucc + h i.succ)) * x i.succ := by
          ext x; ring
        rw [heq_fn, integral_add (hint_cast.const_mul _) (hint_succ.const_mul _),
          integral_const_mul, integral_const_mul]
        have hpos : 0 < h i.castSucc + h i.succ := add_pos (hh.pos i.castSucc) (hh.pos i.succ)
        calc (h i.castSucc / (h i.castSucc + h i.succ)) * ∫ x, x i.castSucc ∂μ +
              (h i.succ / (h i.castSucc + h i.succ)) * ∫ x, x i.succ ∂μ
            ≤ (h i.castSucc / (h i.castSucc + h i.succ)) * α i.castSucc +
              (h i.succ / (h i.castSucc + h i.succ)) * α i.succ := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hμ.integral_le _) ?_)
                (mul_le_mul_of_nonneg_left (hμ.integral_le _) ?_) <;>
                exact div_nonneg (hh.pos _).le hpos.le
          _ = α i.succ := by rw [heq]; field_simp [hpos.ne']
      · have hne : j ≠ i := hgt.ne'
        have hnlt : ¬ j < i := not_lt.mpr hgt.le
        have hle' : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
        simp only [hnlt, hne, ↓reduceIte, dropCoord_apply, Fin.succAbove_of_le_castSucc _ _ hle']
        exact hμ.integral_le j.succ
    have hmi : channelMutualInfo μ' (misoAwgnKernel (mergeGain h i) σ) =
        channelMutualInfo μ (misoAwgnKernel h σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      have hdot : Measurable fun y : Fin n → ℝ ↦ ∑ j, mergeGain h i j * y j :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hmap : μ'.map (fun y ↦ ∑ j, mergeGain h i j * y j) =
          μ.map (fun x ↦ ∑ k, h k * x k) := by
        change (μ.map (mergeMap h i)).map (fun y ↦ ∑ j, mergeGain h i j * y j) = _
        rw [Measure.map_map hdot hmeas]
        congr 1; ext x; exact mergeMap_dot_eq hh.pos i x
      rw [hmap]
    exact ⟨μ', isBoundedCostLaw_iff.mpr ⟨inferInstance, hsupp', hmean'⟩,
      congrArg ENNReal.toReal hmi⟩
  · refine csSup_le_csSup (bddAbove_bcCapacity hh α hσ)
      ⟨_, ⟨prodBernoulliLaw (dropCoord α i),
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα'), rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ : Measure (Fin (n + 1) → ℝ) := ν.map (repeatMap i)
    have hmeas : Measurable (repeatMap i) := measurable_repeatMap i
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hmeas.aemeasurable (measurableSet_unitCube (n + 1))).mpr ?_
      filter_upwards [hν.ae_mem_Icc] with y hy k
      dsimp [repeatMap]
      split_ifs <;> exact hy _
    have hmean : ∀ k, ∫ x, x k ∂μ ≤ α k := fun k ↦ by
      rw [integral_map hmeas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      by_cases hlt : (k : ℕ) < (i : ℕ)
      · have hk_eq : (⟨(k : ℕ), lt_trans hlt i.isLt⟩ : Fin n).castSucc = k := by ext; rfl
        have h1 := hν.integral_le ⟨(k : ℕ), lt_trans hlt i.isLt⟩
        rw [dropCoord_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_castSucc_iff.mpr hlt), hk_eq] at h1
        dsimp [repeatMap]
        simpa [hlt] using h1
      · by_cases h0 : (k : ℕ) = (i : ℕ)
        · have hk_eq : k = i.castSucc := by ext; exact h0
          have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
          have h1 := hν.integral_le i
          rw [dropCoord_apply, hs_eq, ← heq, ← hk_eq] at h1
          dsimp [repeatMap]
          simpa [hlt, h0] using h1
        · by_cases h1 : (k : ℕ) = (i : ℕ) + 1
          · have hk_eq : k = i.succ := by ext; exact h1
            have hs_eq : i.castSucc.succAbove i = i.succ := by simp [Fin.succAbove]
            have h2 := hν.integral_le i
            rw [dropCoord_apply, hs_eq, ← hk_eq] at h2
            dsimp [repeatMap]
            simpa [hlt, h0, h1] using h2
          · have hgt : i < ⟨(k : ℕ) - 1, by omega⟩ := by simp [Fin.lt_def]; omega
            have hle' : i.castSucc ≤ (⟨(k : ℕ) - 1, by omega⟩ : Fin n).castSucc :=
              Fin.castSucc_le_castSucc_iff.mpr hgt.le
            have hk_eq : (⟨(k : ℕ) - 1, by omega⟩ : Fin n).succ = k := by ext; simp; omega
            have h2 := hν.integral_le ⟨(k : ℕ) - 1, by omega⟩
            rw [dropCoord_apply, Fin.succAbove_of_le_castSucc _ _ hle', hk_eq] at h2
            dsimp [repeatMap]
            simpa [hlt, h0, h1] using h2
    have hmi : channelMutualInfo μ (misoAwgnKernel h σ) =
        channelMutualInfo ν (misoAwgnKernel (mergeGain h i) σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      have hdot : Measurable fun x : Fin (n + 1) → ℝ ↦ ∑ k, h k * x k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      have hmap : μ.map (fun x ↦ ∑ k, h k * x k) =
          ν.map (fun y ↦ ∑ j, mergeGain h i j * y j) := by
        change (ν.map (repeatMap i)).map (fun x ↦ ∑ k, h k * x k) = _
        rw [Measure.map_map hdot hmeas]
        congr 1; ext y; exact repeatMap_dot_eq h i y
      rw [hmap]
    exact ⟨μ, isBoundedCostLaw_iff.mpr ⟨inferInstance, hsupp, hmean⟩,
      congrArg ENNReal.toReal hmi⟩

/-! ### Unnormalized Parameter Scale Invariance (`Remark`, lines 381-383) -/

/-- Unnormalized parameter normalization: for positive peak intensities `A : Fin n → ℝ`,
positive channel gains `hTilde : Fin n → ℝ`, average-to-peak ratios `α : Fin n → ℝ`, and
noise standard deviation `σTilde > 0`, the unnormalized EC-OIC (and BC-OIC) mutual information
suprema equal `ecCapacity h α σ` (and `bcCapacity h α σ`) where `h_k = hTilde_k A_k / D` and
`σ = σTilde / D` with `D = ∑ i, hTilde_i A_i` (`Remark`, `revised_version_black.tex:381-383`). -/
theorem unnormalized_capacity_eq {n : ℕ} (hn : 0 < n) {A hTilde α : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hhTilde : ∀ i, 0 < hTilde i) (_ : IsIntensityVector α)
    {σTilde : ℝ} (_ : 0 < σTilde) :
    let D : ℝ := ∑ i, hTilde i * A i
    let h : Fin n → ℝ := fun i ↦ hTilde i * A i / D
    let σ : ℝ := σTilde / D
    sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel hTilde σTilde)).toReal) ''
        {μ : Measure (Fin n → ℝ) | IsProbabilityMeasure μ ∧
          (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧ ∀ k, ∫ x, x k ∂μ = α k * A k}) =
        ecCapacity h α σ ∧
      sSup ((fun μ ↦ (channelMutualInfo μ (misoAwgnKernel hTilde σTilde)).toReal) ''
        {μ : Measure (Fin n → ℝ) | IsProbabilityMeasure μ ∧
          (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧ ∀ k, ∫ x, x k ∂μ ≤ α k * A k}) =
        bcCapacity h α σ := by
  intro D h σ
  have hD : 0 < D := Finset.sum_pos (fun i _ ↦ mul_pos (hhTilde i) (hA i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hm_to : Measurable fun (x : Fin n → ℝ) (k : Fin n) ↦ x k / A k :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).div measurable_const
  have hm_inv : Measurable fun (y : Fin n → ℝ) (k : Fin n) ↦ A k * y k :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
  let eX_eq : (Fin n → ℝ) ≃ (Fin n → ℝ) :=
    { toFun := fun x k ↦ x k / A k
      invFun := fun y k ↦ A k * y k
      left_inv := fun x ↦ by ext k; exact mul_div_cancel₀ _ (hA k).ne'
      right_inv := fun y ↦ by ext k; exact mul_div_cancel_left₀ _ (hA k).ne' }
  let eX : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv := eX_eq
      measurable_toFun := hm_to
      measurable_invFun := hm_inv }
  let eY_eq : ℝ ≃ ℝ :=
    { toFun := fun y ↦ y / D
      invFun := fun y ↦ D * y
      left_inv := fun y ↦ by field_simp [hD.ne']
      right_inv := fun y ↦ by field_simp [hD.ne'] }
  let eY : ℝ ≃ᵐ ℝ :=
    { toEquiv := eY_eq
      measurable_toFun := measurable_id.div_const D
      measurable_invFun := measurable_const.mul measurable_id }
  have hmi : ∀ (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ],
      channelMutualInfo (μ.map eX) (misoAwgnKernel h σ) =
        channelMutualInfo μ (misoAwgnKernel hTilde σTilde) := fun μ _ ↦ by
    refine channelMutualInfo_map_equiv eX eY μ (misoAwgnKernel hTilde σTilde)
      (misoAwgnKernel h σ) fun x ↦ ?_
    rw [misoAwgnKernel_apply, misoAwgnKernel_apply]
    change gaussianReal (∑ i, h i * (x i / A i)) (σ ^ 2).toNNReal =
      (gaussianReal (∑ i, hTilde i * x i) (σTilde ^ 2).toNNReal).map (· / D)
    rw [gaussianReal_map_div_const]
    congr 1
    · simp only [h]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAi : A i ≠ 0 := (hA i).ne'
      field_simp [hAi, hD.ne']
    · ext
      rw [Real.coe_toNNReal _ (sq_nonneg σ)]
      simp only [NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg σTilde),
        NNReal.coe_mk, σ, div_pow]
  have heq_ec : (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel hTilde σTilde)).toReal) ''
      {μ : Measure (Fin n → ℝ) | IsProbabilityMeasure μ ∧
        (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧ ∀ k, ∫ x, x k ∂μ = α k * A k} =
      (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
        {μ | IsEqualCostLaw α μ} := by
    ext r
    constructor
    · rintro ⟨μ, ⟨hprob, hsupp, hmean⟩, rfl⟩
      have : IsProbabilityMeasure μ := hprob
      refine ⟨μ.map eX, isEqualCostLaw_iff.mpr
        ⟨(Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr
          inferInstance, ?_, ?_⟩,
        congrArg ENNReal.toReal (hmi μ)⟩
      · refine (ae_map_iff eX.measurable.aemeasurable (measurableSet_unitCube n)).mpr ?_
        filter_upwards [hsupp] with x hx k
        change x k / A k ∈ Set.Icc 0 1
        exact ⟨div_nonneg (hx k).1 (hA k).le, (div_le_one (hA k)).mpr (hx k).2⟩
      · intro k
        rw [integral_map eX.measurable.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
        change ∫ x, x k / A k ∂μ = α k
        rw [integral_div, hmean k, mul_div_cancel_right₀ _ (hA k).ne']
    · rintro ⟨ν, hν, rfl⟩
      have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
      let μ := ν.map eX.symm
      have : IsProbabilityMeasure μ :=
        (Measure.isProbabilityMeasure_map_iff eX.symm.measurable.aemeasurable).mpr inferInstance
      refine ⟨μ, ⟨inferInstance, ?_, ?_⟩, ?_⟩
      · refine (ae_map_iff eX.symm.measurable.aemeasurable (measurableSet_box A)).mpr ?_
        filter_upwards [hν.ae_mem_Icc] with y hy k
        change A k * y k ∈ Set.Icc 0 (A k)
        exact ⟨mul_nonneg (hA k).le (hy k).1, mul_le_of_le_one_right (hA k).le (hy k).2⟩
      · intro k
        rw [integral_map eX.symm.measurable.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable]
        change ∫ y, A k * y k ∂ν = α k * A k
        rw [integral_const_mul, hν.integral_eq k, mul_comm]
      · have heqν : μ.map eX = ν := by
          change (ν.map eX.symm).map eX = ν
          rw [Measure.map_map eX.measurable eX.symm.measurable]
          simp
        have hmi' := hmi μ
        rw [heqν] at hmi'
        exact (congrArg ENNReal.toReal hmi').symm
  have heq_bc : (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel hTilde σTilde)).toReal) ''
      {μ : Measure (Fin n → ℝ) | IsProbabilityMeasure μ ∧
        (∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc 0 (A k)) ∧ ∀ k, ∫ x, x k ∂μ ≤ α k * A k} =
      (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
        {μ | IsBoundedCostLaw α μ} := by
    ext r
    constructor
    · rintro ⟨μ, ⟨hprob, hsupp, hmean⟩, rfl⟩
      have : IsProbabilityMeasure μ := hprob
      refine ⟨μ.map eX, isBoundedCostLaw_iff.mpr
        ⟨(Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr
          inferInstance, ?_, ?_⟩,
        congrArg ENNReal.toReal (hmi μ)⟩
      · refine (ae_map_iff eX.measurable.aemeasurable (measurableSet_unitCube n)).mpr ?_
        filter_upwards [hsupp] with x hx k
        change x k / A k ∈ Set.Icc 0 1
        exact ⟨div_nonneg (hx k).1 (hA k).le, (div_le_one (hA k)).mpr (hx k).2⟩
      · intro k
        rw [integral_map eX.measurable.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
        change ∫ x, x k / A k ∂μ ≤ α k
        rw [integral_div, div_le_iff₀ (hA k)]
        exact hmean k
    · rintro ⟨ν, hν, rfl⟩
      have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
      let μ := ν.map eX.symm
      have : IsProbabilityMeasure μ :=
        (Measure.isProbabilityMeasure_map_iff eX.symm.measurable.aemeasurable).mpr inferInstance
      refine ⟨μ, ⟨inferInstance, ?_, ?_⟩, ?_⟩
      · refine (ae_map_iff eX.symm.measurable.aemeasurable (measurableSet_box A)).mpr ?_
        filter_upwards [hν.ae_mem_Icc] with y hy k
        change A k * y k ∈ Set.Icc 0 (A k)
        exact ⟨mul_nonneg (hA k).le (hy k).1, mul_le_of_le_one_right (hA k).le (hy k).2⟩
      · intro k
        rw [integral_map eX.symm.measurable.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable]
        change ∫ y, A k * y k ∂ν ≤ α k * A k
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hν.integral_le k) (hA k).le).trans_eq (mul_comm _ _)
      · have heqν : μ.map eX = ν := by
          change (ν.map eX.symm).map eX = ν
          rw [Measure.map_map eX.measurable eX.symm.measurable]
          simp
        have hmi' := hmi μ
        rw [heqν] at hmi'
        exact (congrArg ENNReal.toReal hmi').symm
  rw [ecCapacity_def, bcCapacity_def, heq_ec, heq_bc]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2111_11637

end
