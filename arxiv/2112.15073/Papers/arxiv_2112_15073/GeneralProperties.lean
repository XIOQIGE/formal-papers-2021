module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt

/-!
# General Properties of the `μ`-Norm

This module establishes the general properties of the `μ`-norm of a bounded linear operator on
`L²(X, μ)` for a finite measure space `(X, μ)`:

* `μ`-norm of a set projector: `‖π_s‖_μ² = μ.real s`.
* Subpartition monotonicity: `M_χ'(W) ≤ M_χ(W)` whenever `χ'` refines `χ`.
* Triangle inequality and operator-norm continuity: `‖W₁ + W₂‖_μ ≤ ‖W₁‖_μ + ‖W₂‖_μ` and
  `Continuous (muNorm μ)`.
* Koopman operators `U_F` for measure-preserving endomorphisms and automorphisms, the commutation
  identity `U_F ∘ π_ξ = π_{F⁻¹(ξ)} ∘ U_F`, invariance `‖W U_F‖_μ = ‖W‖_μ` and
  `‖U_F⁻¹ W U_F‖_μ = ‖W‖_μ`, and the dynamical cylinder formula for
  `‖π_{Y_n} U_F π_{Y_{n-1}} U_F ⋯ U_F π_{Y_0}‖_μ²`.

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace

section SetProjectorNorm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The squared `μ`-norm of the set projector `π_s` equals `μ.real s`. -/
theorem muNormSq_projSet {s : Set X} (hs : MeasurableSet s) :
    muNormSq μ (projSet μ hs) = μ.real s := by
  refine le_antisymm ?_ ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  · let χ : AEPartition μ Set.univ :=
      { size := 2
        part := fun i ↦ if i = 0 then s else Set.univ \ s
        measurableSet_part := fun i ↦ by
          fin_cases i
          · exact hs
          · exact MeasurableSet.univ.diff hs
        ae_subset := fun _ ↦ by simp
        ae_cover := by
          have hcov : (Set.univ : Set X) \ ⋃ i : Fin 2, (if i = 0 then s else Set.univ \ s) =
              ∅ := by
            ext x
            simp only [mem_sdiff, mem_univ, mem_iUnion, true_and, mem_empty_iff_false,
              iff_false, not_not]
            by_cases hx : x ∈ s
            · exact ⟨0, by simp [hx]⟩
            · exact ⟨1, by simp [hx]⟩
          simp [hcov]
        ae_pairwiseDisjoint := fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · simp
          · simp
          · exact False.elim (hij rfl) }
    refine (muNormSq_le_partitionMeanSq μ χ (projSet μ hs)).trans_eq ?_
    rw [partitionMeanSq_def, Fin.sum_univ_two]
    have h0 : projSet μ hs ∘L projSet μ (χ.measurableSet_part 0) = projSet μ hs := by
      rw [projSet_comp_projSet]
      have hinter : s ∩ χ.part 0 = s := by simp [χ]
      exact projSet_congr_ae μ _ hs (by rw [hinter])
    have h1 : projSet μ hs ∘L projSet μ (χ.measurableSet_part 1) = 0 := by
      rw [projSet_comp_projSet]
      refine projSet_eq_zero_of_measure_zero μ _ ?_
      have hinter : s ∩ χ.part 1 = ∅ := by simp [χ]
      simp [hinter]
    rw [h0, h1, norm_projSet_sq_eq]
    have hp0 : χ.part 0 = s := rfl
    rw [hp0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    split_ifs with hpos
    · ring
    · have hzero : μ s = 0 := le_antisymm (not_lt.1 hpos) zero_le
      simp [measureReal_def, hzero]
  · rw [partitionMeanSq_def]
    have hmeas : ∀ i, MeasurableSet (s ∩ χ.part i) := fun i ↦ hs.inter (χ.measurableSet_part i)
    have hdisj : ∀ i j, i ≠ j → μ ((s ∩ χ.part i) ∩ (s ∩ χ.part j)) = 0 := by
      intro i j hij
      have hsub : (s ∩ χ.part i) ∩ (s ∩ χ.part j) ⊆ χ.part i ∩ χ.part j :=
        fun x hx ↦ ⟨hx.1.2, hx.2.2⟩
      exact measure_mono_null hsub (χ.ae_pairwiseDisjoint i j hij)
    have hUnion : μ (⋃ i, s ∩ χ.part i) = ∑ i, μ (s ∩ χ.part i) :=
      AEPartition.measure_iUnion_eq_sum_of_ae_pairwiseDisjoint hmeas hdisj
    have hs_sub : μ (s \ ⋃ i, s ∩ χ.part i) = 0 := by
      have hsub : s \ (⋃ i, s ∩ χ.part i) ⊆ Set.univ \ ⋃ i, χ.part i := by
        intro x hx
        simp only [mem_sdiff, mem_univ, true_and, mem_iUnion] at hx ⊢
        refine fun hu ↦ hx.2 ?_
        obtain ⟨i, hi⟩ := hu
        exact ⟨i, hx.1, hi⟩
      exact measure_mono_null hsub χ.ae_cover
    have hinter_empty : (⋃ i, s ∩ χ.part i) \ s = ∅ :=
      Set.sdiff_eq_empty.2 (iUnion_subset fun _ ↦ inter_subset_left)
    have hs_eq : μ s = μ (⋃ i, s ∩ χ.part i) :=
      measure_congr (ae_eq_set.mpr ⟨hs_sub, by simp [hinter_empty]⟩)
    have hs_real : μ.real s = ∑ i : Fin χ.size, μ.real (s ∩ χ.part i) := by
      rw [measureReal_def, hs_eq, hUnion, ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _]
      rfl
    rw [hs_real]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [projSet_comp_projSet, norm_projSet_sq_eq]
    split_ifs with hpos
    · rw [mul_one]
      exact measureReal_mono inter_subset_right
    · have hzero : μ (s ∩ χ.part i) = 0 := le_antisymm (not_lt.1 hpos) zero_le
      simp [measureReal_def, hzero]

/-- The square of the `μ`-norm of the set projector `π_s` equals `μ.real s`. -/
theorem muNorm_sq_projSet {s : Set X} (hs : MeasurableSet s) :
    muNorm μ (projSet μ hs) ^ 2 = μ.real s := by
  rw [muNorm_sq, muNormSq_projSet]

/-- The `μ`-norm of the set projector `π_s` equals `√(μ.real s)`. -/
theorem muNorm_projSet {s : Set X} (hs : MeasurableSet s) :
    muNorm μ (projSet μ hs) = Real.sqrt (μ.real s) := by
  rw [muNorm_def, muNormSq_projSet]

end SetProjectorNorm

section Subpartitions

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private lemma sum_measureReal_mul_norm_comp_projSet_sq_le_aux {ι : Type*}
    (s : Finset ι) {Y : Set X} (hY : MeasurableSet Y)
    (p : ι → Set X) (hp : ∀ i, MeasurableSet (p i))
    (hsub : ∀ i ∈ s, μ (p i \ Y) = 0)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (p i ∩ p j) = 0)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ i ∈ s, μ.real (p i) * ‖W ∘L projSet μ (hp i)‖ ^ 2 ≤
      μ.real Y * ‖W ∘L projSet μ hY‖ ^ 2 := by
  have hterm : ∀ i ∈ s,
      μ.real (p i) * ‖W ∘L projSet μ (hp i)‖ ^ 2 ≤
        μ.real (p i) * ‖W ∘L projSet μ hY‖ ^ 2 := by
    intro i hi
    have hnorm : ‖W ∘L projSet μ (hp i)‖ ≤ ‖W ∘L projSet μ hY‖ :=
      norm_comp_projSet_le_of_ae_subset μ W (hp i) hY (hsub i hi)
    have hsq : ‖W ∘L projSet μ (hp i)‖ ^ 2 ≤ ‖W ∘L projSet μ hY‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact mul_le_mul_of_nonneg_left hsq measureReal_nonneg
  have hsum_le : ∑ i ∈ s, μ.real (p i) ≤ μ.real Y := by
    have hUnion : μ (⋃ i : s, p i.1) = ∑ i : s, μ (p i.1) :=
      AEPartition.measure_iUnion_eq_sum_of_ae_pairwiseDisjoint (fun i ↦ hp i.1)
        fun i j hij ↦ hdisj i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h))
    have hUnion_sub : μ ((⋃ i : s, p i.1) \ Y) = 0 := by
      rw [iUnion_sdiff]
      exact measure_iUnion_null fun i ↦ hsub i.1 i.2
    have hle_meas : μ (⋃ i : s, p i.1) ≤ μ Y := by
      have hsub_set : (⋃ i : s, p i.1) ⊆ Y ∪ ((⋃ i : s, p i.1) \ Y) := fun x hx ↦ by
        by_cases hxY : x ∈ Y
        · exact Or.inl hxY
        · exact Or.inr ⟨hx, hxY⟩
      calc
        μ (⋃ i : s, p i.1) ≤ μ (Y ∪ ((⋃ i : s, p i.1) \ Y)) := measure_mono hsub_set
        _ ≤ μ Y + μ ((⋃ i : s, p i.1) \ Y) := measure_union_le _ _
        _ = μ Y := by rw [hUnion_sub, add_zero]
    have hsum_meas : ∑ i ∈ s, μ (p i) ≤ μ Y := by
      rw [← Finset.sum_attach s (fun i ↦ μ (p i))]
      simpa only [Finset.univ_eq_attach] using hUnion.symm.trans_le hle_meas
    calc
      ∑ i ∈ s, μ.real (p i) = (∑ i ∈ s, μ (p i)).toReal :=
        (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _).symm
      _ ≤ μ.real Y := ENNReal.toReal_mono (measure_ne_top μ Y) hsum_meas
  calc
    ∑ i ∈ s, μ.real (p i) * ‖W ∘L projSet μ (hp i)‖ ^ 2
        ≤ ∑ i ∈ s, μ.real (p i) * ‖W ∘L projSet μ hY‖ ^ 2 := Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, μ.real (p i)) * ‖W ∘L projSet μ hY‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ μ.real Y * ‖W ∘L projSet μ hY‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)

/-- Monotonicity of the local quadratic weight over an `AEPartition` of a measurable set `Y`. -/
theorem sum_measureReal_mul_norm_comp_projSet_sq_le {Y : Set X} (hY : MeasurableSet Y)
    (χ : AEPartition μ Y) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ i : Fin χ.size, μ.real (χ.part i) * ‖W ∘L projSet μ (χ.measurableSet_part i)‖ ^ 2 ≤
      μ.real Y * ‖W ∘L projSet μ hY‖ ^ 2 :=
  sum_measureReal_mul_norm_comp_projSet_sq_le_aux μ Finset.univ hY χ.part χ.measurableSet_part
    (fun i _ ↦ χ.ae_subset i) (fun i _ j _ hij ↦ χ.ae_pairwiseDisjoint i j hij) W

/-- If `χ'` is a subpartition of `χ`, then `M_{χ'}(W) ≤ M_χ(W)`. -/
theorem partitionMeanSq_le_of_isSubpartition {χ' χ : AEPartition μ Set.univ}
    (h : χ'.IsSubpartition χ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ' W ≤ partitionMeanSq μ χ W := by
  classical
  choose f hf using (AEPartition.isSubpartition_iff χ' χ).1 h
  rw [partitionMeanSq_def, partitionMeanSq_def]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin χ'.size)) f
    (fun i' ↦ μ.real (χ'.part i') * ‖W ∘L projSet μ (χ'.measurableSet_part i')‖ ^ 2)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine sum_measureReal_mul_norm_comp_projSet_sq_le_aux μ _ (χ.measurableSet_part i)
    χ'.part χ'.measurableSet_part (fun i' hi' ↦ ?_)
    (fun i' _ j' _ hij ↦ χ'.ae_pairwiseDisjoint i' j' hij) W
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
  simpa only [hi'] using hf i'

/-- Common refinement decreases `M_χ(W)` relative to the left factor. -/
theorem partitionMeanSq_refine_le_left (χ κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ (χ.refine κ) W ≤ partitionMeanSq μ χ W :=
  partitionMeanSq_le_of_isSubpartition μ (AEPartition.refine_isSubpartition_left χ κ) W

/-- Common refinement decreases `M_χ(W)` relative to the right factor. -/
theorem partitionMeanSq_refine_le_right (χ κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ (χ.refine κ) W ≤ partitionMeanSq μ κ W :=
  partitionMeanSq_le_of_isSubpartition μ (AEPartition.refine_isSubpartition_right χ κ) W

end Subpartitions

section TriangleAndContinuity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Partitionwise triangle inequality for `√(M_χ(W))`. -/
theorem sqrt_partitionMeanSq_add_le (χ : AEPartition μ Set.univ)
    (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Real.sqrt (partitionMeanSq μ χ (W₁ + W₂)) ≤
      Real.sqrt (partitionMeanSq μ χ W₁) + Real.sqrt (partitionMeanSq μ χ W₂) := by
  let m : Fin χ.size → ℝ := fun i ↦ μ.real (χ.part i)
  let a : Fin χ.size → ℝ := fun i ↦ ‖W₁ ∘L projSet μ (χ.measurableSet_part i)‖
  let b : Fin χ.size → ℝ := fun i ↦ ‖W₂ ∘L projSet μ (χ.measurableSet_part i)‖
  have hle_sum : partitionMeanSq μ χ (W₁ + W₂) ≤
      ∑ i : Fin χ.size, m i * (a i + b i) ^ 2 := by
    rw [partitionMeanSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hadd : (W₁ + W₂) ∘L projSet μ (χ.measurableSet_part i) =
        W₁ ∘L projSet μ (χ.measurableSet_part i) +
          W₂ ∘L projSet μ (χ.measurableSet_part i) :=
      ContinuousLinearMap.add_comp _ _ _
    have hc : ‖(W₁ + W₂) ∘L projSet μ (χ.measurableSet_part i)‖ ≤ a i + b i := by
      rw [hadd]
      exact norm_add_le _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc 2) measureReal_nonneg
  have hcs_sq :
      (∑ i : Fin χ.size, (Real.sqrt (m i) * a i) * (Real.sqrt (m i) * b i)) ^ 2 ≤
        (∑ i : Fin χ.size, (Real.sqrt (m i) * a i) ^ 2) *
          (∑ i : Fin χ.size, (Real.sqrt (m i) * b i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (m i) * a i) (fun i ↦ Real.sqrt (m i) * b i)
  have hsq_a : ∑ i : Fin χ.size, (Real.sqrt (m i) * a i) ^ 2 = partitionMeanSq μ χ W₁ := by
    rw [partitionMeanSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hsq_b : ∑ i : Fin χ.size, (Real.sqrt (m i) * b i) ^ 2 = partitionMeanSq μ χ W₂ := by
    rw [partitionMeanSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hcs : ∑ i : Fin χ.size, m i * (a i * b i) ≤
      Real.sqrt (partitionMeanSq μ χ W₁) * Real.sqrt (partitionMeanSq μ χ W₂) := by
    have hmul_eq : ∑ i : Fin χ.size, m i * (a i * b i) =
        ∑ i : Fin χ.size, (Real.sqrt (m i) * a i) * (Real.sqrt (m i) * b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        m i * (a i * b i) = (Real.sqrt (m i) * Real.sqrt (m i)) * (a i * b i) := by
          rw [Real.mul_self_sqrt measureReal_nonneg]
        _ = (Real.sqrt (m i) * a i) * (Real.sqrt (m i) * b i) := by ring
    rw [hmul_eq, ← Real.sqrt_mul (partitionMeanSq_nonneg μ χ W₁)]
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [hsq_a, hsq_b] using hcs_sq
  have hexpand : ∑ i : Fin χ.size, m i * (a i + b i) ^ 2 =
      partitionMeanSq μ χ W₁ + 2 * (∑ i : Fin χ.size, m i * (a i * b i)) +
        partitionMeanSq μ χ W₂ := by
    simp only [partitionMeanSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change m i * (a i + b i) ^ 2 = m i * a i ^ 2 + 2 * (m i * (a i * b i)) + m i * b i ^ 2
    ring
  have hsq_le : partitionMeanSq μ χ (W₁ + W₂) ≤
      (Real.sqrt (partitionMeanSq μ χ W₁) + Real.sqrt (partitionMeanSq μ χ W₂)) ^ 2 := by
    calc
      partitionMeanSq μ χ (W₁ + W₂) ≤ ∑ i : Fin χ.size, m i * (a i + b i) ^ 2 := hle_sum
      _ = partitionMeanSq μ χ W₁ + 2 * (∑ i : Fin χ.size, m i * (a i * b i)) +
            partitionMeanSq μ χ W₂ := hexpand
      _ ≤ partitionMeanSq μ χ W₁ +
            2 * (Real.sqrt (partitionMeanSq μ χ W₁) * Real.sqrt (partitionMeanSq μ χ W₂)) +
            partitionMeanSq μ χ W₂ := by linarith
      _ = Real.sqrt (partitionMeanSq μ χ W₁) ^ 2 +
            2 * (Real.sqrt (partitionMeanSq μ χ W₁) * Real.sqrt (partitionMeanSq μ χ W₂)) +
            Real.sqrt (partitionMeanSq μ χ W₂) ^ 2 := by
          rw [Real.sq_sqrt (partitionMeanSq_nonneg μ χ W₁),
            Real.sq_sqrt (partitionMeanSq_nonneg μ χ W₂)]
      _ = (Real.sqrt (partitionMeanSq μ χ W₁) + Real.sqrt (partitionMeanSq μ χ W₂)) ^ 2 := by
          ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq_le⟩

/-- Triangle inequality for the `μ`-norm: `‖W₁ + W₂‖_μ ≤ ‖W₁‖_μ + ‖W₂‖_μ`. -/
theorem muNorm_add_le (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (W₁ + W₂) ≤ muNorm μ W₁ + muNorm μ W₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨χ₁, hχ₁⟩ := exists_sqrt_partitionMeanSq_lt μ (W := W₁) (half_pos hε)
  obtain ⟨χ₂, hχ₂⟩ := exists_sqrt_partitionMeanSq_lt μ (W := W₂) (half_pos hε)
  let χ := χ₁.refine χ₂
  have h1 : Real.sqrt (partitionMeanSq μ χ W₁) ≤ Real.sqrt (partitionMeanSq μ χ₁ W₁) :=
    Real.sqrt_le_sqrt (partitionMeanSq_refine_le_left μ χ₁ χ₂ W₁)
  have h2 : Real.sqrt (partitionMeanSq μ χ W₂) ≤ Real.sqrt (partitionMeanSq μ χ₂ W₂) :=
    Real.sqrt_le_sqrt (partitionMeanSq_refine_le_right μ χ₁ χ₂ W₂)
  calc
    muNorm μ (W₁ + W₂) ≤ Real.sqrt (partitionMeanSq μ χ (W₁ + W₂)) :=
      muNorm_le_sqrt_partitionMeanSq μ χ (W₁ + W₂)
    _ ≤ Real.sqrt (partitionMeanSq μ χ W₁) + Real.sqrt (partitionMeanSq μ χ W₂) :=
      sqrt_partitionMeanSq_add_le μ χ W₁ W₂
    _ ≤ Real.sqrt (partitionMeanSq μ χ₁ W₁) + Real.sqrt (partitionMeanSq μ χ₂ W₂) :=
      add_le_add h1 h2
    _ < (muNorm μ W₁ + ε / 2) + (muNorm μ W₂ + ε / 2) := add_lt_add hχ₁ hχ₂
    _ = muNorm μ W₁ + muNorm μ W₂ + ε := by ring

/-- Reverse triangle inequality for the `μ`-norm. -/
theorem abs_muNorm_sub_muNorm_le_muNorm (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    |muNorm μ W₂ - muNorm μ W₁| ≤ muNorm μ (W₂ - W₁) := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h := muNorm_add_le μ (W₂ - W₁) W₁
    rw [sub_add_cancel] at h
    linarith
  · have h := muNorm_add_le μ (W₁ - W₂) W₂
    rw [sub_add_cancel, ← neg_sub W₂ W₁, muNorm_neg] at h
    linarith

/-- Lipschitz bound for the `μ`-norm in terms of the `L²` operator norm on finite measure
spaces. -/
theorem abs_muNorm_sub_muNorm_le_sqrt_measure_mul (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    |muNorm μ W₂ - muNorm μ W₁| ≤ Real.sqrt (μ.real Set.univ) * ‖W₂ - W₁‖ :=
  (abs_muNorm_sub_muNorm_le_muNorm μ W₁ W₂).trans
    (muNorm_le_sqrt_measure_mul_opNorm μ (W₂ - W₁))

/-- On a probability space, the `μ`-norm is `1`-Lipschitz in the `L²` operator norm. -/
theorem abs_muNorm_sub_muNorm_le [IsProbabilityMeasure μ]
    (W₁ W₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    |muNorm μ W₂ - muNorm μ W₁| ≤ ‖W₂ - W₁‖ :=
  (abs_muNorm_sub_muNorm_le_muNorm μ W₁ W₂).trans (muNorm_le_opNorm μ (W₂ - W₁))

/-- The `μ`-norm is continuous in the `L²` operator-norm topology. -/
theorem continuous_muNorm : Continuous (muNorm μ) := by
  refine Metric.continuous_iff.2 fun W₁ ε hε ↦ ?_
  let C : ℝ := Real.sqrt (μ.real Set.univ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun {W₂} hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc
    |muNorm μ W₂ - muNorm μ W₁| ≤ Real.sqrt (μ.real Set.univ) * ‖W₂ - W₁‖ :=
      abs_muNorm_sub_muNorm_le_sqrt_measure_mul μ W₁ W₂
    _ ≤ C * ‖W₂ - W₁‖ := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end TriangleAndContinuity

section Koopman

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The Koopman isometry `U_F : f ↦ f ∘ F` on `L²(X, μ)` induced by a measure-preserving
endomorphism `F : X → X`. -/
def koopman {F : X → X} (hF : MeasurePreserving F μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ F hF

theorem koopman_def {F : X → X} (hF : MeasurePreserving F μ μ) :
    koopman μ hF = Lp.compMeasurePreservingₗᵢ ℂ F hF := by
  rw [koopman]

@[simp]
theorem koopman_apply {F : X → X} (hF : MeasurePreserving F μ μ) (f : Lp ℂ 2 μ) :
    koopman μ hF f = Lp.compMeasurePreserving F hF f := by
  rw [koopman_def, Lp.compMeasurePreservingₗᵢ_apply]

/-- Almost-everywhere representative of `U_F f = f ∘ F`. -/
theorem koopman_coeFn_ae {F : X → X} (hF : MeasurePreserving F μ μ) (f : Lp ℂ 2 μ) :
    koopman μ hF f =ᵐ[μ] f ∘ F := by
  rw [koopman_apply]
  exact Lp.coeFn_compMeasurePreserving f hF

/-- Multiplicativity of `U_F` for the heterogeneous `L∞` action on `L²`. -/
theorem koopman_smul_lp {F : X → X} (hF : MeasurePreserving F μ μ) (g : Lp ℂ ∞ μ)
    (f : Lp ℂ 2 μ) :
    koopman μ hF (g • f) = Lp.compMeasurePreserving F hF g • koopman μ hF f := by
  apply Lp.ext
  filter_upwards [koopman_coeFn_ae μ hF (g • f),
    hF.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) g f),
    Lp.coeFn_lpSMul (r := 2) (Lp.compMeasurePreserving F hF g) (koopman μ hF f),
    Lp.coeFn_compMeasurePreserving g hF, koopman_coeFn_ae μ hF f] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  change g (F x) • f (F x) =
    (Lp.compMeasurePreserving F hF g) x • (koopman μ hF f) x
  rw [h4, h5]
  rfl

/-- Almost-everywhere multiplicativity of `U_F` on products of `L²` functions whose pointwise
product lies in `L²`. -/
theorem koopman_ae_mul {F : X → X} (hF : MeasurePreserving F μ μ) (f g h : Lp ℂ 2 μ)
    (hh : h =ᵐ[μ] fun x ↦ f x * g x) :
    koopman μ hF h =ᵐ[μ] fun x ↦ koopman μ hF f x * koopman μ hF g x := by
  filter_upwards [koopman_coeFn_ae μ hF h, hF.quasiMeasurePreserving.ae_eq_comp hh,
    koopman_coeFn_ae μ hF f, koopman_coeFn_ae μ hF g] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

/-- Commutation relation `U_F ∘ π_ξ = π_{F⁻¹(ξ)} ∘ U_F` for any endomorphism `F`. -/
@[simp]
theorem koopman_comp_projSet [IsFiniteMeasure μ] {F : X → X} (hF : MeasurePreserving F μ μ)
    {ξ : Set X} (hξ : MeasurableSet ξ) :
    (koopman μ hF).toContinuousLinearMap ∘L projSet μ hξ =
      projSet μ (hF.measurable hξ) ∘L (koopman μ hF).toContinuousLinearMap := by
  ext f
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  filter_upwards [koopman_coeFn_ae μ hF (projSet μ hξ f),
    hF.quasiMeasurePreserving.ae_eq_comp (projSet_apply_ae μ hξ f),
    projSet_apply_ae μ (hF.measurable hξ) (koopman μ hF f),
    koopman_coeFn_ae μ hF f] with x h1 h2 h3 h4
  rw [h1, h2, h3, Function.comp_apply]
  by_cases hx : F x ∈ ξ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (mem_preimage.mpr hx), h4,
      Function.comp_apply]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mem_preimage.not.mpr hx)]

/-- Operator-norm bound `‖W U_F π_ξ‖ ≤ ‖W π_{F⁻¹(ξ)}‖` for any measure-preserving
endomorphism `F`. -/
theorem norm_comp_koopman_projSet_le [IsFiniteMeasure μ] {F : X → X}
    (hF : MeasurePreserving F μ μ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {ξ : Set X}
    (hξ : MeasurableSet ξ) :
    ‖W ∘L (koopman μ hF).toContinuousLinearMap ∘L projSet μ hξ‖ ≤
      ‖W ∘L projSet μ (hF.measurable hξ)‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have hcomp : (W ∘L (koopman μ hF).toContinuousLinearMap ∘L projSet μ hξ) f =
      (W ∘L projSet μ (hF.measurable hξ)) (koopman μ hF f) := by
    have heq := congrArg (fun T ↦ (W ∘L T) f) (koopman_comp_projSet μ hF hξ)
    simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] using heq
  rw [hcomp]
  calc
    ‖(W ∘L projSet μ (hF.measurable hξ)) (koopman μ hF f)‖
        ≤ ‖W ∘L projSet μ (hF.measurable hξ)‖ * ‖koopman μ hF f‖ :=
      (W ∘L projSet μ (hF.measurable hξ)).le_opNorm _
    _ = ‖W ∘L projSet μ (hF.measurable hξ)‖ * ‖f‖ := by
      rw [(koopman μ hF).norm_map]

/-- The unitary Koopman operator `U_F : L²(X, μ) ≃ₗᵢ[ℂ] L²(X, μ)` induced by a
measure-preserving measurable automorphism `F : X ≃ᵐ X`. -/
def koopmanEquiv (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ hF (MeasurePreserving.symm F hF)
    (Filter.Eventually.of_forall F.apply_symm_apply)

theorem koopmanEquiv_def (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    koopmanEquiv μ F hF =
      Lp.compMeasurePreservingₗᵢEquiv ℂ hF (MeasurePreserving.symm F hF)
        (Filter.Eventually.of_forall F.apply_symm_apply) := by
  rw [koopmanEquiv]

@[simp]
theorem koopmanEquiv_apply (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) (f : Lp ℂ 2 μ) :
    koopmanEquiv μ F hF f = koopman μ hF f := by
  rw [koopmanEquiv_def]
  exact (Lp.compMeasurePreservingₗᵢEquiv_apply ℂ hF
    (MeasurePreserving.symm F hF) _ f).trans (koopman_apply μ hF f).symm

@[simp]
theorem koopmanEquiv_symm_apply (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) (f : Lp ℂ 2 μ) :
    (koopmanEquiv μ F hF).symm f = koopman μ (MeasurePreserving.symm F hF) f := by
  rw [koopmanEquiv_def]
  exact (Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ hF
    (MeasurePreserving.symm F hF) _ f).trans
    (koopman_apply μ (MeasurePreserving.symm F hF) f).symm

theorem koopmanEquiv_toLinearIsometry (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    (koopmanEquiv μ F hF).toLinearIsometry = koopman μ hF := by
  ext f
  simp

theorem koopmanEquiv_symm (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    (koopmanEquiv μ F hF).symm = koopmanEquiv μ F.symm (MeasurePreserving.symm F hF) := by
  ext f
  simp

/-- Commutation relation `U_F ∘ π_ξ = π_{F⁻¹(ξ)} ∘ U_F` for a measurable automorphism `F`. -/
theorem koopmanEquiv_comp_projSet [IsFiniteMeasure μ] (F : X ≃ᵐ X)
    (hF : MeasurePreserving F μ μ) {ξ : Set X} (hξ : MeasurableSet ξ) :
    (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap ∘L projSet μ hξ =
      projSet μ (F.measurable hξ) ∘L
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap := by
  rw [koopmanEquiv_toLinearIsometry]
  exact koopman_comp_projSet μ hF hξ

private theorem muNorm_comp_koopmanEquiv_le [IsFiniteMeasure μ] (F : X ≃ᵐ X)
    (hF : MeasurePreserving F μ μ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (W ∘L (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap) ≤
      muNorm μ W := by
  rw [muNorm_def, muNorm_def]
  refine Real.sqrt_le_sqrt ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  have hFsymm : MeasurePreserving F.symm μ μ := MeasurePreserving.symm F hF
  let κ : AEPartition μ Set.univ :=
    { size := χ.size
      part := fun i ↦ F.symm ⁻¹' (χ.part i)
      measurableSet_part := fun i ↦ F.symm.measurable (χ.measurableSet_part i)
      ae_subset := fun _ ↦ by simp
      ae_cover := by
        have hcov : (Set.univ : Set X) \ ⋃ i, F.symm ⁻¹' χ.part i =
            F.symm ⁻¹' (Set.univ \ ⋃ i, χ.part i) := by
          ext x; simp
        rw [hcov]
        exact hFsymm.preimage_null χ.ae_cover
      ae_pairwiseDisjoint := fun i j hij ↦ by
        rw [← preimage_inter]
        exact hFsymm.preimage_null (χ.ae_pairwiseDisjoint i j hij) }
  refine (muNormSq_le_partitionMeanSq μ κ _).trans ?_
  rw [partitionMeanSq_def, partitionMeanSq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmeas_eq : μ.real (κ.part i) = μ.real (χ.part i) :=
    hFsymm.measureReal_preimage (χ.measurableSet_part i).nullMeasurableSet
  have hpre_eq : F ⁻¹' (κ.part i) = χ.part i := by
    ext x
    simp [κ]
  have hproj_eq : projSet μ (hF.measurable (κ.measurableSet_part i)) =
      projSet μ (χ.measurableSet_part i) :=
    projSet_congr_ae μ _ _ (by rw [hpre_eq])
  have hnorm_le :
      ‖(W ∘L (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap) ∘L
          projSet μ (κ.measurableSet_part i)‖ ≤
        ‖W ∘L projSet μ (χ.measurableSet_part i)‖ := by
    rw [koopmanEquiv_toLinearIsometry, comp_assoc]
    calc
      ‖W ∘L (koopman μ hF).toContinuousLinearMap ∘L projSet μ (κ.measurableSet_part i)‖
          ≤ ‖W ∘L projSet μ (hF.measurable (κ.measurableSet_part i))‖ :=
        norm_comp_koopman_projSet_le μ hF W (κ.measurableSet_part i)
      _ = ‖W ∘L projSet μ (χ.measurableSet_part i)‖ := by rw [hproj_eq]
  rw [hmeas_eq]
  gcongr

/-- Right invariance of the `μ`-norm under Koopman operators of automorphisms:
`‖W U_F‖_μ = ‖W‖_μ`. -/
theorem muNorm_comp_koopmanEquiv [IsFiniteMeasure μ] (F : X ≃ᵐ X)
    (hF : MeasurePreserving F μ μ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ (W ∘L (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap) =
      muNorm μ W := by
  refine le_antisymm (muNorm_comp_koopmanEquiv_le μ F hF W) ?_
  have hle := muNorm_comp_koopmanEquiv_le μ F.symm (MeasurePreserving.symm F hF)
    (W ∘L (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap)
  have hinv : (W ∘L (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap) ∘L
      (koopmanEquiv μ F.symm
        (MeasurePreserving.symm F hF)).toLinearIsometry.toContinuousLinearMap =
      W := by
    rw [← koopmanEquiv_symm μ F hF]
    ext f
    rw [comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rwa [hinv] at hle

/-- Conjugation invariance of the `μ`-norm under Koopman operators of automorphisms:
`‖U_F⁻¹ W U_F‖_μ = ‖W‖_μ`. -/
theorem muNorm_conj_koopmanEquiv [IsFiniteMeasure μ] (F : X ≃ᵐ X)
    (hF : MeasurePreserving F μ μ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNorm μ ((koopmanEquiv μ F hF).symm.toLinearIsometry.toContinuousLinearMap ∘L W ∘L
        (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap) = muNorm μ W := by
  rw [muNorm_unitary_comp μ (koopmanEquiv μ F hF).symm, muNorm_comp_koopmanEquiv]

private theorem muNorm_comp_koopmanEquiv_pow [IsFiniteMeasure μ] (F : X ≃ᵐ X)
    (hF : MeasurePreserving F μ μ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (n : ℕ) :
    muNorm μ (W ∘L ((koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap ^ n)) =
      muNorm μ W := by
  induction n with
  | zero =>
    rw [pow_zero]
    change muNorm μ (W * 1) = muNorm μ W
    rw [mul_one]
  | succ n ih =>
    have hpow : (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap ^ (n + 1) =
        ((koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap ^ n) ∘L
          (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap := by
      rw [pow_succ]
      rfl
    rw [hpow, ← comp_assoc, muNorm_comp_koopmanEquiv, ih]

end Koopman

section DynamicalWords

/-- Iterated dynamical preimage intersection
`Y_n ∩ F⁻¹(Y_{n-1}) ∩ ⋯ ∩ F⁻ⁿ(Y_0)`. -/
def preimageInter {X : Type*} (F : X → X) : ∀ n : ℕ, (Fin (n + 1) → Set X) → Set X
  | 0, Y => Y 0
  | n + 1, Y => Y (Fin.last (n + 1)) ∩ F ⁻¹' preimageInter F n (fun k ↦ Y k.castSucc)

@[simp]
theorem preimageInter_zero {X : Type*} (F : X → X) (Y : Fin 1 → Set X) :
    preimageInter F 0 Y = Y 0 := by
  rw [preimageInter]

@[simp]
theorem preimageInter_succ {X : Type*} (F : X → X) (n : ℕ) (Y : Fin (n + 2) → Set X) :
    preimageInter F (n + 1) Y =
      Y (Fin.last (n + 1)) ∩ F ⁻¹' preimageInter F n (fun k ↦ Y k.castSucc) := by
  rw [preimageInter]

theorem measurableSet_preimageInter {X : Type*} [MeasurableSpace X] {F : X → X}
    (hF : Measurable F) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Set X), (∀ k, MeasurableSet (Y k)) →
      MeasurableSet (preimageInter F n Y)
  | 0, _, hY => hY 0
  | n + 1, Y, hY =>
    (hY (Fin.last (n + 1))).inter
      (hF (measurableSet_preimageInter hF n (fun k ↦ Y k.castSucc) fun k ↦ hY k.castSucc))

theorem preimageInter_eq_iInter {X : Type*} (F : X → X) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Set X),
      preimageInter F n Y = ⋂ k : Fin (n + 1), (F^[n - k.val]) ⁻¹' (Y k)
  | 0, Y => by
    ext x
    simp
  | n + 1, Y => by
    rw [preimageInter_succ, preimageInter_eq_iInter F n (fun k ↦ Y k.castSucc)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iInter]
    refine ⟨fun ⟨hlast, hcast⟩ k ↦ Fin.lastCases ?_ (fun j ↦ ?_) k, fun h ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · simpa using hlast
    · have hj : n + 1 - j.castSucc.val = (n - j.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      simpa only [hj, Function.iterate_succ_apply] using hcast j
    · simpa using h (Fin.last (n + 1))
    · have hj : n + 1 - j.castSucc.val = (n - j.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      simpa only [hj, Function.iterate_succ_apply] using h j.castSucc

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Operator word `π_{Y_n} ∘ U ∘ π_{Y_{n-1}} ∘ U ∘ ⋯ ∘ U ∘ π_{Y_0}`. -/
def projWord (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∀ n : ℕ, (Y : Fin (n + 1) → Set X) → (∀ k, MeasurableSet (Y k)) →
      (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  | 0, _, hY => projSet μ (hY 0)
  | n + 1, Y, hY =>
    projSet μ (hY (Fin.last (n + 1))) ∘L U ∘L
      projWord U n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc)

@[simp]
theorem projWord_zero (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (Y : Fin 1 → Set X)
    (hY : ∀ k, MeasurableSet (Y k)) :
    projWord μ U 0 Y hY = projSet μ (hY 0) := by
  rw [projWord]

@[simp]
theorem projWord_succ (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (n : ℕ) (Y : Fin (n + 2) → Set X)
    (hY : ∀ k, MeasurableSet (Y k)) :
    projWord μ U (n + 1) Y hY =
      projSet μ (hY (Fin.last (n + 1))) ∘L U ∘L
        projWord μ U n (fun k ↦ Y k.castSucc) (fun k ↦ hY k.castSucc) := by
  rw [projWord]

/-- Reduction of a Koopman projector word to a single cylinder projector followed by `U_F^n`. -/
theorem projWord_koopmanEquiv_eq (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ) :
    ∀ (n : ℕ) (Y : Fin (n + 1) → Set X) (hY : ∀ k, MeasurableSet (Y k)),
      projWord μ (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap n Y hY =
        projSet μ (measurableSet_preimageInter F.measurable n Y hY) ∘L
          ((koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap ^ n)
  | 0, Y, hY => by
    rw [projWord_zero, pow_zero]
    have h0 : preimageInter F 0 Y = Y 0 := preimageInter_zero F Y
    have hproj : projSet μ (hY 0) =
        projSet μ (measurableSet_preimageInter F.measurable 0 Y hY) :=
      projSet_congr_ae μ _ _ (by rw [h0])
    rw [hproj]
    change projSet μ (measurableSet_preimageInter F.measurable 0 Y hY) =
      projSet μ (measurableSet_preimageInter F.measurable 0 Y hY) * 1
    rw [mul_one]
  | n + 1, Y, hY => by
    let U := (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap
    let Y' : Fin (n + 1) → Set X := fun k ↦ Y k.castSucc
    let hY' : ∀ k, MeasurableSet (Y' k) := fun k ↦ hY k.castSucc
    rw [projWord_succ]
    change projSet μ (hY (Fin.last (n + 1))) ∘L U ∘L projWord μ U n Y' hY' =
      projSet μ (measurableSet_preimageInter F.measurable (n + 1) Y hY) ∘L (U ^ (n + 1))
    rw [projWord_koopmanEquiv_eq F hF n Y' hY']
    have hcomm : U ∘L projSet μ (measurableSet_preimageInter F.measurable n Y' hY') =
        projSet μ (F.measurable (measurableSet_preimageInter F.measurable n Y' hY')) ∘L U :=
      koopmanEquiv_comp_projSet μ F hF (measurableSet_preimageInter F.measurable n Y' hY')
    have hpow : U ^ (n + 1) = U ∘L (U ^ n) := by
      rw [pow_succ']
      rfl
    have hpre : preimageInter F (n + 1) Y =
        Y (Fin.last (n + 1)) ∩ F ⁻¹' preimageInter F n Y' :=
      preimageInter_succ F n Y
    calc
      projSet μ (hY (Fin.last (n + 1))) ∘L U ∘L
          (projSet μ (measurableSet_preimageInter F.measurable n Y' hY') ∘L (U ^ n))
          = projSet μ (hY (Fin.last (n + 1))) ∘L
              (U ∘L projSet μ (measurableSet_preimageInter F.measurable n Y' hY')) ∘L
              (U ^ n) := by
            simp only [comp_assoc]
      _ = projSet μ (hY (Fin.last (n + 1))) ∘L
            (projSet μ (F.measurable (measurableSet_preimageInter F.measurable n Y' hY')) ∘L
              U) ∘L
            (U ^ n) := by
          rw [hcomm]
      _ = (projSet μ (hY (Fin.last (n + 1))) ∘L
              projSet μ (F.measurable (measurableSet_preimageInter F.measurable n Y' hY'))) ∘L
            (U ∘L (U ^ n)) := by
          simp only [comp_assoc]
      _ = projSet μ (measurableSet_preimageInter F.measurable (n + 1) Y hY) ∘L
            (U ^ (n + 1)) := by
          rw [projSet_comp_projSet, ← hpow]
          exact congrArg (· ∘L (U ^ (n + 1)))
            (projSet_congr_ae μ _ _ (by rw [hpre]))

/-- Squared `μ`-norm of a Koopman projector word equals the measure of the dynamical cylinder
intersection. -/
theorem muNormSq_projWord_koopmanEquiv (F : X ≃ᵐ X) (hF : MeasurePreserving F μ μ)
    (n : ℕ) (Y : Fin (n + 1) → Set X) (hY : ∀ k, MeasurableSet (Y k)) :
    muNormSq μ (projWord μ (koopmanEquiv μ F hF).toLinearIsometry.toContinuousLinearMap n Y hY) =
      μ.real (preimageInter F n Y) := by
  rw [projWord_koopmanEquiv_eq, ← muNorm_sq, muNorm_comp_koopmanEquiv_pow, muNorm_sq,
    muNormSq_projSet]

end DynamicalWords

end Papers.arxiv_2112_15073
