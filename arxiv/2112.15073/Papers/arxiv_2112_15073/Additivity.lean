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
public import Papers.arxiv_2112_15073.GeneralProperties
public import Papers.arxiv_2112_15073.CompactAndMultiplication
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Additivity Properties of the `μ`-Norm

This module formalizes Section 4 (`\label{sec:add0}`) of Dmitry Treschev's paper on the `μ`-norm:

* Right additivity (`lem:=`, `\label{muW=}`): `‖W‖_μ² = ∑ k, ‖W π_{X_k}‖_μ²` for any finite
  `μ`-a.e. partition `κ = {X_1, ..., X_K}` (`muNormSq_eq_sum_comp_projSet`).
* Left subadditivity (`lem:<=`, `\label{muW<=}`): `M_χ(W) ≤ ∑ k, M_χ(π_{X_k} W)`
  (`partitionMeanSq_le_sum_projSet_comp`) and `‖W‖_μ² ≤ ∑ k, ‖π_{X_k} W‖_μ²`
  (`muNormSq_le_sum_projSet_comp`).
* Weighted right additivity (`lem:Wr-additivity`, `\label{Wg-add}`): invariance under right
  multiplication by a unimodular symbol (`muNorm_comp_multiplicationOperator_of_ae_norm_eq_one`),
  modulus invariance (`muNorm_comp_multiplicationOperator_eq_abs`), and additivity
  `∑ k, ‖W M_{g_k}‖_μ² = ‖W M_g‖_μ²` whenever `∑ k, |g_k|² = |g|²` a.e.
  (`sum_muNormSq_comp_multiplicationOperator_eq`).

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

section RefinementFin

variable {X : Type*} [MeasurableSpace X]

/-- Common refinement of a finite family of `μ`-a.e. partitions of `Set.univ`. -/
def AEPartition.refineFin (μ : Measure X) :
    (K : ℕ) → (Fin K → AEPartition μ Set.univ) → AEPartition μ Set.univ
  | 0, _ => AEPartition.trivial μ MeasurableSet.univ
  | n + 1, χ =>
    (AEPartition.refineFin μ n fun k ↦ χ k.castSucc).refine (χ (Fin.last n))

@[simp]
theorem AEPartition.refineFin_zero (μ : Measure X) (χ : Fin 0 → AEPartition μ Set.univ) :
    AEPartition.refineFin μ 0 χ = AEPartition.trivial μ MeasurableSet.univ := by
  rw [AEPartition.refineFin]

@[simp]
theorem AEPartition.refineFin_succ (μ : Measure X) (n : ℕ)
    (χ : Fin (n + 1) → AEPartition μ Set.univ) :
    AEPartition.refineFin μ (n + 1) χ =
      (AEPartition.refineFin μ n fun k ↦ χ k.castSucc).refine (χ (Fin.last n)) := by
  rw [AEPartition.refineFin]

/-- The common refinement of a finite family of partitions is a subpartition of each member. -/
theorem AEPartition.refineFin_isSubpartition (μ : Measure X) :
    ∀ (K : ℕ) (χ : Fin K → AEPartition μ Set.univ) (k : Fin K),
      (AEPartition.refineFin μ K χ).IsSubpartition (χ k)
  | 0, _, k => Fin.elim0 k
  | n + 1, χ, k => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [AEPartition.refineFin_succ]
      exact AEPartition.refine_isSubpartition_right _ _
    · rw [AEPartition.refineFin_succ]
      exact AEPartition.isSubpartition_trans (AEPartition.refine_isSubpartition_left _ _)
        (AEPartition.refineFin_isSubpartition μ n (fun i ↦ χ i.castSucc) j)

end RefinementFin

section RightAdditivity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Precomposition with the projector of a null set has zero `μ`-norm. -/
theorem muNorm_comp_projSet_eq_zero_of_measure_zero (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {s : Set X} (hs : MeasurableSet s) (h0 : μ s = 0) :
    muNorm μ (W ∘L projSet μ hs) = 0 := by
  rw [projSet_eq_zero_of_measure_zero μ hs h0, ContinuousLinearMap.comp_zero, muNorm_zero]

/-- On any subpartition `ψ` of `κ`, summing `M_ψ(W π_{X_k})` over parts `X_k` of `κ`
recovers `M_ψ(W)`. -/
theorem partitionMeanSq_eq_sum_of_isSubpartition {ψ κ : AEPartition μ Set.univ}
    (hψ : ψ.IsSubpartition κ) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ k : Fin κ.size, partitionMeanSq μ ψ (W ∘L projSet μ (κ.measurableSet_part k)) =
      partitionMeanSq μ ψ W := by
  rw [partitionMeanSq_def]
  simp_rw [partitionMeanSq_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := (AEPartition.isSubpartition_iff ψ κ).1 hψ i
  refine (Finset.sum_eq_single k₀ ?_ (fun hmem ↦ absurd (Finset.mem_univ k₀) hmem)).trans ?_
  · intro k _ hkne
    have hinter0 : μ (κ.part k ∩ ψ.part i) = 0 := by
      have hsub :
          κ.part k ∩ ψ.part i ⊆ (ψ.part i \ κ.part k₀) ∪ (κ.part k ∩ κ.part k₀) := by
        intro x ⟨hxk, hxi⟩
        by_cases hxk₀ : x ∈ κ.part k₀
        · exact Or.inr ⟨hxk, hxk₀⟩
        · exact Or.inl ⟨hxi, hxk₀⟩
      exact measure_mono_null hsub (measure_union_null hk₀ (κ.ae_pairwiseDisjoint k k₀ hkne))
    have hproj0 :
        projSet μ (κ.measurableSet_part k) ∘L projSet μ (ψ.measurableSet_part i) = 0 := by
      rw [projSet_comp_projSet]
      exact projSet_eq_zero_of_measure_zero μ _ hinter0
    rw [ContinuousLinearMap.comp_assoc, hproj0, ContinuousLinearMap.comp_zero]
    simp
  · rw [ContinuousLinearMap.comp_assoc, projSet_comp_projSet]
    have hae : κ.part k₀ ∩ ψ.part i =ᵐ[μ] ψ.part i := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hdiff : (κ.part k₀ ∩ ψ.part i) \ ψ.part i = ∅ := by ext x; simp
        simp [hdiff]
      · have hsub : ψ.part i \ (κ.part k₀ ∩ ψ.part i) ⊆ ψ.part i \ κ.part k₀ := by
          intro x ⟨h1, h2⟩
          exact ⟨h1, fun h3 ↦ h2 ⟨h3, h1⟩⟩
        exact measure_mono_null hsub hk₀
    rw [projSet_congr_ae μ _ (ψ.measurableSet_part i) hae]

/-- On the common refinement `χ ∨ κ`, summing `M_{χ ∨ κ}(W π_{X_k})` over parts `X_k` of `κ`
equals `M_{χ ∨ κ}(W)`. -/
theorem partitionMeanSq_refine_eq_sum_refine (χ κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ k : Fin κ.size,
        partitionMeanSq μ (χ.refine κ) (W ∘L projSet μ (κ.measurableSet_part k)) =
      partitionMeanSq μ (χ.refine κ) W :=
  partitionMeanSq_eq_sum_of_isSubpartition μ (AEPartition.refine_isSubpartition_right χ κ) W

/-- **Lemma `lem:=` (`\label{muW=}`, right additivity)**: for any partition
`κ = {X_1, ..., X_K}`, `‖W‖_μ² = ∑ k, ‖W π_{X_k}‖_μ²`. -/
theorem muNormSq_eq_sum_comp_projSet (κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNormSq μ W =
      ∑ k : Fin κ.size, muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k)) := by
  refine le_antisymm ?_ ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / ((κ.size : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have h_ex : ∀ k : Fin κ.size, ∃ χk : AEPartition μ Set.univ,
        partitionMeanSq μ χk (W ∘L projSet μ (κ.measurableSet_part k)) <
          muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k)) + δ :=
      fun k ↦ exists_partitionMeanSq_lt μ hδ
    choose χk hχk using h_ex
    let ψ : AEPartition μ Set.univ := (AEPartition.refineFin μ κ.size χk).refine κ
    have hψ_sub_k : ∀ k : Fin κ.size, ψ.IsSubpartition (χk k) := fun k ↦
      AEPartition.isSubpartition_trans (AEPartition.refine_isSubpartition_left _ _)
        (AEPartition.refineFin_isSubpartition μ κ.size χk k)
    have hψ_sub_κ : ψ.IsSubpartition κ := AEPartition.refine_isSubpartition_right _ _
    have hκδ : (κ.size : ℝ) * δ < ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    calc
      muNormSq μ W ≤ partitionMeanSq μ ψ W := muNormSq_le_partitionMeanSq μ ψ W
      _ = ∑ k : Fin κ.size,
            partitionMeanSq μ ψ (W ∘L projSet μ (κ.measurableSet_part k)) :=
          (partitionMeanSq_eq_sum_of_isSubpartition μ hψ_sub_κ W).symm
      _ ≤ ∑ k : Fin κ.size,
            partitionMeanSq μ (χk k) (W ∘L projSet μ (κ.measurableSet_part k)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact partitionMeanSq_le_of_isSubpartition μ (hψ_sub_k k) _
      _ ≤ ∑ k : Fin κ.size,
            (muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k)) + δ) :=
          Finset.sum_le_sum fun k _ ↦ (hχk k).le
      _ = (∑ k : Fin κ.size, muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k))) +
            (κ.size : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ < (∑ k : Fin κ.size, muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k))) + ε := by
          linarith
  · let ψ : AEPartition μ Set.univ := χ.refine κ
    calc
      ∑ k : Fin κ.size, muNormSq μ (W ∘L projSet μ (κ.measurableSet_part k))
          ≤ ∑ k : Fin κ.size,
              partitionMeanSq μ ψ (W ∘L projSet μ (κ.measurableSet_part k)) :=
            Finset.sum_le_sum fun k _ ↦ muNormSq_le_partitionMeanSq μ ψ _
      _ = partitionMeanSq μ ψ W := partitionMeanSq_refine_eq_sum_refine μ χ κ W
      _ ≤ partitionMeanSq μ χ W := partitionMeanSq_refine_le_left μ χ κ W

end RightAdditivity

section LeftSubadditivity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **Equation `(\ref{orthogonal})`**: orthogonal decomposition `‖f‖² = ∑ k, ‖π_{X_k} f‖²`
over any `μ`-a.e. partition `κ` of `Set.univ`. -/
theorem norm_sq_eq_sum_projSet (κ : AEPartition μ Set.univ) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∑ k : Fin κ.size, ‖projSet μ (κ.measurableSet_part k) f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  have hterm : ∀ k : Fin κ.size,
      ‖projSet μ (κ.measurableSet_part k) f‖ ^ 2 =
        ∫ x, (κ.part k).indicator (fun x ↦ ‖f x‖ ^ 2) x ∂μ := by
    intro k
    rw [← Lp.integral_norm_sq_eq_norm_sq (projSet μ (κ.measurableSet_part k) f)]
    refine integral_congr_ae ?_
    filter_upwards [projSet_apply_ae μ (κ.measurableSet_part k) f] with x hx
    rw [hx]
    by_cases h : x ∈ κ.part k <;> simp [h]
  have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ k : Fin κ.size, κ.part k := by
    have hnot : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set X) \ ⋃ k : Fin κ.size, κ.part k :=
      measure_eq_zero_iff_ae_notMem.1 κ.ae_cover
    filter_upwards [hnot] with x hx
    by_contra hnotmem
    exact hx ⟨mem_univ x, hnotmem⟩
  have hdisj_ae : ∀ᵐ x ∂μ,
      ∀ k₁ k₂ : Fin κ.size, k₁ ≠ k₂ → ¬ (x ∈ κ.part k₁ ∧ x ∈ κ.part k₂) :=
    ae_all_iff.2 fun k₁ ↦ ae_all_iff.2 fun k₂ ↦ by
      by_cases h : k₁ = k₂
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne h)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (κ.ae_pairwiseDisjoint k₁ k₂ h)] with
          x hx _
        exact hx
  have hae_sum : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[μ]
      fun x ↦ ∑ k : Fin κ.size, (κ.part k).indicator (fun x ↦ ‖f x‖ ^ 2) x := by
    filter_upwards [hcov_ae, hdisj_ae] with x hcov hdisj
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hcov
    have hsingle : ∀ k : Fin κ.size,
        (κ.part k).indicator (fun x ↦ ‖f x‖ ^ 2) x = if k = k₀ then ‖f x‖ ^ 2 else 0 := by
      intro k
      by_cases heq : k = k₀
      · subst heq
        simp [hk₀]
      · have hnot : x ∉ κ.part k := fun hxk ↦ hdisj k k₀ heq ⟨hxk, hk₀⟩
        simp [heq, hnot]
    rw [Finset.sum_congr rfl fun k _ ↦ hsingle k, Finset.sum_ite_eq']
    exact (ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ k₀) h).symm
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin κ.size)),
      Integrable (fun x ↦ (κ.part k).indicator (fun x ↦ ‖f x‖ ^ 2) x) μ := fun k _ ↦
    (Lp.memLp f).norm.integrable_sq.indicator (κ.measurableSet_part k)
  rw [integral_congr_ae hae_sum, integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm

/-- Operator-norm square bound `‖W π_Y‖² ≤ ∑ k, ‖π_{X_k} W π_Y‖²`. -/
theorem norm_comp_projSet_sq_le_sum_projSet_comp (κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {Y : Set X} (hY : MeasurableSet Y) :
    ‖W ∘L projSet μ hY‖ ^ 2 ≤
      ∑ k : Fin κ.size, ‖(projSet μ (κ.measurableSet_part k) ∘L W) ∘L projSet μ hY‖ ^ 2 := by
  let S : ℝ :=
    ∑ k : Fin κ.size, ‖(projSet μ (κ.measurableSet_part k) ∘L W) ∘L projSet μ hY‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ∀ f : Lp ℂ 2 μ, ‖(W ∘L projSet μ hY) f‖ ≤ Real.sqrt S * ‖f‖ := by
    intro f
    have hsq : ‖(W ∘L projSet μ hY) f‖ ^ 2 ≤ S * ‖f‖ ^ 2 := by
      rw [norm_sq_eq_sum_projSet μ κ ((W ∘L projSet μ hY) f)]
      calc
        ∑ k : Fin κ.size,
            ‖projSet μ (κ.measurableSet_part k) ((W ∘L projSet μ hY) f)‖ ^ 2
            = ∑ k : Fin κ.size,
                ‖((projSet μ (κ.measurableSet_part k) ∘L W) ∘L projSet μ hY) f‖ ^ 2 := rfl
        _ ≤ ∑ k : Fin κ.size,
              (‖(projSet μ (κ.measurableSet_part k) ∘L W) ∘L projSet μ hY‖ * ‖f‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _)
              (((projSet μ (κ.measurableSet_part k) ∘L W) ∘L projSet μ hY).le_opNorm f) 2
        _ = S * ‖f‖ ^ 2 := by
            simp only [S, mul_pow, Finset.sum_mul]
    rw [← Real.sqrt_sq (norm_nonneg ((W ∘L projSet μ hY) f))]
    calc
      Real.sqrt (‖(W ∘L projSet μ hY) f‖ ^ 2) ≤ Real.sqrt (S * ‖f‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt S * ‖f‖ := by
        rw [Real.sqrt_mul hS_nonneg, Real.sqrt_sq (norm_nonneg f)]
  have hop : ‖W ∘L projSet μ hY‖ ≤ Real.sqrt S :=
    opNorm_le_bound _ (Real.sqrt_nonneg S) hbound
  calc
    ‖W ∘L projSet μ hY‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS_nonneg

/-- **Equation `(\ref{M=M})`**: for any partitions `χ` and `κ`,
`M_χ(W) ≤ ∑ k, M_χ(π_{X_k} W)`. -/
theorem partitionMeanSq_le_sum_projSet_comp (χ κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    partitionMeanSq μ χ W ≤
      ∑ k : Fin κ.size, partitionMeanSq μ χ (projSet μ (κ.measurableSet_part k) ∘L W) := by
  rw [partitionMeanSq_def]
  simp_rw [partitionMeanSq_def]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    μ.real (χ.part j) * ‖W ∘L projSet μ (χ.measurableSet_part j)‖ ^ 2
        ≤ μ.real (χ.part j) *
            ∑ k : Fin κ.size,
              ‖(projSet μ (κ.measurableSet_part k) ∘L W) ∘L
                projSet μ (χ.measurableSet_part j)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (norm_comp_projSet_sq_le_sum_projSet_comp μ κ W (χ.measurableSet_part j))
            measureReal_nonneg
    _ = ∑ k : Fin κ.size,
          μ.real (χ.part j) *
            ‖(projSet μ (κ.measurableSet_part k) ∘L W) ∘L
              projSet μ (χ.measurableSet_part j)‖ ^ 2 :=
        Finset.mul_sum _ _ _

/-- **Lemma `lem:<=` (`\label{muW<=}`, left subadditivity)**: for any partition
`κ = {X_1, ..., X_K}`, `‖W‖_μ² ≤ ∑ k, ‖π_{X_k} W‖_μ²`. -/
theorem muNormSq_le_sum_projSet_comp (κ : AEPartition μ Set.univ)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    muNormSq μ W ≤
      ∑ k : Fin κ.size, muNormSq μ (projSet μ (κ.measurableSet_part k) ∘L W) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / ((κ.size : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have h_ex : ∀ k : Fin κ.size, ∃ χk : AEPartition μ Set.univ,
      partitionMeanSq μ χk (projSet μ (κ.measurableSet_part k) ∘L W) <
        muNormSq μ (projSet μ (κ.measurableSet_part k) ∘L W) + δ :=
    fun k ↦ exists_partitionMeanSq_lt μ hδ
  choose χk hχk using h_ex
  let χ : AEPartition μ Set.univ := AEPartition.refineFin μ κ.size χk
  have hκδ : (κ.size : ℝ) * δ < ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  calc
    muNormSq μ W ≤ partitionMeanSq μ χ W := muNormSq_le_partitionMeanSq μ χ W
    _ ≤ ∑ k : Fin κ.size,
          partitionMeanSq μ χ (projSet μ (κ.measurableSet_part k) ∘L W) :=
        partitionMeanSq_le_sum_projSet_comp μ χ κ W
    _ ≤ ∑ k : Fin κ.size,
          partitionMeanSq μ (χk k) (projSet μ (κ.measurableSet_part k) ∘L W) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact partitionMeanSq_le_of_isSubpartition μ
          (AEPartition.refineFin_isSubpartition μ κ.size χk k) _
    _ ≤ ∑ k : Fin κ.size,
          (muNormSq μ (projSet μ (κ.measurableSet_part k) ∘L W) + δ) :=
        Finset.sum_le_sum fun k _ ↦ (hχk k).le
    _ = (∑ k : Fin κ.size, muNormSq μ (projSet μ (κ.measurableSet_part k) ∘L W)) +
          (κ.size : ℝ) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ < (∑ k : Fin κ.size, muNormSq μ (projSet μ (κ.measurableSet_part k) ∘L W)) + ε := by
        linarith

end LeftSubadditivity

section WeightedAdditivity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private lemma multiplicationOperator_comp_projSet (a : Lp ℂ ∞ μ)
    {s : Set X} (hs : MeasurableSet s) :
    Lp.multiplicationOperator (E := ℂ) a ∘L projSet μ hs =
      projSet μ hs ∘L Lp.multiplicationOperator (E := ℂ) a := by
  rw [projSet_def]
  exact (Lp.commute_multiplicationOperator (E := ℂ) a
    (indicatorConstLp ∞ hs (measure_ne_top μ s) (1 : ℂ))).eq

private lemma muNorm_comp_multiplicationOperator_le_of_ae_norm_eq_one
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {u : Lp ℂ ∞ μ} (hu : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) u) ≤ muNorm μ W := by
  rw [muNorm_def, muNorm_def]
  refine Real.sqrt_le_sqrt ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  refine (muNormSq_le_partitionMeanSq μ χ _).trans ?_
  rw [partitionMeanSq_def, partitionMeanSq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hop_le :
      ‖(W ∘L Lp.multiplicationOperator (E := ℂ) u) ∘L projSet μ (χ.measurableSet_part i)‖ ≤
        ‖W ∘L projSet μ (χ.measurableSet_part i)‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have hcomm :
        ((W ∘L Lp.multiplicationOperator (E := ℂ) u) ∘L projSet μ (χ.measurableSet_part i)) f =
          (W ∘L projSet μ (χ.measurableSet_part i))
            (Lp.multiplicationOperator (E := ℂ) u f) := by
      have h1 := congrArg (fun T ↦ (W ∘L T) f)
        (multiplicationOperator_comp_projSet μ u (χ.measurableSet_part i))
      simpa only [ContinuousLinearMap.comp_apply] using h1
    rw [hcomm]
    calc
      ‖(W ∘L projSet μ (χ.measurableSet_part i)) (Lp.multiplicationOperator (E := ℂ) u f)‖
          ≤ ‖W ∘L projSet μ (χ.measurableSet_part i)‖ *
              ‖Lp.multiplicationOperator (E := ℂ) u f‖ :=
        (W ∘L projSet μ (χ.measurableSet_part i)).le_opNorm _
      _ = ‖W ∘L projSet μ (χ.measurableSet_part i)‖ * ‖f‖ := by
        rw [Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu f]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hop_le 2) measureReal_nonneg

/-- Right-multiplying `W` by a multiplication operator whose symbol has modulus `1` almost
everywhere preserves the `μ`-norm: `‖W M_u‖_μ = ‖W‖_μ`. -/
theorem muNorm_comp_multiplicationOperator_of_ae_norm_eq_one
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {u : Lp ℂ ∞ μ} (hu : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) u) = muNorm μ W := by
  refine le_antisymm (muNorm_comp_multiplicationOperator_le_of_ae_norm_eq_one μ W hu) ?_
  have hstar_norm : ∀ᵐ x ∂μ, ‖(star u : Lp ℂ ∞ μ) x‖ = 1 := by
    filter_upwards [Lp.coeFn_star u, hu] with x hstar hx
    rw [hstar, Pi.star_apply, norm_star, hx]
  have hmul_one : u * star u = 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul u (star u), Lp.coeFn_star u, Lp.coeFn_one (E := ℂ) (μ := μ),
      hu] with x hmul hstar hone hx
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hone, Pi.one_apply, RCLike.star_def,
      RCLike.mul_conj]
    have hnorm : Complex.normSq (u x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hx]
      norm_num
    simpa [Complex.normSq_eq_norm_sq] using congrArg ((↑) : ℝ → ℂ) hnorm
  have hcomp_id :
      (W ∘L Lp.multiplicationOperator (E := ℂ) u) ∘L
          Lp.multiplicationOperator (E := ℂ) (star u) = W := by
    rw [ContinuousLinearMap.comp_assoc, Lp.multiplicationOperator_comp_multiplicationOperator,
      hmul_one]
    have hone : Lp.multiplicationOperator (E := ℂ) (1 : Lp ℂ ∞ μ) =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
      have h1 : (1 : Lp ℂ ∞ μ) = algebraMap ℂ (Lp ℂ ∞ μ) 1 := (map_one _).symm
      rw [h1, Lp.multiplicationOperator_algebraMap, one_smul]
    rw [hone, ContinuousLinearMap.comp_id]
  have hle := muNorm_comp_multiplicationOperator_le_of_ae_norm_eq_one μ
    (W ∘L Lp.multiplicationOperator (E := ℂ) u) hstar_norm
  rwa [hcomp_id] at hle

/-- Right-multiplying `W` by `M_{g₁}` or `M_{g₂}` yields the same `μ`-norm whenever
`‖g₁ x‖ = ‖g₂ x‖` almost everywhere. -/
theorem muNorm_comp_multiplicationOperator_eq_of_ae_norm_eq
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {g₁ g₂ : Lp ℂ ∞ μ} (h : ∀ᵐ x ∂μ, ‖g₁ x‖ = ‖g₂ x‖) :
    muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) g₁) =
      muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) g₂) := by
  let f₁ : X → ℂ := (Lp.aestronglyMeasurable g₁).mk g₁
  let f₂ : X → ℂ := (Lp.aestronglyMeasurable g₂).mk g₂
  have hf₁_meas : Measurable f₁ := (Lp.aestronglyMeasurable g₁).stronglyMeasurable_mk.measurable
  have hf₂_meas : Measurable f₂ := (Lp.aestronglyMeasurable g₂).stronglyMeasurable_mk.measurable
  have hf₁_ae : (⇑g₁ : X → ℂ) =ᵐ[μ] f₁ := (Lp.aestronglyMeasurable g₁).ae_eq_mk
  have hf₂_ae : (⇑g₂ : X → ℂ) =ᵐ[μ] f₂ := (Lp.aestronglyMeasurable g₂).ae_eq_mk
  let u₀ : X → ℂ := fun x ↦ if f₂ x = 0 then (1 : ℂ) else f₁ x / f₂ x
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite (hf₂_meas (MeasurableSet.singleton 0)) measurable_const (hf₁_meas.div hf₂_meas)
  have hu₀_ae_norm : ∀ᵐ x ∂μ, ‖u₀ x‖ = 1 := by
    filter_upwards [h, hf₁_ae, hf₂_ae] with x hx h1 h2
    dsimp only [u₀]
    rw [← h1, ← h2]
    by_cases hz : g₂ x = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, norm_div, hx]
      exact div_self (norm_ne_zero_iff.2 hz)
  have hu₀_mem : MemLp u₀ ∞ μ :=
    memLp_top_of_bound hu₀_meas.aestronglyMeasurable 1 (hu₀_ae_norm.mono fun _ hx ↦ hx.le)
  let u : Lp ℂ ∞ μ := hu₀_mem.toLp u₀
  have hu_ae : (⇑u : X → ℂ) =ᵐ[μ] u₀ := hu₀_mem.coeFn_toLp
  have hu_norm : ∀ᵐ x ∂μ, ‖u x‖ = 1 := by
    filter_upwards [hu_ae, hu₀_ae_norm] with x hux hx
    rw [hux, hx]
  have hg_eq : g₁ = g₂ * u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul g₂ u, hu_ae, hf₁_ae, hf₂_ae, h] with x hmul hux h1 h2 hnorm
    rw [hmul, Pi.mul_apply, hux]
    dsimp only [u₀]
    rw [← h1, ← h2]
    by_cases hz : g₂ x = 0
    · have hg₁0 : g₁ x = 0 := by
        rw [← norm_eq_zero, hnorm, hz, norm_zero]
      simp [hz, hg₁0]
    · simp only [hz, ↓reduceIte]
      exact (mul_div_cancel₀ (g₁ x) hz).symm
  rw [hg_eq, ← Lp.multiplicationOperator_comp_multiplicationOperator,
    ← ContinuousLinearMap.comp_assoc]
  exact muNorm_comp_multiplicationOperator_of_ae_norm_eq_one μ
    (W ∘L Lp.multiplicationOperator (E := ℂ) g₂) hu_norm

/-- Replacing a symbol `g ∈ L∞` by its pointwise modulus `|g|` preserves `‖W M_g‖_μ`. -/
theorem muNorm_comp_multiplicationOperator_eq_abs
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (g g_abs : Lp ℂ ∞ μ)
    (hg : ∀ᵐ x ∂μ, g_abs x = (‖g x‖ : ℂ)) :
    muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) g) =
      muNorm μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs) := by
  refine muNorm_comp_multiplicationOperator_eq_of_ae_norm_eq μ W ?_
  filter_upwards [hg] with x hx
  rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

omit [IsFiniteMeasure μ] in
private lemma coeFn_finset_sum_lp {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ p μ) :
    (⇑(∑ i ∈ s, f i) : X → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
    simpa using hx
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert has]

private def simpleLp (χ : AEPartition μ Set.univ) (c : Fin χ.size → ℂ) : Lp ℂ ∞ μ :=
  ∑ j : Fin χ.size,
    c j • indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ)

private lemma simpleLp_ae_eq (χ : AEPartition μ Set.univ) (c : Fin χ.size → ℂ) :
    ∀ᵐ x ∂μ, ∀ j : Fin χ.size, x ∈ χ.part j → simpleLp μ χ c x = c j := by
  have hsum_ae : (⇑(simpleLp μ χ c) : X → ℂ) =ᵐ[μ] fun x ↦
      ∑ j : Fin χ.size,
        c j • (indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ)) x := by
    dsimp only [simpleLp]
    filter_upwards [coeFn_finset_sum_lp μ Finset.univ (fun j : Fin χ.size ↦
      c j • indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ)),
      ae_all_iff.2 fun j : Fin χ.size ↦ Lp.coeFn_smul (c j)
        (indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ))] with
      x hsum hsmul
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul j, Pi.smul_apply]
  have hind_ae : ∀ᵐ x ∂μ, ∀ j : Fin χ.size,
      (indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ)) x =
        (χ.part j).indicator (fun _ ↦ (1 : ℂ)) x :=
    ae_all_iff.2 fun j ↦ indicatorConstLp_coeFn (μ := μ) (p := ∞)
      (hs := χ.measurableSet_part j) (hμs := measure_ne_top μ _) (c := (1 : ℂ))
  have hdisj_ae : ∀ᵐ x ∂μ,
      ∀ j₁ j₂ : Fin χ.size, j₁ ≠ j₂ → ¬ (x ∈ χ.part j₁ ∧ x ∈ χ.part j₂) :=
    ae_all_iff.2 fun j₁ ↦ ae_all_iff.2 fun j₂ ↦ by
      by_cases h : j₁ = j₂
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne h)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (χ.ae_pairwiseDisjoint j₁ j₂ h)] with
          x hx _
        exact hx
  filter_upwards [hsum_ae, hind_ae, hdisj_ae] with x hsum hind hdisj j₀ hxj₀
  rw [hsum]
  have hterm : ∀ j : Fin χ.size,
      c j • (indicatorConstLp ∞ (χ.measurableSet_part j) (measure_ne_top μ _) (1 : ℂ)) x =
        if j = j₀ then c j₀ else 0 := by
    intro j
    rw [hind j]
    by_cases heq : j = j₀
    · subst heq
      simp [hxj₀]
    · have hnot : x ∉ χ.part j := fun hxj ↦ hdisj j j₀ heq ⟨hxj, hxj₀⟩
      simp [heq, hnot]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ j₀) h

private lemma simpleLp_ae_eq_of_isSubpartition {ψ χ : AEPartition μ Set.univ}
    (c : Fin χ.size → ℂ) (idx : Fin ψ.size → Fin χ.size)
    (hidx : ∀ i, μ (ψ.part i \ χ.part (idx i)) = 0) :
    simpleLp μ χ c = simpleLp μ ψ (fun i ↦ c (idx i)) := by
  apply Lp.ext
  have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ i : Fin ψ.size, ψ.part i := by
    have hnot : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set X) \ ⋃ i : Fin ψ.size, ψ.part i :=
      measure_eq_zero_iff_ae_notMem.1 ψ.ae_cover
    filter_upwards [hnot] with x hx
    by_contra hnotmem
    exact hx ⟨mem_univ x, hnotmem⟩
  have hsub_ae : ∀ᵐ x ∂μ, ∀ i : Fin ψ.size, x ∈ ψ.part i → x ∈ χ.part (idx i) :=
    ae_all_iff.2 fun i ↦ by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hidx i)] with x hx hxi
      by_contra hnot
      exact hx ⟨hxi, hnot⟩
  filter_upwards [simpleLp_ae_eq μ χ c, simpleLp_ae_eq μ ψ (fun i ↦ c (idx i)),
    hcov_ae, hsub_ae] with x hxχ hxψ hcov hsub
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hcov
  rw [hxχ (idx i₀) (hsub i₀ hi₀), hxψ i₀ hi₀]

private lemma multiplicationOperator_simpleLp_comp_projSet
    (χ : AEPartition μ Set.univ) (c : Fin χ.size → ℂ) (j : Fin χ.size) :
    Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ c) ∘L projSet μ (χ.measurableSet_part j) =
      c j • projSet μ (χ.measurableSet_part j) := by
  ext f
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  filter_upwards [Lp.multiplicationOperator_ae (simpleLp μ χ c)
      (projSet μ (χ.measurableSet_part j) f),
    projSet_apply_ae μ (χ.measurableSet_part j) f,
    Lp.coeFn_smul (c j) (projSet μ (χ.measurableSet_part j) f),
    simpleLp_ae_eq μ χ c] with x hmul hproj hsmul hsimple
  rw [hmul, hsmul, Pi.smul_apply, hproj]
  by_cases hxj : x ∈ χ.part j
  · simp [hxj, hsimple j hxj, smul_eq_mul]
  · simp [hxj]

private lemma muNormSq_comp_multiplicationOperator_simpleLp
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (χ : AEPartition μ Set.univ) (c : Fin χ.size → ℂ) :
    muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ c)) =
      ∑ j : Fin χ.size, ‖c j‖ ^ 2 * muNormSq μ (W ∘L projSet μ (χ.measurableSet_part j)) := by
  rw [muNormSq_eq_sum_comp_projSet μ χ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.comp_assoc, multiplicationOperator_simpleLp_comp_projSet μ χ c j,
    ContinuousLinearMap.comp_smul, ← muNorm_sq, muNorm_smul, mul_pow, muNorm_sq]

private lemma sum_muNormSq_comp_multiplicationOperator_simpleLp
    {K : ℕ} (χ : AEPartition μ Set.univ) (c : Fin K → Fin χ.size → ℂ) (d : Fin χ.size → ℂ)
    (hsum : ∀ j : Fin χ.size, ∑ k : Fin K, ‖c k j‖ ^ 2 = ‖d j‖ ^ 2)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ k : Fin K, muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k))) =
      muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d)) := by
  simp_rw [muNormSq_comp_multiplicationOperator_simpleLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hsum j]

private lemma abs_sqrt_sum_sq_sub_sqrt_sum_sq_le (K : ℕ) (a b : Fin K → ℝ) :
    |Real.sqrt (∑ k : Fin K, a k ^ 2) - Real.sqrt (∑ k : Fin K, b k ^ 2)| ≤
      Real.sqrt (∑ k : Fin K, (a k - b k) ^ 2) := by
  let A := Real.sqrt (∑ k : Fin K, a k ^ 2)
  let B := Real.sqrt (∑ k : Fin K, b k ^ 2)
  let D := Real.sqrt (∑ k : Fin K, (a k - b k) ^ 2)
  have hle : ∀ u v : Fin K → ℝ,
      Real.sqrt (∑ k : Fin K, u k ^ 2) ≤
        Real.sqrt (∑ k : Fin K, v k ^ 2) + Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2) := by
    intro u v
    have hcs_sq :
        (∑ k : Fin K, (u k - v k) * v k) ^ 2 ≤
          (∑ k : Fin K, (u k - v k) ^ 2) * (∑ k : Fin K, v k ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ u k - v k) v
    have hcs : ∑ k : Fin K, (u k - v k) * v k ≤
        Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2) * Real.sqrt (∑ k : Fin K, v k ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs_sq
    have hexp : ∑ k : Fin K, u k ^ 2 =
        ∑ k : Fin K, (u k - v k) ^ 2 + 2 * (∑ k : Fin K, (u k - v k) * v k) +
          ∑ k : Fin K, v k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsq : ∑ k : Fin K, u k ^ 2 ≤
        (Real.sqrt (∑ k : Fin K, v k ^ 2) + Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2)) ^ 2 := by
      calc
        ∑ k : Fin K, u k ^ 2
            = ∑ k : Fin K, (u k - v k) ^ 2 + 2 * (∑ k : Fin K, (u k - v k) * v k) +
                ∑ k : Fin K, v k ^ 2 := hexp
        _ ≤ ∑ k : Fin K, (u k - v k) ^ 2 +
              2 * (Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2) *
                Real.sqrt (∑ k : Fin K, v k ^ 2)) +
              ∑ k : Fin K, v k ^ 2 := by linarith
        _ = Real.sqrt (∑ k : Fin K, v k ^ 2) ^ 2 +
              2 * (Real.sqrt (∑ k : Fin K, v k ^ 2) *
                Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2)) +
              Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            ring
        _ = (Real.sqrt (∑ k : Fin K, v k ^ 2) +
              Real.sqrt (∑ k : Fin K, (u k - v k) ^ 2)) ^ 2 := by ring
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [hle a b]
  · have hD : Real.sqrt (∑ k : Fin K, (b k - a k) ^ 2) = D := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hle b a, hD]

omit [IsFiniteMeasure μ] in
private lemma exists_lpInfty_ae_eq_norm (g : Lp ℂ ∞ μ) :
    ∃ g_abs : Lp ℂ ∞ μ, ∀ᵐ x ∂μ, g_abs x = (‖g x‖ : ℂ) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (‖g x‖ : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).norm
  have hbound : ∀ᵐ x ∂μ, ‖(‖g x‖ : ℂ)‖ ≤ ‖g‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top g] with x hx
    simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hx
  have hmem : MemLp (fun x ↦ (‖g x‖ : ℂ)) ∞ μ := memLp_top_of_bound hmeas ‖g‖ hbound
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

private lemma abs_muNormSq_comp_multiplicationOperator_sub_le
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (a b : Lp ℂ ∞ μ) {R : ℝ}
    (hab : ‖a - b‖ ≤ R) (hR : R ≤ 1) :
    |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) a) -
        muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) b)| ≤
      μ.real Set.univ * ‖W‖ ^ 2 * (2 * ‖a‖ + 1) * R := by
  let T₁ := W ∘L Lp.multiplicationOperator (E := ℂ) a
  let T₂ := W ∘L Lp.multiplicationOperator (E := ℂ) b
  have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans hab
  have hdiff_op : T₁ - T₂ = W ∘L Lp.multiplicationOperator (E := ℂ) (a - b) := by
    have hsub : Lp.multiplicationOperator (E := ℂ) a - Lp.multiplicationOperator (E := ℂ) b =
        Lp.multiplicationOperator (E := ℂ) (a - b) := by
      rw [sub_eq_add_neg a b, Lp.multiplicationOperator_add, ← neg_one_smul ℂ b,
        Lp.multiplicationOperator_smul, neg_one_smul ℂ (Lp.multiplicationOperator (E := ℂ) b),
        ← sub_eq_add_neg]
    rw [← hsub]
    exact (ContinuousLinearMap.comp_sub W _ _).symm
  have hTdiff : ‖T₁ - T₂‖ ≤ ‖W‖ * R := by
    rw [hdiff_op]
    calc
      ‖W ∘L Lp.multiplicationOperator (E := ℂ) (a - b)‖
          ≤ ‖W‖ * ‖Lp.multiplicationOperator (E := ℂ) (a - b)‖ := opNorm_comp_le _ _
      _ ≤ ‖W‖ * ‖a - b‖ := by gcongr; exact Lp.norm_multiplicationOperator_le _
      _ ≤ ‖W‖ * R := by gcongr
  have hT₁ : ‖T₁‖ ≤ ‖W‖ * ‖a‖ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (Lp.norm_multiplicationOperator_le a) (norm_nonneg W))
  have hb_norm : ‖b‖ ≤ ‖a‖ + 1 := by
    calc
      ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + R := by gcongr
      _ ≤ ‖a‖ + 1 := by gcongr
  have hT₂ : ‖T₂‖ ≤ ‖W‖ * (‖a‖ + 1) :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((Lp.norm_multiplicationOperator_le b).trans hb_norm) (norm_nonneg W))
  have hdiff_mu : |muNorm μ T₁ - muNorm μ T₂| ≤ Real.sqrt (μ.real Set.univ) * (‖W‖ * R) := by
    calc
      |muNorm μ T₁ - muNorm μ T₂|
          ≤ Real.sqrt (μ.real Set.univ) * ‖T₂ - T₁‖ := by
            rw [abs_sub_comm]
            exact abs_muNorm_sub_muNorm_le_sqrt_measure_mul μ T₁ T₂
      _ = Real.sqrt (μ.real Set.univ) * ‖T₁ - T₂‖ := by rw [norm_sub_rev]
      _ ≤ Real.sqrt (μ.real Set.univ) * (‖W‖ * R) := by gcongr
  have hsum_mu : muNorm μ T₁ + muNorm μ T₂ ≤
      Real.sqrt (μ.real Set.univ) * (‖W‖ * (2 * ‖a‖ + 1)) := by
    calc
      muNorm μ T₁ + muNorm μ T₂
          ≤ Real.sqrt (μ.real Set.univ) * ‖T₁‖ + Real.sqrt (μ.real Set.univ) * ‖T₂‖ :=
            add_le_add (muNorm_le_sqrt_measure_mul_opNorm μ T₁)
              (muNorm_le_sqrt_measure_mul_opNorm μ T₂)
      _ ≤ Real.sqrt (μ.real Set.univ) * (‖W‖ * ‖a‖) +
            Real.sqrt (μ.real Set.univ) * (‖W‖ * (‖a‖ + 1)) := by gcongr
      _ = Real.sqrt (μ.real Set.univ) * (‖W‖ * (2 * ‖a‖ + 1)) := by ring
  have hsq : |muNormSq μ T₁ - muNormSq μ T₂| =
      |muNorm μ T₁ - muNorm μ T₂| * (muNorm μ T₁ + muNorm μ T₂) := by
    rw [← muNorm_sq μ T₁, ← muNorm_sq μ T₂, sq_sub_sq, mul_comm, abs_mul,
      abs_of_nonneg (add_nonneg (muNorm_nonneg μ T₁) (muNorm_nonneg μ T₂))]
  calc
    |muNormSq μ T₁ - muNormSq μ T₂|
        = |muNorm μ T₁ - muNorm μ T₂| * (muNorm μ T₁ + muNorm μ T₂) := hsq
    _ ≤ (Real.sqrt (μ.real Set.univ) * (‖W‖ * R)) *
          (Real.sqrt (μ.real Set.univ) * (‖W‖ * (2 * ‖a‖ + 1))) :=
        mul_le_mul hdiff_mu hsum_mu
          (add_nonneg (muNorm_nonneg μ T₁) (muNorm_nonneg μ T₂)) (by positivity)
    _ = (Real.sqrt (μ.real Set.univ) * Real.sqrt (μ.real Set.univ)) *
          ‖W‖ ^ 2 * (2 * ‖a‖ + 1) * R := by ring
    _ = μ.real Set.univ * ‖W‖ ^ 2 * (2 * ‖a‖ + 1) * R := by
        rw [Real.mul_self_sqrt measureReal_nonneg]

/-- **Lemma `lem:Wr-additivity` (`\label{Wg-add}`)**: if `∑ k, |g_k|² = |g|²` almost
everywhere for `g_k, g ∈ L∞(X, μ)`, then `∑ k, ‖W M_{g_k}‖_μ² = ‖W M_g‖_μ²` for every
bounded linear operator `W` on `L²(X, μ)`. -/
theorem sum_muNormSq_comp_multiplicationOperator_eq {K : ℕ}
    (g : Fin K → Lp ℂ ∞ μ) (gTot : Lp ℂ ∞ μ)
    (hsum : ∀ᵐ x ∂μ, ∑ k : Fin K, ‖(g k) x‖ ^ 2 = ‖gTot x‖ ^ 2)
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ∑ k : Fin K, muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k)) =
      muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) gTot) := by
  obtain ⟨g_abs, hg_abs⟩ := exists_lpInfty_ae_eq_norm μ gTot
  have htot_eq : muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) gTot) =
      muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs) := by
    rw [← muNorm_sq, muNorm_comp_multiplicationOperator_eq_abs μ W gTot g_abs hg_abs, muNorm_sq]
  rw [htot_eq]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let Ck : Fin K → ℝ := fun k ↦ μ.real Set.univ * ‖W‖ ^ 2 * (2 * ‖g k‖ + 1)
  let Ctot : ℝ := μ.real Set.univ * ‖W‖ ^ 2 * (2 * ‖g_abs‖ + 1) * Real.sqrt (K : ℝ)
  let C : ℝ := (∑ k : Fin K, Ck k) + Ctot + 1
  have hC_pos : 0 < C := by
    have hCk_nonneg : ∀ k : Fin K, 0 ≤ Ck k := fun k ↦ by positivity
    have hCtot_nonneg : 0 ≤ Ctot := by positivity
    have hsum_nonneg : 0 ≤ ∑ k : Fin K, Ck k := Finset.sum_nonneg fun k _ ↦ hCk_nonneg k
    linarith
  let δ : ℝ := min ((Real.sqrt (K : ℝ) + 1)⁻¹) (ε / C)
  have hδ_pos : 0 < δ := lt_min (inv_pos.2 (by positivity)) (div_pos hε hC_pos)
  have hδ_le_one : δ ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    exact inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (K : ℝ)])
  have hKδ_le_one : Real.sqrt (K : ℝ) * δ ≤ 1 := by
    have h1 : δ ≤ (Real.sqrt (K : ℝ) + 1)⁻¹ := min_le_left _ _
    calc
      Real.sqrt (K : ℝ) * δ ≤ Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt (K : ℝ) + 1) * (Real.sqrt (K : ℝ) + 1)⁻¹ := by
        gcongr
        linarith
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have happrox : ∀ k : Fin K, ∃ (χk : AEPartition μ Set.univ) (ck : Fin χk.size → ℂ),
      ‖g k - simpleLp μ χk ck‖ ≤ δ :=
    fun k ↦ approx_lpInfty_by_partition μ (g k) hδ_pos
  choose χk ck hck using happrox
  let χ : AEPartition μ Set.univ := AEPartition.refineFin μ K χk
  have hsub : ∀ k : Fin K, χ.IsSubpartition (χk k) :=
    fun k ↦ AEPartition.refineFin_isSubpartition μ K χk k
  have hidx_ex : ∀ k : Fin K, ∃ idx : Fin χ.size → Fin (χk k).size,
      ∀ i, μ (χ.part i \ (χk k).part (idx i)) = 0 := fun k ↦ by
    have := (AEPartition.isSubpartition_iff χ (χk k)).1 (hsub k)
    choose idx hidx using this
    exact ⟨idx, hidx⟩
  choose idx hidx using hidx_ex
  let c : Fin K → Fin χ.size → ℂ := fun k i ↦ ck k (idx k i)
  let d : Fin χ.size → ℂ := fun i ↦ ((Real.sqrt (∑ k : Fin K, ‖c k i‖ ^ 2) : ℝ) : ℂ)
  have hcd_sum : ∀ i : Fin χ.size, ∑ k : Fin K, ‖c k i‖ ^ 2 = ‖d i‖ ^ 2 := by
    intro i
    dsimp only [d]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsimp_eq : ∀ k : Fin K, simpleLp μ χ (c k) = simpleLp μ (χk k) (ck k) :=
    fun k ↦ (simpleLp_ae_eq_of_isSubpartition μ (ck k) (idx k) (hidx k)).symm
  have hsimple_add :
      ∑ k : Fin K, muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k))) =
        muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d)) :=
    sum_muNormSq_comp_multiplicationOperator_simpleLp μ χ c d hcd_sum W
  have herr_k : ∀ k : Fin K,
      |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k)) -
          muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k)))| ≤
        Ck k * δ := by
    intro k
    rw [hsimp_eq k]
    exact abs_muNormSq_comp_multiplicationOperator_sub_le μ W (g k) (simpleLp μ (χk k) (ck k))
      (hck k) hδ_le_one
  have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ i : Fin χ.size, χ.part i := by
    have hnot : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set X) \ ⋃ i : Fin χ.size, χ.part i :=
      measure_eq_zero_iff_ae_notMem.1 χ.ae_cover
    filter_upwards [hnot] with x hx
    by_contra hnotmem
    exact hx ⟨mem_univ x, hnotmem⟩
  have hnorm_diff_k : ∀ᵐ x ∂μ, ∀ k : Fin K,
      |‖(g k) x‖ - ‖(simpleLp μ χ (c k)) x‖| ≤ δ :=
    ae_all_iff.2 fun k ↦ by
      have hbd := Lp.ae_norm_le_norm_top (g k - simpleLp μ χ (c k))
      filter_upwards [hbd, Lp.coeFn_sub (g k) (simpleLp μ χ (c k))] with x hx hsub
      rw [hsub, Pi.sub_apply] at hx
      calc
        |‖(g k) x‖ - ‖(simpleLp μ χ (c k)) x‖| ≤ ‖(g k) x - (simpleLp μ χ (c k)) x‖ :=
          abs_norm_sub_norm_le _ _
        _ ≤ ‖g k - simpleLp μ χ (c k)‖ := hx
        _ ≤ δ := by
          rw [hsimp_eq k]
          exact hck k
  have hsimple_k_ae : ∀ᵐ x ∂μ, ∀ k : Fin K, ∀ i : Fin χ.size,
      x ∈ χ.part i → (simpleLp μ χ (c k)) x = c k i :=
    ae_all_iff.2 fun k ↦ simpleLp_ae_eq μ χ (c k)
  have htot_diff_norm : ‖g_abs - simpleLp μ χ d‖ ≤ Real.sqrt (K : ℝ) * δ := by
    refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub g_abs (simpleLp μ χ d), hg_abs, hsum, hnorm_diff_k,
      simpleLp_ae_eq μ χ d, hsimple_k_ae, hcov_ae] with
      x hsub hxabs hxsum hx_k hsd hsk hcov
    rw [hsub, Pi.sub_apply, hxabs]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hcov
    rw [hsd i₀ hi₀]
    dsimp only [d]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hgx : ‖gTot x‖ = Real.sqrt (∑ k : Fin K, ‖(g k) x‖ ^ 2) := by
      rw [hxsum, Real.sqrt_sq (norm_nonneg _)]
    have hdx : Real.sqrt (∑ k : Fin K, ‖c k i₀‖ ^ 2) =
        Real.sqrt (∑ k : Fin K, ‖(simpleLp μ χ (c k)) x‖ ^ 2) := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsk k i₀ hi₀]
    rw [hgx, hdx]
    calc
      |Real.sqrt (∑ k : Fin K, ‖(g k) x‖ ^ 2) -
          Real.sqrt (∑ k : Fin K, ‖(simpleLp μ χ (c k)) x‖ ^ 2)|
          ≤ Real.sqrt (∑ k : Fin K, (‖(g k) x‖ - ‖(simpleLp μ χ (c k)) x‖) ^ 2) :=
        abs_sqrt_sum_sq_sub_sqrt_sum_sq_le K (fun k ↦ ‖(g k) x‖)
          (fun k ↦ ‖(simpleLp μ χ (c k)) x‖)
      _ ≤ Real.sqrt (∑ _k : Fin K, δ ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
        have hsq : (‖(g k) x‖ - ‖(simpleLp μ χ (c k)) x‖) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (‖(g k) x‖ - ‖(simpleLp μ χ (c k)) x‖)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx_k k) 2
        exact hsq
      _ = Real.sqrt ((K : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt (K : ℝ) * δ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq hδ_pos.le]
  have herr_tot :
      |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs) -
          muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d))| ≤
        Ctot * δ := by
    calc
      |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs) -
          muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d))|
          ≤ μ.real Set.univ * ‖W‖ ^ 2 * (2 * ‖g_abs‖ + 1) * (Real.sqrt (K : ℝ) * δ) :=
        abs_muNormSq_comp_multiplicationOperator_sub_le μ W g_abs (simpleLp μ χ d)
          htot_diff_norm hKδ_le_one
      _ = Ctot * δ := by
        dsimp only [Ctot]
        ring
  rw [Real.dist_eq]
  calc
    |(∑ k : Fin K, muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k))) -
          muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs)|
        = |(∑ k : Fin K, (muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k)) -
              muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k))))) +
            (muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d)) -
              muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs))| := by
          rw [Finset.sum_sub_distrib, hsimple_add]
          ring_nf
    _ ≤ |∑ k : Fin K, (muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k)) -
            muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k))))| +
          |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d)) -
            muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs)| :=
        abs_add_le _ _
    _ ≤ (∑ k : Fin K, |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (g k)) -
            muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ (c k)))|) +
          |muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) g_abs) -
            muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d))| := by
        rw [abs_sub_comm (muNormSq μ (W ∘L Lp.multiplicationOperator (E := ℂ) (simpleLp μ χ d)))]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ k : Fin K, Ck k * δ) + Ctot * δ := by
        gcongr with k _
        exact herr_k k
    _ = ((∑ k : Fin K, Ck k) + Ctot) * δ := by
        rw [← Finset.sum_mul, ← add_mul]
    _ ≤ C * δ := by
        gcongr
        dsimp only [C]
        linarith
    _ ≤ C * (ε / C) := by
        gcongr
        exact min_le_right _ _
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end WeightedAdditivity

end Papers.arxiv_2112_15073
