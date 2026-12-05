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
public import PaperLib.MeasureTheory.Measure.Atomless
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compact and Multiplication Operators in the `μ`-Norm

This module formalizes Section 3.1 (compact and finite-rank operators) and Section 3.2
(multiplication operators) of Dmitry Treschev's paper on the `μ`-norm:

* Finite-rank operators on `L²(X, μ)` have vanishing `μ`-norm whenever `μ` is atomless
  (`muNorm_eq_zero_of_finiteDimensional_range`, `muNorm_eq_zero_of_hasFiniteRange`).
* Compact operators on `L²(X, μ)` have vanishing `μ`-norm when `μ` is atomless, and adding a
  compact operator preserves the `μ`-norm (`muNorm_eq_zero_of_isCompactOperator`,
  `muNorm_add_isCompactOperator`).
* The natural embedding `toL2 : Lp ℂ ∞ μ → Lp ℂ 2 μ` on a finite measure space, approximation of
  bounded measurable functions by partition simple functions (`approx_lpInfty_by_partition`), and
  the exact identity `‖M_g‖_μ = ‖g‖_{L²}` for multiplication operators
  (`muNorm_multiplicationOperator`).

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace Topology Cardinal

section CompactAndFiniteRank

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private lemma norm_comp_projSet_sq_le_of_orthonormalBasis
    {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {L : ℕ}
    {R : Submodule ℂ (Lp ℂ 2 μ)} (hR : LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) = R)
    (b : OrthonormalBasis (Fin L) ℂ R) {Y : Set X} (hY : MeasurableSet Y) :
    ‖W ∘L projSet μ hY‖ ^ 2 ≤
      ∑ l : Fin L, ‖projSet μ hY (ContinuousLinearMap.adjoint W (b l : Lp ℂ 2 μ))‖ ^ 2 := by
  let v : Fin L → Lp ℂ 2 μ := fun l ↦ ContinuousLinearMap.adjoint W (b l : Lp ℂ 2 μ)
  have hbound : ∀ f : Lp ℂ 2 μ,
      ‖(W ∘L projSet μ hY) f‖ ≤ Real.sqrt (∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) * ‖f‖ := by
    intro f
    let g := projSet μ hY f
    have hmem : W g ∈ R := hR ▸ LinearMap.mem_range_self _ g
    let y : R := ⟨W g, hmem⟩
    have hnorm_sq :
        ‖(W ∘L projSet μ hY) f‖ ^ 2 = ∑ l : Fin L, ‖⟪projSet μ hY (v l), f⟫‖ ^ 2 := by
      calc
        ‖(W ∘L projSet μ hY) f‖ ^ 2 = ‖y‖ ^ 2 := rfl
        _ = ‖b.repr y‖ ^ 2 := by rw [b.repr.norm_map]
        _ = ∑ l : Fin L, ‖b.repr y l‖ ^ 2 := EuclideanSpace.norm_sq_eq (b.repr y)
        _ = ∑ l : Fin L, ‖⟪(b l : R), y⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [b.repr_apply_apply]
        _ = ∑ l : Fin L, ‖⟪(b l : Lp ℂ 2 μ), W g⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ rfl
        _ = ∑ l : Fin L, ‖⟪v l, g⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← ContinuousLinearMap.adjoint_inner_left W g (b l : Lp ℂ 2 μ)]
        _ = ∑ l : Fin L, ‖⟪projSet μ hY (v l), f⟫‖ ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hadj := ContinuousLinearMap.adjoint_inner_left (projSet μ hY) f (v l)
          rw [adjoint_projSet μ hY] at hadj
          rw [hadj]
    have hsq_le : ‖(W ∘L projSet μ hY) f‖ ^ 2 ≤
        (∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) * ‖f‖ ^ 2 := by
      rw [hnorm_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hcs : ‖⟪projSet μ hY (v l), f⟫‖ ≤ ‖projSet μ hY (v l)‖ * ‖f‖ :=
        norm_inner_le_norm _ _
      calc
        ‖⟪projSet μ hY (v l), f⟫‖ ^ 2 ≤ (‖projSet μ hY (v l)‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = ‖projSet μ hY (v l)‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    rw [← Real.sqrt_sq (norm_nonneg ((W ∘L projSet μ hY) f))]
    calc
      Real.sqrt (‖(W ∘L projSet μ hY) f‖ ^ 2)
          ≤ Real.sqrt ((∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) * ‖f‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) * ‖f‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hop : ‖W ∘L projSet μ hY‖ ≤ Real.sqrt (∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) :=
    opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  calc
    ‖W ∘L projSet μ hY‖ ^ 2
        ≤ Real.sqrt (∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_projSet_sq_eq_integral_indicator (v : Lp ℂ 2 μ) {Y : Set X}
    (hY : MeasurableSet Y) :
    ‖projSet μ hY v‖ ^ 2 = ∫ x, Y.indicator (fun x ↦ ‖v x‖ ^ 2) x ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (projSet μ hY v)]
  refine integral_congr_ae ?_
  filter_upwards [projSet_apply_ae μ hY v] with x hx
  rw [hx]
  by_cases h : x ∈ Y <;> simp [h]

omit [IsFiniteMeasure μ] in
private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero X ℝ μ
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsFiniteMeasure μ] in
private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha hs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- A finite-rank bounded operator on `L²(X, μ)` has `μ`-norm zero when `μ` is atomless. -/
theorem muNorm_eq_zero_of_finiteDimensional_range [IsAtomless μ]
    {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hW : FiniteDimensional ℂ (LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))) :
    muNorm μ W = 0 := by
  have : FiniteDimensional ℂ (LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) := hW
  let R := LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
  let L := Module.finrank ℂ R
  let b : OrthonormalBasis (Fin L) ℂ R := stdOrthonormalBasis ℂ R
  let v : Fin L → Lp ℂ 2 μ := fun l ↦ ContinuousLinearMap.adjoint W (b l : Lp ℂ 2 μ)
  let Φ : X → ℝ := fun x ↦ ∑ l : Fin L, ‖v l x‖ ^ 2
  have hΦ_nonneg : ∀ x, 0 ≤ Φ x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hΦ_meas : Measurable Φ := by
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    exact ((Lp.stronglyMeasurable (v l)).measurable.norm).pow_const 2
  have hΦ_int : Integrable Φ μ := by
    refine integrable_finset_sum_real μ Finset.univ (fun l x ↦ ‖v l x‖ ^ 2) fun l _ ↦ ?_
    exact (Lp.memLp (v l)).norm.integrable_sq
  have hnorm_le_int : ∀ {Y : Set X} (hY : MeasurableSet Y),
      ‖W ∘L projSet μ hY‖ ^ 2 ≤ ∫ x, Y.indicator Φ x ∂μ := by
    intro Y hY
    calc
      ‖W ∘L projSet μ hY‖ ^ 2
          ≤ ∑ l : Fin L, ‖projSet μ hY (v l)‖ ^ 2 :=
        norm_comp_projSet_sq_le_of_orthonormalBasis μ rfl b hY
      _ = ∑ l : Fin L, ∫ x, Y.indicator (fun x ↦ ‖v l x‖ ^ 2) x ∂μ := by
        refine Finset.sum_congr rfl fun l _ ↦ norm_projSet_sq_eq_integral_indicator μ (v l) hY
      _ = ∫ x, (∑ l : Fin L, Y.indicator (fun x ↦ ‖v l x‖ ^ 2) x) ∂μ := by
        symm
        refine integral_finset_sum_real μ Finset.univ
          (fun l x ↦ Y.indicator (fun x ↦ ‖v l x‖ ^ 2) x) fun l _ ↦ ?_
        exact (Lp.memLp (v l)).norm.integrable_sq.indicator hY
      _ = ∫ x, Y.indicator Φ x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Y <;> simp [Φ, hx]
  have hmuSq_zero : muNormSq μ W = 0 := by
    refine le_antisymm ?_ (muNormSq_nonneg μ W)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    let S_seq : ℕ → Set X := fun n ↦ {x | (n : ℝ) < Φ x}
    have hS_meas : ∀ n, MeasurableSet (S_seq n) := fun n ↦
      measurableSet_lt measurable_const hΦ_meas
    let F : ℕ → X → ℝ := fun n x ↦ (S_seq n).indicator Φ x
    have hF_lim : Filter.Tendsto (fun n ↦ ∫ x, F n x ∂μ) Filter.atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) Φ
        (fun n ↦ (hΦ_meas.indicator (hS_meas n)).aestronglyMeasurable) hΦ_int
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · simpa using hlim
      · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ ↦ hΦ_nonneg y) x)]
        by_cases hx : x ∈ S_seq n
        · simp [hx]
        · simp [hx, hΦ_nonneg x]
      · obtain ⟨N, hN⟩ := exists_nat_ge (Φ x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hle : Φ x ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
        have hnot : x ∉ S_seq n := by simpa [S_seq] using hle
        simp [hnot]
    have hscaled : Filter.Tendsto (fun n ↦ μ.real Set.univ * ∫ x, F n x ∂μ)
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hF_lim
    obtain ⟨M, hM_ev⟩ :=
      Filter.eventually_atTop.1 ((tendsto_order.1 hscaled).2 (ε / 2) (half_pos hε))
    have hM : μ.real Set.univ * ∫ x, F M x ∂μ < ε / 2 := hM_ev M le_rfl
    let S := S_seq M
    have hS : MeasurableSet S := hS_meas M
    have hSc : MeasurableSet Sᶜ := hS.compl
    let C : ℝ := (μ.real Sᶜ) ^ 2 * (M : ℝ)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * C / ε)
    let N' := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hN'_ne : (N' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hN'_pos.ne'
    have hN'_top : (N' : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N'
    have hsum_t : ∑ _i ∈ (Finset.univ : Finset (Fin N')), (μ Sᶜ / (N' : ℝ≥0∞)) = μ Sᶜ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
        ENNReal.div_mul_cancel hN'_ne hN'_top]
    obtain ⟨B, hBm, hBdisj, hBunion, hBmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hSc (measure_lt_top μ Sᶜ)
        ⟨⟨0, hN'_pos⟩, Finset.mem_univ _⟩ hsum_t
    let partFn : Fin (N' + 1) → Set X := fun i ↦ if h : i.val < N' then B ⟨i.val, h⟩ else S
    have hpart_meas : ∀ i : Fin (N' + 1), MeasurableSet (partFn i) := fun i ↦ by
      dsimp only [partFn]
      split_ifs with h
      · exact hBm ⟨i.val, h⟩ (Finset.mem_univ _)
      · exact hS
    let χ : AEPartition μ Set.univ :=
      { size := N' + 1
        part := partFn
        measurableSet_part := hpart_meas
        ae_subset := fun _ ↦ by simp
        ae_cover := by
          have hcov : (Set.univ : Set X) \ ⋃ i : Fin (N' + 1), partFn i = ∅ := by
            ext x
            simp only [mem_sdiff, mem_univ, mem_iUnion, true_and, mem_empty_iff_false,
              iff_false, not_not]
            by_cases hxS : x ∈ S
            · refine ⟨Fin.last N', ?_⟩
              simp [partFn, hxS]
            · have hxSc : x ∈ Sᶜ := hxS
              rw [← hBunion] at hxSc
              simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hxSc
              obtain ⟨k, hk⟩ := hxSc
              refine ⟨k.castSucc, ?_⟩
              simpa [partFn, k.isLt] using hk
          simp [hcov]
        ae_pairwiseDisjoint := fun i j hij ↦ by
          have hdisj_part : Disjoint (partFn i) (partFn j) := by
            dsimp only [partFn]
            split_ifs with hi hj hj
            · have hne : (⟨i.val, hi⟩ : Fin N') ≠ ⟨j.val, hj⟩ :=
                fun h ↦ hij (Fin.ext (Fin.mk.inj h))
              exact hBdisj (Finset.mem_univ _) (Finset.mem_univ _) hne
            · have hsub : B ⟨i.val, hi⟩ ⊆ Sᶜ := by
                rw [← hBunion]
                exact subset_biUnion_of_mem (Finset.mem_univ _)
              exact disjoint_compl_left.mono_left hsub
            · have hsub : B ⟨j.val, hj⟩ ⊆ Sᶜ := by
                rw [← hBunion]
                exact subset_biUnion_of_mem (Finset.mem_univ _)
              exact disjoint_compl_right.mono_right hsub
            · exfalso
              apply hij
              have hi_eq : i.val = N' := by omega
              have hj_eq : j.val = N' := by omega
              exact Fin.ext (hi_eq.trans hj_eq.symm)
          simp [hdisj_part.inter_eq] }
    have hS_bound : μ.real S * ‖W ∘L projSet μ hS‖ ^ 2 < ε / 2 := by
      have hint_nonneg : 0 ≤ ∫ x, F M x ∂μ :=
        integral_nonneg fun x ↦ indicator_nonneg (fun y _ ↦ hΦ_nonneg y) x
      calc
        μ.real S * ‖W ∘L projSet μ hS‖ ^ 2
            ≤ μ.real S * ∫ x, F M x ∂μ := mul_le_mul_of_nonneg_left (hnorm_le_int hS)
              measureReal_nonneg
        _ ≤ μ.real Set.univ * ∫ x, F M x ∂μ :=
          mul_le_mul_of_nonneg_right
            (measureReal_mono (subset_univ S) (measure_ne_top μ Set.univ)) hint_nonneg
        _ < ε / 2 := hM
    have hB_bound : ∀ k : Fin N',
        ‖W ∘L projSet μ (hBm k (Finset.mem_univ k))‖ ^ 2 ≤ μ.real (B k) * (M : ℝ) := by
      intro k
      have hBk_sub : B k ⊆ Sᶜ := by
        rw [← hBunion]
        exact subset_biUnion_of_mem (Finset.mem_univ k)
      have hpt : ∀ x, (B k).indicator Φ x ≤ (B k).indicator (fun _ ↦ (M : ℝ)) x := by
        intro x
        by_cases hx : x ∈ B k
        · have hx_notS : x ∉ S := hBk_sub hx
          have hle : Φ x ≤ (M : ℝ) := by simpa [S, S_seq] using hx_notS
          simpa [hx] using hle
        · simp [hx]
      have hInt_B : Integrable (fun x ↦ (B k).indicator Φ x) μ := hΦ_int.indicator
        (hBm k (Finset.mem_univ k))
      have hInt_M : Integrable (fun x ↦ (B k).indicator (fun _ ↦ (M : ℝ)) x) μ :=
        (integrable_const (M : ℝ)).indicator (hBm k (Finset.mem_univ k))
      calc
        ‖W ∘L projSet μ (hBm k (Finset.mem_univ k))‖ ^ 2
            ≤ ∫ x, (B k).indicator Φ x ∂μ := hnorm_le_int (hBm k (Finset.mem_univ k))
        _ ≤ ∫ x, (B k).indicator (fun _ ↦ (M : ℝ)) x ∂μ := integral_mono hInt_B hInt_M hpt
        _ = μ.real (B k) * (M : ℝ) := by
          rw [integral_indicator_const (M : ℝ) (hBm k (Finset.mem_univ k)), smul_eq_mul]
    have hBk_real : ∀ k : Fin N', μ.real (B k) = μ.real Sᶜ / (N' : ℝ) := by
      intro k
      rw [measureReal_def, hBmeas k (Finset.mem_univ k), ENNReal.toReal_div,
        ENNReal.toReal_natCast, measureReal_def]
    have hN'_real_pos : (0 : ℝ) < N' := Nat.cast_pos.2 hN'_pos
    have hC_bound : C / (N' : ℝ) ≤ ε / 2 := by
      have hC_nonneg : 0 ≤ C := by positivity
      by_cases hC0 : C = 0
      · rw [hC0, zero_div]
        positivity
      · have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
        have hlt : 2 * C / ε < (N' : ℝ) := lt_of_lt_of_le hN_gt (Nat.cast_le.2 (le_max_left N 1))
        rw [div_le_iff₀ hN'_real_pos]
        have hmul := (div_lt_iff₀ hε).1 hlt
        linarith
    have hsum_B_bound : (∑ k : Fin N',
        μ.real (B k) * ‖W ∘L projSet μ (hBm k (Finset.mem_univ k))‖ ^ 2) ≤ ε / 2 := by
      calc
        ∑ k : Fin N', μ.real (B k) * ‖W ∘L projSet μ (hBm k (Finset.mem_univ k))‖ ^ 2
            ≤ ∑ k : Fin N', μ.real (B k) * (μ.real (B k) * (M : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hB_bound k) measureReal_nonneg
        _ = ∑ _k : Fin N', (μ.real Sᶜ / (N' : ℝ)) * ((μ.real Sᶜ / (N' : ℝ)) * (M : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hBk_real k]
        _ = (N' : ℝ) * ((μ.real Sᶜ / (N' : ℝ)) * ((μ.real Sᶜ / (N' : ℝ)) * (M : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = C / (N' : ℝ) := by
          dsimp only [C]
          field_simp [hN'_real_pos.ne']
        _ ≤ ε / 2 := hC_bound
    have hM_bound : partitionMeanSq μ χ W < ε := by
      rw [partitionMeanSq_def, Fin.sum_univ_castSucc]
      have hcast_eq :
          (∑ k : Fin N', μ.real (χ.part k.castSucc) *
              ‖W ∘L projSet μ (χ.measurableSet_part k.castSucc)‖ ^ 2) =
            ∑ k : Fin N', μ.real (B k) * ‖W ∘L projSet μ (hBm k (Finset.mem_univ k))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpeq : χ.part k.castSucc = B k := by simp [χ, partFn, k.isLt]
        rw [projSet_congr_ae μ (χ.measurableSet_part k.castSucc) (hBm k (Finset.mem_univ k))
          (by rw [hpeq])]
        rw [hpeq]
      have hlast_eq :
          μ.real (χ.part (Fin.last N')) *
              ‖W ∘L projSet μ (χ.measurableSet_part (Fin.last N'))‖ ^ 2 =
            μ.real S * ‖W ∘L projSet μ hS‖ ^ 2 := by
        have hpeq : χ.part (Fin.last N') = S := by simp [χ, partFn]
        rw [projSet_congr_ae μ (χ.measurableSet_part (Fin.last N')) hS (by rw [hpeq])]
        rw [hpeq]
      rw [hcast_eq, hlast_eq]
      linarith
    exact (muNormSq_le_partitionMeanSq μ χ W).trans_lt hM_bound
  rw [muNorm_def, hmuSq_zero, Real.sqrt_zero]

/-- Any bounded linear operator with finite range on `L²(X, μ)` has `μ`-norm zero when `μ` is
atomless. -/
theorem muNorm_eq_zero_of_hasFiniteRange [IsAtomless μ]
    {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hW : (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).HasFiniteRange) :
    muNorm μ W = 0 := by
  have hfin : FiniteDimensional ℂ (LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) :=
    Module.Finite.iff_fg.2 (LinearMap.hasFiniteRange_iff_range.1 hW)
  exact muNorm_eq_zero_of_finiteDimensional_range μ hfin

/-- Any compact operator on `L²(X, μ)` has `μ`-norm zero when `μ` is atomless. -/
theorem muNorm_eq_zero_of_isCompactOperator [IsAtomless μ]
    {W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hW : IsCompactOperator W) :
    muNorm μ W = 0 := by
  have hsv : Filter.Tendsto W.singularValue Filter.atTop (𝓝 0) := hW.tendsto_singularValue
  obtain ⟨R, hR, hRW⟩ := ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.1 hsv
  have hR_zero : ∀ n, muNorm μ (R n) = 0 := by
    intro n
    have hrank : Module.rank ℂ (LinearMap.range (R n : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) < ℵ₀ := by
      have hr : (R n).rank ≤ n := hR n
      exact lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0
    have hfin : FiniteDimensional ℂ (LinearMap.range (R n : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) :=
      Module.rank_lt_aleph0_iff.1 hrank
    exact muNorm_eq_zero_of_finiteDimensional_range μ hfin
  have hlim : Filter.Tendsto (fun n ↦ muNorm μ (R n)) Filter.atTop (𝓝 (muNorm μ W)) :=
    (continuous_muNorm μ).continuousAt.tendsto.comp hRW
  have hlim0 : Filter.Tendsto (fun n ↦ muNorm μ (R n)) Filter.atTop (𝓝 0) := by
    simp only [hR_zero, tendsto_const_nhds]
  exact tendsto_nhds_unique hlim hlim0

/-- Adding a compact operator preserves the `μ`-norm when `μ` is atomless. -/
theorem muNorm_add_isCompactOperator [IsAtomless μ]
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {W₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hW₀ : IsCompactOperator W₀) :
    muNorm μ (W + W₀) = muNorm μ W := by
  have h0 : muNorm μ W₀ = 0 := muNorm_eq_zero_of_isCompactOperator μ hW₀
  refine le_antisymm ?_ ?_
  · calc
      muNorm μ (W + W₀) ≤ muNorm μ W + muNorm μ W₀ := muNorm_add_le μ W W₀
      _ = muNorm μ W := by rw [h0, add_zero]
  · calc
      muNorm μ W = muNorm μ ((W + W₀) + (-W₀)) := by rw [add_neg_cancel_right]
      _ ≤ muNorm μ (W + W₀) + muNorm μ (-W₀) := muNorm_add_le μ (W + W₀) (-W₀)
      _ = muNorm μ (W + W₀) := by rw [muNorm_neg, h0, add_zero]

end CompactAndFiniteRank

section MultiplicationOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Canonical embedding `L∞(X, μ) → L²(X, μ)` on a finite measure space. -/
def toL2 (g : Lp ℂ ∞ μ) : Lp ℂ 2 μ :=
  MemLp.toLp (⇑g) ((Lp.memLp g).mono_exponent le_top)

theorem toL2_def (g : Lp ℂ ∞ μ) :
    toL2 μ g = MemLp.toLp (⇑g) ((Lp.memLp g).mono_exponent le_top) := by
  rw [toL2]

/-- `toL2 μ g` agrees with `g` almost everywhere. -/
theorem toL2_ae (g : Lp ℂ ∞ μ) : toL2 μ g =ᵐ[μ] g := by
  rw [toL2_def]
  exact MemLp.coeFn_toLp _

@[simp]
theorem toL2_zero : toL2 μ (0 : Lp ℂ ∞ μ) = 0 := by
  apply Lp.ext
  filter_upwards [toL2_ae μ 0, Lp.coeFn_zero ℂ ∞ μ, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 h3
  rw [h1, h2, h3]

@[simp]
theorem toL2_add (g₁ g₂ : Lp ℂ ∞ μ) :
    toL2 μ (g₁ + g₂) = toL2 μ g₁ + toL2 μ g₂ := by
  apply Lp.ext
  filter_upwards [toL2_ae μ (g₁ + g₂), Lp.coeFn_add g₁ g₂, Lp.coeFn_add (toL2 μ g₁) (toL2 μ g₂),
    toL2_ae μ g₁, toL2_ae μ g₂] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [Pi.add_apply, h4, h5]

@[simp]
theorem toL2_neg (g : Lp ℂ ∞ μ) : toL2 μ (-g) = -toL2 μ g := by
  apply Lp.ext
  filter_upwards [toL2_ae μ (-g), Lp.coeFn_neg g, Lp.coeFn_neg (toL2 μ g), toL2_ae μ g] with
    x h1 h2 h3 h4
  rw [h1, h2, h3]
  simp only [Pi.neg_apply, h4]

@[simp]
theorem toL2_sub (g₁ g₂ : Lp ℂ ∞ μ) :
    toL2 μ (g₁ - g₂) = toL2 μ g₁ - toL2 μ g₂ := by
  apply Lp.ext
  filter_upwards [toL2_ae μ (g₁ - g₂), Lp.coeFn_sub g₁ g₂, Lp.coeFn_sub (toL2 μ g₁) (toL2 μ g₂),
    toL2_ae μ g₁, toL2_ae μ g₂] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [Pi.sub_apply, h4, h5]

@[simp]
theorem toL2_smul (c : ℂ) (g : Lp ℂ ∞ μ) :
    toL2 μ (c • g) = c • toL2 μ g := by
  apply Lp.ext
  filter_upwards [toL2_ae μ (c • g), Lp.coeFn_smul c g, Lp.coeFn_smul c (toL2 μ g),
    toL2_ae μ g] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  simp only [Pi.smul_apply, h4]

/-- The squared `L²`-norm of `toL2 μ g` equals the integral of `‖g x‖²`. -/
theorem norm_toL2_sq_eq_integral (g : Lp ℂ ∞ μ) :
    ‖toL2 μ g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (toL2 μ g)]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae μ g] with x hx
  rw [hx]

/-- On a finite measure space, `‖g‖_{L²} ≤ √(μ(X)) ‖g‖_{L∞}`. -/
theorem norm_toL2_le_sqrt_measure_mul_norm (g : Lp ℂ ∞ μ) :
    ‖toL2 μ g‖ ≤ Real.sqrt (μ.real Set.univ) * ‖g‖ := by
  have hsq : ‖toL2 μ g‖ ^ 2 ≤ μ.real Set.univ * ‖g‖ ^ 2 := by
    rw [norm_toL2_sq_eq_integral]
    have hint_g : Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
      (Lp.memLp (toL2 μ g)).norm.integrable_sq.congr
        (by filter_upwards [toL2_ae μ g] with x hx; simp [hx])
    have hint_c : Integrable (fun _ : X ↦ ‖g‖ ^ 2) μ := integrable_const (‖g‖ ^ 2)
    have hae : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      filter_upwards [Lp.ae_norm_le_norm_top g] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    calc
      ∫ x, ‖g x‖ ^ 2 ∂μ ≤ ∫ _x, ‖g‖ ^ 2 ∂μ := integral_mono_ae hint_g hint_c hae
      _ = μ.real Set.univ * ‖g‖ ^ 2 := by simp [mul_comm]
  rw [← Real.sqrt_sq (norm_nonneg (toL2 μ g))]
  calc
    Real.sqrt (‖toL2 μ g‖ ^ 2) ≤ Real.sqrt (μ.real Set.univ * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (μ.real Set.univ) * ‖g‖ := by
      rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg g)]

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

/-- Any `g ∈ L∞(X, μ)` can be approximated in `L∞`-norm to within `ε > 0` by a simple function
subordinate to a finite `μ`-a.e. partition of `Set.univ`. -/
theorem approx_lpInfty_by_partition (g : Lp ℂ ∞ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : AEPartition μ Set.univ) (c : Fin χ.size → ℂ),
      ‖g - ∑ i : Fin χ.size,
          c i • indicatorConstLp ∞ (χ.measurableSet_part i)
            (measure_ne_top μ _) (1 : ℂ)‖ ≤ ε := by
  classical
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ‖g‖) := isCompact_closedBall 0 ‖g‖
  obtain ⟨t, _, ht_fin, hKt⟩ := hK.finite_cover_balls hε
  let s : Finset ℂ := ht_fin.toFinset
  let e : s ≃ Fin s.card := s.equivFin
  let c : Fin s.card → ℂ := fun i ↦ (e.symm i).1
  let B : Fin s.card → Set X := fun i ↦ (⇑g) ⁻¹' Metric.ball (c i) ε
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    Metric.isOpen_ball.measurableSet.preimage (Lp.stronglyMeasurable g).measurable
  let P : Fin s.card → Set X := fun i ↦ B i \ ⋃ (j : Fin s.card) (_ : j < i), B j
  have hP_meas : ∀ i, MeasurableSet (P i) := fun i ↦
    (hB_meas i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hB_meas j)
  let χ : AEPartition μ Set.univ :=
    { size := s.card
      part := P
      measurableSet_part := hP_meas
      ae_subset := fun _ ↦ by simp
      ae_cover := by
        have hsub : (Set.univ : Set X) \ ⋃ i, P i ⊆ {x | ¬ ‖g x‖ ≤ ‖g‖} := by
          intro x hx
          simp only [Set.mem_sdiff, mem_univ, mem_iUnion, true_and, not_exists] at hx
          intro hnorm
          have hmemK : g x ∈ Metric.closedBall (0 : ℂ) ‖g‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
          obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hKt hmemK)
          have hzs : z ∈ s := ht_fin.mem_toFinset.2 hzt
          let i₀ := e ⟨z, hzs⟩
          have hi₀ : x ∈ B i₀ := by
            have hc_eq : c i₀ = z := by simp [c, i₀]
            simpa [B, hc_eq] using hxz
          let nonempty_hits : (Finset.univ.filter fun i : Fin s.card ↦ x ∈ B i).Nonempty :=
            ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
          let imin := (Finset.univ.filter fun i : Fin s.card ↦ x ∈ B i).min' nonempty_hits
          have himin_mem : imin ∈ Finset.univ.filter fun i : Fin s.card ↦ x ∈ B i :=
            Finset.min'_mem _ nonempty_hits
          have hmin_B : x ∈ B imin := (Finset.mem_filter.1 himin_mem).2
          have hmin_not : x ∉ ⋃ (j : Fin s.card) (_ : j < imin), B j := by
            simp only [mem_iUnion, exists_prop, not_exists, not_and]
            intro j hj hjB
            have hle : imin ≤ j :=
              Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjB⟩)
            exact (not_lt_of_ge hle) hj
          exact hx imin ⟨hmin_B, hmin_not⟩
        have hnull : μ {x | ¬ ‖g x‖ ≤ ‖g‖} = 0 := ae_iff.1 (Lp.ae_norm_le_norm_top g)
        exact measure_mono_null hsub hnull
      ae_pairwiseDisjoint := fun i j hij ↦ by
        have hdisj : P i ∩ P j = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hxi hxj
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
          · exact hij rfl
          · exact hxi.2 (mem_iUnion₂.2 ⟨j, hgt, hxj.1⟩)
        simp [hdisj] }
  refine ⟨χ, c, ?_⟩
  let g' : Lp ℂ ∞ μ := ∑ i : Fin χ.size,
    c i • indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)
  refine Lp.norm_top_le_of_ae_bound hε.le ?_
  have hsum_ae : (⇑g' : X → ℂ) =ᵐ[μ] fun x ↦
      ∑ i : Fin χ.size,
        c i • (indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)) x := by
    filter_upwards [coeFn_finset_sum_lp μ Finset.univ (fun i : Fin χ.size ↦
      c i • indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)),
      ae_all_iff.2 fun i : Fin χ.size ↦ Lp.coeFn_smul (c i)
        (indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ))] with
      x hsum hsmul
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul i, Pi.smul_apply]
  have hind_ae : ∀ᵐ x ∂μ, ∀ i : Fin χ.size,
      (indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)) x =
        (χ.part i).indicator (fun _ ↦ (1 : ℂ)) x :=
    ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (μ := μ) (p := ∞)
      (hs := χ.measurableSet_part i) (hμs := measure_ne_top μ _) (c := (1 : ℂ))
  have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ i : Fin χ.size, χ.part i := by
    have hnot : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set X) \ ⋃ i : Fin χ.size, χ.part i :=
      measure_eq_zero_iff_ae_notMem.1 χ.ae_cover
    filter_upwards [hnot] with x hx
    by_contra hnotmem
    exact hx ⟨mem_univ x, hnotmem⟩
  filter_upwards [Lp.coeFn_sub g g', hsum_ae, hind_ae, hcov_ae] with x hsub hg' hind hcov
  rw [hsub, Pi.sub_apply, hg']
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hcov
  have huniq : ∀ i : Fin χ.size, i ≠ i₀ → x ∉ χ.part i := by
    intro i hine hxi
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · exact hi₀.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
    · exact hine rfl
    · exact hxi.2 (mem_iUnion₂.2 ⟨i₀, hgt, hi₀.1⟩)
  have hg'_eq : (∑ i : Fin χ.size,
      c i • (indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)) x) =
      c i₀ := by
    have hterm : ∀ i : Fin χ.size,
        c i • (indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)) x =
          if i = i₀ then c i₀ else 0 := by
      intro i
      rw [hind i]
      by_cases heq : i = i₀
      · subst heq
        simp [hi₀]
      · simp [heq, huniq i heq]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
    exact ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ i₀) h
  rw [hg'_eq]
  have hball : g x ∈ Metric.ball (c i₀) ε := hi₀.1
  rw [Metric.mem_ball, dist_eq_norm] at hball
  exact hball.le

private lemma simple_ae_eq_of_ae_subset
    (κ : AEPartition μ Set.univ) (c : Fin κ.size → ℂ) :
    let g' : Lp ℂ ∞ μ := ∑ k : Fin κ.size,
      c k • indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)
    (∀ᵐ x ∂μ, ∀ k : Fin κ.size, x ∈ κ.part k → g' x = c k) := by
  intro g'
  have hsum_ae : (⇑g' : X → ℂ) =ᵐ[μ] fun x ↦
      ∑ k : Fin κ.size,
        c k • (indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)) x := by
    filter_upwards [coeFn_finset_sum_lp μ Finset.univ (fun k : Fin κ.size ↦
      c k • indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)),
      ae_all_iff.2 fun k : Fin κ.size ↦ Lp.coeFn_smul (c k)
        (indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ))] with
      x hsum hsmul
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsmul k, Pi.smul_apply]
  have hind_ae : ∀ᵐ x ∂μ, ∀ k : Fin κ.size,
      (indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)) x =
        (κ.part k).indicator (fun _ ↦ (1 : ℂ)) x :=
    ae_all_iff.2 fun k ↦ indicatorConstLp_coeFn (μ := μ) (p := ∞)
      (hs := κ.measurableSet_part k) (hμs := measure_ne_top μ _) (c := (1 : ℂ))
  have hdisj_ae : ∀ᵐ x ∂μ, ∀ k₁ k₂ : Fin κ.size, k₁ ≠ k₂ → ¬ (x ∈ κ.part k₁ ∧ x ∈ κ.part k₂) :=
    ae_all_iff.2 fun k₁ ↦ ae_all_iff.2 fun k₂ ↦ by
      by_cases h : k₁ = k₂
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne h)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (κ.ae_pairwiseDisjoint k₁ k₂ h)] with
          x hx _
        exact hx
  filter_upwards [hsum_ae, hind_ae, hdisj_ae] with x hsum hind hdisj k₀ hxk₀
  rw [hsum]
  have hterm : ∀ k : Fin κ.size,
      c k • (indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)) x =
        if k = k₀ then c k₀ else 0 := by
    intro k
    rw [hind k]
    by_cases heq : k = k₀
    · subst heq
      simp [hxk₀]
    · have hnot : x ∉ κ.part k := fun hxk ↦ hdisj k k₀ heq ⟨hxk, hxk₀⟩
      simp [heq, hnot]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  exact ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ k₀) h

private lemma partitionMeanSq_simple_eq_norm_toL2_sq
    (κ χ' : AEPartition μ Set.univ) (c : Fin κ.size → ℂ)
    (k : Fin χ'.size → Fin κ.size) (hk : ∀ p, μ (χ'.part p \ κ.part (k p)) = 0) :
    let g' : Lp ℂ ∞ μ := ∑ i : Fin κ.size,
      c i • indicatorConstLp ∞ (κ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)
    partitionMeanSq μ χ' (Lp.multiplicationOperator (E := ℂ) g') = ‖toL2 μ g'‖ ^ 2 := by
  intro g'
  have hg'_ae := simple_ae_eq_of_ae_subset μ κ c
  have hpart_op : ∀ p : Fin χ'.size,
      Lp.multiplicationOperator (E := ℂ) g' ∘L projSet μ (χ'.measurableSet_part p) =
        c (k p) • projSet μ (χ'.measurableSet_part p) := by
    intro p
    ext f
    simp only [comp_apply, smul_apply]
    filter_upwards [Lp.multiplicationOperator_ae g' (projSet μ (χ'.measurableSet_part p) f),
      projSet_apply_ae μ (χ'.measurableSet_part p) f,
      Lp.coeFn_smul (c (k p)) (projSet μ (χ'.measurableSet_part p) f),
      measure_eq_zero_iff_ae_notMem.1 (hk p), hg'_ae] with x hmul hproj hsmul hnot hg'
    rw [hmul, hsmul, Pi.smul_apply, hproj]
    by_cases hxp : x ∈ χ'.part p
    · have hxk : x ∈ κ.part (k p) := by
        by_contra hnotk
        exact hnot ⟨hxp, hnotk⟩
      have hgx : g' x = c (k p) := hg' (k p) hxk
      simp [hxp, hgx, smul_eq_mul]
    · simp [hxp]
  have hM_eq : partitionMeanSq μ χ' (Lp.multiplicationOperator (E := ℂ) g') =
      ∑ p : Fin χ'.size, μ.real (χ'.part p) * ‖c (k p)‖ ^ 2 := by
    rw [partitionMeanSq_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hpart_op p, norm_smul, mul_pow, norm_projSet_sq_eq]
    split_ifs with hpos
    · ring
    · have h0 : μ (χ'.part p) = 0 := le_antisymm (not_lt.1 hpos) zero_le
      simp [measureReal_def, h0]
  have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ p : Fin χ'.size, χ'.part p := by
    have hnot : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set X) \ ⋃ p : Fin χ'.size, χ'.part p :=
      measure_eq_zero_iff_ae_notMem.1 χ'.ae_cover
    filter_upwards [hnot] with x hx
    by_contra hnotmem
    exact hx ⟨mem_univ x, hnotmem⟩
  have hdisj_ae : ∀ᵐ x ∂μ, ∀ p q : Fin χ'.size, p ≠ q → ¬ (x ∈ χ'.part p ∧ x ∈ χ'.part q) :=
    ae_all_iff.2 fun p ↦ ae_all_iff.2 fun q ↦ by
      by_cases h : p = q
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne h)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (χ'.ae_pairwiseDisjoint p q h)] with
          x hx _
        exact hx
  have hsub_ae : ∀ᵐ x ∂μ, ∀ p : Fin χ'.size, x ∈ χ'.part p → x ∈ κ.part (k p) :=
    ae_all_iff.2 fun p ↦ by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hk p)] with x hx hxp
      by_contra hnotk
      exact hx ⟨hxp, hnotk⟩
  have hnorm_eq : ‖toL2 μ g'‖ ^ 2 = ∑ p : Fin χ'.size, μ.real (χ'.part p) * ‖c (k p)‖ ^ 2 := by
    rw [norm_toL2_sq_eq_integral]
    have hae_sq : (fun x ↦ ‖g' x‖ ^ 2) =ᵐ[μ]
        fun x ↦ ∑ p : Fin χ'.size, (χ'.part p).indicator (fun _ ↦ ‖c (k p)‖ ^ 2) x := by
      filter_upwards [hg'_ae, hcov_ae, hdisj_ae, hsub_ae] with x hg' hcov hdisj hsub
      obtain ⟨p₀, hp₀⟩ := mem_iUnion.1 hcov
      have hgx : g' x = c (k p₀) := hg' (k p₀) (hsub p₀ hp₀)
      have hterm : ∀ p : Fin χ'.size,
          (χ'.part p).indicator (fun _ ↦ ‖c (k p)‖ ^ 2) x =
            if p = p₀ then ‖c (k p₀)‖ ^ 2 else 0 := by
        intro p
        by_cases heq : p = p₀
        · subst heq
          simp [hp₀]
        · have hnot : x ∉ χ'.part p := fun hxp ↦ hdisj p p₀ heq ⟨hxp, hp₀⟩
          simp [heq, hnot]
      rw [hgx, Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_ite_eq']
      exact (ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ p₀) h).symm
    rw [integral_congr_ae hae_sq,
      integral_finset_sum_real μ Finset.univ
        (fun p x ↦ (χ'.part p).indicator (fun _ ↦ ‖c (k p)‖ ^ 2) x)]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_indicator_const (‖c (k p)‖ ^ 2) (χ'.measurableSet_part p), smul_eq_mul]
    · intro p _
      exact (integrable_const (‖c (k p)‖ ^ 2)).indicator (χ'.measurableSet_part p)
  rw [hM_eq, hnorm_eq]

private lemma muNorm_multiplicationOperator_simple
    (κ : AEPartition μ Set.univ) (c : Fin κ.size → ℂ) :
    let g' : Lp ℂ ∞ μ := ∑ k : Fin κ.size,
      c k • indicatorConstLp ∞ (κ.measurableSet_part k) (measure_ne_top μ _) (1 : ℂ)
    muNorm μ (Lp.multiplicationOperator (E := ℂ) g') = ‖toL2 μ g'‖ := by
  intro g'
  have hsq : muNormSq μ (Lp.multiplicationOperator (E := ℂ) g') = ‖toL2 μ g'‖ ^ 2 := by
    refine le_antisymm ?_ ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
    · have h1 := partitionMeanSq_simple_eq_norm_toL2_sq μ κ κ c id fun k ↦ by simp
      exact (muNormSq_le_partitionMeanSq μ κ _).trans_eq h1
    · let χ' := χ.refine κ
      let k : Fin χ'.size → Fin κ.size := fun p ↦
        (finProdFinEquiv.symm (p.cast (AEPartition.refine_size χ κ))).2
      have hk : ∀ p, μ (χ'.part p \ κ.part (k p)) = 0 := by
        intro p
        rw [AEPartition.refine_part]
        simp [k, sdiff_eq_empty.2 inter_subset_right]
      have h1 := partitionMeanSq_simple_eq_norm_toL2_sq μ κ χ' c k hk
      exact h1.symm.trans_le (partitionMeanSq_refine_le_left μ χ κ _)
  rw [muNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The `μ`-norm of a multiplication operator on `L²(X, μ)` equals the `L²`-norm of its
`L∞`-symbol: `‖M_g‖_μ = ‖g‖_{L²}`. -/
theorem muNorm_multiplicationOperator (g : Lp ℂ ∞ μ) :
    muNorm μ (Lp.multiplicationOperator (E := ℂ) g) = ‖toL2 μ g‖ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let C : ℝ := 2 * Real.sqrt (μ.real Set.univ) + 1
  have hC : 0 < C := by positivity
  obtain ⟨χ, c, hg'⟩ := approx_lpInfty_by_partition μ g (div_pos hε hC)
  let g' : Lp ℂ ∞ μ := ∑ i : Fin χ.size,
    c i • indicatorConstLp ∞ (χ.measurableSet_part i) (measure_ne_top μ _) (1 : ℂ)
  have h1 : |muNorm μ (Lp.multiplicationOperator (E := ℂ) g) -
      muNorm μ (Lp.multiplicationOperator (E := ℂ) g')| ≤
      Real.sqrt (μ.real Set.univ) * (ε / C) := by
    calc
      |muNorm μ (Lp.multiplicationOperator (E := ℂ) g) -
          muNorm μ (Lp.multiplicationOperator (E := ℂ) g')|
          ≤ Real.sqrt (μ.real Set.univ) *
              ‖Lp.multiplicationOperator (E := ℂ) g' -
                Lp.multiplicationOperator (E := ℂ) g‖ := by
            rw [abs_sub_comm]
            exact abs_muNorm_sub_muNorm_le_sqrt_measure_mul μ _ _
      _ = Real.sqrt (μ.real Set.univ) * ‖Lp.multiplicationOperator (E := ℂ) (g - g')‖ := by
        have hsub : Lp.multiplicationOperator (E := ℂ) g' -
            Lp.multiplicationOperator (E := ℂ) g =
            -(Lp.multiplicationOperator (E := ℂ) (g - g')) := by
          rw [sub_eq_add_neg g g', Lp.multiplicationOperator_add, ← neg_one_smul ℂ g',
            Lp.multiplicationOperator_smul, neg_one_smul, neg_add_rev, neg_neg, ← sub_eq_add_neg]
        rw [hsub, norm_neg]
      _ ≤ Real.sqrt (μ.real Set.univ) * ‖g - g'‖ := by
        gcongr
        exact Lp.norm_multiplicationOperator_le (g - g')
      _ ≤ Real.sqrt (μ.real Set.univ) * (ε / C) := by gcongr
  have h2 : |‖toL2 μ g‖ - ‖toL2 μ g'‖| ≤ Real.sqrt (μ.real Set.univ) * (ε / C) := by
    calc
      |‖toL2 μ g‖ - ‖toL2 μ g'‖| ≤ ‖toL2 μ g - toL2 μ g'‖ := abs_norm_sub_norm_le _ _
      _ = ‖toL2 μ (g - g')‖ := by rw [toL2_sub]
      _ ≤ Real.sqrt (μ.real Set.univ) * ‖g - g'‖ := norm_toL2_le_sqrt_measure_mul_norm μ (g - g')
      _ ≤ Real.sqrt (μ.real Set.univ) * (ε / C) := by gcongr
  have heq_simple : muNorm μ (Lp.multiplicationOperator (E := ℂ) g') = ‖toL2 μ g'‖ :=
    muNorm_multiplicationOperator_simple μ χ c
  rw [Real.dist_eq]
  calc
    |muNorm μ (Lp.multiplicationOperator (E := ℂ) g) - ‖toL2 μ g‖|
        = |(muNorm μ (Lp.multiplicationOperator (E := ℂ) g) -
              muNorm μ (Lp.multiplicationOperator (E := ℂ) g')) +
            (‖toL2 μ g'‖ - ‖toL2 μ g‖)| := by
          rw [heq_simple]
          ring_nf
    _ ≤ |muNorm μ (Lp.multiplicationOperator (E := ℂ) g) -
            muNorm μ (Lp.multiplicationOperator (E := ℂ) g')| +
          |‖toL2 μ g'‖ - ‖toL2 μ g‖| := abs_add_le _ _
    _ = |muNorm μ (Lp.multiplicationOperator (E := ℂ) g) -
            muNorm μ (Lp.multiplicationOperator (E := ℂ) g')| +
          |‖toL2 μ g‖ - ‖toL2 μ g'‖| := by rw [abs_sub_comm ‖toL2 μ g'‖ ‖toL2 μ g‖]
    _ ≤ Real.sqrt (μ.real Set.univ) * (ε / C) + Real.sqrt (μ.real Set.univ) * (ε / C) :=
      add_le_add h1 h2
    _ = (2 * Real.sqrt (μ.real Set.univ)) * (ε / C) := by ring
    _ ≤ C * (ε / C) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = ε := mul_div_cancel₀ ε hC.ne'

end MultiplicationOperators

end Papers.arxiv_2112_15073
