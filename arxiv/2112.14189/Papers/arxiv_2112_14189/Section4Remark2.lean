module

public import Papers.arxiv_2112_14189.Section4Remark1
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Probability.BrownianMotion.Martingale
public import TauCeti.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.Probability.Distributions.Gaussian.Moments

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Functional Equations for Non-Anticipative Functionals: Remark 2 Preparation

Provides supporting definitions and lemmas for Remark 2 of `arXiv:2112.14189v1`
(`main.tex`, lines 756–758):

1. `IsStochasticExponentialOn` and `remark_2_kernel_in_classC` showing that
   `𝒦(t, s) = v(t) 1_{[0, t)}(s)` yields a class-`𝒞` solution `exp(v(t)(X_t - ½ Q_t))`.
2. Variation measurability (`eVariationOn_Icc_continuous_toReal`, `ratGridVar`,
   `eVariationOn_Icc_eq_iSup_ratGridVar`) and Brownian lower moment bound
   (`abs_brownian_sub_half_time_integral_ge`).
3. Concrete continuous non-BV kernel `remark2NonBVKernelFn` (`remark2NonBVKernelFn_continuous`,
   `remark2NonBVKernelFn_not_boundedVariationOn`).

## Main declarations

* `Papers.arxiv_2112_14189.IsStochasticExponentialOn`, `isStochasticExponentialOn_def`,
  `isStochasticExponentialOn_iff`
* `Papers.arxiv_2112_14189.remark_2_kernel_in_classC`
* `Papers.arxiv_2112_14189.eVariationOn_Icc_continuous_toReal`, `ratGridVar`,
  `eVariationOn_Icc_eq_iSup_ratGridVar`, `abs_brownian_sub_half_time_integral_ge`
* `Papers.arxiv_2112_14189.remark2NonBVKernelFn`, `remark2NonBVKernelFn_continuous`,
  `remark2NonBVKernelFn_not_boundedVariationOn`

## Source correspondence

* `main.tex` (Section 4, Remark 2, lines 756–758):
  `IsStochasticExponentialOn`, `remark_2_kernel_in_classC`, and `remark2NonBVKernelFn`.

## Formalization notes

* None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-- A positive process `U` is a **stochastic exponential on `[0, T]`** if there exists a continuous
semimartingale `Z ∈ 𝒮` (`IsContinuousSemimartingaleDecomp ℱ P Z M_Z A_Z Q_Z`) such that
`U t =ᵐ[P] doleansDadeExp Z Q_Z t` for every `t : ℝ≥0` with `(t : ℝ) ≤ T`. -/
def IsStochasticExponentialOn {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (U : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ Z M_Z A_Z Q_Z : ℝ≥0 → Ω → ℝ,
    IsContinuousSemimartingaleDecomp ℱ P Z M_Z A_Z Q_Z ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T → U t =ᵐ[P] doleansDadeExp Z Q_Z t

/-- Definitional unfolding lemma for `IsStochasticExponentialOn`. -/
theorem isStochasticExponentialOn_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ) (U : ℝ≥0 → Ω → ℝ) :
    IsStochasticExponentialOn ℱ P T U =
      (∃ Z M_Z A_Z Q_Z : ℝ≥0 → Ω → ℝ,
        IsContinuousSemimartingaleDecomp ℱ P Z M_Z A_Z Q_Z ∧
          ∀ t : ℝ≥0, (t : ℝ) ≤ T → U t =ᵐ[P] doleansDadeExp Z Q_Z t) := rfl

/-- Definitional `↔` characterization of `IsStochasticExponentialOn`. -/
@[simp, grind =]
theorem isStochasticExponentialOn_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ} {U : ℝ≥0 → Ω → ℝ} :
    IsStochasticExponentialOn ℱ P T U ↔
      ∃ Z M_Z A_Z Q_Z : ℝ≥0 → Ω → ℝ,
        IsContinuousSemimartingaleDecomp ℱ P Z M_Z A_Z Q_Z ∧
          ∀ t : ℝ≥0, (t : ℝ) ≤ T → U t =ᵐ[P] doleansDadeExp Z Q_Z t := Iff.rfl

/-- **Remark 2 (class `𝒞` construction)**: for any continuous `v : ℝ → ℝ` and `0 ≤ T`, the
kernel `𝒦(t, s) = v(t) 1_{[0, t)}(s)` satisfies `IsKernelSolutionCondition T hT 𝒦`, its
`kernelFunctional` belongs to `𝒞` and solves `SolvesNonAnticipativeEq`, and for every `X ∈ 𝒮` and
`t ∈ [0, T]`, `F t X =ᵐ[P] fun ω ↦ exp(v(t) * (X_t(ω) - ½ Q_t(ω)))`. -/
theorem remark_2_kernel_in_classC {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ}
    (hv_cont : Continuous v) :
    let 𝒦 : ℝ → ℝ → ℝ := fun t s ↦ if 0 ≤ s ∧ s < t then v t else 0
    ∃ hK : IsKernelSolutionCondition T hT 𝒦,
      let F := kernelFunctional ℱ P T hT 𝒦 hK.2.2.choose
      IsInClassC ℱ P T F ∧ SolvesNonAnticipativeEq ℱ P T F ∧
        ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
          ∀ t : ℝ≥0, (t : ℝ) ≤ T →
            F (t : ℝ) X =ᵐ[P] fun ω ↦ Real.exp (v (t : ℝ) * (X t ω - (1 / 2 : ℝ) * Q t ω)) := by
  intro 𝒦
  have hK_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, t ≤ s → 𝒦 t s = 0 := fun t _ s hts ↦ by
    dsimp only [𝒦]; rw [ite_eq_right fun h ↦ hts.not_gt h.2]
  have hK_cad : ∀ t ∈ Set.Icc (0 : ℝ) T, IsCadlag (𝒦 t) := fun t ht ↦ by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rcases lt_or_ge x 0 with hx0 | hx0
      · refine continuousWithinAt_const.congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhdsGT hx0] with y hy
              dsimp only [𝒦]; rw [ite_eq_right fun h ↦ hy.2.not_ge h.1])
          (by dsimp only [𝒦]; rw [ite_eq_right fun h ↦ hx0.not_ge h.1])
      · rcases lt_or_ge x t with hxt | htx
        · refine continuousWithinAt_const.congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhdsGT hxt] with y hy
                dsimp only [𝒦]; rw [ite_eq_left ⟨hx0.trans hy.1.le, hy.2⟩])
            (by dsimp only [𝒦]; rw [ite_eq_left ⟨hx0, hxt⟩])
        · refine continuousWithinAt_const.congr_of_eventuallyEq
            (by filter_upwards [self_mem_nhdsWithin] with y hy
                dsimp only [𝒦]
                rw [ite_eq_right fun h ↦ (htx.trans (Set.mem_Ioi.mp hy).le).not_gt h.2])
            (by dsimp only [𝒦]; rw [ite_eq_right fun h ↦ htx.not_gt h.2])
    · rcases le_or_gt x 0 with hx0 | hx0
      · exact ⟨0, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
          dsimp only [𝒦]; rw [ite_eq_right fun h ↦ ((Set.mem_Iio.mp hy).trans_le hx0).not_ge h.1])⟩
      · rcases le_or_gt x t with hxt | htx
        · refine ⟨v t, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT hx0] with y hy
          dsimp only [𝒦]; rw [ite_eq_left ⟨hy.1.le, hy.2.trans_le hxt⟩]
        · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [Ioo_mem_nhdsLT htx] with y hy
          dsimp only [𝒦]; rw [ite_eq_right fun h ↦ hy.1.le.not_gt h.2]
  have hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T) := fun t _ ↦ by
    have h_mon : Monotone (fun s : ℝ ↦ if t ≤ s then (1 : ℝ) else 0) := fun x y hxy ↦ by
      by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;> simp [hx, hy]; linarith
    have hv_bv : BoundedVariationOn (fun _ : ℝ ↦ v t) (Set.Icc 0 T) :=
      monotoneOn_const.boundedVariationOn (C := |v t|) fun _ _ ↦ le_rfl
    have h1_bv : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 T) :=
      monotoneOn_const.boundedVariationOn (C := 1) fun _ _ ↦ by norm_num
    have h2_bv : BoundedVariationOn (fun s : ℝ ↦ if t ≤ s then (1 : ℝ) else 0) (Set.Icc 0 T) :=
      (h_mon.monotoneOn _).boundedVariationOn (C := 1) fun s _ ↦ by
        by_cases h : t ≤ s <;> simp [h]
    refine (hv_bv.fun_mul (h1_bv.sub h2_bv)).congr fun s hs ↦ ?_
    dsimp only [𝒦]; by_cases hst : s < t
    · simp [(Set.mem_Icc.mp hs).1, hst, hst.not_ge]
    · simp [(Set.mem_Icc.mp hs).1, hst, not_lt.mp hst]
  have hK_pair (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
      stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) ω =
        -v t * (ω ⟨t, ht⟩ - ω ⟨0, left_mem_Icc.mpr hT⟩) := by
    have hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt (𝒦 t) (Set.Icc s T) s := fun s _ ↦
      (continuousWithinAt_Ioi_iff_Ici.mp ((hK_cad t ht).isRightContinuous s)).mono
        Icc_subset_Ici_self
    rcases eq_or_lt_of_le (Set.mem_Icc.mp ht).1 with rfl | ht_pos
    · have hK0 : ∀ s, 𝒦 0 s = 0 := fun s ↦ by
        dsimp only [𝒦]; rw [ite_eq_right fun h ↦ h.1.not_gt h.2]
      have hvm0 : (hK_bv 0 ht).vectorMeasureIcc hT = 0 := by
        rw [eq_comm, (hK_bv 0 ht).eq_vectorMeasureIcc_iff hT hK_rc]
        exact ⟨VectorMeasure.restrict_zero, fun x _ ↦ by simp [hK0]⟩
      rw [stieltjesPairingIcc_def, hK0 0, mul_zero, zero_add, hvm0]; simp
    · have hT_pos : 0 < T := ht_pos.trans_le (Set.mem_Icc.mp ht).2
      let μ := (hK_bv t ht).vectorMeasureIcc hT
      let τ (m i : ℕ) : ℝ := ((min i (2 ^ m) : ℕ) : ℝ) * T / (2 : ℝ) ^ m
      have hτ_mono (m : ℕ) : Monotone (τ m) := fun i j hij ↦ by
        dsimp only [τ]; gcongr
      have hτ_zero (m : ℕ) : τ m 0 = 0 := by simp [τ]
      have hτ_last (m : ℕ) : τ m (2 ^ m) = T := by
        dsimp only [τ]; rw [min_self]; push_cast; exact mul_div_cancel_left₀ _ (by positivity)
      have hτ_step (m i : ℕ) (hi : i < 2 ^ m) : τ m (i + 1) - τ m i = T / (2 : ℝ) ^ m := by
        dsimp only [τ]; rw [min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le]; push_cast; ring
      have hpow0 : Tendsto (fun m : ℕ ↦ T / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        rw [show (fun m : ℕ ↦ T / (2 : ℝ) ^ m) = fun m ↦ T * ((1 / 2 : ℝ) ^ m) from
          funext fun m ↦ by rw [one_div_pow, div_eq_mul_inv, one_div]]
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T
      let f : ℝ → ℝ := Function.extend Subtype.val ω 0
      have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
        (ω.continuous.Icc_extend'.continuousOn).congr fun x hx ↦ by
          rw [Set.IccExtend_of_mem hT ω hx]; exact Subtype.val_injective.extend_apply ω 0 ⟨x, hx⟩
      have hriem := MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc (a := 0) (b := T)
        (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := f) hf_cont
        (τ := τ) (ξ := τ) (n := (2 ^ ·)) (fun m _ _ hij ↦ hτ_mono m hij)
        hτ_zero hτ_last (fun m i _ ↦ ⟨le_rfl, hτ_mono m (Nat.le_succ i)⟩)
        (fun m i hi ↦ (hτ_step m i hi).le) hpow0
      let idx (m : ℕ) : ℕ := ⌈(2 : ℝ) ^ m * t / T⌉₊ - 1
      have hidx_pos (m : ℕ) : 1 ≤ ⌈(2 : ℝ) ^ m * t / T⌉₊ := by
        rw [Nat.one_le_ceil_iff]; positivity
      have hidx_le (m : ℕ) : ⌈(2 : ℝ) ^ m * t / T⌉₊ ≤ 2 ^ m := by
        rw [Nat.ceil_le]
        calc (2 : ℝ) ^ m * t / T ≤ (2 : ℝ) ^ m * T / T := by gcongr; exact (Set.mem_Icc.mp ht).2
          _ = ((2 ^ m : ℕ) : ℝ) := by rw [mul_div_cancel_right₀ _ hT_pos.ne']; push_cast; rfl
      have hidx_lt (m : ℕ) : idx m < 2 ^ m := by
        have := hidx_pos m; have := hidx_le m; dsimp [idx]; omega
      have ht_in (m : ℕ) : τ m (idx m) < t ∧ t ≤ τ m (idx m + 1) := by
        have hsucc : idx m + 1 = ⌈(2 : ℝ) ^ m * t / T⌉₊ := by
          have := hidx_pos m; dsimp [idx]; omega
        have hlow : (idx m : ℝ) < (2 : ℝ) ^ m * t / T := by
          by_contra hle; push Not at hle
          have := Nat.ceil_le.mpr hle; omega
        have hhi : (2 : ℝ) ^ m * t / T ≤ ((idx m + 1 : ℕ) : ℝ) := by
          simpa only [← hsucc] using Nat.le_ceil ((2 : ℝ) ^ m * t / T)
        refine ⟨?_, ?_⟩
        · dsimp only [τ]; rw [min_eq_left (hidx_lt m).le, div_lt_iff₀ (by positivity)]
          calc ((idx m : ℝ) * T) < ((2 : ℝ) ^ m * t / T) * T := by gcongr
            _ = t * (2 : ℝ) ^ m := by rw [div_mul_cancel₀ _ hT_pos.ne', mul_comm]
        · dsimp only [τ]
          rw [min_eq_left (Nat.succ_le_of_lt (hidx_lt m)), le_div_iff₀ (by positivity)]
          calc t * (2 : ℝ) ^ m = ((2 : ℝ) ^ m * t / T) * T := by
                rw [div_mul_cancel₀ _ hT_pos.ne', mul_comm]
            _ ≤ ((idx m + 1 : ℕ) : ℝ) * T := by gcongr
      have hsum_eq (m : ℕ) :
          (∑ i ∈ Finset.range (2 ^ m),
            (ContinuousLinearMap.lsmul ℝ ℝ) (f (τ m i))
              (μ (Set.Ioc (τ m i) (τ m (i + 1))))) =
            -v t * f (τ m (idx m)) := by
        rw [Finset.sum_eq_single (idx m)]
        · have hmem1 : τ m (idx m) ∈ Set.Icc 0 T :=
            ⟨by dsimp [τ]; positivity, (hτ_mono m (hidx_lt m).le).trans_eq (hτ_last m)⟩
          have hmem2 : τ m (idx m + 1) ∈ Set.Icc 0 T :=
            ⟨by dsimp [τ]; positivity,
              (hτ_mono m (Nat.succ_le_of_lt (hidx_lt m))).trans_eq (hτ_last m)⟩
          rw [(hK_bv t ht).vectorMeasureIcc_Ioc hT (hK_rc _ hmem1) (hK_rc _ hmem2)
            hmem1 hmem2 (hτ_mono m (Nat.le_succ _)),
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          dsimp only [𝒦]
          rw [ite_eq_right (fun h ↦ (ht_in m).2.not_gt h.2),
            ite_eq_left ⟨(Set.mem_Icc.mp hmem1).1, (ht_in m).1⟩, zero_sub, mul_comm]
        · intro j hj hji
          have hmem1 : τ m j ∈ Set.Icc 0 T :=
            ⟨by dsimp [τ]; positivity,
              (hτ_mono m (Finset.mem_range.mp hj).le).trans_eq (hτ_last m)⟩
          have hmem2 : τ m (j + 1) ∈ Set.Icc 0 T :=
            ⟨by dsimp [τ]; positivity,
              (hτ_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans_eq (hτ_last m)⟩
          rw [(hK_bv t ht).vectorMeasureIcc_Ioc hT (hK_rc _ hmem1) (hK_rc _ hmem2)
            hmem1 hmem2 (hτ_mono m (Nat.le_succ _)),
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · have h2 : τ m (j + 1) < t :=
              (hτ_mono m (Nat.succ_le_of_lt hlt)).trans_lt (ht_in m).1
            dsimp only [𝒦]
            rw [ite_eq_left ⟨(Set.mem_Icc.mp hmem2).1, h2⟩,
              ite_eq_left ⟨(Set.mem_Icc.mp hmem1).1, (hτ_mono m (Nat.le_succ j)).trans_lt h2⟩,
              sub_self, mul_zero]
          · have h1 : t ≤ τ m j := (ht_in m).2.trans (hτ_mono m (Nat.succ_le_of_lt hgt))
            dsimp only [𝒦]
            rw [ite_eq_right (fun h ↦ (h1.trans (hτ_mono m (Nat.le_succ j))).not_gt h.2),
              ite_eq_right (fun h ↦ h1.not_gt h.2), sub_self, mul_zero]
        · intro hni; exact absurd (Finset.mem_range.mpr (hidx_lt m)) hni
      have hτ_tend : Tendsto (fun m ↦ τ m (idx m)) atTop (𝓝 t) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using tendsto_const_nhds (x := t) |>.sub hpow0)
          tendsto_const_nhds
          (fun m ↦ by linarith [(ht_in m).2, hτ_step m (idx m) (hidx_lt m)])
          (fun m ↦ (ht_in m).1.le)
      have h_int_lim : Tendsto (fun m ↦ -v t * f (τ m (idx m))) atTop
          (𝓝 (-v t * f t)) := by
        refine tendsto_const_nhds.mul ((hf_cont t ht).tendsto.comp ?_)
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tend
          (.of_forall fun m ↦
            ⟨by dsimp [τ]; positivity, (ht_in m).1.le.trans (Set.mem_Icc.mp ht).2⟩)
      have hint_eq : ∫ᵛ s in Set.Ioc 0 T, f s ∂• μ = -v t * ω ⟨t, ht⟩ := by
        have h1 := tendsto_nhds_unique (hriem.congr hsum_eq) h_int_lim
        rw [h1]; congr 1; exact Subtype.val_injective.extend_apply ω 0 ⟨t, ht⟩
      rw [stieltjesPairingIcc_def, hint_eq]
      change ω ⟨0, left_mem_Icc.mpr hT⟩ * 𝒦 t 0 + -v t * ω ⟨t, ht⟩ = _
      dsimp only [𝒦]; rw [ite_eq_left ⟨le_rfl, ht_pos⟩]; ring
  have hK_cond : IsKernelSolutionCondition T hT 𝒦 := ⟨hK_zero, hK_cad, hK_bv, fun ω ↦ by
    have hfn : (fun t : Set.Icc (0 : ℝ) T ↦
        stieltjesPairingIcc T hT (𝒦 t.1) (hK_bv t.1 t.2) ω) =
        fun t : Set.Icc (0 : ℝ) T ↦ -v t.1 * (ω t - ω ⟨0, left_mem_Icc.mpr hT⟩) :=
      funext fun t ↦ hK_pair t.1 t.2 ω
    rw [hfn]
    exact (hv_cont.comp continuous_subtype_val).neg.mul
      (ω.continuous.sub continuous_const)⟩
  obtain ⟨hC, hSol, _⟩ := theorem_3_converse (ℱ := ℱ) (P := P) hT hK_cond
  refine ⟨hK_cond, hC, hSol, fun X M A Q hX t ht ↦ ?_⟩
  have ht_icc : (t : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨t.coe_nonneg, ht⟩
  filter_upwards [kernelFunctional_ae_eq_of_decomp hT hK_cond.2.2.choose hX ht_icc,
    hX.zero_ae_eq, hX.isLocalPredictableQuadVar.zero_ae_eq,
    hX.ae_continuous_process, hX.isLocalPredictableQuadVar.ae_continuous]
    with ω hω hx0 hq0 hxc hqc
  have hx0' : X 0 ω = 0 := hx0; have hq0' : Q 0 ω = 0 := hq0
  have hcont_sub : Continuous (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) :=
    hxc.sub (continuous_const.mul hqc)
  have h_pair := hK_pair (t : ℝ) ht_icc (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))
  have hp_t : pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) ⟨(t : ℝ), ht_icc⟩ =
      X t ω - (1 / 2 : ℝ) * Q t ω := by
    rw [pathToIcc_of_continuous hcont_sub]; rfl
  have hp_0 : pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
    rw [pathToIcc_of_continuous hcont_sub]; change X 0 ω - (1 / 2 : ℝ) * Q 0 ω = 0
    rw [hx0', hq0']; ring
  rw [hω, h_pair, hp_t, hp_0, sub_zero, neg_mul, neg_neg]

/-- Cumulative total variation of a continuous locally BV function on `[0, t]` is continuous. -/
lemma eVariationOn_Icc_continuous_toReal {f : ℝ≥0 → ℝ} (hf_cont : Continuous f)
    (hf_bv : LocallyBoundedVariationOn f univ) :
    Continuous (fun t : ℝ≥0 ↦ (eVariationOn f (Set.Icc 0 t)).toReal) := by
  rw [continuous_iff_continuousAt]; intro t
  have hfin (u : ℝ≥0) : eVariationOn f (Set.Icc 0 u) ≠ ⊤ := by
    have h := hf_bv 0 u (mem_univ 0) (mem_univ u)
    rwa [Set.univ_inter] at h
  have hleft : Tendsto (fun y : ℝ≥0 ↦ (eVariationOn f (Set.Icc 0 y)).toReal) (𝓝[<] t)
      (𝓝 (eVariationOn f (Set.Icc 0 t)).toReal) := by
    have hvar : Tendsto (fun y : ℝ≥0 ↦ eVariationOn f (Set.univ ∩ Set.Icc y t))
        (𝓝[Set.univ ∩ Set.Iio t] t) (𝓝 (edist (f t) (f t))) :=
      hf_bv.tendsto_eVariationOn_Icc_left (hf_cont.continuousWithinAt) (mem_univ t)
    simp only [Set.univ_inter, edist_self] at hvar
    have hsub : Tendsto (fun y : ℝ≥0 ↦ (eVariationOn f (Set.Icc y t)).toReal) (𝓝[<] t) (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvar
    have heq : ∀ᶠ y in 𝓝[<] t,
        (eVariationOn f (Set.Icc 0 y)).toReal =
          (eVariationOn f (Set.Icc 0 t)).toReal - (eVariationOn f (Set.Icc y t)).toReal := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_le : y ≤ t := (Set.mem_Iio.mp hy).le
      have hadd := eVariationOn.Icc_add_Icc f zero_le hy_le (s := univ) (mem_univ y)
      simp only [Set.univ_inter] at hadd
      have hto := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (hfin y) (ne_top_of_le_ne_top (hfin t)
        (eVariationOn.mono f (Set.Icc_subset_Icc_left zero_le)))] at hto
      linarith
    simpa only [sub_zero] using (tendsto_const_nhds.sub hsub).congr' (heq.mono fun _ h ↦ h.symm)
  have hright : Tendsto (fun y : ℝ≥0 ↦ (eVariationOn f (Set.Icc 0 y)).toReal) (𝓝[>] t)
      (𝓝 (eVariationOn f (Set.Icc 0 t)).toReal) := by
    have hvar : Tendsto (fun y : ℝ≥0 ↦ eVariationOn f (Set.univ ∩ Set.Icc t y))
        (𝓝[Set.univ ∩ Set.Ioi t] t) (𝓝 (edist (f t) (f t))) :=
      hf_bv.tendsto_eVariationOn_Icc_right (hf_cont.continuousWithinAt) (mem_univ t)
    simp only [Set.univ_inter, edist_self] at hvar
    have hsub : Tendsto (fun y : ℝ≥0 ↦ (eVariationOn f (Set.Icc t y)).toReal) (𝓝[>] t) (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvar
    have heq : ∀ᶠ y in 𝓝[>] t,
        (eVariationOn f (Set.Icc 0 y)).toReal =
          (eVariationOn f (Set.Icc 0 t)).toReal + (eVariationOn f (Set.Icc t y)).toReal := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_ge : t ≤ y := (Set.mem_Ioi.mp hy).le
      have hadd := eVariationOn.Icc_add_Icc f zero_le hy_ge (s := univ) (mem_univ t)
      simp only [Set.univ_inter] at hadd
      have hto := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (hfin t) (ne_top_of_le_ne_top (hfin y)
        (eVariationOn.mono f (Set.Icc_subset_Icc_left zero_le)))] at hto
      exact hto.symm
    simpa only [add_zero] using (tendsto_const_nhds.add hsub).congr' (heq.mono fun _ h ↦ h.symm)
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩

/-- Rational-grid variation sum of `f` on `[0, t]` associated with a finite sequence in `ℚ`. -/
def ratGridVar (f : ℝ≥0 → ℝ) (t : ℝ≥0) (p : Σ m : ℕ, Fin (m + 1) → ℚ) : ℝ≥0∞ :=
  if Monotone p.2 ∧ ∀ i, 0 ≤ p.2 i ∧ ((p.2 i : ℚ) : ℝ) ≤ (t : ℝ) then
    ENNReal.ofReal (∑ i : Fin p.1,
      |f (Real.toNNReal ((p.2 i.succ : ℚ) : ℝ)) -
        f (Real.toNNReal ((p.2 i.castSucc : ℚ) : ℝ))|)
  else 0

/-- Definitional unfolding lemma for `ratGridVar`. -/
theorem ratGridVar_def :
    ratGridVar = fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) (p : Σ m : ℕ, Fin (m + 1) → ℚ) ↦
      if Monotone p.2 ∧ ∀ i, 0 ≤ p.2 i ∧ ((p.2 i : ℚ) : ℝ) ≤ (t : ℝ) then
        ENNReal.ofReal (∑ i : Fin p.1,
          |f (Real.toNNReal ((p.2 i.succ : ℚ) : ℝ)) -
            f (Real.toNNReal ((p.2 i.castSucc : ℚ) : ℝ))|)
      else 0 := rfl

/-- Pointwise evaluation formula for `ratGridVar`. -/
@[simp, grind =]
theorem ratGridVar_apply (f : ℝ≥0 → ℝ) (t : ℝ≥0) (p : Σ m : ℕ, Fin (m + 1) → ℚ) :
    ratGridVar f t p =
      if Monotone p.2 ∧ ∀ i, 0 ≤ p.2 i ∧ ((p.2 i : ℚ) : ℝ) ≤ (t : ℝ) then
        ENNReal.ofReal (∑ i : Fin p.1,
          |f (Real.toNNReal ((p.2 i.succ : ℚ) : ℝ)) -
            f (Real.toNNReal ((p.2 i.castSucc : ℚ) : ℝ))|)
      else 0 := rfl

private lemma monotone_snoc {k : ℕ} {α : Type*} [Preorder α] {q : Fin (k + 1) → α} {x : α}
    (hq : Monotone q) (hx : q (Fin.last k) ≤ x) : Monotone (Fin.snoc q x) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i' => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (hq (Fin.le_last i')).trans hx
  | cast j' =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (Fin.castSucc_lt_last j').not_ge
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      exact hq (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma exists_rat_chain_near (u : ℕ → ℝ≥0) (hu_mono : Monotone u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ m : ℕ, ∃ q : Fin (m + 1) → ℚ, Monotone q ∧
      ∀ i : Fin (m + 1), 0 ≤ q i ∧ ((q i : ℚ) : ℝ) ≤ (u i.1 : ℝ) ∧
        (u i.1 : ℝ) - δ < ((q i : ℚ) : ℝ) := by
  intro m
  induction m with
  | zero =>
    rcases eq_or_lt_of_le (u 0).coe_nonneg with h0 | hpos
    · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩
      simp [← h0, hδ]
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hpos (sub_lt_self (u 0 : ℝ) hδ))
      refine ⟨fun _ ↦ r, fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩
      simp only [Fin.val_eq_zero i]
      exact ⟨Rat.cast_nonneg.mp (le_of_lt ((le_max_left _ _).trans_lt hr1)), hr2.le,
        (le_max_right _ _).trans_lt hr1⟩
  | succ k ih =>
    obtain ⟨q, hq_mono, hq_prop⟩ := ih
    let last : Fin (k + 1) := Fin.last k
    have hq_last := hq_prop last
    rcases eq_or_lt_of_le (hu_mono (Nat.le_succ k)) with heq | hlt
    · refine ⟨Fin.snoc q (q last), monotone_snoc hq_mono le_rfl, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [last, heq] using hq_last
      · simpa [Fin.snoc_castSucc] using hq_prop i'
    · have h_lt_r : max ((q last : ℚ) : ℝ) ((u (k + 1) : ℝ) - δ) < (u (k + 1) : ℝ) :=
        max_lt (hq_last.2.1.trans_lt (NNReal.coe_lt_coe.mpr hlt)) (sub_lt_self _ hδ)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h_lt_r
      have hqr : q last ≤ r := Rat.cast_le.mp ((le_max_left _ _).trans_lt hr1).le
      refine ⟨Fin.snoc q r, monotone_snoc hq_mono hqr, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
        exact ⟨hq_last.1.trans hqr, hr2.le, (le_max_right _ _).trans_lt hr1⟩
      · simpa [Fin.snoc_castSucc] using hq_prop i'

/-- Variation of a continuous function on `[0, t]` equals the supremum over rational grids. -/
lemma eVariationOn_Icc_eq_iSup_ratGridVar {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    eVariationOn f (Set.Icc 0 t) = ⨆ p : Σ m : ℕ, Fin (m + 1) → ℚ, ratGridVar f t p := by
  refine le_antisymm ?_ (iSup_le fun ⟨m, q⟩ ↦ ?_)
  · rw [eVariationOn]; refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < (ε : ℝ) / (2 * ((m : ℝ) + 1)) := by positivity
    have huc :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc _ hε'
    obtain ⟨q, hq_mono, hq_prop⟩ := exists_rat_chain_near u hu_mono hδ m
    have hq_cond : Monotone q ∧ ∀ i, 0 ≤ q i ∧ ((q i : ℚ) : ℝ) ≤ (t : ℝ) :=
      ⟨hq_mono, fun i ↦ ⟨(hq_prop i).1, (hq_prop i).2.1.trans (hu_mem i.1).2⟩⟩
    have h_step (i : Fin m) :
        |f (u (i.1 + 1)) - f (u i.1)| ≤
          |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
            f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))| + (ε : ℝ) / ((m : ℝ) + 1) := by
      have h_near (j : Fin (m + 1)) :
          |f (u j.1) - f (Real.toNNReal ((q j : ℚ) : ℝ))| < (ε : ℝ) / (2 * ((m : ℝ) + 1)) := by
        let x : ℝ≥0 := Real.toNNReal ((q j : ℚ) : ℝ)
        have hx_coe : (x : ℝ) = ((q j : ℚ) : ℝ) :=
          Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq_prop j).1)
        have hx_mem : x ∈ Set.Icc 0 t :=
          ⟨zero_le, NNReal.coe_le_coe.mp (hx_coe ▸ (hq_cond.2 j).2)⟩
        have hdist : dist (u j.1) x < δ := by
          rw [NNReal.dist_eq, hx_coe, abs_of_nonneg (sub_nonneg.mpr (hq_prop j).2.1)]
          linarith [(hq_prop j).2.2]
        simpa only [Real.dist_eq] using hδ_bound (u j.1) (hu_mem j.1) x hx_mem hdist
      have h1 := h_near i.succ
      have h2 := h_near i.castSucc
      have htri : |f (u (i.1 + 1)) - f (u i.1)| ≤
          |f (u (i.1 + 1)) - f (Real.toNNReal ((q i.succ : ℚ) : ℝ))| +
          |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
            f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))| +
          |f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ)) - f (u i.1)| := by
        calc |f (u (i.1 + 1)) - f (u i.1)|
            = |(f (u (i.1 + 1)) - f (Real.toNNReal ((q i.succ : ℚ) : ℝ))) +
                (f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
                  f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))) +
                (f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ)) - f (u i.1))| := by ring_nf
          _ ≤ |(f (u (i.1 + 1)) - f (Real.toNNReal ((q i.succ : ℚ) : ℝ))) +
                (f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
                  f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ)))| +
                |f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ)) - f (u i.1)| := abs_add_le _ _
          _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
      rw [abs_sub_comm (f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))) (f (u i.1))] at htri
      change _ < _ at h1 h2
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      have hdiv : (ε : ℝ) / (2 * ((m : ℝ) + 1)) + (ε : ℝ) / (2 * ((m : ℝ) + 1)) =
          (ε : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
      linarith
    have hsum_real : ∑ i ∈ Finset.range m, |f (u (i + 1)) - f (u i)| ≤
        (∑ i : Fin m, |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
          f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))|) + (ε : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ |f (u (i + 1)) - f (u i)|)]
      calc ∑ i : Fin m, |f (u (i.1 + 1)) - f (u i.1)|
          ≤ ∑ i : Fin m, (|f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
              f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))| +
              (ε : ℝ) / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ h_step i
        _ = (∑ i : Fin m, |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
              f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))|) +
              (m : ℝ) * ((ε : ℝ) / ((m : ℝ) + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ _ := add_le_add le_rfl (by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [ε.coe_nonneg])
    have h_edist_eq : (∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range m, |f (u (i + 1)) - f (u i)|) := by
      simp_rw [edist_dist, Real.dist_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    rw [h_edist_eq]
    calc ENNReal.ofReal (∑ i ∈ Finset.range m, |f (u (i + 1)) - f (u i)|)
        ≤ ENNReal.ofReal ((∑ i : Fin m, |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
            f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))|) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hsum_real
      _ = ratGridVar f t ⟨m, q⟩ + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ε.coe_nonneg,
            ratGridVar, ite_eq_left hq_cond, ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ p, ratGridVar f t p) + (ε : ℝ≥0∞) :=
          add_le_add (le_iSup (ratGridVar f t) ⟨m, q⟩) le_rfl
  · dsimp only [ratGridVar]
    split_ifs with hq
    · let u (i : ℕ) : ℝ≥0 :=
        if h : i ≤ m then Real.toNNReal ((q ⟨i, Nat.lt_succ_of_le h⟩ : ℚ) : ℝ)
        else Real.toNNReal ((q ⟨m, Nat.lt_succ_self m⟩ : ℚ) : ℝ)
      have hu_mono : Monotone u := fun i j hij ↦ by
        dsimp only [u]; split_ifs with hi hj hj
        · exact Real.toNNReal_le_toNNReal (Rat.cast_le.mpr (hq.1 (by simpa using hij)))
        · exact Real.toNNReal_le_toNNReal (Rat.cast_le.mpr (hq.1 (by simpa [Fin.le_def] using hi)))
        · exact absurd (hij.trans hj) hi
        · exact le_rfl
      have hu_mem (i : ℕ) : u i ∈ Set.Icc 0 t := by
        dsimp only [u]; split_ifs with hi
        · refine ⟨zero_le, NNReal.coe_le_coe.mp ?_⟩
          rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq.2 _).1)]
          exact (hq.2 _).2
        · refine ⟨zero_le, NNReal.coe_le_coe.mp ?_⟩
          rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq.2 _).1)]
          exact (hq.2 _).2
      have h_sum_eq :
          ENNReal.ofReal (∑ i : Fin m, |f (Real.toNNReal ((q i.succ : ℚ) : ℝ)) -
              f (Real.toNNReal ((q i.castSucc : ℚ) : ℝ))|) =
            ∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
          ← Fin.sum_univ_eq_sum_range (fun i ↦ edist (f (u (i + 1))) (f (u i)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : u (i.1 + 1) = Real.toNNReal ((q i.succ : ℚ) : ℝ) := by
          dsimp [u]; rw [dite_eq_left (Nat.succ_le_of_lt i.2)]; rfl
        have h0 : u i.1 = Real.toNNReal ((q i.castSucc : ℚ) : ℝ) := by
          dsimp [u]; rw [dite_eq_left i.2.le]; rfl
        rw [edist_dist, Real.dist_eq, h1, h0]
      rw [h_sum_eq, eVariationOn]
      exact le_iSup (fun p : ℕ × {v : ℕ → ℝ≥0 // Monotone v ∧ ∀ k, v k ∈ Set.Icc 0 t} ↦
        ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)))
        ⟨m, u, hu_mono, hu_mem⟩
    · exact zero_le

/-- Uniform positive lower bound for `E[|W_t - t/2|]` on `[a, b] ⊆ (0, ∞)`. -/
lemma abs_brownian_sub_half_time_integral_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {a b : ℝ} (ha : 0 < a) (_hab : a < b) :
    ∃ c₀ > 0, ∀ t : ℝ≥0, a ≤ (t : ℝ) → (t : ℝ) ≤ b →
      c₀ ≤ ∫ ω, |W t ω - (1 / 2 : ℝ) * (t : ℝ)| ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let C₄ : ℝ := 8 * (3 * b ^ 2 + (b / 2) ^ 4)
  have hC₄_pos : 0 < C₄ + 1 := by positivity
  let R : ℝ := Real.sqrt (2 * (C₄ + 1) / a)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  refine ⟨a / (2 * R), by positivity, fun t hat htb ↦ ?_⟩
  have hW_mem2 : MemLp (W t) 2 P := hW.memLp_eval t (by norm_num)
  have hW_mem4 : MemLp (W t) 4 P := hW.memLp_eval t (by norm_num)
  have h_mean : ∫ ω, W t ω ∂P = 0 := by
    have h1 := (hW.hasLaw_eval t).integral_eq
    simpa [integral_id_gaussianReal] using h1
  have h_sq : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
    have h1 := (hW.hasLaw_eval t).integral_comp
      (Measurable.pow_const measurable_id 2).aestronglyMeasurable
    simpa [integral_sq_gaussianReal] using h1
  have h_four : ∫ ω, W t ω ^ 4 ∂P = 3 * (t : ℝ) ^ 2 := by
    have h1 := (hW.hasLaw_eval t).integral_comp
      (Measurable.pow_const measurable_id 4).aestronglyMeasurable
    have hg4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 t = 3 * (t : ℝ) ^ 2 := by
      simpa [sub_zero] using integral_sub_pow_four_gaussianReal 0 t
    exact h1.trans hg4
  let Z : Ω → ℝ := fun ω ↦ W t ω - (1 / 2 : ℝ) * (t : ℝ)
  have hZ_mem4 : MemLp Z 4 P := hW_mem4.sub (memLp_const _)
  have hZ_mem2 : MemLp Z 2 P := hW_mem2.sub (memLp_const _)
  have hZ_mem1 : MemLp Z 1 P := hZ_mem2.mono_exponent one_le_two
  have hW_four_int : Integrable (fun ω ↦ W t ω ^ 4) P :=
    (hW_mem4.integrable_norm_pow' (p := 4)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul])
  have hZ_four_int : Integrable (fun ω ↦ Z ω ^ 4) P :=
    (hZ_mem4.integrable_norm_pow' (p := 4)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul])
  have hZ_sq : ∫ ω, Z ω ^ 2 ∂P = (t : ℝ) + ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ Z ω ^ 2) =
        fun ω ↦ (W t ω ^ 2 - (t : ℝ) * W t ω) + ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 := by
      ext ω; dsimp only [Z]; ring
    have hsub1 : Integrable (fun ω ↦ W t ω ^ 2 - (t : ℝ) * W t ω) P :=
      hW_mem2.integrable_sq.sub ((hW_mem2.integrable one_le_two).const_mul _)
    rw [heq, integral_add hsub1 (integrable_const _),
      integral_sub hW_mem2.integrable_sq ((hW_mem2.integrable one_le_two).const_mul _),
      integral_const_mul, h_sq, h_mean, mul_zero, sub_zero, integral_const]
    simp
  have hZ_four_le : ∫ ω, Z ω ^ 4 ∂P ≤ C₄ := by
    have hpt : ∀ ω, Z ω ^ 4 ≤ 8 * W t ω ^ 4 + 8 * ((1 / 2 : ℝ) * (t : ℝ)) ^ 4 := fun ω ↦ by
      have h1 : (W t ω + (-(1 / 2 : ℝ) * (t : ℝ))) ^ 4 ≤
          8 * W t ω ^ 4 + 8 * (-(1 / 2 : ℝ) * (t : ℝ)) ^ 4 := by
        have hsq1 : (W t ω - (-(1 / 2 : ℝ) * (t : ℝ))) ^ 2 ≥ 0 := sq_nonneg _
        have hsq2 : (W t ω ^ 2 - (-(1 / 2 : ℝ) * (t : ℝ)) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith [sq_nonneg (W t ω), sq_nonneg ((1 / 2 : ℝ) * (t : ℝ))]
      calc Z ω ^ 4 = (W t ω + (-(1 / 2 : ℝ) * (t : ℝ))) ^ 4 := by dsimp [Z]; ring
        _ ≤ 8 * W t ω ^ 4 + 8 * (-(1 / 2 : ℝ) * (t : ℝ)) ^ 4 := h1
        _ = 8 * W t ω ^ 4 + 8 * ((1 / 2 : ℝ) * (t : ℝ)) ^ 4 := by ring
    have hint_rhs : Integrable (fun ω ↦ 8 * W t ω ^ 4 + 8 * ((1 / 2 : ℝ) * (t : ℝ)) ^ 4) P :=
      (hW_four_int.const_mul 8).add (integrable_const _)
    calc ∫ ω, Z ω ^ 4 ∂P
        ≤ ∫ ω, (8 * W t ω ^ 4 + 8 * ((1 / 2 : ℝ) * (t : ℝ)) ^ 4) ∂P :=
          integral_mono hZ_four_int hint_rhs hpt
      _ = 8 * ∫ ω, W t ω ^ 4 ∂P + 8 * ((1 / 2 : ℝ) * (t : ℝ)) ^ 4 := by
          rw [integral_add (hW_four_int.const_mul 8) (integrable_const _),
            integral_const_mul, integral_const]; simp
      _ = 8 * (3 * (t : ℝ) ^ 2 + ((t : ℝ) / 2) ^ 4) := by rw [h_four]; ring
      _ ≤ 8 * (3 * b ^ 2 + (b / 2) ^ 4) := by gcongr
  have hpt_z (ω : Ω) : Z ω ^ 2 ≤ R * |Z ω| + Z ω ^ 4 / R ^ 2 := by
    by_cases hz : |Z ω| ≤ R
    · have h1 : Z ω ^ 2 ≤ R * |Z ω| := by
        rw [← sq_abs (Z ω), sq]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      have hdiv : 0 ≤ Z ω ^ 4 / R ^ 2 := by positivity
      linarith
    · push Not at hz
      have h1 : 1 ≤ Z ω ^ 2 / R ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hR_pos), ← sq_abs (Z ω)]
        exact sq_le_sq' (by linarith [abs_nonneg (Z ω)]) hz.le
      have h2 : Z ω ^ 2 ≤ Z ω ^ 4 / R ^ 2 := by
        calc Z ω ^ 2 = Z ω ^ 2 * 1 := (mul_one _).symm
          _ ≤ Z ω ^ 2 * (Z ω ^ 2 / R ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = Z ω ^ 4 / R ^ 2 := by ring
      linarith [mul_nonneg hR_pos.le (abs_nonneg (Z ω))]
  have hint_abs : Integrable (fun ω ↦ R * |Z ω|) P := (hZ_mem1.integrable le_rfl).abs.const_mul R
  have hint_z4 : Integrable (fun ω ↦ Z ω ^ 4 / R ^ 2) P := hZ_four_int.div_const _
  have h_ineq : a ≤ R * ∫ ω, |Z ω| ∂P + C₄ / R ^ 2 := by
    calc a ≤ (t : ℝ) + ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 := by
          linarith [sq_nonneg ((1 / 2 : ℝ) * (t : ℝ))]
      _ = ∫ ω, Z ω ^ 2 ∂P := hZ_sq.symm
      _ ≤ ∫ ω, (R * |Z ω| + Z ω ^ 4 / R ^ 2) ∂P :=
          integral_mono hZ_mem2.integrable_sq (hint_abs.add hint_z4) hpt_z
      _ = R * ∫ ω, |Z ω| ∂P + (∫ ω, Z ω ^ 4 ∂P) / R ^ 2 := by
          rw [integral_add hint_abs hint_z4, integral_const_mul, integral_div]
      _ ≤ R * ∫ ω, |Z ω| ∂P + C₄ / R ^ 2 :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hZ_four_le (sq_nonneg R))
  have hR_sq : R ^ 2 = 2 * (C₄ + 1) / a := Real.sq_sqrt (by positivity)
  have h_c4 : C₄ / R ^ 2 < a / 2 := by
    rw [hR_sq, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  by_contra! hlt
  have h_mul : R * ∫ ω, |Z ω| ∂P < a / 2 :=
    (mul_lt_mul_of_pos_left hlt hR_pos).trans_eq (by field_simp)
  linarith

/-- Concrete continuous kernel function `v(t) = (t - ½) sin(1 / (t - ½))` (`0` at `t = ½`),
continuous everywhere on `ℝ` and failing bounded variation on `[1/4, 3/4] ⊆ (0, 1]`. -/
def remark2NonBVKernelFn (t : ℝ) : ℝ :=
  if t = 1 / 2 then 0 else (t - 1 / 2) * Real.sin (1 / (t - 1 / 2))

/-- `remark2NonBVKernelFn` is continuous everywhere on `ℝ`. -/
theorem remark2NonBVKernelFn_continuous : Continuous remark2NonBVKernelFn := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 1 / 2
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, show remark2NonBVKernelFn (1 / 2) = 0 from by
        rw [remark2NonBVKernelFn, ite_eq_left rfl], sub_zero]
    by_cases hx0 : x = 1 / 2
    · rw [remark2NonBVKernelFn, ite_eq_left hx0, abs_zero]; exact hε
    · rw [remark2NonBVKernelFn, ite_eq_right hx0, abs_mul]
      calc |x - 1 / 2| * |Real.sin (1 / (x - 1 / 2))|
          ≤ |x - 1 / 2| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = dist x (1 / 2) := by rw [mul_one, Real.dist_eq]
        _ < ε := hx
  · have hne : t - 1 / 2 ≠ 0 := sub_ne_zero.mpr ht
    have hcont_at : ContinuousAt (fun x : ℝ ↦ (x - 1 / 2) * Real.sin (1 / (x - 1 / 2))) t :=
      (continuous_id.sub continuous_const).continuousAt.mul
        ((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.div (continuous_id.sub continuous_const).continuousAt hne)))
    refine hcont_at.congr ?_
    filter_upwards [(isOpen_compl_singleton (x := (1 / 2 : ℝ))).mem_nhds ht] with x hx
    exact (ite_eq_right hx).symm

/-- `remark2NonBVKernelFn` does not have bounded variation on `[1/4, 3/4]`. -/
theorem remark2NonBVKernelFn_not_boundedVariationOn :
    ¬ BoundedVariationOn remark2NonBVKernelFn (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  intro hbv
  let M : ℝ := (eVariationOn remark2NonBVKernelFn (Set.Icc (1 / 4 : ℝ) (3 / 4))).toReal
  have hM (n : ℕ) (u : ℕ → ℝ) (hu_mono : Monotone u)
      (hu_mem : ∀ i, u i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
      ∑ i ∈ Finset.range n,
        dist (remark2NonBVKernelFn (u (i + 1))) (remark2NonBVKernelFn (u i)) ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
    simp_rw [← edist_dist]
    exact (eVariationOn.sum_le hu_mono hu_mem).trans (by rw [ENNReal.ofReal_toReal hbv])
  let c (k : ℕ) : ℝ := Real.pi / 2 + (k : ℝ) * Real.pi
  have hc_pos (k : ℕ) : 0 < c k := by
    have := Real.pi_pos; dsimp [c]; positivity
  have hc_gt4 (k : ℕ) (hk : 2 ≤ k) : 4 < c k := by
    have hpi := Real.pi_gt_three
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [c]; nlinarith
  let x (k : ℕ) : ℝ := 1 / 2 + 1 / c k
  have hx_mem (k : ℕ) (hk : 2 ≤ k) : x k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    have h1 := hc_gt4 k hk
    have hdiv : 0 < 1 / c k := one_div_pos.mpr (hc_pos k)
    have hdiv_lt : 1 / c k < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) h1
    dsimp [x]; exact ⟨by linarith, by linarith⟩
  have hx_anti : Antitone x := fun i j hij ↦ by
    dsimp only [x]; refine add_le_add le_rfl (one_div_le_one_div_of_le (hc_pos i) ?_)
    dsimp [c]; gcongr
  have hsin_c (k : ℕ) : Real.sin (c k) = (-1 : ℝ) ^ k := by
    dsimp only [c]
    rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    ring
  have hv_x (k : ℕ) : remark2NonBVKernelFn (x k) = (-1 : ℝ) ^ k / c k := by
    have hne : x k ≠ 1 / 2 := by
      dsimp only [x]; exact ne_of_gt (lt_add_of_pos_right _ (one_div_pos.mpr (hc_pos k)))
    rw [remark2NonBVKernelFn, ite_eq_right hne]
    have hsub : x k - 1 / 2 = 1 / c k := by dsimp [x]; ring
    rw [hsub, one_div_div, div_one, hsin_c, one_div_mul_eq_div]
  have hdiff (k : ℕ) :
      |remark2NonBVKernelFn (x (k + 1)) - remark2NonBVKernelFn (x k)| =
        1 / c (k + 1) + 1 / c k := by
    rw [hv_x (k + 1), hv_x k, pow_succ, mul_neg_one, neg_div]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (-1 : ℝ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [h1, ← neg_add', abs_neg, abs_of_pos (by positivity)]
    · have h1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      rw [h1, neg_div, neg_neg, neg_div, sub_neg_eq_add, abs_of_pos (by positivity)]
  have h_harm : ∃ n : ℕ, (4 * M + 1 : ℝ) < ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 3) := by
    have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨m, hm⟩ := (htend.eventually_gt_atTop (4 * M + 1 + 3 / 2 : ℝ)).exists
    have hm'_sum : 4 * M + 1 + 3 / 2 < ∑ k ∈ Finset.range (max m 3), (1 : ℝ) / (k + 1) :=
      lt_of_lt_of_le hm (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left _ _)) fun _ _ _ ↦ by positivity)
    refine ⟨max m 3 - 2, ?_⟩
    have hsplit : ∑ k ∈ Finset.range (max m 3), (1 : ℝ) / (k + 1) =
        ((1 : ℝ) / 1 + 1 / 2) + ∑ k ∈ Finset.range (max m 3 - 2), (1 : ℝ) / (k + 3) := by
      have hadd : max m 3 = 2 + (max m 3 - 2) := by omega
      conv_lhs => rw [hadd, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      congr 1; · norm_num
      refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
    linarith
  obtain ⟨N, hN⟩ := h_harm
  let u (i : ℕ) : ℝ := if i ≤ N then x (2 + N - i) else x 2
  have hu_mono : Monotone u := fun i j hij ↦ by
    dsimp only [u]; split_ifs with hi hj hj
    · exact hx_anti (by omega)
    · exact hx_anti (by omega)
    · exact absurd (hij.trans hj) hi
    · exact le_rfl
  have hu_mem (i : ℕ) : u i ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    dsimp only [u]; split_ifs with hi
    · exact hx_mem _ (by omega)
    · exact hx_mem _ le_rfl
  have hvar := hM N u hu_mono hu_mem
  have h_low : ∑ i ∈ Finset.range N, (1 : ℝ) / ((2 + (N - 1 - i) : ℕ) + 1 : ℝ) ≤
      4 * ∑ i ∈ Finset.range N, dist (remark2NonBVKernelFn (u (i + 1)))
        (remark2NonBVKernelFn (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hu1 : u (i + 1) = x (2 + N - (i + 1)) := by
      dsimp [u]; rw [ite_eq_left (Nat.succ_le_of_lt hiN)]
    have hu0 : u i = x (2 + N - i) := by dsimp [u]; rw [ite_eq_left hiN.le]
    have hidx : 2 + N - i = (2 + N - (i + 1)) + 1 := by omega
    rw [Real.dist_eq, hu1, hu0, hidx, abs_sub_comm, hdiff]
    have hc_le : c (2 + N - (i + 1)) ≤ 4 * ((2 + (N - 1 - i) : ℕ) + 1 : ℝ) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : (2 + N - (i + 1) : ℕ) = 2 + (N - 1 - i) := by omega
      dsimp [c]; rw [h1]; push_cast; nlinarith
    calc (1 : ℝ) / ((2 + (N - 1 - i) : ℕ) + 1 : ℝ)
        = 4 * (1 / (4 * ((2 + (N - 1 - i) : ℕ) + 1 : ℝ))) := by
          have hpos : (0 : ℝ) < (2 + (N - 1 - i) : ℕ) + 1 := by positivity
          field_simp
      _ ≤ 4 * (1 / c (2 + N - (i + 1))) := by gcongr
      _ ≤ 4 * (1 / c ((2 + N - (i + 1)) + 1) + 1 / c (2 + N - (i + 1))) := by
          gcongr; linarith [one_div_pos.mpr (hc_pos ((2 + N - (i + 1)) + 1))]
  have h_rev : ∑ i ∈ Finset.range N, (1 : ℝ) / ((2 + (N - 1 - i) : ℕ) + 1 : ℝ) =
      ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 3) := by
    rw [← Finset.sum_range_reflect (fun k ↦ (1 : ℝ) / (k + 3)) N]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have h_eq : ((2 + (N - 1 - i) : ℕ) : ℝ) + 1 = ((N - 1 - i : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : 2 + (N - 1 - i) + 1 = (N - 1 - i) + 3)
    rw [h_eq]
  linarith

end Papers.arxiv_2112_14189
