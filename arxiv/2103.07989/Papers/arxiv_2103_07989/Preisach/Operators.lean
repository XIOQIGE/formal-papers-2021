module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.Preisach.Relay

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Preisach Operators: Specialization, Time Continuity, and `L¹(Π)` Lipschitz Theory

This submodule builds on `Preisach.Relay` to formalize §3.2, §3.3, and §6.1 of
Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean axioms:

- `measurePreisachOp`, `discretePreisachOp`, `preisachOp`: general-measure, discrete, and
  continuous Preisach operators, together with measure specialization, output range bounds
  `R₀^{int} ≤ R_0(t) ≤ R₀^{nat}`, and semigroup concatenation.
- `preisachState_L1_time_diff_le`, `continuousOn_preisachOp`, `continuousOn_preisachOp_Icc`:
  time continuity of the relay state in `L¹(Π)` and of the Preisach output `t ↦ R_0(t)`.
- `preisachState_L1_lipschitz`, `preisachOp_lipschitz`: `L¹(Π)` state-map and output Lipschitz
  estimates with prefactor `(R₀^{nat} - R₀^{int}) * preisachSup q`.
- `exists_counterexample_unscaled_preisach_lipschitz`: explicit counterexample demonstrating
  that the unscaled Lipschitz inequality lacking `(R₀^{nat} - R₀^{int})` in §6.1 does not hold
  in general.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.2 (`\label{rev''}`, `\label{rev'}`, `\label{pre}`, `\label{q}`): `measurePreisachOp`,
  `discretePreisachOp`, `preisachOp`, and measure specialization lemmas.
- Appendix 6.1 (`\label{P}`, `\label{LipP*}`, `\label{K}`): `continuousOn_preisachOp`,
  `preisachState_L1_lipschitz`, and `preisachOp_lipschitz`.

## Formalization notes

- Appendix 6.1, equations `\label{LipP*}`–`\label{K}` (lines 830–836 of `Paper_copy.tex`), writes
  `K := max_{0 ≤ α₁ < α₂ ≤ 1} q(α)` without the amplitude factor `(R₀^{nat} - R₀^{int})` from
  `\label{pre}` (and factor `2` on the `C([0, τ])` input norm); proved with exact prefactor in
  `preisachOp_lipschitz` and refuted without `(R₀^{nat} - R₀^{int})` in
  `exists_counterexample_unscaled_preisach_lipschitz`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 4. General-Measure, Discrete, and Continuous Preisach Operators -/

/-- General measure-valued Preisach operator:
`R_0(t) = R₀^{nat} - ∫_S q̂(α) R_α[r₀](I)(t) dF(α)`. -/
noncomputable def measurePreisachOp (S : Set (ℝ × ℝ)) (Rnat : ℝ)
    (F : Measure (ℝ × ℝ)) (qHat : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  Rnat - ∫ α in S, qHat α * preisachState r₀ I t α ∂F

theorem measurePreisachOp_def (S : Set (ℝ × ℝ)) (Rnat : ℝ)
    (F : Measure (ℝ × ℝ)) (qHat : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) :
    measurePreisachOp S Rnat F qHat r₀ I t =
      Rnat - ∫ α in S, qHat α * preisachState r₀ I t α ∂F :=
  rfl

/-- Discrete Preisach operator:
`R_0(t) = R₀^{nat} - ∑ n, q̂_n R_{α_n}[r₀](I)(t)`. -/
noncomputable def discretePreisachOp {N : ℕ} (Rnat : ℝ) (αs : Fin N → ℝ × ℝ)
    (qHat : Fin N → ℝ) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  Rnat - ∑ n : Fin N, qHat n * preisachState r₀ I t (αs n)

theorem discretePreisachOp_def {N : ℕ} (Rnat : ℝ) (αs : Fin N → ℝ × ℝ)
    (qHat : Fin N → ℝ) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) :
    discretePreisachOp Rnat αs qHat r₀ I t =
      Rnat - ∑ n : Fin N, qHat n * preisachState r₀ I t (αs n) :=
  rfl

private lemma restrict_finset_sum_measure {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    (∑ i ∈ s, μ i).restrict S = ∑ i ∈ s, (μ i).restrict S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.restrict_add, ih, Finset.sum_insert ha]

theorem discretePreisachOp_eq_measurePreisachOp {N : ℕ} (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (Rnat : ℝ) (αs : Fin N → ℝ × ℝ)
    (hαs_mem : ∀ n : Fin N, αs n ∈ S) (hαs_inj : Function.Injective αs)
    (qHat : Fin N → ℝ) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) :
    discretePreisachOp Rnat αs qHat r₀ I t =
      measurePreisachOp S Rnat (∑ n : Fin N, Measure.dirac (αs n))
        (fun α ↦ ∑ n : Fin N, if α = αs n then qHat n else 0) r₀ I t := by
  classical
  rw [discretePreisachOp_def, measurePreisachOp_def]
  congr 1
  let F : Fin N → Measure (ℝ × ℝ) := fun n ↦ Measure.dirac (αs n)
  let f : ℝ × ℝ → ℝ := fun α ↦
    (∑ n : Fin N, if α = αs n then qHat n else 0) * preisachState r₀ I t α
  have h_restr : (∑ n : Fin N, F n).restrict S = ∑ n : Fin N, F n := by
    rw [restrict_finset_sum_measure]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (Measure.dirac (αs n)).restrict S = Measure.dirac (αs n)
    ext A hA
    rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS),
      Measure.dirac_apply' _ hA]
    by_cases hmem : αs n ∈ A <;> simp [hmem, hαs_mem n]
  change ∑ n : Fin N, qHat n * preisachState r₀ I t (αs n) =
    ∫ α in S, f α ∂(∑ n : Fin N, F n)
  rw [h_restr, MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    change qHat n * preisachState r₀ I t (αs n) = ∫ α, f α ∂(Measure.dirac (αs n))
    rw [MeasureTheory.integral_dirac]
    dsimp [f]
    have hsum : (∑ m : Fin N, if αs n = αs m then qHat m else 0) = qHat n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm
        simp [hαs_inj.ne hm.symm]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    rw [hsum]
  · intro n _
    change Integrable f (Measure.dirac (αs n))
    exact integrable_dirac eNorm_lt_top

/-- Continuous Preisach operator:
`R_0(t) = R₀^{nat} - (R₀^{nat} - R₀^{int}) ∫_Π q(α) R_α[r₀](I)(t) dα`. -/
noncomputable def preisachOp (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  Rnat - (Rnat - Rint) * ∫ α in preisachTriangle, q α * preisachState r₀ I t α

theorem preisachOp_def (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (r₀ : (ℝ × ℝ) → ℝ)
    (I : ℝ → ℝ) (t : ℝ) :
    preisachOp Rnat Rint q r₀ I t =
      Rnat - (Rnat - Rint) * ∫ α in preisachTriangle, q α * preisachState r₀ I t α :=
  rfl

theorem preisachOp_eq_measurePreisachOp (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) :
    preisachOp Rnat Rint q r₀ I t =
      measurePreisachOp preisachTriangle Rnat
        (volume.withDensity (fun α ↦ ENNReal.ofReal (q α)))
        (fun _ ↦ Rnat - Rint) r₀ I t := by
  rw [preisachOp_def, measurePreisachOp_def]
  congr 1
  rw [MeasureTheory.integral_const_mul]
  congr 1
  let qnn : ℝ × ℝ → NNReal := fun α ↦ Real.toNNReal (q α)
  have hqnn_meas : Measurable qnn := measurable_real_toNNReal.comp hq.1
  have h_eq : volume.withDensity (fun α ↦ ENNReal.ofReal (q α)) =
      volume.withDensity (fun α ↦ (qnn α : ENNReal)) := rfl
  rw [h_eq, setIntegral_withDensity_eq_setIntegral_smul hqnn_meas _
    measurableSet_preisachTriangle]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  change q α * preisachState r₀ I t α = (qnn α : ℝ) * preisachState r₀ I t α
  rw [Real.coe_toNNReal (q α) (hq.2.1 α hα).le]

theorem integrableOn_preisachState {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    IntegrableOn (preisachState r₀ I t) preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  refine MeasureTheory.Integrable.of_bound
    (measurable_preisachState ht hI hr₀.1).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs, abs_of_nonneg (preisachState_nonneg hα hr₀)]
  exact preisachState_le_one hα hr₀

theorem integrableOn_mul_preisachState {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    IntegrableOn (fun α ↦ q α * preisachState r₀ I t α) preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  obtain ⟨K, hK0, hK⟩ := hq.2.2.1
  have h_meas : Measurable (fun α ↦ q α * preisachState r₀ I t α) :=
    hq.1.mul (measurable_preisachState ht hI hr₀.1)
  refine MeasureTheory.Integrable.of_bound h_meas.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hq.2.1 α hα).le,
    abs_of_nonneg (preisachState_nonneg hα hr₀)]
  calc q α * preisachState r₀ I t α ≤ K * 1 :=
        mul_le_mul (hK α hα) (preisachState_le_one hα hr₀)
          (preisachState_nonneg hα hr₀) hK0
    _ = K := mul_one K

/-- Uniform output range bounds `R₀^{int} ≤ R_0(t) ≤ R₀^{nat}`. -/
theorem preisachOp_bounds {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    Rint ≤ preisachOp Rnat Rint q r₀ I t ∧ preisachOp Rnat Rint q r₀ I t ≤ Rnat := by
  have h_int := integrableOn_mul_preisachState hq ht hI hr₀
  have h_nonneg : 0 ≤ ∫ α in preisachTriangle, q α * preisachState r₀ I t α := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_preisachTriangle fun α hα ↦ ?_
    exact mul_nonneg (hq.2.1 α hα).le (preisachState_nonneg hα hr₀)
  have h_le_one : ∫ α in preisachTriangle, q α * preisachState r₀ I t α ≤ 1 := by
    rw [← hq.2.2.2]
    refine MeasureTheory.setIntegral_mono_on h_int hq.integrableOn
      measurableSet_preisachTriangle fun α hα ↦ ?_
    calc q α * preisachState r₀ I t α ≤ q α * 1 :=
          mul_le_mul_of_nonneg_left (preisachState_le_one hα hr₀) (hq.2.1 α hα).le
      _ = q α := mul_one _
  have hR_nonneg : 0 ≤ Rnat - Rint := sub_nonneg.mpr hR
  rw [preisachOp_def]
  constructor <;> nlinarith

theorem preisachOp_add {Rnat Rint : ℝ} (q : ℝ × ℝ → ℝ) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ}
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hI : ContinuousOn I (Set.Icc s (s + u))) :
    preisachOp Rnat Rint q (preisachState r₀ I s) (fun τ ↦ I (s + τ)) u =
      preisachOp Rnat Rint q r₀ I (s + u) := by
  rw [preisachOp_def, preisachOp_def]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  rw [preisachState_add hs hu hI (preisachTriangle_subset_halfPlane hα)]

theorem preisachOp_const {Rnat Rint : ℝ} (q : ℝ × ℝ → ℝ) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hI : ∀ τ ∈ Set.Icc 0 t, I τ = I 0)
    (hr₀ : IsCompatibleInit (I 0) r₀) :
    preisachOp Rnat Rint q r₀ I t = preisachOp Rnat Rint q r₀ I 0 := by
  rw [preisachOp_def, preisachOp_def]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  congr 1
  rw [preisachState_zero hα hr₀]
  have hcomp := hr₀.2 α hα
  by_cases h0 : I 0 ≤ α.1
  · rw [hcomp.2.1 h0]
    exact preisachState_eq_zero_of_le ht (by rw [hI t ⟨ht, le_rfl⟩]; exact h0)
  · by_cases h1 : α.2 ≤ I 0
    · rw [hcomp.2.2 h1]
      exact preisachState_eq_one_of_ge ht hα.2.1 (by rw [hI t ⟨ht, le_rfl⟩]; exact h1)
    · apply preisachState_eq_init_of_mem_Ioo
      intro τ hτ
      rw [hI τ hτ]
      exact ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩

/-! ### 5. Time Continuity in `L¹(Π)` and Continuity of `R_0(t)` -/

private lemma volume_preisachTriangle_strip_fst (c ε : ℝ) (_hε : 0 ≤ ε) :
    volume (preisachTriangle ∩ {α : ℝ × ℝ | |α.1 - c| ≤ ε}) ≤ ENNReal.ofReal (2 * ε) := by
  have hsub : preisachTriangle ∩ {α : ℝ × ℝ | |α.1 - c| ≤ ε} ⊆
      Set.Icc (c - ε) (c + ε) ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro α ⟨hα, hstrip⟩
    have hprod := preisachTriangle_subset_Icc_prod hα
    have hstrip' : |α.1 - c| ≤ ε := hstrip
    have hb := abs_le.mp hstrip'
    exact ⟨⟨by linarith, by linarith⟩, hprod.2⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

private lemma volume_preisachTriangle_strip_snd (c ε : ℝ) (_hε : 0 ≤ ε) :
    volume (preisachTriangle ∩ {α : ℝ × ℝ | |α.2 - c| ≤ ε}) ≤ ENNReal.ofReal (2 * ε) := by
  have hsub : preisachTriangle ∩ {α : ℝ × ℝ | |α.2 - c| ≤ ε} ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (c - ε) (c + ε) := by
    intro α ⟨hα, hstrip⟩
    have hprod := preisachTriangle_subset_Icc_prod hα
    have hstrip' : |α.2 - c| ≤ ε := hstrip
    have hb := abs_le.mp hstrip'
    exact ⟨hprod.1, ⟨by linarith, by linarith⟩⟩
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

theorem preisachState_L1_time_diff_le {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {s t ε : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hI : ContinuousOn I (Set.Icc 0 (max s t))) (hr₀ : IsCompatibleInit (I 0) r₀)
    (h_osc : ∀ τ ∈ Set.uIcc s t, |I τ - I t| ≤ ε) :
    ∫ α in preisachTriangle, |preisachState r₀ I s α - preisachState r₀ I t α| ≤ 4 * ε := by
  let S₁ : Set (ℝ × ℝ) := preisachTriangle ∩ {α : ℝ × ℝ | |α.1 - I t| ≤ ε}
  let S₂ : Set (ℝ × ℝ) := preisachTriangle ∩ {α : ℝ × ℝ | |α.2 - I t| ≤ ε}
  have hS1_meas : MeasurableSet S₁ := measurableSet_preisachTriangle.inter
    (measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const)
  have hS2_meas : MeasurableSet S₂ := measurableSet_preisachTriangle.inter
    (measurableSet_le (measurable_snd.sub measurable_const).norm measurable_const)
  have hS_meas : MeasurableSet (S₁ ∪ S₂) := hS1_meas.union hS2_meas
  have hIs : ContinuousOn I (Set.Icc 0 s) :=
    hI.mono (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (le_max_left s t)⟩)
  have hIt : ContinuousOn I (Set.Icc 0 t) :=
    hI.mono (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (le_max_right s t)⟩)
  have h_int_diff : IntegrableOn
      (fun α ↦ |preisachState r₀ I s α - preisachState r₀ I t α|) preisachTriangle volume :=
    ((integrableOn_preisachState hs hIs hr₀).sub (integrableOn_preisachState ht hIt hr₀)).abs
  have h_int_ind : IntegrableOn ((S₁ ∪ S₂).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      preisachTriangle volume := by
    have := isFiniteMeasure_restrict_preisachTriangle
    exact (integrableOn_const volume_preisachTriangle_lt_top.ne).indicator hS_meas
  have h_pw : ∀ α ∈ preisachTriangle,
      |preisachState r₀ I s α - preisachState r₀ I t α| ≤
        (S₁ ∪ S₂).indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    by_cases hmem : α ∈ S₁ ∪ S₂
    · rw [Set.indicator_of_mem hmem]
      have hs01 := preisachState_nonneg hα hr₀ (I := I) (t := s)
      have hs1 := preisachState_le_one hα hr₀ (I := I) (t := s)
      have ht01 := preisachState_nonneg hα hr₀ (I := I) (t := t)
      have ht1 := preisachState_le_one hα hr₀ (I := I) (t := t)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem hmem]
      have h_eq : preisachState r₀ I s α = preisachState r₀ I t α := by
        by_contra hne
        have hclose := preisachState_ne_imp_close hs ht hI h_osc
          (preisachTriangle_subset_halfPlane hα) hne
        rcases hclose with h1 | h2
        · exact hmem (Or.inl ⟨hα, h1⟩)
        · exact hmem (Or.inr ⟨hα, h2⟩)
      rw [h_eq, sub_self, abs_zero]
  have h_mono := MeasureTheory.setIntegral_mono_on h_int_diff h_int_ind
    measurableSet_preisachTriangle h_pw
  refine h_mono.trans ?_
  rw [MeasureTheory.setIntegral_indicator hS_meas, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, Set.inter_comm]
  have h_inter_sub : (S₁ ∪ S₂) ∩ preisachTriangle ⊆ S₁ ∪ S₂ := Set.inter_subset_left
  have h_vol : volume ((S₁ ∪ S₂) ∩ preisachTriangle) ≤ ENNReal.ofReal (4 * ε) := by
    refine (measure_mono h_inter_sub).trans ?_
    refine (measure_union_le S₁ S₂).trans ?_
    calc volume S₁ + volume S₂
        ≤ ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) :=
          add_le_add (volume_preisachTriangle_strip_fst (I t) ε hε)
            (volume_preisachTriangle_strip_snd (I t) ε hε)
      _ = ENNReal.ofReal (4 * ε) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
  have h_toReal : (volume ((S₁ ∪ S₂) ∩ preisachTriangle)).toReal ≤ 4 * ε := by
    have h_le := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h_vol
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 * ε)] at h_le
    exact h_le
  exact h_toReal

theorem preisachOp_time_diff_le {Rnat Rint : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {s t ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hI : ContinuousOn I (Set.Icc 0 (max s t))) (hr₀ : IsCompatibleInit (I 0) r₀)
    (h_osc : ∀ τ ∈ Set.uIcc s t, |I τ - I t| ≤ ε) :
    |preisachOp Rnat Rint q r₀ I s - preisachOp Rnat Rint q r₀ I t| ≤
      |Rnat - Rint| * preisachSup q * (4 * ε) := by
  rw [preisachOp_def, preisachOp_def]
  have h_sub_eq :
      (Rnat - (Rnat - Rint) * (∫ α in preisachTriangle, q α * preisachState r₀ I s α)) -
      (Rnat - (Rnat - Rint) * (∫ α in preisachTriangle, q α * preisachState r₀ I t α)) =
      -(Rnat - Rint) *
        ((∫ α in preisachTriangle, q α * preisachState r₀ I s α) -
         (∫ α in preisachTriangle, q α * preisachState r₀ I t α)) := by
    ring
  rw [h_sub_eq, abs_mul, abs_neg]
  have hIs : ContinuousOn I (Set.Icc 0 s) :=
    hI.mono (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (le_max_left s t)⟩)
  have hIt : ContinuousOn I (Set.Icc 0 t) :=
    hI.mono (fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (le_max_right s t)⟩)
  have h_int_s := integrableOn_mul_preisachState hq hs hIs hr₀
  have h_int_t := integrableOn_mul_preisachState hq ht hIt hr₀
  rw [← MeasureTheory.integral_sub h_int_s h_int_t]
  have h_int_abs_s := integrableOn_preisachState hs hIs hr₀
  have h_int_abs_t := integrableOn_preisachState ht hIt hr₀
  have h_int_state_diff : IntegrableOn
      (fun α ↦ preisachSup q * |preisachState r₀ I s α - preisachState r₀ I t α|)
      preisachTriangle volume :=
    (h_int_abs_s.sub h_int_abs_t).abs.const_mul (preisachSup q)
  have h_abs_le :
      |∫ α in preisachTriangle, (q α * preisachState r₀ I s α - q α * preisachState r₀ I t α)| ≤
        ∫ α in preisachTriangle,
          |q α * preisachState r₀ I s α - q α * preisachState r₀ I t α| := by
    simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (fun α ↦ q α * preisachState r₀ I s α - q α * preisachState r₀ I t α)
      (μ := volume.restrict preisachTriangle)
  have h_mono :
      ∫ α in preisachTriangle, |q α * preisachState r₀ I s α - q α * preisachState r₀ I t α| ≤
        ∫ α in preisachTriangle,
          preisachSup q * |preisachState r₀ I s α - preisachState r₀ I t α| := by
    refine MeasureTheory.setIntegral_mono_on (h_int_s.sub h_int_t).abs h_int_state_diff
      measurableSet_preisachTriangle fun α hα ↦ ?_
    have hsub : q α * preisachState r₀ I s α - q α * preisachState r₀ I t α =
        q α * (preisachState r₀ I s α - preisachState r₀ I t α) := by ring
    rw [hsub, abs_mul, abs_of_pos (hq.2.1 α hα)]
    exact mul_le_mul_of_nonneg_right (hq.le_preisachSup hα) (abs_nonneg _)
  have h_bound :
      |∫ α in preisachTriangle, (q α * preisachState r₀ I s α - q α * preisachState r₀ I t α)| ≤
        preisachSup q * (4 * ε) := by
    refine (h_abs_le.trans h_mono).trans ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (preisachState_L1_time_diff_le hs ht hε hI hr₀ h_osc) hq.preisachSup_nonneg
  calc |Rnat - Rint| *
        |∫ α in preisachTriangle, (q α * preisachState r₀ I s α - q α * preisachState r₀ I t α)|
      ≤ |Rnat - Rint| * (preisachSup q * (4 * ε)) :=
        mul_le_mul_of_nonneg_left h_bound (abs_nonneg _)
    _ = |Rnat - Rint| * preisachSup q * (4 * ε) := by ring

theorem continuousOn_preisachOp_Icc {Rnat Rint : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hI : ContinuousOn I (Set.Icc 0 T)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    ContinuousOn (preisachOp Rnat Rint q r₀ I) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  let M : ℝ := max (|Rnat - Rint| * preisachSup q) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ : ℝ := ε / (8 * M)
  have hε₀_pos : 0 < ε₀ := div_pos hε (by positivity)
  have hIt_cont : ContinuousWithinAt I (Set.Icc 0 T) t := hI t ht
  rw [Metric.continuousWithinAt_iff] at hIt_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := hIt_cont ε₀ hε₀_pos
  refine ⟨δ, hδ_pos, fun s hs hst ↦ ?_⟩
  have h_osc : ∀ τ ∈ Set.uIcc s t, |I τ - I t| ≤ ε₀ := by
    intro τ hτ
    have hτ_icc : τ ∈ Set.Icc 0 T := by
      rcases le_total s t with hst' | hts'
      · rw [Set.uIcc_of_le hst'] at hτ
        exact ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
      · rw [Set.uIcc_of_ge hts'] at hτ
        exact ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
    have hτ_dist : dist τ t < δ := by
      have : dist τ t ≤ dist s t := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total s t with hst' | hts'
        · rw [Set.uIcc_of_le hst'] at hτ
          rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (sub_nonpos.mpr hst')]
          linarith [hτ.1]
        · rw [Set.uIcc_of_ge hts'] at hτ
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hts')]
          linarith [hτ.2]
      exact lt_of_le_of_lt this hst
    exact (hδ hτ_icc hτ_dist).le
  have h_max_le : max s t ≤ T := max_le hs.2 ht.2
  have h_bound := preisachOp_time_diff_le (Rnat := Rnat) (Rint := Rint) hq hs.1 ht.1
    hε₀_pos.le (hI.mono fun τ hτ ↦ ⟨hτ.1, hτ.2.trans h_max_le⟩) hr₀ h_osc
  rw [Real.dist_eq]
  calc |preisachOp Rnat Rint q r₀ I s - preisachOp Rnat Rint q r₀ I t|
      ≤ |Rnat - Rint| * preisachSup q * (4 * ε₀) := h_bound
    _ ≤ M * (4 * ε₀) := by
        gcongr
        exact le_max_left _ _
    _ = ε / 2 := by
        simp only [ε₀]
        field_simp [hM_pos.ne']
        ring
    _ < ε := half_lt_self hε

theorem continuousOn_preisachOp {Rnat Rint : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ}
    (hI : ContinuousOn I (Set.Ici 0)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    ContinuousOn (preisachOp Rnat Rint q r₀ I) (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have h_nhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t),
      fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  have h_sub : Set.Icc 0 (t + 1) ⊆ Set.Ici 0 := fun x hx ↦ hx.1
  have hc := continuousOn_preisachOp_Icc (Rnat := Rnat) (Rint := Rint) hq
    (by linarith [ht0]) (hI.mono h_sub) hr₀ t ⟨ht0, (lt_add_one t).le⟩
  exact hc.mono_of_mem_nhdsWithin h_nhds

/-! ### 6. Rotated-Coordinate Change of Variables and `L¹(Π)` Lipschitz Continuity (§6.1) -/

private def rotLinearMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 + p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private noncomputable def rotEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearMap := rotLinearMap
  invFun q := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
  left_inv p := by ext <;> simp [rotLinearMap]
  right_inv q := by ext <;> simp [rotLinearMap] <;> ring
  continuous_toFun := by
    change Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2))
    fun_prop
  continuous_invFun := by fun_prop

private def rotDomain : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 - p.2}

private lemma mem_rotDomain_iff {p : ℝ × ℝ} :
    p ∈ rotDomain ↔ p.2 ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ p.1 ∈ Set.Icc p.2 (1 - p.2) := by
  simp only [rotDomain, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, h3⟩⟩
  · intro ⟨⟨h1, _⟩, h2, h3⟩
    exact ⟨h1, h2, h3⟩

private lemma measurableSet_rotDomain : MeasurableSet rotDomain := by
  have h : rotDomain =
      {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ 1 - p.2} := by
    ext p; simp [rotDomain, and_assoc]
  rw [h]
  exact ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)).inter
    (measurableSet_le measurable_fst (measurable_const.sub measurable_snd))

private lemma rotEquiv_image_rotDomain :
    (rotEquiv : (ℝ × ℝ) → (ℝ × ℝ)) '' rotDomain = preisachTriangle := by
  ext α
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_preisachTriangle]
    change 0 ≤ p.1 - p.2 ∧ p.1 - p.2 < p.1 + p.2 ∧ p.1 + p.2 ≤ 1
    exact ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2]⟩
  · intro hα
    refine ⟨rotEquiv.symm α, ?_, rotEquiv.apply_symm_apply α⟩
    rw [mem_preisachTriangle] at hα
    change 0 < (α.2 - α.1) / 2 ∧ (α.2 - α.1) / 2 ≤ (α.1 + α.2) / 2 ∧
      (α.1 + α.2) / 2 ≤ 1 - (α.2 - α.1) / 2
    exact ⟨by linarith [hα.2.1], by linarith [hα.1], by linarith [hα.2.2]⟩

private lemma rotEquiv_det :
    LinearMap.det ((rotEquiv.toContinuousLinearMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 2 := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b
      ((rotEquiv.toContinuousLinearMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = !![1, -1; 1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, rotEquiv, rotLinearMap]
  rw [hM, Matrix.det_fin_two]
  norm_num

private lemma volume_prod_eq_addHaar :
    (volume : Measure (ℝ × ℝ)) =
      ((stdOrthonormalBasis ℝ ℝ).toBasis.prod (stdOrthonormalBasis ℝ ℝ).toBasis).addHaar := by
  rw [Measure.volume_eq_prod, Module.Basis.prod_addHaar,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]

private lemma integrable_rot_fun {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g preisachTriangle volume) :
    Integrable (fun p : ℝ × ℝ ↦ rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) p)
      (volume.prod volume) := by
  let v := (stdOrthonormalBasis ℝ ℝ).toBasis
  have : Measure.IsAddHaarMeasure ((v.prod v).addHaar) :=
    _root_.isAddHaarMeasure_basis_addHaar (v.prod v)
  let f : (ℝ × ℝ) → (ℝ × ℝ) := rotEquiv
  let f' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := rotEquiv.toContinuousLinearMap
  have hg' : IntegrableOn g (f' '' rotDomain) (v.prod v).addHaar := by
    rw [← volume_prod_eq_addHaar]
    change IntegrableOn g ((rotEquiv : (ℝ × ℝ) → (ℝ × ℝ)) '' rotDomain) volume
    rwa [rotEquiv_image_rotDomain]
  have h_int_rot : IntegrableOn (fun x ↦ |f'.det| • g (f' x)) rotDomain (v.prod v).addHaar :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := (v.prod v).addHaar) measurableSet_rotDomain
      (fun x _ ↦ f'.hasFDerivAt.hasFDerivWithinAt) rotEquiv.injective.injOn g).mp hg'
  rw [← volume_prod_eq_addHaar] at h_int_rot
  have hdet : |f'.det| = 2 := by
    have : f'.det = 2 := rotEquiv_det
    rw [this]; norm_num
  have h2 : IntegrableOn (fun p ↦ (2 : ℝ) * g (f p)) rotDomain volume := by
    simpa [f, f', hdet, smul_eq_mul] using h_int_rot
  have h1 : IntegrableOn (fun p ↦ g (f p)) rotDomain volume := by
    have hmul := h2.const_mul (1 / 2 : ℝ)
    rw [IntegrableOn]
    simpa [mul_assoc] using hmul
  rw [← Measure.volume_eq_prod]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_rotDomain).mpr h1

private lemma integral_preisachTriangle_rot {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g preisachTriangle volume) :
    ∫ α in preisachTriangle, g α =
      2 * ∫ v in Set.Ioc (0 : ℝ) (1 / 2),
        ∫ u in Set.Icc v (1 - v), g (u - v, u + v) := by
  let vb := (stdOrthonormalBasis ℝ ℝ).toBasis
  have : Measure.IsAddHaarMeasure ((vb.prod vb).addHaar) :=
    _root_.isAddHaarMeasure_basis_addHaar (vb.prod vb)
  let f : (ℝ × ℝ) → (ℝ × ℝ) := rotEquiv
  let f' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := rotEquiv.toContinuousLinearMap
  have h_cov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (vb.prod vb).addHaar) measurableSet_rotDomain
    (fun x _ ↦ f'.hasFDerivAt.hasFDerivWithinAt) rotEquiv.injective.injOn g
  rw [← volume_prod_eq_addHaar] at h_cov
  change ∫ x in ((rotEquiv : (ℝ × ℝ) → (ℝ × ℝ)) '' rotDomain), g x =
    ∫ x in rotDomain, |f'.det| • g (f x) at h_cov
  rw [rotEquiv_image_rotDomain] at h_cov
  rw [h_cov]
  have hdet : |f'.det| = 2 := by
    have : f'.det = 2 := rotEquiv_det
    rw [this]; norm_num
  have h_smul : ∫ p in rotDomain, |f'.det| • g (f p) = 2 * ∫ p in rotDomain, g (f p) := by
    simp_rw [hdet, smul_eq_mul, MeasureTheory.integral_const_mul]
  rw [h_smul]
  congr 1
  have h_int_rot := integrable_rot_fun hg
  change Integrable (fun p ↦ rotDomain.indicator (fun p ↦ g (f p)) p) (volume.prod volume)
    at h_int_rot
  rw [← MeasureTheory.integral_indicator measurableSet_rotDomain, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ h_int_rot]
  have h_ind_v : ∀ v : ℝ,
      (∫ u : ℝ, rotDomain.indicator (fun p ↦ g (f p)) (u, v)) =
        (Set.Ioc (0 : ℝ) (1 / 2)).indicator
          (fun v ↦ ∫ u in Set.Icc v (1 - v), g (u - v, u + v)) v := by
    intro v
    by_cases hv : v ∈ Set.Ioc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hv]
      have h_inner : ∀ u : ℝ,
          rotDomain.indicator (fun p ↦ g (f p)) (u, v) =
            (Set.Icc v (1 - v)).indicator (fun u ↦ g (u - v, u + v)) u := by
        intro u
        by_cases hu : u ∈ Set.Icc v (1 - v)
        · have hp : (u, v) ∈ rotDomain := mem_rotDomain_iff.mpr ⟨hv, hu⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hu]
          rfl
        · have hp : (u, v) ∉ rotDomain := fun h ↦ hu (mem_rotDomain_iff.mp h).2
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
      simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc]
    · rw [Set.indicator_of_notMem hv]
      have h_zero : ∀ u : ℝ, rotDomain.indicator (fun p ↦ g (f p)) (u, v) = 0 := by
        intro u
        have hp : (u, v) ∉ rotDomain := fun h ↦ hv (mem_rotDomain_iff.mp h).1
        exact Set.indicator_of_notMem hp _
      simp_rw [h_zero, MeasureTheory.integral_zero]
  simp_rw [h_ind_v, MeasureTheory.integral_indicator measurableSet_Ioc]

private lemma integrableOn_rot_outer {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g preisachTriangle volume) :
    IntegrableOn (fun v : ℝ ↦ ∫ u in Set.Icc v (1 - v), g (u - v, u + v))
      (Set.Ioc (0 : ℝ) (1 / 2)) volume := by
  have h_int := integrable_rot_fun hg
  have h_outer : Integrable (fun v : ℝ ↦ ∫ u : ℝ,
      rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) (u, v)) volume :=
    h_int.integral_prod_right
  have h_eq : (fun v : ℝ ↦ ∫ u : ℝ,
      rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) (u, v)) =
      (Set.Ioc (0 : ℝ) (1 / 2)).indicator
        (fun v : ℝ ↦ ∫ u in Set.Icc v (1 - v), g (u - v, u + v)) := by
    ext v
    by_cases hv : v ∈ Set.Ioc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hv]
      have h_inner : ∀ u : ℝ,
          rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) (u, v) =
            (Set.Icc v (1 - v)).indicator (fun u ↦ g (u - v, u + v)) u := by
        intro u
        by_cases hu : u ∈ Set.Icc v (1 - v)
        · rw [Set.indicator_of_mem (mem_rotDomain_iff.mpr ⟨hv, hu⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (fun h ↦ hu (mem_rotDomain_iff.mp h).2),
            Set.indicator_of_notMem hu]
      simp_rw [h_inner, MeasureTheory.integral_indicator measurableSet_Icc]
    · rw [Set.indicator_of_notMem hv]
      have h_zero : ∀ u : ℝ,
          rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) (u, v) = 0 := by
        intro u
        exact Set.indicator_of_notMem (fun h ↦ hv (mem_rotDomain_iff.mp h).1) _
      simp_rw [h_zero, MeasureTheory.integral_zero]
  rw [h_eq] at h_outer
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mp h_outer

private lemma integrableOn_compat_init {i₀ : ℝ} {r₀ : (ℝ × ℝ) → ℝ}
    (hr₀ : IsCompatibleInit i₀ r₀) :
    IntegrableOn r₀ preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  refine MeasureTheory.Integrable.of_bound hr₀.1.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs]
  rcases (hr₀.2 α hα).1 with h | h <;> simp [h]

private lemma setIntegral_Icc_indicator_Icc_le {v a b δ : ℝ} (hab : a ≤ b) (hgap : b ≤ a + δ) :
    ∫ u in Set.Icc v (1 - v), (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) u ≤ δ := by
  have h_int_full : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have h_mono : ∫ u in Set.Icc v (1 - v), (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) u ≤
      ∫ u : ℝ, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) u := by
    refine MeasureTheory.setIntegral_le_integral h_int_full ?_
    filter_upwards with u
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  refine h_mono.trans ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  linarith

theorem preisachState_L1_lipschitz_of_le {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ}
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hI₁ : ContinuousOn I₁ (Set.Icc 0 t)) (hI₂ : ContinuousOn I₂ (Set.Icc 0 t))
    (hr₀₁ : IsCompatibleInit (I₁ 0) r₀₁) (hr₀₂ : IsCompatibleInit (I₂ 0) r₀₂)
    (h_diff : ∀ τ ∈ Set.Icc 0 t, |I₁ τ - I₂ τ| ≤ δ) :
    ∫ α in preisachTriangle, |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| ≤
      (∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) + 2 * δ := by
  let Im : ℝ → ℝ := fun τ ↦ min (I₁ τ) (I₂ τ)
  let Ip : ℝ → ℝ := fun τ ↦ max (I₁ τ) (I₂ τ)
  let r₀m : (ℝ × ℝ) → ℝ := fun α ↦ min (r₀₁ α) (r₀₂ α)
  let r₀p : (ℝ × ℝ) → ℝ := fun α ↦ max (r₀₁ α) (r₀₂ α)
  have hIm_cont : ContinuousOn Im (Set.Icc 0 t) :=
    fun τ hτ ↦ (hI₁ τ hτ).min (hI₂ τ hτ)
  have hIp_cont : ContinuousOn Ip (Set.Icc 0 t) :=
    fun τ hτ ↦ (hI₁ τ hτ).max (hI₂ τ hτ)
  have hr₀m_comp : IsCompatibleInit (Im 0) r₀m := by
    refine ⟨hr₀₁.1.min hr₀₂.1, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
    · rcases (hr₀₁.2 α hα).1 with h1 | h1 <;> rcases (hr₀₂.2 α hα).1 with h2 | h2 <;>
        simp [r₀m, h1, h2]
    · intro hle
      have hm1 : 0 ≤ r₀₁ α := by rcases (hr₀₁.2 α hα).1 with h | h <;> linarith
      have hm2 : 0 ≤ r₀₂ α := by rcases (hr₀₂.2 α hα).1 with h | h <;> linarith
      apply le_antisymm _ (le_min hm1 hm2)
      rcases le_total (I₁ 0) (I₂ 0) with h12 | h21
      · have hle1 : I₁ 0 ≤ α.1 := by simpa [Im, min_eq_left h12] using hle
        exact (min_le_left _ _).trans_eq ((hr₀₁.2 α hα).2.1 hle1)
      · have hle2 : I₂ 0 ≤ α.1 := by simpa [Im, min_eq_right h21] using hle
        exact (min_le_right _ _).trans_eq ((hr₀₂.2 α hα).2.1 hle2)
    · intro hge
      have h1 : α.2 ≤ I₁ 0 := hge.trans (min_le_left _ _)
      have h2 : α.2 ≤ I₂ 0 := hge.trans (min_le_right _ _)
      simp [r₀m, (hr₀₁.2 α hα).2.2 h1, (hr₀₂.2 α hα).2.2 h2]
  have hr₀p_comp : IsCompatibleInit (Ip 0) r₀p := by
    refine ⟨hr₀₁.1.max hr₀₂.1, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
    · rcases (hr₀₁.2 α hα).1 with h1 | h1 <;> rcases (hr₀₂.2 α hα).1 with h2 | h2 <;>
        simp [r₀p, h1, h2]
    · intro hle
      have h1 : I₁ 0 ≤ α.1 := (le_max_left _ _).trans hle
      have h2 : I₂ 0 ≤ α.1 := (le_max_right _ _).trans hle
      simp [r₀p, (hr₀₁.2 α hα).2.1 h1, (hr₀₂.2 α hα).2.1 h2]
    · intro hge
      have hp1 : r₀₁ α ≤ 1 := by rcases (hr₀₁.2 α hα).1 with h | h <;> linarith
      have hp2 : r₀₂ α ≤ 1 := by rcases (hr₀₂.2 α hα).1 with h | h <;> linarith
      apply le_antisymm (max_le hp1 hp2)
      rcases le_total (I₁ 0) (I₂ 0) with h12 | h21
      · have hge2 : α.2 ≤ I₂ 0 := by simpa [Ip, max_eq_right h12] using hge
        exact ((hr₀₂.2 α hα).2.2 hge2).symm.trans_le (le_max_right _ _)
      · have hge1 : α.2 ≤ I₁ 0 := by simpa [Ip, max_eq_left h21] using hge
        exact ((hr₀₁.2 α hα).2.2 hge1).symm.trans_le (le_max_left _ _)
  let f : (ℝ × ℝ) → ℝ := fun α ↦ preisachState r₀p Ip t α - preisachState r₀m Im t α
  let g : (ℝ × ℝ) → ℝ := fun α ↦ |r₀₁ α - r₀₂ α|
  have hf_int : IntegrableOn f preisachTriangle volume :=
    (integrableOn_preisachState ht hIp_cont hr₀p_comp).sub
      (integrableOn_preisachState ht hIm_cont hr₀m_comp)
  have hg_int : IntegrableOn g preisachTriangle volume :=
    ((integrableOn_compat_init hr₀₁).sub (integrableOn_compat_init hr₀₂)).abs
  have h_abs_int : IntegrableOn
      (fun α ↦ |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α|)
      preisachTriangle volume :=
    ((integrableOn_preisachState ht hI₁ hr₀₁).sub
      (integrableOn_preisachState ht hI₂ hr₀₂)).abs
  have h_pw_le : ∀ α ∈ preisachTriangle,
      |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| ≤ f α := by
    intro α hα
    have hm1 : 0 ≤ r₀₁ α := by rcases (hr₀₁.2 α hα).1 with h | h <;> linarith
    have hm2 : 0 ≤ r₀₂ α := by rcases (hr₀₂.2 α hα).1 with h | h <;> linarith
    have hp1 : r₀₁ α ≤ 1 := by rcases (hr₀₁.2 α hα).1 with h | h <;> linarith
    have hp2 : r₀₂ α ≤ 1 := by rcases (hr₀₂.2 α hα).1 with h | h <;> linarith
    have hm_le_1 : preisachState r₀m Im t α ≤ preisachState r₀₁ I₁ t α :=
      preisachState_mono (fun τ _ ↦ min_le_left _ _) (min_le_left _ _)
        (le_min hm1 hm2) hp1
    have h1_le_p : preisachState r₀₁ I₁ t α ≤ preisachState r₀p Ip t α :=
      preisachState_mono (fun τ _ ↦ le_max_left _ _) (le_max_left _ _)
        hm1 (max_le hp1 hp2)
    have hm_le_2 : preisachState r₀m Im t α ≤ preisachState r₀₂ I₂ t α :=
      preisachState_mono (fun τ _ ↦ min_le_right _ _) (min_le_right _ _)
        (le_min hm1 hm2) hp2
    have h2_le_p : preisachState r₀₂ I₂ t α ≤ preisachState r₀p Ip t α :=
      preisachState_mono (fun τ _ ↦ le_max_right _ _) (le_max_right _ _)
        hm2 (max_le hp1 hp2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_step1 :
      ∫ α in preisachTriangle, |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| ≤
        ∫ α in preisachTriangle, f α :=
    MeasureTheory.setIntegral_mono_on h_abs_int hf_int measurableSet_preisachTriangle h_pw_le
  refine h_step1.trans ?_
  rw [integral_preisachTriangle_rot hf_int, integral_preisachTriangle_rot hg_int]
  have hf_outer := integrableOn_rot_outer hf_int
  have hg_outer := integrableOn_rot_outer hg_int
  have h_const_int : IntegrableOn (fun _ : ℝ ↦ 2 * δ) (Set.Ioc (0 : ℝ) (1 / 2)) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hf_prod_ae : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
      IntegrableOn (fun u ↦ f (u - v, u + v)) (Set.Icc v (1 - v)) volume := by
    have h_ae := (integrable_rot_fun hf_int).prod_left_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h_ae] with v hv hv_int
    have h_eq : ((Set.Icc v (1 - v)).indicator (fun u ↦ f (u - v, u + v))) =
        (fun u ↦ rotDomain.indicator (fun p ↦ f (p.1 - p.2, p.1 + p.2)) (u, v)) := by
      ext u
      by_cases hu : u ∈ Set.Icc v (1 - v)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (mem_rotDomain_iff.mpr ⟨hv, hu⟩)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (fun h ↦ hu (mem_rotDomain_iff.mp h).2)]
    change IntegrableOn (fun u ↦ f (u - v, u + v)) (Set.Icc v (1 - v)) volume
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Icc, h_eq]
    exact hv_int
  have hg_prod_ae : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
      IntegrableOn (fun u ↦ g (u - v, u + v)) (Set.Icc v (1 - v)) volume := by
    have h_ae := (integrable_rot_fun hg_int).prod_left_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h_ae] with v hv hv_int
    have h_eq : ((Set.Icc v (1 - v)).indicator (fun u ↦ g (u - v, u + v))) =
        (fun u ↦ rotDomain.indicator (fun p ↦ g (p.1 - p.2, p.1 + p.2)) (u, v)) := by
      ext u
      by_cases hu : u ∈ Set.Icc v (1 - v)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (mem_rotDomain_iff.mpr ⟨hv, hu⟩)]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem (fun h ↦ hu (mem_rotDomain_iff.mp h).2)]
    change IntegrableOn (fun u ↦ g (u - v, u + v)) (Set.Icc v (1 - v)) volume
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Icc, h_eq]
    exact hv_int
  have h_slice_ae : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
      (∫ u in Set.Icc v (1 - v), f (u - v, u + v)) ≤
        (∫ u in Set.Icc v (1 - v), g (u - v, u + v)) + 2 * δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hf_prod_ae, hg_prod_ae]
      with v hv hf_v hg_v
    obtain ⟨a₁, a₂, b₁, b₂, ha12, ha2_gap, hb12, hb2_gap, h_slice⟩ :=
      preisachState_ordered_slice_le ht hδ hv.1 hv.2 hIm_cont hIp_cont hr₀m_comp hr₀p_comp
        (fun τ _ ↦ min_le_max)
        (fun τ hτ ↦ by
          have hd := abs_le.mp (h_diff τ hτ)
          have h1 : I₁ τ ≤ I₂ τ + δ := by linarith
          have h2 : I₂ τ ≤ I₁ τ + δ := by linarith
          rcases min_choice (I₁ τ) (I₂ τ) with hm | hm <;>
            change max (I₁ τ) (I₂ τ) ≤ min (I₁ τ) (I₂ τ) + δ <;> rw [hm] <;>
            exact max_le (by linarith) (by linarith))
        (fun α _ ↦ min_le_max)
    have h_ind_a_full : Integrable ((Set.Icc a₁ a₂).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have h_ind_b_full : Integrable ((Set.Icc b₁ b₂).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    have h_ind_a_int : IntegrableOn
        (fun u ↦ (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u) (Set.Icc v (1 - v)) volume :=
      h_ind_a_full.integrableOn
    have h_ind_b_int : IntegrableOn
        (fun u ↦ (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u) (Set.Icc v (1 - v)) volume :=
      h_ind_b_full.integrableOn
    have h_rhs_int : IntegrableOn
        (fun u ↦ g (u - v, u + v) + (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u +
          (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u) (Set.Icc v (1 - v)) volume :=
      (hg_v.add h_ind_a_int).add h_ind_b_int
    have h_mono_u :
        ∫ u in Set.Icc v (1 - v), f (u - v, u + v) ≤
          ∫ u in Set.Icc v (1 - v), (g (u - v, u + v) +
            (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u +
            (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u) := by
      refine MeasureTheory.setIntegral_mono_on hf_v h_rhs_int measurableSet_Icc fun u hu ↦ ?_
      have hg_eq : r₀p (u - v, u + v) - r₀m (u - v, u + v) = g (u - v, u + v) := by
        simp only [r₀p, r₀m, g, max_sub_min_eq_abs, abs_sub_comm]
      simpa only [f, hg_eq] using h_slice u hu
    refine h_mono_u.trans ?_
    rw [MeasureTheory.integral_add
        (f := fun u ↦ g (u - v, u + v) + (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u)
        (g := fun u ↦ (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u)
        (hg_v.add h_ind_a_int) h_ind_b_int,
      MeasureTheory.integral_add
        (f := fun u ↦ g (u - v, u + v))
        (g := fun u ↦ (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u)
        hg_v h_ind_a_int]
    have ha_le := setIntegral_Icc_indicator_Icc_le (v := v) ha12 ha2_gap
    have hb_le := setIntegral_Icc_indicator_Icc_le (v := v) hb12 hb2_gap
    linarith
  have h_outer_mono :
      ∫ v in Set.Ioc (0 : ℝ) (1 / 2), ∫ u in Set.Icc v (1 - v), f (u - v, u + v) ≤
        ∫ v in Set.Ioc (0 : ℝ) (1 / 2),
          ((∫ u in Set.Icc v (1 - v), g (u - v, u + v)) + 2 * δ) :=
    MeasureTheory.integral_mono_ae hf_outer (hg_outer.add h_const_int) h_slice_ae
  rw [MeasureTheory.integral_add hg_outer h_const_int,
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal (by norm_num)] at h_outer_mono
  linarith

/-- `L¹(Π)` Lipschitz bound for the non-ideal relay state map:
`∫_Π |r₁(t, α) - r₂(t, α)| dα ≤ ∫_Π |r₀₁(α) - r₀₂(α)| dα + 2 sup_{τ ∈ [0, t]} |I₁(τ) - I₂(τ)|`. -/
theorem preisachState_L1_lipschitz {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI₁ : ContinuousOn I₁ (Set.Icc 0 t)) (hI₂ : ContinuousOn I₂ (Set.Icc 0 t))
    (hr₀₁ : IsCompatibleInit (I₁ 0) r₀₁) (hr₀₂ : IsCompatibleInit (I₂ 0) r₀₂) :
    ∫ α in preisachTriangle, |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| ≤
      (∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
        2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t) := by
  let S := (fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t
  have h_cont : ContinuousOn (fun τ ↦ |I₁ τ - I₂ τ|) (Set.Icc 0 t) := (hI₁.sub hI₂).abs
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, ⟨le_rfl, ht⟩⟩
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne h_cont
  have hbdd : BddAbove S := ⟨|I₁ τ₀ - I₂ τ₀|, fun y ⟨τ, hτ, hy⟩ ↦ hy ▸ hmax hτ⟩
  have hδ_nonneg : 0 ≤ sSup S := (abs_nonneg (I₁ 0 - I₂ 0)).trans
    (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
  refine preisachState_L1_lipschitz_of_le ht hδ_nonneg hI₁ hI₂ hr₀₁ hr₀₂ fun τ hτ ↦ ?_
  exact le_csSup hbdd ⟨τ, hτ, rfl⟩

/-- Scaled continuous Preisach operator Lipschitz estimate:
`|R_0^{(1)}(t) - R_0^{(2)}(t)| ≤ (R₀^{nat} - R₀^{int}) * sup_Π q *
  (∫_Π |r₀₁(α) - r₀₂(α)| dα + 2 sup_{τ ∈ [0, t]} |I₁(τ) - I₂(τ)|)`. -/
theorem preisachOp_lipschitz {Rnat Rint : ℝ} (hR : Rint ≤ Rnat) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI₁ : ContinuousOn I₁ (Set.Icc 0 t)) (hI₂ : ContinuousOn I₂ (Set.Icc 0 t))
    (hr₀₁ : IsCompatibleInit (I₁ 0) r₀₁) (hr₀₂ : IsCompatibleInit (I₂ 0) r₀₂) :
    |preisachOp Rnat Rint q r₀₁ I₁ t - preisachOp Rnat Rint q r₀₂ I₂ t| ≤
      (Rnat - Rint) * preisachSup q *
        ((∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
          2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t)) := by
  rw [preisachOp_def, preisachOp_def]
  have h_sub_eq :
      (Rnat - (Rnat - Rint) * (∫ α in preisachTriangle, q α * preisachState r₀₁ I₁ t α)) -
      (Rnat - (Rnat - Rint) * (∫ α in preisachTriangle, q α * preisachState r₀₂ I₂ t α)) =
      -(Rnat - Rint) *
        ((∫ α in preisachTriangle, q α * preisachState r₀₁ I₁ t α) -
         (∫ α in preisachTriangle, q α * preisachState r₀₂ I₂ t α)) := by
    ring
  rw [h_sub_eq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hR)]
  have h1 := integrableOn_mul_preisachState hq ht hI₁ hr₀₁
  have h2 := integrableOn_mul_preisachState hq ht hI₂ hr₀₂
  rw [← MeasureTheory.integral_sub h1 h2]
  have h_abs1 := integrableOn_preisachState ht hI₁ hr₀₁
  have h_abs2 := integrableOn_preisachState ht hI₂ hr₀₂
  have h_rhs_int : IntegrableOn
      (fun α ↦ preisachSup q * |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α|)
      preisachTriangle volume :=
    (h_abs1.sub h_abs2).abs.const_mul (preisachSup q)
  have h_norm :
      |∫ α in preisachTriangle,
        (q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α)| ≤
        ∫ α in preisachTriangle,
          |q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α| := by
    simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (fun α ↦ q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α)
      (μ := volume.restrict preisachTriangle)
  have h_mono :
      ∫ α in preisachTriangle,
        |q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α| ≤
        ∫ α in preisachTriangle,
          preisachSup q * |preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α| := by
    refine MeasureTheory.setIntegral_mono_on (h1.sub h2).abs h_rhs_int
      measurableSet_preisachTriangle fun α hα ↦ ?_
    have hsub : q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α =
        q α * (preisachState r₀₁ I₁ t α - preisachState r₀₂ I₂ t α) := by ring
    rw [hsub, abs_mul, abs_of_pos (hq.2.1 α hα)]
    exact mul_le_mul_of_nonneg_right (hq.le_preisachSup hα) (abs_nonneg _)
  have h_bound :
      |∫ α in preisachTriangle,
        (q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α)| ≤
        preisachSup q *
          ((∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
            2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t)) := by
    refine (h_norm.trans h_mono).trans ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (preisachState_L1_lipschitz ht hI₁ hI₂ hr₀₁ hr₀₂) hq.preisachSup_nonneg
  calc (Rnat - Rint) *
        |∫ α in preisachTriangle,
          (q α * preisachState r₀₁ I₁ t α - q α * preisachState r₀₂ I₂ t α)|
      ≤ (Rnat - Rint) * (preisachSup q *
          ((∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
            2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t))) :=
        mul_le_mul_of_nonneg_left h_bound (sub_nonneg.mpr hR)
    _ = (Rnat - Rint) * preisachSup q *
          ((∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
            2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t)) := by ring

/-! ### 7. Counterexample to Unscaled Preisach Lipschitz Inequality (§6.1 Erratum) -/

/-- Explicit counterexample showing that the unscaled Lipschitz inequality omitting the prefactor
`(R₀^{nat} - R₀^{int})` fails under all standing assumptions (`1 < R₀^{int} < R₀^{nat}`,
`0 ≤ I_k(t) ≤ 1`, `IsPreisachDensity q`, compatible initial states) even at `t = 0` with
`I₁ = I₂ ≡ 1 / 2` and uniform density `q ≡ 2`: for `R₀^{nat} = 11` and `R₀^{int} = 2`, the output
difference is `9 / 2`, whereas `sup_Π q * (‖r₀₁ - r₀₂‖_{L¹(Π)} + 2 ‖I₁ - I₂‖_∞) = 1 / 2`. -/
theorem exists_counterexample_unscaled_preisach_lipschitz :
    ∃ (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (r₀₁ r₀₂ : (ℝ × ℝ) → ℝ) (I₁ I₂ : ℝ → ℝ) (t : ℝ),
      1 < Rint ∧ Rint < Rnat ∧ IsPreisachDensity q ∧ 0 ≤ t ∧
      (∀ τ ≥ 0, 0 ≤ I₁ τ ∧ I₁ τ ≤ 1) ∧ (∀ τ ≥ 0, 0 ≤ I₂ τ ∧ I₂ τ ≤ 1) ∧
      ContinuousOn I₁ (Set.Icc 0 t) ∧ ContinuousOn I₂ (Set.Icc 0 t) ∧
      IsCompatibleInit (I₁ 0) r₀₁ ∧ IsCompatibleInit (I₂ 0) r₀₂ ∧
      preisachSup q * ((∫ α in preisachTriangle, |r₀₁ α - r₀₂ α|) +
        2 * sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc 0 t)) <
      |preisachOp Rnat Rint q r₀₁ I₁ t - preisachOp Rnat Rint q r₀₂ I₂ t| := by
  classical
  let Rnat : ℝ := 11
  let Rint : ℝ := 2
  let q : ℝ × ℝ → ℝ := uniformPreisachDensity
  let r₀₁ : (ℝ × ℝ) → ℝ := fun α ↦ if α.2 ≤ 1 / 2 then 1 else if α.1 < 1 / 2 then 1 else 0
  let r₀₂ : (ℝ × ℝ) → ℝ := fun α ↦ if α.2 ≤ 1 / 2 then 1 else 0
  let I₁ : ℝ → ℝ := fun _ ↦ 1 / 2
  let I₂ : ℝ → ℝ := fun _ ↦ 1 / 2
  have hr₀₁_comp : IsCompatibleInit (I₁ 0) r₀₁ := by
    refine ⟨?_, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
    · refine Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const ?_
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        measurable_const measurable_const
    · dsimp [r₀₁]; split_ifs <;> simp
    · intro hle
      have h1 : 1 / 2 ≤ α.1 := by simpa [I₁] using hle
      have h2 : ¬ α.2 ≤ 1 / 2 := not_le_of_gt (lt_of_le_of_lt h1 hα.2.1)
      have h3 : ¬ α.1 < 1 / 2 := not_lt_of_ge h1
      dsimp [r₀₁]
      rw [ite_eq_right h2, ite_eq_right h3]
    · intro hge
      have h1 : α.2 ≤ 1 / 2 := by simpa [I₁] using hge
      dsimp [r₀₁]
      rw [ite_eq_left h1]
  have hr₀₂_comp : IsCompatibleInit (I₂ 0) r₀₂ := by
    refine ⟨Measurable.ite (measurableSet_le measurable_snd measurable_const)
        measurable_const measurable_const, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
    · dsimp [r₀₂]; split_ifs <;> simp
    · intro hle
      have h1 : 1 / 2 ≤ α.1 := by simpa [I₂] using hle
      have h2 : ¬ α.2 ≤ 1 / 2 := not_le_of_gt (lt_of_le_of_lt h1 hα.2.1)
      dsimp [r₀₂]
      rw [ite_eq_right h2]
    · intro hge
      have h1 : α.2 ≤ 1 / 2 := by simpa [I₂] using hge
      dsimp [r₀₂]
      rw [ite_eq_left h1]
  refine ⟨Rnat, Rint, q, r₀₁, r₀₂, I₁, I₂, 0, by norm_num, by norm_num,
    isPreisachDensity_uniform, le_rfl,
    fun _ _ ↦ ⟨by norm_num [I₁], by norm_num [I₁]⟩,
    fun _ _ ↦ ⟨by norm_num [I₂], by norm_num [I₂]⟩,
    continuousOn_const, continuousOn_const, hr₀₁_comp, hr₀₂_comp, ?_⟩
  let Q : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 / 2 : ℝ) 1
  have hQ_meas : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ioc
  have hQ_sub : Q ⊆ preisachTriangle := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hx.1, hx.2.trans hy.1, hy.2⟩
  have h_diff_ind : ∀ α ∈ preisachTriangle,
      |r₀₁ α - r₀₂ α| = Q.indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    by_cases hmem : α ∈ Q
    · rw [Set.indicator_of_mem hmem]
      have hx : α.1 < 1 / 2 := hmem.1.2
      have hy : ¬ α.2 ≤ 1 / 2 := not_le_of_gt hmem.2.1
      dsimp [r₀₁, r₀₂]
      rw [ite_eq_right hy, ite_eq_left hx, ite_eq_right hy]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
      by_cases hy : α.2 ≤ 1 / 2
      · dsimp [r₀₁, r₀₂]
        rw [ite_eq_left hy, ite_eq_left hy]
        norm_num
      · have hx : ¬ α.1 < 1 / 2 := by
          intro hlt
          exact hmem ⟨⟨hα.1, hlt⟩, ⟨lt_of_not_ge hy, hα.2.2⟩⟩
        dsimp [r₀₁, r₀₂]
        rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right hy]
        norm_num
  have h_diff_int : ∫ α in preisachTriangle, |r₀₁ α - r₀₂ α| = 1 / 4 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle h_diff_ind,
      MeasureTheory.setIntegral_indicator hQ_meas, Set.inter_eq_self_of_subset_right hQ_sub,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h_sup_0 : sSup ((fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc (0 : ℝ) 0) = 0 := by
    have himg : (fun τ ↦ |I₁ τ - I₂ τ|) '' Set.Icc (0 : ℝ) 0 = {(0 : ℝ)} := by
      ext y
      simp [I₁, I₂]
    rw [himg, csSup_singleton]
  have h_op1_eq : preisachOp Rnat Rint q r₀₁ I₁ 0 =
      11 - 9 * ∫ α in preisachTriangle, (2 : ℝ) * r₀₁ α := by
    rw [preisachOp_def]
    have h9 : Rnat - Rint = 9 := by norm_num [Rnat, Rint]
    rw [show Rnat = 11 from rfl, h9]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
    dsimp [q]
    rw [preisachState_zero hα hr₀₁_comp]
  have h_op2_eq : preisachOp Rnat Rint q r₀₂ I₂ 0 =
      11 - 9 * ∫ α in preisachTriangle, (2 : ℝ) * r₀₂ α := by
    rw [preisachOp_def]
    have h9 : Rnat - Rint = 9 := by norm_num [Rnat, Rint]
    rw [show Rnat = 11 from rfl, h9]
    congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
    dsimp [q]
    rw [preisachState_zero hα hr₀₂_comp]
  have h_int_r1 : IntegrableOn (fun α ↦ (2 : ℝ) * r₀₁ α) preisachTriangle volume :=
    (integrableOn_compat_init hr₀₁_comp).const_mul 2
  have h_int_r2 : IntegrableOn (fun α ↦ (2 : ℝ) * r₀₂ α) preisachTriangle volume :=
    (integrableOn_compat_init hr₀₂_comp).const_mul 2
  have h_op_diff :
      |preisachOp Rnat Rint q r₀₁ I₁ 0 - preisachOp Rnat Rint q r₀₂ I₂ 0| = 9 / 2 := by
    rw [h_op1_eq, h_op2_eq]
    have hsub :
        (11 - 9 * (∫ α in preisachTriangle, (2 : ℝ) * r₀₁ α)) -
        (11 - 9 * (∫ α in preisachTriangle, (2 : ℝ) * r₀₂ α)) =
        -9 * ((∫ α in preisachTriangle, (2 : ℝ) * r₀₁ α) -
          (∫ α in preisachTriangle, (2 : ℝ) * r₀₂ α)) := by ring
    rw [hsub, ← MeasureTheory.integral_sub h_int_r1 h_int_r2]
    have h_sub_fun : ∀ α ∈ preisachTriangle,
        (2 : ℝ) * r₀₁ α - 2 * r₀₂ α = 2 * |r₀₁ α - r₀₂ α| := by
      intro α _
      have hge : r₀₂ α ≤ r₀₁ α := by
        dsimp [r₀₁, r₀₂]
        split_ifs <;> norm_num
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle h_sub_fun,
      MeasureTheory.integral_const_mul, h_diff_int]
    norm_num
  rw [h_diff_int, h_sup_0, preisachSup_uniform, h_op_diff]
  norm_num

end Papers.arxiv_2103_07989
