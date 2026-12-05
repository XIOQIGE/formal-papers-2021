module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp
public import Papers.arxiv_2103_14993.Uniformity
public import Papers.arxiv_2103_14993.PerturbationTheorems
public import Papers.arxiv_2103_14993.PerturbationStability

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Min-Norm Stability Characterization (`thm4.9`) and Non-Vacuity Witnesses

This module formalizes Theorem 4.9 (`thm4.9`) from Section 4 of `arXiv:2103.14993` under
standard Lean axioms together with joint non-vacuity witnesses on `G = ℝ` and
`G = AddCircle (1 : ℝ)`:

* `thm4_9`: full `iff` characterization in `ENNReal` `eLpNorm` for arbitrary Borel `ν` (no
  `IsFiniteMeasure ν` or external `MemLp` hypothesis needed).
* `thm4_9_with_memLp` & `thm4_9_of_isFiniteMeasure`: real-norm `.toReal` forms.
* `standing_hypotheses_nonvacuous`: concrete witness on `G = ℝ` with non-singleton finite measures
  `μ`, `ν`, `ρ ≠ ν`, and `lam ≠ μ` jointly satisfying all hypotheses of
  `thm4_6_repaired_of_isFiniteMeasure`, `thm4_7_repaired_of_isFiniteMeasure`,
  `cor4_8_of_isFiniteMeasure`, and `thm4_9`.
* `thm4_6_infinite_dim_nonvacuous`: infinite-dimensional, non-finite `σ`-finite witness on
  `G = AddCircle (1 : ℝ)` for `thm4_6_repaired` (`¬ FiniteDimensional ℂ (Lp ℂ 2 μ)`,
  `¬ IsFiniteMeasure ν`, `¬ IsFiniteMeasure ρ`, `ρ ≠ ν`).

## Source correspondence

* `thm4.9` (`main.tex:688-707`): `thm4_9`, `thm4_9_with_memLp`, `thm4_9_of_isFiniteMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2103_14993

/-! ### Private helpers -/

section PrivateHelpers

private lemma one_lt_ofReal_of_one_lt {r : ℝ} (hr : 1 < r) : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).2 hr

private lemma fact_one_le_ofReal {r : ℝ} (hr : 1 < r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨(one_lt_ofReal_of_one_lt hr).le⟩

private lemma nontrivial_lp_of_ne_zero {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] (hm : m ≠ 0) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤) :
    Nontrivial (Lp ℂ r m) := by
  let u : Lp ℂ r m := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  refine ⟨⟨u, 0, fun hu ↦ ?_⟩⟩
  have hnorm : eLpNorm (⇑u) r m = 0 := by
    rw [hu]
    exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ r m)).trans (by simp)
  have heq : eLpNorm (⇑u) r m = eLpNorm (fun _ : α ↦ (1 : ℂ)) r m :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_const (1 : ℂ)))
  rw [heq, eLpNorm_const (1 : ℂ) hr0 hm] at hnorm
  have hpow0 : m univ ^ (1 / r.toReal) = 0 := by simpa using hnorm
  have hrpos : 0 < 1 / r.toReal := one_div_pos.mpr (ENNReal.toReal_pos hr0 hr_top)
  rw [ENNReal.rpow_eq_zero_iff] at hpow0
  rcases hpow0 with ⟨h0, _⟩ | ⟨_, hneg⟩
  · exact hm (Measure.measure_univ_eq_zero.mp h0)
  · linarith

private lemma eq_zero_of_lp_subsingleton {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤)
    (hsub : Subsingleton (Lp ℂ r m)) : m = 0 := by
  by_contra hm
  obtain ⟨a, b, hab⟩ := nontrivial_lp_of_ne_zero hm hr0 hr_top
  exact hab (Subsingleton.elim a b)

private lemma norm_equiv_pos_of_nontrivial {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
    (S : E ≃L[ℂ] F) :
    0 < ‖S.toContinuousLinearMap‖ ∧ 0 < ‖S.symm.toContinuousLinearMap‖ ∧
      1 ≤ ‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖ := by
  obtain ⟨y, hy0⟩ := exists_ne (0 : F)
  let x : E := S.symm y
  have hx_eq : S x = y := S.apply_symm_apply y
  have hx_pos : 0 < ‖x‖ :=
    norm_pos_iff.mpr fun hx0 ↦ hy0 (by rw [← hx_eq, hx0, map_zero])
  have hS_bound : ‖y‖ ≤ ‖S.toContinuousLinearMap‖ * ‖x‖ := by
    rw [← hx_eq]; exact S.toContinuousLinearMap.le_opNorm x
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hS_pos : 0 < ‖S.toContinuousLinearMap‖ := by
    by_contra hle
    have h0 : ‖S.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hS_bound
    linarith
  have hSinv_bound : ‖x‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖y‖ :=
    S.symm.toContinuousLinearMap.le_opNorm y
  have hSinv_pos : 0 < ‖S.symm.toContinuousLinearMap‖ := by
    by_contra hle
    have h0 : ‖S.symm.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hSinv_bound
    linarith [hx_pos, hSinv_bound]
  have hprod : ‖y‖ ≤ (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by
    calc ‖y‖ ≤ ‖S.toContinuousLinearMap‖ * ‖x‖ := hS_bound
      _ ≤ ‖S.toContinuousLinearMap‖ * (‖S.symm.toContinuousLinearMap‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hSinv_bound hS_pos.le
      _ = (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by ring
  refine ⟨hS_pos, hSinv_pos, ?_⟩
  nlinarith

private lemma eLpNorm_sub_le_eLpNorm_add {α : Type*} [MeasurableSpace α] {m : Measure α}
    {r : ℝ≥0∞} (hr : 1 ≤ r) {g₁ g₂ : α → ℂ} (hg₂ : AEStronglyMeasurable g₂ m) :
    eLpNorm (fun x ↦ g₁ x - g₂ x) r m ≤ eLpNorm g₁ r m + eLpNorm g₂ r m := by
  have heq : (fun x ↦ g₁ x - g₂ x) = g₁ + (-g₂) := funext fun x ↦ sub_eq_add_neg _ _
  have hneg : eLpNorm (-g₂) r m = eLpNorm g₂ r m :=
    eLpNorm_congr_norm_ae hg₂.neg hg₂ (.of_forall fun x ↦ norm_neg (g₂ x))
  rw [heq]
  exact (eLpNorm_add_le hr).trans_eq (by rw [hneg])

private lemma eLpNorm_rpow_eq_ofReal_toReal_rpow {α : Type*} [MeasurableSpace α] {m : Measure α}
    {r : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) {g : α → ℂ} (hg : eLpNorm g r m ≠ ⊤) :
    eLpNorm g r m ^ q = ENNReal.ofReal ((eLpNorm g r m).toReal ^ q) := by
  nth_rw 1 [← ENNReal.ofReal_toReal hg]
  exact ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq

private lemma aestronglyMeasurable_fourierTransform_finite {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {μ : Measure G} [IsFiniteMeasure μ]
    (ν : Measure (PontryaginDual (Multiplicative G))) {p : ℝ} (hp : 1 < p)
    {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    AEStronglyMeasurable (fourierTransform μ f) ν := by
  have _ : PolishSpace G := polishSpace_of_sigmaCompact_metrizable G
  have hint : Integrable f μ := integrable_of_memLp_of_one_lt hp hf
  exact (continuous_fourierTransform hint).measurable.aestronglyMeasurable

private lemma memLp_fourierTransform_finite {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [IsFiniteMeasure ν] {p q : ℝ}
    (hp : 1 < p) {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν :=
  MemLp.of_bound (aestronglyMeasurable_fourierTransform_finite ν hp hf) (∫ x, ‖f x‖ ∂μ)
    (.of_forall fun γ ↦ norm_fourierTransform_le μ f γ)

private lemma eLpNorm_real_bounds_of_frame {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    (hFrame : IsPQFrameMeasureWith p q A B μ ν) {f : G → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    A ^ (1 / q) * (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν).toReal ∧
    (eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν).toReal ≤
      B ^ (1 / q) * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
  rcases isPQFrameMeasureWith_iff.1 hFrame with ⟨_, hq, hA, hAB, hspec⟩
  have hB : 0 < B := hA.trans_le hAB
  have hq0 : 0 < q := by linarith
  obtain ⟨hhat_mem, hlow, hupp⟩ := hspec f hf
  have hpow_low : A * (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ q ≤
      (eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν).toReal ^ q := by
    rw [eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hf.eLpNorm_ne_top,
      eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hhat_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hA.le] at hlow
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlow
  have hpow_upp : (eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν).toReal ^ q ≤
      B * (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ q := by
    rw [eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hf.eLpNorm_ne_top,
      eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hhat_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hB.le] at hupp
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hupp
  refine ⟨?_, ?_⟩
  · have h1 := Real.rpow_le_rpow (by positivity) hpow_low (div_nonneg zero_le_one hq0.le)
    rw [Real.mul_rpow hA.le (by positivity)] at h1
    simp_rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq0.ne',
      Real.rpow_one] at h1
    exact h1
  · have h1 := Real.rpow_le_rpow (by positivity) hpow_upp (div_nonneg zero_le_one hq0.le)
    rw [Real.mul_rpow hB.le (by positivity)] at h1
    simp_rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq0.ne',
      Real.rpow_one] at h1
    exact h1

private lemma eLpNorm_scale32_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {g : α → ℂ} (hg : AEStronglyMeasurable g (ENNReal.ofReal (9 / 4) • m)) :
    eLpNorm (fun x ↦ (3 / 2 : ℂ) * g x) 2 m = eLpNorm g 2 (ENNReal.ofReal (9 / 4) • m) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (9 / 4)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (by norm_num)
  have hm_ac : m ≪ c • m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
    exact hs.resolve_left hc_pos.ne'
  have hg_m : AEStronglyMeasurable g m := hg.mono_ac hm_ac
  have hsc_m : AEStronglyMeasurable (fun x ↦ (3 / 2 : ℂ) * g x) m :=
    aestronglyMeasurable_const.mul hg_m
  apply ENNReal.rpow_left_injective two_ne_zero; dsimp only
  have h1 : eLpNorm (fun x ↦ (3 / 2 : ℂ) * g x) 2 m ^ (2 : ℝ) =
      ∫⁻ x, ‖(3 / 2 : ℂ) * g x‖ₑ ^ (2 : ℝ) ∂m := by
    simpa using eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hsc_m
  have h2 : eLpNorm g 2 (c • m) ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(c • m) := by
    simpa using eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hg
  rw [h1, h2, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  have h32 : ‖(3 / 2 : ℂ)‖ₑ ^ (2 : ℝ) = c := by
    rw [← ofReal_norm, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    norm_num [c]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h32]

private lemma eLpNorm_scale23_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {g : α → ℂ} (hg : AEStronglyMeasurable g m) :
    eLpNorm (fun x ↦ (2 / 3 : ℂ) * g x) 2 (ENNReal.ofReal (9 / 4) • m) = eLpNorm g 2 m := by
  have hsm_ac : ENNReal.ofReal (9 / 4) • m ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, hs, mul_zero]
  have hg_cm : AEStronglyMeasurable (fun x ↦ (2 / 3 : ℂ) * g x) (ENNReal.ofReal (9 / 4) • m) :=
    (aestronglyMeasurable_const.mul hg).mono_ac hsm_ac
  have heq : (fun x ↦ (3 / 2 : ℂ) * ((2 / 3 : ℂ) * g x)) = g := funext fun x ↦ by ring
  rw [← eLpNorm_scale32_eq m hg_cm, heq]

private lemma scaleLp_memLp32 {α : Type*} [MeasurableSpace α] (m : Measure α)
    (u : Lp ℂ 2 (ENNReal.ofReal (9 / 4) • m)) :
    MemLp (fun x ↦ (3 / 2 : ℂ) * u x) 2 m := by
  rw [memLp_iff, eLpNorm_scale32_eq m (Lp.aestronglyMeasurable u)]
  exact Lp.eLpNorm_lt_top u

private lemma scaleLp_memLp23 {α : Type*} [MeasurableSpace α] (m : Measure α)
    (v : Lp ℂ 2 m) :
    MemLp (fun x ↦ (2 / 3 : ℂ) * v x) 2 (ENNReal.ofReal (9 / 4) • m) := by
  rw [memLp_iff, eLpNorm_scale23_eq m (Lp.aestronglyMeasurable v)]
  exact Lp.eLpNorm_lt_top v

private def scaleLpEquiv {α : Type*} [MeasurableSpace α] (m : Measure α) {r : ℝ≥0∞}
    (hr : r = 2) [Fact (1 ≤ r)] :
    Lp ℂ r (ENNReal.ofReal (9 / 4) • m) ≃L[ℂ] Lp ℂ r m := by
  subst hr
  let c : ℝ≥0∞ := ENNReal.ofReal (9 / 4)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (by norm_num)
  have hm_ac : m ≪ c • m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
    exact hs.resolve_left hc_pos.ne'
  have hsm_ac : c • m ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, hs, mul_zero]
  let S_lin : Lp ℂ 2 (c • m) →ₗ[ℂ] Lp ℂ 2 m :=
    { toFun := fun u ↦ (scaleLp_memLp32 m u).toLp (fun x ↦ (3 / 2 : ℂ) * u x)
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp (scaleLp_memLp32 m (u₁ + u₂))).trans ?_)
        filter_upwards [Lp.coeFn_add
            ((scaleLp_memLp32 m u₁).toLp (fun x ↦ (3 / 2 : ℂ) * u₁ x))
            ((scaleLp_memLp32 m u₂).toLp (fun x ↦ (3 / 2 : ℂ) * u₂ x)),
          MemLp.coeFn_toLp (scaleLp_memLp32 m u₁),
          MemLp.coeFn_toLp (scaleLp_memLp32 m u₂),
          hm_ac (Lp.coeFn_add u₁ u₂)] with x hadd h1 h2 hu
        rw [hadd, Pi.add_apply, h1, h2, hu, Pi.add_apply, mul_add]
      map_smul' := fun k u ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp (scaleLp_memLp32 m (k • u))).trans ?_)
        filter_upwards [Lp.coeFn_smul k
            ((scaleLp_memLp32 m u).toLp (fun x ↦ (3 / 2 : ℂ) * u x)),
          MemLp.coeFn_toLp (scaleLp_memLp32 m u),
          hm_ac (Lp.coeFn_smul k u)] with x hsmul h1 hu
        rw [RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, hu, Pi.smul_apply,
          smul_eq_mul]; ring }
  let S_inv_lin : Lp ℂ 2 m →ₗ[ℂ] Lp ℂ 2 (c • m) :=
    { toFun := fun v ↦ (scaleLp_memLp23 m v).toLp (fun x ↦ (2 / 3 : ℂ) * v x)
      map_add' := fun v₁ v₂ ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp (scaleLp_memLp23 m (v₁ + v₂))).trans ?_)
        filter_upwards [Lp.coeFn_add
            ((scaleLp_memLp23 m v₁).toLp (fun x ↦ (2 / 3 : ℂ) * v₁ x))
            ((scaleLp_memLp23 m v₂).toLp (fun x ↦ (2 / 3 : ℂ) * v₂ x)),
          MemLp.coeFn_toLp (scaleLp_memLp23 m v₁),
          MemLp.coeFn_toLp (scaleLp_memLp23 m v₂),
          hsm_ac (Lp.coeFn_add v₁ v₂)] with x hadd h1 h2 hv
        rw [hadd, Pi.add_apply, h1, h2, hv, Pi.add_apply, mul_add]
      map_smul' := fun k v ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp (scaleLp_memLp23 m (k • v))).trans ?_)
        filter_upwards [Lp.coeFn_smul k
            ((scaleLp_memLp23 m v).toLp (fun x ↦ (2 / 3 : ℂ) * v x)),
          MemLp.coeFn_toLp (scaleLp_memLp23 m v),
          hsm_ac (Lp.coeFn_smul k v)] with x hsmul h1 hv
        rw [RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, hv, Pi.smul_apply,
          smul_eq_mul]; ring }
  have hS_norm : ∀ u : Lp ℂ 2 (c • m), ‖S_lin u‖ = ‖u‖ := fun u ↦ by
    change ‖(scaleLp_memLp32 m u).toLp _‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
      eLpNorm_scale32_eq m (Lp.aestronglyMeasurable u)]
  have hSinv_norm : ∀ v : Lp ℂ 2 m, ‖S_inv_lin v‖ = ‖v‖ := fun v ↦ by
    change ‖(scaleLp_memLp23 m v).toLp _‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
      eLpNorm_scale23_eq m (Lp.aestronglyMeasurable v)]
  let S_clm : Lp ℂ 2 (c • m) →L[ℂ] Lp ℂ 2 m :=
    S_lin.mkContinuous 1 fun u ↦ by rw [one_mul, hS_norm]
  let S_inv_clm : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 (c • m) :=
    S_inv_lin.mkContinuous 1 fun v ↦ by rw [one_mul, hSinv_norm]
  refine
    { toLinearMap := S_lin
      invFun := S_inv_clm
      left_inv := fun u ↦ Lp.ext ?_
      right_inv := fun v ↦ Lp.ext ?_
      continuous_toFun := S_clm.continuous
      continuous_invFun := S_inv_clm.continuous }
  · filter_upwards [MemLp.coeFn_toLp (scaleLp_memLp23 m (S_lin u)),
      hsm_ac (MemLp.coeFn_toLp (scaleLp_memLp32 m u))] with x h1 h2
    change (⇑(S_inv_lin (S_lin u))) x = _ at h1
    change (⇑(S_lin u)) x = _ at h2
    change (⇑(S_inv_lin (S_lin u))) x = _
    rw [h1, h2]; ring
  · filter_upwards [MemLp.coeFn_toLp (scaleLp_memLp32 m (S_inv_lin v)),
      hm_ac (MemLp.coeFn_toLp (scaleLp_memLp23 m v))] with x h1 h2
    change (⇑(S_lin (S_inv_lin v))) x = _ at h1
    change (⇑(S_inv_lin v)) x = _ at h2
    change (⇑(S_lin (S_inv_lin v))) x = _
    rw [h1, h2]; ring

private lemma scaleLpEquiv_coeFn {α : Type*} [MeasurableSpace α] (m : Measure α) {r : ℝ≥0∞}
    (hr : r = 2) [Fact (1 ≤ r)] (u : Lp ℂ r (ENNReal.ofReal (9 / 4) • m)) :
    ⇑(scaleLpEquiv m hr u) =ᵐ[m] fun x ↦ (3 / 2 : ℂ) * u x := by
  subst hr
  exact MemLp.coeFn_toLp (scaleLp_memLp32 m u)

private lemma synthesisOpL2_coeFn_count_addCircle {T : ℝ} [Fact (0 < T)]
    [MeasurableSpace (PontryaginDual (Multiplicative (AddCircle T)))]
    [BorelSpace (PontryaginDual (Multiplicative (AddCircle T)))]
    [Countable (PontryaginDual (Multiplicative (AddCircle T)))]
    {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B (AddCircle.haarAddCircle (T := T))
      (Measure.count : Measure (PontryaginDual (Multiplicative (AddCircle T)))))
    (ψ : Lp ℂ 2 (Measure.count : Measure (PontryaginDual (Multiplicative (AddCircle T)))))
    (hψ : Integrable (⇑ψ) Measure.count) :
    ⇑(synthesisOpL2 hBessel ψ) =ᵐ[AddCircle.haarAddCircle (T := T)]
      inverseFourierTransform Measure.count (⇑ψ) := by
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  let ν : Measure (PontryaginDual (Multiplicative (AddCircle T))) := Measure.count
  let e : ℤ ≃ PontryaginDual (Multiplicative (AddCircle T)) :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := T)).toEquiv
  have hchar : ∀ (x : AddCircle T) (n : ℤ), charPairing x (e n) = fourier n x := fun x n ↦ by
    simp [e, TauCeti.fourierPontryaginDualEquiv_apply, TauCeti.coe_fourierPontryaginDual]
  let g : AddCircle T → ℂ := inverseFourierTransform ν (⇑ψ)
  have hg_eq : ∀ x : AddCircle T, g x = ∑' k : ℤ, (⇑ψ) (e k) * fourier k x := fun x ↦ by
    dsimp only [g]
    rw [inverseFourierTransform_def, integral_countable (integrable_mul_charPairing hψ x),
      ← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hreal : ν.real {e k} = 1 := by simp [ν, Measure.real_def]
    rw [hreal, one_smul, hchar x k]
  have hψ_sum : Summable (fun k : ℤ ↦ ‖(⇑ψ) (e k)‖) :=
    (integrable_count_iff.1 hψ).comp_injective e.injective
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ ∑' k : ℤ, (⇑ψ) (e k) * fourier k x from funext hg_eq]
    refine continuous_tsum (fun k ↦ continuous_const.mul (fourier k).continuous) hψ_sum
      fun k x ↦ ?_
    rw [← hchar x k, norm_mul, norm_charPairing, mul_one]
  have hg_mem : MemLp g 2 μ :=
    MemLp.of_bound hg_cont.aestronglyMeasurable (∫ γ, ‖(⇑ψ) γ‖ ∂ν)
      (.of_forall fun x ↦ norm_inverseFourierTransform_le ν (⇑ψ) x)
  let Tψ : Lp ℂ 2 μ := synthesisOpL2 hBessel ψ
  let gLp : Lp ℂ 2 μ := hg_mem.toLp g
  suffices hrep : (fourierBasis (T := T)).repr Tψ = (fourierBasis (T := T)).repr gLp by
    have heq : Tψ = gLp := (fourierBasis (T := T)).repr.injective hrep
    change ⇑Tψ =ᵐ[μ] g
    rw [heq]
    exact hg_mem.coeFn_toLp
  ext n
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  have hlhs : ⟪fourierLp (T := T) 2 n, Tψ⟫_ℂ = (⇑ψ) (e n) := by
    change ⟪fourierLp (T := T) 2 n, synthesisOpL2 hBessel ψ⟫_ℂ = _
    rw [← cor4_4 hBessel, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    have hae_an : ∀ γ, (analysisOpL2 hBessel (fourierLp (T := T) 2 n)) γ =
        fourierTransform μ (fourier n) γ := fun γ ↦ by
      have hae1 := analysisOpL2_coeFn hBessel (fourierLp (T := T) 2 n)
      have hpt : (analysisOpL2 hBessel (fourierLp (T := T) 2 n)) γ =
          fourierTransform μ (⇑(fourierLp (T := T) 2 n)) γ := by
        by_contra hne
        have h0 : ν {γ} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 hae1)
        simp [ν] at h0
      rw [hpt, fourierTransform_congr_ae (coeFn_fourierLp (T := T) 2 n) γ]
    have hft_ek : ∀ k : ℤ, fourierTransform μ (fourier n) (e k) =
        if k = n then (1 : ℂ) else 0 := fun k ↦ by
      rw [fourierTransform_def]
      have hfc : fourierCoeff (⇑(fourier (T := T) n)) k = if k = n then (1 : ℂ) else 0 := by
        rw [fourierCoeff_fourier, Pi.single_apply]
      rw [← hfc, fourierCoeff]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hchar x k, fourier_neg, smul_eq_mul, mul_comm, RCLike.star_def]
    have hint_an : Integrable (fun γ ↦
        ⟪(analysisOpL2 hBessel (fourierLp (T := T) 2 n)) γ, (⇑ψ) γ⟫_ℂ) ν := by
      simpa [L2.inner_def] using
        L2.integrable_inner (𝕜 := ℂ) (analysisOpL2 hBessel (fourierLp (T := T) 2 n)) ψ
    rw [integral_countable hint_an, ← e.tsum_eq]
    have hterm : ∀ k : ℤ, ν.real {e k} •
          ⟪(analysisOpL2 hBessel (fourierLp (T := T) 2 n)) (e k), (⇑ψ) (e k)⟫_ℂ =
        if k = n then (⇑ψ) (e n) else 0 := fun k ↦ by
      have hreal : ν.real {e k} = 1 := by simp [ν, Measure.real_def]
      rw [hreal, one_smul, RCLike.inner_apply, hae_an (e k), hft_ek k]
      by_cases hkn : k = n <;> simp [hkn]
    simp_rw [hterm, tsum_ite_eq]
  have hrhs : ⟪fourierLp (T := T) 2 n, gLp⟫_ℂ = (⇑ψ) (e n) := by
    rw [L2.inner_def]
    have hae_g : (fun x ↦ ⟪(fourierLp (T := T) 2 n) x, (⇑gLp) x⟫_ℂ) =ᵐ[μ]
        fun x ↦ ∑' k : ℤ, (⇑ψ) (e k) * (fourier k x * star (fourier n x)) := by
      filter_upwards [coeFn_fourierLp (T := T) 2 n, hg_mem.coeFn_toLp] with x hf hg
      rw [RCLike.inner_apply, hf, hg, hg_eq x, mul_comm, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [← RCLike.star_def]; ring
    have hint_k : ∀ k : ℤ,
        Integrable (fun x ↦ (⇑ψ) (e k) * (fourier k x * star (fourier n x))) μ := fun k ↦ by
      have hcont : Continuous (fun x ↦ (⇑ψ) (e k) * (fourier k x * star (fourier n x))) :=
        continuous_const.mul
          ((fourier (T := T) k).continuous.mul (fourier (T := T) n).continuous.star)
      exact Integrable.of_bound hcont.aestronglyMeasurable ‖(⇑ψ) (e k)‖ (.of_forall fun x ↦ by
        rw [← hchar x k, ← hchar x n, norm_mul, norm_mul, norm_star, norm_charPairing,
          norm_charPairing, mul_one, mul_one])
    have hnorm_k : ∀ k : ℤ,
        ∫ x, ‖(⇑ψ) (e k) * (fourier k x * star (fourier n x))‖ ∂μ = ‖(⇑ψ) (e k)‖ := fun k ↦ by
      have heq : (fun x ↦ ‖(⇑ψ) (e k) * (fourier k x * star (fourier n x))‖) =
          fun _ ↦ ‖(⇑ψ) (e k)‖ := funext fun x ↦ by
        rw [← hchar x k, ← hchar x n, norm_mul, norm_mul, norm_star, norm_charPairing,
          norm_charPairing, mul_one, mul_one]
      rw [heq, integral_const, smul_eq_mul]
      simp [Measure.real_def]
    rw [integral_congr_ae hae_g,
      ← integral_tsum_of_summable_integral_norm hint_k (by simp_rw [hnorm_k]; exact hψ_sum)]
    have hterm : ∀ k : ℤ,
        ∫ x, (⇑ψ) (e k) * (fourier k x * star (fourier n x)) ∂μ =
          if k = n then (⇑ψ) (e n) else 0 := fun k ↦ by
      rw [integral_const_mul]
      have hfc : fourierCoeff (⇑(fourier (T := T) k)) n =
          if n = k then (1 : ℂ) else 0 := by
        rw [fourierCoeff_fourier, Pi.single_apply]
      have hint_eq : ∫ x, fourier k x * star (fourier n x) ∂μ =
          fourierCoeff (⇑(fourier (T := T) k)) n := by
        rw [fourierCoeff]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [fourier_neg, smul_eq_mul, mul_comm, RCLike.star_def]
      rw [hint_eq, hfc]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
    simp_rw [hterm, tsum_ite_eq]
  rw [hlhs, hrhs]

end PrivateHelpers

/-! ### Theorem 4.9: Min-norm characterization of `(p, q)`-frame measure stability -/

section Theorem49

/-- **Theorem 4.9 (`thm4.9`)**: given a `(p, q)`-frame measure `ν` for `μ` and a bounded
invertible operator `S : L^p(lam) ≃L[ℂ] L^p(μ)`, `ν` is a `(p, q)`-frame measure for `lam` if
and only if there exists `M > 1` satisfying the `min`-norm perturbation inequality `(4.3)`. -/
theorem thm4_9 {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] {ν : Measure (PontryaginDual (Multiplicative G))}
    (hFrame : IsPQFrameMeasure p q μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ) :
    IsPQFrameMeasure p q lam ν ↔
      ∃ M : ℝ, 1 < M ∧
        ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
          eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≤
            ENNReal.ofReal M *
              min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
                (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) := by
  obtain ⟨A, B, hμF⟩ := isPQFrameMeasure_iff.1 hFrame
  rcases isPQFrameMeasureWith_iff.1 hμF with ⟨hp, hq, hA, hAB, hμSpec⟩
  have hB : 0 < B := hA.trans_le hAB
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hμ0 : μ = 0
  · have hsub_μ : Subsingleton (Lp ℂ (ENNReal.ofReal p) μ) :=
      ⟨fun u v ↦ Lp.ext (by simp [EventuallyEq, hμ0])⟩
    have hsub_lam : Subsingleton (Lp ℂ (ENNReal.ofReal p) lam) :=
      ⟨fun x y ↦ S.injective (Subsingleton.elim _ _)⟩
    have hlam0 : lam = 0 :=
      eq_zero_of_lp_subsingleton (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hsub_lam
    refine ⟨fun _ ↦ ⟨2, one_lt_two, fun f ↦ ?_⟩, fun _ ↦ ?_⟩
    · have hft0 : (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ) = 0 :=
        funext fun γ ↦ by simp [hμ0, hlam0]
      rw [hft0, eLpNorm_zero]
      exact zero_le
    · refine isPQFrameMeasure_iff.2 ⟨1, 1, isPQFrameMeasureWith_iff.2
        ⟨hp, hq, one_pos, le_rfl, fun f _ ↦ ?_⟩⟩
      have hft0 : fourierTransform lam f = 0 := funext fun γ ↦ by simp [hlam0]
      rw [hft0]
      exact ⟨MemLp.zero, by simp [hlam0]⟩
  have _ : Nontrivial (Lp ℂ (ENNReal.ofReal p) μ) :=
    nontrivial_lp_of_ne_zero hμ0 (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  obtain ⟨hS_pos, hSinv_pos, hS_prod⟩ := norm_equiv_pos_of_nontrivial S
  constructor
  · intro hlamFrame
    obtain ⟨C, D, hlamF⟩ := isPQFrameMeasure_iff.1 hlamFrame
    rcases isPQFrameMeasureWith_iff.1 hlamF with ⟨_, _, hC, hCD, _⟩
    have hD : 0 < D := hC.trans_le hCD
    let M₁ : ℝ := 1 + (D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖
    let M₂ : ℝ := 1 + (B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖
    let M : ℝ := 2 + max ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖)
      ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖)
    have hM1 : 1 < M := by
      dsimp [M]
      have hmax_nn : 0 ≤ max ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖)
          ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖) :=
        le_max_of_le_left (by positivity)
      linarith
    have hM₁_le : M₁ ≤ M := by
      dsimp [M₁, M]
      linarith [le_max_left ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖)
        ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖)]
    have hM₂_le : M₂ ≤ M := by
      dsimp [M₂, M]
      linarith [le_max_right ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖)
        ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖)]
    refine ⟨M, hM1, fun f ↦ ?_⟩
    have haesm_μ : AEStronglyMeasurable (fourierTransform μ (⇑(S f))) ν :=
      aestronglyMeasurable_fourierTransform_finite ν hp (Lp.memLp (S f))
    have haesm_lam : AEStronglyMeasurable (fourierTransform lam (⇑f)) ν :=
      aestronglyMeasurable_fourierTransform_finite ν hp (Lp.memLp f)
    have htri : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
          fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≤
        eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν +
          eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν :=
      eLpNorm_sub_le_eLpNorm_add (ENNReal.one_le_ofReal.2 hq.le) haesm_lam
    obtain ⟨hμ_low, hμ_upp⟩ := eLpNorm_real_bounds_of_frame hμF (Lp.memLp (S f))
    obtain ⟨hlam_low, hlam_upp⟩ := eLpNorm_real_bounds_of_frame hlamF (Lp.memLp f)
    have hSf_eq : (eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ).toReal = ‖S f‖ := (Lp.norm_def (S f)).symm
    have hf_eq : (eLpNorm (⇑f) (ENNReal.ofReal p) lam).toReal = ‖f‖ := (Lp.norm_def f).symm
    rw [hSf_eq] at hμ_low hμ_upp
    rw [hf_eq] at hlam_low hlam_upp
    have hne_μ : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≠ ⊤ :=
      (hμSpec _ (Lp.memLp (S f))).1.eLpNorm_ne_top
    have hne_lam : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≠ ⊤ :=
      ((isPQFrameMeasureWith_iff.1 hlamF).2.2.2.2 _ (Lp.memLp f)).1.eLpNorm_ne_top
    have h1 : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
          fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal M * eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
      have hreal : (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal ≤
          ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖) *
            (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal := by
        have hSinv_f : ‖f‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := by
          have hss : S.symm (S f) = f := S.symm_apply_apply f
          calc ‖f‖ = ‖S.symm (S f)‖ := by rw [hss]
            _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := S.symm.toContinuousLinearMap.le_opNorm _
        have hDA : D ^ (1 / q) * (A ^ (1 / q))⁻¹ = (D / A) ^ (1 / q) := by
          rw [div_eq_mul_inv D A, Real.mul_rpow hD.le (inv_nonneg.2 hA.le), Real.inv_rpow hA.le]
        calc (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal
            ≤ D ^ (1 / q) * ‖f‖ := hlam_upp
          _ ≤ D ^ (1 / q) * (‖S.symm.toContinuousLinearMap‖ * ‖S f‖) :=
              mul_le_mul_of_nonneg_left hSinv_f (by positivity)
          _ ≤ D ^ (1 / q) * (‖S.symm.toContinuousLinearMap‖ *
                ((A ^ (1 / q))⁻¹ *
                  (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal)) := by
              gcongr
              rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hA _), mul_comm]
              exact hμ_low
          _ = ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖) *
                (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal := by
              rw [← hDA]; ring
      have he1 : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≤
          ENNReal.ofReal ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖) *
            eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
        rw [← ENNReal.ofReal_toReal hne_lam, ← ENNReal.ofReal_toReal hne_μ,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      calc eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
              fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν
          ≤ eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν +
              eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := htri
        _ ≤ 1 * eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν +
              ENNReal.ofReal ((D / A) ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖) *
                eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
            rw [one_mul]; exact add_le_add le_rfl he1
        _ = ENNReal.ofReal M₁ *
              eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
            rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        _ ≤ ENNReal.ofReal M *
              eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
            gcongr
    have h2 : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
          fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal M * eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
      have hreal : (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal ≤
          ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖) *
            (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal := by
        have hS_f : ‖S f‖ ≤ ‖S.toContinuousLinearMap‖ * ‖f‖ := S.toContinuousLinearMap.le_opNorm f
        have hBC : B ^ (1 / q) * (C ^ (1 / q))⁻¹ = (B / C) ^ (1 / q) := by
          rw [div_eq_mul_inv B C, Real.mul_rpow hB.le (inv_nonneg.2 hC.le), Real.inv_rpow hC.le]
        calc (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
            ≤ B ^ (1 / q) * ‖S f‖ := hμ_upp
          _ ≤ B ^ (1 / q) * (‖S.toContinuousLinearMap‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left hS_f (by positivity)
          _ ≤ B ^ (1 / q) * (‖S.toContinuousLinearMap‖ *
                ((C ^ (1 / q))⁻¹ *
                  (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal)) := by
              gcongr
              rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hC _), mul_comm]
              exact hlam_low
          _ = ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖) *
                (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal := by
              rw [← hBC]; ring
      have he2 : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≤
          ENNReal.ofReal ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖) *
            eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
        rw [← ENNReal.ofReal_toReal hne_μ, ← ENNReal.ofReal_toReal hne_lam,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      calc eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
              fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν
          ≤ eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν +
              eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := htri
        _ ≤ ENNReal.ofReal ((B / C) ^ (1 / q) * ‖S.toContinuousLinearMap‖) *
              eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν +
              1 * eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
            rw [one_mul]; exact add_le_add he2 le_rfl
        _ = ENNReal.ofReal M₂ *
              eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
            rw [← add_mul, add_comm, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by positivity)]
        _ ≤ ENNReal.ofReal M *
              eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
            gcongr
    rcases le_total (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
        (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  · rintro ⟨M, hM1, hpert⟩
    have h1M_pos : 0 < 1 + M := by linarith
    let A' : ℝ := A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) / (1 + M) ^ q
    let B' : ℝ := B * (1 + M) ^ q * ‖S.toContinuousLinearMap‖ ^ q
    have hA'_pos : 0 < A' := by
      have hpow : 0 < ‖S.symm.toContinuousLinearMap‖ ^ (-q) := Real.rpow_pos_of_pos hSinv_pos _
      positivity
    have hA'_le_B' : A' ≤ B' := by
      have hinv_le : ‖S.symm.toContinuousLinearMap‖⁻¹ ≤ ‖S.toContinuousLinearMap‖ := by
        rw [← one_div, div_le_iff₀ hSinv_pos]
        simpa [mul_comm] using hS_prod
      have hpow_le : ‖S.symm.toContinuousLinearMap‖ ^ (-q) ≤ ‖S.toContinuousLinearMap‖ ^ q := by
        rw [Real.rpow_neg hSinv_pos.le, ← Real.inv_rpow hSinv_pos.le]
        exact Real.rpow_le_rpow (by positivity) hinv_le hq0.le
      have h1M_ge : 1 ≤ (1 + M) ^ q := Real.one_le_rpow (by linarith) hq0.le
      have hdiv_le : A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) / (1 + M) ^ q ≤
          A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) :=
        div_le_self (by positivity) h1M_ge
      have hmul_le : A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) ≤
          B * (1 + M) ^ q * ‖S.toContinuousLinearMap‖ ^ q := by
        calc A * ‖S.symm.toContinuousLinearMap‖ ^ (-q)
            ≤ B * ‖S.toContinuousLinearMap‖ ^ q := mul_le_mul hAB hpow_le (by positivity) hB.le
          _ = B * 1 * ‖S.toContinuousLinearMap‖ ^ q := by rw [mul_one]
          _ ≤ B * (1 + M) ^ q * ‖S.toContinuousLinearMap‖ ^ q := by gcongr
      exact hdiv_le.trans hmul_le
    refine isPQFrameMeasure_iff.2 ⟨A', B', isPQFrameMeasureWith_iff.2
      ⟨hp, hq, hA'_pos, hA'_le_B', fun f₀ hf₀ ↦ ?_⟩⟩
    let f : Lp ℂ (ENNReal.ofReal p) lam := hf₀.toLp f₀
    have hft_lam_eq : fourierTransform lam (⇑f) = fourierTransform lam f₀ :=
      funext fun γ ↦ fourierTransform_congr_ae hf₀.coeFn_toLp γ
    have haesm_lam : AEStronglyMeasurable (fourierTransform lam f₀) ν :=
      aestronglyMeasurable_fourierTransform_finite ν hp hf₀
    have haesm_lam_f : AEStronglyMeasurable (fourierTransform lam (⇑f)) ν :=
      hft_lam_eq ▸ haesm_lam
    have hμ_spec := hμSpec (⇑(S f)) (Lp.memLp (S f))
    have hne_μ : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≠ ⊤ :=
      hμ_spec.1.eLpNorm_ne_top
    have h_lam_le : eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (1 + M) * eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
      have heq : fourierTransform lam (⇑f) =
          -(fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ) +
            fourierTransform μ (⇑(S f)) := by
        ext γ; simp [Pi.add_apply]
      have haesm_diff : AEStronglyMeasurable (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
          fourierTransform lam (⇑f) γ) ν :=
        hμ_spec.1.aestronglyMeasurable.sub haesm_lam_f
      have hneg : eLpNorm (-(fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ)) (ENNReal.ofReal q) ν =
          eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν :=
        eLpNorm_congr_norm_ae haesm_diff.neg haesm_diff (.of_forall fun _ ↦ norm_neg _)
      have htri : eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ≤
          eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
            (ENNReal.ofReal q) ν +
          eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
        rw [← hft_lam_eq]
        nth_rw 1 [heq]
        exact (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq.le)).trans_eq (by rw [hneg])
      calc eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν
          ≤ eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
              (ENNReal.ofReal q) ν +
            eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := htri
        _ ≤ ENNReal.ofReal M *
              min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
                (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) +
            eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν :=
            add_le_add (hpert f) le_rfl
        _ ≤ ENNReal.ofReal M * eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν +
              1 * eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
            rw [one_mul]
            gcongr
            exact min_le_left _ _
        _ = ENNReal.ofReal (1 + M) *
              eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
            rw [← add_mul, add_comm, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by linarith)]
    have hhat_mem : MemLp (fourierTransform lam f₀) (ENNReal.ofReal q) ν :=
      memLp_iff.2 (h_lam_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hne_μ.lt_top))
    have h_μ_le : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (1 + M) * eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν := by
      have heq : fourierTransform μ (⇑(S f)) =
          (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ) +
            fourierTransform lam (⇑f) := by
        ext γ; simp [Pi.add_apply]
      calc eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν
          ≤ eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
              (ENNReal.ofReal q) ν +
            eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
            nth_rw 1 [heq]; exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq.le)
        _ ≤ ENNReal.ofReal M *
              min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
                (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) +
            eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν :=
            add_le_add (hpert f) le_rfl
        _ ≤ ENNReal.ofReal M * eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν +
              1 * eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
            rw [one_mul]
            gcongr
            exact min_le_right _ _
        _ = ENNReal.ofReal (1 + M) * eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν := by
            rw [hft_lam_eq, ← add_mul, add_comm, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by linarith)]
    have hS_upp : eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal ‖S.toContinuousLinearMap‖ * eLpNorm f₀ (ENNReal.ofReal p) lam := by
      have h1 : ‖S f‖ ≤ ‖S.toContinuousLinearMap‖ * ‖f‖ := S.toContinuousLinearMap.le_opNorm f
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (S f)),
        ← ENNReal.ofReal_toReal hf₀.eLpNorm_ne_top, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rwa [Lp.norm_def (S f), Lp.norm_def f, eLpNorm_congr_ae hf₀.coeFn_toLp] at h1
    have hS_low : eLpNorm f₀ (ENNReal.ofReal p) lam ≤
        ENNReal.ofReal ‖S.symm.toContinuousLinearMap‖ * eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ := by
      have h1 : ‖f‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := by
        have hss : S.symm (S f) = f := S.symm_apply_apply f
        calc ‖f‖ = ‖S.symm (S f)‖ := by rw [hss]
          _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := S.symm.toContinuousLinearMap.le_opNorm _
      rw [← ENNReal.ofReal_toReal hf₀.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (S f)), ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rwa [Lp.norm_def (S f), Lp.norm_def f, eLpNorm_congr_ae hf₀.coeFn_toLp] at h1
    refine ⟨hhat_mem, ?_, ?_⟩
    · have h1 := ENNReal.rpow_le_rpow h_μ_le hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_pos h1M_pos] at h1
      have h2 := hμ_spec.2.1.trans h1
      have h3 : eLpNorm f₀ (ENNReal.ofReal p) lam ^ q ≤
          ENNReal.ofReal (‖S.symm.toContinuousLinearMap‖ ^ q) *
            eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q := by
        have hr := ENNReal.rpow_le_rpow hS_low hq0.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ENNReal.ofReal_rpow_of_pos hSinv_pos] at hr
      have h_eqA : ENNReal.ofReal A' * ENNReal.ofReal (1 + M) ^ q *
          (ENNReal.ofReal (‖S.symm.toContinuousLinearMap‖ ^ q)) = ENNReal.ofReal A := by
        dsimp [A']
        rw [ENNReal.ofReal_rpow_of_pos h1M_pos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hSinv_pos.le]
        congr 1
        have h1Mq : (1 + M) ^ q ≠ 0 := (Real.rpow_pos_of_pos h1M_pos q).ne'
        have hSq : ‖S.symm.toContinuousLinearMap‖ ^ q ≠ 0 := (Real.rpow_pos_of_pos hSinv_pos q).ne'
        field_simp [h1Mq, hSq]
      have h_mul : ENNReal.ofReal A' * eLpNorm f₀ (ENNReal.ofReal p) lam ^ q *
          (ENNReal.ofReal (1 + M) ^ q) ≤
          eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q *
            (ENNReal.ofReal (1 + M) ^ q) := by
        calc ENNReal.ofReal A' * eLpNorm f₀ (ENNReal.ofReal p) lam ^ q *
                (ENNReal.ofReal (1 + M) ^ q)
            ≤ ENNReal.ofReal A' * (ENNReal.ofReal (‖S.symm.toContinuousLinearMap‖ ^ q) *
                eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q) *
                (ENNReal.ofReal (1 + M) ^ q) := by gcongr
          _ = (ENNReal.ofReal A' * ENNReal.ofReal (1 + M) ^ q *
                ENNReal.ofReal (‖S.symm.toContinuousLinearMap‖ ^ q)) *
                eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q := by ring
          _ = ENNReal.ofReal A * eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q := by rw [h_eqA]
          _ ≤ eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ^ q := hμ_spec.2.1
          _ ≤ ENNReal.ofReal ((1 + M) ^ q) *
                eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q := h1
          _ = eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q *
                (ENNReal.ofReal (1 + M) ^ q) := by
              rw [ENNReal.ofReal_rpow_of_pos h1M_pos, mul_comm]
      exact (ENNReal.mul_le_mul_iff_left
        ((ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h1M_pos) ENNReal.ofReal_ne_top).ne')
        (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne).1 h_mul
    · have h1 := ENNReal.rpow_le_rpow h_lam_le hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_pos h1M_pos] at h1
      have h2 : eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q ≤
          ENNReal.ofReal ((1 + M) ^ q) * (ENNReal.ofReal B *
            eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q) := by
        calc eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q
            ≤ ENNReal.ofReal ((1 + M) ^ q) *
                eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ^ q := h1
          _ ≤ ENNReal.ofReal ((1 + M) ^ q) * (ENNReal.ofReal B *
                eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q) := by
              gcongr; exact hμ_spec.2.2
      have h3 : eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q ≤
          ENNReal.ofReal (‖S.toContinuousLinearMap‖ ^ q) *
            eLpNorm f₀ (ENNReal.ofReal p) lam ^ q := by
        have hr := ENNReal.rpow_le_rpow hS_upp hq0.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_pos hS_pos] at hr
      calc eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν ^ q
          ≤ ENNReal.ofReal ((1 + M) ^ q) * (ENNReal.ofReal B *
              eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ ^ q) := h2
        _ ≤ ENNReal.ofReal ((1 + M) ^ q) * (ENNReal.ofReal B *
              (ENNReal.ofReal (‖S.toContinuousLinearMap‖ ^ q) *
                eLpNorm f₀ (ENNReal.ofReal p) lam ^ q)) := by gcongr
        _ = ENNReal.ofReal B' * eLpNorm f₀ (ENNReal.ofReal p) lam ^ q := by
            dsimp [B']
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring

/-- Real-norm form of Theorem 4.9 (`thm4.9`) under explicit `MemLp` integrability of
`fourierTransform lam`. -/
theorem thm4_9_with_memLp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] {ν : Measure (PontryaginDual (Multiplicative G))}
    (hFrame : IsPQFrameMeasure p q μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    (hmem : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      MemLp (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) :
    IsPQFrameMeasure p q lam ν ↔
      ∃ M : ℝ, 1 < M ∧
        ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
          (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ≤
            M * min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
              (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal := by
  rw [thm4_9 hFrame S]
  obtain ⟨_, _, hμF⟩ := isPQFrameMeasure_iff.1 hFrame
  rcases isPQFrameMeasureWith_iff.1 hμF with ⟨hp, hq, _, _, hμSpec⟩
  constructor
  · rintro ⟨M, hM1, hpert⟩
    refine ⟨M, hM1, fun f ↦ ?_⟩
    have hne_μ : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≠ ⊤ :=
      (hμSpec _ (Lp.memLp (S f))).1.eLpNorm_ne_top
    have hne_lam : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≠ ⊤ :=
      (hmem f).eLpNorm_ne_top
    have hne_min :
        min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) ≠ ⊤ := by
      rcases le_total (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_min) (hpert f)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
    have hmin_eq :
        (min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν)).toReal =
          min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
            (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal := by
      rcases le_total (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) with hle | hle
      · rw [min_eq_left hle, min_eq_left (ENNReal.toReal_mono hne_lam hle)]
      · rw [min_eq_right hle, min_eq_right (ENNReal.toReal_mono hne_μ hle)]
    rwa [hmin_eq] at hto
  · rintro ⟨M, hM1, hpert⟩
    refine ⟨M, hM1, fun f ↦ ?_⟩
    have hμ_mem := (hμSpec _ (Lp.memLp (S f))).1
    have hlam_mem := hmem f
    have haesm_lam := hlam_mem.aestronglyMeasurable
    have hne_diff : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≠ ⊤ :=
      ((eLpNorm_sub_le_eLpNorm_add (ENNReal.one_le_ofReal.2 hq.le) haesm_lam).trans_lt
        (ENNReal.add_lt_top.2 ⟨hμ_mem.eLpNorm_lt_top, hlam_mem.eLpNorm_lt_top⟩)).ne
    have hne_μ : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≠ ⊤ :=
      hμ_mem.eLpNorm_ne_top
    have hne_lam : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≠ ⊤ :=
      hlam_mem.eLpNorm_ne_top
    have hof := ENNReal.ofReal_le_ofReal (hpert f)
    rw [ENNReal.ofReal_toReal hne_diff, ENNReal.ofReal_mul (by linarith)] at hof
    have hmin_eq : ENNReal.ofReal (min
        (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
        (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal) =
        min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) := by
      rcases le_total (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν)
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν) with hle | hle
      · rw [min_eq_left hle, min_eq_left (ENNReal.toReal_mono hne_lam hle),
          ENNReal.ofReal_toReal hne_μ]
      · rw [min_eq_right hle, min_eq_right (ENNReal.toReal_mono hne_μ hle),
          ENNReal.ofReal_toReal hne_lam]
    rwa [hmin_eq] at hof

/-- Finite-`ν` real-norm form of Theorem 4.9 (`thm4.9`). -/
theorem thm4_9_of_isFiniteMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] {ν : Measure (PontryaginDual (Multiplicative G))} [IsFiniteMeasure ν]
    (hFrame : IsPQFrameMeasure p q μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ) :
    IsPQFrameMeasure p q lam ν ↔
      ∃ M : ℝ, 1 < M ∧
        ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
          (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ≤
            M * min (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
              (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal :=
  by
    obtain ⟨_, _, hF⟩ := isPQFrameMeasure_iff.1 hFrame
    exact thm4_9_with_memLp hFrame S
      (fun f ↦ memLp_fourierTransform_finite (isPQFrameMeasureWith_iff.1 hF).1 (Lp.memLp f))

end Theorem49

/-! ### Joint non-vacuity witnesses on `G = ℝ` and `G = AddCircle (1 : ℝ)` -/

section NonVacuity

/-- Joint non-vacuity witness on `G = ℝ`: exhibits non-singleton finite Borel measures `μ` on `ℝ`
and `ν` on `ℝ̂`, nontrivial perturbations `ρ = (9 / 4) • ν ≠ ν` and `lam = (9 / 4) • μ ≠ μ`,
and explicit isometric operators `S_ρ` and `S_lam` jointly satisfying all hypotheses of
`thm4_6_repaired_of_isFiniteMeasure`, `thm4_7_repaired_of_isFiniteMeasure`,
`cor4_8_of_isFiniteMeasure`, and `thm4_9` (yielding non-trivial frame measures on `G = ℝ`). -/
theorem standing_hypotheses_nonvacuous :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) := borel _
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let μ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (2 * Real.pi)
    let ω₁ : PontryaginDual (Multiplicative ℝ) := PontryaginDual.realExpChar 1
    let ω₂ : PontryaginDual (Multiplicative ℝ) := PontryaginDual.realExpChar (1 / 2)
    let ν : Measure (PontryaginDual (Multiplicative ℝ)) := Measure.dirac ω₁ + Measure.dirac ω₂
    let ρ : Measure (PontryaginDual (Multiplicative ℝ)) := ENNReal.ofReal (9 / 4) • ν
    let lam : Measure ℝ := ENNReal.ofReal (9 / 4) • μ
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure ρ ∧ IsFiniteMeasure lam ∧
      ρ ≠ ν ∧ lam ≠ μ ∧ IsFrameMeasureWith 2 2 μ ν ∧
      (∃ S_ρ : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν,
        IsFrameMeasureWith
          (2 * ‖S_ρ.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
            (1 - (1 / 2 + 0 + 0 / (Real.sqrt 2 * ‖S_ρ.symm.toContinuousLinearMap‖⁻¹)) /
              (1 + 0)) ^ 2)
          (2 * ‖S_ρ.toContinuousLinearMap‖ ^ 2 *
            (1 + (1 / 2 + 0 + 0 / (Real.sqrt 2 * ‖S_ρ.toContinuousLinearMap‖)) /
              (1 - 0)) ^ 2)
          μ ρ) ∧
      (∃ S_lam : Lp ℂ (ENNReal.ofReal 2) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal 2) μ,
        IsPQFrameMeasureWith 2 2
          (2 * ‖S_lam.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
            (1 - (1 / 2 + 0 + 0 / ((2 : ℝ) ^ (1 / (2 : ℝ)) *
              ‖S_lam.symm.toContinuousLinearMap‖⁻¹)) / (1 + 0)) ^ (2 : ℝ))
          (2 * ‖S_lam.toContinuousLinearMap‖ ^ (2 : ℝ) *
            (1 + (1 / 2 + 0 + 0 / ((2 : ℝ) ^ (1 / (2 : ℝ)) *
              ‖S_lam.toContinuousLinearMap‖)) / (1 - 0)) ^ (2 : ℝ))
          lam ν ∧
        IsPQFrameMeasureWith 2 2
          (2 * ‖S_lam.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
            ((1 - Real.sqrt (max (1 / 4) (max 0 0))) /
              (1 + Real.sqrt (max (1 / 4) (max 0 0)))) ^ (2 : ℝ))
          (2 * ‖S_lam.toContinuousLinearMap‖ ^ (2 : ℝ) *
            ((1 + Real.sqrt (max (1 / 4) (max 0 0))) /
              (1 - Real.sqrt (max (1 / 4) (max 0 0)))) ^ (2 : ℝ))
          lam ν ∧
        IsPQFrameMeasure 2 2 lam ν) := by
  intro mDual hfact μ ω₁ ω₂ ν ρ lam
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hν_fin : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)⟩
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    simp only [lam, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩
  have hμ_ne0 : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by rw [h0]; rfl
    simp [μ] at hu
  have hρ_ne_ν : ρ ≠ ν := by
    intro heq
    have hu := congrArg (fun m : Measure (PontryaginDual (Multiplicative ℝ)) ↦ m Set.univ) heq
    have hνu : ν Set.univ = 2 := by simp [ν]; norm_num
    have hρu : ρ Set.univ = ENNReal.ofReal (9 / 4) * 2 := by
      simp [ρ, smul_apply, smul_eq_mul, hνu]
    rw [hρu, hνu, show ENNReal.ofReal (9 / 4) * 2 = ENNReal.ofReal (9 / 2) by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at hu
    have hr := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hr
    norm_num at hr
  have hlam_ne_μ : lam ≠ μ := by
    intro heq
    have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) heq
    have hμu : μ Set.univ = 2 := by simp [μ]; norm_num
    have hlamu : lam Set.univ = ENNReal.ofReal (9 / 4) * 2 := by
      simp [lam, smul_apply, smul_eq_mul, hμu]
    rw [hlamu, hμu, show ENNReal.ofReal (9 / 4) * 2 = ENNReal.ofReal (9 / 2) by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at hu
    have hr := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hr
    norm_num at hr
  have hchar1_0 : charPairing (0 : ℝ) ω₁ = 1 := charPairing_zero ω₁
  have hchar2_0 : charPairing (0 : ℝ) ω₂ = 1 := charPairing_zero ω₂
  have hchar1_2pi : charPairing (2 * Real.pi) ω₁ = 1 := by
    simp [ω₁, PontryaginDual.realExpChar_apply]
  have hchar2_2pi : charPairing (2 * Real.pi) ω₂ = -1 := by
    simp only [charPairing_def, ω₂, PontryaginDual.realExpChar_apply, toAdd_ofAdd, Circle.coe_exp]
    rw [show (↑((1 / 2 : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hft_val : ∀ (g : ℝ → ℂ) (γ : PontryaginDual (Multiplicative ℝ)), fourierTransform μ g γ =
      g 0 * star (charPairing 0 γ) + g (2 * Real.pi) * star (charPairing (2 * Real.pi) γ) :=
    fun g γ ↦ by
      rw [fourierTransform_def, integral_add_measure (integrable_dirac eNorm_lt_top)
        (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
  have hFrame : IsFrameMeasureWith 2 2 μ ν := by
    have haesm : ∀ f : ℝ → ℂ, MemLp f (ENNReal.ofReal 2) μ →
        AEStronglyMeasurable (fourierTransform μ f) ν := fun f hf ↦ by
      have hint : Integrable f μ := integrable_of_memLp_of_one_lt one_lt_two hf
      exact (continuous_fourierTransform hint).measurable.aestronglyMeasurable
    rw [isFrameMeasureWith_iff,
      isPQFrameMeasureWith_iff_lintegral one_lt_two one_lt_two (by norm_num) le_rfl haesm]
    intro f _
    have hft1 : fourierTransform μ f ω₁ = f 0 + f (2 * Real.pi) := by
      rw [hft_val, hchar1_0, hchar1_2pi]; simp
    have hft2 : fourierTransform μ f ω₂ = f 0 - f (2 * Real.pi) := by
      rw [hft_val, hchar2_0, hchar2_2pi]; simp [sub_eq_add_neg]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hlhs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 2) =
        ENNReal.ofReal (‖f 0‖ ^ 2 + ‖f (2 * Real.pi)‖ ^ 2) := by
      rw [div_self two_ne_zero, ENNReal.rpow_one, lintegral_add_measure, lintegral_dirac,
        lintegral_dirac, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    have hnu : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂ν =
        ENNReal.ofReal (‖f 0 + f (2 * Real.pi)‖ ^ 2 + ‖f 0 - f (2 * Real.pi)‖ ^ 2) := by
      rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac, hft1, hft2,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
    have hpar : ‖f 0 + f (2 * Real.pi)‖ ^ 2 + ‖f 0 - f (2 * Real.pi)‖ ^ 2 =
        2 * (‖f 0‖ ^ 2 + ‖f (2 * Real.pi)‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℂ (f 0) (f (2 * Real.pi))
      linarith [sq ‖f 0 + f (2 * Real.pi)‖, sq ‖f 0 - f (2 * Real.pi)‖,
        sq ‖f 0‖, sq ‖f (2 * Real.pi)‖]
    rw [hlhs, hnu, hpar, ENNReal.ofReal_mul (by norm_num)]
    exact ⟨le_rfl, le_rfl⟩
  let S_ρ : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν := scaleLpEquiv ν rfl
  let S_lam : Lp ℂ (ENNReal.ofReal 2) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal 2) μ :=
    scaleLpEquiv μ (by norm_num : ENNReal.ofReal 2 = 2)
  have hSρ_pert : ∀ φ : Lp ℂ 2 ρ,
      (eLpNorm (fun x ↦ inverseFourierTransform ν (⇑(S_ρ φ)) x -
        inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal ≤
        (1 / 2 : ℝ) * (eLpNorm (inverseFourierTransform ν (⇑(S_ρ φ))) 2 μ).toReal +
          0 * (eLpNorm (inverseFourierTransform ρ (⇑φ)) 2 μ).toReal + 0 * ‖φ‖ := fun φ ↦ by
    have hSρ_ae : ⇑(S_ρ φ) =ᵐ[ν] fun γ ↦ (3 / 2 : ℂ) * (⇑φ) γ := scaleLpEquiv_coeFn ν rfl φ
    have hinv_S : inverseFourierTransform ν (⇑(S_ρ φ)) =
        fun x ↦ (3 / 2 : ℂ) * inverseFourierTransform ν (⇑φ) x := funext fun x ↦ by
      rw [inverseFourierTransform_congr_ae hSρ_ae x, inverseFourierTransform_smul]
    have hinv_ρ : inverseFourierTransform ρ (⇑φ) =
        fun x ↦ (9 / 4 : ℂ) * inverseFourierTransform ν (⇑φ) x := funext fun x ↦ by
      rw [inverseFourierTransform_def, inverseFourierTransform_def]
      dsimp only [ρ]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), Complex.real_smul]
      norm_num
    have hdiff_eq : (fun x ↦ inverseFourierTransform ν (⇑(S_ρ φ)) x -
          inverseFourierTransform ρ (⇑φ) x) =
        (-1 / 2 : ℂ) • inverseFourierTransform ν (⇑(S_ρ φ)) := by
      ext x; rw [hinv_S, hinv_ρ, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff_eq, eLpNorm_const_smul, ENNReal.toReal_mul]
    have h12 : (‖(-1 / 2 : ℂ)‖ₑ).toReal = (1 / 2 : ℝ) := by
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_div, norm_neg, norm_one,
        Complex.norm_ofNat]
    rw [h12]
    linarith
  have hSρ_small :
      max ((1 / 2 : ℝ) + 0 / (Real.sqrt 2 * ‖S_ρ.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 := by
    rw [zero_div, add_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h46 := thm4_6_repaired_of_isFiniteMeasure hμ_ne0 hFrame S_ρ (by norm_num) le_rfl le_rfl
    hSρ_small hSρ_pert
  have hSlam_pert : ∀ f : Lp ℂ (ENNReal.ofReal 2) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S_lam f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal 2) ν).toReal ≤
        (1 / 2 : ℝ) * (eLpNorm (fourierTransform μ (⇑(S_lam f))) (ENNReal.ofReal 2) ν).toReal +
        0 * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 2) ν).toReal + 0 * ‖f‖ :=
    fun f ↦ by
      have hSlam_ae : ⇑(S_lam f) =ᵐ[μ] fun x ↦ (3 / 2 : ℂ) * (⇑f) x :=
        scaleLpEquiv_coeFn μ _ f
      have hft_S : fourierTransform μ (⇑(S_lam f)) =
          fun γ ↦ (3 / 2 : ℂ) * fourierTransform μ (⇑f) γ := funext fun γ ↦ by
        rw [fourierTransform_congr_ae hSlam_ae γ, fourierTransform_smul]
      have hft_lam : fourierTransform lam (⇑f) =
          fun γ ↦ (9 / 4 : ℂ) * fourierTransform μ (⇑f) γ := funext fun γ ↦ by
        rw [fourierTransform_def, fourierTransform_def]
        dsimp only [lam]
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), Complex.real_smul]
        norm_num
      have hdiff_eq : (fun γ ↦ fourierTransform μ (⇑(S_lam f)) γ -
            fourierTransform lam (⇑f) γ) =
          (-1 / 2 : ℂ) • fourierTransform μ (⇑(S_lam f)) := by
        ext γ; rw [hft_S, hft_lam, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiff_eq, eLpNorm_const_smul, ENNReal.toReal_mul]
      have h12 : (‖(-1 / 2 : ℂ)‖ₑ).toReal = (1 / 2 : ℝ) := by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_div, norm_neg, norm_one,
          Complex.norm_ofNat]
      rw [h12]
      linarith
  have hSlam_small :
      max ((1 / 2 : ℝ) + 0 / ((2 : ℝ) ^ (1 / (2 : ℝ)) *
        ‖S_lam.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 := by
    rw [zero_div, add_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h47 := thm4_7_repaired_of_isFiniteMeasure hμ_ne0 (isFrameMeasureWith_iff.1 hFrame) S_lam
    (by norm_num) le_rfl le_rfl hSlam_small hSlam_pert
  have hSlam_quad : ∀ f : Lp ℂ (ENNReal.ofReal 2) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S_lam f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal 2) ν).toReal ^ 2 ≤
        (1 / 4 : ℝ) * (eLpNorm (fourierTransform μ (⇑(S_lam f))) (ENNReal.ofReal 2) ν).toReal ^ 2 +
        2 * (0 : ℝ) * (eLpNorm (fourierTransform μ (⇑(S_lam f))) (ENNReal.ofReal 2) ν).toReal *
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 2) ν).toReal +
        (0 : ℝ) * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 2) ν).toReal ^ 2 :=
    fun f ↦ by
      have hlin := hSlam_pert f
      rw [zero_mul, zero_mul, add_zero, add_zero] at hlin
      have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hlin 2
      have hlin_sq : ((1 / 2 : ℝ) * (eLpNorm (fourierTransform μ (⇑(S_lam f)))
            (ENNReal.ofReal 2) ν).toReal) ^ 2 =
          (1 / 4 : ℝ) * (eLpNorm (fourierTransform μ (⇑(S_lam f)))
            (ENNReal.ofReal 2) ν).toReal ^ 2 := by ring
      linarith
  have h48 := cor4_8_of_isFiniteMeasure hμ_ne0 (isFrameMeasureWith_iff.1 hFrame) S_lam
    (by norm_num) hSlam_quad
  have h49 : IsPQFrameMeasure 2 2 lam ν := isPQFrameMeasure_iff.2 ⟨_, _, h47⟩
  exact ⟨hμ_fin, hμ_ne0, hν_fin, hρ_fin, hlam_fin, hρ_ne_ν, hlam_ne_μ, hFrame,
    ⟨S_ρ, h46⟩, ⟨S_lam, h47, h48, h49⟩⟩

/-- Infinite-dimensional, non-finite `σ`-finite non-vacuity witness for `thm4_6_repaired`:
on `G = AddCircle (1 : ℝ)` with Haar measure `μ`, dual counting measure `ν`, and scaled dual
counting measure `ρ = (9 / 4) • ν`, `L^2(μ)` is infinite-dimensional, `ν` and `ρ` are `σ`-finite
yet non-finite, `ν` is a `(1, 1)`-frame measure for `μ`, and `thm4_6_repaired` yields a
non-trivial perturbed frame measure `ρ ≠ ν`. -/
theorem thm4_6_infinite_dim_nonvacuous :
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := borel _
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let ν : Measure (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := Measure.count
    let ρ : Measure (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) :=
      ENNReal.ofReal (9 / 4) • ν
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) ∧
      SigmaFinite ν ∧ ¬ IsFiniteMeasure ν ∧ SigmaFinite ρ ∧ ¬ IsFiniteMeasure ρ ∧
      ρ ≠ ν ∧ IsFrameMeasureWith 1 1 μ ν ∧
      (∃ S_ρ : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν,
        IsFrameMeasureWith
          (1 * ‖S_ρ.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
            (1 - (1 / 2 + 0 + 0 / (Real.sqrt 1 * ‖S_ρ.symm.toContinuousLinearMap‖⁻¹)) /
              (1 + 0)) ^ 2)
          (1 * ‖S_ρ.toContinuousLinearMap‖ ^ 2 *
            (1 + (1 / 2 + 0 + 0 / (Real.sqrt 1 * ‖S_ρ.toContinuousLinearMap‖)) /
              (1 - 0)) ^ 2)
          μ ρ) := by
  intro mDual hfact μ ν ρ
  have _ : BorelSpace (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) := ⟨rfl⟩
  let e : ℤ ≃ PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
    Multiplicative.ofAdd.trans (TauCeti.fourierPontryaginDualEquiv (T := (1 : ℝ))).toEquiv
  have _ : Countable (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) :=
    Function.Injective.countable e.symm.injective
  have _ : Infinite (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) :=
    Infinite.of_injective e e.injective
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_ne0 : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by rw [h0]; rfl
    simp [μ] at hu
  have h_not_fd : ¬ FiniteDimensional ℂ (Lp ℂ 2 μ) := fun _ ↦
    have _ : Finite ℤ := orthonormal_fourier (T := (1 : ℝ)).linearIndependent.finite
    _root_.not_finite ℤ
  have hν_sf : SigmaFinite ν := inferInstance
  have hν_nfin : ¬ IsFiniteMeasure ν := by
    intro hfin
    exact (measure_lt_top ν univ).ne (by simp [ν, Measure.count_univ])
  have hρ_sf : SigmaFinite ρ :=
    ⟨⟨⟨spanningSets ν, fun _ ↦ mem_univ _, fun n ↦ by
      simp only [ρ, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top ν n),
      iUnion_spanningSets ν⟩⟩⟩
  have hρ_nfin : ¬ IsFiniteMeasure ρ := by
    intro hfin
    have hc_ne0 : ENNReal.ofReal (9 / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have htop : ρ univ = ⊤ := by
      simp [ρ, ν, smul_apply, smul_eq_mul, Measure.count_univ, ENNReal.mul_top hc_ne0]
    exact (measure_lt_top ρ univ).ne htop
  have hρ_ne_ν : ρ ≠ ν := by
    intro heq
    have h0 := congrArg
      (fun m : Measure (PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))) ↦ m {e 0}) heq
    have hν0 : ν {e 0} = 1 := by simp [ν]
    have hρ0 : ρ {e 0} = ENNReal.ofReal (9 / 4) := by
      simp [ρ, smul_apply, smul_eq_mul, hν0]
    rw [hρ0, hν0, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num] at h0
    have hr := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hr
    norm_num at hr
  have hchar : ∀ (x : AddCircle (1 : ℝ)) (n : ℤ), charPairing x (e n) = fourier n x := fun x n ↦ by
    simp [e, TauCeti.fourierPontryaginDualEquiv_apply, TauCeti.coe_fourierPontryaginDual]
  have haesm : ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f (ENNReal.ofReal 2) μ →
      AEStronglyMeasurable (fourierTransform μ f) ν := fun f _ ↦
    (measurable_of_countable (fourierTransform μ f)).aestronglyMeasurable
  have hFrame : IsFrameMeasureWith 1 1 μ ν := by
    rw [isFrameMeasureWith_iff,
      isPQFrameMeasureWith_iff_lintegral one_lt_two one_lt_two zero_lt_one le_rfl haesm]
    intro f hf
    have hf2 : MemLp f 2 μ := (by norm_num : ENNReal.ofReal 2 = 2) ▸ hf
    let u : Lp ℂ 2 μ := hf2.toLp f
    have hcoeff : ∀ n : ℤ, fourierTransform μ f (e n) = fourierCoeff (⇑u) n := fun n ↦ by
      rw [fourierTransform_congr_ae hf2.coeFn_toLp.symm (e n), fourierTransform_def, fourierCoeff]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hchar x n, fourier_neg, smul_eq_mul, mul_comm, RCLike.star_def]
    have hlhs : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂ν =
        ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (⇑u) n‖ ^ 2) := by
      rw [lintegral_count, ← e.tsum_eq]
      simp_rw [hcoeff, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (hasSum_sq_fourierCoeff (T := (1 : ℝ)) u).summable).symm
    have hrhs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ) / 2) =
        ENNReal.ofReal (∑' n : ℤ, ‖fourierCoeff (⇑u) n‖ ^ 2) := by
      rw [div_self two_ne_zero, ENNReal.rpow_one, tsum_sq_fourierCoeff (T := (1 : ℝ)) u]
      have hint_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := by
        simpa [RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow] using
          (L2.integrable_inner (𝕜 := ℂ) u u).re
      have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ :=
        lintegral_congr_ae <| hf2.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [← hx, ← ofReal_norm, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
    rw [hlhs, hrhs, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
  let S_ρ : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν := scaleLpEquiv ν rfl
  have hSρ_pert : ∀ φ : Lp ℂ 2 ρ, Integrable (⇑φ) ρ →
      (eLpNorm (fun x ↦
          synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ) x -
            inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal ≤
        (1 / 2 : ℝ) * ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ)‖ +
          0 * (eLpNorm (inverseFourierTransform ρ (⇑φ)) 2 μ).toReal + 0 * ‖φ‖ := by
    intro φ hφ_int
    have hc_ne0 : ENNReal.ofReal (9 / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hφ_int_ν : Integrable (⇑φ) ν :=
      (integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top).mp hφ_int
    have hSρ_ae : ⇑(S_ρ φ) =ᵐ[ν] fun γ ↦ (3 / 2 : ℂ) * (⇑φ) γ := scaleLpEquiv_coeFn ν rfl φ
    have hSρ_int : Integrable (⇑(S_ρ φ)) ν :=
      (hφ_int_ν.const_mul (3 / 2 : ℂ)).congr hSρ_ae.symm
    have hsyn_ae :
        ⇑(synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ)) =ᵐ[μ]
          inverseFourierTransform ν (⇑(S_ρ φ)) :=
      synthesisOpL2_coeFn_count_addCircle (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ)
        hSρ_int
    have hinv_S : inverseFourierTransform ν (⇑(S_ρ φ)) =
        fun x ↦ (3 / 2 : ℂ) * inverseFourierTransform ν (⇑φ) x := funext fun x ↦ by
      rw [inverseFourierTransform_congr_ae hSρ_ae x, inverseFourierTransform_smul]
    have hinv_ρ : inverseFourierTransform ρ (⇑φ) =
        fun x ↦ (9 / 4 : ℂ) * inverseFourierTransform ν (⇑φ) x := funext fun x ↦ by
      rw [inverseFourierTransform_def, inverseFourierTransform_def]
      dsimp only [ρ]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), Complex.real_smul]
      norm_num
    have hdiff_ae : (fun x ↦
          synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ) x -
            inverseFourierTransform ρ (⇑φ) x) =ᵐ[μ]
        ((-1 / 2 : ℂ) • inverseFourierTransform ν (⇑(S_ρ φ))) := by
      filter_upwards [hsyn_ae] with x hx
      rw [hx, hinv_S, hinv_ρ, Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm_syn : ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S_ρ φ)‖ =
        (eLpNorm (inverseFourierTransform ν (⇑(S_ρ φ))) 2 μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hsyn_ae)
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_const_smul, ENNReal.toReal_mul, ← hnorm_syn]
    have h12 : (‖(-1 / 2 : ℂ)‖ₑ).toReal = (1 / 2 : ℝ) := by
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_div, norm_neg, norm_one,
        Complex.norm_ofNat]
    rw [h12]
    linarith
  have hSρ_small :
      max ((1 / 2 : ℝ) + 0 / (Real.sqrt 1 * ‖S_ρ.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 := by
    rw [zero_div, add_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h46 := thm4_6_repaired hμ_ne0 hFrame S_ρ (by norm_num) le_rfl le_rfl hSρ_small hSρ_pert
  exact ⟨hμ_fin, hμ_ne0, h_not_fd, hν_sf, hν_nfin, hρ_sf, hρ_nfin, hρ_ne_ν, hFrame, ⟨S_ρ, h46⟩⟩

end NonVacuity

end Papers.arxiv_2103_14993
