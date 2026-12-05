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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp
public import Papers.arxiv_2103_14993.Uniformity

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# `(p, q)`-Frame Measure Perturbation Stability (`thm4.7`, `cor4.8`)

This module formalizes the `(p, q)`-perturbation stability theorems from Section 4 of
`arXiv:2103.14993` under standard Lean axioms:

* Counterexample (`thm4_7_counterexample`) on `G = ZMod 4`, `(p, q) = (2, 3)` refuting the
  printed `√A` smallness condition in Theorem 4.7 (`thm4.7`) and producing a negative lower bound.
* Repaired Theorem 4.7 (`thm4_7_repaired` and `thm4_7_repaired_of_isFiniteMeasure`) with the
  sharp `A^(1 / q)` smallness condition and `μ ≠ 0`.
* Corollary 4.8 (`cor4_8` and `cor4_8_of_isFiniteMeasure`) for quadratic perturbations.

## Source correspondence

* `thm4.7` (`main.tex:644-673`): `thm4_7_counterexample`, `thm4_7_repaired`,
  `thm4_7_repaired_of_isFiniteMeasure`.
* `cor4.8` (`main.tex:675-687`): `cor4_8`, `cor4_8_of_isFiniteMeasure`.

## Formalization Notes

* In `thm4.7` (`main.tex:647`), the smallness hypothesis writes `√A` (`A^(1/2)`) instead of
  `A^(1/q)`; when `A > 1` and `q > 2`, the `√A` hypothesis can hold while `A^(1/q)` fails and the
  stated lower bound is negative (`thm4_7_counterexample`). The repaired theorems use `A^(1/q)`
  and assume `μ ≠ 0` (together with `MemLp` of `fourierTransform lam` or `[IsFiniteMeasure ν]`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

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

private lemma norm_equiv_pos_of_nontrivial {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
    (S : E ≃L[ℂ] F) :
    0 < ‖S.toContinuousLinearMap‖ ∧ 0 < ‖S.symm.toContinuousLinearMap‖ ∧
      1 ≤ ‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖ := by
  obtain ⟨y, hy0⟩ := exists_ne (0 : F)
  let x : E := S.symm y
  have hx_eq : S x = y := S.apply_symm_apply y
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
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx ↦ hy0 (by rw [← hx_eq, hx, map_zero])
  have hSinv_pos : 0 < ‖S.symm.toContinuousLinearMap‖ := by
    by_contra hle
    have h0 : ‖S.symm.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hSinv_bound
    linarith
  have hprod : ‖y‖ ≤ (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by
    calc ‖y‖ ≤ ‖S.toContinuousLinearMap‖ * ‖x‖ := hS_bound
      _ ≤ ‖S.toContinuousLinearMap‖ * (‖S.symm.toContinuousLinearMap‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hSinv_bound hS_pos.le
      _ = (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by ring
  refine ⟨hS_pos, hSinv_pos, ?_⟩
  nlinarith

private lemma eval_eq_of_ae_eq_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {m : Measure α} {x : α} (hx : m {x} ≠ 0) {g₁ g₂ : α → ℂ} (h : g₁ =ᵐ[m] g₂) :
    g₁ x = g₂ x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.2 hne) (ae_iff.1 h))

private lemma eNorm_rpow_of_nonneg (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖z‖ₑ ^ r = ENNReal.ofReal (‖z‖ ^ r) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr]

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

private lemma memLp_of_fintype {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : Measure α} [IsFiniteMeasure m] {r : ℝ≥0∞} (f : α → ℂ) :
    MemLp f r m := by
  let _ : Fintype α := Fintype.ofFinite α
  exact MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun x ↦ ‖f x‖)
    (.of_forall fun x ↦ Finset.le_sup' (fun y ↦ ‖f y‖) (Finset.mem_univ x))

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

end PrivateHelpers

/-! ### Theorem 4.7: Counterexample to `√A` smallness and repaired `(p, q)` stability -/

section Theorem47

/-- Counterexample showing the literal `√A` smallness condition in Theorem 4.7 (`thm4.7`) fails:
on `G = ZMod 4` with `(p, q) = (2, 3)`, `μ = δ_0 + δ_1`, `lam = 64⁻¹ • (δ_0 + δ_2)`, and
`ν = 32 • δ_1 + 32 • δ_{χ₂}`, `ν` is a `(2, 3)`-frame measure for `μ` (`A = 64, B = 128`), and
there is a linear isometric isomorphism `S : L^2(lam) ≃L[ℂ] L^2(μ)` satisfying the printed `√A`
condition and `(4.2)` with `C = D = 0, M = 6`, yet the printed lower bound is `-8 < 0` and
`¬ IsPQFrameMeasure 2 3 lam ν`. -/
theorem thm4_7_counterexample :
    let _ : TopologicalSpace (ZMod 4) := ⊥
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (ZMod 4))) := borel _
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    let μ : Measure (ZMod 4) := Measure.dirac (0 : ZMod 4) + Measure.dirac (1 : ZMod 4)
    let lam : Measure (ZMod 4) :=
      ((64 : ℝ≥0∞)⁻¹) • (Measure.dirac (0 : ZMod 4) + Measure.dirac (2 : ZMod 4))
    let parity : ZMod 4 → Bool := fun x ↦ decide (x = 0 ∨ x = 2)
    let χ₂ : PontryaginDual (Multiplicative (ZMod 4)) :=
      { toFun := fun g ↦ if parity g.toAdd then 1 else -1
        map_one' := by simp [parity]
        map_mul' := fun a b ↦ by
          obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
          obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
          have hpar : ∀ u v : ZMod 4, parity (u + v) = (parity u == parity v) := by decide
          rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, hpar x y]
          cases parity x <;> cases parity y <;> simp
        continuous_toFun := by
          have _ : DiscreteTopology (ZMod 4) := ⟨rfl⟩
          exact continuous_of_discreteTopology }
    let ν : Measure (PontryaginDual (Multiplicative (ZMod 4))) :=
      (32 : ℝ≥0∞) • Measure.dirac 1 + (32 : ℝ≥0∞) • Measure.dirac χ₂
    IsFiniteMeasure μ ∧ IsFiniteMeasure lam ∧ IsFiniteMeasure ν ∧
      IsPQFrameMeasureWith 2 3 64 128 μ ν ∧
      (∃ S : Lp ℂ (ENNReal.ofReal 2) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal 2) μ,
        (∀ f : Lp ℂ (ENNReal.ofReal 2) lam, ‖S f‖ = ‖f‖) ∧
        ‖S.toContinuousLinearMap‖ = 1 ∧ ‖S.symm.toContinuousLinearMap‖ = 1 ∧
        max (0 + 6 / (Real.sqrt 64 * ‖S.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 ∧
        64 * ‖S.symm.toContinuousLinearMap‖ ^ (-(3 : ℝ)) *
          (1 - (0 + 0 + 6 / ((64 : ℝ) ^ (1 / (3 : ℝ)) *
            ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + 0)) ^ (3 : ℝ) < 0 ∧
        (∀ f : Lp ℂ (ENNReal.ofReal 2) lam,
          (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) (ENNReal.ofReal 3) ν).toReal ≤
            0 * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal 3) ν).toReal +
            0 * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν).toReal + 6 * ‖f‖)) ∧
      ¬ IsPQFrameMeasure 2 3 lam ν := by
  intro tZ mDual hfact μ lam parity χ₂ ν
  have _ : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  have _ : BorelSpace (ZMod 4) := inferInstance
  have _ : BorelSpace (PontryaginDual (Multiplicative (ZMod 4))) := ⟨rfl⟩
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative (ZMod 4))) := inferInstance
  have _ : IsFiniteMeasure μ := inferInstance
  have _ : IsFiniteMeasure lam := ⟨by
    simp only [lam, smul_apply, add_apply, measure_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (by norm_num)⟩
  have _ : IsFiniteMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by norm_num) (by norm_num),
       ENNReal.mul_lt_top (by norm_num) (by norm_num)⟩⟩
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have hχ₂_ne : χ₂ ≠ 1 := by
    intro h
    have h1 := congrArg (fun χ ↦ (χ (Multiplicative.ofAdd (1 : ZMod 4)) : ℂ)) h
    have hp1 : parity (1 : ZMod 4) = false := by decide
    change ((if parity (1 : ZMod 4) then (1 : Circle) else -1 : Circle) : ℂ) = 1 at h1
    rw [hp1] at h1
    norm_num at h1
  have hchar_χ₂_0 : charPairing (0 : ZMod 4) χ₂ = 1 := charPairing_zero χ₂
  have hchar_χ₂_1 : charPairing (1 : ZMod 4) χ₂ = -1 := by
    have hp1 : parity (1 : ZMod 4) = false := by decide
    rw [charPairing_def]
    change ((if parity (1 : ZMod 4) then (1 : Circle) else -1 : Circle) : ℂ) = -1
    simp [hp1]
  have hchar_χ₂_2 : charPairing (2 : ZMod 4) χ₂ = 1 := by
    have hp2 : parity (2 : ZMod 4) = true := by decide
    rw [charPairing_def]
    change ((if parity (2 : ZMod 4) then (1 : Circle) else -1 : Circle) : ℂ) = 1
    simp [hp2]
  have hμ_sing0 : μ {0} ≠ 0 := by simp [μ]
  have hμ_sing1 : μ {1} ≠ 0 := by simp [μ]
  have hlam_sing0 : lam {0} ≠ 0 := by simp [lam]
  have hlam_sing2 : lam {2} ≠ 0 := by simp [lam]
  have hμ_ft1 : ∀ g : ZMod 4 → ℂ, fourierTransform μ g 1 = g 0 + g 1 := fun g ↦ by
    rw [fourierTransform_def, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac, charPairing_one,
      charPairing_one, star_one, mul_one, mul_one]
  have hμ_ftχ₂ : ∀ g : ZMod 4 → ℂ, fourierTransform μ g χ₂ = g 0 - g 1 := fun g ↦ by
    rw [fourierTransform_def, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac, hchar_χ₂_0, hchar_χ₂_1]
    norm_num [sub_eq_add_neg]
  have hlam_ft1 : ∀ f : ZMod 4 → ℂ, fourierTransform lam f 1 = (64 : ℂ)⁻¹ * (f 0 + f 2) :=
    fun f ↦ by
      have hi : Integrable (fun x : ZMod 4 ↦ f x * star (charPairing x 1))
          (Measure.dirac 0 + Measure.dirac 2) :=
        (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)
      rw [fourierTransform_def, integral_smul_measure]
      have hsum : ∫ x, f x * star (charPairing x 1) ∂(Measure.dirac 0 + Measure.dirac 2) =
          f 0 + f 2 := by
        rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
          integral_dirac, integral_dirac, charPairing_one, charPairing_one, star_one, mul_one,
          mul_one]
      rw [hsum, show ((64 : ℝ≥0∞)⁻¹).toReal = (64 : ℝ)⁻¹ by norm_num, Complex.real_smul]
      norm_num
  have hlam_ftχ₂ : ∀ f : ZMod 4 → ℂ, fourierTransform lam f χ₂ = (64 : ℂ)⁻¹ * (f 0 + f 2) :=
    fun f ↦ by
      rw [fourierTransform_def, integral_smul_measure]
      have hsum : ∫ x, f x * star (charPairing x χ₂) ∂(Measure.dirac 0 + Measure.dirac 2) =
          f 0 + f 2 := by
        rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
          integral_dirac, integral_dirac, hchar_χ₂_0, hchar_χ₂_2, star_one, mul_one, mul_one]
      rw [hsum, show ((64 : ℝ≥0∞)⁻¹).toReal = (64 : ℝ)⁻¹ by norm_num, Complex.real_smul]
      norm_num
  have hν_lint : ∀ h : PontryaginDual (Multiplicative (ZMod 4)) → ℂ,
      ∫⁻ γ, ‖h γ‖ₑ ^ (3 : ℝ) ∂ν =
        ENNReal.ofReal (32 * (‖h 1‖ ^ 3 + ‖h χ₂‖ ^ 3)) := fun h ↦ by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, smul_eq_mul, smul_eq_mul, ← mul_add,
      eNorm_rpow_of_nonneg _ (by norm_num), eNorm_rpow_of_nonneg _ (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hFrame : IsPQFrameMeasureWith 2 3 64 128 μ ν := by
    have haesm : ∀ f : ZMod 4 → ℂ, MemLp f (ENNReal.ofReal 2) μ →
        AEStronglyMeasurable (fourierTransform μ f) ν := fun f _ ↦
      (measurable_of_countable _).aestronglyMeasurable
    rw [isPQFrameMeasureWith_iff_lintegral one_lt_two (by norm_num : (1 : ℝ) < 3)
      (by norm_num) (by norm_num) haesm]
    intro f _
    have hlhs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((3 : ℝ) / 2) =
        ENNReal.ofReal ((‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
      rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac,
        eNorm_rpow_of_nonneg _ zero_le_two, eNorm_rpow_of_nonneg _ zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      simp only [Real.rpow_two]
    have hnu : ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ (3 : ℝ) ∂ν =
        ENNReal.ofReal (32 * (‖f 0 + f 1‖ ^ 3 + ‖f 0 - f 1‖ ^ 3)) := by
      rw [hν_lint, hμ_ft1, hμ_ftχ₂]
    let x : ℝ := ‖f 0‖
    let y : ℝ := ‖f 1‖
    let a : ℝ := ‖f 0 + f 1‖
    let b : ℝ := ‖f 0 - f 1‖
    have ha_nn : 0 ≤ a := norm_nonneg _
    have hb_nn : 0 ≤ b := norm_nonneg _
    have hpar : a ^ 2 + b ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
      have hp := parallelogram_law_with_norm ℂ (f 0) (f 1)
      simpa [x, y, a, b, sq] using hp
    have hlow_alg : (a ^ 2 + b ^ 2) ^ 3 ≤ 2 * (a ^ 3 + b ^ 3) ^ 2 := by
      have hdiff : 2 * (a ^ 3 + b ^ 3) ^ 2 - (a ^ 2 + b ^ 2) ^ 3 =
          (a - b) ^ 2 * (a ^ 4 + 2 * a ^ 3 * b + 2 * a * b ^ 3 + b ^ 4) := by
        ring
      have hfac_nn : 0 ≤ a ^ 4 + 2 * a ^ 3 * b + 2 * a * b ^ 3 + b ^ 4 := by
        positivity
      nlinarith [mul_nonneg (sq_nonneg (a - b)) hfac_nn]
    have hlow_r : 64 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) ≤ 32 * (a ^ 3 + b ^ 3) := by
      have h4 : (2 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (a ^ 3 + b ^ 3) ^ 2 := by
        have hpow3 : ((x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = (x ^ 2 + y ^ 2) ^ 3 := by
          rw [← Real.rpow_natCast ((x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)) 2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (x ^ 2 + y ^ 2) 3]
          congr 1; norm_num
        rw [mul_pow, hpow3]
        have h1 : (2 * (x ^ 2 + y ^ 2)) ^ 3 ≤ 2 * (a ^ 3 + b ^ 3) ^ 2 := by
          rw [← hpar]; exact hlow_alg
        linarith
      have h2 : 2 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) ≤ a ^ 3 + b ^ 3 := by
        have hs := Real.sqrt_le_sqrt h4
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
      linarith
    have hupp_r : 32 * (a ^ 3 + b ^ 3) ≤ 128 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by
      have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg b))
      have hb_le : b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg a))
      have hcub : a ^ 3 + b ^ 3 ≤ (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
        calc a ^ 3 + b ^ 3 = a ^ 2 * a + b ^ 2 * b := by ring
          _ ≤ a ^ 2 * Real.sqrt (a ^ 2 + b ^ 2) + b ^ 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
            gcongr
          _ = (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by ring
      have hsq_eq : (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) =
          2 * Real.sqrt 2 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by
        rw [hpar, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ 2 + y ^ 2)]
        have hx1 : (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) ^ (1 / (2 : ℝ)) =
            (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by
          by_cases h0 : x ^ 2 + y ^ 2 = 0
          · simp [h0]
          · nth_rw 1 [← Real.rpow_one (x ^ 2 + y ^ 2)]
            rw [← Real.rpow_add (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
            norm_num
        calc 2 * (x ^ 2 + y ^ 2) * (Real.sqrt 2 * (x ^ 2 + y ^ 2) ^ (1 / (2 : ℝ)))
            = 2 * Real.sqrt 2 * ((x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) ^ (1 / (2 : ℝ))) := by ring
          _ = 2 * Real.sqrt 2 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rw [hx1]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h32 : 32 * (a ^ 3 + b ^ 3) ≤ 32 * (2 * 2 * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)) := by
        have hpos : 0 ≤ (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith [hcub, hsq_eq, mul_le_mul_of_nonneg_right hsqrt2 hpos]
      linarith
    rw [hlhs, hnu, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ⟨ENNReal.ofReal_le_ofReal hlow_r, ENNReal.ofReal_le_ofReal hupp_r⟩
  have hnorm_μ : ∀ u : Lp ℂ (ENNReal.ofReal 2) μ,
      ‖u‖ ^ 2 = ‖(⇑u) 0‖ ^ 2 + ‖(⇑u) 1‖ ^ 2 := fun u ↦ by
    have he := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (g := ⇑u) (m := μ)
      (Lp.aestronglyMeasurable u)
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac,
      eNorm_rpow_of_nonneg _ zero_le_two, eNorm_rpow_of_nonneg _ zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at he
    rw [Lp.norm_def, ← Real.rpow_two (eLpNorm (⇑u) (ENNReal.ofReal 2) μ).toReal,
      ENNReal.toReal_rpow, he, ENNReal.toReal_ofReal (by positivity)]
    simp only [Real.rpow_two]
  have hnorm_lam : ∀ v : Lp ℂ (ENNReal.ofReal 2) lam,
      ‖v‖ ^ 2 = (64 : ℝ)⁻¹ * (‖(⇑v) 0‖ ^ 2 + ‖(⇑v) 2‖ ^ 2) := fun v ↦ by
    have he := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (g := ⇑v) (m := lam)
      (Lp.aestronglyMeasurable v)
    have h64_inv : (64 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (64 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
      smul_eq_mul, eNorm_rpow_of_nonneg _ zero_le_two, eNorm_rpow_of_nonneg _ zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity), h64_inv,
      ← ENNReal.ofReal_mul (by norm_num)] at he
    rw [Lp.norm_def, ← Real.rpow_two (eLpNorm (⇑v) (ENNReal.ofReal 2) lam).toReal,
      ENNReal.toReal_rpow, he, ENNReal.toReal_ofReal (by positivity)]
    simp only [Real.rpow_two]
  let S_fn : Lp ℂ (ENNReal.ofReal 2) lam → ZMod 4 → ℂ := fun v x ↦
    if x = 0 then (8⁻¹ : ℂ) * (⇑v) 0 else if x = 1 then (8⁻¹ : ℂ) * (⇑v) 2 else 0
  let S_inv_fn : Lp ℂ (ENNReal.ofReal 2) μ → ZMod 4 → ℂ := fun u x ↦
    if x = 0 then (8 : ℂ) * (⇑u) 0 else if x = 2 then (8 : ℂ) * (⇑u) 1 else 0
  let S_lin : Lp ℂ (ENNReal.ofReal 2) lam →ₗ[ℂ] Lp ℂ (ENNReal.ofReal 2) μ :=
    { toFun := fun v ↦ (memLp_of_fintype (S_fn v)).toLp (S_fn v)
      map_add' := fun v₁ v₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_fintype (S_fn (v₁ + v₂))),
          Lp.coeFn_add ((memLp_of_fintype (S_fn v₁)).toLp (S_fn v₁))
            ((memLp_of_fintype (S_fn v₂)).toLp (S_fn v₂)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_fn v₁)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_fn v₂))] with x hx hadd h1 h2
        have hv0 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0 (Lp.coeFn_add v₁ v₂)
        have hv2 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2 (Lp.coeFn_add v₁ v₂)
        rw [hx, hadd, Pi.add_apply, h1, h2]
        dsimp only [S_fn]; rw [hv0, hv2]; split_ifs <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_fintype (S_fn (c • v))),
          Lp.coeFn_smul c ((memLp_of_fintype (S_fn v)).toLp (S_fn v)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_fn v))] with x hx hsmul h1
        have hv0 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0 (Lp.coeFn_smul c v)
        have hv2 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2 (Lp.coeFn_smul c v)
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1]
        dsimp only [S_fn]; rw [hv0, hv2]; split_ifs <;> simp [mul_left_comm] }
  let S_inv_lin : Lp ℂ (ENNReal.ofReal 2) μ →ₗ[ℂ] Lp ℂ (ENNReal.ofReal 2) lam :=
    { toFun := fun u ↦ (memLp_of_fintype (S_inv_fn u)).toLp (S_inv_fn u)
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_fintype (S_inv_fn (u₁ + u₂))),
          Lp.coeFn_add ((memLp_of_fintype (S_inv_fn u₁)).toLp (S_inv_fn u₁))
            ((memLp_of_fintype (S_inv_fn u₂)).toLp (S_inv_fn u₂)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_inv_fn u₁)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_inv_fn u₂))] with x hx hadd h1 h2
        have hu0 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing0 (Lp.coeFn_add u₁ u₂)
        have hu1 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing1 (Lp.coeFn_add u₁ u₂)
        rw [hx, hadd, Pi.add_apply, h1, h2]
        dsimp only [S_inv_fn]; rw [hu0, hu1]; split_ifs <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_of_fintype (S_inv_fn (c • u))),
          Lp.coeFn_smul c ((memLp_of_fintype (S_inv_fn u)).toLp (S_inv_fn u)),
          MemLp.coeFn_toLp (memLp_of_fintype (S_inv_fn u))] with x hx hsmul h1
        have hu0 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing0 (Lp.coeFn_smul c u)
        have hu1 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing1 (Lp.coeFn_smul c u)
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1]
        dsimp only [S_inv_fn]; rw [hu0, hu1]; split_ifs <;> simp [mul_left_comm] }
  have hS_iso : ∀ v : Lp ℂ (ENNReal.ofReal 2) lam, ‖S_lin v‖ = ‖v‖ := fun v ↦ by
    have h0 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing0
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn v)))
    have h1 := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing1
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn v)))
    have hsq : ‖S_lin v‖ ^ 2 = ‖v‖ ^ 2 := by
      change ‖(memLp_of_fintype (S_fn v)).toLp (S_fn v)‖ ^ 2 = _
      rw [hnorm_μ, hnorm_lam, h0, h1]
      dsimp only [S_fn]
      simp [h01.symm]
      ring
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  let S_clm : Lp ℂ (ENNReal.ofReal 2) lam →L[ℂ] Lp ℂ (ENNReal.ofReal 2) μ :=
    S_lin.mkContinuous 1 fun v ↦ by rw [one_mul, hS_iso v]
  have hS_inv_bound : ∀ u : Lp ℂ (ENNReal.ofReal 2) μ, ‖S_inv_lin u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    have h0 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn u)))
    have h2 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn u)))
    have hsq : ‖S_inv_lin u‖ ^ 2 = ‖u‖ ^ 2 := by
      change ‖(memLp_of_fintype (S_inv_fn u)).toLp (S_inv_fn u)‖ ^ 2 = _
      rw [hnorm_lam, hnorm_μ, h0, h2]
      dsimp only [S_inv_fn]
      simp [h02.symm]
      ring
    have hs := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
    rw [one_mul]
    exact hs.le
  let S_inv_clm : Lp ℂ (ENNReal.ofReal 2) μ →L[ℂ] Lp ℂ (ENNReal.ofReal 2) lam :=
    S_inv_lin.mkContinuous 1 hS_inv_bound
  have hleft : ∀ v : Lp ℂ (ENNReal.ofReal 2) lam, S_inv_clm (S_clm v) = v := fun v ↦ by
    refine Lp.ext ?_
    rw [EventuallyEq, ae_iff]
    have h0 : (⇑(S_inv_clm (S_clm v))) 0 = (⇑v) 0 := by
      have ha := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn (S_clm v))))
      have hb := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing0
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn v)))
      change (⇑(S_inv_lin (S_clm v))) 0 = _ at ha
      change (⇑(S_lin v)) 0 = _ at hb
      change (⇑(S_inv_lin (S_clm v))) 0 = _
      rw [ha]; dsimp only [S_inv_fn]; simp only [↓reduceIte]
      change (8 : ℂ) * (⇑(S_lin v)) 0 = _
      rw [hb]; dsimp only [S_fn]; simp
    have h2 : (⇑(S_inv_clm (S_clm v))) 2 = (⇑v) 2 := by
      have ha := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn (S_clm v))))
      have hb := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing1
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn v)))
      change (⇑(S_inv_lin (S_clm v))) 2 = _ at ha
      change (⇑(S_lin v)) 1 = _ at hb
      change (⇑(S_inv_lin (S_clm v))) 2 = _
      rw [ha]; dsimp only [S_inv_fn]; simp only [h02.symm, ↓reduceIte]
      change (8 : ℂ) * (⇑(S_lin v)) 1 = _
      rw [hb]; dsimp only [S_fn]; simp [h01.symm]
    have h0n : (0 : ZMod 4) ∉ {x | (⇑(S_inv_clm (S_clm v))) x ≠ (⇑v) x} := fun hc ↦ hc h0
    have h2n : (2 : ZMod 4) ∉ {x | (⇑(S_inv_clm (S_clm v))) x ≠ (⇑v) x} := fun hc ↦ hc h2
    simp [lam, h0n, h2n]
  have hright : ∀ u : Lp ℂ (ENNReal.ofReal 2) μ, S_clm (S_inv_clm u) = u := fun u ↦ by
    refine Lp.ext ?_
    rw [EventuallyEq, ae_iff]
    have h0 : (⇑(S_clm (S_inv_clm u))) 0 = (⇑u) 0 := by
      have ha := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing0
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn (S_inv_clm u))))
      have hb := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn u)))
      change (⇑(S_lin (S_inv_clm u))) 0 = _ at ha
      change (⇑(S_inv_lin u)) 0 = _ at hb
      change (⇑(S_lin (S_inv_clm u))) 0 = _
      rw [ha]; dsimp only [S_fn]; simp only [↓reduceIte]
      change (8⁻¹ : ℂ) * (⇑(S_inv_lin u)) 0 = _
      rw [hb]; dsimp only [S_inv_fn]; simp
    have h1 : (⇑(S_clm (S_inv_clm u))) 1 = (⇑u) 1 := by
      have ha := eval_eq_of_ae_eq_of_singleton_ne_zero hμ_sing1
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_fn (S_inv_clm u))))
      have hb := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2
        (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (S_inv_fn u)))
      change (⇑(S_lin (S_inv_clm u))) 1 = _ at ha
      change (⇑(S_inv_lin u)) 2 = _ at hb
      change (⇑(S_lin (S_inv_clm u))) 1 = _
      rw [ha]; dsimp only [S_fn]; simp only [h01.symm, ↓reduceIte]
      change (8⁻¹ : ℂ) * (⇑(S_inv_lin u)) 2 = _
      rw [hb]; dsimp only [S_inv_fn]; simp [h02.symm]
    have h0n : (0 : ZMod 4) ∉ {x | (⇑(S_clm (S_inv_clm u))) x ≠ (⇑u) x} := fun hc ↦ hc h0
    have h1n : (1 : ZMod 4) ∉ {x | (⇑(S_clm (S_inv_clm u))) x ≠ (⇑u) x} := fun hc ↦ hc h1
    simp [μ, h0n, h1n]
  let S : Lp ℂ (ENNReal.ofReal 2) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal 2) μ :=
    { toLinearMap := S_lin
      invFun := S_inv_clm
      left_inv := hleft
      right_inv := hright
      continuous_toFun := S_clm.continuous
      continuous_invFun := S_inv_clm.continuous }
  have hS_norm_eq : ∀ f : Lp ℂ (ENNReal.ofReal 2) lam, ‖S f‖ = ‖f‖ := hS_iso
  let e₀ : Lp ℂ (ENNReal.ofReal 2) lam :=
    (memLp_of_fintype (fun _ : ZMod 4 ↦ (8 : ℂ))).toLp (fun _ : ZMod 4 ↦ (8 : ℂ))
  have he₀_norm : ‖e₀‖ = Real.sqrt 2 := by
    have hv0 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing0
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (fun _ : ZMod 4 ↦ (8 : ℂ))))
    have hv2 := eval_eq_of_ae_eq_of_singleton_ne_zero hlam_sing2
      (MemLp.coeFn_toLp (memLp_of_fintype (r := ENNReal.ofReal 2) (fun _ : ZMod 4 ↦ (8 : ℂ))))
    have hsq : ‖e₀‖ ^ 2 = 2 := by
      rw [hnorm_lam, hv0, hv2]; norm_num
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hs
  have he₀_pos : 0 < ‖e₀‖ := by rw [he₀_norm]; positivity
  have hS_opNorm : ‖S.toContinuousLinearMap‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]; exact (hS_norm_eq f).le) ?_
    have h1 := S.toContinuousLinearMap.le_opNorm e₀
    change ‖S e₀‖ ≤ ‖S.toContinuousLinearMap‖ * ‖e₀‖ at h1
    rw [hS_norm_eq e₀] at h1
    exact (mul_le_mul_iff_left₀ he₀_pos).mp (by simpa using h1)
  have hSinv_opNorm : ‖S.symm.toContinuousLinearMap‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      change ‖S.symm u‖ ≤ 1 * ‖u‖
      rw [one_mul, ← hS_norm_eq (S.symm u), S.apply_symm_apply u]) ?_
    have h1 := S.symm.toContinuousLinearMap.le_opNorm (S e₀)
    have hss : S.symm (S e₀) = e₀ := S.symm_apply_apply e₀
    change ‖S.symm (S e₀)‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S e₀‖ at h1
    rw [hss, hS_norm_eq e₀] at h1
    exact (mul_le_mul_iff_left₀ he₀_pos).mp (by simpa using h1)
  have hsmall : max (0 + 6 / (Real.sqrt 64 * ‖S.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 := by
    rw [hSinv_opNorm, show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    norm_num
  have hneg_lb : 64 * ‖S.symm.toContinuousLinearMap‖ ^ (-(3 : ℝ)) *
      (1 - (0 + 0 + 6 / ((64 : ℝ) ^ (1 / (3 : ℝ)) *
        ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + 0)) ^ (3 : ℝ) < 0 := by
    have h64 : (64 : ℝ) ^ (1 / (3 : ℝ)) = 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hSinv_opNorm, h64]
    norm_num
  have hpert : ∀ f : Lp ℂ (ENNReal.ofReal 2) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal 3) ν).toReal ≤
        0 * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal 3) ν).toReal +
        0 * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν).toReal + 6 * ‖f‖ := by
    intro f
    rw [zero_mul, zero_mul, zero_add, zero_add]
    have haesm_s : AEStronglyMeasurable (fourierTransform μ (⇑(S f))) ν :=
      (measurable_of_countable _).aestronglyMeasurable
    have haesm_l : AEStronglyMeasurable (fourierTransform lam (⇑f)) ν :=
      (measurable_of_countable _).aestronglyMeasurable
    have htri : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
          fourierTransform lam (⇑f) γ) (ENNReal.ofReal 3) ν ≤
        eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal 3) ν +
          eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν :=
      eLpNorm_sub_le_eLpNorm_add (ENNReal.one_le_ofReal.2 (by norm_num)) haesm_l
    have h1_bound : (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal 3) ν).toReal ≤
        (52 / 10 : ℝ) * ‖f‖ := by
      have hupp := (eLpNorm_real_bounds_of_frame hFrame (Lp.memLp (S f))).2
      have hnorm_sf : (eLpNorm (⇑(S f)) (ENNReal.ofReal 2) μ).toReal = ‖f‖ := by
        rw [← Lp.norm_def, hS_norm_eq f]
      rw [hnorm_sf] at hupp
      have h128 : (128 : ℝ) ^ (1 / (3 : ℝ)) ≤ 52 / 10 := by
        have hr := Real.rpow_le_rpow (by norm_num) (show (128 : ℝ) ≤ (52 / 10 : ℝ) ^ (3 : ℝ) by
          norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by norm_num), Real.rpow_one] at hr
      exact hupp.trans (mul_le_mul_of_nonneg_right h128 (norm_nonneg f))
    have h2_bound : (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν).toReal ≤
        (8 / 10 : ℝ) * ‖f‖ := by
      have he3 := eLpNorm_ofReal_rpow_eq_lintegral (by norm_num : (1 : ℝ) < 3) haesm_l
      rw [hν_lint, hlam_ft1, hlam_ftχ₂] at he3
      have hnorm_l : ‖(64 : ℂ)⁻¹ * ((⇑f) 0 + (⇑f) 2)‖ = (64 : ℝ)⁻¹ * ‖(⇑f) 0 + (⇑f) 2‖ := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
      have hpow_l : 32 * (‖(64 : ℂ)⁻¹ * ((⇑f) 0 + (⇑f) 2)‖ ^ 3 +
            ‖(64 : ℂ)⁻¹ * ((⇑f) 0 + (⇑f) 2)‖ ^ 3) =
          (‖(⇑f) 0 + (⇑f) 2‖ / 16) ^ 3 := by
        rw [hnorm_l]; ring
      rw [hpow_l, ← Real.rpow_natCast] at he3
      have hto3 : (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν).toReal =
          ‖(⇑f) 0 + (⇑f) 2‖ / 16 := by
        have hr := congrArg (fun x : ℝ≥0∞ ↦ x.toReal ^ (1 / (3 : ℝ))) he3
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
          ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel (by norm_num),
          Real.rpow_one, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          mul_one_div_cancel (by norm_num), Real.rpow_one] at hr
        exact hr
      have hcs : ‖(⇑f) 0 + (⇑f) 2‖ ≤ 8 * Real.sqrt 2 * ‖f‖ := by
        have hsq : ‖(⇑f) 0 + (⇑f) 2‖ ^ 2 ≤ (8 * Real.sqrt 2 * ‖f‖) ^ 2 := by
          have htri_n : ‖(⇑f) 0 + (⇑f) 2‖ ≤ ‖(⇑f) 0‖ + ‖(⇑f) 2‖ := norm_add_le _ _
          have hsq1 : (‖(⇑f) 0‖ + ‖(⇑f) 2‖) ^ 2 ≤ 2 * (‖(⇑f) 0‖ ^ 2 + ‖(⇑f) 2‖ ^ 2) := by
            nlinarith [sq_nonneg (‖(⇑f) 0‖ - ‖(⇑f) 2‖)]
          have hsq2 : ‖(⇑f) 0 + (⇑f) 2‖ ^ 2 ≤ 2 * (‖(⇑f) 0‖ ^ 2 + ‖(⇑f) 2‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) htri_n 2).trans hsq1
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hnorm_lam]
          linarith
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
      have hsqrt2 : Real.sqrt 2 / 2 ≤ 8 / 10 := by
        have hr := Real.sqrt_le_iff.2 ⟨by norm_num, show (2 : ℝ) ≤ (16 / 10 : ℝ) ^ 2 by norm_num⟩
        linarith
      rw [hto3]
      calc ‖(⇑f) 0 + (⇑f) 2‖ / 16 ≤ (8 * Real.sqrt 2 * ‖f‖) / 16 := by gcongr
        _ = (Real.sqrt 2 / 2) * ‖f‖ := by ring
        _ ≤ (8 / 10 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right hsqrt2 (norm_nonneg f)
    have hne1 : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal 3) ν ≠ ⊤ :=
      ((isPQFrameMeasureWith_iff.1 hFrame).2.2.2.2 _ (Lp.memLp (S f))).1.eLpNorm_ne_top
    have hne2 : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν ≠ ⊤ := by
      have hm : MemLp (fourierTransform lam (⇑f)) (ENNReal.ofReal 3) ν := by
        rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 3),
          eLpNorm_ofReal_rpow_eq_lintegral (by norm_num : (1 : ℝ) < 3) haesm_l, hν_lint]
        exact ENNReal.ofReal_lt_top
      exact hm.eLpNorm_ne_top
    have hto_le := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) htri).trans_eq
      (ENNReal.toReal_add hne1 hne2)
    linarith
  have hnot_frame : ¬ IsPQFrameMeasure 2 3 lam ν := by
    intro hF'
    obtain ⟨A', B', hF'⟩ := isPQFrameMeasure_iff.1 hF'
    rcases isPQFrameMeasureWith_iff.1 hF' with ⟨_, _, hA', _, hspec'⟩
    let f₀ : ZMod 4 → ℂ := fun x ↦ if x = 0 then 1 else if x = 2 then -1 else 0
    have hf₀_mem : MemLp f₀ (ENNReal.ofReal 2) lam := memLp_of_fintype f₀
    have hlow' := (hspec' f₀ hf₀_mem).2.1
    have hft_zero : ∀ γ, γ ∈ ({1, χ₂} : Set _) → fourierTransform lam f₀ γ = 0 := fun γ hγ ↦ by
      rcases hγ with rfl | rfl
      · rw [hlam_ft1]; simp [f₀, h02.symm]
      · rw [hlam_ftχ₂]; simp [f₀, h02.symm]
    have hlint_zero : eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal 3) ν ^ (3 : ℝ) = 0 := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral (by norm_num : (1 : ℝ) < 3)
        (measurable_of_countable _).aestronglyMeasurable, hν_lint]
      rw [hft_zero 1 (Or.inl rfl), hft_zero χ₂ (Or.inr rfl)]
      simp
    have hlam_pos : 0 < eLpNorm f₀ (ENNReal.ofReal 2) lam ^ (3 : ℝ) := by
      have he2 : eLpNorm f₀ (ENNReal.ofReal 2) lam ^ (2 : ℝ) = ENNReal.ofReal (64⁻¹ * 2) := by
        rw [eLpNorm_ofReal_rpow_eq_lintegral one_lt_two
          (measurable_of_countable _).aestronglyMeasurable,
          lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
          smul_eq_mul, show (64 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (64 : ℝ)⁻¹ by
            rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
        simp [f₀, h02.symm]
        norm_num
      have hpos_sq : 0 < eLpNorm f₀ (ENNReal.ofReal 2) lam ^ (2 : ℝ) := by
        rw [he2, ENNReal.ofReal_pos]
        norm_num
      have hpos2 : 0 < eLpNorm f₀ (ENNReal.ofReal 2) lam := by
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        rw [h0, ENNReal.zero_rpow_of_pos zero_lt_two] at hpos_sq
        exact lt_irrefl _ hpos_sq
      exact ENNReal.rpow_pos hpos2 hf₀_mem.eLpNorm_ne_top
    rw [hlint_zero, nonpos_iff_eq_zero, mul_eq_zero] at hlow'
    rcases hlow' with h0 | h0
    · exact (ENNReal.ofReal_pos.mpr hA').ne' h0
    · exact hlam_pos.ne' h0
  exact ⟨inferInstance, inferInstance, inferInstance, hFrame,
    ⟨S, hS_norm_eq, hS_opNorm, hSinv_opNorm, hsmall, hneg_lb, hpert⟩, hnot_frame⟩

/-- **Repaired Theorem 4.7 (`thm4.7`)**: stability of `(p, q)`-frame measures under perturbation
of the domain measure `μ` to `lam`, using the corrected `A^(1 / q)` smallness condition,
`μ ≠ 0`, and `MemLp (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν`. -/
theorem thm4_7_repaired {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {ν : Measure (PontryaginDual (Multiplicative G))}
    (hFrame : IsPQFrameMeasureWith p q A B μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    {C D M : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hsmall : max (C + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) D < 1)
    (hmem : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      MemLp (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν)
    (hpert : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ≤
        C * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal +
        D * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal + M * ‖f‖) :
    IsPQFrameMeasureWith p q
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) *
        (1 - (C + D + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ q)
      (B * ‖S.toContinuousLinearMap‖ ^ q *
        (1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ q)
      lam ν := by
  rcases isPQFrameMeasureWith_iff.1 hFrame with ⟨hp, hq, hA_pos, hAB, _⟩
  have hB_pos : 0 < B := hA_pos.trans_le hAB
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have _ : Nontrivial (Lp ℂ (ENNReal.ofReal p) μ) :=
    nontrivial_lp_of_ne_zero hμ (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  obtain ⟨hS_pos, hSinv_pos, hS_prod⟩ := norm_equiv_pos_of_nontrivial S
  let α : ℝ := C + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)
  have hα_lt : α < 1 := (le_max_left _ _).trans_lt hsmall
  have hD_lt : D < 1 := (le_max_right _ _).trans_lt hsmall
  have hα_nn : 0 ≤ α := by positivity
  have h1pD_pos : 0 < 1 + D := by linarith
  have h1mD_pos : 0 < 1 - D := by linarith
  have hC_lt : C < 1 := by
    have hM_nn : 0 ≤ M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹) := by positivity
    linarith
  have hlow_factor_eq :
      1 - (C + D + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D) =
        (1 - α) / (1 + D) := by
    dsimp [α]; field_simp [h1pD_pos.ne']; ring
  have hlow_factor_pos : 0 < (1 - α) / (1 + D) := div_pos (by linarith) h1pD_pos
  have hlow_factor_le1 : (1 - α) / (1 + D) ≤ 1 := by rw [div_le_one h1pD_pos]; linarith
  have hupp_factor_eq :
      1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D) =
        ((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) /
          ((1 - D) * (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) := by
    have hK_ne : B ^ (1 / q) * ‖S.toContinuousLinearMap‖ ≠ 0 := by positivity
    field_simp [h1mD_pos.ne', hK_ne]; ring
  have hupp_factor_ge1 :
      1 ≤ 1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D) := by
    have h0 : 0 ≤ (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D) := by
      positivity
    linarith
  let A' : ℝ :=
    A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) *
      (1 - (C + D + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ q
  let B' : ℝ :=
    B * ‖S.toContinuousLinearMap‖ ^ q *
      (1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ q
  have hA'_pos : 0 < A' := by
    dsimp [A']; rw [hlow_factor_eq]
    have hpow_pos : 0 < ‖S.symm.toContinuousLinearMap‖ ^ (-q) := Real.rpow_pos_of_pos hSinv_pos _
    positivity
  have hA'_le_B' : A' ≤ B' := by
    dsimp [A', B']; rw [hlow_factor_eq]
    have hinv_le : ‖S.symm.toContinuousLinearMap‖⁻¹ ≤ ‖S.toContinuousLinearMap‖ := by
      rw [← one_div, div_le_iff₀ hSinv_pos]
      simpa [mul_comm] using hS_prod
    have hpow_le : ‖S.symm.toContinuousLinearMap‖ ^ (-q) ≤ ‖S.toContinuousLinearMap‖ ^ q := by
      rw [Real.rpow_neg hSinv_pos.le, ← Real.inv_rpow hSinv_pos.le]
      exact Real.rpow_le_rpow (by positivity) hinv_le hq0.le
    have hfac_q : ((1 - α) / (1 + D)) ^ q ≤
        (1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ q :=
      Real.rpow_le_rpow hlow_factor_pos.le (hlow_factor_le1.trans hupp_factor_ge1) hq0.le
    have h1 : A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) ≤ B * ‖S.toContinuousLinearMap‖ ^ q :=
      mul_le_mul hAB hpow_le (by positivity) hB_pos.le
    exact mul_le_mul h1 hfac_q (by positivity) (by positivity)
  have hB'_pos : 0 < B' := hA'_pos.trans_le hA'_le_B'
  rw [isPQFrameMeasureWith_iff]
  refine ⟨hp, hq, hA'_pos, hA'_le_B', fun f₀ hf₀ ↦ ?_⟩
  let f : Lp ℂ (ENNReal.ofReal p) lam := hf₀.toLp f₀
  have hft_lam_eq : fourierTransform lam (⇑f) = fourierTransform lam f₀ :=
    funext fun γ ↦ fourierTransform_congr_ae hf₀.coeFn_toLp γ
  have hhat_lam : MemLp (fourierTransform lam f₀) (ENNReal.ofReal q) ν := hft_lam_eq ▸ hmem f
  have hhat_μ : MemLp (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν :=
    ((isPQFrameMeasureWith_iff.1 hFrame).2.2.2.2 _ (Lp.memLp (S f))).1
  have hft_aesm_lam : AEStronglyMeasurable (fourierTransform lam (⇑f)) ν :=
    (hft_lam_eq ▸ hhat_lam).aestronglyMeasurable
  let n₁ : ℝ := (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
  let n₂ : ℝ := (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal
  let n₁₂ : ℝ := (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
    fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal
  have hn₁_nn : 0 ≤ n₁ := ENNReal.toReal_nonneg
  have hn₂_nn : 0 ≤ n₂ := ENNReal.toReal_nonneg
  have hne₁ : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≠ ⊤ :=
    hhat_μ.eLpNorm_ne_top
  have hne₂ : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≠ ⊤ :=
    (hmem f).eLpNorm_ne_top
  have htri_lam : n₂ ≤ n₁₂ + n₁ := by
    have hle : eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν ≤
        eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
          (ENNReal.ofReal q) ν +
        eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν := by
      have heq : fourierTransform lam (⇑f) =
          -(fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ) +
            fourierTransform μ (⇑(S f)) := by
        ext γ; simp [Pi.add_apply]
      have hneg : eLpNorm (-(fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ)) (ENNReal.ofReal q) ν =
          eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
            (ENNReal.ofReal q) ν := by
        have ha : AEStronglyMeasurable (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
            fourierTransform lam (⇑f) γ) ν := hhat_μ.aestronglyMeasurable.sub hft_aesm_lam
        exact eLpNorm_congr_norm_ae ha.neg ha (.of_forall fun _ ↦ norm_neg _)
      nth_rw 1 [heq]
      exact (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq.le)).trans_eq (by rw [hneg])
    have hne₁₂ : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≠ ⊤ :=
      ((eLpNorm_sub_le_eLpNorm_add (ENNReal.one_le_ofReal.2 hq.le) hft_aesm_lam).trans_lt
        (ENNReal.add_lt_top.2 ⟨hhat_μ.eLpNorm_lt_top, (hmem f).eLpNorm_lt_top⟩)).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne₁₂, hne₁⟩) hle).trans_eq
      (ENNReal.toReal_add hne₁₂ hne₁)
  have htri_μ : n₁ ≤ n₁₂ + n₂ := by
    have hle : eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν ≤
        eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ)
          (ENNReal.ofReal q) ν +
        eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν := by
      have heq : fourierTransform μ (⇑(S f)) =
          (fun γ ↦ fourierTransform μ (⇑(S f)) γ - fourierTransform lam (⇑f) γ) +
            fourierTransform lam (⇑f) := by
        ext γ; simp [Pi.add_apply]
      nth_rw 1 [heq]
      exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq.le)
    have hne₁₂ : eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν ≠ ⊤ :=
      ((eLpNorm_sub_le_eLpNorm_add (ENNReal.one_le_ofReal.2 hq.le) hft_aesm_lam).trans_lt
        (ENNReal.add_lt_top.2 ⟨hhat_μ.eLpNorm_lt_top, (hmem f).eLpNorm_lt_top⟩)).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne₁₂, hne₂⟩) hle).trans_eq
      (ENNReal.toReal_add hne₁₂ hne₂)
  obtain ⟨hn₁_low, hn₁_upp⟩ := eLpNorm_real_bounds_of_frame hFrame (Lp.memLp (S f))
  have hSf_eq : (eLpNorm (⇑(S f)) (ENNReal.ofReal p) μ).toReal = ‖S f‖ := (Lp.norm_def (S f)).symm
  rw [hSf_eq] at hn₁_low hn₁_upp
  have hS_upp : ‖S f‖ ≤ ‖S.toContinuousLinearMap‖ * ‖f‖ := S.toContinuousLinearMap.le_opNorm f
  have hS_low : ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖ ≤ ‖S f‖ := by
    have h1 : ‖f‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := by
      have hss : S.symm (S f) = f := S.symm_apply_apply f
      calc ‖f‖ = ‖S.symm (S f)‖ := by rw [hss]
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖S f‖ := S.symm.toContinuousLinearMap.le_opNorm _
    rw [← one_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ hSinv_pos]
    simpa [mul_comm] using h1
  have hpert_f : n₁₂ ≤ C * n₁ + D * n₂ + M * ‖f‖ := hpert f
  have hpowA' : A' ^ (1 / q) =
      A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ * ((1 - α) / (1 + D)) := by
    dsimp [A']; rw [hlow_factor_eq]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA_pos.le (by positivity),
      ← Real.rpow_mul hSinv_pos.le, neg_mul, mul_one_div_cancel hq0.ne', Real.rpow_neg_one,
      ← Real.rpow_mul hlow_factor_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hpowB' : B' ^ (1 / q) =
      ((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) / (1 - D) := by
    dsimp [B']; rw [hupp_factor_eq]
    have hfac_nn : 0 ≤ ((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) /
        ((1 - D) * (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) := by positivity
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB_pos.le (by positivity),
      ← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul hfac_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hK_ne : B ^ (1 / q) * ‖S.toContinuousLinearMap‖ ≠ 0 := by positivity
    field_simp [h1mD_pos.ne', hK_ne]
  have hn₁_low' : A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖ ≤ n₁ := by
    calc A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖
        = A ^ (1 / q) * (‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖) := by ring
      _ ≤ A ^ (1 / q) * ‖S f‖ := mul_le_mul_of_nonneg_left hS_low (by positivity)
      _ ≤ n₁ := hn₁_low
  have hn₁_upp' : n₁ ≤ B ^ (1 / q) * ‖S.toContinuousLinearMap‖ * ‖f‖ := by
    calc n₁ ≤ B ^ (1 / q) * ‖S f‖ := hn₁_upp
      _ ≤ B ^ (1 / q) * (‖S.toContinuousLinearMap‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left hS_upp (by positivity)
      _ = B ^ (1 / q) * ‖S.toContinuousLinearMap‖ * ‖f‖ := by ring
  have hn₂_low_real : A' ^ (1 / q) * ‖f‖ ≤ n₂ := by
    have h1 : (1 - C) * n₁ - M * ‖f‖ ≤ (1 + D) * n₂ := by linarith [htri_μ, hpert_f]
    have h2 : (1 - C) * (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖) - M * ‖f‖ ≤
        (1 + D) * n₂ := by
      have hmul := mul_le_mul_of_nonneg_left hn₁_low' (sub_nonneg.mpr hC_lt.le)
      linarith
    have hK_ne : A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ ≠ 0 := by positivity
    have h3 : (1 + D) * (A' ^ (1 / q) * ‖f‖) =
        (1 - C) * (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖f‖) - M * ‖f‖ := by
      rw [hpowA']; dsimp [α]; field_simp [h1pD_pos.ne', hK_ne]; ring
    exact le_of_mul_le_mul_left (h3.symm ▸ h2) h1pD_pos
  have hn₂_upp_real : n₂ ≤ B' ^ (1 / q) * ‖f‖ := by
    have h1 : (1 - D) * n₂ ≤ (1 + C) * n₁ + M * ‖f‖ := by linarith [htri_lam, hpert_f]
    have h1C_nn : 0 ≤ 1 + C := by linarith
    have h2 : (1 - D) * n₂ ≤
        ((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) * ‖f‖ := by
      have hmul := mul_le_mul_of_nonneg_left hn₁_upp' h1C_nn
      linarith
    have h3 : (1 - D) * n₂ ≤ (1 - D) * (B' ^ (1 / q) * ‖f‖) := by
      rw [hpowB']
      calc (1 - D) * n₂
          ≤ ((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) * ‖f‖ := h2
        _ = (1 - D) * ((((1 + C) * B ^ (1 / q) * ‖S.toContinuousLinearMap‖ + M) /
              (1 - D)) * ‖f‖) := by
            field_simp [h1mD_pos.ne']
    exact le_of_mul_le_mul_left h3 h1mD_pos
  have hf_norm_eq : (eLpNorm f₀ (ENNReal.ofReal p) lam).toReal = ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf₀.coeFn_toLp]
  have hn₂_eq : n₂ = (eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν).toReal := by
    dsimp [n₂]; rw [hft_lam_eq]
  have hlow_pow : A' * (eLpNorm f₀ (ENNReal.ofReal p) lam).toReal ^ q ≤
      (eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν).toReal ^ q := by
    have hr := Real.rpow_le_rpow (by positivity) hn₂_low_real hq0.le
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hA'_pos.le,
      one_div_mul_cancel hq0.ne', Real.rpow_one, ← hf_norm_eq, hn₂_eq] at hr
    exact hr
  have hupp_pow : (eLpNorm (fourierTransform lam f₀) (ENNReal.ofReal q) ν).toReal ^ q ≤
      B' * (eLpNorm f₀ (ENNReal.ofReal p) lam).toReal ^ q := by
    have hr := Real.rpow_le_rpow hn₂_nn hn₂_upp_real hq0.le
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hB'_pos.le,
      one_div_mul_cancel hq0.ne', Real.rpow_one, ← hf_norm_eq, hn₂_eq] at hr
    exact hr
  refine ⟨hhat_lam, ?_, ?_⟩
  · rw [eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hf₀.eLpNorm_ne_top,
      eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hhat_lam.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hA'_pos.le]
    exact ENNReal.ofReal_le_ofReal hlow_pow
  · rw [eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hf₀.eLpNorm_ne_top,
      eLpNorm_rpow_eq_ofReal_toReal_rpow hq0.le hhat_lam.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hB'_pos.le]
    exact ENNReal.ofReal_le_ofReal hupp_pow

/-- **Repaired Theorem 4.7 (`thm4.7`, finite `ν` corollary)**: when `ν` is a finite Borel
measure on `Ĝ` and `G` is a `σ`-compact metrizable LCA group, `MemLp (fourierTransform lam (⇑f))`
holds automatically and does not need to be supplied separately. -/
theorem thm4_7_repaired_of_isFiniteMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] (hμ : μ ≠ 0) {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure ν] (hFrame : IsPQFrameMeasureWith p q A B μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    {C D M : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hsmall : max (C + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) D < 1)
    (hpert : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ≤
        C * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal +
        D * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal + M * ‖f‖) :
    IsPQFrameMeasureWith p q
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) *
        (1 - (C + D + M / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ q)
      (B * ‖S.toContinuousLinearMap‖ ^ q *
        (1 + (C + D + M / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ q)
      lam ν :=
  thm4_7_repaired hμ hFrame S hC0 hD0 hM0 hsmall
    (fun f ↦ memLp_fourierTransform_finite (isPQFrameMeasureWith_iff.1 hFrame).1 (Lp.memLp f))
    hpert

end Theorem47

/-! ### Corollary 4.8: Quadratic perturbation stability -/

section Corollary48

/-- **Corollary 4.8 (`cor4.8`)**: stability under the quadratic perturbation bound
`‖ft μ (S f) - ft lam f‖^2 ≤ C ‖ft μ (S f)‖^2 + 2 D ‖ft μ (S f)‖ ‖ft lam f‖ + M ‖ft lam f‖^2`
with `η := max C (max D M) < 1`, `μ ≠ 0`, and `MemLp (fourierTransform lam (⇑f))`.
Note: `0 ≤ η` follows automatically from `μ ≠ 0`, `hFrame`, and the perturbation bound, so
explicit non-negativity of `C, D, M` is not needed (generalizing the paper's `C, D, M ≥ 0`). -/
theorem cor4_8 {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {ν : Measure (PontryaginDual (Multiplicative G))}
    (hFrame : IsPQFrameMeasureWith p q A B μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    {C D M : ℝ} (hmax : max C (max D M) < 1)
    (hmem : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      MemLp (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν)
    (hpert : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ^ 2 ≤
        C * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal ^ 2 +
        2 * D * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal *
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal +
        M * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal ^ 2) :
    let η := max C (max D M)
    IsPQFrameMeasureWith p q
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) * ((1 - Real.sqrt η) / (1 + Real.sqrt η)) ^ q)
      (B * ‖S.toContinuousLinearMap‖ ^ q * ((1 + Real.sqrt η) / (1 - Real.sqrt η)) ^ q)
      lam ν := by
  intro η
  rcases isPQFrameMeasureWith_iff.1 hFrame with ⟨hp, hq, hA_pos, hAB, _⟩
  have hB_pos : 0 < B := hA_pos.trans_le hAB
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have _ : Nontrivial (Lp ℂ (ENNReal.ofReal p) μ) :=
    nontrivial_lp_of_ne_zero hμ (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  obtain ⟨hS_pos, hSinv_pos, _⟩ := norm_equiv_pos_of_nontrivial S
  have hC_le : C ≤ η := le_max_left _ _
  have hD_le : D ≤ η := (le_max_left D M).trans (le_max_right C _)
  have hM_le : M ≤ η := (le_max_right D M).trans (le_max_right C _)
  have hη_nn : 0 ≤ η := by
    obtain ⟨u, hu0⟩ := exists_ne (0 : Lp ℂ (ENNReal.ofReal p) μ)
    let f₀ : Lp ℂ (ENNReal.ofReal p) lam := S.symm u
    let n₁ := (eLpNorm (fourierTransform μ (⇑(S f₀))) (ENNReal.ofReal q) ν).toReal
    let n₂ := (eLpNorm (fourierTransform lam (⇑f₀)) (ENNReal.ofReal q) ν).toReal
    let n₁₂ := (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f₀)) γ -
      fourierTransform lam (⇑f₀) γ) (ENNReal.ofReal q) ν).toReal
    have hn₁_pos : 0 < n₁ := by
      have hlow := (eLpNorm_real_bounds_of_frame hFrame (Lp.memLp (S f₀))).1
      rw [← Lp.norm_def (S f₀)] at hlow
      have hSf₀ : S f₀ = u := S.apply_symm_apply u
      have hnorm_pos : 0 < ‖S f₀‖ := norm_pos_iff.mpr (by rw [hSf₀]; exact hu0)
      have hAq_pos : 0 < A ^ (1 / q) := Real.rpow_pos_of_pos hA_pos _
      exact lt_of_lt_of_le (mul_pos hAq_pos hnorm_pos) hlow
    have hn₂_nn : 0 ≤ n₂ := ENNReal.toReal_nonneg
    have hsum_sq_pos : 0 < (n₁ + n₂) ^ 2 := sq_pos_of_pos (by linarith)
    have hη_mul : 0 ≤ η * (n₁ + n₂) ^ 2 := by
      calc (0 : ℝ) ≤ n₁₂ ^ 2 := sq_nonneg n₁₂
        _ ≤ C * n₁ ^ 2 + 2 * D * n₁ * n₂ + M * n₂ ^ 2 := hpert f₀
        _ ≤ η * n₁ ^ 2 + 2 * η * n₁ * n₂ + η * n₂ ^ 2 := by gcongr
        _ = η * (n₁ + n₂) ^ 2 := by ring
    exact nonneg_of_mul_nonneg_left hη_mul hsum_sq_pos
  have hsq_nn : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
  have hsq_lt : Real.sqrt η < 1 := (Real.sqrt_lt' one_pos).mpr (hmax.trans_eq (one_pow 2).symm)
  have hsmall :
      max (Real.sqrt η + 0 / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹))
        (Real.sqrt η) < 1 := by
    rw [zero_div, add_zero, max_self]; exact hsq_lt
  have hlin : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ≤
        Real.sqrt η * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal +
        Real.sqrt η * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal +
        0 * ‖f‖ := fun f ↦ by
    let n₁ := (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal
    let n₂ := (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal
    let n₁₂ := (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
      fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal
    have hn₁ : 0 ≤ n₁ := ENNReal.toReal_nonneg
    have hn₂ : 0 ≤ n₂ := ENNReal.toReal_nonneg
    have hsq : n₁₂ ^ 2 ≤ (Real.sqrt η * (n₁ + n₂)) ^ 2 := by
      calc n₁₂ ^ 2 ≤ C * n₁ ^ 2 + 2 * D * n₁ * n₂ + M * n₂ ^ 2 := hpert f
        _ ≤ η * n₁ ^ 2 + 2 * η * n₁ * n₂ + η * n₂ ^ 2 := by gcongr
        _ = η * (n₁ + n₂) ^ 2 := by ring
        _ = (Real.sqrt η * (n₁ + n₂)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη_nn]
    have hr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq (mul_nonneg hsq_nn (add_nonneg hn₁ hn₂))]
      at hr
    linarith
  have hres := thm4_7_repaired hμ hFrame S hsq_nn hsq_nn le_rfl hsmall hmem hlin
  have h1p_ne : 1 + Real.sqrt η ≠ 0 := by linarith
  have h1m_ne : 1 - Real.sqrt η ≠ 0 := by linarith
  have hlow_eq :
      1 - (Real.sqrt η + Real.sqrt η +
        0 / (A ^ (1 / q) * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + Real.sqrt η) =
        (1 - Real.sqrt η) / (1 + Real.sqrt η) := by
    rw [zero_div, add_zero]; field_simp [h1p_ne]; ring
  have hupp_eq :
      1 + (Real.sqrt η + Real.sqrt η +
        0 / (B ^ (1 / q) * ‖S.toContinuousLinearMap‖)) / (1 - Real.sqrt η) =
        (1 + Real.sqrt η) / (1 - Real.sqrt η) := by
    rw [zero_div, add_zero]; field_simp [h1m_ne]; ring
  rwa [hlow_eq, hupp_eq] at hres

/-- **Corollary 4.8 (`cor4.8`, finite `ν` corollary)**: omits the explicit `MemLp` hypothesis
when `ν` is finite on a `σ`-compact metrizable LCA group. -/
theorem cor4_8_of_isFiniteMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] (hμ : μ ≠ 0) {ν : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure ν] (hFrame : IsPQFrameMeasureWith p q A B μ ν)
    (S : Lp ℂ (ENNReal.ofReal p) lam ≃L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    {C D M : ℝ} (hmax : max C (max D M) < 1)
    (hpert : ∀ f : Lp ℂ (ENNReal.ofReal p) lam,
      (eLpNorm (fun γ ↦ fourierTransform μ (⇑(S f)) γ -
        fourierTransform lam (⇑f) γ) (ENNReal.ofReal q) ν).toReal ^ 2 ≤
        C * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal ^ 2 +
        2 * D * (eLpNorm (fourierTransform μ (⇑(S f))) (ENNReal.ofReal q) ν).toReal *
          (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal +
        M * (eLpNorm (fourierTransform lam (⇑f)) (ENNReal.ofReal q) ν).toReal ^ 2) :
    let η := max C (max D M)
    IsPQFrameMeasureWith p q
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-q) * ((1 - Real.sqrt η) / (1 + Real.sqrt η)) ^ q)
      (B * ‖S.toContinuousLinearMap‖ ^ q * ((1 + Real.sqrt η) / (1 - Real.sqrt η)) ^ q)
      lam ν :=
  cor4_8 hμ hFrame S hmax
    (fun f ↦ memLp_fourierTransform_finite (isPQFrameMeasureWith_iff.1 hFrame).1 (Lp.memLp f))
    hpert

end Corollary48

end Papers.arxiv_2103_14993

