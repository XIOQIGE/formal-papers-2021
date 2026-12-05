module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2106_13307.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyson–Volterra Fundamental Solution and Appendix Cone-Matching Identities

This module defines the iterated Duhamel terms and Dyson–Volterra series `p(t, x, y)` for the
parabolic equation `∂ₜ p = (1/2) Δₓ p + v(x) p` with initial datum `p(0, x, y) = δ_y(x)` from
Section 2 (`\label{duh}`, `\label{II}`, `\label{apos1}`) of Koralov and Vainberg, *Global Limit
Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307`), establishes exponential
bounds, positivity, the Duhamel integral equation, and short-time comparison with `p₀`, and proves
the algebraic partial-fraction and Laplace matching identities in the Section 3 Appendix
(`\label{Att}`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped Convolution Nat

section DysonVolterraSeries

variable {d : ℕ}

/-- The `n`-th iterated Duhamel term `pₙ(t, x, y)` in the Dyson–Volterra expansion for
`∂ₜ p = (1/2) Δₓ p + v(x) p`. -/
def dysonTerm (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, t, x, y => p0 t (x - y)
  | n + 1, t, x, y =>
      ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y

/-- Zeroth iterated Duhamel term `p₀(t, x - y)`. -/
@[simp]
theorem dysonTerm_zero (v : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonTerm v 0 t x y = p0 t (x - y) :=
  rfl

/-- Inductive step for the iterated Duhamel terms. -/
@[simp]
theorem dysonTerm_succ (v : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonTerm v (n + 1) t x y =
      ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y :=
  rfl

private theorem measurable_p0_pair :
    Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) => p0 q.1 q.2 := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) => p0 q.1 q.2) =
      fun q => (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) := by
    ext q
    exact p0_eq q.1 q.2
  rw [heq]
  fun_prop

private theorem measurable_dysonTerm {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v) :
    ∀ n : ℕ, Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      dysonTerm v n q.1 q.2.1 q.2.2
  | 0 =>
      measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd))
  | n + 1 => by
      have ih := measurable_dysonTerm hv n
      let F : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ →
          EuclideanSpace ℝ (Fin d) → ℝ := fun qs z =>
        p0 (qs.1.1 - qs.2) (qs.1.2.1 - z) * v z * dysonTerm v n qs.2 z qs.1.2.2
      have hF : Measurable F.uncurry := by
        have h1 : Measurable fun p : ((ℝ × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) =>
            p0 (p.1.1.1 - p.1.2) (p.1.1.2.1 - p.2) :=
          measurable_p0_pair.comp
            ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk
              (measurable_fst.fst.snd.fst.sub measurable_snd))
        have h2 : Measurable fun p : ((ℝ × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) => v p.2 :=
          hv.comp measurable_snd
        have h3 : Measurable fun p : ((ℝ × EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) =>
            dysonTerm v n p.1.2 p.2 p.1.1.2.2 :=
          ih.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst.snd.snd))
        exact (h1.mul h2).mul h3
      have hIntZ : Measurable fun qs : (ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × ℝ => ∫ z, F qs z :=
        hF.stronglyMeasurable.integral_prod_right.measurable
      let Spos : Set ((ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
        {qs | 0 < qs.2 ∧ qs.2 ≤ qs.1.1}
      let Sneg : Set ((ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
        {qs | qs.1.1 < qs.2 ∧ qs.2 ≤ 0}
      have hSpos : MeasurableSet Spos :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
      have hSneg : MeasurableSet Sneg :=
        (measurableSet_lt measurable_fst.fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      let Ipos : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
        fun q s => Spos.indicator (fun qs => ∫ z, F qs z) (q, s)
      let Ineg : (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ :=
        fun q s => Sneg.indicator (fun qs => ∫ z, F qs z) (q, s)
      have hPos_uncurry : StronglyMeasurable (Function.uncurry Ipos) :=
        (hIntZ.indicator hSpos).stronglyMeasurable
      have hNeg_uncurry : StronglyMeasurable (Function.uncurry Ineg) :=
        (hIntZ.indicator hSneg).stronglyMeasurable
      have hPos : Measurable fun q => ∫ s, Ipos q s :=
        hPos_uncurry.integral_prod_right.measurable
      have hNeg : Measurable fun q => ∫ s, Ineg q s :=
        hNeg_uncurry.integral_prod_right.measurable
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          dysonTerm v (n + 1) q.1 q.2.1 q.2.2) = fun q => (∫ s, Ipos q s) - (∫ s, Ineg q s) := by
        ext q
        dsimp only [dysonTerm_succ, Ipos, Ineg]
        rcases le_total 0 q.1 with hq | hq
        · rw [intervalIntegral.integral_of_le hq, ← integral_indicator measurableSet_Ioc]
          have hzero : (∫ s, Sneg.indicator (fun qs => ∫ z, F qs z) (q, s)) = 0 := by
            have : (fun s => Sneg.indicator (fun qs => ∫ z, F qs z) (q, s)) = fun _ => 0 := by
              ext s
              simp only [Sneg, indicator_apply, mem_ofPred_eq, ite_eq_right_iff]
              intro ⟨h1, h2⟩
              linarith
            simp [this]
          rw [hzero, sub_zero]
          congr 1 with s
        · rw [intervalIntegral.integral_of_ge hq, ← integral_indicator measurableSet_Ioc]
          have hzero : (∫ s, Spos.indicator (fun qs => ∫ z, F qs z) (q, s)) = 0 := by
            have : (fun s => Spos.indicator (fun qs => ∫ z, F qs z) (q, s)) = fun _ => 0 := by
              ext s
              simp only [Spos, indicator_apply, mem_ofPred_eq, ite_eq_right_iff]
              intro ⟨h1, h2⟩
              linarith
            simp [this]
          rw [hzero, zero_sub]
          congr 1 with s
      rw [heq]
      exact hPos.sub hNeg

private theorem integral_p0_mul_p0 {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, p0 (t - s) (x - z) * p0 s (z - y)) = p0 t (x - y) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hconv := congr_fun (p0_convolution_p0 (d := d) hts hs) (x - y)
  have hts_add : t - s + s = t := sub_add_cancel t s
  rw [hts_add] at hconv
  rw [← hconv, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub : (fun z => p0 (t - s) (x - z) * p0 s (z - y)) =
      fun z => (fun u => p0 (t - s) u * p0 s ((x - y) - u)) (x - z) := by
    ext z
    simp only [sub_sub_sub_cancel_left]
  rw [hsub, integral_sub_left_eq_self (μ := volume)
    (fun u => p0 (t - s) u * p0 s ((x - y) - u)) x]

private theorem integrable_p0_mul_p0 {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z => p0 (t - s) (x - z) * p0 s (z - y) := by
  have ht : 0 < t := hs.trans hst
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_p0_mul_p0 hs hst]
  exact (p0_pos ht (x - y)).ne'

private theorem integrable_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem ae_Ioo_of_Ioc {t : ℝ} :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 < s ∧ s < t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume ({t} : Set ℝ) = 0 := measure_singleton t
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hsIoc
  exact ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 (by simpa using hs)⟩

private theorem ae_prod_Ioo_fst {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {t : ℝ} :
    ∀ᵐ p ∂((volume.restrict (Ioc 0 t)).prod ν), 0 < p.1 ∧ p.1 < t := by
  have hm : MeasurableSet {p : ℝ × α | 0 < p.1 ∧ p.1 < t} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact ae_Ioo_of_Ioc.mono fun _ hs => ae_of_all _ fun _ => hs

private theorem ae_prod_Ioo_snd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℝ} :
    ∀ᵐ p ∂(μ.prod (volume.restrict (Ioc 0 s))), 0 < p.2 ∧ p.2 < s := by
  have hm : MeasurableSet {p : α × ℝ | 0 < p.2 ∧ p.2 < s} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact ae_of_all _ fun _ => ae_Ioo_of_Ioc

/-- Pointwise factorial decay bound on the `n`-th iterated Duhamel term when `|v z| ≤ M`. -/
theorem abs_dysonTerm_le {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t) :
    ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      |dysonTerm v n t x y| ≤ (M * t) ^ n / (n ! : ℝ) * p0 t (x - y)
  | 0, x, y => by
      simp [abs_of_pos (p0_pos ht (x - y))]
  | n + 1, x, y => by
      rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le]
      let c : ℝ := M ^ (n + 1) * p0 t (x - y) / (n ! : ℝ)
      have hslice : ∀ s ∈ Ioo 0 t,
          |∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y| ≤ c * s ^ n := by
        intro s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hdom : ∀ z, ‖p0 (t - s) (x - z) * v z * dysonTerm v n s z y‖ ≤
            (M * ((M * s) ^ n / (n ! : ℝ))) * (p0 (t - s) (x - z) * p0 s (z - y)) := by
          intro z
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - z))]
          have hp1 : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts _).le
          have ih := abs_dysonTerm_le hv hM hvM hs.1 n z y
          have h1 : p0 (t - s) (x - z) * |v z| ≤ p0 (t - s) (x - z) * M :=
            mul_le_mul_of_nonneg_left (hvM z) hp1
          have h2 : p0 (t - s) (x - z) * |v z| * |dysonTerm v n s z y| ≤
              p0 (t - s) (x - z) * M * ((M * s) ^ n / (n ! : ℝ) * p0 s (z - y)) :=
            mul_le_mul h1 ih (abs_nonneg _) (mul_nonneg hp1 hM)
          linarith [show p0 (t - s) (x - z) * M * ((M * s) ^ n / (n ! : ℝ) * p0 s (z - y)) =
            (M * ((M * s) ^ n / (n ! : ℝ))) * (p0 (t - s) (x - z) * p0 s (z - y)) by ring]
        calc |∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y|
            = ‖∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, (M * ((M * s) ^ n / (n ! : ℝ))) * (p0 (t - s) (x - z) * p0 s (z - y)) :=
              norm_integral_le_of_norm_le
                ((integrable_p0_mul_p0 hs.1 hs.2 x y).const_mul _) (ae_of_all _ hdom)
          _ = (M * ((M * s) ^ n / (n ! : ℝ))) * p0 t (x - y) := by
              rw [integral_const_mul, integral_p0_mul_p0 hs.1 hs.2]
          _ = c * s ^ n := by
              dsimp only [c]
              rw [mul_pow]
              ring
      have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
          ‖∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y‖ ≤ c * s ^ n := by
        filter_upwards [ae_Ioo_of_Ioc] with s hs
        rw [Real.norm_eq_abs]
        exact hslice s hs
      have hint_pow : IntegrableOn (fun s : ℝ => c * s ^ n) (Ioc 0 t) :=
        ((continuous_const.mul (continuous_id.pow n)).integrableOn_Ioc)
      calc |∫ s in Ioc 0 t, ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y|
          = ‖∫ s in Ioc 0 t, ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v n s z y‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Ioc 0 t, c * s ^ n := norm_integral_le_of_norm_le hint_pow hae
        _ = c * ∫ s in (0 : ℝ)..t, s ^ n := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
        _ = c * (t ^ (n + 1) / (n + 1 : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
        _ = (M * t) ^ (n + 1) / ((n + 1)! : ℝ) * p0 t (x - y) := by
            dsimp only [c]
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
            field_simp

/-- Nonnegativity of all iterated Duhamel terms when `v ≥ 0`. -/
theorem dysonTerm_nonneg_of_nonneg {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv0 : ∀ z, 0 ≤ v z) {t : ℝ} (ht : 0 < t) :
    ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)), 0 ≤ dysonTerm v n t x y
  | 0, x, y => (p0_pos ht (x - y)).le
  | n + 1, x, y => by
      rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
      refine integral_nonneg fun z => ?_
      have hp : 0 ≤ p0 (t - s) (x - z) := by
        rw [p0_eq]
        have hts0 : 0 ≤ 2 * Real.pi * (t - s) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
        exact mul_nonneg (rpow_nonneg hts0 _) (Real.exp_nonneg _)
      exact mul_nonneg (mul_nonneg hp (hv0 z)) (dysonTerm_nonneg_of_nonneg hv0 hs.1 n z y)

/-- The Dyson–Volterra fundamental solution `p(t, x, y) = ∑' n, pₙ(t, x, y)` of
`∂ₜ p = (1/2) Δₓ p + v(x) p`. -/
def dysonKernel (v : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' n : ℕ, dysonTerm v n t x y

/-- Defining series expansion of `dysonKernel`. -/
theorem dysonKernel_def (v : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel v t x y = ∑' n : ℕ, dysonTerm v n t x y :=
  rfl

/-- Absolute summability of the Dyson–Volterra series for measurable bounded potentials. -/
theorem summable_dysonTerm {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun n : ℕ => dysonTerm v n t x y := by
  have hmaj : Summable fun n : ℕ => (M * t) ^ n / (n ! : ℝ) * p0 t (x - y) :=
    (Real.summable_pow_div_factorial (M * t)).mul_right (p0 t (x - y))
  exact Summable.of_norm_bounded hmaj fun n => by
    rw [Real.norm_eq_abs]
    exact abs_dysonTerm_le hv hM hvM ht n x y

/-- Exponential upper bound `|p(t, x, y)| ≤ exp(M t) p₀(t, x - y)` when `|v| ≤ M`. -/
theorem abs_dysonKernel_le_exp_mul_p0 {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |dysonKernel v t x y| ≤ Real.exp (M * t) * p0 t (x - y) := by
  have hsum := summable_dysonTerm hv hM hvM ht x y
  have hmaj : Summable fun n : ℕ => (M * t) ^ n / (n ! : ℝ) * p0 t (x - y) :=
    (Real.summable_pow_div_factorial (M * t)).mul_right (p0 t (x - y))
  calc |dysonKernel v t x y|
      = ‖∑' n : ℕ, dysonTerm v n t x y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖dysonTerm v n t x y‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (M * t) ^ n / (n ! : ℝ) * p0 t (x - y) :=
        hsum.norm.tsum_le_tsum (fun n => by
          rw [Real.norm_eq_abs]
          exact abs_dysonTerm_le hv hM hvM ht n x y) hmaj
    _ = (∑' n : ℕ, (M * t) ^ n / (n ! : ℝ)) * p0 t (x - y) := tsum_mul_right
    _ = Real.exp (M * t) * p0 t (x - y) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem integrable_p0_mul_p0_prod (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hmeas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y) :=
    (measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul
      (measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_Ioo_of_Ioc (t := t)] with s hs
    exact integrable_p0_mul_p0 hs.1 hs.2 x y
  · have hae : (fun s : ℝ => ∫ z, ‖p0 (t - s) (x - z) * p0 s (z - y)‖)
        =ᵐ[volume.restrict (Ioc 0 t)] fun _ => p0 t (x - y) := by
      filter_upwards [ae_Ioo_of_Ioc (t := t)] with s hs
      have hnonneg : ∀ z, ‖p0 (t - s) (x - z) * p0 s (z - y)‖ =
          p0 (t - s) (x - z) * p0 s (z - y) := fun z =>
        Real.norm_of_nonneg (mul_nonneg (p0_pos (sub_pos.mpr hs.2) _).le (p0_pos hs.1 _).le)
      simp_rw [hnonneg]
      exact integral_p0_mul_p0 hs.1 hs.2 x y
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun_ae hae.symm

private theorem integral_p0_mul_p0_prod {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ p : ℝ × EuclideanSpace ℝ (Fin d),
      p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y)
      ∂((volume.restrict (Ioc 0 t)).prod volume)) = t * p0 t (x - y) := by
  rw [integral_prod _ (integrable_p0_mul_p0_prod t x y)]
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      (∫ z, p0 (t - s) (x - z) * p0 s (z - y)) = p0 t (x - y) := by
    filter_upwards [ae_Ioo_of_Ioc (t := t)] with s hs
    exact integral_p0_mul_p0 hs.1 hs.2 x y
  rw [integral_congr_ae hae]
  simp [ht.le]

/-- The Duhamel integral equation (`\label{duh}`, `\label{II}`): for `t > 0`,
`p(t, x, y) = p₀(t, x - y) + ∫₀ᵗ ∫_{ℝᵈ} p₀(t - s, x - z) v(z) p(s, z, y) dz ds`. -/
theorem dysonKernel_eq_p0_add_duhamel {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel v t x y =
      p0 t (x - y) +
        ∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * v z * dysonKernel v s z y := by
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := (volume.restrict (Ioc 0 t)).prod volume
  let f : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n p =>
    p0 (t - p.1) (x - p.2) * v p.2 * dysonTerm v n p.1 p.2 y
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
    p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y)
  have hg_int : Integrable g μ := integrable_p0_mul_p0_prod t x y
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    ((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
      ((measurable_dysonTerm hv n).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hf_bound : ∀ n, ∀ᵐ p ∂μ, ‖f n p‖ ≤ (M ^ (n + 1) * t ^ n / (n ! : ℝ)) * g p := by
    intro n
    filter_upwards [ae_prod_Ioo_fst] with p hp
    have hts : 0 < t - p.1 := sub_pos.mpr hp.2
    have hp1 : 0 ≤ p0 (t - p.1) (x - p.2) := (p0_pos hts _).le
    have hp2 : 0 ≤ p0 p.1 (p.2 - y) := (p0_pos hp.1 _).le
    have ih := abs_dysonTerm_le hv hM hvM hp.1 n p.2 y
    have hsn : p.1 ^ n ≤ t ^ n := pow_le_pow_left₀ hp.1.le hp.2.le n
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - p.2))]
    have h1 : p0 (t - p.1) (x - p.2) * |v p.2| ≤ p0 (t - p.1) (x - p.2) * M :=
      mul_le_mul_of_nonneg_left (hvM p.2) hp1
    have h2 : p0 (t - p.1) (x - p.2) * |v p.2| * |dysonTerm v n p.1 p.2 y| ≤
        (M ^ (n + 1) * p.1 ^ n / (n ! : ℝ)) * (p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y)) := by
      have h2' := mul_le_mul h1 ih (abs_nonneg _) (mul_nonneg hp1 hM)
      linarith [show p0 (t - p.1) (x - p.2) * M *
        ((M * p.1) ^ n / (n ! : ℝ) * p0 p.1 (p.2 - y)) =
        (M ^ (n + 1) * p.1 ^ n / (n ! : ℝ)) *
          (p0 (t - p.1) (x - p.2) * p0 p.1 (p.2 - y)) by rw [mul_pow]; ring]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp1 hp2))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsn (pow_nonneg hM (n + 1))) (Nat.cast_nonneg _)
  have hf_int : ∀ n, Integrable (f n) μ := fun n =>
    (hg_int.const_mul _).mono' (hf_meas n).aestronglyMeasurable (hf_bound n)
  have hf_norm_sum : Summable fun n : ℕ => ∫ p, ‖f n p‖ ∂μ := by
    have hmaj : Summable fun n : ℕ =>
        (M ^ (n + 1) * t ^ n / (n ! : ℝ)) * (t * p0 t (x - y)) := by
      have : (fun n : ℕ => (M ^ (n + 1) * t ^ n / (n ! : ℝ)) * (t * p0 t (x - y))) =
          fun n => ((M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) := by
        ext n
        rw [mul_pow]
        ring
      rw [this]
      exact (Real.summable_pow_div_factorial (M * t)).mul_right _
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hmaj
    calc ∫ p, ‖f n p‖ ∂μ ≤ ∫ p, (M ^ (n + 1) * t ^ n / (n ! : ℝ)) * g p ∂μ :=
          integral_mono_ae (hf_int n).norm (hg_int.const_mul _) (hf_bound n)
      _ = (M ^ (n + 1) * t ^ n / (n ! : ℝ)) * (t * p0 t (x - y)) := by
          rw [integral_const_mul, integral_p0_mul_p0_prod ht x y]
  have hsum_int : Integrable (fun p => ∑' n, f n p) μ := by
    have hdom : ∀ᵐ p ∂μ, ‖∑' n, f n p‖ ≤ M * Real.exp (M * t) * g p := by
      filter_upwards [ae_prod_Ioo_fst] with p hp
      have hts : 0 < t - p.1 := sub_pos.mpr hp.2
      have hp1 : 0 ≤ p0 (t - p.1) (x - p.2) := (p0_pos hts _).le
      have hp2 : 0 ≤ p0 p.1 (p.2 - y) := (p0_pos hp.1 _).le
      have hsum_p : (∑' n, f n p) = p0 (t - p.1) (x - p.2) * v p.2 * dysonKernel v p.1 p.2 y := by
        dsimp only [f, dysonKernel]
        rw [tsum_mul_left]
      rw [hsum_p, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - p.2))]
      have hk := abs_dysonKernel_le_exp_mul_p0 hv hM hvM hp.1 p.2 y
      have hexp_le : Real.exp (M * p.1) ≤ Real.exp (M * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2.le hM)
      have h1 : p0 (t - p.1) (x - p.2) * |v p.2| ≤ p0 (t - p.1) (x - p.2) * M :=
        mul_le_mul_of_nonneg_left (hvM p.2) hp1
      have h2 : p0 (t - p.1) (x - p.2) * |v p.2| * |dysonKernel v p.1 p.2 y| ≤
          p0 (t - p.1) (x - p.2) * M * (Real.exp (M * p.1) * p0 p.1 (p.2 - y)) :=
        mul_le_mul h1 hk (abs_nonneg _) (mul_nonneg hp1 hM)
      have h3 : Real.exp (M * p.1) * p0 p.1 (p.2 - y) ≤ Real.exp (M * t) * p0 p.1 (p.2 - y) :=
        mul_le_mul_of_nonneg_right hexp_le hp2
      have h4 : p0 (t - p.1) (x - p.2) * M * (Real.exp (M * p.1) * p0 p.1 (p.2 - y)) ≤
          p0 (t - p.1) (x - p.2) * M * (Real.exp (M * t) * p0 p.1 (p.2 - y)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hp1 hM)
      linarith [show p0 (t - p.1) (x - p.2) * M * (Real.exp (M * t) * p0 p.1 (p.2 - y)) =
        M * Real.exp (M * t) * g p by dsimp only [g]; ring]
    refine (hg_int.const_mul _).mono' ?_ hdom
    exact AEMeasurable.aestronglyMeasurable
      (AEMeasurable.tsum fun n => (hf_meas n).aemeasurable)
  have hterm : ∀ n, dysonTerm v (n + 1) t x y = ∫ p, f n p ∂μ := by
    intro n
    rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le, integral_prod _ (hf_int n)]
  rw [dysonKernel_def, (summable_dysonTerm hv hM hvM ht x y).tsum_eq_zero_add, dysonTerm_zero]
  congr 1
  simp_rw [hterm]
  rw [integral_tsum_of_summable_integral_norm hf_int hf_norm_sum, integral_prod _ hsum_int,
    intervalIntegral.integral_of_le ht.le]
  congr 1 with s
  congr 1 with z
  dsimp only [f, dysonKernel]
  rw [tsum_mul_left]

private theorem integral_Ioc_integral_Ioc_swap {t : ℝ}
    {G : ℝ → ℝ → ℝ} (hG : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) :
    (∫ s in Ioc 0 t, ∫ u in Ioc 0 s, G s u) =
      ∫ u in Ioc 0 t, ∫ s in Ioc u t, G s u := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have h1 : (∫ s in Ioc 0 t, ∫ u in Ioc 0 s, G s u) =
      ∫ p, S.indicator (Function.uncurry G) p
        ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [integral_prod _ (hG.indicator hS)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioc 0 s
    · have hut : u ∈ Ioc 0 t := ⟨hu.1, hu.2.trans hs.2⟩
      have hSmem : (s, u) ∈ S := hu.2
      simp [hu, hut, hSmem, Function.uncurry_apply_pair]
    · by_cases hut : u ∈ Ioc 0 t
      · have hSmem : (s, u) ∉ S := fun h => hu ⟨hut.1, h⟩
        simp [hu, hut, hSmem]
      · simp [hu, hut]
  have h2 : (∫ u in Ioc 0 t, ∫ s in Ioc u t, G s u) =
      ∫ p, S.indicator (Function.uncurry G) p
        ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [integral_prod_symm _ (hG.indicator hS)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with s hne
    have hne' : s ≠ u := by simpa using hne
    by_cases hs : s ∈ Ioc u t
    · have hst : s ∈ Ioc 0 t := ⟨hu.1.trans hs.1, hs.2⟩
      have hSmem : (s, u) ∈ S := hs.1.le
      simp [hs, hst, hSmem, Function.uncurry_apply_pair]
    · by_cases hst : s ∈ Ioc 0 t
      · have hSmem : (s, u) ∉ S := fun h => hs ⟨lt_of_le_of_ne h hne'.symm, hst.2⟩
        simp [hs, hst, hSmem]
      · simp [hs, hst]
  rw [h1, h2]

private theorem integral_p0_mul_dysonTerm_succ {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Measurable v) {M t s : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (hs : 0 < s) (hst : s < t) (r : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, p0 (t - s) (x - z) * dysonTerm v (r + 1) s z y) =
      ∫ u in Ioc 0 s, ∫ w, p0 (t - u) (x - w) * v w * dysonTerm v r u w y := by
  have hts : 0 < t - s := sub_pos.mpr hst
  let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := volume.prod (volume.restrict (Ioc 0 s))
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun zu =>
    p0 (t - s) (x - zu.1) * ∫ w, p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y
  have hH_meas : Measurable H := by
    have h1 : Measurable fun zu : EuclideanSpace ℝ (Fin d) × ℝ => p0 (t - s) (x - zu.1) :=
      measurable_p0_pair.comp (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have h2 : Measurable fun zuw : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        EuclideanSpace ℝ (Fin d) =>
        p0 (s - zuw.1.2) (zuw.1.1 - zuw.2) * v zuw.2 * dysonTerm v r zuw.1.2 zuw.2 y :=
      ((measurable_p0_pair.comp ((measurable_const.sub measurable_fst.snd).prodMk
        (measurable_fst.fst.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
        ((measurable_dysonTerm hv r).comp
          (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const)))
    exact h1.mul h2.stronglyMeasurable.integral_prod_right.measurable
  have hH_int : Integrable H ν := by
    let B : ℝ := M ^ (r + 1) * s ^ r / (r ! : ℝ)
    let G0 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun zu =>
      B * (p0 (t - s) (x - zu.1) * p0 s (zu.1 - y))
    have hG0_meas : Measurable G0 :=
      measurable_const.mul ((measurable_p0_pair.comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
        (measurable_p0_pair.comp
          (measurable_const.prodMk (measurable_fst.sub measurable_const))))
    have hG0_int : Integrable G0 ν := by
      rw [integrable_prod_iff hG0_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun z => integrableOn_const
        (C := B * (p0 (t - s) (x - z) * p0 s (z - y))) (hs := measure_Ioc_lt_top.ne), ?_⟩
      have : (fun z => ∫ u in Ioc 0 s, ‖G0 (z, u)‖) =
          fun z => (B * s) * (p0 (t - s) (x - z) * p0 s (z - y)) := by
        ext z
        have hnn : ∀ u, 0 ≤ G0 (z, u) := fun _ => by
          dsimp only [G0, B]
          have hps : 0 ≤ p0 s (z - y) := (p0_pos hs (z - y)).le
          have hpts : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts (x - z)).le
          positivity
        simp_rw [fun u => Real.norm_of_nonneg (hnn u)]
        dsimp only [G0]
        simp [measureReal_def, Real.volume_Ioc, hs.le]
        ring
      rw [this]
      exact (integrable_p0_mul_p0 hs hst x y).const_mul _
    refine hG0_int.mono' hH_meas.aestronglyMeasurable ?_
    filter_upwards [ae_prod_Ioo_snd] with zu hu
    dsimp only [H, G0, B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos hts (x - zu.1))]
    have hp1 : 0 ≤ p0 (t - s) (x - zu.1) := (p0_pos hts _).le
    have hp2 : 0 ≤ p0 s (zu.1 - y) := (p0_pos hs _).le
    have hinner : |∫ w, p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y| ≤
        (M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) * p0 s (zu.1 - y) := by
      have hdw : ∀ w, ‖p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y‖ ≤
          (M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) *
            (p0 (s - zu.2) (zu.1 - w) * p0 zu.2 (w - y)) := by
        intro w
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (p0_pos (sub_pos.mpr hu.2) (zu.1 - w))]
        have hpw : 0 ≤ p0 (s - zu.2) (zu.1 - w) := (p0_pos (sub_pos.mpr hu.2) _).le
        have ih := abs_dysonTerm_le hv hM hvM hu.1 r w y
        have h1 : p0 (s - zu.2) (zu.1 - w) * |v w| ≤ p0 (s - zu.2) (zu.1 - w) * M :=
          mul_le_mul_of_nonneg_left (hvM w) hpw
        have h2 := mul_le_mul h1 ih (abs_nonneg _) (mul_nonneg hpw hM)
        linarith [show p0 (s - zu.2) (zu.1 - w) * M *
          ((M * zu.2) ^ r / (r ! : ℝ) * p0 zu.2 (w - y)) =
          (M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) *
            (p0 (s - zu.2) (zu.1 - w) * p0 zu.2 (w - y)) by rw [mul_pow]; ring]
      calc |∫ w, p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y|
          = ‖∫ w, p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ w, (M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) *
              (p0 (s - zu.2) (zu.1 - w) * p0 zu.2 (w - y)) :=
            norm_integral_le_of_norm_le
              ((integrable_p0_mul_p0 hu.1 hu.2 zu.1 y).const_mul _) (ae_of_all _ hdw)
        _ = (M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) * p0 s (zu.1 - y) := by
            rw [integral_const_mul, integral_p0_mul_p0 hu.1 hu.2]
    have hur : zu.2 ^ r ≤ s ^ r := pow_le_pow_left₀ hu.1.le hu.2.le r
    calc p0 (t - s) (x - zu.1) *
          |∫ w, p0 (s - zu.2) (zu.1 - w) * v w * dysonTerm v r zu.2 w y|
        ≤ p0 (t - s) (x - zu.1) *
            ((M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ)) * p0 s (zu.1 - y)) :=
          mul_le_mul_of_nonneg_left hinner hp1
      _ ≤ (M ^ (r + 1) * s ^ r / (r ! : ℝ)) *
            (p0 (t - s) (x - zu.1) * p0 s (zu.1 - y)) := by
          have hb : M ^ (r + 1) * zu.2 ^ r / (r ! : ℝ) ≤ M ^ (r + 1) * s ^ r / (r ! : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hur (pow_nonneg hM (r + 1))) (Nat.cast_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hb hp2
          have hmul2 := mul_le_mul_of_nonneg_left hmul hp1
          linarith [show p0 (t - s) (x - zu.1) *
            (M ^ (r + 1) * s ^ r / (r ! : ℝ) * p0 s (zu.1 - y)) =
            (M ^ (r + 1) * s ^ r / (r ! : ℝ)) *
              (p0 (t - s) (x - zu.1) * p0 s (zu.1 - y)) by ring]
  have hrewrite : (fun z => p0 (t - s) (x - z) * dysonTerm v (r + 1) s z y) =
      fun z => ∫ u in Ioc 0 s, H (z, u) := by
    ext z
    dsimp only [H]
    rw [dysonTerm_succ, intervalIntegral.integral_of_le hs.le, integral_const_mul]
  rw [hrewrite, ← integral_prod _ hH_int, integral_prod_symm _ hH_int]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hnull : volume ({s} : Set ℝ) = 0 := measure_singleton s
  filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu huIoc
  have hus : u < s := lt_of_le_of_ne huIoc.2 (by simpa using hu)
  have hut : u < t := hus.trans hst
  have hts_eq : t - s = (t - u) - (s - u) := by ring
  let μzw : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun zw =>
    p0 (t - s) (x - zw.1) * (p0 (s - u) (zw.1 - zw.2) * v zw.2 * dysonTerm v r u zw.2 y)
  have hK_meas : Measurable K := by
    have hk1 : Measurable fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        p0 (t - s) (x - zw.1) :=
      measurable_p0_pair.comp (measurable_const.prodMk (measurable_const.sub measurable_fst))
    have hk2 : Measurable fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        p0 (s - u) (zw.1 - zw.2) :=
      measurable_p0_pair.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
    have hk3 : Measurable fun zw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        dysonTerm v r u zw.2 y :=
      (measurable_dysonTerm hv r).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_const))
    exact hk1.mul ((hk2.mul (hv.comp measurable_snd)).mul hk3)
  have hK_int : Integrable K μzw := by
    let B : ℝ := M ^ (r + 1) * u ^ r / (r ! : ℝ)
    let K0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun zw =>
      B * (p0 (t - s) (x - zw.1) * p0 (s - u) (zw.1 - zw.2) * p0 u (zw.2 - y))
    have hK0_meas : Measurable K0 :=
      measurable_const.mul (((measurable_p0_pair.comp
        (measurable_const.prodMk (measurable_const.sub measurable_fst))).mul
        (measurable_p0_pair.comp (measurable_const.prodMk
          (measurable_fst.sub measurable_snd)))).mul
        (measurable_p0_pair.comp
          (measurable_const.prodMk (measurable_snd.sub measurable_const))))
    have hK0_int : Integrable K0 μzw := by
      rw [integrable_prod_iff' hK0_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun w => ?_, ?_⟩
      · have : (fun z => K0 (z, w)) =
            fun z => (B * p0 u (w - y)) *
              (p0 ((t - u) - (s - u)) (x - z) * p0 (s - u) (z - w)) := by
          ext z
          dsimp only [K0]
          rw [← hts_eq]
          ring
        rw [this]
        exact (integrable_p0_mul_p0
          (sub_pos.mpr hus) (sub_lt_sub_right hst u) x w).const_mul _
      · have : (fun w => ∫ z, ‖K0 (z, w)‖) =
            fun w => B * (p0 (t - u) (x - w) * p0 u (w - y)) := by
          ext w
          have hnn : ∀ z, ‖K0 (z, w)‖ =
              (B * p0 u (w - y)) * (p0 ((t - u) - (s - u)) (x - z) * p0 (s - u) (z - w)) := by
            intro z
            rw [Real.norm_of_nonneg]
            · dsimp only [K0]
              rw [← hts_eq]
              ring
            · have hB_nn : 0 ≤ B := div_nonneg
                (mul_nonneg (pow_nonneg hM _) (pow_nonneg huIoc.1.le _)) (Nat.cast_nonneg _)
              have := (p0_pos (sub_pos.mpr hst) (x - z)).le
              have := (p0_pos (sub_pos.mpr hus) (z - w)).le
              have := (p0_pos huIoc.1 (w - y)).le
              dsimp only [K0]
              positivity
          simp_rw [hnn]
          rw [integral_const_mul,
            integral_p0_mul_p0 (sub_pos.mpr hus) (sub_lt_sub_right hst u) x w]
          ring
        rw [this]
        exact (integrable_p0_mul_p0 huIoc.1 hut x y).const_mul _
    refine hK0_int.mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun zw => ?_)
    dsimp only [K, K0, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (p0_pos (sub_pos.mpr hst) _),
      abs_of_pos (p0_pos (sub_pos.mpr hus) _)]
    have hp1 := (p0_pos (sub_pos.mpr hst) (x - zw.1)).le
    have hp2 := (p0_pos (sub_pos.mpr hus) (zw.1 - zw.2)).le
    have ih := abs_dysonTerm_le hv hM hvM huIoc.1 r zw.2 y
    have h1 : p0 (s - u) (zw.1 - zw.2) * |v zw.2| ≤ p0 (s - u) (zw.1 - zw.2) * M :=
      mul_le_mul_of_nonneg_left (hvM zw.2) hp2
    have h2 := mul_le_mul h1 ih (abs_nonneg _) (mul_nonneg hp2 hM)
    have h3 := mul_le_mul_of_nonneg_left h2 hp1
    linarith [show p0 (t - s) (x - zw.1) * (p0 (s - u) (zw.1 - zw.2) * M *
      ((M * u) ^ r / (r ! : ℝ) * p0 u (zw.2 - y))) =
      M ^ (r + 1) * u ^ r / (r ! : ℝ) *
        (p0 (t - s) (x - zw.1) * p0 (s - u) (zw.1 - zw.2) * p0 u (zw.2 - y)) by
      rw [mul_pow]; ring]
  have h1 : (∫ z, H (z, u)) = ∫ zw, K zw ∂μzw := by
    rw [integral_prod _ hK_int]
    congr 1 with z
    dsimp only [H, K]
    rw [integral_const_mul]
  rw [h1, integral_prod_symm _ hK_int]
  congr 1 with w
  have h2 : (fun z => K (z, w)) =
      fun z => (v w * dysonTerm v r u w y) *
        (p0 ((t - u) - (s - u)) (x - z) * p0 (s - u) (z - w)) := by
    ext z
    dsimp only [K]
    rw [← hts_eq]
    ring
  rw [h2, integral_const_mul,
    integral_p0_mul_p0 (sub_pos.mpr hus) (sub_lt_sub_right hst u) x w]
  ring

private theorem dysonTerm_add_const {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (c : ℝ) :
    ∀ (n : ℕ) (t : ℝ) (_ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)),
      dysonTerm (fun z => v z + c) n t x y =
        ∑ k ∈ Finset.range (n + 1), ((c * t) ^ k / (k ! : ℝ)) * dysonTerm v (n - k) t x y
  | 0, _, _, x, y => by simp
  | n + 1, t, ht, x, y => by
      let vc : EuclideanSpace ℝ (Fin d) → ℝ := fun z => v z + c
      let F : ℕ → ℝ → ℝ := fun m s =>
        ∫ z, p0 (t - s) (x - z) * v z * dysonTerm v m s z y
      have hF_meas : ∀ m, Measurable (F m) := fun m => by
        have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
            p0 (t - p.1) (x - p.2) * v p.2 * dysonTerm v m p.1 p.2 y :=
          ((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).mul (hv.comp measurable_snd)).mul
            ((measurable_dysonTerm hv m).comp
              (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
        exact h1.stronglyMeasurable.integral_prod_right.measurable
      have hF_int : ∀ m, IntegrableOn (F m) (Ioc 0 t) := by
        intro m
        let B : ℝ := M ^ (m + 1) * t ^ m / (m ! : ℝ) * p0 t (x - y)
        refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
          (hF_meas m).aestronglyMeasurable ?_
        filter_upwards [ae_Ioo_of_Ioc (t := t)] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hdom : ∀ z, ‖p0 (t - s) (x - z) * v z * dysonTerm v m s z y‖ ≤
            (M ^ (m + 1) * s ^ m / (m ! : ℝ)) * (p0 (t - s) (x - z) * p0 s (z - y)) := by
          intro z
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - z))]
          have hpz : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts _).le
          have ih := abs_dysonTerm_le hv hM hvM hs.1 m z y
          have h1 : p0 (t - s) (x - z) * |v z| ≤ p0 (t - s) (x - z) * M :=
            mul_le_mul_of_nonneg_left (hvM z) hpz
          have h2 := mul_le_mul h1 ih (abs_nonneg _) (mul_nonneg hpz hM)
          linarith [show p0 (t - s) (x - z) * M * ((M * s) ^ m / (m ! : ℝ) * p0 s (z - y)) =
            (M ^ (m + 1) * s ^ m / (m ! : ℝ)) * (p0 (t - s) (x - z) * p0 s (z - y)) by
            rw [mul_pow]; ring]
        rw [Real.norm_eq_abs]
        calc |F m s| = ‖F m s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, (M ^ (m + 1) * s ^ m / (m ! : ℝ)) * (p0 (t - s) (x - z) * p0 s (z - y)) :=
              norm_integral_le_of_norm_le
                ((integrable_p0_mul_p0 hs.1 hs.2 x y).const_mul _) (ae_of_all _ hdom)
          _ = (M ^ (m + 1) * s ^ m / (m ! : ℝ)) * p0 t (x - y) := by
              rw [integral_const_mul, integral_p0_mul_p0 hs.1 hs.2]
          _ ≤ B := by
              dsimp only [B]
              have hsn : s ^ m ≤ t ^ m := pow_le_pow_left₀ hs.1.le hs.2.le m
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsn (pow_nonneg hM (m + 1))) (Nat.cast_nonneg _))
                (p0_pos ht _).le
      have hF_eval : ∀ m, (∫ s in Ioc 0 t, F m s) = dysonTerm v (m + 1) t x y := fun m => by
        rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le]
      rw [dysonTerm_succ, intervalIntegral.integral_of_le ht.le]
      have hae_outer : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
          (∫ z, p0 (t - s) (x - z) * vc z * dysonTerm vc n s z y) =
            (∑ k ∈ Finset.range (n + 1), ((c * s) ^ k / (k ! : ℝ)) * F (n - k) s) +
            (∑ k ∈ Finset.range n,
              c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) +
            c * ((c * s) ^ n / (n ! : ℝ)) * p0 t (x - y) := by
        filter_upwards [ae_Ioo_of_Ioc (t := t)] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have ih := dysonTerm_add_const hv hM hvM c n s hs.1
        have hsplit : (fun z => p0 (t - s) (x - z) * vc z * dysonTerm vc n s z y) =
            fun z =>
              (∑ k ∈ Finset.range (n + 1),
                ((c * s) ^ k / (k ! : ℝ)) *
                  (p0 (t - s) (x - z) * v z * dysonTerm v (n - k) s z y)) +
              (∑ k ∈ Finset.range (n + 1),
                ((c * s) ^ k / (k ! : ℝ)) *
                  (p0 (t - s) (x - z) * c * dysonTerm v (n - k) s z y)) := by
          ext z
          rw [ih z y]
          dsimp only [vc]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        have hint_v_k : ∀ k ∈ Finset.range (n + 1),
            Integrable fun z => ((c * s) ^ k / (k ! : ℝ)) *
              (p0 (t - s) (x - z) * v z * dysonTerm v (n - k) s z y) := by
          intro k _
          have hmz : Measurable fun z =>
              p0 (t - s) (x - z) * v z * dysonTerm v (n - k) s z y :=
            ((measurable_p0_pair.comp (measurable_const.prodMk
              (measurable_const.sub measurable_id))).mul hv).mul
              ((measurable_dysonTerm hv (n - k)).comp
                (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
          let Ck : ℝ := |(c * s) ^ k / (k ! : ℝ)| * M * ((M * s) ^ (n - k) / ((n - k)! : ℝ))
          refine ((integrable_p0_mul_p0 hs.1 hs.2 x y).const_mul Ck).mono'
            (hmz.const_mul _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - z))]
          have hpz : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts _).le
          have ihk := abs_dysonTerm_le hv hM hvM hs.1 (n - k) z y
          have h1 : p0 (t - s) (x - z) * |v z| ≤ p0 (t - s) (x - z) * M :=
            mul_le_mul_of_nonneg_left (hvM z) hpz
          have h2 := mul_le_mul h1 ihk (abs_nonneg _) (mul_nonneg hpz hM)
          have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ((c * s) ^ k / (k ! : ℝ)))
          dsimp only [Ck]
          linarith [show |(c * s) ^ k / (k ! : ℝ)| *
            (p0 (t - s) (x - z) * M *
              ((M * s) ^ (n - k) / ((n - k)! : ℝ) * p0 s (z - y))) =
            (|(c * s) ^ k / (k ! : ℝ)| * M * ((M * s) ^ (n - k) / ((n - k)! : ℝ))) *
              (p0 (t - s) (x - z) * p0 s (z - y)) by ring]
        have hint_c_k : ∀ k ∈ Finset.range (n + 1),
            Integrable fun z => ((c * s) ^ k / (k ! : ℝ)) *
              (p0 (t - s) (x - z) * c * dysonTerm v (n - k) s z y) := by
          intro k _
          have hmz : Measurable fun z =>
              p0 (t - s) (x - z) * c * dysonTerm v (n - k) s z y :=
            ((measurable_p0_pair.comp (measurable_const.prodMk
              (measurable_const.sub measurable_id))).mul measurable_const).mul
              ((measurable_dysonTerm hv (n - k)).comp
                (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
          let Ck : ℝ := |(c * s) ^ k / (k ! : ℝ)| * |c| * ((M * s) ^ (n - k) / ((n - k)! : ℝ))
          refine ((integrable_p0_mul_p0 hs.1 hs.2 x y).const_mul Ck).mono'
            (hmz.const_mul _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (p0_pos hts (x - z))]
          have hpz : 0 ≤ p0 (t - s) (x - z) := (p0_pos hts _).le
          have ihk := abs_dysonTerm_le hv hM hvM hs.1 (n - k) z y
          have h2 := mul_le_mul_of_nonneg_left ihk (mul_nonneg hpz (abs_nonneg c))
          have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ((c * s) ^ k / (k ! : ℝ)))
          dsimp only [Ck]
          linarith [show |(c * s) ^ k / (k ! : ℝ)| *
            (p0 (t - s) (x - z) * |c| *
              ((M * s) ^ (n - k) / ((n - k)! : ℝ) * p0 s (z - y))) =
            (|(c * s) ^ k / (k ! : ℝ)| * |c| * ((M * s) ^ (n - k) / ((n - k)! : ℝ))) *
              (p0 (t - s) (x - z) * p0 s (z - y)) by ring]
        rw [hsplit, integral_add (integrable_sum_finset _ hint_v_k)
          (integrable_sum_finset _ hint_c_k),
          integral_sum_finset _ hint_v_k, integral_sum_finset _ hint_c_k]
        simp_rw [integral_const_mul, Finset.sum_range_succ, Nat.sub_self]
        have hlast : (∫ z, p0 (t - s) (x - z) * c * dysonTerm v 0 s z y) = c * p0 t (x - y) := by
          simp_rw [dysonTerm_zero]
          have : (fun z => p0 (t - s) (x - z) * c * p0 s (z - y)) =
              fun z => c * (p0 (t - s) (x - z) * p0 s (z - y)) := by ext z; ring
          rw [this, integral_const_mul, integral_p0_mul_p0 hs.1 hs.2]
        rw [hlast]
        have hmid : (∑ k ∈ Finset.range n, ((c * s) ^ k / (k ! : ℝ)) *
              ∫ z, p0 (t - s) (x - z) * c * dysonTerm v (n - k) s z y) =
            ∑ k ∈ Finset.range n,
              c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k < n := Finset.mem_range.mp hk
          have hsub : n - k = (n - 1 - k) + 1 := by omega
          rw [hsub]
          have hpull : (∫ z, p0 (t - s) (x - z) * c * dysonTerm v ((n - 1 - k) + 1) s z y) =
              c * ∫ z, p0 (t - s) (x - z) * dysonTerm v ((n - 1 - k) + 1) s z y := by
            rw [← integral_const_mul]
            congr 1 with z
            ring
          rw [hpull, integral_p0_mul_dysonTerm_succ hv hM hvM hs.1 hs.2 (n - 1 - k) x y]
          dsimp only [F]
          ring
        rw [hmid]
        dsimp only [F]
        ring
      rw [integral_congr_ae hae_outer]
      have hint_k1 : ∀ k ∈ Finset.range (n + 1), IntegrableOn
          (fun s => ((c * s) ^ k / (k ! : ℝ)) * F (n - k) s) (Ioc 0 t) := by
        intro k _
        have hcont : Continuous fun s => (c * s) ^ k / (k ! : ℝ) := by fun_prop
        obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
          (hcont.norm.continuousOn (s := Icc 0 t))
        refine (hF_int (n - k)).bdd_mul (c := B) hcont.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
            hB ⟨s, Ioc_subset_Icc_self hs, rfl⟩)
      have hint_prim : ∀ m, ContinuousOn (fun s => ∫ u in Ioc 0 s, F m u) (Icc 0 t) := fun m =>
        intervalIntegral.continuousOn_primitive ((hF_int m).congr_set_ae Ioc_ae_eq_Icc.symm)
      have hint_k2 : ∀ k ∈ Finset.range n, IntegrableOn (fun s =>
          c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) (Ioc 0 t) := by
        intro k _
        have hcont : ContinuousOn (fun s =>
            c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) (Icc 0 t) :=
          (continuous_const.mul
            (((continuous_const.mul continuous_id).pow k).div_const _)).continuousOn.mul
            (hint_prim (n - 1 - k))
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_part1 := integrable_sum_finset _ hint_k1
      have hint_part2 := integrable_sum_finset _ hint_k2
      have hadd12 : IntegrableOn (fun s =>
          (∑ k ∈ Finset.range (n + 1), ((c * s) ^ k / (k ! : ℝ)) * F (n - k) s) +
          (∑ k ∈ Finset.range n,
            c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u)) (Ioc 0 t) :=
        hint_part1.add hint_part2
      have hint_part3 : IntegrableOn
          (fun s => c * ((c * s) ^ n / (n ! : ℝ)) * p0 t (x - y)) (Ioc 0 t) :=
        ((continuous_const.mul
          (((continuous_const.mul continuous_id).pow n).div_const _)).mul_const _).integrableOn_Ioc
      rw [integral_add hadd12 hint_part3, integral_add hint_part1 hint_part2,
        integral_sum_finset _ hint_k1, integral_sum_finset _ hint_k2]
      have hfubini_k : ∀ k ∈ Finset.range n,
          (∫ s in Ioc 0 t, c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) =
          ((c * t) ^ (k + 1) / ((k + 1)! : ℝ)) * dysonTerm v (n - k) t x y -
            ∫ u in Ioc 0 t, ((c * u) ^ (k + 1) / ((k + 1)! : ℝ)) * F (n - 1 - k) u := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        let μ2 := (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))
        let G : ℝ → ℝ → ℝ := fun s u => s ^ k * F (n - 1 - k) u
        have hG_meas : Measurable (Function.uncurry G) :=
          (measurable_fst.pow_const k).mul ((hF_meas (n - 1 - k)).comp measurable_snd)
        have hG_int : Integrable (Function.uncurry G) μ2 := by
          rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
          refine ⟨ae_of_all _ fun u =>
            (Continuous.integrableOn_Ioc (by fun_prop : Continuous fun x : ℝ =>
              x ^ k * F (n - 1 - k) u)), ?_⟩
          have hnorm_u : (fun u => ∫ s in Ioc 0 t, ‖Function.uncurry G (s, u)‖) =
              fun u => (t ^ (k + 1) / (k + 1 : ℝ)) * ‖F (n - 1 - k) u‖ := by
            ext u
            dsimp only [Function.uncurry_apply_pair, G]
            have hae_s : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
                ‖s ^ k * F (n - 1 - k) u‖ = s ^ k * ‖F (n - 1 - k) u‖ := by
              refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
              rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hs.1.le k)]
            rw [integral_congr_ae hae_s,
              integral_mul_const, ← intervalIntegral.integral_of_le ht.le, integral_pow,
              zero_pow (Nat.succ_ne_zero k), sub_zero]
          rw [hnorm_u]
          exact (hF_int (n - 1 - k)).norm.const_mul _
        have hrewrite_k :
            (∫ s in Ioc 0 t, c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) =
            (c ^ (k + 1) / (k ! : ℝ)) * ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, G s u := by
          have : (fun s => c * ((c * s) ^ k / (k ! : ℝ)) * ∫ u in Ioc 0 s, F (n - 1 - k) u) =
              fun s => (c ^ (k + 1) / (k ! : ℝ)) * ∫ u in Ioc 0 s, G s u := by
            ext s
            dsimp only [G]
            rw [integral_const_mul, mul_pow]
            ring
          rw [this, integral_const_mul]
        rw [hrewrite_k, integral_Ioc_integral_Ioc_swap hG_int]
        have hinner_u : ∀ u ∈ Ioc 0 t,
            (∫ s in Ioc u t, G s u) =
              ((t ^ (k + 1) - u ^ (k + 1)) / (k + 1 : ℝ)) * F (n - 1 - k) u := by
          intro u hu
          dsimp only [G]
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hu.2, integral_pow]
        rw [setIntegral_congr_fun measurableSet_Ioc hinner_u]
        have hsplit_u :
            (fun u => ((t ^ (k + 1) - u ^ (k + 1)) / (k + 1 : ℝ)) * F (n - 1 - k) u) =
            fun u => (t ^ (k + 1) / (k + 1 : ℝ)) * F (n - 1 - k) u -
              (u ^ (k + 1) / (k + 1 : ℝ)) * F (n - 1 - k) u := by
          ext u
          ring
        have hpow_cont : Continuous fun u : ℝ => u ^ (k + 1) / (k + 1 : ℝ) := by fun_prop
        obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
          (hpow_cont.norm.continuousOn (s := Icc 0 t))
        rw [hsplit_u, integral_sub ((hF_int (n - 1 - k)).const_mul _)
          ((hF_int (n - 1 - k)).bdd_mul (c := B) hpow_cont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
              hB ⟨u, Ioc_subset_Icc_self hu, rfl⟩)),
          integral_const_mul, hF_eval (n - 1 - k),
          show (n - 1 - k) + 1 = n - k by omega]
        have hsub_u : (c ^ (k + 1) / (k ! : ℝ)) *
              ∫ u in Ioc 0 t, (u ^ (k + 1) / (k + 1 : ℝ)) * F (n - 1 - k) u =
            ∫ u in Ioc 0 t, ((c * u) ^ (k + 1) / ((k + 1)! : ℝ)) * F (n - 1 - k) u := by
          rw [← integral_const_mul]
          congr 1 with u
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
          field_simp
        rw [mul_sub, hsub_u]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp
      rw [Finset.sum_congr rfl hfubini_k, Finset.sum_sub_distrib]
      have hpart3_eval :
          (∫ s in Ioc 0 t, c * ((c * s) ^ n / (n ! : ℝ)) * p0 t (x - y)) =
            ((c * t) ^ (n + 1) / ((n + 1)! : ℝ)) * dysonTerm v 0 t x y := by
        have : (fun s => c * ((c * s) ^ n / (n ! : ℝ)) * p0 t (x - y)) =
            fun s => (c ^ (n + 1) * p0 t (x - y) / (n ! : ℝ)) * s ^ n := by
          ext s
          rw [mul_pow]
          ring
        rw [this, integral_const_mul, ← intervalIntegral.integral_of_le ht.le, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, dysonTerm_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp
      rw [hpart3_eval, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        hF_eval n]
      have hcancel :
          (∑ k ∈ Finset.range n,
            ∫ s in Ioc 0 t, ((c * s) ^ (k + 1) / ((k + 1)! : ℝ)) * F (n - (k + 1)) s) =
          ∑ k ∈ Finset.range n,
            ∫ u in Ioc 0 t, ((c * u) ^ (k + 1) / ((k + 1)! : ℝ)) * F (n - 1 - k) u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have : n - (k + 1) = n - 1 - k := by omega
        rw [this]
      rw [hcancel]
      rw [Finset.sum_range_succ
        (fun j => ((c * t) ^ j / (j ! : ℝ)) * dysonTerm v (n + 1 - j) t x y)]
      rw [Finset.sum_range_succ'
        (fun j => ((c * t) ^ j / (j ! : ℝ)) * dysonTerm v (n + 1 - j) t x y) n]
      simp only [Nat.sub_self, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_mul, Nat.succ_sub_succ_eq_sub]
      ring

/-- Shifting a bounded measurable potential `v` by a constant `c` multiplies the Dyson–Volterra
fundamental solution by `exp(c t)`. -/
theorem dysonKernel_add_const {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (c : ℝ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel (fun z => v z + c) t x y = Real.exp (c * t) * dysonKernel v t x y := by
  have hf_sum : Summable fun k : ℕ => ‖(c * t) ^ k / (k ! : ℝ)‖ := by
    have : (fun k : ℕ => ‖(c * t) ^ k / (k ! : ℝ)‖) =
        fun k => (|c| * t) ^ k / (k ! : ℝ) := by
      ext k
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos ht, Nat.abs_cast]
    rw [this]
    exact Real.summable_pow_div_factorial (|c| * t)
  have hg_sum : Summable fun m : ℕ => ‖dysonTerm v m t x y‖ :=
    (summable_dysonTerm hv hM hvM ht x y).norm
  rw [dysonKernel_def, dysonKernel_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_sum hg_sum]
  congr 1 with n
  exact dysonTerm_add_const hv hM hvM c n t ht x y

/-- Exact formula `p(t, x, y) = exp(c t) p₀(t, x - y)` for a constant potential `v ≡ c`. -/
theorem dysonKernel_const (c : ℝ) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel (fun _ => c) t x y = Real.exp (c * t) * p0 t (x - y) := by
  have hk0 : dysonKernel (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) t x y = p0 t (x - y) := by
    rw [dysonKernel_def, (summable_dysonTerm measurable_const le_rfl (fun _ => by simp) ht x y
      ).tsum_eq_zero_add, dysonTerm_zero]
    simp [dysonTerm_succ]
  have hshift := dysonKernel_add_const (d := d) measurable_const le_rfl
    (fun _ => by simp : ∀ _ : EuclideanSpace ℝ (Fin d), |(0 : ℝ)| ≤ 0) c ht x y
  simpa [hk0] using hshift

/-- Lower comparison bound (`\label{apos1}`, line 584): if `vmin ≤ v z` for all `z`, then
`exp(vmin * t) p₀(t, x - y) ≤ p(t, x, y)` for `t > 0`. -/
theorem exp_mul_p0_le_dysonKernel {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M vmin t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hvmin : ∀ z, vmin ≤ v z)
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (vmin * t) * p0 t (x - y) ≤ dysonKernel v t x y := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z => v z - vmin
  have hw : Measurable w := hv.sub measurable_const
  have hw0 : ∀ z, 0 ≤ w z := fun z => sub_nonneg.mpr (hvmin z)
  have hwM : ∀ z, |w z| ≤ M + |vmin| := fun z => by
    calc |v z - vmin| ≤ |v z| + |vmin| := abs_sub _ _
      _ ≤ M + |vmin| := by linarith [hvM z]
  have hsum := summable_dysonTerm hw (add_nonneg hM (abs_nonneg vmin)) hwM ht x y
  have h0_le : p0 t (x - y) ≤ dysonKernel w t x y := by
    rw [dysonKernel_def]
    simpa [dysonTerm_zero] using hsum.le_tsum 0 fun n _ => dysonTerm_nonneg_of_nonneg hw0 ht n x y
  have hshift := dysonKernel_add_const hw (add_nonneg hM (abs_nonneg vmin)) hwM vmin ht x y
  have hvw : (fun z => w z + vmin) = v := by
    ext z
    dsimp only [w]
    ring
  rw [hvw] at hshift
  rw [hshift]
  exact mul_le_mul_of_nonneg_left h0_le (Real.exp_nonneg _)

/-- Strict positivity `0 < p(t, x, y)` of the Dyson–Volterra fundamental solution for `t > 0`. -/
theorem dysonKernel_pos {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 < dysonKernel v t x y := by
  have hvmin : ∀ z, -M ≤ v z := fun z => (abs_le.mp (hvM z)).1
  have hlb := exp_mul_p0_le_dysonKernel hv hM hvM hvmin ht x y
  have hpos : 0 < Real.exp (-M * t) * p0 t (x - y) :=
    mul_pos (Real.exp_pos _) (p0_pos ht (x - y))
  exact lt_of_lt_of_le hpos hlb

/-- Upper comparison bound (`\label{apos1}`, line 584): if `v z ≤ vmax` for all `z`, then
`p(t, x, y) ≤ exp(vmax * t) p₀(t, x - y)` for `t > 0`. -/
theorem dysonKernel_le_exp_mul_p0 {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M vmax t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hvmax : ∀ z, v z ≤ vmax)
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    dysonKernel v t x y ≤ Real.exp (vmax * t) * p0 t (x - y) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z => vmax - v z
  let nw : EuclideanSpace ℝ (Fin d) → ℝ := fun z => -w z
  have hnw : Measurable nw := (measurable_const.sub hv).neg
  have hnwM : ∀ z, |nw z| ≤ M + |vmax| := fun z => by
    dsimp only [nw, w]
    rw [abs_neg, abs_sub_comm]
    calc |v z - vmax| ≤ |v z| + |vmax| := abs_sub _ _
      _ ≤ M + |vmax| := by linarith [hvM z]
  have hM' : 0 ≤ M + |vmax| := add_nonneg hM (abs_nonneg vmax)
  have hduh := dysonKernel_eq_p0_add_duhamel hnw hM' hnwM ht x y
  have hint_nonpos :
      (∫ s in (0 : ℝ)..t, ∫ z, p0 (t - s) (x - z) * nw z * dysonKernel nw s z y) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.le]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    refine integral_nonpos fun z => ?_
    have hp : 0 ≤ p0 (t - s) (x - z) := by
      rw [p0_eq]
      exact mul_nonneg (rpow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)) _)
        (Real.exp_nonneg _)
    have hnw_le : nw z ≤ 0 := by
      dsimp only [nw, w]
      linarith [hvmax z]
    have hk_pos : 0 ≤ dysonKernel nw s z y :=
      (dysonKernel_pos hnw hM' hnwM hs.1 z y).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp hnw_le) hk_pos
  have hnw_le_p0 : dysonKernel nw t x y ≤ p0 t (x - y) := by linarith
  have hshift := dysonKernel_add_const hnw hM' hnwM vmax ht x y
  have hvnw : (fun z => nw z + vmax) = v := by
    ext z
    dsimp only [nw, w]
    ring
  rw [hvnw] at hshift
  rw [hshift]
  exact mul_le_mul_of_nonneg_left hnw_le_p0 (Real.exp_nonneg _)

/-- Short-time Duhamel remainder bound (`\label{apos1}`, line 586): for `0 < t ≤ 1` and `|v| ≤ M`,
`|p(t, x, y) - p₀(t, x - y)| ≤ exp(M) M t p₀(t, x - y)`. -/
theorem abs_dysonKernel_sub_p0_le_shortTime {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M t : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (ht : 0 < t) (ht1 : t ≤ 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |dysonKernel v t x y - p0 t (x - y)| ≤ Real.exp M * M * t * p0 t (x - y) := by
  have hsum := summable_dysonTerm hv hM hvM ht x y
  have hdiff : dysonKernel v t x y - p0 t (x - y) = ∑' n : ℕ, dysonTerm v (n + 1) t x y := by
    rw [dysonKernel_def, hsum.tsum_eq_zero_add, dysonTerm_zero]
    ring
  have hsum1 : Summable fun n : ℕ => dysonTerm v (n + 1) t x y :=
    (summable_nat_add_iff 1).mpr hsum
  have hmaj : Summable fun n : ℕ => ((M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) :=
    (Real.summable_pow_div_factorial (M * t)).mul_right _
  have hterm_le : ∀ n : ℕ, ‖dysonTerm v (n + 1) t x y‖ ≤
      ((M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) := by
    intro n
    rw [Real.norm_eq_abs]
    refine (abs_dysonTerm_le hv hM hvM ht (n + 1) x y).trans ?_
    have hfact : (n ! : ℝ) ≤ ((n + 1)! : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))
    have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hp : 0 ≤ p0 t (x - y) := (p0_pos ht _).le
    have hmt : 0 ≤ M * t := mul_nonneg hM ht.le
    calc (M * t) ^ (n + 1) / ((n + 1)! : ℝ) * p0 t (x - y)
        ≤ (M * t) ^ (n + 1) / (n ! : ℝ) * p0 t (x - y) := by
          gcongr
      _ = ((M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) := by
          rw [pow_succ]
          ring
  calc |dysonKernel v t x y - p0 t (x - y)|
      = ‖∑' n : ℕ, dysonTerm v (n + 1) t x y‖ := by rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖dysonTerm v (n + 1) t x y‖ := norm_tsum_le_tsum_norm hsum1.norm
    _ ≤ ∑' n : ℕ, ((M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) :=
        hsum1.norm.tsum_le_tsum hterm_le hmaj
    _ = (∑' n : ℕ, (M * t) ^ n / (n ! : ℝ)) * (M * t * p0 t (x - y)) := tsum_mul_right
    _ = Real.exp (M * t) * M * t * p0 t (x - y) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        ring
    _ ≤ Real.exp M * M * t * p0 t (x - y) := by
        have hexp : Real.exp (M * t) ≤ Real.exp M :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right hM ht1)
        have hp : 0 ≤ p0 t (x - y) := (p0_pos ht _).le
        gcongr

end DysonVolterraSeries

section AppendixConeMatching

/-- Saddle-point upper limit `g(θ) = (√(2λ₀) - θ) / √(2θ)` (`\label{Ig}`). -/
def gCone (lam0 theta : ℝ) : ℝ :=
  (Real.sqrt (2 * lam0) - theta) / Real.sqrt (2 * theta)

/-- Stationary-point Jacobian factor `h(0) = √2 (2λ₀)^{(d - 3)/4}` (`\label{h0}`). -/
def hConeZero (d : ℕ) (lam0 : ℝ) : ℝ :=
  Real.sqrt 2 * (2 * lam0) ^ (((d : ℝ) - 3) / 4)

/-- Boundary Jacobian factor `h(g(θ))` evaluated at `σ(g(θ)) = 1 / θ` (`\label{Ig}`). -/
def hConeAtG (d : ℕ) (lam0 theta : ℝ) : ℝ :=
  2 * Real.sqrt 2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + Real.sqrt (2 * lam0))

/-- Section 3 Appendix partial-fraction decomposition (`\label{Att}`, line 865):
`(2π)^{-d/2} θ^{-d/2} (h(0) - h(g(θ))) / (2 g(θ))` splits into the transition-layer pole term
and the exterior Laplace term `2 / (θ² - 2λ₀)`. -/
theorem hCone_quotient_partial_fraction (d : ℕ) {lam0 theta : ℝ}
    (hlam : 0 < lam0) (htheta : 0 < theta) (hne : theta ≠ Real.sqrt (2 * lam0)) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * theta ^ (-(d : ℝ) / 2) *
        ((hConeZero d lam0 - hConeAtG d lam0 theta) / (2 * gCone lam0 theta)) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((theta / Real.sqrt (2 * lam0)) ^ ((1 - (d : ℝ)) / 2) /
            (Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) - theta)) +
          2 / (theta ^ 2 - 2 * lam0)) := by
  set s : ℝ := Real.sqrt (2 * lam0)
  set r : ℝ := Real.sqrt (2 * theta)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * lam0 := Real.sq_sqrt (by positivity)
  have hs_sub : s - theta ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs_add : theta + s ≠ 0 := by positivity
  have hr_sqrt2 : r * Real.sqrt 2 = 2 * theta ^ ((1 : ℝ) / 2) := by
    have hr_eq : r = Real.sqrt 2 * Real.sqrt theta := Real.sqrt_mul zero_le_two theta
    calc r * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt theta := by rw [hr_eq]; ring
      _ = 2 * theta ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_self_sqrt zero_le_two, Real.sqrt_eq_rpow]
  have h2lam_pow : (2 * lam0) ^ (((d : ℝ) - 3) / 4) = s ^ (((d : ℝ) - 1) / 2) * s⁻¹ := by
    rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      show (2 : ℕ) * (((d : ℝ) - 3) / 4) = ((d : ℝ) - 1) / 2 - 1 by push_cast; ring,
      Real.rpow_sub_one hs.ne', div_eq_mul_inv]
  have htheta_pow1 : theta ^ (-(d : ℝ) / 2) * theta ^ ((1 : ℝ) / 2) =
      theta ^ ((1 - (d : ℝ)) / 2) := by
    rw [← Real.rpow_add htheta]
    congr 1
    ring
  have htheta_pow2 : theta ^ ((1 - (d : ℝ)) / 2) * theta ^ (((d : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add htheta, show (1 - (d : ℝ)) / 2 + ((d : ℝ) - 1) / 2 = 0 by ring,
      Real.rpow_zero]
  have hratio_pow : theta ^ ((1 - (d : ℝ)) / 2) * s ^ (((d : ℝ) - 1) / 2) =
      (theta / s) ^ ((1 - (d : ℝ)) / 2) := by
    rw [Real.div_rpow htheta.le hs.le, div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_neg hs.le]
    congr 1
    ring
  rw [mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2))]
  congr 1
  dsimp only [hConeZero, hConeAtG, gCone]
  rw [h2lam_pow]
  have hstep1 : theta ^ (-(d : ℝ) / 2) *
      ((Real.sqrt 2 * (s ^ (((d : ℝ) - 1) / 2) * s⁻¹) -
        2 * Real.sqrt 2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + s)) /
       (2 * ((s - theta) / r))) =
    (theta ^ ((1 - (d : ℝ)) / 2) * s ^ (((d : ℝ) - 1) / 2) * s⁻¹ -
      2 * (theta ^ ((1 - (d : ℝ)) / 2) * theta ^ (((d : ℝ) - 1) / 2)) / (theta + s)) /
      (s - theta) := by
    calc theta ^ (-(d : ℝ) / 2) *
          ((Real.sqrt 2 * (s ^ (((d : ℝ) - 1) / 2) * s⁻¹) -
            2 * Real.sqrt 2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + s)) /
           (2 * ((s - theta) / r)))
        = (theta ^ (-(d : ℝ) / 2) * (r * Real.sqrt 2)) *
            ((s ^ (((d : ℝ) - 1) / 2) * s⁻¹ -
              2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + s)) / (2 * (s - theta))) := by
            field_simp
      _ = (2 * theta ^ ((1 - (d : ℝ)) / 2)) *
            ((s ^ (((d : ℝ) - 1) / 2) * s⁻¹ -
              2 * theta ^ (((d : ℝ) - 1) / 2) / (theta + s)) / (2 * (s - theta))) := by
            rw [hr_sqrt2, show theta ^ (-(d : ℝ) / 2) * (2 * theta ^ ((1 : ℝ) / 2)) =
              2 * (theta ^ (-(d : ℝ) / 2) * theta ^ ((1 : ℝ) / 2)) by ring, htheta_pow1]
      _ = (theta ^ ((1 - (d : ℝ)) / 2) * s ^ (((d : ℝ) - 1) / 2) * s⁻¹ -
            2 * (theta ^ ((1 - (d : ℝ)) / 2) * theta ^ (((d : ℝ) - 1) / 2)) / (theta + s)) /
            (s - theta) := by
            field_simp
  rw [hstep1, hratio_pow, htheta_pow2, ← hs_sq]
  have hsq_diff : theta ^ 2 - s ^ 2 = -(s - theta) * (theta + s) := by ring
  rw [hsq_diff]
  field_simp
  ring

/-- Section 3 Appendix Laplace integral identity (`\label{Att}`, line 883): for `λ₀ > 0` and
`θ > √(2λ₀)`, `2 / (θ² - 2λ₀) = ∫₀^∞ exp(-θ² s / 2 + λ₀ s) ds`. -/
theorem two_div_sub_eq_integral_exp {lam0 theta : ℝ}
    (hlam : 0 < lam0) (htheta : Real.sqrt (2 * lam0) < theta) :
    2 / (theta ^ 2 - 2 * lam0) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-theta ^ 2 * s / 2 + lam0 * s) := by
  have hsq : 2 * lam0 < theta ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (2 * lam0) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * lam0 by positivity)]
  let a : ℝ := (theta ^ 2 - 2 * lam0) / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith
  have hexp_eq : (fun s : ℝ => Real.exp (-theta ^ 2 * s / 2 + lam0 * s)) =
      fun s => Real.exp (-(a * s)) := by
    ext s
    dsimp only [a]
    ring_nf
  rw [hexp_eq]
  have htend : Tendsto (fun s : ℝ => -Real.exp (-a * s) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -a * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 : Tendsto (fun s : ℝ => -Real.exp (-a * s) / a) atTop (𝓝 (-0 / a)) :=
      (Real.tendsto_exp_atBot.comp h1).neg.div_const a
    simpa using h2
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun s _ => by
      have hd := (((hasDerivAt_id s).const_mul (-a)).exp.neg).div_const a
      simpa [ha.ne'] using hd)
    (fun s _ => (Real.exp_pos _).le) htend
  rw [hint]
  dsimp only [a]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

end AppendixConeMatching

end Papers.arxiv_2106_13307
