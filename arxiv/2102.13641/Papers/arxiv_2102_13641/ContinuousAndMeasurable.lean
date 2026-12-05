module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Estrada, Kevin Kellinsky-Gonzalez,
   "Distributional Point Values and Delta Sequences", arXiv:2102.13641 (v1),
   https://arxiv.org/abs/2102.13641. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.Distribution.Homogeneous.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Baire.Lemmas

/-!
# Continuous and Measurable Radial Sequence Limits

This module formalizes Sections 3 and 4 of Estrada and Kellinsky-Gonzalez (`arXiv:2102.13641v1`),
relating sequential limits `lim_{n → ∞} f(a n)` along dilations of `(0, ∞)` to limits at
infinity in a continuous variable, both in the continuous case and in the Lebesgue-measurable
case.

## Main declarations

* `Papers.«arxiv-2102.13641».tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul`:
  Proposition 3.1 (`(3.1)`–`(3.2)`): if `f : ℝ → ℝ` is continuous on `(0, ∞)` and
  `n ↦ f (a * (n + 1))` converges to `F a` for all `a > 0`, then `F` is constant on `(0, ∞)`
  with value `L` and `f x → L` as `x → ∞`.
* `Papers.«arxiv-2102.13641».counterexampleContinuousSeq`,
  `Papers.«arxiv-2102.13641».counterexampleContinuousFun`,
  `Papers.«arxiv-2102.13641».counterexampleContinuousSeq_tendsto`,
  `Papers.«arxiv-2102.13641».counterexampleContinuousFun_continuousOn`,
  `Papers.«arxiv-2102.13641».counterexampleContinuousFun_tendsto`,
  `Papers.«arxiv-2102.13641».counterexampleContinuousFun_limit_not_const`:
  Counterexample `(3.5)` with `f(x) = sin(2π log x)` and `ξ_n = exp(n + 1 + (n + 1)⁻¹)`.
* `Papers.«arxiv-2102.13641».ae_eq_const_Ioi_of_measurable_of_ae_tendsto_nat_mul`:
  Proposition 4.1 (`(4.1)`–`(4.4)`): if `f : ℝ → ℝ` is measurable and
  `n ↦ f (a * (n + 1))` converges to `F a` for Lebesgue-a.e. `a ∈ (0, ∞)`, then `F` is
  Lebesgue-a.e. constant on `(0, ∞)`.
* `Papers.«arxiv-2102.13641».example1SeqN`, `Papers.«arxiv-2102.13641».example1Width`,
  `Papers.«arxiv-2102.13641».example1Interval`, `Papers.«arxiv-2102.13641».example1Piece`,
  `Papers.«arxiv-2102.13641».example1BadSet`, `Papers.«arxiv-2102.13641».example1Fun`,
  `Papers.«arxiv-2102.13641».example1Fun_measurable`,
  `Papers.«arxiv-2102.13641».example1BadSet_volume`,
  `Papers.«arxiv-2102.13641».example1Fun_tendsto_zero_of_mem_Ioo_sdiff`,
  `Papers.«arxiv-2102.13641».example1Fun_ae_tendsto_zero`,
  `Papers.«arxiv-2102.13641».example1Fun_not_tendsto_atTop_of_ae_eq`:
  Example 4.2 (`(4.5)`–`(4.7)`): measurable indicator function with `f(a(n+1)) → 0` a.e.
  on `(0, ∞)`, yet no a.e. representative has a limit at infinity.
* `Papers.«arxiv-2102.13641».example2Fun`, `Papers.«arxiv-2102.13641».example2Fun_continuous`,
  `Papers.«arxiv-2102.13641».example2Fun_nonneg_and_le`,
  `Papers.«arxiv-2102.13641».example2Fun_exists_eq_one`,
  `Papers.«arxiv-2102.13641».example2Fun_ae_tendsto_zero`,
  `Papers.«arxiv-2102.13641».example2Fun_not_forall_tendsto_zero`,
  `Papers.«arxiv-2102.13641».example2Fun_not_tendsto_atTop`:
  Example 4.3: continuous tent modification satisfying `g(a(n+1)) → 0` a.e. on `(0, ∞)` but
  not everywhere, and lacking a limit at infinity.
* `Papers.«arxiv-2102.13641».tendsto_measure_div_measure_Icc_atTop_of_ae_tendsto_nat_mul`:
  Proposition 4.4 (`(4.8)`–`(4.9)`): convergence in relative Lebesgue measure on
  `[x, C * x]` as `x → ∞`.

## Source correspondence

* `main.tex` (`arXiv:2102.13641v1`, Sections 3 and 4):
  * Proposition 3.1, `(3.1)`–`(3.3)`:
    `tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul`.
  * `(3.5)`: `counterexampleContinuousSeq`, `counterexampleContinuousFun`,
    `counterexampleContinuousSeq_tendsto`, `counterexampleContinuousFun_continuousOn`,
    `counterexampleContinuousFun_tendsto`, `counterexampleContinuousFun_limit_not_const`.
  * Proposition 4.1, `(4.1)`–`(4.4)`:
    `ae_eq_const_Ioi_of_measurable_of_ae_tendsto_nat_mul`.
  * Example 4.2, `(4.5)`–`(4.7)`: `example1SeqN`, `example1Width`, `example1Interval`,
    `example1Piece`, `example1BadSet`, `example1Fun`, `example1Fun_measurable`,
    `example1BadSet_volume`, `example1Fun_tendsto_zero_of_mem_Ioo_sdiff`,
    `example1Fun_ae_tendsto_zero`, `example1Fun_not_tendsto_atTop_of_ae_eq`.
  * Example 4.3: `example2Fun`, `example2Fun_continuous`,
    `example2Fun_nonneg_and_le`, `example2Fun_exists_eq_one`, `example2Fun_ae_tendsto_zero`,
    `example2Fun_not_forall_tendsto_zero`, `example2Fun_not_tendsto_atTop`.
  * Proposition 4.4, `(4.8)`–`(4.9)`:
    `tendsto_measure_div_measure_Icc_atTop_of_ae_tendsto_nat_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13641

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Pointwise Topology

/-! ### Section 3: The continuous case -/

section ContinuousCase

private lemma tendsto_nat_mul_nat_mul {f : ℝ → ℝ} {a L : ℝ}
    (hF : Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 L)) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ f (a * (k : ℝ) * ((n : ℝ) + 1))) atTop (𝓝 L) := by
  have hsub : Tendsto (fun n : ℕ ↦ k * (n + 1) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_id
    dsimp only [id]
    have h1 : n + 1 ≤ k * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hk
    omega
  refine (hF.comp hsub).congr fun n ↦ ?_
  have hpos : 1 ≤ k * (n + 1) := Nat.mul_pos hk (Nat.succ_pos n)
  have hcast : (((k * (n + 1) - 1 : ℕ) : ℝ) + 1) = (k : ℝ) * ((n : ℝ) + 1) := by
    rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  simp only [Function.comp_apply, hcast, mul_assoc]

private lemma limit_pos_rat_mul_eq {f F : ℝ → ℝ}
    (hF : ∀ a > 0, Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a)))
    {r : ℚ} (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    F ((r : ℝ) * a) = F a := by
  have hp : 0 < r.num.natAbs := Int.natAbs_pos.2 (Rat.num_pos.2 hr).ne'
  have hq : 0 < r.den := r.pos
  have hra : 0 < (r : ℝ) * a := mul_pos (Rat.cast_pos.2 hr) ha
  have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    have hnum_z : r.num = (r.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.2 hr).le).symm
    have hnum : (r.num : ℝ) = (r.num.natAbs : ℝ) := by rw [hnum_z]; exact Int.cast_natCast _
    rw [Rat.cast_def, hnum]
  have hmul : (r : ℝ) * a * (r.den : ℝ) = a * (r.num.natAbs : ℝ) := by
    rw [hr_eq]
    have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    field_simp [hq_ne]
  have h1 : Tendsto (fun n : ℕ ↦ f (((r : ℝ) * a) * (r.den : ℝ) * ((n : ℝ) + 1)))
      atTop (𝓝 (F ((r : ℝ) * a))) :=
    tendsto_nat_mul_nat_mul (hF ((r : ℝ) * a) hra) hq
  have h2 : Tendsto (fun n : ℕ ↦ f (a * (r.num.natAbs : ℝ) * ((n : ℝ) + 1)))
      atTop (𝓝 (F a)) :=
    tendsto_nat_mul_nat_mul (hF a ha) hp
  simp only [hmul] at h1
  exact tendsto_nhds_unique h1 h2

private lemma exists_continuousAt_Ioi_of_tendsto_nat_mul {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hF : ∀ a > 0, Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    ∃ α > 0, ContinuousAt F α := by
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  let E : ℕ → ℕ → Set (Ioi (0 : ℝ)) := fun m N ↦
    {x | ∀ j ≥ N, ∀ k ≥ N,
      |f ((x : ℝ) * ((j : ℝ) + 1)) - f ((x : ℝ) * ((k : ℝ) + 1))| ≤ 1 / ((m : ℝ) + 1)}
  have hE_closed : ∀ m N, IsClosed (E m N) := by
    intro m N
    have heq : E m N =
        ⋂ j ≥ N, ⋂ k ≥ N,
          {x : Ioi (0 : ℝ) |
            |f ((x : ℝ) * ((j : ℝ) + 1)) - f ((x : ℝ) * ((k : ℝ) + 1))| ≤ 1 / ((m : ℝ) + 1)} := by
      ext x
      simp [E]
    rw [heq]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
    have hcont_j : Continuous fun x : Ioi (0 : ℝ) ↦ f ((x : ℝ) * ((j : ℝ) + 1)) :=
      hf.comp_continuous (continuous_subtype_val.mul continuous_const) fun x ↦
        mul_pos x.2 (by positivity)
    have hcont_k : Continuous fun x : Ioi (0 : ℝ) ↦ f ((x : ℝ) * ((k : ℝ) + 1)) :=
      hf.comp_continuous (continuous_subtype_val.mul continuous_const) fun x ↦
        mul_pos x.2 (by positivity)
    exact isClosed_le (hcont_j.sub hcont_k).norm continuous_const
  have hE_union : ∀ m : ℕ, (⋃ N : ℕ, E m N) = univ := by
    intro m
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hF x x.2).cauchySeq (1 / ((m : ℝ) + 1)) hpos
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    simpa only [Real.dist_eq] using (hN j hj k hk).le
  have hW_dense : ∀ m : ℕ, Dense (⋃ N : ℕ, interior (E m N)) :=
    fun m ↦ dense_iUnion_interior_of_closed (hE_closed m) (hE_union m)
  have hinter_dense : Dense (⋂ m : ℕ, ⋃ N : ℕ, interior (E m N)) :=
    dense_iInter_of_isOpen_nat (fun m ↦ isOpen_iUnion fun _ ↦ isOpen_interior) hW_dense
  obtain ⟨x₀, hx₀⟩ := hinter_dense.nonempty
  refine ⟨(x₀ : ℝ), x₀.2, ?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_lt : 3 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 3 / ε < (m : ℝ) + 1 := by linarith
    have h2 : 3 < ((m : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 h1
    linarith
  obtain ⟨N, hN_int⟩ := mem_iUnion.1 (mem_iInter.1 hx₀ m)
  have hnhds_sub : interior (E m N) ∈ 𝓝 x₀ := isOpen_interior.mem_nhds hN_int
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnhds_sub
  obtain ⟨U, hU_nhds, hU_sub⟩ := hnhds_sub
  have hcont_N : ContinuousAt (fun z : ℝ ↦ f (z * ((N : ℝ) + 1))) (x₀ : ℝ) :=
    ContinuousAt.comp (g := f) (f := fun z : ℝ ↦ z * ((N : ℝ) + 1))
      (hf.continuousAt (isOpen_Ioi.mem_nhds (mul_pos x₀.2 (by positivity))))
      (continuous_id.mul continuous_const).continuousAt
  have hV_nhds : {z : ℝ | dist (f (z * ((N : ℝ) + 1))) (f ((x₀ : ℝ) * ((N : ℝ) + 1))) <
      1 / ((m : ℝ) + 1)} ∈ 𝓝 (x₀ : ℝ) :=
    Metric.mem_nhds_iff.2 (Metric.continuousAt_iff.1 hcont_N (1 / ((m : ℝ) + 1)) (by positivity))
  have h_all_nhds : (Ioi (0 : ℝ) ∩ U) ∩
      {z : ℝ | dist (f (z * ((N : ℝ) + 1))) (f ((x₀ : ℝ) * ((N : ℝ) + 1))) <
        1 / ((m : ℝ) + 1)} ∈ 𝓝 (x₀ : ℝ) :=
    Filter.inter_mem (Filter.inter_mem (isOpen_Ioi.mem_nhds x₀.2) hU_nhds) hV_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 h_all_nhds
  refine ⟨δ, hδ_pos, fun {z} hz ↦ ?_⟩
  have hz_mem := hδ_sub hz
  have hz_pos : z ∈ Ioi (0 : ℝ) := hz_mem.1.1
  have hz_E : ⟨z, hz_pos⟩ ∈ E m N := interior_subset (hU_sub hz_mem.1.2)
  have hx₀_E : x₀ ∈ E m N := interior_subset hN_int
  have h_lim_le : ∀ y : Ioi (0 : ℝ), y ∈ E m N →
      |f ((y : ℝ) * ((N : ℝ) + 1)) - F y| ≤ 1 / ((m : ℝ) + 1) := by
    intro y hy
    have ht : Tendsto (fun k : ℕ ↦ |f ((y : ℝ) * ((N : ℝ) + 1)) - f ((y : ℝ) * ((k : ℝ) + 1))|)
        atTop (𝓝 |f ((y : ℝ) * ((N : ℝ) + 1)) - F y|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (hF y y.2))
    exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨N, fun k hk ↦ hy N le_rfl k hk⟩)
  have hz_bound : |f (z * ((N : ℝ) + 1)) - F z| ≤ 1 / ((m : ℝ) + 1) := h_lim_le ⟨z, hz_pos⟩ hz_E
  have hx₀_bound : |f ((x₀ : ℝ) * ((N : ℝ) + 1)) - F x₀| ≤ 1 / ((m : ℝ) + 1) := h_lim_le x₀ hx₀_E
  have hmid : |f (z * ((N : ℝ) + 1)) - f ((x₀ : ℝ) * ((N : ℝ) + 1))| < 1 / ((m : ℝ) + 1) := by
    simpa [Real.dist_eq] using hz_mem.2
  rw [Real.dist_eq]
  calc |F z - F x₀|
      = |(F z - f (z * ((N : ℝ) + 1))) +
          (f (z * ((N : ℝ) + 1)) - f ((x₀ : ℝ) * ((N : ℝ) + 1))) +
          (f ((x₀ : ℝ) * ((N : ℝ) + 1)) - F x₀)| := by ring_nf
    _ ≤ |F z - f (z * ((N : ℝ) + 1))| +
          |f (z * ((N : ℝ) + 1)) - f ((x₀ : ℝ) * ((N : ℝ) + 1))| +
          |f ((x₀ : ℝ) * ((N : ℝ) + 1)) - F x₀| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
        rw [abs_sub_comm (F z) (f (z * ((N : ℝ) + 1)))]
        linarith
    _ = 3 / ((m : ℝ) + 1) := by ring
    _ < ε := hm_lt

private lemma limit_const_Ioi_of_continuousOn_of_tendsto_nat_mul {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hF : ∀ a > 0, Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    ∃ L : ℝ, ∀ a > 0, F a = L := by
  obtain ⟨α, hα, hcont⟩ := exists_continuousAt_Ioi_of_tendsto_nat_mul hf hF
  refine ⟨F α, fun b hb ↦ ?_⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont ε hε
  let δ' : ℝ := min δ (α / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hα)
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt (α / b) (div_pos hδ'_pos hb)
  rw [Real.dist_eq, abs_sub_comm] at hr
  have hr_mul_dist : dist ((r : ℝ) * b) α < δ := by
    rw [Real.dist_eq, show (r : ℝ) * b - α = ((r : ℝ) - α / b) * b by field_simp [hb.ne'],
      abs_mul, abs_of_pos hb]
    calc |(r : ℝ) - α / b| * b < (δ' / b) * b := (mul_lt_mul_iff_of_pos_right hb).2 hr
      _ = δ' := div_mul_cancel₀ δ' hb.ne'
      _ ≤ δ := min_le_left _ _
  have hr_pos : 0 < r := by
    have h1 : α / b - δ' / b < (r : ℝ) := by linarith [(abs_lt.1 hr).1]
    have h2 : 0 < α / b - δ' / b := by
      rw [sub_pos, div_lt_div_iff_of_pos_right hb]
      exact (min_le_right _ _).trans_lt (half_lt_self hα)
    exact Rat.cast_pos.1 (h2.trans h1)
  have heq : F ((r : ℝ) * b) = F b := limit_pos_rat_mul_eq hF hr_pos hb
  rw [← heq]
  exact (hδ hr_mul_dist).le

/-- Proposition `Prop. DD 1` (`(DD 1)`–`(DD 2)`): if `f : ℝ → ℝ` is continuous on `(0, ∞)` and
`n ↦ f (a * (n + 1))` converges to `F a` for every `a > 0`, then `F` is constant on `(0, ∞)`
with value `L` and `f x → L` as `x → ∞`. -/
theorem tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul
    {f F : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hF : ∀ a > 0, Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    ∃ L : ℝ, (∀ a > 0, F a = L) ∧ Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, hFL⟩ := limit_const_Ioi_of_continuousOn_of_tendsto_nat_mul hf hF
  refine ⟨L, hFL, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Y := Icc (1 : ℝ) 2
  have : Nonempty Y := ⟨⟨1, left_mem_Icc.2 (by norm_num)⟩⟩
  let C : ℕ → Set Y := fun n ↦
    {y : Y | ∀ k ≥ n, |f ((y : ℝ) * ((k : ℝ) + 1)) - L| ≤ ε / 2}
  have hC_closed : ∀ n : ℕ, IsClosed (C n) := by
    intro n
    have heq : C n =
        ⋂ k ≥ n, {y : Y | |f ((y : ℝ) * ((k : ℝ) + 1)) - L| ≤ ε / 2} := by
      ext y; simp [C]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun y : Y ↦ f ((y : ℝ) * ((k : ℝ) + 1)) :=
      hf.comp_continuous (continuous_subtype_val.mul continuous_const) fun y ↦
        mul_pos (lt_of_lt_of_le zero_lt_one y.2.1) (by positivity)
    exact isClosed_le (hcont.sub continuous_const).norm continuous_const
  have hC_union : (⋃ n : ℕ, C n) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le zero_lt_one y.2.1
    have hlim : Tendsto (fun k : ℕ ↦ f ((y : ℝ) * ((k : ℝ) + 1))) atTop (𝓝 L) := by
      rw [← hFL (y : ℝ) hy_pos]
      exact hF (y : ℝ) hy_pos
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    refine ⟨n, fun k hk ↦ ?_⟩
    simpa only [Real.dist_eq] using (hn k hk).le
  obtain ⟨n₀, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_union
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy₀
  have hsub_int : ∃ α β : ℝ, 1 ≤ α ∧ α < β ∧ β ≤ 2 ∧
      ∀ a ∈ Icc α β, ∀ k ≥ n₀, |f (a * ((k : ℝ) + 1)) - L| ≤ ε / 2 := by
    by_cases hy₀_lt : (y₀ : ℝ) < 2
    · let β : ℝ := min 2 ((y₀ : ℝ) + δ / 2)
      refine ⟨(y₀ : ℝ), β, y₀.2.1, lt_min hy₀_lt (by linarith), min_le_left _ _, ?_⟩
      intro a ha k hk
      have ha_Y : a ∈ Icc (1 : ℝ) 2 :=
        ⟨y₀.2.1.trans ha.1, ha.2.trans (min_le_left _ _)⟩
      have ha_ball : (⟨a, ha_Y⟩ : Y) ∈ Metric.ball y₀ δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ha.1)]
        have : a ≤ (y₀ : ℝ) + δ / 2 := ha.2.trans (min_le_right _ _)
        linarith
      exact interior_subset (hδ_ball ha_ball) k hk
    · have hy₀_eq : (y₀ : ℝ) = 2 := le_antisymm y₀.2.2 (not_lt.1 hy₀_lt)
      let α : ℝ := max 1 (2 - δ / 2)
      refine ⟨α, 2, le_max_left _ _, max_lt (by norm_num) (by linarith), le_rfl, ?_⟩
      intro a ha k hk
      have ha_Y : a ∈ Icc (1 : ℝ) 2 := ⟨(le_max_left _ _).trans ha.1, ha.2⟩
      have ha_ball : (⟨a, ha_Y⟩ : Y) ∈ Metric.ball y₀ δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, hy₀_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.2 ha.2)]
        have : 2 - δ / 2 ≤ a := (le_max_right _ _).trans ha.1
        linarith
      exact interior_subset (hδ_ball ha_ball) k hk
  obtain ⟨α, β, hα1, hαβ, _, h_int⟩ := hsub_int
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hβα_pos : 0 < β - α := sub_pos.2 hαβ
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / (β - α))
  let n₁ : ℕ := max n₀ m₁
  refine ⟨((n₁ : ℝ) + 1) * α, fun x hx ↦ ?_⟩
  have hx_nonneg : 0 ≤ x := (mul_nonneg (by positivity) hα_pos.le).trans hx
  have hx_div_ge : (n₁ : ℝ) + 1 ≤ x / α := (le_div_iff₀ hα_pos).2 hx
  let m : ℕ := Nat.floor (x / α)
  have hm_ge : n₁ + 1 ≤ m := Nat.le_floor (by exact_mod_cast hx_div_ge)
  let k : ℕ := m - 1
  have hk_ge_n₁ : n₁ ≤ k := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hm_ge)
  have hk_ge_n₀ : n₀ ≤ k := (le_max_left n₀ m₁).trans hk_ge_n₁
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm : (k : ℝ) + 1 = (m : ℝ) := by
    have : 1 ≤ m := le_trans (Nat.succ_pos n₁) hm_ge
    rw [Nat.cast_sub this, Nat.cast_one]
    ring
  have h_lower : ((k : ℝ) + 1) * α ≤ x := by
    rw [hkm]
    exact (le_div_iff₀ hα_pos).1 (Nat.floor_le (div_nonneg hx_nonneg hα_pos.le))
  have h_upper_step : x < ((k : ℝ) + 2) * α := by
    have hlt : x / α < (m : ℝ) + 1 := Nat.lt_floor_add_one (x / α)
    have hlt' : x < ((m : ℝ) + 1) * α := (div_lt_iff₀ hα_pos).1 hlt
    have hstep_eq : ((m : ℝ) + 1) * α = ((k : ℝ) + 2) * α := by rw [← hkm]; ring
    linarith
  have hk_step : α ≤ ((k : ℝ) + 1) * (β - α) := by
    have hm₁_lt : 2 / (β - α) < (k : ℝ) + 1 := by
      have h1 : (m₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 ((le_max_right n₀ m₁).trans hk_ge_n₁)
      linarith
    have h2_lt : 2 < ((k : ℝ) + 1) * (β - α) := (div_lt_iff₀ hβα_pos).1 hm₁_lt
    linarith
  have h_upper : x ≤ ((k : ℝ) + 1) * β := by nlinarith
  let a : ℝ := x / ((k : ℝ) + 1)
  have ha_mem : a ∈ Icc α β :=
    ⟨(le_div_iff₀ hk_pos).2 (by linarith), (div_le_iff₀ hk_pos).2 (by linarith)⟩
  have hxa : a * ((k : ℝ) + 1) = x := div_mul_cancel₀ x hk_pos.ne'
  rw [Real.dist_eq, ← hxa]
  exact (h_int a ha_mem k hk_ge_n₀).trans_lt (half_lt_self hε)

/-- Sequence `ξ_n = exp(n + 1 + (n + 1)⁻¹)` from `(DDn 1)`. -/
def counterexampleContinuousSeq (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) + 1 + ((n : ℝ) + 1)⁻¹)

/-- Continuous function `f(x) = sin(2π log x)` on `(0, ∞)` from `(DDn 1)`. -/
def counterexampleContinuousFun (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * Real.log x)

/-- The sequence `counterexampleContinuousSeq` tends to `+∞`. -/
theorem counterexampleContinuousSeq_tendsto :
    Tendsto counterexampleContinuousSeq atTop atTop := by
  refine Real.tendsto_exp_atTop.comp ?_
  refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- `counterexampleContinuousFun` is continuous on `(0, ∞)`. -/
theorem counterexampleContinuousFun_continuousOn :
    ContinuousOn counterexampleContinuousFun (Ioi 0) :=
  Real.continuous_sin.comp_continuousOn
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx))

/-- For every `a > 0`, `counterexampleContinuousFun (a * ξ_n) → sin(2π log a)`. -/
theorem counterexampleContinuousFun_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ counterexampleContinuousFun (a * counterexampleContinuousSeq n))
      atTop (𝓝 (Real.sin (2 * Real.pi * Real.log a))) := by
  have hterm : (fun n : ℕ ↦ counterexampleContinuousFun (a * counterexampleContinuousSeq n)) =
      (fun n : ℕ ↦ Real.sin (2 * Real.pi * Real.log a + 2 * Real.pi * ((n : ℝ) + 1)⁻¹)) := by
    ext n
    unfold counterexampleContinuousFun counterexampleContinuousSeq
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h_angle :
        2 * Real.pi * (Real.log a + ((n : ℝ) + 1 + ((n : ℝ) + 1)⁻¹)) =
          (2 * Real.pi * Real.log a + 2 * Real.pi * ((n : ℝ) + 1)⁻¹) +
            ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h_angle, Real.sin_add_nat_mul_two_pi]
  rw [hterm]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.pi * Real.log a + 2 * Real.pi * ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (2 * Real.pi * Real.log a)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  exact (Real.continuous_sin.tendsto _).comp hlim

/-- The limit function `a ↦ sin(2π log a)` on `(0, ∞)` is not constant. -/
theorem counterexampleContinuousFun_limit_not_const :
    ¬ ∃ L : ℝ, ∀ a > 0, Real.sin (2 * Real.pi * Real.log a) = L := by
  rintro ⟨L, hL⟩
  have h1 := hL 1 zero_lt_one
  rw [Real.log_one, mul_zero, Real.sin_zero] at h1
  have h2 := hL (Real.exp (1 / 4)) (Real.exp_pos _)
  rw [Real.log_exp, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h2
  linarith

end ContinuousCase

/-! ### Section 4: The measurable case — `Lemma Meas 1` -/

section MeasurableCase

private lemma ae_tendsto_mul_left_Ioi {f F : ℝ → ℝ}
    (hF : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (r * x * ((n : ℝ) + 1))) atTop (𝓝 (F (r * x))) := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ r • x) volume volume :=
    Measure.quasiMeasurePreserving_smul (μ := volume) hr.ne'
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hF ⊢
  have hpre := hqmp.preimage_null hF
  refine measure_mono_null (fun x hx ↦ ?_) hpre
  simp only [smul_eq_mul, mem_preimage, mem_ofPred_eq] at hx ⊢
  obtain ⟨hx1, hx2⟩ := not_imp.1 hx
  exact not_imp.2 ⟨mul_pos hr hx1, hx2⟩

private lemma locallyIntegrableOn_Ioi_of_ae_tendsto_bdd {f F : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hbdd : ∀ x : ℝ, |f x| ≤ M)
    (hF : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    LocallyIntegrableOn F (Ioi 0) volume := by
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hf.comp (measurable_id.mul measurable_const)).aestronglyMeasurable) hF
  have hF_bdd : ∀ᵐ a ∂volume.restrict (Ioi 0), ‖F a‖ ≤ M := by
    filter_upwards [hF] with a ha
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp ha) fun n ↦ hbdd _
  intro x _
  refine ⟨Ioi 0 ∩ Metric.closedBall x 1,
    inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x zero_lt_one), ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset inter_subset_left]
  refine Measure.integrableOn_of_bounded (μ := volume.restrict (Ioi 0)) ?_
    hF_meas (ae_restrict_of_ae (μ := volume.restrict (Ioi 0)) hF_bdd)
  exact ((isCompact_closedBall x 1).measure_lt_top (μ := volume).trans_le'
    ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_right))).ne

private lemma continuousOn_integral_mul_test_Ioi {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x : ℝ, |f x| ≤ M)
    (φ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    ContinuousOn (fun r : ℝ ↦ ∫ x in Ioi (0 : ℝ), f (r * x) * φ x) (Ioi 0) := by
  have heq : EqOn (fun r : ℝ ↦ ∫ x in Ioi (0 : ℝ), f (r * x) * φ x)
      (fun r : ℝ ↦ r⁻¹ * ∫ y in Ioi (0 : ℝ), f y * φ (r⁻¹ * y)) (Ioi 0) := by
    intro r hr
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ f y * φ (r⁻¹ * y)) 0 hr
    simp only [mul_zero, inv_mul_cancel_left₀ (ne_of_gt hr), smul_eq_mul] at hcv
    exact hcv
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_inv₀.mono fun _ hr ↦ ne_of_gt hr).mul ?_
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := hr₀
  let K : Set ℝ := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport
  obtain ⟨Cφ₀, hCφ₀⟩ := hK_comp.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨CK₀, hCK₀⟩ := hK_comp.exists_bound_of_continuousOn continuousOn_id
  let Cφ : ℝ := max 0 Cφ₀
  let CK : ℝ := max 0 CK₀
  have hCφ_nonneg : 0 ≤ Cφ := le_max_left _ _
  let K' : Set ℝ := Metric.closedBall (0 : ℝ) (2 * r₀ * CK)
  have hK'_comp : IsCompact K' := isCompact_closedBall (0 : ℝ) (2 * r₀ * CK)
  let bound : ℝ → ℝ := K'.indicator fun _ ↦ M * Cφ
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_const hK'_comp.measure_lt_top.ne).integrable_indicator
      hK'_comp.isClosed.measurableSet
  have hcont_ball : ContinuousOn (fun r : ℝ ↦ ∫ y in Ioi (0 : ℝ), f y * φ (r⁻¹ * y))
      (Ioo (r₀ / 2) (2 * r₀)) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro r _
      exact (hf.mul (φ.continuous.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable
    · intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hyK : r⁻¹ * y ∈ K
      · have hyK' : y ∈ K' := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          have h1 : |r⁻¹ * y| ≤ CK :=
            (hCK₀ (r⁻¹ * y) hyK).trans (le_max_right _ _)
          have h2 : |y| = r * |r⁻¹ * y| := by
            rw [abs_mul, abs_inv, abs_of_pos hr_pos, mul_inv_cancel_left₀ hr_pos.ne']
          rw [h2]
          exact mul_le_mul hr.2.le h1 (abs_nonneg _) (by positivity)
        simp only [bound, indicator_of_mem hyK']
        exact mul_le_mul (hbdd y)
          ((hCφ₀ (r⁻¹ * y) hyK).trans (le_max_right _ _)) (abs_nonneg _) hM
      · have hφ0 : φ (r⁻¹ * y) = 0 :=
          Function.notMem_support.1 (mt (fun h ↦ subset_tsupport φ h) hyK)
        simp only [hφ0, abs_zero, mul_zero]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg hM hCφ_nonneg) y
    · refine ae_of_all _ fun y ↦ ?_
      refine continuousOn_const.mul (φ.continuous.comp_continuousOn ?_)
      have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Ioo (r₀ / 2) (2 * r₀)) :=
        continuousOn_inv₀.mono fun r hr ↦ (by linarith [hr.1] : r ≠ 0)
      exact hinv.mul continuousOn_const
  exact (hcont_ball.continuousWithinAt ⟨half_lt_self hr₀_pos, by linarith⟩).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨half_lt_self hr₀_pos, by linarith⟩))

private lemma ae_eq_const_Ioi_of_bdd_of_ae_tendsto_nat_mul {f F : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x : ℝ, |f x| ≤ M)
    (hF : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    ∃ C : ℝ, F =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ C := by
  let Ω : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have hF_loc : LocallyIntegrableOn F (Ioi 0) volume :=
    locallyIntegrableOn_Ioi_of_ae_tendsto_bdd hf hbdd hF
  have h_scale_eq : ∀ (φ : 𝓓(Ω, ℝ)) {r : ℝ}, 0 < r →
      ∫ x in Ioi (0 : ℝ), F (r * x) * φ x = ∫ x in Ioi (0 : ℝ), F x * φ x := by
    intro φ r hr
    let G : ℝ → ℝ := fun s ↦ ∫ x in Ioi (0 : ℝ), f (s * x) * φ x
    have hG_cont : ContinuousOn G (Ioi 0) := continuousOn_integral_mul_test_Ioi hf hM hbdd φ
    let K : Set ℝ := tsupport φ
    have hK_comp : IsCompact K := φ.hasCompactSupport
    obtain ⟨Cφ₀, hCφ₀⟩ := hK_comp.exists_bound_of_continuousOn φ.continuous.continuousOn
    let Cφ : ℝ := max 0 Cφ₀
    have hCφ_nonneg : 0 ≤ Cφ := le_max_left _ _
    let bound : ℝ → ℝ := K.indicator fun _ ↦ M * Cφ
    have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
      (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator
        hK_comp.isClosed.measurableSet
    have hG_lim : ∀ s > 0,
        Tendsto (fun n : ℕ ↦ G (s * ((n : ℝ) + 1))) atTop
          (𝓝 (∫ x in Ioi (0 : ℝ), F (s * x) * φ x)) := by
      intro s hs
      refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        exact ((hf.comp (measurable_const.mul measurable_id)).mul
          φ.continuous.measurable).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hxK : x ∈ K
        · simp only [bound, indicator_of_mem hxK]
          exact mul_le_mul (hbdd _)
            ((hCφ₀ x hxK).trans (le_max_right _ _)) (abs_nonneg _) hM
        · have hφ0 : φ x = 0 :=
            Function.notMem_support.1 (mt (fun h ↦ subset_tsupport φ h) hxK)
          simp only [hφ0, abs_zero, mul_zero]
          exact indicator_nonneg (fun _ _ ↦ mul_nonneg hM hCφ_nonneg) x
      · filter_upwards [ae_tendsto_mul_left_Ioi hF hs] with x hx
        have h_assoc : (fun n : ℕ ↦ f (s * ((n : ℝ) + 1) * x) * φ x) =
            (fun n : ℕ ↦ f (s * x * ((n : ℝ) + 1)) * φ x) := by
          ext n; ring_nf
        rw [h_assoc]
        exact hx.mul tendsto_const_nhds
    obtain ⟨L, hL, _⟩ := tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul hG_cont hG_lim
    rw [hL r hr, ← hL 1 zero_lt_one]
    simp only [one_mul]
  let U : 𝓓'(Ω, ℝ) := Distribution.ofFun Ω F volume ⊤
  have hU_hom : Distribution.IsPosHomogeneous Distribution.isOpenCone_Ioi 0 U := by
    rw [Distribution.isPosHomogeneous_iff_apply]
    intro r hr φ
    rw [Distribution.ofFun_apply hF_loc, Distribution.ofFun_apply hF_loc]
    have h_lhs : ∫ x, (TestFunction.dilateCLM hr.ne' (Distribution.isOpenCone_Ioi hr) φ) x • F x =
        ∫ x in Ioi (0 : ℝ), φ (r⁻¹ * x) * F x := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      simp only [TestFunction.dilateCLM_apply, smul_eq_mul]
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hrx : r⁻¹ * x ∉ Ioi (0 : ℝ) := by
          simp only [mem_Ioi, not_lt] at hx ⊢
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hr.le) hx
        have hφ0 : φ (r⁻¹ * x) = 0 :=
          Function.notMem_support.1
            (mt (fun hmem ↦ φ.tsupport_subset (subset_tsupport φ hmem)) hrx)
        simp [hφ0]
    have h_rhs : (r ^ ((Module.finrank ℝ ℝ : ℝ) + 0)) • ∫ x, φ x • F x =
        r * ∫ x in Ioi (0 : ℝ), F x * φ x := by
      simp only [Module.finrank_self, Nat.cast_one, add_zero, Real.rpow_one, smul_eq_mul]
      congr 1
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx, mul_comm]
      · rw [indicator_of_notMem hx]
        have hφ0 : φ x = 0 :=
          Function.notMem_support.1 (mt (fun hmem ↦ φ.tsupport_subset (subset_tsupport φ hmem)) hx)
        simp [hφ0]
    rw [h_lhs, h_rhs]
    have hcv := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ φ (r⁻¹ * x) * F x) 0 hr
    simp only [mul_zero, inv_mul_cancel_left₀ hr.ne', smul_eq_mul] at hcv
    have hcv' : ∫ x in Ioi (0 : ℝ), φ (r⁻¹ * x) * F x =
        r * ∫ x in Ioi (0 : ℝ), F (r * x) * φ x := by
      have hcomm : ∫ x in Ioi (0 : ℝ), φ x * F (r * x) = ∫ x in Ioi (0 : ℝ), F (r * x) * φ x := by
        congr 1; ext x; ring
      rw [← hcomm, hcv, mul_inv_cancel_left₀ hr.ne']
    rw [hcv', h_scale_eq φ hr]
  obtain ⟨C, hUC, _⟩ :=
    Distribution.existsUnique_eq_ofFun_const_on_Ioi_of_isPosHomogeneous_zero U hU_hom
  refine ⟨C, ?_⟩
  exact Distribution.ofFun_injective hF_loc
    ((locallyIntegrable_const C).locallyIntegrableOn (s := Ioi 0)) hUC

/-- Proposition `Lemma Meas 1` (`(meas 1)`–`(meas 7)`): if `f : ℝ → ℝ` is measurable and
`n ↦ f (a * (n + 1))` converges to `F a` for Lebesgue-a.e. `a ∈ (0, ∞)`, then `F` is
Lebesgue-a.e. constant on `(0, ∞)`. -/
theorem ae_eq_const_Ioi_of_measurable_of_ae_tendsto_nat_mul
    {f F : ℝ → ℝ} (hf : Measurable f)
    (hF : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 (F a))) :
    ∃ C : ℝ, F =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ C := by
  have hb : ∀ x : ℝ, |Real.arctan (f x)| ≤ Real.pi / 2 := fun x ↦
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hF_atan : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ Real.arctan (f (a * ((n : ℝ) + 1)))) atTop
        (𝓝 (Real.arctan (F a))) := by
    filter_upwards [hF] with a ha
    exact (Real.continuous_arctan.tendsto _).comp ha
  obtain ⟨C₀, hC₀⟩ := ae_eq_const_Ioi_of_bdd_of_ae_tendsto_nat_mul
    (Real.continuous_arctan.measurable.comp hf) (by positivity) hb hF_atan
  refine ⟨Real.tan C₀, ?_⟩
  filter_upwards [hC₀] with a ha
  calc F a = Real.tan (Real.arctan (F a)) := (Real.tan_arctan _).symm
    _ = Real.tan C₀ := congrArg Real.tan ha

/-! ### Section 4: `Example 1` and `Example 2` -/

/-- Super-exponentially growing integer sequence `N_k` with `(k + 1) * N_k < N_{k+1}` from
`(ex 1)`. -/
def example1SeqN : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 2) * example1SeqN k + 1

private lemma example1SeqN_pos (k : ℕ) : 0 < example1SeqN k := by
  cases k <;> simp [example1SeqN]

private lemma example1SeqN_step (k : ℕ) : (k + 1) * example1SeqN k < example1SeqN (k + 1) := by
  have hpos := example1SeqN_pos k
  simp only [example1SeqN]
  nlinarith

private lemma example1SeqN_strictMono : StrictMono example1SeqN :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := example1SeqN_step k
    nlinarith [example1SeqN_pos k]

private lemma example1SeqN_ge (k : ℕ) : k + 2 ≤ example1SeqN k := by
  induction k with
  | zero => simp [example1SeqN]
  | succ k ih =>
    simp only [example1SeqN]
    nlinarith

/-- Interval width `δ_k = 2^{-(k + 1)} / (N_{k+1} + 1)` ensuring `volume (A_k) ≤ 2^{-(k + 1)}`
in `Example 1`. -/
def example1Width (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) / ((example1SeqN (k + 1) : ℝ) + 1)

private lemma example1Width_pos (k : ℕ) : 0 < example1Width k := by
  unfold example1Width; positivity

private lemma example1Width_lt_one (k : ℕ) : example1Width k < 1 := by
  unfold example1Width
  rw [div_lt_one (by positivity)]
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hN : (1 : ℝ) ≤ (example1SeqN (k + 1) : ℝ) := by
    exact_mod_cast (example1SeqN_pos (k + 1))
  linarith

/-- Open subinterval `B_k = (N_k - δ_k, N_k) ⊆ (N_k - 1, N_k)` from `Example 1`. -/
def example1Interval (k : ℕ) : Set ℝ :=
  Ioo ((example1SeqN k : ℝ) - example1Width k) (example1SeqN k : ℝ)

private lemma example1Interval_subset_Ioo (k : ℕ) :
    example1Interval k ⊆ Ioo ((example1SeqN k : ℝ) - 1) (example1SeqN k : ℝ) := by
  intro x hx
  exact ⟨by linarith [hx.1, example1Width_lt_one k], hx.2⟩

private lemma example1Interval_subset_Ioi (k : ℕ) : example1Interval k ⊆ Ioi 0 := by
  intro x hx
  have h1 := (example1Interval_subset_Ioo k hx).1
  have hN : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [mem_Ioi]
  linarith

private lemma example1Interval_disjoint_of_lt {i j : ℕ} (hlt : i < j) :
    Disjoint (example1Interval i) (example1Interval j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_upper : x < (example1SeqN i : ℝ) := hxi.2
  have hj_lower : (example1SeqN j : ℝ) - 1 < x := (example1Interval_subset_Ioo j hxj).1
  have hij_le : example1SeqN i + 1 ≤ example1SeqN j := example1SeqN_strictMono hlt
  have hij_cast : (example1SeqN i : ℝ) + 1 ≤ (example1SeqN j : ℝ) := by exact_mod_cast hij_le
  linarith

private lemma example1Interval_disjoint_of_ne {i j : ℕ} (hij : i ≠ j) :
    Disjoint (example1Interval i) (example1Interval j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact example1Interval_disjoint_of_lt hlt
  · exact (example1Interval_disjoint_of_lt hgt).symm

private lemma notMem_example1Interval_of_gt {x : ℝ} {K k : ℕ}
    (hK : x + 3 < (K : ℝ)) (hk : K ≤ k) : x ∉ example1Interval k := by
  intro hmem
  have h1 := (example1Interval_subset_Ioo k hmem).1
  have hNk : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
  have hK_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma seqN_add_half_notMem_example1Interval (k m : ℕ) :
    (example1SeqN k : ℝ) + 1 / 2 ∉ example1Interval m := by
  intro hm
  have hm_Ioo := example1Interval_subset_Ioo m hm
  by_cases hmk : m ≤ k
  · have hle : (example1SeqN m : ℝ) ≤ (example1SeqN k : ℝ) := by
      exact_mod_cast example1SeqN_strictMono.monotone hmk
    linarith [hm_Ioo.2]
  · push Not at hmk
    have hstep : (example1SeqN k : ℝ) + 3 ≤ (example1SeqN (k + 1) : ℝ) := by
      have hge := example1SeqN_ge k
      have hnat : example1SeqN k + 3 ≤ example1SeqN (k + 1) := by
        simp only [example1SeqN]
        nlinarith
      exact_mod_cast hnat
    have hle : (example1SeqN (k + 1) : ℝ) ≤ (example1SeqN m : ℝ) := by
      exact_mod_cast example1SeqN_strictMono.monotone hmk
    linarith [hm_Ioo.1]

/-- Dilated union `A_k = ⋃_{j = N_k}^{N_{k+1} - 1} j⁻¹ B_k` from `Example 1`. -/
def example1Piece (k : ℕ) : Set ℝ :=
  ⋃ j ∈ Ico (example1SeqN k) (example1SeqN (k + 1)),
    (fun x : ℝ ↦ (j : ℝ)⁻¹ * x) '' example1Interval k

/-- Limsup set `A = ⋂_{k=0}^∞ ⋃_{q=k}^∞ A_q` of measure zero from `Example 1`. -/
def example1BadSet : Set ℝ :=
  ⋂ k : ℕ, ⋃ q ≥ k, example1Piece q

/-- Measurable function `f(x) = ∑_{k=0}^∞ χ_{B_k}(x)` from `(ex 6)`. -/
def example1Fun (x : ℝ) : ℝ :=
  ∑' k : ℕ, (example1Interval k).indicator (fun _ ↦ (1 : ℝ)) x

private lemma example1Fun_eq_indicator_iUnion :
    example1Fun = (⋃ k : ℕ, example1Interval k).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x
  unfold example1Fun
  by_cases hx : x ∈ ⋃ k : ℕ, example1Interval k
  · rw [indicator_of_mem hx]
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hx
    rw [tsum_eq_single k₀]
    · exact indicator_of_mem hk₀ _
    · intro k hk
      have hdisj := example1Interval_disjoint_of_ne hk.symm
      exact indicator_of_notMem (Set.disjoint_left.1 hdisj hk₀) _
  · rw [indicator_of_notMem hx]
    have hzero : ∀ k : ℕ, (example1Interval k).indicator (fun _ ↦ (1 : ℝ)) x = 0 := fun k ↦
      indicator_of_notMem (fun hmem ↦ hx (mem_iUnion.2 ⟨k, hmem⟩)) _
    simp [hzero]

/-- `example1Fun` is Borel/Lebesgue measurable. -/
theorem example1Fun_measurable : Measurable example1Fun := by
  rw [example1Fun_eq_indicator_iUnion]
  exact measurable_const.indicator (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)

private lemma example1Piece_volume_le (q : ℕ) :
    volume (example1Piece q) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (q + 1)) := by
  have hunion : example1Piece q =
      ⋃ j ∈ Finset.Ico (example1SeqN q) (example1SeqN (q + 1)),
        ((j : ℝ)⁻¹ • example1Interval q) := by
    ext x
    simp only [example1Piece, mem_iUnion, mem_Ico, Finset.mem_Ico, mem_image, mem_smul_set,
      smul_eq_mul]
  rw [hunion]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Ico (example1SeqN q) (example1SeqN (q + 1)),
      volume ((j : ℝ)⁻¹ • example1Interval q) ≤ ENNReal.ofReal (example1Width q) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (example1SeqN_pos q) hj.1)
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.2 hj_pos.le),
      Module.finrank_self, pow_one]
    unfold example1Interval
    rw [Real.volume_Ioo, sub_sub_cancel]
    have hj_inv_le : (j : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      have : (1 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (example1SeqN_pos q) hj.1)
      exact this
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hj_pos.le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (example1Width_pos q).le hj_inv_le)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard_le : ((example1SeqN (q + 1) - example1SeqN q : ℕ) : ℝ) ≤
      (example1SeqN (q + 1) : ℝ) + 1 := by
    have : example1SeqN (q + 1) - example1SeqN q ≤ example1SeqN (q + 1) := Nat.sub_le _ _
    have h1 : ((example1SeqN (q + 1) - example1SeqN q : ℕ) : ℝ) ≤ (example1SeqN (q + 1) : ℝ) := by
      exact_mod_cast this
    linarith
  calc ((example1SeqN (q + 1) - example1SeqN q : ℕ) : ℝ) * example1Width q
      ≤ ((example1SeqN (q + 1) : ℝ) + 1) * example1Width q :=
        mul_le_mul_of_nonneg_right hcard_le (example1Width_pos q).le
    _ = (1 / 2 : ℝ) ^ (q + 1) := by
        unfold example1Width
        have hne : (example1SeqN (q + 1) : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]

/-- The limsup set `example1BadSet` has Lebesgue measure zero. -/
theorem example1BadSet_volume : volume example1BadSet = 0 := by
  have h_tail : ∀ k : ℕ, volume (⋃ q ≥ k, example1Piece q) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hsub : (⋃ q ≥ k, example1Piece q) = ⋃ m : ℕ, example1Piece (m + k) := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun ⟨q, hq, hx⟩ ↦ ⟨q - k, by rwa [Nat.sub_add_cancel hq]⟩,
        fun ⟨m, hx⟩ ↦ ⟨m + k, Nat.le_add_left k m, hx⟩⟩
    rw [hsub]
    refine (measure_iUnion_le _).trans ?_
    refine (tsum_le_tsum fun m ↦ example1Piece_volume_le (m + k)).trans ?_
    have hgeom : ∀ m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k + 1)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
      intro m
      rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]
      congr 2; ring
    simp_rw [hgeom]
    rw [ENNReal.tsum_mul_left]
    have hsum_half : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1))) ≤ 1 := by
      have hsumm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (add_left_injective 1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      have hval : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
        have h0 := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)
        have h1 : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) =
            (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
          simp_rw [pow_succ']
          exact tsum_mul_left
        rw [h1, h0]
        norm_num
      rw [hval, ENNReal.ofReal_one]
    exact mul_le_of_le_one_right' hsum_half
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hle : volume example1BadSet ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_
    have hsub_k : example1BadSet ⊆ ⋃ q ≥ k, example1Piece q :=
      iInter_subset (fun r : ℕ ↦ ⋃ q ≥ r, example1Piece q) k
    exact (measure_mono hsub_k).trans (h_tail k)
  exact le_antisymm hle bot_le

/-- For every `a ∈ (0, 1) \ example1BadSet`, `example1Fun (a * (n + 1)) → 0` as `n → ∞`. -/
theorem example1Fun_tendsto_zero_of_mem_Ioo_sdiff {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1 \ example1BadSet) :
    Tendsto (fun n : ℕ ↦ example1Fun (a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  obtain ⟨⟨ha0, ha1⟩, ha_not_bad⟩ := ha
  simp only [example1BadSet, mem_iInter, mem_iUnion, not_forall, not_exists] at ha_not_bad
  obtain ⟨k₁, hk₁⟩ := ha_not_bad
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt a⁻¹
  let k₀ : ℕ := max k₁ k₂
  let M₀ : ℕ := example1SeqN (k₀ + 1)
  refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun n hn ↦ ?_
  rw [example1Fun_eq_indicator_iUnion]
  refine indicator_of_notMem ?_ _
  simp only [mem_iUnion, not_exists]
  intro q hmem
  have hq_Ioo := example1Interval_subset_Ioo q hmem
  have ha_gt : 1 / ((k₀ : ℝ) + 1) < a := by
    have h1 : a⁻¹ < (k₀ : ℝ) + 1 := by
      have hle : (k₂ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_right k₁ k₂
      linarith
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ ha0).1 h1
  have hn_cast : (M₀ : ℝ) ≤ (n : ℝ) + 1 := by
    have : M₀ ≤ n + 1 := le_trans hn (Nat.le_succ n)
    exact_mod_cast this
  have hq_gt : k₀ < q := by
    by_contra hq_le
    push Not at hq_le
    have hstep : ((k₀ + 1 : ℕ) : ℝ) * (example1SeqN k₀ : ℝ) < (M₀ : ℝ) := by
      exact_mod_cast example1SeqN_step k₀
    have hmono : (example1SeqN q : ℝ) ≤ (example1SeqN k₀ : ℝ) := by
      exact_mod_cast example1SeqN_strictMono.monotone hq_le
    have hprod : (example1SeqN q : ℝ) < a * ((n : ℝ) + 1) := by
      calc (example1SeqN q : ℝ) ≤ (example1SeqN k₀ : ℝ) := hmono
        _ = (1 / ((k₀ : ℝ) + 1)) * (((k₀ + 1 : ℕ) : ℝ) * (example1SeqN k₀ : ℝ)) := by
            push_cast; field_simp [(by positivity : (k₀ : ℝ) + 1 ≠ 0)]
        _ < a * ((n : ℝ) + 1) := by
            refine mul_lt_mul'' ha_gt (hstep.trans_le hn_cast) (by positivity) (by positivity)
    linarith [hq_Ioo.2]
  have ha_gt_q : 1 / ((q : ℝ) + 1) < a := by
    refine lt_of_le_of_lt ?_ ha_gt
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hq_gt.le 1)
  have hj_lt : n + 1 < example1SeqN (q + 1) := by
    have h1 : (1 / ((q : ℝ) + 1)) * ((n : ℝ) + 1) < (example1SeqN q : ℝ) :=
      (mul_lt_mul_of_pos_right ha_gt_q (by positivity)).trans hq_Ioo.2
    rw [one_div_mul_eq_div] at h1
    have h2 : ((n + 1 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) * (example1SeqN q : ℝ) := by
      push_cast at h1 ⊢
      exact (div_lt_iff₀' (by positivity)).1 h1
    have h3 : n + 1 < (q + 1) * example1SeqN q := by exact_mod_cast h2
    exact h3.trans (example1SeqN_step q)
  have hj_ge : example1SeqN q ≤ n + 1 := by
    have h1 : (example1SeqN q : ℝ) - 1 < (n : ℝ) + 1 :=
      hq_Ioo.1.trans (mul_lt_of_lt_one_left (by positivity) ha1)
    have h2 : example1SeqN q < n + 2 := by
      have : (example1SeqN q : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have ha_piece : a ∈ example1Piece q := by
    refine mem_iUnion.2 ⟨n + 1, mem_iUnion.2 ⟨⟨hj_ge, hj_lt⟩, ?_⟩⟩
    refine ⟨a * ((n : ℝ) + 1), hmem, ?_⟩
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact hk₁ q ((le_max_left k₁ k₂).trans hq_gt.le) ha_piece

/-- For Lebesgue-a.e. `a ∈ (0, ∞)`, `example1Fun (a * (n + 1)) → 0` as `n → ∞`. -/
theorem example1Fun_ae_tendsto_zero :
    ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ example1Fun (a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  let T : ℕ → Set ℝ := fun m ↦ ((2 : ℝ) ^ m) • example1BadSet
  have hT_null : volume (⋃ m : ℕ, T m) = 0 := by
    refine measure_iUnion_null fun m ↦ ?_
    dsimp only [T]
    rw [Measure.addHaar_smul_of_nonneg volume (pow_nonneg zero_le_two m),
      example1BadSet_volume, mul_zero]
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null (fun a ha ↦ ?_) hT_null
  obtain ⟨ha_pos, ha_not⟩ := not_imp.1 ha
  obtain ⟨m, hm⟩ := exists_nat_gt a
  have hm_pow : a < (2 : ℝ) ^ m := by
    have hlt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at hlt
    linarith
  let x : ℝ := ((2 : ℝ) ^ m)⁻¹ * a
  have hx_pos : 0 < x := mul_pos (by positivity) ha_pos
  have hx_lt_one : x < 1 := by
    dsimp only [x]
    rw [inv_mul_lt_iff₀ (by positivity)]
    simpa using hm_pow
  by_contra ha_not_T
  have hx_not_bad : x ∉ example1BadSet := by
    intro hx_bad
    apply ha_not_T
    refine mem_iUnion.2 ⟨m, ⟨x, hx_bad, ?_⟩⟩
    dsimp only [x]
    rw [smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  have hlim_x := example1Fun_tendsto_zero_of_mem_Ioo_sdiff ⟨⟨hx_pos, hx_lt_one⟩, hx_not_bad⟩
  have hlim_a := tendsto_nat_mul_nat_mul hlim_x (pow_pos (by decide : 0 < 2) m)
  have ha_eq : a = x * ((2 ^ m : ℕ) : ℝ) := by
    dsimp only [x]
    push_cast
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [← ha_eq] at hlim_a
  exact ha_not hlim_a

/-- No function equal Lebesgue-a.e. to `example1Fun` on `(0, ∞)` has a limit as `x → ∞`. -/
theorem example1Fun_not_tendsto_atTop_of_ae_eq {f' : ℝ → ℝ}
    (hf' : f' =ᵐ[volume.restrict (Ioi 0)] example1Fun) :
    ¬ ∃ L : ℝ, Tendsto f' atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hae : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → f' x = example1Fun x :=
    (ae_restrict_iff' measurableSet_Ioi).1 hf'
  have hex_one : ∀ k : ℕ, ∃ ξ : ℝ, (example1SeqN k : ℝ) - 1 < ξ ∧ f' ξ = 1 := by
    intro k
    have hpos_vol : 0 < volume (example1Interval k) := by
      unfold example1Interval
      rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_pos]
      exact example1Width_pos k
    have h0 : volume (example1Interval k ∩ {x : ℝ | f' x ≠ example1Fun x}) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
      exact not_imp.2 ⟨example1Interval_subset_Ioi k hx.1, hx.2⟩
    have hex : ∃ ξ ∈ example1Interval k, ¬ f' ξ ≠ example1Fun ξ := by
      by_contra hall
      push Not at hall
      have hsub : example1Interval k ⊆ example1Interval k ∩ {x : ℝ | f' x ≠ example1Fun x} :=
        fun x hx ↦ ⟨hx, hall x hx⟩
      have hvol0 : volume (example1Interval k) = 0 :=
        le_antisymm ((measure_mono hsub).trans h0.le) bot_le
      exact hpos_vol.ne hvol0.symm
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hex
    push Not at hξ_eq
    refine ⟨ξ, (example1Interval_subset_Ioo k hξ_mem).1, ?_⟩
    rw [hξ_eq, example1Fun_eq_indicator_iUnion, indicator_of_mem (mem_iUnion.2 ⟨k, hξ_mem⟩)]
  have hex_zero : ∀ k : ℕ, ∃ η : ℝ, (example1SeqN k : ℝ) < η ∧ f' η = 0 := by
    intro k
    let J : Set ℝ := Ioo ((example1SeqN k : ℝ) + 1 / 4) ((example1SeqN k : ℝ) + 3 / 4)
    have hJ_pos : 0 < volume J := by
      dsimp only [J]
      rw [Real.volume_Ioo]
      norm_num
    have hJ_Ioi : J ⊆ Ioi (0 : ℝ) := fun x hx ↦ by
      have hN : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [mem_Ioi]
      linarith [hx.1]
    have hJ_zero : ∀ y ∈ J, example1Fun y = 0 := by
      intro y hy
      rw [example1Fun_eq_indicator_iUnion]
      refine indicator_of_notMem ?_ _
      simp only [mem_iUnion, not_exists]
      intro m hm
      have hm_Ioo := example1Interval_subset_Ioo m hm
      by_cases hmk : m ≤ k
      · have hle : (example1SeqN m : ℝ) ≤ (example1SeqN k : ℝ) := by
          exact_mod_cast example1SeqN_strictMono.monotone hmk
        linarith [hy.1, hm_Ioo.2]
      · push Not at hmk
        have hstep : (example1SeqN k : ℝ) + 3 ≤ (example1SeqN (k + 1) : ℝ) := by
          have hge := example1SeqN_ge k
          have hnat : example1SeqN k + 3 ≤ example1SeqN (k + 1) := by
            simp only [example1SeqN]
            nlinarith
          exact_mod_cast hnat
        have hle : (example1SeqN (k + 1) : ℝ) ≤ (example1SeqN m : ℝ) := by
          exact_mod_cast example1SeqN_strictMono.monotone hmk
        linarith [hy.2, hm_Ioo.1]
    have h0 : volume (J ∩ {x : ℝ | f' x ≠ example1Fun x}) = 0 :=
      measure_mono_null (fun x hx ↦ not_imp.2 ⟨hJ_Ioi hx.1, hx.2⟩) (ae_iff.1 hae)
    have hex : ∃ η ∈ J, ¬ f' η ≠ example1Fun η := by
      by_contra hall
      push Not at hall
      have hsub : J ⊆ J ∩ {x : ℝ | f' x ≠ example1Fun x} := fun x hx ↦ ⟨hx, hall x hx⟩
      have hvol0 : volume J = 0 := le_antisymm ((measure_mono hsub).trans h0.le) bot_le
      exact hJ_pos.ne hvol0.symm
    obtain ⟨η, hη_mem, hη_eq⟩ := hex
    push Not at hη_eq
    exact ⟨η, by linarith [hη_mem.1], by rw [hη_eq, hJ_zero η hη_mem]⟩
  choose ξ hξ_gt hξ_val using hex_one
  choose η hη_gt hη_val using hex_zero
  have hξ_top : Tendsto ξ atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hNk : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
    linarith [hξ_gt k]
  have hη_top : Tendsto η atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hNk : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
    linarith [hη_gt k]
  have hL1 : L = 1 :=
    tendsto_nhds_unique (hL.comp hξ_top)
      (tendsto_const_nhds (x := (1 : ℝ)).congr fun k ↦ (hξ_val k).symm)
  have hL0 : L = 0 :=
    tendsto_nhds_unique (hL.comp hη_top)
      (tendsto_const_nhds (x := (0 : ℝ)).congr fun k ↦ (hη_val k).symm)
  linarith

private def example2Tent (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |x - ((example1SeqN k : ℝ) - example1Width k / 2)| / (example1Width k / 2))

private lemma example2Tent_continuous (k : ℕ) : Continuous (example2Tent k) := by
  unfold example2Tent
  exact continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))

private lemma example2Tent_eq_zero_of_notMem {k : ℕ} {x : ℝ} (hx : x ∉ example1Interval k) :
    example2Tent k x = 0 := by
  unfold example2Tent
  have hw := example1Width_pos k
  rw [max_eq_left_iff, sub_nonpos, one_le_div (half_pos hw)]
  simp only [example1Interval, mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hle | hge
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private lemma example2Tent_nonneg_and_le (k : ℕ) (x : ℝ) :
    0 ≤ example2Tent k x ∧
      example2Tent k x ≤ (example1Interval k).indicator (fun _ ↦ (1 : ℝ)) x := by
  refine ⟨le_max_left _ _, ?_⟩
  by_cases hx : x ∈ example1Interval k
  · rw [indicator_of_mem hx]
    unfold example2Tent
    refine max_le zero_le_one ?_
    have hdiv :
        0 ≤ |x - ((example1SeqN k : ℝ) - example1Width k / 2)| / (example1Width k / 2) :=
      div_nonneg (abs_nonneg _) (half_pos (example1Width_pos k)).le
    linarith
  · rw [indicator_of_notMem hx, example2Tent_eq_zero_of_notMem hx]

/-- Continuous tent function `g(x) = ∑_{k=0}^∞ example2Tent k x` on `ℝ` from `Example 2`. -/
def example2Fun (x : ℝ) : ℝ :=
  ∑' k : ℕ, example2Tent k x

/-- `example2Fun` is continuous on `ℝ`. -/
theorem example2Fun_continuous : Continuous example2Fun := by
  have hcont_fin : ∀ N : ℕ, Continuous fun x : ℝ ↦ ∑ k ∈ Finset.range N, example2Tent k x := by
    intro N
    induction N with
    | zero => simp [continuous_const]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (example2Tent_continuous N)
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K, hK⟩ := exists_nat_gt (|x₀| + 4)
  have h_eq : EqOn example2Fun (fun x : ℝ ↦ ∑ k ∈ Finset.range K, example2Tent k x)
      (Ioo (x₀ - 1) (x₀ + 1)) := by
    intro x hx
    unfold example2Fun
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    refine example2Tent_eq_zero_of_notMem (notMem_example1Interval_of_gt ?_ hk)
    linarith [hx.2, le_abs_self x₀]
  exact (hcont_fin K).continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) h_eq)

/-- `0 ≤ example2Fun x ≤ example1Fun x` for every `x : ℝ`. -/
theorem example2Fun_nonneg_and_le (x : ℝ) :
    0 ≤ example2Fun x ∧ example2Fun x ≤ example1Fun x := by
  obtain ⟨K, hK⟩ := exists_nat_gt (|x| + 3)
  have hK_bound : x + 3 < (K : ℝ) := by linarith [le_abs_self x]
  have hsumm_tent : Summable fun k : ℕ ↦ example2Tent k x :=
    summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦
      example2Tent_eq_zero_of_notMem
        (notMem_example1Interval_of_gt hK_bound (not_lt.1 (Finset.mem_range.not.1 hk)))
  have hsumm_ind : Summable fun k : ℕ ↦ (example1Interval k).indicator (fun _ ↦ (1 : ℝ)) x :=
    summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦
      indicator_of_notMem
        (notMem_example1Interval_of_gt hK_bound (not_lt.1 (Finset.mem_range.not.1 hk))) _
  refine ⟨tsum_nonneg fun k ↦ (example2Tent_nonneg_and_le k x).1, ?_⟩
  exact hsumm_tent.tsum_le_tsum (fun k ↦ (example2Tent_nonneg_and_le k x).2) hsumm_ind

/-- For every `k : ℕ`, there exists `ξ ∈ example1Interval k` with `example2Fun ξ = 1`. -/
theorem example2Fun_exists_eq_one (k : ℕ) :
    ∃ ξ ∈ example1Interval k, example2Fun ξ = 1 := by
  let ξ : ℝ := (example1SeqN k : ℝ) - example1Width k / 2
  have hξ_mem : ξ ∈ example1Interval k := by
    have hw := example1Width_pos k
    exact ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  unfold example2Fun
  rw [tsum_eq_single k]
  · simp [example2Tent, ξ]
  · intro m hm
    exact example2Tent_eq_zero_of_notMem
      (Set.disjoint_left.1 (example1Interval_disjoint_of_ne hm.symm) hξ_mem)

/-- For Lebesgue-a.e. `a ∈ (0, ∞)`, `example2Fun (a * (n + 1)) → 0` as `n → ∞`. -/
theorem example2Fun_ae_tendsto_zero :
    ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ example2Fun (a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  filter_upwards [example1Fun_ae_tendsto_zero] with a ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun n ↦ (example2Fun_nonneg_and_le _).1)
    (fun n ↦ (example2Fun_nonneg_and_le _).2)

/-- `example2Fun` does not have a limit as `x → ∞`. -/
theorem example2Fun_not_tendsto_atTop :
    ¬ ∃ L : ℝ, Tendsto example2Fun atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  choose ξ hξ_mem hξ_one using example2Fun_exists_eq_one
  let η : ℕ → ℝ := fun k ↦ (example1SeqN k : ℝ) + 1 / 2
  have hη_zero : ∀ k : ℕ, example2Fun (η k) = 0 := fun k ↦ by
    refine le_antisymm ?_ (example2Fun_nonneg_and_le _).1
    refine (example2Fun_nonneg_and_le _).2.trans ?_
    rw [example1Fun_eq_indicator_iUnion]
    refine le_of_eq (indicator_of_notMem ?_ _)
    simp only [mem_iUnion, not_exists]
    intro m hm
    exact seqN_add_half_notMem_example1Interval k m hm
  have hξ_top : Tendsto ξ atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hNk : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
    linarith [(example1Interval_subset_Ioo k (hξ_mem k)).1]
  have hη_top : Tendsto η atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hNk : (k : ℝ) + 2 ≤ (example1SeqN k : ℝ) := by exact_mod_cast example1SeqN_ge k
    dsimp [η]
    linarith
  have hL1 : L = 1 :=
    tendsto_nhds_unique (hL.comp hξ_top)
      (tendsto_const_nhds (x := (1 : ℝ)).congr fun k ↦ (hξ_one k).symm)
  have hL0 : L = 0 :=
    tendsto_nhds_unique (hL.comp hη_top)
      (tendsto_const_nhds (x := (0 : ℝ)).congr fun k ↦ (hη_zero k).symm)
  linarith

/-- `example2Fun (a * (n + 1)) → 0` fails to hold for every `a > 0`. -/
theorem example2Fun_not_forall_tendsto_zero :
    ¬ ∀ a > 0, Tendsto (fun n : ℕ ↦ example2Fun (a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  intro hall
  obtain ⟨L, _, hlim⟩ := tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul
    example2Fun_continuous.continuousOn hall
  exact example2Fun_not_tendsto_atTop ⟨L, hlim⟩

/-! ### Section 4: `Prop. DD 2` (Convergence in relative measure) -/

private lemma continuousOn_measure_Icc_inter {S : Set ℝ} (hS : MeasurableSet S)
    {C : ℝ} (hC : 1 < C) :
    ContinuousOn (fun x : ℝ ↦ (volume (Icc x (C * x) ∩ S)).toReal) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  let K : Set ℝ := Icc (x₀ / 2) (2 * C * x₀)
  let bound : ℝ → ℝ := K.indicator fun _ ↦ 1
  have hbound_int : Integrable bound volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have heq : EqOn (fun x : ℝ ↦ (volume (Icc x (C * x) ∩ S)).toReal)
      (fun x : ℝ ↦ ∫ t : ℝ, (Icc x (C * x) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t)
      (Ioo (x₀ / 2) (2 * x₀)) := by
    intro x _
    exact (integral_indicator_one (measurableSet_Icc.inter hS)).symm
  have hlim_int : Tendsto
      (fun x : ℝ ↦ ∫ t : ℝ, (Icc x (C * x) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t)
      (𝓝[Ioo (x₀ / 2) (2 * x₀)] x₀)
      (𝓝 (∫ t : ℝ, (Icc x₀ (C * x₀) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_
      exact (measurable_const.indicator (measurableSet_Icc.inter hS)).aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      by_cases ht : t ∈ Icc x (C * x) ∩ S
      · have htK : t ∈ K := ⟨by linarith [hx.1, ht.1.1], by nlinarith [hx.2, ht.1.2]⟩
        simp [bound, indicator_of_mem ht, indicator_of_mem htK]
      · simp only [indicator_of_notMem ht]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) t
    · have hnull : volume ({x₀, C * x₀} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      rw [ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hnull
      by_contra ht_not
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht_not
      apply ht
      by_cases ht_in : x₀ < t ∧ t < C * x₀
      · have hev : ∀ᶠ y in 𝓝[Ioo (x₀ / 2) (2 * x₀)] x₀,
            (Icc y (C * y) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t =
              (Icc x₀ (C * x₀) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t := by
          have h1 : Iio t ∈ 𝓝 x₀ := Iio_mem_nhds ht_in.1
          have h2 : {y : ℝ | t < C * y} ∈ 𝓝 x₀ :=
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds ht_in.2
          filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem h1 h2)] with y hy
          have hyt : y < t := hy.1
          have htCy : t < C * y := hy.2
          by_cases htS : t ∈ S
          · simp [indicator_of_mem, hyt.le, htCy.le, ht_in.1.le, ht_in.2.le, htS]
          · simp [indicator_of_notMem, htS]
        exact (tendsto_const_nhds
          (x := (Icc x₀ (C * x₀) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t)).congr'
            (EventuallyEq.symm hev)
      · have ht_out : t < x₀ ∨ C * x₀ < t := by
          rcases lt_trichotomy t x₀ with hlt | rfl | hgt
          · exact Or.inl hlt
          · exact absurd rfl ht_not.1
          · rcases lt_trichotomy t (C * x₀) with hlt2 | rfl | hgt2
            · exact absurd ⟨hgt, hlt2⟩ ht_in
            · exact absurd rfl ht_not.2
            · exact Or.inr hgt2
        have h_at_x₀ : (Icc x₀ (C * x₀) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          rcases ht_out with hlt | hgt
          · linarith [hmem.1.1]
          · linarith [hmem.1.2]
        rw [h_at_x₀]
        have hev : ∀ᶠ y in 𝓝[Ioo (x₀ / 2) (2 * x₀)] x₀,
            (Icc y (C * y) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
          rcases ht_out with hlt | hgt
          · have h1 : Ioi t ∈ 𝓝 x₀ := Ioi_mem_nhds hlt
            filter_upwards [nhdsWithin_le_nhds h1] with y hy
            have hty : t < y := hy
            refine indicator_of_notMem (fun hmem ↦ ?_) _
            linarith [hmem.1.1]
          · have h2 : {y : ℝ | C * y < t} ∈ 𝓝 x₀ :=
              (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds hgt
            filter_upwards [nhdsWithin_le_nhds h2] with y hy
            have hCyt : C * y < t := hy
            refine indicator_of_notMem (fun hmem ↦ ?_) _
            linarith [hmem.1.2]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (EventuallyEq.symm hev)
  have hx₀_eq : (volume (Icc x₀ (C * x₀) ∩ S)).toReal =
      ∫ t : ℝ, (Icc x₀ (C * x₀) ∩ S).indicator (fun _ ↦ (1 : ℝ)) t :=
    heq ⟨half_lt_self hx₀_pos, by linarith⟩
  have hcont_x₀ : ContinuousWithinAt
      (fun x : ℝ ↦ (volume (Icc x (C * x) ∩ S)).toReal) (Ioo (x₀ / 2) (2 * x₀)) x₀ := by
    rw [ContinuousWithinAt, hx₀_eq]
    exact hlim_int.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (heq hx).symm)
  exact hcont_x₀.mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨half_lt_self hx₀_pos, by linarith⟩))

/-- Proposition `Prop. DD 2` (`(meas 9)`–`(meas 10)`): if `f : ℝ → ℝ` is measurable and
`n ↦ f (a * (n + 1))` converges to `L` for Lebesgue-a.e. `a ∈ (0, ∞)`, then for every `ε > 0`
and `C > 1`, the relative Lebesgue measure of `{t ∈ [x, C * x] | ε < |f t - L|}` in `[x, C * x]`
tends to `0` as `x → ∞`. -/
theorem tendsto_measure_div_measure_Icc_atTop_of_ae_tendsto_nat_mul
    {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ}
    (hF : ∀ᵐ a ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ ↦ f (a * ((n : ℝ) + 1))) atTop (𝓝 L))
    {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    Tendsto
      (fun x : ℝ ↦
        (volume {t ∈ Icc x (C * x) | ε < |f t - L|}).toReal /
          (volume (Icc x (C * x))).toReal)
      atTop (𝓝 0) := by
  let S : Set ℝ := {t : ℝ | ε < |f t - L|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (hf.sub measurable_const).norm
  have hC_sub : 0 < C - 1 := sub_pos.2 hC
  let G : ℝ → ℝ := fun x ↦ (volume (Icc x (C * x) ∩ S)).toReal / ((C - 1) * x)
  have hG_cont : ContinuousOn G (Ioi 0) := by
    refine (continuousOn_measure_Icc_inter hS hC).div
      (continuousOn_const.mul continuousOn_id) fun x hx ↦ ?_
    exact mul_ne_zero hC_sub.ne' (ne_of_gt hx)
  have hG_lim : ∀ a > 0, Tendsto (fun n : ℕ ↦ G (a * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    intro a ha
    let E : ℕ → Set ℝ := fun n ↦ Icc a (C * a) ∩ {s : ℝ | ε < |f (s * ((n : ℝ) + 1)) - L|}
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
      measurableSet_Icc.inter
        (measurableSet_lt measurable_const
          ((hf.comp (measurable_id.mul measurable_const)).sub measurable_const).norm)
    have hG_eq : ∀ n : ℕ, G (a * ((n : ℝ) + 1)) = (volume (E n)).toReal / ((C - 1) * a) := by
      intro n
      let r : ℝ := (n : ℝ) + 1
      have hr : 0 < r := by positivity
      have himg : r • E n = Icc (a * r) (C * (a * r)) ∩ S := by
        ext t
        simp only [mem_smul_set, smul_eq_mul, mem_inter_iff, mem_Icc, mem_ofPred_eq, E, S]
        refine ⟨fun ⟨s, ⟨⟨hs1, hs2⟩, hsS⟩, hst⟩ ↦ ?_, fun ⟨⟨ht1, ht2⟩, htS⟩ ↦ ?_⟩
        · subst hst
          refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
          simpa [mul_comm r s] using hsS
        · refine ⟨r⁻¹ * t, ⟨⟨?_, ?_⟩, ?_⟩, mul_inv_cancel_left₀ hr.ne' t⟩
          · exact (le_inv_mul_iff₀ hr).2 (by linarith)
          · exact (inv_mul_le_iff₀ hr).2 (by nlinarith)
          · have htr : r⁻¹ * t * r = t := by field_simp [hr.ne']
            rw [htr]
            exact htS
      dsimp only [G]
      rw [← himg, Measure.addHaar_smul_of_nonneg volume hr.le, Module.finrank_self, pow_one,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
      have hca : (C - 1) * (a * r) = r * ((C - 1) * a) := by ring
      rw [hca, mul_div_mul_left _ _ hr.ne']
    simp_rw [hG_eq]
    have hlim_num : Tendsto (fun n : ℕ ↦ (volume (E n)).toReal) atTop (𝓝 0) := by
      have heq_int : ∀ n : ℕ, (volume (E n)).toReal =
          ∫ s : ℝ, (E n).indicator (fun _ ↦ (1 : ℝ)) s := fun n ↦
        (integral_indicator_one (hE_meas n)).symm
      simp_rw [heq_int]
      have hbound_int : Integrable ((Icc a (C * a)).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
          measurableSet_Icc
      have hzero_int : (∫ s : ℝ, (0 : ℝ)) = 0 := integral_zero ℝ ℝ
      rw [← hzero_int]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        ((Icc a (C * a)).indicator (fun _ ↦ (1 : ℝ))) ?_ hbound_int ?_ ?_
      · intro n
        exact (measurable_const.indicator (hE_meas n)).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact indicator_le_indicator_of_subset inter_subset_left (fun _ ↦ zero_le_one) s
      · have hae_Icc : ∀ᵐ s ∂volume, s ∈ Icc a (C * a) →
            Tendsto (fun n : ℕ ↦ f (s * ((n : ℝ) + 1))) atTop (𝓝 L) := by
          have h1 := (ae_restrict_iff' measurableSet_Ioi).1 hF
          filter_upwards [h1] with s hs hs_Icc
          exact hs (lt_of_lt_of_le ha hs_Icc.1)
        filter_upwards [hae_Icc] with s hs
        by_cases hs_in : s ∈ Icc a (C * a)
        · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hs hs_in) ε hε
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          dsimp only [E] at hmem
          have hgt : ε < |f (s * ((n : ℝ) + 1)) - L| := hmem.2
          have hdist := hN n hn
          rw [Real.dist_eq] at hdist
          linarith
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          dsimp only [E] at hmem
          exact hs_in hmem.1
    simpa using hlim_num.div_const ((C - 1) * a)
  obtain ⟨L₀, hL₀, hG_top⟩ := tendsto_atTop_of_continuousOn_Ioi_of_tendsto_nat_mul hG_cont hG_lim
  have hL₀_zero : L₀ = 0 := (hL₀ 1 zero_lt_one).symm
  rw [hL₀_zero] at hG_top
  refine hG_top.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  dsimp only [G]
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith)]
  have hset : {t ∈ Icc x (C * x) | ε < |f t - L|} = Icc x (C * x) ∩ S := rfl
  rw [hset]
  ring_nf

end MeasurableCase

end Papers.arxiv_2102_13641
