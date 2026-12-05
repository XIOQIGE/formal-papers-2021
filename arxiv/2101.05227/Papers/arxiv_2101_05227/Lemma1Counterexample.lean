module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.Instances.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample to Literal Lemma 1 of `arXiv:2101.05227`

This module constructs an explicit counterexample disproving the literal statement of Lemma 1 in
A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
(`main.tex:93-108`), using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Construction Overview

* Measure space $(X, m)$ with $X = \mathbb{R} \oplus \mathbb{N}$ and
  $m = \mathrm{Lebesgue} \oplus \mathrm{count}$.
* Metric measure space $(\Omega, \mu)$ with $\Omega = \mathbb{N}$ and
  $\mu = \sum_{k=0}^\infty 2^{-(k+1)} \delta_k$.
* Boole's weak-$(1,1)$ inequality for finite sums of real Cauchy kernels with distinct poles,
  extended to complex $\ell^1(\mathbb{N})$ sequences via convergence in measure and a Hamel basis
  of $\ell^1(\mathbb{N}, \mathbb{C})$ so that every element of `Lemma1CounterexampleSpace` is a
  genuinely $m$-measurable function on $\mathbb{R} \oplus \mathbb{N}$ with exact pointwise vector
  space operations.

## Main declarations

* `Papers.«arxiv-2101.05227».lemma1CounterexampleMeasure` and
  `Papers.«arxiv-2101.05227».lemma1CounterexampleMu`
* `Papers.«arxiv-2101.05227».Lemma1CounterexampleSpace`
* `Papers.«arxiv-2101.05227».lemma1CounterexampleFun`
* `Papers.«arxiv-2101.05227».lemma1Counterexample_holds`
* `Papers.«arxiv-2101.05227».not_lemma1_bochner_integral_eval_ae`
-/

open scoped Topology ENNReal NNReal
open Filter MeasureTheory Set

public section

namespace Papers.arxiv_2101_05227

/-! ### Measure Spaces `(X, m)` and `(Ω, μ)` -/

/-- The underlying measure `m = volume ⊕ count` on `ℝ ⊕ ℕ`. -/
noncomputable def lemma1CounterexampleMeasure : Measure (ℝ ⊕ ℕ) :=
  volume.map Sum.inl + Measure.count.map Sum.inr

/-- The positive finite atomic Radon measure `μ = ∑_{k} 2^{-(k+1)} δ_k` on `ℕ`. -/
noncomputable def lemma1CounterexampleMu : Measure ℕ :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k)

private theorem lemma1CounterexampleMeasure_inl_image {s : Set ℝ} (hs : MeasurableSet s) :
    lemma1CounterexampleMeasure (Sum.inl '' s) = volume s := by
  rw [lemma1CounterexampleMeasure, add_apply,
    Measure.map_apply measurable_inl (measurableSet_inl_image.mpr hs),
    Measure.map_apply measurable_inr (measurableSet_inl_image.mpr hs),
    show Sum.inl ⁻¹' (Sum.inl '' s : Set (ℝ ⊕ ℕ)) = s by ext; simp,
    show Sum.inr ⁻¹' (Sum.inl '' s : Set (ℝ ⊕ ℕ)) = ∅ by ext; simp, measure_empty, add_zero]

theorem sigmaFinite_lemma1CounterexampleMeasure :
    SigmaFinite lemma1CounterexampleMeasure := by
  let S : ℕ → Set (ℝ ⊕ ℕ) := fun n ↦ (Sum.inl '' Set.Icc (-(n : ℝ)) n) ∪ (Sum.inr '' Set.Iic n)
  refine ⟨⟨⟨S, fun _ ↦ Set.mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · have hm : MeasurableSet (S n) := (measurableSet_inl_image.mpr measurableSet_Icc).union
      (measurableSet_inr_image.mpr measurableSet_Iic)
    rw [lemma1CounterexampleMeasure, add_apply, Measure.map_apply measurable_inl hm,
      Measure.map_apply measurable_inr hm,
      show Sum.inl ⁻¹' S n = Set.Icc (-(n : ℝ)) n by ext; simp [S],
      show Sum.inr ⁻¹' S n = Set.Iic n by ext; simp [S],
      Measure.count_apply_finite _ (Set.finite_Iic n)]
    exact ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, ENNReal.natCast_lt_top _⟩
  · ext (x | k)
    · obtain ⟨n, hn⟩ := exists_nat_ge |x|
      simpa [S] using ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
    · simpa [S] using ⟨k, le_rfl⟩

theorem isFiniteMeasure_lemma1CounterexampleMu :
    IsFiniteMeasure lemma1CounterexampleMu := by
  refine ⟨?_⟩
  rw [lemma1CounterexampleMu, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hsum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

theorem lemma1CounterexampleMu_singleton (k : ℕ) :
    lemma1CounterexampleMu {k} = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
  rw [lemma1CounterexampleMu, Measure.sum_apply _ (MeasurableSet.singleton k), tsum_eq_single k]
  exacts [by simp, fun j hj ↦ by simp [hj]]

theorem lemma1CounterexampleMu_pos_of_nonempty (s : Set ℕ) (hs : s.Nonempty) :
    0 < lemma1CounterexampleMu s := by
  obtain ⟨k, hk⟩ := hs
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hk))
  rw [lemma1CounterexampleMu_singleton, ENNReal.ofReal_pos]; positivity

private theorem ae_lemma1Measure_iff {P : ℝ ⊕ ℕ → Prop} :
    (∀ᵐ z ∂lemma1CounterexampleMeasure, P z) ↔
      (∀ᵐ x ∂volume, P (Sum.inl x)) ∧ (∀ k : ℕ, P (Sum.inr k)) := by
  constructor
  · intro h
    refine ⟨ae_of_ae_map measurable_inl.aemeasurable (ae_mono (Measure.le_add_right le_rfl) h),
      fun k ↦ by_contra fun hnot ↦ ?_⟩
    have hms : MeasurableSet ({Sum.inr k} : Set (ℝ ⊕ ℕ)) :=
      (show ({Sum.inr k} : Set (ℝ ⊕ ℕ)) = Sum.inr '' {k} by ext (x | j) <;> simp) ▸
        measurableSet_inr_image.mpr (MeasurableSet.singleton k)
    have hk : lemma1CounterexampleMeasure {Sum.inr k} ≠ 0 := by
      rw [lemma1CounterexampleMeasure, add_apply, Measure.map_apply measurable_inl hms,
        Measure.map_apply measurable_inr hms,
        show Sum.inl ⁻¹' ({Sum.inr k} : Set (ℝ ⊕ ℕ)) = ∅ by ext; simp,
        show Sum.inr ⁻¹' ({Sum.inr k} : Set (ℝ ⊕ ℕ)) = {k} by ext; simp]
      simp
    exact hk (measure_mono_null (Set.singleton_subset_iff.mpr hnot) h)
  · rintro ⟨hvol, hnat⟩
    obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hvol)
    rw [ae_iff]
    refine measure_mono_null (t := Sum.inl '' N)
      (fun z hz ↦ match z with
        | Sum.inl x => ⟨x, hN_sub hz, rfl⟩
        | Sum.inr k => False.elim (hz (hnat k)))
      ((lemma1CounterexampleMeasure_inl_image hN_meas).trans hN_vol)

/-! ### Dyadic Rationals `q` and Weights `a` -/

private noncomputable def dyadicQ (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (((k - 2 ^ Nat.log 2 k : ℕ) : ℝ) + 1 / 2) / (2 : ℝ) ^ Nat.log 2 k

private noncomputable def dyadicA (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 / 100 : ℝ) * (2 : ℝ)⁻¹ ^ Nat.log 2 k / ((Nat.log 2 k + 2 : ℝ) ^ 2)

private theorem dyadicQ_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    dyadicQ k = (((k - 2 ^ Nat.log 2 k : ℕ) : ℝ) + 1 / 2) / (2 : ℝ) ^ Nat.log 2 k := by
  simp [dyadicQ, hk]

private theorem dyadicA_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    dyadicA k = (1 / 100 : ℝ) * (2 : ℝ)⁻¹ ^ Nat.log 2 k / ((Nat.log 2 k + 2 : ℝ) ^ 2) := by
  simp [dyadicA, hk]

private theorem dyadicA_pos (k : ℕ) : 0 < dyadicA (k + 1) := by
  rw [dyadicA_of_ne_zero (Nat.succ_ne_zero k)]; positivity

private theorem dyadicA_nonneg (k : ℕ) : 0 ≤ dyadicA k := by
  rcases k with _ | k <;> [simp [dyadicA]; exact (dyadicA_pos k).le]

private theorem dyadicQ_mem_Ioo {k : ℕ} (hk : k ≠ 0) : dyadicQ k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [dyadicQ_of_ne_zero hk]
  have hm_le := Nat.pow_log_le_self 2 hk
  have hk_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  have h1 : ((k - 2 ^ Nat.log 2 k : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.log 2 k := by
    exact_mod_cast (by omega : k - 2 ^ Nat.log 2 k + 1 ≤ 2 ^ Nat.log 2 k)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem dyadicQ_inj_pos : ∀ {k₁ k₂ : ℕ}, k₁ ≠ 0 → k₂ ≠ 0 →
    dyadicQ k₁ = dyadicQ k₂ → k₁ = k₂ := by
  suffices h : ∀ {k₁ k₂ : ℕ}, k₁ ≠ 0 → k₂ ≠ 0 → Nat.log 2 k₁ ≤ Nat.log 2 k₂ →
      dyadicQ k₁ = dyadicQ k₂ → k₁ = k₂ from fun {k₁ k₂} hk₁ hk₂ heq ↦
    (le_total (Nat.log 2 k₁) (Nat.log 2 k₂)).elim (h hk₁ hk₂ · heq)
      (fun hle ↦ (h hk₂ hk₁ hle heq.symm).symm)
  intro k₁ k₂ hk₁ hk₂ hmlog heq
  rw [dyadicQ_of_ne_zero hk₁, dyadicQ_of_ne_zero hk₂] at heq
  set m₁ := Nat.log 2 k₁; set m₂ := Nat.log 2 k₂
  have hrew (j m : ℕ) : (((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m) =
      ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by push_cast; rw [pow_succ']; ring
  rw [hrew, hrew] at heq
  have hpow : (2 : ℝ) ^ (m₂ + 1) = (2 : ℝ) ^ (m₁ + 1) * (2 : ℝ) ^ (m₂ - m₁) := by
    rw [← pow_add]; congr 1; omega
  rw [div_eq_div_iff (by positivity) (by positivity), hpow] at heq
  have hmul : ((2 * (k₁ - 2 ^ m₁) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m₂ - m₁) =
      ((2 * (k₂ - 2 ^ m₂) + 1 : ℕ) : ℝ) :=
    mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (m₁ + 1) ≠ 0) (by linear_combination heq)
  have hnat : (2 * (k₁ - 2 ^ m₁) + 1) * 2 ^ (m₂ - m₁) = 2 * (k₂ - 2 ^ m₂) + 1 := by
    exact_mod_cast hmul
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have : 2 ∣ 2 * (k₂ - 2 ^ m₂) + 1 := hnat ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    omega
  rw [hm_eq, Nat.sub_self, pow_zero, mul_one] at hnat
  have hk1_le : 2 ^ m₁ ≤ k₁ := Nat.pow_log_le_self 2 hk₁
  have hk2_le : 2 ^ m₂ ≤ k₂ := Nat.pow_log_le_self 2 hk₂
  rw [hm_eq] at hk1_le; omega

private theorem dyadicQ_succ_injective : Function.Injective (fun k : ℕ ↦ dyadicQ (k + 1)) :=
  fun a b h ↦ Nat.succ.inj (dyadicQ_inj_pos (Nat.succ_ne_zero a) (Nat.succ_ne_zero b) h)

private theorem nat_log2_eq_of_mem_Ico {k m : ℕ} (hk : 2 ^ m ≤ k ∧ k < 2 ^ (m + 1)) :
    Nat.log 2 k = m :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by have := Nat.one_le_pow m 2 (by norm_num); omega⟩)).mpr hk

private theorem ico_pow_pairwiseDisjoint (c : ℕ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) (fun m ↦ Finset.Ico (2 ^ m - c) (2 ^ (m + 1) - c)) := by
  intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro k hka hkb
  rw [Finset.mem_Ico] at hka hkb
  rcases lt_or_gt_of_ne hab with h | h <;>
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h <;> omega

private theorem pow_Ico_pairwiseDisjoint (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) (fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
  simpa only [Nat.sub_zero] using ico_pow_pairwiseDisjoint 0 s

private theorem biUnion_pow_Ico (N : ℕ) :
    (Finset.range N).biUnion (fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1))) =
      Finset.Ico (1 : ℕ) (2 ^ N) := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨m, hm, hk1, hk2⟩
    have := Nat.one_le_pow m 2 (by norm_num)
    have : 2 ^ (m + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  · rintro ⟨hk1, hk2⟩
    refine ⟨Nat.log 2 k, ?_, Nat.pow_log_le_self 2 (by omega),
      Nat.lt_pow_succ_log_self (by norm_num) k⟩
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    have := Nat.pow_log_le_self 2 (by omega : k ≠ 0); omega

private theorem dyadicA_sum_block (m : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), dyadicA k = (1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2) := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
      dyadicA k = (1 / 100 : ℝ) * (2 : ℝ)⁻¹ ^ m / ((m + 2 : ℝ) ^ 2) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk; have := Nat.one_le_pow m 2 (by norm_num)
    rw [dyadicA_of_ne_zero (by omega), nat_log2_eq_of_mem_Ico hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
    show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ']; omega, nsmul_eq_mul]
  have h2pow : ((2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m = 1 := by
    push_cast; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  calc _ = (1 / 100 : ℝ) * (((2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m) / (m + 2 : ℝ) ^ 2 := by ring
    _ = (1 / 100 : ℝ) / (m + 2 : ℝ) ^ 2 := by rw [h2pow, mul_one]

private theorem sum_inv_sq_le_three_fourths (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 : ℝ) / ((m + 2 : ℝ) ^ 2) ≤ 3 / 4 := by
  rcases M with _ | M
  · norm_num
  · have hbound : ∀ n : ℕ,
        ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / ((m + 2 : ℝ) ^ 2) ≤ 3 / 4 - 1 / (n + 2 : ℝ) := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring]
        have hstep : (1 : ℝ) / ((n + 3 : ℝ) ^ 2) ≤ 1 / (n + 2 : ℝ) - 1 / (n + 3 : ℝ) := by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            show (1 * ((n : ℝ) + 3) - ((n : ℝ) + 2) * 1) = 1 by ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        linarith
    linarith [hbound M, show 0 ≤ (1 : ℝ) / (M + 2 : ℝ) by positivity]

private theorem sum_range_dyadicA_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, dyadicA (k + 1) ≤ 3 / 400 := by
  have hpow (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with | zero => simp | succ m _ => rw [pow_succ']; omega
  have hsub : (Finset.range N).image (· + 1) ⊆ Finset.Ico (1 : ℕ) (2 ^ N) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; have := hpow N; omega
  have h2 := calc
    ∑ k ∈ Finset.range N, dyadicA (k + 1)
        = ∑ k ∈ (Finset.range N).image (· + 1), dyadicA k :=
          (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
    _ ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N), dyadicA k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ dyadicA_nonneg _
    _ = ∑ m ∈ Finset.range N, (1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2) := by
          rw [← biUnion_pow_Ico N, Finset.sum_biUnion (pow_Ico_pairwiseDisjoint _)]
          simp_rw [dyadicA_sum_block]
    _ = (1 / 100 : ℝ) * ∑ m ∈ Finset.range N, 1 / (m + 2 : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [sum_inv_sq_le_three_fourths N]

private theorem summable_dyadicA_succ : Summable (fun k : ℕ ↦ dyadicA (k + 1)) :=
  summable_of_sum_range_le (fun k ↦ (dyadicA_pos k).le) sum_range_dyadicA_succ_le

private theorem tsum_dyadicA_succ_lt : ∑' k : ℕ, dyadicA (k + 1) < 1 / 100 :=
  (summable_dyadicA_succ.tsum_le_of_sum_range_le sum_range_dyadicA_succ_le).trans_lt (by norm_num)

private theorem sum_Ico_one_div_succ_ge (m : ℕ) :
    ((m - 1 : ℕ) : ℝ) / 2 ≤
      ∑ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)), (1 : ℝ) / ((d : ℝ) + 1) := by
  rw [← biUnion_pow_Ico (m - 1), Finset.sum_biUnion (pow_Ico_pairwiseDisjoint _)]
  have hblock : ∀ r ∈ Finset.range (m - 1),
      (1 / 2 : ℝ) ≤ ∑ d ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((d : ℝ) + 1) := by
    intro r _
    calc (1 / 2 : ℝ) = ((2 ^ r : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ (r + 1))) := by
          push_cast; rw [pow_succ']; field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity]
      _ = ∑ _d ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((2 : ℝ) ^ (r + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico,
            show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ']; omega, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun d hd ↦ div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast (by have := (Finset.mem_Ico.mp hd).2; omega : d + 1 ≤ 2 ^ (r + 1)))
  calc ((m - 1 : ℕ) : ℝ) / 2 = ∑ _r ∈ Finset.range (m - 1), (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hblock

private theorem dyadic_block_div_ge {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 4 ≤ m) :
    (1 / 400 : ℝ) / (m + 2 : ℝ) ≤
      ∑ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
        dyadicA (k + 1) / |x - dyadicQ (k + 1)| := by
  have hx0 : 0 ≤ x := hx.1.le; set j₀ := ⌊x * (2 : ℝ) ^ m⌋₊
  have hj₀_le : (j₀ : ℝ) ≤ x * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hj₀_lt_real : x * (2 : ℝ) ^ m < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj₀_lt : j₀ < 2 ^ m := (Nat.floor_lt (by positivity)).mpr <| by
    push_cast; exact mul_lt_of_lt_one_left (by positivity) hx.2
  let idx : ℕ → ℕ := fun d ↦ 2 ^ m + (if j₀ < 2 ^ (m - 1) then j₀ + d else j₀ - d) - 1
  have h2m_ge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h2m1 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    rw [show 2 ^ m = 2 ^ (m - 1 + 1) from congrArg (2 ^ ·) (by omega), pow_succ']; omega
  have hmem : ∀ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)),
      idx d ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1) := fun d hd ↦ by
    rw [Finset.mem_Ico] at hd ⊢; dsimp [idx]; split_ifs <;> · rw [pow_succ']; omega
  have hinj : Set.InjOn idx (Finset.Ico (1 : ℕ) (2 ^ (m - 1)) : Set ℕ) :=
    fun d₁ hd₁ d₂ hd₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico] at hd₁ hd₂; dsimp [idx] at heq
      split_ifs at heq <;> omega
  have hterm : ∀ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)),
      ((1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2)) / ((d : ℝ) + 1) ≤
        dyadicA (idx d + 1) / |x - dyadicQ (idx d + 1)| := fun d hd ↦ by
    have hidx := Finset.mem_Ico.mp (hmem d hd); rw [Finset.mem_Ico] at hd
    have hlog : Nat.log 2 (idx d + 1) = m := nat_log2_eq_of_mem_Ico ⟨by omega, by omega⟩
    set j := if j₀ < 2 ^ (m - 1) then j₀ + d else j₀ - d
    have hq : dyadicQ (idx d + 1) = ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m := by
      rw [dyadicQ_of_ne_zero (by omega), hlog, show idx d + 1 - 2 ^ m = j by dsimp [idx]; omega]
    have hscaled : 0 < |x * (2 : ℝ) ^ m - ((j : ℝ) + 1 / 2)| ∧
        |x * (2 : ℝ) ^ m - ((j : ℝ) + 1 / 2)| ≤ (d : ℝ) + 1 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      dsimp [j]; split_ifs with h
      · push_cast; rw [abs_of_neg (by linarith)]; constructor <;> linarith
      · rw [Nat.cast_sub (by omega), abs_of_pos (by linarith)]; constructor <;> linarith
    have h2mp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdist : |x - dyadicQ (idx d + 1)| =
        |x * (2 : ℝ) ^ m - ((j : ℝ) + 1 / 2)| / (2 : ℝ) ^ m := by
      rw [hq, show x - ((j : ℝ) + 1 / 2) / (2 : ℝ) ^ m =
        (x * (2 : ℝ) ^ m - ((j : ℝ) + 1 / 2)) / (2 : ℝ) ^ m by field_simp [h2mp.ne'],
        abs_div, abs_of_pos h2mp]
    have h1 := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (1 / 100 : ℝ) * (2 : ℝ)⁻¹ ^ m / ((m + 2 : ℝ) ^ 2))
      (hdist ▸ div_pos hscaled.1 h2mp) (hdist ▸ div_le_div_of_nonneg_right hscaled.2 h2mp.le)
    rw [dyadicA_of_ne_zero (by omega), hlog]
    refine h1.trans_eq' ?_; rw [inv_pow]; field_simp [h2mp.ne']
  have hsum_ge : ((1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2)) * (((m - 1 : ℕ) : ℝ) / 2) ≤
      ∑ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
        dyadicA (k + 1) / |x - dyadicQ (k + 1)| := calc
    _ ≤ ((1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2)) *
          ∑ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)), (1 : ℝ) / ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Ico_one_div_succ_ge m) (by positivity)
    _ = ∑ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)),
          ((1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2)) / ((d : ℝ) + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ d ∈ Finset.Ico (1 : ℕ) (2 ^ (m - 1)),
          dyadicA (idx d + 1) / |x - dyadicQ (idx d + 1)| := Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.Ico (1 : ℕ) (2 ^ (m - 1))).image idx,
          dyadicA (k + 1) / |x - dyadicQ (k + 1)| :=
        (Finset.sum_image (f := fun k ↦ dyadicA (k + 1) / |x - dyadicQ (k + 1)|) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩; exact hmem d hd)
          (fun _ _ _ ↦ div_nonneg (dyadicA_pos _).le (abs_nonneg _))
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hbound : (1 / 400 : ℝ) / (m + 2 : ℝ) ≤
      ((1 / 100 : ℝ) / ((m + 2 : ℝ) ^ 2)) * (((m - 1 : ℕ) : ℝ) / 2) := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact hbound.trans hsum_ge

private theorem not_summable_dyadicA_div_abs {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Summable (fun k : ℕ ↦ dyadicA (k + 1) / |x - dyadicQ (k + 1)|) := by
  intro hsum
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 6).mp ?_)
  have hsum_m : Summable (fun m : ℕ ↦ (1 / 400 : ℝ) / ((m + 6 : ℕ) : ℝ)) := by
    refine summable_of_sum_range_le (c := ∑' k : ℕ, dyadicA (k + 1) / |x - dyadicQ (k + 1)|)
      (fun _ ↦ by positivity) fun M ↦ ?_
    have hsub : (Finset.Ico (4 : ℕ) (M + 4)).biUnion
        (fun m ↦ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)) ⊆ Finset.range (2 ^ (M + 4)) := by
      intro k hk; rcases Finset.mem_biUnion.mp hk with ⟨m, hm, hk⟩
      rw [Finset.mem_Ico] at hm hk; rw [Finset.mem_range]
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : m + 1 ≤ M + 4); omega
    calc ∑ m ∈ Finset.range M, (1 / 400 : ℝ) / ((m + 6 : ℕ) : ℝ)
        = ∑ m ∈ Finset.Ico 4 (M + 4), (1 / 400 : ℝ) / (m + 2 : ℝ) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
          exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf
      _ ≤ ∑ m ∈ Finset.Ico 4 (M + 4), ∑ k ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
            dyadicA (k + 1) / |x - dyadicQ (k + 1)| :=
          Finset.sum_le_sum fun m hm ↦ dyadic_block_div_ge hx (Finset.mem_Ico.mp hm).1
      _ = ∑ k ∈ (Finset.Ico (4 : ℕ) (M + 4)).biUnion
            (fun m ↦ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)),
            dyadicA (k + 1) / |x - dyadicQ (k + 1)| :=
          (Finset.sum_biUnion (ico_pow_pairwiseDisjoint 1 _)).symm
      _ ≤ ∑ k ∈ Finset.range (2 ^ (M + 4)), dyadicA (k + 1) / |x - dyadicQ (k + 1)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            div_nonneg (dyadicA_pos _).le (abs_nonneg _)
      _ ≤ _ := hsum.sum_le_tsum _ (fun k _ ↦ div_nonneg (dyadicA_pos k).le (abs_nonneg _))
  exact (hsum_m.mul_left 400).congr fun m ↦ show _ = (1 : ℝ) / ((m + 6 : ℕ) : ℝ) by ring

/-! ### Boole's Weak-(1,1) Inequality -/

private theorem exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hmul : f a * f b < 0) : ∃ r ∈ Set.Ioo a b, f r = 0 := by
  have ivt {g : ℝ → ℝ} (hg : Continuous g) (ha : g a < 0) (hb : 0 < g b) :
      ∃ r ∈ Set.Ioo a b, g r = 0 := by
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab.le hg.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by linarith [h ▸ hr0],
      lt_of_le_of_ne hr.2 fun h ↦ by linarith [h ▸ hr0]⟩, hr0⟩
  by_cases ha : f a < 0
  · exact ivt hf ha (by nlinarith)
  · have ha_pos : 0 < f a := lt_of_le_of_ne (not_lt.mp ha) fun h0 ↦ by
      rw [← h0, zero_mul] at hmul; exact lt_irrefl _ hmul
    obtain ⟨r, hr, hgr⟩ := ivt hf.neg (neg_lt_zero.mpr ha_pos) (neg_pos.mpr (by nlinarith))
    exact ⟨r, hr, neg_eq_zero.mp hgr⟩

private theorem polynomial_monic_large_pos {P : Polynomial ℝ} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (B : ℝ) : ∃ M : ℝ, B < M ∧ 0 < P.eval M := by
  set d := P.natDegree; set S := ∑ i ∈ Finset.range d, |P.coeff i|
  set M := max (B + 1) (2 + S)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM1 : 1 ≤ M := by linarith [le_max_right (B + 1) (2 + S)]
  have htail : |∑ i ∈ Finset.range d, P.coeff i * M ^ i| ≤ S * M ^ (d - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hM1) i)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hM1 (by rw [Finset.mem_range] at hi; omega)) (abs_nonneg _)
  have heval : P.eval M = M ^ d + ∑ i ∈ Finset.range d, P.coeff i * M ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
      show P.coeff d = 1 from Polynomial.coeff_natDegree.trans hP.leadingCoeff, one_mul]
  have hMd : M ^ d = M * M ^ (d - 1) := by
    rw [show M ^ d = M ^ (d - 1 + 1) from congrArg (M ^ ·) (by omega), pow_succ']
  have hpos_pow : 0 < M ^ (d - 1) := pow_pos (by positivity) _
  exact ⟨M, by linarith [le_max_left (B + 1) (2 + S)],
    by nlinarith [(abs_le.mp htail).1, le_max_right (B + 1) (2 + S)]⟩

private noncomputable def booleFinSumReal (f w : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, if x = f k then 0 else w k / (x - f k)

private noncomputable def booleFinSumComplex (f : ℕ → ℝ) (c : ℕ → ℂ) (s : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, if x = f k then 0 else c k / ((x : ℂ) - f k)

private theorem volume_booleStrictMono_lt (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : StrictMono p)
    (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < ∑ i : Fin (n + 1), if x = p i then 0 else w i / (x - p i)} ≤
      ENNReal.ofReal ((∑ i : Fin (n + 1), w i) / t) := by
  let Q : Polynomial ℝ := ∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (p j))
  let Qk : Fin (n + 1) → Polynomial ℝ := fun k ↦
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (p j))
  let S_poly : Polynomial ℝ := ∑ k : Fin (n + 1), Polynomial.C (w k) * Qk k
  let P : Polynomial ℝ := Q - Polynomial.C (1 / t) * S_poly
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦ Polynomial.monic_X_sub_C (p j)
  have hQ_deg : Q.natDegree = n + 1 := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hQ_coeff : Q.coeff n = -∑ j : Fin (n + 1), p j := by
    simpa [Q] using Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ p (by simp)
  have hQk_deg (k) : (Qk k).natDegree = n := by
    simp only [Qk, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
  have hQk_coeff (k) : (Qk k).coeff n = 1 := by
    rw [← hQk_deg k, Polynomial.coeff_natDegree]
    exact (Polynomial.monic_prod_of_monic _ _ fun j _ ↦
      Polynomial.monic_X_sub_C (p j)).leadingCoeff
  have hC_deg : (Polynomial.C (1 / t) * S_poly).natDegree < Q.natDegree := by
    have hS : S_poly.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (hQk_deg k).le
    have := (Polynomial.natDegree_C_mul_le (1 / t) S_poly).trans hS; omega
  have hP_monic : P.Monic := hQ_monic.sub_of_left (Polynomial.degree_lt_degree hC_deg)
  have hP_deg : P.natDegree = n + 1 :=
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC_deg).trans hQ_deg
  have hP_coeff : P.coeff n = (-∑ j : Fin (n + 1), p j) - (1 / t) * ∑ k : Fin (n + 1), w k := by
    rw [Polynomial.coeff_sub, hQ_coeff, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hQk_coeff, mul_one]
  have hP_eval (x : ℝ) :
      P.eval x = Q.eval x - (1 / t) * ∑ k : Fin (n + 1), w k * (Qk k).eval x := by
    simp only [P, S_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  have hQ_eval (x : ℝ) : Q.eval x = ∏ j : Fin (n + 1), (x - p j) := by
    rw [← Polynomial.coe_evalRingHom, map_prod]; simp
  have hQk_eval (k) (x : ℝ) : (Qk k).eval x = ∏ j ∈ Finset.univ.erase k, (x - p j) := by
    rw [← Polynomial.coe_evalRingHom, map_prod]; simp
  have hP_pole (k : Fin (n + 1)) :
      P.eval (p k) = -(1 / t) * w k * ∏ j ∈ Finset.univ.erase k, (p k - p j) := by
    rw [hP_eval, hQ_eval, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), zero_sub,
      Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [hQk_eval, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)
          (sub_self _), mul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk), hQk_eval]
    ring
  have hP_sign (k : Fin (n + 1)) : (-1 : ℝ) ^ (n - (k : ℕ)) * P.eval (p k) < 0 := by
    let ltS := Finset.univ.filter (· < k); let gtS := Finset.univ.filter (k < ·)
    have hsplit : Finset.univ.erase k = ltS ∪ gtS := by
      ext j; simp only [ltS, gtS, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_iff_lt_or_gt]
    have hdisj : Disjoint ltS gtS := Finset.disjoint_left.mpr fun j h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hcard_gt : gtS.card = n - (k : ℕ) := by
      have himg : gtS.image Fin.val = Finset.Ico ((k : ℕ) + 1) (n + 1) := by
        ext m; simp only [gtS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, hjm⟩ ↦ ⟨hjm ▸ hj, hjm ▸ j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
    have hneg : ∏ j ∈ gtS, (p k - p j) = (-1 : ℝ) ^ (n - (k : ℕ)) * ∏ j ∈ gtS, (p j - p k) := by
      rw [Finset.prod_congr rfl (fun j _ ↦ show p k - p j = (-1 : ℝ) * (p j - p k) by ring),
        Finset.prod_mul_distrib, Finset.prod_const, hcard_gt]
    have hpos1 : 0 < ∏ j ∈ ltS, (p k - p j) :=
      Finset.prod_pos fun j hj ↦ sub_pos.mpr (hp (Finset.mem_filter.mp hj).2)
    have hpos2 : 0 < ∏ j ∈ gtS, (p j - p k) :=
      Finset.prod_pos fun j hj ↦ sub_pos.mpr (hp (Finset.mem_filter.mp hj).2)
    have hsq : (-1 : ℝ) ^ (n - (k : ℕ)) * (-1 : ℝ) ^ (n - (k : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hP_pole k, hsplit, Finset.prod_union hdisj, hneg]
    have hrew : (-1 : ℝ) ^ (n - (k : ℕ)) * (-(1 / t) * w k *
        ((∏ j ∈ ltS, (p k - p j)) * ((-1 : ℝ) ^ (n - (k : ℕ)) * ∏ j ∈ gtS, (p j - p k)))) =
        -((1 / t * w k) * ((∏ j ∈ ltS, (p k - p j)) * ∏ j ∈ gtS, (p j - p k))) := by
      linear_combination -(1 / t * w k * (∏ j ∈ ltS, (p k - p j)) *
        ∏ j ∈ gtS, (p j - p k)) * hsq
    exact hrew ▸ neg_neg_of_pos
      (mul_pos (mul_pos (one_div_pos.mpr ht) (hw k)) (mul_pos hpos1 hpos2))
  have hP_cont : Continuous (fun x : ℝ ↦ P.eval x) := by
    rw [show (fun x : ℝ ↦ P.eval x) = fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * x ^ i by ext x; exact Polynomial.eval_eq_sum_range x]; fun_prop
  obtain ⟨M, hMp, hPM⟩ := polynomial_monic_large_pos hP_monic (by omega) (p (Fin.last n))
  have hroot_cast (i : Fin n) : ∃ r ∈ Set.Ioo (p i.castSucc) (p i.succ), P.eval r = 0 := by
    have hpow : (-1 : ℝ) ^ (n - (i.castSucc : ℕ)) = -(-1 : ℝ) ^ (n - (i.succ : ℕ)) := by
      rw [show n - (i.castSucc : ℕ) = (n - (i.succ : ℕ)) + 1 by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega, pow_succ]; ring
    have hsq : (-1 : ℝ) ^ (n - (i.succ : ℕ)) * (-1 : ℝ) ^ (n - (i.succ : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    have hmul_eq : P.eval (p i.castSucc) * P.eval (p i.succ) =
        -(((-1 : ℝ) ^ (n - (i.castSucc : ℕ)) * P.eval (p i.castSucc)) *
          ((-1 : ℝ) ^ (n - (i.succ : ℕ)) * P.eval (p i.succ))) := by
      rw [hpow]; linear_combination -(P.eval (p i.castSucc) * P.eval (p i.succ)) * hsq
    exact exists_root_Ioo_of_mul_neg hP_cont (hp Fin.castSucc_lt_succ)
      (hmul_eq ▸ neg_neg_of_pos (mul_pos_of_neg_of_neg (hP_sign i.castSucc) (hP_sign i.succ)))
  have hlast_neg : P.eval (p (Fin.last n)) < 0 := by simpa [Fin.val_last] using hP_sign (Fin.last n)
  have hroot_last : ∃ r ∈ Set.Ioo (p (Fin.last n)) M, P.eval r = 0 :=
    exists_root_Ioo_of_mul_neg hP_cont hMp (mul_neg_of_neg_of_pos hlast_neg hPM)
  let r : Fin (n + 1) → ℝ := fun k ↦
    if h : (k : ℕ) < n then Classical.choose (hroot_cast ⟨k, h⟩) else Classical.choose hroot_last
  have hr_gt (k : Fin (n + 1)) : p k < r k := by
    dsimp [r]; split_ifs with h
    · exact (Classical.choose_spec (hroot_cast ⟨k, h⟩)).1.1
    · have := k.isLt; obtain rfl : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      exact (Classical.choose_spec hroot_last).1.1
  have hr_lt_succ (k : Fin (n + 1)) (hk : (k : ℕ) < n) : r k < p ⟨(k : ℕ) + 1, by omega⟩ := by
    dsimp [r]; rw [dite_eq_left hk]; exact (Classical.choose_spec (hroot_cast ⟨k, hk⟩)).1.2
  have hr_root (k : Fin (n + 1)) : P.eval (r k) = 0 := by
    dsimp [r]; split_ifs with h
    · exact (Classical.choose_spec (hroot_cast ⟨k, h⟩)).2
    · exact (Classical.choose_spec hroot_last).2
  have hr_strict : StrictMono r := fun i j hij ↦
    lt_trans (hr_lt_succ i (by omega)) (lt_of_le_of_lt
      (hp.monotone (show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1)) ≤ j by simp [Fin.le_def]; omega))
      (hr_gt j))
  have hP_prod : ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (r k)) = P := by
    let sr := Finset.univ.image r
    have hsub : sr.val ≤ P.roots := (Multiset.le_iff_subset sr.nodup).mpr fun x hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨k, _, rfl⟩
      exact (Polynomial.mem_roots hP_monic.ne_zero).mpr (hr_root k)
    have hcard_sr : sr.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_univ, Fintype.card_fin]
    have hcard_roots : P.roots.card = P.natDegree :=
      le_antisymm P.card_roots' (hP_deg ▸ hcard_sr ▸ Multiset.card_le_card hsub)
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic hcard_roots
    rw [← Multiset.eq_of_le_of_card_le hsub
      (by rw [Finset.card_val, hcard_sr, hcard_roots, hP_deg])] at hfac
    exact (Finset.prod_image (fun a _ b _ h ↦ hr_strict.injective h)).symm.trans hfac
  have hsum_diff : ∑ k : Fin (n + 1), (r k - p k) = (∑ k : Fin (n + 1), w k) / t := by
    have hr_coeff : P.coeff n = -∑ k : Fin (n + 1), r k := by
      rw [← hP_prod]; simpa using Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ r (by simp)
    rw [hP_coeff, one_div] at hr_coeff
    rw [Finset.sum_sub_distrib, div_eq_mul_inv]; linear_combination hr_coeff
  have hset_sub : {x : ℝ | t < ∑ i : Fin (n + 1), if x = p i then 0 else w i / (x - p i)} ⊆
      (⋃ k : Fin (n + 1), Set.Ioo (p k) (r k)) ∪ Set.range p := by
    intro x hx; by_cases hxp : x ∈ Set.range p
    · exact Or.inr hxp
    · refine Or.inl ?_
      have hne (k : Fin (n + 1)) : x - p k ≠ 0 := fun hk ↦ hxp ⟨k, (sub_eq_zero.mp hk).symm⟩
      have hQ_ne : Q.eval x ≠ 0 := hQ_eval x ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hne k
      have hratio1 : P.eval x / Q.eval x =
          1 - (1 / t) * ∑ k : Fin (n + 1), if x = p k then 0 else w k / (x - p k) := by
        rw [hP_eval, sub_div, div_self hQ_ne, mul_div_assoc]; congr 2; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (sub_ne_zero.mp (hne k)), hQk_eval, hQ_eval,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ x - p j) (Finset.mem_univ k)]
        have hprod_ne := Finset.prod_ne_zero_iff (s := Finset.univ.erase k).mpr fun j _ ↦ hne j
        field_simp [hne k, hprod_ne]
      have hratio2 : P.eval x / Q.eval x = ∏ k : Fin (n + 1), ((x - r k) / (x - p k)) := by
        conv_lhs => rw [← hP_prod, ← Polynomial.coe_evalRingHom, map_prod]
        simp only [Polynomial.coe_evalRingHom, hQ_eval, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_div_distrib]
      have hlt_zero : ∏ k : Fin (n + 1), ((x - r k) / (x - p k)) < 0 := by
        rw [← hratio2, hratio1]
        have : 1 < (1 / t) * ∑ i : Fin (n + 1), if x = p i then 0 else w i / (x - p i) := by
          rw [one_div, inv_mul_eq_div, one_lt_div ht]; exact hx
        linarith
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (x - r k) / (x - p k) < 0 := by
        by_contra hall; push Not at hall
        exact absurd (Finset.prod_nonneg fun k _ ↦ hall k) (not_le_of_gt hlt_zero)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rcases lt_or_gt_of_ne (sub_ne_zero.mp (hne k)) with hx_lt | hx_gt
      · exact absurd (div_pos_of_neg_of_neg (by linarith [hr_gt k]) (sub_neg.mpr hx_lt))
          (not_lt_of_gt hk)
      · exact ⟨hx_gt, by_contra fun hge ↦ absurd
          (div_nonneg (sub_nonneg.mpr (not_lt.mp hge)) (sub_pos.mpr hx_gt).le) (not_le_of_gt hk)⟩
  refine (measure_mono hset_sub).trans ((measure_union_le _ _).trans ?_)
  rw [(Set.countable_range p).measure_zero volume, add_zero]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  simp_rw [Real.volume_Ioo]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sub_nonneg.mpr (hr_gt k).le), hsum_diff]

private theorem volume_booleFinSumReal_pos_lt (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : Set.InjOn f s) (b : ℕ → ℝ) (hb : ∀ k ∈ s, 0 ≤ b k) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < booleFinSumReal f b s x} ≤
      ENNReal.ofReal ((∑ k ∈ s, b k) / t) := by
  let s' := s.filter (fun k ↦ 0 < b k)
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
  have hsum_eq (x : ℝ) : booleFinSumReal f b s x = booleFinSumReal f b s' x := by
    have hzero : ∑ k ∈ s with ¬0 < b k, (if x = f k then 0 else b k / (x - f k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_filter] at hk; simp [le_antisymm (not_lt.mp hk.2) (hb k hk.1)]
    rw [booleFinSumReal, booleFinSumReal,
      ← Finset.sum_filter_add_sum_filter_not s (fun k ↦ 0 < b k), hzero, add_zero]
  simp_rw [hsum_eq]
  rcases s'.eq_empty_or_nonempty with h_empty | hs'
  · rw [show {x : ℝ | t < booleFinSumReal f b s' x} = ∅ by
      ext x; simp [h_empty, booleFinSumReal, not_lt.mpr ht.le], measure_empty]; exact bot_le
  · let img := s'.image f; set m := img.card - 1
    have hcard : img.card = m + 1 := (Nat.sub_add_cancel (hs'.image f).card_pos).symm
    let iso := img.orderIsoOfFin hcard
    let p : Fin (m + 1) → ℝ := fun i ↦ (iso i : ℝ)
    let g : Fin (m + 1) → ℕ := fun i ↦ Classical.choose (Finset.mem_image.mp (iso i).2)
    have hg_mem (i) : g i ∈ s' := (Classical.choose_spec (Finset.mem_image.mp (iso i).2)).1
    have hg_eq (i) : f (g i) = p i := (Classical.choose_spec (Finset.mem_image.mp (iso i).2)).2
    have hbij_gen (F : ℕ → ℝ) : ∑ i : Fin (m + 1), F (g i) = ∑ k ∈ s', F k :=
      Finset.sum_bij (fun i _ ↦ g i) (fun i _ ↦ hg_mem i)
        (fun i _ j _ hij ↦ iso.strictMono.injective (Subtype.ext
          (show p i = p j by rw [← hg_eq i, ← hg_eq j, hij])))
        (fun k hk ↦ ⟨iso.symm ⟨f k, Finset.mem_image_of_mem f hk⟩, Finset.mem_univ _,
          hf (hs'_sub (hg_mem _)) (hs'_sub hk)
            (by rw [hg_eq]; exact congrArg Subtype.val (iso.apply_symm_apply ⟨f k, _⟩))⟩)
        (fun _ _ ↦ rfl)
    simp_rw [show ∀ x : ℝ, booleFinSumReal f b s' x =
        ∑ i : Fin (m + 1), if x = p i then 0 else b (g i) / (x - p i) from fun x ↦ by
      rw [booleFinSumReal, ← hbij_gen fun k ↦ if x = f k then 0 else b k / (x - f k)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq i]]
    refine (volume_booleStrictMono_lt m p (fun _ _ h ↦ iso.strictMono h) (fun i ↦ b (g i))
      (fun i ↦ (Finset.mem_filter.mp (hg_mem i)).2) ht).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hbij_gen b]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hs'_sub fun k hk _ ↦ hb k hk) ht.le

private theorem volume_booleFinSumReal_abs_lt (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : Set.InjOn f s) (b : ℕ → ℝ) (hb : ∀ k ∈ s, 0 ≤ b k) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < |booleFinSumReal f b s x|} ≤
      ENNReal.ofReal (2 * (∑ k ∈ s, b k) / t) := by
  have hneg_eq : {x : ℝ | t < -booleFinSumReal f b s x} =
      (fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' {y : ℝ | t < booleFinSumReal (-f) b s y} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, booleFinSumReal, Pi.neg_apply,
      ← Finset.sum_neg_distrib]
    refine iff_of_eq (congrArg (t < ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
    split_ifs with h1 h2
    · simp
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · rw [show (-1 : ℝ) * x - -f k = -(x - f k) by ring, div_neg]
  have hneg_meas : volume {x : ℝ | t < -booleFinSumReal f b s x} ≤
      ENNReal.ofReal ((∑ k ∈ s, b k) / t) := by
    rw [hneg_eq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp only [inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    exact volume_booleFinSumReal_pos_lt s (-f)
      (fun a ha b' hb' h ↦ hf ha hb' (neg_inj.mp h)) b hb ht
  have hnn : 0 ≤ (∑ k ∈ s, b k) / t := div_nonneg (Finset.sum_nonneg hb) ht.le
  have hsub : {x : ℝ | t < |booleFinSumReal f b s x|} ⊆
      {x : ℝ | t < booleFinSumReal f b s x} ∪ {x : ℝ | t < -booleFinSumReal f b s x} :=
    fun _ (hx : t < |booleFinSumReal f b s _|) ↦
      (lt_abs.mp hx).elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
  calc volume {x : ℝ | t < |booleFinSumReal f b s x|}
      ≤ volume ({x : ℝ | t < booleFinSumReal f b s x} ∪
          {x : ℝ | t < -booleFinSumReal f b s x}) := measure_mono hsub
    _ ≤ volume {x : ℝ | t < booleFinSumReal f b s x} +
          volume {x : ℝ | t < -booleFinSumReal f b s x} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((∑ k ∈ s, b k) / t) + ENNReal.ofReal ((∑ k ∈ s, b k) / t) :=
        add_le_add (volume_booleFinSumReal_pos_lt s f hf b hb ht) hneg_meas
    _ = ENNReal.ofReal (2 * (∑ k ∈ s, b k) / t) := by
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

private theorem volume_booleFinSumComplex_lt (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : Set.InjOn f s) (c : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < ‖booleFinSumComplex f c s x‖} ≤
      ENNReal.ofReal (16 * (∑ k ∈ s, ‖c k‖) / t) := by
  let b : Fin 4 → ℕ → ℝ := fun i k ↦ match i with
    | ⟨0, _⟩ => max (c k).re 0 | ⟨1, _⟩ => max (-(c k).re) 0
    | ⟨2, _⟩ => max (c k).im 0 | ⟨3, _⟩ => max (-(c k).im) 0
  have hb_nn (i : Fin 4) (k : ℕ) : 0 ≤ b i k := by fin_cases i <;> exact le_max_right _ _
  have hnorm_le (x : ℝ) :
      ‖booleFinSumComplex f c s x‖ ≤ ∑ i : Fin 4, |booleFinSumReal f (b i) s x| := by
    have hdecomp : booleFinSumComplex f c s x =
        ((booleFinSumReal f (b 0) s x - booleFinSumReal f (b 1) s x : ℝ) : ℂ) +
          ((booleFinSumReal f (b 2) s x - booleFinSumReal f (b 3) s x : ℝ) : ℂ) * Complex.I := by
      simp only [booleFinSumComplex, booleFinSumReal, Complex.ofReal_sub, Complex.ofReal_sum,
        ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs; · simp
      · have hck : c k = ((b 0 k - b 1 k : ℝ) : ℂ) + ((b 2 k - b 3 k : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [b, max_zero_sub_max_neg_zero_eq_self]
        rw [show ((x : ℂ) - f k) = ((x - f k : ℝ) : ℂ) by push_cast; ring, hck]
        simp only [Complex.ofReal_div, Complex.ofReal_sub]; ring
    rw [hdecomp]
    have h1 := norm_add_le ((booleFinSumReal f (b 0) s x - booleFinSumReal f (b 1) s x : ℝ) : ℂ)
      (((booleFinSumReal f (b 2) s x - booleFinSumReal f (b 3) s x : ℝ) : ℂ) * Complex.I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Fin.sum_univ_four] at h1 ⊢
    linarith [abs_sub (booleFinSumReal f (b 0) s x) (booleFinSumReal f (b 1) s x),
      abs_sub (booleFinSumReal f (b 2) s x) (booleFinSumReal f (b 3) s x)]
  have hsub : {x : ℝ | t < ‖booleFinSumComplex f c s x‖} ⊆
      ⋃ i : Fin 4, {x : ℝ | t / 4 < |booleFinSumReal f (b i) s x|} := fun x hx ↦ by
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsum4 : ∑ i : Fin 4, |booleFinSumReal f (b i) s x| ≤ t := calc
      _ ≤ ∑ _i : Fin 4, (t / 4) := Finset.sum_le_sum fun i _ ↦ hnot i
      _ = t := by simp; ring
    linarith [hnorm_le x, show t < ‖booleFinSumComplex f c s x‖ from hx]
  have habs (u : ℝ) : max u 0 + max (-u) 0 = |u| := by
    rcases le_total 0 u with h | h <;>
      [rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h];
       rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]] <;> ring
  have hsum_b (k : ℕ) : (∑ i : Fin 4, b i k) ≤ 2 * ‖c k‖ := by
    simp only [Fin.sum_univ_four]
    change max (c k).re 0 + max (-(c k).re) 0 + max (c k).im 0 + max (-(c k).im) 0 ≤ 2 * ‖c k‖
    linarith [habs (c k).re, habs (c k).im, Complex.abs_re_le_norm (c k),
      Complex.abs_im_le_norm (c k)]
  calc _ ≤ volume (⋃ i : Fin 4, {x : ℝ | t / 4 < |booleFinSumReal f (b i) s x|}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin 4, volume {x : ℝ | t / 4 < |booleFinSumReal f (b i) s x|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin 4, ENNReal.ofReal (2 * (∑ k ∈ s, b i k) / (t / 4)) := Finset.sum_le_sum fun i _ ↦
        volume_booleFinSumReal_abs_lt s f hf (b i) (fun k _ ↦ hb_nn i k) (by linarith)
    _ = ENNReal.ofReal (∑ i : Fin 4, 2 * (∑ k ∈ s, b i k) / (t / 4)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun k _ ↦ hb_nn i k)) (by linarith)).symm
    _ ≤ ENNReal.ofReal (16 * (∑ k ∈ s, ‖c k‖) / t) := ENNReal.ofReal_le_ofReal <| by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
        have hle : ∑ k ∈ s, ∑ i : Fin 4, b i k ≤ 2 * ∑ k ∈ s, ‖c k‖ :=
          (Finset.sum_le_sum fun k _ ↦ hsum_b k).trans_eq (Finset.mul_sum _ _ _).symm
        rw [show 2 * (∑ k ∈ s, ∑ i : Fin 4, b i k) / (t / 4) =
            8 * (∑ k ∈ s, ∑ i : Fin 4, b i k) / t by ring,
          show 16 * (∑ k ∈ s, ‖c k‖) / t = 8 * (2 * ∑ k ∈ s, ‖c k‖) / t by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) ht.le

/-! ### Measurable Weak-(1,1) Limit Operator `S_lim` on `ℓ¹(ℕ, ℂ)` -/

private noncomputable def partialS (c : lp (fun _ : ℕ ↦ ℂ) 1) (N : ℕ) (x : ℝ) : ℂ :=
  c 0 * (Set.Icc (0 : ℝ) 1).indicator 1 x +
    booleFinSumComplex (fun k ↦ dyadicQ (k + 1)) (fun k ↦ c (k + 1)) (Finset.range N) x

private theorem partialS_measurable (c : lp (fun _ : ℕ ↦ ℂ) 1) (N : ℕ) :
    Measurable (partialS c N) := by
  refine (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).add ?_
  refine Finset.measurable_sum (Finset.range N) fun k _ ↦ Measurable.ite ?_ measurable_const
    (measurable_const.div (Complex.continuous_ofReal.measurable.sub measurable_const))
  simp [Set.ofPred_eq_eq_singleton]

private theorem partialS_zero (N : ℕ) (x : ℝ) : partialS 0 N x = 0 := by
  simp [partialS, booleFinSumComplex]

private theorem partialS_add (c d : lp (fun _ : ℕ ↦ ℂ) 1) (N : ℕ) (x : ℝ) :
    partialS (c + d) N x = partialS c N x + partialS d N x := by
  simp only [partialS, booleFinSumComplex, lp.coeFn_add, Pi.add_apply, add_mul]
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [add_div]

private theorem partialS_smul (α : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 1) (N : ℕ) (x : ℝ) :
    partialS (α • c) N x = α * partialS c N x := by
  simp only [partialS, booleFinSumComplex, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [mul_div_assoc]

private theorem partialS_sub_eq (c : lp (fun _ : ℕ ↦ ℂ) 1) {N M : ℕ} (hNM : N ≤ M) (x : ℝ) :
    partialS c M x - partialS c N x =
      booleFinSumComplex (fun k ↦ dyadicQ (k + 1)) (fun k ↦ c (k + 1)) (Finset.Ico N M) x := by
  rw [partialS, partialS, booleFinSumComplex, booleFinSumComplex, booleFinSumComplex,
    ← Finset.sum_range_add_sum_Ico _ hNM]; ring

private theorem lp_norm_hasSum (c : lp (fun _ : ℕ ↦ ℂ) 1) : HasSum (fun k : ℕ ↦ ‖c k‖) ‖c‖ := by
  simpa using lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by norm_num) c

private theorem lp_summable_norm (c : lp (fun _ : ℕ ↦ ℂ) 1) : Summable (fun k : ℕ ↦ ‖c k‖) :=
  (lp_norm_hasSum c).summable

private theorem lp_tsum_norm (c : lp (fun _ : ℕ ↦ ℂ) 1) : ∑' k : ℕ, ‖c k‖ = ‖c‖ :=
  (lp_norm_hasSum c).tsum_eq

private theorem exists_tailIdx (c : lp (fun _ : ℕ ↦ ℂ) 1) (j : ℕ) :
    ∃ N : ℕ, ∀ M ≥ N, ∑ k ∈ Finset.Ico N M, ‖c (k + 1)‖ ≤ (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
  have hs : Summable (fun k : ℕ ↦ ‖c (k + 1)‖) :=
    (lp_summable_norm c).comp_injective Nat.succ_injective
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    ((2 : ℝ)⁻¹ ^ (2 * j + 4)) (by positivity)
  refine ⟨N, fun M hM ↦ ?_⟩
  have hdist := hN M hM N le_rfl
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hM,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hdist
  exact hdist.le

private noncomputable def tailIdx (c : lp (fun _ : ℕ ↦ ℂ) 1) (j : ℕ) : ℕ :=
  Classical.choose (exists_tailIdx c j)

private noncomputable def tailSubseq (c : lp (fun _ : ℕ ↦ ℂ) 1) : ℕ → ℕ
  | 0 => tailIdx c 0
  | j + 1 => max (tailSubseq c j + 1) (tailIdx c (j + 1))

private theorem tailSubseq_strictMono (c : lp (fun _ : ℕ ↦ ℂ) 1) : StrictMono (tailSubseq c) :=
  strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (tailSubseq c j)) (le_max_left _ _)

private theorem tailSubseq_step_sum_le (c : lp (fun _ : ℕ ↦ ℂ) 1) (j : ℕ) :
    ∑ k ∈ Finset.Ico (tailSubseq c j) (tailSubseq c (j + 1)), ‖c (k + 1)‖ ≤
      (2 : ℝ)⁻¹ ^ (2 * j + 4) := by
  have hidx : tailIdx c j ≤ tailSubseq c j := by cases j <;> simp [tailSubseq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Ico.mpr
      ⟨hidx.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2⟩)
    fun _ _ _ ↦ norm_nonneg _).trans (Classical.choose_spec (exists_tailIdx c j) _
    (hidx.trans (tailSubseq_strictMono c (Nat.lt_succ_self j)).le))

private def convSet (c : lp (fun _ : ℕ ↦ ℂ) 1) : Set ℝ :=
  ⋂ n : ℕ, ⋃ N : ℕ, ⋂ j ≥ N, ⋂ k ≥ N,
    {x : ℝ | ‖partialS c (tailSubseq c j) x - partialS c (tailSubseq c k) x‖ < (2 : ℝ)⁻¹ ^ n}

private theorem convSet_measurableSet (c : lp (fun _ : ℕ ↦ ℂ) 1) : MeasurableSet (convSet c) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt
        ((partialS_measurable c (tailSubseq c j)).sub (partialS_measurable c (tailSubseq c k))).norm
        measurable_const

private theorem convSet_iff_cauchySeq {c : lp (fun _ : ℕ ↦ ℂ) 1} {x : ℝ} :
    x ∈ convSet c ↔ CauchySeq (fun j ↦ partialS c (tailSubseq c j) x) := by
  simp only [convSet, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Metric.cauchySeq_iff,
    dist_eq_norm]
  refine ⟨fun hx ε hε ↦ ?_, fun hx n ↦ hx ((2 : ℝ)⁻¹ ^ n) (by positivity)⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨N, hN⟩ := hx n
  exact ⟨N, fun j hj k hk ↦ (hN j hj k hk).trans hn⟩

private theorem convSet_compl_measure_zero (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    volume (convSet c)ᶜ = 0 := by
  let A : ℕ → Set ℝ := fun j ↦ {x : ℝ |
    (2 : ℝ)⁻¹ ^ j < ‖partialS c (tailSubseq c (j + 1)) x - partialS c (tailSubseq c j) x‖}
  have hbound (j : ℕ) : volume (A j) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
    rw [show A j = {x : ℝ | (2 : ℝ)⁻¹ ^ j < ‖booleFinSumComplex (fun k ↦ dyadicQ (k + 1))
        (fun k ↦ c (k + 1)) (Finset.Ico (tailSubseq c j) (tailSubseq c (j + 1))) x‖} by
      ext x; simp only [A, Set.mem_ofPred_eq,
        partialS_sub_eq c (tailSubseq_strictMono c (Nat.lt_succ_self j)).le]]
    refine (volume_booleFinSumComplex_lt _ _ dyadicQ_succ_injective.injOn
      (fun k ↦ c (k + 1)) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hp : (2 : ℝ)⁻¹ ^ j ≠ 0 := by positivity
    calc 16 * (∑ k ∈ Finset.Ico (tailSubseq c j) (tailSubseq c (j + 1)), ‖c (k + 1)‖) /
          (2 : ℝ)⁻¹ ^ j
        ≤ 16 * ((2 : ℝ)⁻¹ ^ (2 * j + 4)) / (2 : ℝ)⁻¹ ^ j := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (tailSubseq_step_sum_le c j) (by norm_num)) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ j := by
          rw [show 2 * j + 4 = j + j + 4 by omega, pow_add, pow_add]; field_simp [hp]; norm_num
  have hfin : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top.ne
  have hsub : (convSet c)ᶜ ⊆ Filter.limsup A atTop := by
    intro x hx; by_contra hnot
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hnot
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists] at hnot
    obtain ⟨N₀, hN₀⟩ := hnot
    have hcauchy_shift : CauchySeq (fun n : ℕ ↦ partialS c (tailSubseq c (n + N₀)) x) :=
      cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ ^ N₀) (by norm_num) fun n ↦ by
        rw [dist_eq_norm_sub', show n + 1 + N₀ = n + N₀ + 1 by omega]
        exact (not_lt.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n))).trans_eq (by rw [pow_add]; ring)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
    exact hx (convSet_iff_cauchySeq.mpr ((Filter.tendsto_add_atTop_iff_nat N₀).mp hL).cauchySeq)
  exact measure_mono_null hsub
    (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hfin (tsum_le_tsum hbound)))

private noncomputable def S_lim (c : lp (fun _ : ℕ ↦ ℂ) 1) (x : ℝ) : ℂ := by
  classical
  exact if x ∈ convSet c then
    Filter.limUnder atTop (fun j ↦ partialS c (tailSubseq c j) x) else 0

private theorem S_lim_tendsto {c : lp (fun _ : ℕ ↦ ℂ) 1} {x : ℝ} (hx : x ∈ convSet c) :
    Tendsto (fun j ↦ partialS c (tailSubseq c j) x) atTop (𝓝 (S_lim c x)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (convSet_iff_cauchySeq.mp hx)
  simpa [S_lim, hx, hL.limUnder_eq] using hL

private theorem S_lim_measurable (c : lp (fun _ : ℕ ↦ ℂ) 1) : Measurable (S_lim c) := by
  classical
  let g : ℕ → ℝ → ℂ := fun j x ↦ if x ∈ convSet c then partialS c (tailSubseq c j) x else 0
  refine measurable_of_tendsto_metrizable (f := g)
    (fun j ↦ Measurable.ite (convSet_measurableSet c) (partialS_measurable c (tailSubseq c j))
      measurable_const)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ convSet c
  · simpa [g, hx] using S_lim_tendsto hx
  · simp [g, S_lim, hx]

private theorem S_lim_zero : S_lim 0 = 0 := by
  ext x
  have hconst : Tendsto (fun j ↦ partialS 0 (tailSubseq 0 j) x) atTop (𝓝 (0 : ℂ)) := by
    simp_rw [partialS_zero]; exact tendsto_const_nhds
  simp [S_lim, convSet_iff_cauchySeq.mpr hconst.cauchySeq, hconst.limUnder_eq]

private theorem S_lim_single_zero (x : ℝ) :
    S_lim (lp.single 1 0 1) x = (Set.Icc (0 : ℝ) 1).indicator 1 x := by
  have hval (N : ℕ) : partialS (lp.single 1 0 1) N x = (Set.Icc (0 : ℝ) 1).indicator 1 x := by
    have hzero : booleFinSumComplex (fun k ↦ dyadicQ (k + 1))
        (fun k ↦ (lp.single (E := fun _ : ℕ ↦ ℂ) 1 0 1) (k + 1)) (Finset.range N) x = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [partialS, hzero, add_zero, lp.coeFn_single, Pi.single_eq_same, one_mul]
  have ht : Tendsto (fun j ↦ partialS (lp.single 1 0 1) (tailSubseq (lp.single 1 0 1) j) x)
      atTop (𝓝 ((Set.Icc (0 : ℝ) 1).indicator 1 x)) := by
    simp_rw [hval]; exact tendsto_const_nhds
  simp [S_lim, convSet_iff_cauchySeq.mpr ht.cauchySeq, ht.limUnder_eq]

private theorem S_lim_single_succ (k : ℕ) (x : ℝ) :
    S_lim (lp.single 1 (k + 1) 1) x =
      if x = dyadicQ (k + 1) then 0 else 1 / ((x : ℂ) - dyadicQ (k + 1)) := by
  let L : ℂ := if x = dyadicQ (k + 1) then 0 else 1 / ((x : ℂ) - dyadicQ (k + 1))
  have hev : ∀ j ≥ k + 1, partialS (lp.single 1 (k + 1) 1)
      (tailSubseq (lp.single 1 (k + 1) 1) j) x = L := fun j hj ↦ by
    have hlt : k < tailSubseq (lp.single 1 (k + 1) 1) j :=
      lt_of_lt_of_le (Nat.lt_succ_self k)
        (hj.trans ((tailSubseq_strictMono (lp.single 1 (k + 1) 1)).id_le j))
    have hsum : booleFinSumComplex (fun i ↦ dyadicQ (i + 1))
        (fun i ↦ (lp.single (E := fun _ : ℕ ↦ ℂ) 1 (k + 1) 1) (i + 1))
        (Finset.range (tailSubseq (lp.single 1 (k + 1) 1) j)) x = L := by
      rw [booleFinSumComplex, Finset.sum_eq_single k]
      · simp [L]
      · intro i _ hik; simp [hik]
      · intro hk; exact absurd (Finset.mem_range.mpr hlt) hk
    rw [partialS, show (lp.single (E := fun _ : ℕ ↦ ℂ) 1 (k + 1) 1) 0 = 0 by simp,
      zero_mul, zero_add, hsum]
  have ht := tendsto_atTop_of_eventually_const hev
  simp [S_lim, convSet_iff_cauchySeq.mpr ht.cauchySeq, ht.limUnder_eq, L]

private theorem volume_S_lim_sub_partialS_lt (c : lp (fun _ : ℕ ↦ ℂ) 1) (N : ℕ) {t : ℝ}
    (ht : 0 < t) :
    volume {x : ℝ | t < ‖S_lim c x - partialS c N x‖} ≤
      ENNReal.ofReal (16 * (∑' k : ℕ, ‖c (N + k + 1)‖) / t) := by
  let B : ℕ → Set ℝ := fun j ↦ {x : ℝ | t < ‖partialS c (tailSubseq c j) x - partialS c N x‖}
  let U : ℕ → Set ℝ := fun m ↦ ⋂ j ≥ m + N, B j
  have hU_mono : Monotone U := fun _ _ hm _ hx ↦ Set.mem_iInter.mpr fun j ↦
    Set.mem_iInter.mpr fun hj ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx j) (by omega)
  have hB_bound (j : ℕ) (hj : N ≤ j) : volume (B j) ≤
      ENNReal.ofReal (16 * (∑' k : ℕ, ‖c (N + k + 1)‖) / t) := by
    rw [show B j = {x : ℝ | t < ‖booleFinSumComplex (fun k ↦ dyadicQ (k + 1))
        (fun k ↦ c (k + 1)) (Finset.Ico N (tailSubseq c j)) x‖} by
      ext x; simp only [B, Set.mem_ofPred_eq,
        partialS_sub_eq c (hj.trans ((tailSubseq_strictMono c).id_le j))]]
    refine (volume_booleFinSumComplex_lt _ _ dyadicQ_succ_injective.injOn
      (fun k ↦ c (k + 1)) ht).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ht.le))
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [Nat.add_assoc] using ((lp_summable_norm c).comp_injective
      fun _ _ h ↦ by omega).sum_le_tsum (Finset.range (tailSubseq c j - N))
        fun _ _ ↦ norm_nonneg _
  have hUnion_bound : volume (⋃ m : ℕ, U m) ≤
      ENNReal.ofReal (16 * (∑' k : ℕ, ‖c (N + k + 1)‖) / t) :=
    le_of_tendsto (tendsto_measure_iUnion_atTop hU_mono) (Filter.Eventually.of_forall fun m ↦
      (measure_mono (Set.iInter₂_subset (m + N) le_rfl)).trans (hB_bound _ (Nat.le_add_left N m)))
  have hsub : {x : ℝ | t < ‖S_lim c x - partialS c N x‖} ⊆ (⋃ m : ℕ, U m) ∪ (convSet c)ᶜ := by
    intro x hx; by_cases hxc : x ∈ convSet c
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        (((S_lim_tendsto hxc).sub tendsto_const_nhds).norm (Ioi_mem_nhds hx))
      exact Or.inl (Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun j ↦
        Set.mem_iInter.mpr fun hj ↦ hM j (by omega)⟩)
    · exact Or.inr hxc
  simpa [convSet_compl_measure_zero c] using
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hUnion_bound le_rfl))

private theorem volume_S_lim_lt (c : lp (fun _ : ℕ ↦ ℂ) 1) {ε : ℝ} (hε : 0 < ε)
    (hc : ‖c‖ < ε / 2) :
    volume {x : ℝ | ε < ‖S_lim c x‖} ≤ ENNReal.ofReal (32 * ‖c‖ / ε) := by
  have hsub : {x : ℝ | ε < ‖S_lim c x‖} ⊆ {x : ℝ | ε / 2 < ‖S_lim c x - partialS c 0 x‖} := by
    intro x hx
    have hp0 : ‖partialS c 0 x‖ ≤ ‖c‖ := by
      have hind : ‖(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) x‖ ≤ 1 := by
        by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]
      simpa [partialS, booleFinSumComplex] using
        (mul_le_mul_of_nonneg_left hind (norm_nonneg (c 0))).trans
          (by rw [mul_one]; exact lp.norm_apply_le_norm (by norm_num) c 0)
    have htri := norm_add_le (S_lim c x - partialS c 0 x) (partialS c 0 x)
    rw [sub_add_cancel] at htri; change ε / 2 < ‖S_lim c x - partialS c 0 x‖
    linarith [show ε < ‖S_lim c x‖ from hx]
  have htail : ∑' k : ℕ, ‖c (0 + k + 1)‖ ≤ ‖c‖ := by
    have hsum := (lp_summable_norm c).tsum_eq_zero_add; rw [lp_tsum_norm] at hsum
    simpa [zero_add] using show ∑' k : ℕ, ‖c (k + 1)‖ ≤ ‖c‖ by linarith [norm_nonneg (c 0)]
  refine (measure_mono hsub).trans ((volume_S_lim_sub_partialS_lt c 0 (half_pos hε)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [show 32 * ‖c‖ / ε = 16 * ‖c‖ / (ε / 2) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by norm_num)) (half_pos hε).le

private theorem tendsto_tail_norm_zero (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖c (N + k + 1)‖) atTop (𝓝 0) := by
  have hs : Summable (fun k : ℕ ↦ ‖c (k + 1)‖) :=
    (lp_summable_norm c).comp_injective Nat.succ_injective
  rw [show (fun N : ℕ ↦ ∑' k : ℕ, ‖c (N + k + 1)‖) =
      fun N ↦ (∑' k : ℕ, ‖c (k + 1)‖) - ∑ i ∈ Finset.range N, ‖c (i + 1)‖ by
    ext N; have hsplit := hs.sum_add_tsum_nat_add N
    rw [tsum_congr fun k ↦ by rw [Nat.add_comm k N]] at hsplit; linarith,
    ← sub_self (∑' k : ℕ, ‖c (k + 1)‖)]
  exact tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat

private theorem tendsto_ofReal_tail_norm (u : lp (fun _ : ℕ ↦ ℂ) 1) (r : ℝ) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (16 * (∑' k, ‖u (N + k + 1)‖) / r)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (((tendsto_tail_norm_zero u).const_mul 16).div_const r)

private theorem ae_zero_of_tendsto_measure {f : ℝ → ℂ} {b : ℕ → ℕ → ℝ≥0∞}
    (hb : ∀ m : ℕ, Tendsto (b m) atTop (𝓝 0))
    (hbound : ∀ m N : ℕ, volume {x : ℝ | ((m : ℝ) + 1)⁻¹ < ‖f x‖} ≤ b m N) :
    f =ᵐ[volume] 0 := by
  have hnull (m : ℕ) : volume {x : ℝ | ((m : ℝ) + 1)⁻¹ < ‖f x‖} = 0 :=
    le_antisymm (ge_of_tendsto (hb m) (Filter.Eventually.of_forall (hbound m))) bot_le
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
  exact Set.mem_iUnion.mpr ⟨m, by simpa [one_div] using hm⟩

private theorem S_lim_add_ae (c d : lp (fun _ : ℕ ↦ ℂ) 1) :
    S_lim (c + d) =ᵐ[volume] fun x ↦ S_lim c x + S_lim d x := by
  refine .mono (ae_zero_of_tendsto_measure
    (f := fun x ↦ S_lim (c + d) x - (S_lim c x + S_lim d x))
    (b := fun m N ↦
      ENNReal.ofReal (16 * (∑' k, ‖(c + d) (N + k + 1)‖) / (((m : ℝ) + 1)⁻¹ / 3)) +
      ENNReal.ofReal (16 * (∑' k, ‖c (N + k + 1)‖) / (((m : ℝ) + 1)⁻¹ / 3)) +
      ENNReal.ofReal (16 * (∑' k, ‖d (N + k + 1)‖) / (((m : ℝ) + 1)⁻¹ / 3)))
    (fun m ↦ by simpa using ((tendsto_ofReal_tail_norm (c + d) _).add
      (tendsto_ofReal_tail_norm c _)).add (tendsto_ofReal_tail_norm d _)) fun m N ↦ ?_)
    fun _ hx ↦ sub_eq_zero.mp hx
  set ε := ((m : ℝ) + 1)⁻¹; have hε : 0 < ε / 3 := by positivity
  have hsub : {x : ℝ | ε < ‖S_lim (c + d) x - (S_lim c x + S_lim d x)‖} ⊆
      {x : ℝ | ε / 3 < ‖S_lim (c + d) x - partialS (c + d) N x‖} ∪
      {x : ℝ | ε / 3 < ‖S_lim c x - partialS c N x‖} ∪
      {x : ℝ | ε / 3 < ‖S_lim d x - partialS d N x‖} := fun x hx ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri : ‖S_lim (c + d) x - (S_lim c x + S_lim d x)‖ ≤
        ‖S_lim (c + d) x - partialS (c + d) N x‖ + ‖S_lim c x - partialS c N x‖ +
          ‖S_lim d x - partialS d N x‖ := by
      rw [show S_lim (c + d) x - (S_lim c x + S_lim d x) =
        (S_lim (c + d) x - partialS (c + d) N x) - (S_lim c x - partialS c N x) -
          (S_lim d x - partialS d N x) by rw [partialS_add]; ring]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [show ε < ‖S_lim (c + d) x - (S_lim c x + S_lim d x)‖ from hx]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      (volume_S_lim_sub_partialS_lt (c + d) N hε) (volume_S_lim_sub_partialS_lt c N hε)))
    (volume_S_lim_sub_partialS_lt d N hε)))

private theorem S_lim_smul_ae (α : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    S_lim (α • c) =ᵐ[volume] fun x ↦ α * S_lim c x := by
  refine .mono (ae_zero_of_tendsto_measure (f := fun x ↦ S_lim (α • c) x - α * S_lim c x)
    (b := fun m N ↦
      ENNReal.ofReal (16 * (∑' k, ‖(α • c) (N + k + 1)‖) / (((m : ℝ) + 1)⁻¹ / 2)) +
      ENNReal.ofReal (16 * (∑' k, ‖c (N + k + 1)‖) / (((m : ℝ) + 1)⁻¹ / (2 * (‖α‖ + 1)))))
    (fun m ↦ by
      simpa using (tendsto_ofReal_tail_norm (α • c) (((m : ℝ) + 1)⁻¹ / 2)).add
        (tendsto_ofReal_tail_norm c (((m : ℝ) + 1)⁻¹ / (2 * (‖α‖ + 1))))) fun m N ↦ ?_)
    fun _ hx ↦ sub_eq_zero.mp hx
  set ε := ((m : ℝ) + 1)⁻¹
  have hsub : {x : ℝ | ε < ‖S_lim (α • c) x - α * S_lim c x‖} ⊆
      {x : ℝ | ε / 2 < ‖S_lim (α • c) x - partialS (α • c) N x‖} ∪
      {x : ℝ | ε / (2 * (‖α‖ + 1)) < ‖S_lim c x - partialS c N x‖} := fun x hx ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri := (norm_sub_le (S_lim (α • c) x - partialS (α • c) N x)
      (α * (S_lim c x - partialS c N x))).trans (by rw [norm_mul])
    rw [show (S_lim (α • c) x - partialS (α • c) N x) - α * (S_lim c x - partialS c N x) =
      S_lim (α • c) x - α * S_lim c x by rw [partialS_smul]; ring] at htri
    have hhalf : ‖α‖ * (ε / (2 * (‖α‖ + 1))) ≤ ε / 2 := by
      have hε0 : 0 ≤ ε := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg α, hε0]
    have hmul := mul_le_mul_of_nonneg_left hnot.2 (norm_nonneg α)
    linarith [show ε < ‖S_lim (α • c) x - α * S_lim c x‖ from hx]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    (volume_S_lim_sub_partialS_lt (α • c) N (by positivity))
    (volume_S_lim_sub_partialS_lt c N (by positivity))))

/-! ### Function Banach Space via Hamel Basis of `ℓ¹(ℕ, ℂ)` -/

private noncomputable def lpBasis :=
  Module.Basis.ofVectorSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1)

private noncomputable def S_lim_linear : lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] (ℝ → ℂ) :=
  (Finsupp.linearCombination ℂ fun i ↦ S_lim (lpBasis i)).comp lpBasis.repr.toLinearMap

private theorem S_lim_linear_measurable (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    Measurable (S_lim_linear c) := by
  have h : ∀ f : (↑(Module.Basis.ofVectorSpaceIndex ℂ (lp (fun _ : ℕ ↦ ℂ) 1))) →₀ ℂ,
      Measurable (Finsupp.linearCombination ℂ (fun i ↦ S_lim (lpBasis i)) f) := fun f ↦ by
    induction f using Finsupp.induction with
    | zero => simp only [map_zero]; exact measurable_const
    | single_add a b f _ _ ih =>
      simp only [map_add, Finsupp.linearCombination_single]
      exact ((S_lim_measurable (lpBasis a)).const_smul b).add ih
  exact h (lpBasis.repr c)

private theorem S_lim_linear_ae_eq (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    S_lim_linear c =ᵐ[volume] S_lim c := by
  have h : ∀ f : (↑(Module.Basis.ofVectorSpaceIndex ℂ (lp (fun _ : ℕ ↦ ℂ) 1))) →₀ ℂ,
      Finsupp.linearCombination ℂ (fun i ↦ S_lim (lpBasis i)) f =ᵐ[volume]
        S_lim (Finsupp.linearCombination ℂ (⇑lpBasis) f) := fun f ↦ by
    induction f using Finsupp.induction with
    | zero => simp [S_lim_zero]
    | single_add a b f _ _ ih =>
      simp only [map_add, Finsupp.linearCombination_single]
      filter_upwards [S_lim_add_ae (b • lpBasis a) (Finsupp.linearCombination ℂ (⇑lpBasis) f),
        S_lim_smul_ae b (lpBasis a), ih] with x hadd hsmul hih
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul hih ⊢
      rw [hadd, hsmul, hih]
  simpa [S_lim_linear, Module.Basis.linearCombination_repr] using h (lpBasis.repr c)

private noncomputable def embedL1 : lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] (ℝ ⊕ ℕ → ℂ) where
  toFun c := Sum.elim (S_lim_linear c) (c : ℕ → ℂ)
  map_add' c d := funext <| Sum.rec
    (fun x ↦ congrFun (S_lim_linear.map_add c d) x) (fun k ↦ congrFun (lp.coeFn_add c d) k)
  map_smul' α c := funext <| Sum.rec
    (fun x ↦ congrFun (S_lim_linear.map_smul α c) x) (fun k ↦ congrFun (lp.coeFn_smul α c) k)

/-- Banach space of $m$-measurable functions on $\mathbb{R} \oplus \mathbb{N}$ isometric to
$\ell^1(\mathbb{N}, \mathbb{C})$, in which norm convergence yields a subsequence converging
$m$-almost everywhere yet point evaluations on $\mathbb{R}$ are discontinuous. -/
@[ext]
structure Lemma1CounterexampleSpace where
  /-- Underlying sequence in $\ell^1(\mathbb{N}, \mathbb{C})$. -/
  toLp : lp (fun _ : ℕ ↦ ℂ) 1

noncomputable instance : Zero Lemma1CounterexampleSpace := ⟨⟨0⟩⟩
noncomputable instance : Add Lemma1CounterexampleSpace := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
noncomputable instance : Neg Lemma1CounterexampleSpace := ⟨fun f ↦ ⟨-f.toLp⟩⟩
noncomputable instance : Sub Lemma1CounterexampleSpace := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
noncomputable instance : SMul ℕ Lemma1CounterexampleSpace := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
noncomputable instance : SMul ℤ Lemma1CounterexampleSpace := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
noncomputable instance : SMul ℂ Lemma1CounterexampleSpace := ⟨fun α f ↦ ⟨α • f.toLp⟩⟩

noncomputable instance : AddCommGroup Lemma1CounterexampleSpace :=
  Function.Injective.addCommGroup Lemma1CounterexampleSpace.toLp
    (fun _ _ h ↦ Lemma1CounterexampleSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℂ Lemma1CounterexampleSpace :=
  Function.Injective.module ℂ
    { toFun := Lemma1CounterexampleSpace.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ Lemma1CounterexampleSpace.ext h) (fun _ _ ↦ rfl)

/-- Linear map extracting the underlying `ℓ¹(ℕ, ℂ)` sequence from `Lemma1CounterexampleSpace`. -/
@[expose] noncomputable def toLpLinearMap :
    Lemma1CounterexampleSpace →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 where
  toFun := Lemma1CounterexampleSpace.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance : NormedAddCommGroup Lemma1CounterexampleSpace :=
  NormedAddCommGroup.induced Lemma1CounterexampleSpace (lp (fun _ : ℕ ↦ ℂ) 1)
    toLpLinearMap.toAddMonoidHom fun _ _ h ↦ Lemma1CounterexampleSpace.ext h

noncomputable instance : NormedSpace ℂ Lemma1CounterexampleSpace :=
  NormedSpace.induced ℂ Lemma1CounterexampleSpace (lp (fun _ : ℕ ↦ ℂ) 1) toLpLinearMap

noncomputable instance : NormedSpace ℝ Lemma1CounterexampleSpace :=
  NormedSpace.restrictScalars ℝ ℂ Lemma1CounterexampleSpace

instance : CompleteSpace Lemma1CounterexampleSpace :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε :
        CauchySeq (fun n ↦ (u n).toLp))
    exact ⟨⟨c⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hc ε hε⟩

/-- Pointwise function realization of elements of `Lemma1CounterexampleSpace` on `ℝ ⊕ ℕ`. -/
noncomputable def lemma1CounterexampleEval (f : Lemma1CounterexampleSpace) : ℝ ⊕ ℕ → ℂ :=
  embedL1 f.toLp

theorem lemma1CounterexampleEval_inr (f : Lemma1CounterexampleSpace) (k : ℕ) :
    lemma1CounterexampleEval f (Sum.inr k) = f.toLp k := by rfl

noncomputable instance : FunLike Lemma1CounterexampleSpace (ℝ ⊕ ℕ) ℂ where
  coe := lemma1CounterexampleEval
  coe_injective f g h := Lemma1CounterexampleSpace.ext <| lp.ext <| funext fun k ↦
    (lemma1CounterexampleEval_inr f k).symm.trans <|
      (congrFun h (Sum.inr k)).trans (lemma1CounterexampleEval_inr g k)

private theorem lemma1CounterexampleSpace_inl_ae_eq (c : lp (fun _ : ℕ ↦ ℂ) 1) :
    (fun x : ℝ ↦ (⟨c⟩ : Lemma1CounterexampleSpace) (Sum.inl x)) =ᵐ[volume] S_lim c :=
  S_lim_linear_ae_eq c

/-- Every element of `Lemma1CounterexampleSpace` is measurable on `ℝ ⊕ ℕ`. -/
theorem lemma1CounterexampleSpace_measurable (f : Lemma1CounterexampleSpace) :
    Measurable (f : ℝ ⊕ ℕ → ℂ) :=
  (S_lim_linear_measurable f.toLp).sumElim measurable_from_top

@[simp] theorem lemma1CounterexampleSpace_zero_apply (z : ℝ ⊕ ℕ) :
    (0 : Lemma1CounterexampleSpace) z = 0 := by change embedL1 0 z = 0; simp

@[simp] theorem lemma1CounterexampleSpace_add_apply (f g : Lemma1CounterexampleSpace)
    (z : ℝ ⊕ ℕ) : (f + g) z = f z + g z := by
  change embedL1 (f.toLp + g.toLp) z = embedL1 f.toLp z + embedL1 g.toLp z; simp

@[simp] theorem lemma1CounterexampleSpace_neg_apply (f : Lemma1CounterexampleSpace) (z : ℝ ⊕ ℕ) :
    (-f) z = -f z := by change embedL1 (-f.toLp) z = -embedL1 f.toLp z; simp

@[simp] theorem lemma1CounterexampleSpace_sub_apply (f g : Lemma1CounterexampleSpace)
    (z : ℝ ⊕ ℕ) : (f - g) z = f z - g z := by
  change embedL1 (f.toLp - g.toLp) z = embedL1 f.toLp z - embedL1 g.toLp z; simp

@[simp] theorem lemma1CounterexampleSpace_smul_apply (α : ℂ) (f : Lemma1CounterexampleSpace)
    (z : ℝ ⊕ ℕ) : (α • f) z = α * f z := by
  change embedL1 (α • f.toLp) z = α * embedL1 f.toLp z; simp

/-- Hypothesis (a) of Lemma 1 holds in `Lemma1CounterexampleSpace` via Boole's weak-$(1,1)$ bound
and Borel–Cantelli. -/
theorem lemma1CounterexampleSpace_norm_tendsto_ae_subseq
    (u : ℕ → Lemma1CounterexampleSpace) (l : Lemma1CounterexampleSpace)
    (hu : Tendsto u atTop (𝓝 l)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂lemma1CounterexampleMeasure, Tendsto (fun j ↦ u (φ j) z) atTop (𝓝 (l z)) := by
  have ex (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ‖u n - l‖ < (4 : ℝ)⁻¹ ^ (j + 1) := by
    simpa [dist_eq_norm] using Metric.tendsto_atTop.mp hu ((4 : ℝ)⁻¹ ^ (j + 1)) (by positivity)
  let idx (j : ℕ) : ℕ := Classical.choose (ex j)
  let φ : ℕ → ℕ := Nat.rec (idx 0) fun j prev ↦ max (prev + 1) (idx (j + 1))
  have hstrict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
  have hnorm (j : ℕ) : ‖u (φ j) - l‖ < (4 : ℝ)⁻¹ ^ (j + 1) :=
    Classical.choose_spec (ex j) (φ j) (by cases j <;> simp [φ, idx])
  refine ⟨φ, hstrict, ae_lemma1Measure_iff.mpr ⟨?_, fun k ↦ ?_⟩⟩
  · let A : ℕ → Set ℝ := fun j ↦ {x : ℝ | (2 : ℝ)⁻¹ ^ j < ‖S_lim (u (φ j) - l).toLp x‖}
    have hsum : ∑' j : ℕ, volume (A j) ≠ ∞ := by
      have hbound (j : ℕ) : volume (A j) ≤ ENNReal.ofReal (8 * (2 : ℝ)⁻¹ ^ j) := by
        have hlt : ‖(u (φ j) - l).toLp‖ < (2 : ℝ)⁻¹ ^ j / 2 :=
          (hnorm j).trans_le ((pow_le_pow_left₀ (by positivity)
            (by norm_num : (4 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹) (j + 1)).trans_eq (by rw [pow_succ]; ring))
        refine (volume_S_lim_lt _ (by positivity) hlt).trans (ENNReal.ofReal_le_ofReal ?_)
        calc 32 * ‖(u (φ j) - l).toLp‖ / (2 : ℝ)⁻¹ ^ j
            ≤ 32 * ((4 : ℝ)⁻¹ ^ (j + 1)) / (2 : ℝ)⁻¹ ^ j := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hnorm j).le (by norm_num)) (by positivity)
          _ = 8 * (2 : ℝ)⁻¹ ^ j := by
              have h2j : (2 : ℝ)⁻¹ ^ j ≠ 0 := by positivity
              rw [pow_succ, show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow]
              field_simp [h2j]; norm_num
      exact ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8)]
        exact ENNReal.ofReal_lt_top.ne) (tsum_le_tsum hbound)
    filter_upwards [compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero hsum),
      ae_all_iff.mpr fun j ↦ lemma1CounterexampleSpace_inl_ae_eq (u (φ j) - l).toLp]
      with x hxlim hxeq
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hxlim
    simp only [Set.mem_compl_iff, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hxlim
    obtain ⟨N₀, hN₀⟩ := hxlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨N₀, fun j hj ↦ ?_⟩)
    rw [← lemma1CounterexampleSpace_sub_apply, hxeq j]; exact not_lt.mp (hN₀ j hj)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun j ↦ ?_)
    rw [← lemma1CounterexampleSpace_sub_apply]
    exact (lp.norm_apply_le_norm (by norm_num) (u (φ j) - l).toLp k).trans (hnorm j).le

/-! ### Bochner-Integrable Counterexample and Refutation of Literal Lemma 1 -/

/-- Bochner-integrable map `Φ : ℕ → Lemma1CounterexampleSpace` whose coordinate evaluations
diverge on `(0, 1)`. -/
noncomputable def lemma1CounterexampleFun : ℕ → Lemma1CounterexampleSpace
  | 0 => (1000 : ℂ) • ⟨lp.single 1 0 1⟩
  | k + 1 => ((2 : ℂ) ^ (k + 2) * (dyadicA (k + 1) : ℂ)) • ⟨lp.single 1 (k + 1) 1⟩

private theorem norm_smul_lp_single (α : ℂ) (n : ℕ) :
    ‖(α • ⟨lp.single 1 n 1⟩ : Lemma1CounterexampleSpace)‖ = ‖α‖ := by
  have h1 : ‖(⟨lp.single 1 n 1⟩ : Lemma1CounterexampleSpace)‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := (1 : ℝ≥0∞)) (by norm_num) n (1 : ℂ)).trans norm_one
  rw [norm_smul, h1, mul_one]

theorem lemma1CounterexampleFun_integrable :
    Integrable lemma1CounterexampleFun lemma1CounterexampleMu := by
  rw [lemma1CounterexampleMu, integrable_sum_measure_iff]
  refine ⟨fun w ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne, ?_⟩
  have hterm (w : ℕ) : ∫ y, ‖lemma1CounterexampleFun y‖ ∂
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (w + 1)) • Measure.dirac w) =
      if w = 0 then 500 else dyadicA w := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rcases w with _ | k
    · simp [lemma1CounterexampleFun, norm_smul_lp_single]; norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, lemma1CounterexampleFun, norm_smul_lp_single,
        norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_of_nonneg (dyadicA_pos k).le]
      have h2k : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ h2k, one_mul]
  exact (summable_congr hterm).mpr
    ((summable_nat_add_iff 1).mp (by simpa using summable_dyadicA_succ))

private theorem integral_lemma1CounterexampleFun_toLp (n : ℕ) :
    (∫ w, lemma1CounterexampleFun w ∂lemma1CounterexampleMu).toLp n =
      if n = 0 then 500 else (dyadicA n : ℂ) := by
  have hsmul (α : ℂ) (f : Lemma1CounterexampleSpace) : (α • f).toLp = α • f.toLp := rfl
  let ev : Lemma1CounterexampleSpace →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ f.toLp n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun α f ↦ by
        change (α • f.toLp) n = α * f.toLp n
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] }
    1 fun f ↦ (lp.norm_apply_le_norm (by norm_num) f.toLp n).trans_eq (one_mul _).symm
  rw [show (∫ w, lemma1CounterexampleFun w ∂lemma1CounterexampleMu).toLp n =
      ∫ w, ev (lemma1CounterexampleFun w) ∂lemma1CounterexampleMu from
      (ev.integral_comp_comm lemma1CounterexampleFun_integrable).symm,
    lemma1CounterexampleMu,
    integral_sum_measure (ev.integrable_comp lemma1CounterexampleFun_integrable)]
  have hterm (w : ℕ) : ∫ y, ev (lemma1CounterexampleFun y) ∂
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (w + 1)) • Measure.dirac w) =
      if w = n then (if n = 0 then 500 else (dyadicA n : ℂ)) else 0 := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    change (((2 : ℝ)⁻¹ ^ (w + 1) : ℝ) : ℂ) * (lemma1CounterexampleFun w).toLp n = _
    rcases w with _ | k
    · rw [lemma1CounterexampleFun, hsmul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single]
      rcases n with _ | m
      · simp; norm_num
      · simp
    · rw [lemma1CounterexampleFun, hsmul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single]
      by_cases hkn : k + 1 = n
      · subst hkn; simp only [↓reduceIte, Nat.succ_ne_zero, Pi.single_eq_same, mul_one]
        have h2k : (2 : ℂ) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        push_cast; rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ h2k, one_mul]
      · simp [hkn, Ne.symm hkn]
  simp_rw [hterm, tsum_ite_eq]

private theorem ae_inl_Ioo_not_integrable :
    ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 →
      ¬ Integrable (fun w ↦ lemma1CounterexampleFun w (Sum.inl x)) lemma1CounterexampleMu := by
  have hae_q : ∀ᵐ x ∂volume, x ∉ Set.range (fun k : ℕ ↦ dyadicQ (k + 1)) :=
    compl_mem_ae_iff.mpr ((Set.countable_range _).measure_zero volume)
  filter_upwards [ae_all_iff.mpr fun k ↦
      lemma1CounterexampleSpace_inl_ae_eq (lp.single 1 (k + 1) 1),
    hae_q] with x hsing hxq hxIoo hint
  rw [lemma1CounterexampleMu, integrable_sum_measure_iff] at hint
  refine not_summable_dyadicA_div_abs hxIoo
    ((hint.2.comp_injective Nat.succ_injective).congr fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hne : x ≠ dyadicQ (k + 1) := fun h ↦ hxq ⟨k, h.symm⟩
  have hval : lemma1CounterexampleFun (k + 1) (Sum.inl x) =
      ((2 : ℂ) ^ (k + 2) * (dyadicA (k + 1) : ℂ)) * (1 / ((x : ℂ) - dyadicQ (k + 1))) := by
    rw [lemma1CounterexampleFun, lemma1CounterexampleSpace_smul_apply, hsing k,
      S_lim_single_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rw [hval, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
    Complex.norm_of_nonneg (dyadicA_pos k).le, norm_div, norm_one,
    show ((x : ℂ) - dyadicQ (k + 1)) = ((x - dyadicQ (k + 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, one_div]
  have h2k : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
  rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2k, one_mul, div_eq_mul_inv]

theorem not_ae_integrable_lemma1CounterexampleFun :
    ¬ ∀ᵐ z ∂lemma1CounterexampleMeasure,
      Integrable (fun w ↦ lemma1CounterexampleFun w z) lemma1CounterexampleMu := by
  intro hae
  have hnull : ∀ᵐ x ∂volume, x ∉ Set.Ioo (0 : ℝ) 1 :=
    (ae_lemma1Measure_iff.mp hae).1.and ae_inl_Ioo_not_integrable |>.mono
      fun x ⟨hi, hni⟩ hx ↦ hni hx hi
  rw [ae_iff, show {x : ℝ | ¬x ∉ Set.Ioo (0 : ℝ) 1} = Set.Ioo 0 1 by ext; simp] at hnull
  rw [Real.volume_Ioo] at hnull; norm_num at hnull

theorem not_ae_eq_bochner_integral_lemma1CounterexampleFun :
    ¬ ∀ᵐ z ∂lemma1CounterexampleMeasure,
      (∫ w, lemma1CounterexampleFun w ∂lemma1CounterexampleMu) z =
        ∫ w, lemma1CounterexampleFun w z ∂lemma1CounterexampleMu := by
  intro hae
  let I := ∫ w, lemma1CounterexampleFun w ∂lemma1CounterexampleMu
  let c_tail : lp (fun _ : ℕ ↦ ℂ) 1 := I.toLp - (500 : ℂ) • lp.single 1 0 1
  have htail_norm : ‖c_tail‖ < 1 / 100 := by
    rw [← lp_tsum_norm c_tail, (lp_summable_norm c_tail).tsum_eq_zero_add]
    have hc0 : c_tail 0 = 0 := by
      simp only [c_tail, I, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single, Pi.single_eq_same, mul_one, integral_lemma1CounterexampleFun_toLp]
      norm_num
    have hck (k : ℕ) : ‖c_tail (k + 1)‖ = dyadicA (k + 1) := by
      simp only [c_tail, I, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero, sub_zero,
        integral_lemma1CounterexampleFun_toLp, Nat.succ_ne_zero, ↓reduceIte,
        Complex.norm_of_nonneg (dyadicA_pos k).le]
    simp_rw [hc0, norm_zero, zero_add, hck]; exact tsum_dyadicA_succ_lt
  have hvol_bound : volume {x : ℝ | 100 < ‖S_lim c_tail x‖} ≤ ENNReal.ofReal (32 / 10000) :=
    (volume_S_lim_lt c_tail (by norm_num) (lt_trans htail_norm (by norm_num))).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hsub_ae : Set.Ioo (0 : ℝ) 1 ≤ᵐ[volume] {x : ℝ | 100 < ‖S_lim c_tail x‖} := by
    filter_upwards [(ae_lemma1Measure_iff.mp hae).1, ae_inl_Ioo_not_integrable,
      lemma1CounterexampleSpace_inl_ae_eq I.toLp,
      S_lim_add_ae ((500 : ℂ) • lp.single 1 0 1) c_tail,
      S_lim_smul_ae 500 (lp.single 1 0 1)] with x hxeq hnotint hIlim hSadd hSsmul hxIoo
    have hI0 : I (Sum.inl x) = 0 := hxeq.trans (integral_undef (hnotint hxIoo))
    have hIval : I (Sum.inl x) = 500 + S_lim c_tail x := by
      change (⟨I.toLp⟩ : Lemma1CounterexampleSpace) (Sum.inl x) = 500 + S_lim c_tail x
      rw [hIlim, show I.toLp = (500 : ℂ) • lp.single 1 0 1 + c_tail from (add_sub_cancel _ _).symm,
        hSadd, hSsmul, S_lim_single_zero, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hxIoo),
        Pi.one_apply, mul_one]
    have hSval : S_lim c_tail x = -500 := by linear_combination hI0 - hIval
    change (100 : ℝ) < ‖S_lim c_tail x‖; rw [hSval, norm_neg, Complex.norm_ofNat]; norm_num
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (32 / 10000) := by
    simpa [Real.volume_Ioo] using (measure_mono_ae hsub_ae).trans hvol_bound
  exact absurd (lt_of_le_of_lt hle (ENNReal.ofReal_lt_one.mpr (by norm_num))) (lt_irrefl 1)

/-- Explicit counterexample witnessing all hypotheses of literal Lemma 1 (`main.tex:93-108`)
while both pointwise a.e. integrability and a.e. Bochner evaluation fail. -/
theorem lemma1Counterexample_holds :
    ∃ (X Ω F : Type) (_ : MeasurableSpace X) (m : Measure X) (_ : SigmaFinite m)
      (_ : MetricSpace Ω) (_ : MeasurableSpace Ω) (_ : BorelSpace Ω)
      (_ : SigmaCompactSpace Ω) (_ : ProperSpace Ω) (_ : SecondCountableTopology Ω)
      (μ : Measure Ω) (_ : IsFiniteMeasure μ) (_ : IsLocallyFiniteMeasure μ) (_ : μ.Regular)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : NormedSpace ℝ F)
      (_ : CompleteSpace F) (_ : FunLike F X ℂ),
      (∀ s : Set Ω, s.Nonempty → 0 < μ s) ∧ (∀ f : F, Measurable (f : X → ℂ)) ∧
      (∀ z : X, (0 : F) z = 0) ∧ (∀ f g : F, ∀ z : X, (f + g) z = f z + g z) ∧
      (∀ (α : ℂ) (f : F) (z : X), (α • f) z = α * f z) ∧
      (∀ (u : ℕ → F) (l : F), Tendsto u atTop (𝓝 l) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂m, Tendsto (fun j ↦ u (φ j) z) atTop (𝓝 (l z))) ∧
      ∃ Φ : Ω → F, Integrable Φ μ ∧
        (¬ ∀ᵐ z ∂m, Integrable (fun w ↦ Φ w z) μ) ∧
        (¬ ∀ᵐ z ∂m, (∫ w, Φ w ∂μ) z = ∫ w, Φ w z ∂μ) := by
  have := sigmaFinite_lemma1CounterexampleMeasure
  have := isFiniteMeasure_lemma1CounterexampleMu
  exact ⟨ℝ ⊕ ℕ, ℕ, Lemma1CounterexampleSpace, inferInstance, lemma1CounterexampleMeasure,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, lemma1CounterexampleMu, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    lemma1CounterexampleMu_pos_of_nonempty, lemma1CounterexampleSpace_measurable,
    lemma1CounterexampleSpace_zero_apply, lemma1CounterexampleSpace_add_apply,
    lemma1CounterexampleSpace_smul_apply, lemma1CounterexampleSpace_norm_tendsto_ae_subseq,
    lemma1CounterexampleFun, lemma1CounterexampleFun_integrable,
    not_ae_integrable_lemma1CounterexampleFun, not_ae_eq_bochner_integral_lemma1CounterexampleFun⟩

/-- Refutation of literal Lemma 1 (`main.tex:93-108`) under all stated hypotheses. -/
theorem not_lemma1_bochner_integral_eval_ae :
    ¬ ∀ (X Ω F : Type) [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
      [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      [SigmaCompactSpace Ω] [ProperSpace Ω] [SecondCountableTopology Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] [IsLocallyFiniteMeasure μ] [μ.Regular]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
      [CompleteSpace F] [FunLike F X ℂ],
      (∀ s : Set Ω, s.Nonempty → 0 < μ s) → (∀ f : F, Measurable (f : X → ℂ)) →
      (∀ z : X, (0 : F) z = 0) → (∀ f g : F, ∀ z : X, (f + g) z = f z + g z) →
      (∀ (α : ℂ) (f : F) (z : X), (α • f) z = α * f z) →
      (∀ (u : ℕ → F) (l : F), Tendsto u atTop (𝓝 l) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂m, Tendsto (fun j ↦ u (φ j) z) atTop (𝓝 (l z))) →
      ∀ Φ : Ω → F, Integrable Φ μ →
        ∀ᵐ z ∂m, (∫ w, Φ w ∂μ) z = ∫ w, Φ w z ∂μ := by
  intro hforall
  obtain ⟨X, Ω, F, _, m, _, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, _,
    hpos, hmeas, hzero, hadd, hsmul, ha, Φ, hint, _, hnot⟩ := lemma1Counterexample_holds
  exact hnot (@hforall X Ω F _ m _ _ _ _ _ _ _ μ _ _ _ _ _ _ _ _
    hpos hmeas hzero hadd hsmul ha Φ hint)

end Papers.arxiv_2101_05227

