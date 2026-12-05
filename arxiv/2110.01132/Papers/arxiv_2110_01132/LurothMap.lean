module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lüroth Distribution, Lüroth Map, and Infinite-Mean Strong Law

Formalization of the foundational setup in Section 1 of Athreya and Athreya,
*Extrema of Luroth Digits and a zeta function limit relation* (`arXiv:2110.01132v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lüroth PMF and measure on `ℕ`** (`lurothPMF`, `lurothMeasure`): discrete probability
   distribution with $p(0) = 0$ and $p(n) = \frac{1}{n(n+1)}$ for $n \ge 1$, together with
   singleton and tail formulas (`lurothMeasure_real_Ici`, `lurothMeasure_real_gt`).
2. **Lüroth map and i.i.d. digit sequence on `(0, 1]`** (`lurothDigit`, `lurothMap`,
   `lurothUnitMeasure`, `lurothDigitSeq`): Lebesgue measure preservation
   (`measurePreserving_lurothMap`) and mutual independence with common law `lurothMeasure`
   (`isIIDSample_lurothDigitSeq`).
3. **Sample sum, sample maximum, and infinite-mean strong law** (`sampleSum`, `sampleMax`,
   `lintegral_natCast_lurothMeasure`, `not_integrable_natCast_lurothMeasure`,
   `ae_tendsto_sampleSum_div_atTop`, `ae_tendsto_lurothDigitSeq_sampleSum_div_atTop`).

## Source correspondence

- `Luroth_Extrema__INTEGERS_formatting_.tex` (lines 114–138):
  - Lüroth distribution $P(X_1 = n) = \frac{1}{n(n+1)}$ ($n \ge 1$): `lurothPMF`,
    `lurothMeasure`, `lurothMeasure_real_singleton`, `lurothMeasure_real_Ici`.
  - Lüroth map $L(x) = N(x)((N(x)+1)x - 1)$ with $N(x) = \lfloor 1/x \rfloor$ and Lebesgue
    invariance: `lurothDigit`, `lurothMap`, `lurothUnitMeasure`, `measurePreserving_lurothMap`.
  - Digit sequence $X_k = N(L^{k-1}(U))$ (zero-indexed here as $k \mapsto N(L^k(U))$):
    `lurothDigitSeq`, `isIIDSample_lurothDigitSeq`.
  - Sample sum $S_k$, sample maximum $M_k$, infinite expectation $E(X_1) = \infty$, and
    $S_k / k \to +\infty$ almost surely: `sampleSum`, `sampleMax`,
    `lintegral_natCast_lurothMeasure`, `not_integrable_natCast_lurothMeasure`,
    `ae_tendsto_sampleSum_div_atTop`, `ae_tendsto_lurothDigitSeq_sampleSum_div_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Lüroth PMF and Measure on `ℕ` -/

section LurothPMF

private def lurothRealWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / ((n : ℝ) * ((n : ℝ) + 1))

private lemma lurothRealWeight_nonneg (n : ℕ) : 0 ≤ lurothRealWeight n := by
  dsimp [lurothRealWeight]; split_ifs <;> positivity

private lemma lurothWeight_eq_ofReal (n : ℕ) :
    (if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹) =
      ENNReal.ofReal (lurothRealWeight n) := by
  dsimp [lurothRealWeight]
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hprod_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
    rw [one_div, ENNReal.ofReal_inv_of_pos hprod_pos, ENNReal.ofReal_mul hn_pos.le,
      ENNReal.ofReal_add hn_pos.le zero_le_one, ENNReal.ofReal_one]
    simp only [ENNReal.ofReal_natCast]

private lemma sum_Ico_one_div_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b with
  | zero => exact absurd (Nat.eq_zero_of_le_zero hab ▸ ha) (by omega)
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring

private lemma sum_range_lurothRealWeight {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, lurothRealWeight n = 1 - 1 / (N : ℝ) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN,
    show lurothRealWeight 0 = 0 by simp [lurothRealWeight], zero_add]
  have hcongr : ∑ n ∈ Finset.Ico 1 N, lurothRealWeight n =
      ∑ n ∈ Finset.Ico 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      simp [lurothRealWeight, hn0]
  rw [hcongr, sum_Ico_one_div_mul_add_one le_rfl hN]; norm_num

private lemma lurothPMF_hasSum :
    HasSum
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹) 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hsum : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹) =
      ENNReal.ofReal (∑ n ∈ Finset.range N, lurothRealWeight n) := fun N ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ lurothRealWeight_nonneg n]
    exact Finset.sum_congr rfl fun n _ ↦ lurothWeight_eq_ofReal n
  simp_rw [hsum]
  have htend_sub : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at htend_sub
  have htend_real :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lurothRealWeight n) atTop (𝓝 1) :=
    htend_sub.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (sum_range_lurothRealWeight hN).symm)
  simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal htend_real

/-- The Lüroth probability mass function on `ℕ`, supported on `{1, 2, ...}` with
$p(0) = 0$ and $p(n) = (n(n+1))^{-1}$ for $n \ge 1$. -/
def lurothPMF : PMF ℕ :=
  ⟨fun n : ℕ ↦ if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹,
    lurothPMF_hasSum⟩

/-- Definitional unfolding of `lurothPMF` as a function `ℕ → ℝ≥0∞`. -/
theorem lurothPMF_def :
    (lurothPMF : ℕ → ℝ≥0∞) = fun n : ℕ ↦
      if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹ := by rfl

/-- Evaluation of `lurothPMF` at any `n : ℕ`. -/
theorem lurothPMF_apply (n : ℕ) :
    lurothPMF n = if n = 0 then (0 : ℝ≥0∞) else ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹ := by rfl

/-- The Lüroth distribution assigns zero mass to `0`. -/
@[simp, grind =]
theorem lurothPMF_zero : lurothPMF 0 = 0 := by simp [lurothPMF_apply]

/-- For `0 < n`, `lurothPMF n = ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹`. -/
@[simp, grind =]
theorem lurothPMF_apply_of_pos {n : ℕ} (hn : 0 < n) :
    lurothPMF n = ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1))⁻¹ := by simp [lurothPMF_apply, hn.ne']

/-- Real-valued probability mass `(lurothPMF n).toReal = 1 / ((n : ℝ) * (n + 1))` for `1 ≤ n`. -/
theorem lurothPMF_toReal_eq {n : ℕ} (hn : 1 ≤ n) :
    (lurothPMF n).toReal = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hn0 : n ≠ 0 := by omega
  rw [lurothPMF_apply, lurothWeight_eq_ofReal, ENNReal.toReal_ofReal (lurothRealWeight_nonneg n)]
  simp [lurothRealWeight, hn0]

/-- The Lüroth probability measure on `ℕ` induced by `lurothPMF`. -/
def lurothMeasure : Measure ℕ := lurothPMF.toMeasure

/-- Definitional unfolding of `lurothMeasure`. -/
theorem lurothMeasure_def : lurothMeasure = lurothPMF.toMeasure := by rfl

/-- `lurothMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureLurothMeasure : IsProbabilityMeasure lurothMeasure := by
  rw [lurothMeasure_def]; infer_instance

/-- Under `lurothMeasure`, `{0}` has measure `0`. -/
@[simp]
theorem lurothMeasure_singleton_zero : lurothMeasure {0} = 0 := by
  rw [lurothMeasure_def, lurothPMF.toMeasure_apply_singleton 0 (measurableSet_singleton 0),
    lurothPMF_zero]

/-- For `1 ≤ n`, `lurothMeasure.real {n} = 1 / ((n : ℝ) * (n + 1))`. -/
theorem lurothMeasure_real_singleton {n : ℕ} (hn : 1 ≤ n) :
    lurothMeasure.real {n} = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [lurothMeasure_def, measureReal_def,
    lurothPMF.toMeasure_apply_singleton n (measurableSet_singleton n), lurothPMF_toReal_eq hn]

/-- Tail probability of `lurothMeasure` on `[n, ∞)` for `1 ≤ n`:
`lurothMeasure.real (Ici n) = 1 / n`. -/
theorem lurothMeasure_real_Ici {n : ℕ} (hn : 1 ≤ n) :
    lurothMeasure.real (Set.Ici n) = 1 / (n : ℝ) := by
  have hmeas : lurothMeasure (Set.Ici n) = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [lurothMeasure_def, lurothPMF.toMeasure_apply .of_discrete]
    have hreal_tend :
        Tendsto (fun N : ℕ ↦ 1 / (n : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (n : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hreal_tend
    have hreal_sum :
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (Set.Ici n).indicator lurothRealWeight k)
          atTop (𝓝 (1 / (n : ℝ))) := by
      refine hreal_tend.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hnN
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter]
      have hfilter : (Finset.range N).filter (fun k ↦ k ∈ Set.Ici n) = Finset.Ico n N := by
        ext k; simp [Finset.mem_Ico, Set.mem_Ici, and_comm]
      rw [hfilter, Finset.sum_congr rfl fun k hk ↦ ?_, sum_Ico_one_div_mul_add_one hn hnN]
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [lurothRealWeight, hk0]
    have heq_ofReal : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (Set.Ici n).indicator lurothPMF k) =
          ENNReal.ofReal (∑ k ∈ Finset.range N, (Set.Ici n).indicator lurothRealWeight k) := by
      intro N
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        Set.indicator_nonneg (fun _ _ ↦ lurothRealWeight_nonneg _) k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ Set.Ici n <;> simp [hk, lurothPMF_apply, lurothWeight_eq_ofReal]
    have htend :
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (Set.Ici n).indicator lurothPMF k)
          atTop (𝓝 (ENNReal.ofReal (1 / (n : ℝ)))) := by
      simp_rw [heq_ofReal]
      exact ENNReal.tendsto_ofReal hreal_sum
    exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) htend
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by positivity)]

/-- Strict tail probability on `{n : ℕ | m < n}` under `lurothMeasure`. -/
theorem lurothMeasure_real_Ioi_natCast (m : ℕ) :
    lurothMeasure.real {n : ℕ | m < n} = 1 / ((m : ℝ) + 1) := by
  have hset : {n : ℕ | m < n} = Set.Ici (m + 1) := by ext n; simp
  rw [hset, lurothMeasure_real_Ici (Nat.succ_pos m)]
  push_cast; rfl

/-- Strict tail probability `lurothMeasure.real {n : ℕ | x < (n : ℝ)} = 1 / (⌊x⌋₊ + 1)`
for all `0 ≤ x`. -/
theorem lurothMeasure_real_gt {x : ℝ} (hx : 0 ≤ x) :
    lurothMeasure.real {n : ℕ | x < (n : ℝ)} = 1 / ((⌊x⌋₊ : ℝ) + 1) := by
  have hset : {n : ℕ | x < (n : ℝ)} = {n : ℕ | ⌊x⌋₊ < n} := by
    ext n; simp [Nat.floor_lt hx]
  rw [hset, lurothMeasure_real_Ioi_natCast ⌊x⌋₊]

end LurothPMF

/-! ### 2. Lüroth Map and I.I.D. Digit Sequence on `(0, 1]` -/

section LurothDynamics

/-- First Lüroth digit function $N(x) = \lfloor 1/x \rfloor$ on `ℝ`. -/
def lurothDigit (x : ℝ) : ℕ :=
  ⌊x⁻¹⌋₊

/-- Definitional unfolding of `lurothDigit`. -/
theorem lurothDigit_def : lurothDigit = fun x : ℝ ↦ ⌊x⁻¹⌋₊ := by rfl

/-- Pointwise formula for `lurothDigit`. -/
theorem lurothDigit_apply (x : ℝ) : lurothDigit x = ⌊x⁻¹⌋₊ := by rfl

/-- For `x ∈ (0, 1]` and `1 ≤ n`, `lurothDigit x = n` iff `x ∈ (1 / (n + 1), 1 / n]`. -/
theorem lurothDigit_eq_iff_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    lurothDigit x = n ↔ x ∈ Set.Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
  rw [lurothDigit_apply, Nat.floor_eq_iff (inv_nonneg.mpr hx.1.le)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Set.mem_Ioc, one_div]
  rw [le_inv_comm₀ hn_pos hx.1, inv_lt_comm₀ hn1_pos hx.1, and_comm]

/-- For `x ∈ (0, 1]`, the first Lüroth digit satisfies `1 ≤ lurothDigit x`. -/
theorem one_le_lurothDigit {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 1 ≤ lurothDigit x := by
  rw [lurothDigit_apply]
  exact Nat.le_floor (by simpa using (one_le_inv₀ hx.1).mpr hx.2)

/-- Measurability of `lurothDigit : ℝ → ℕ`. -/
theorem measurable_lurothDigit : Measurable lurothDigit := by
  rw [lurothDigit_def]
  exact Nat.measurable_floor.comp measurable_inv

/-- The Lüroth map $L(x) = N(x)((N(x) + 1)x - 1)$ on `ℝ`. -/
def lurothMap (x : ℝ) : ℝ :=
  (lurothDigit x : ℝ) * (((lurothDigit x : ℝ) + 1) * x - 1)

/-- Definitional unfolding of `lurothMap`. -/
theorem lurothMap_def :
    lurothMap = fun x : ℝ ↦ (lurothDigit x : ℝ) * (((lurothDigit x : ℝ) + 1) * x - 1) := by rfl

/-- Pointwise formula for `lurothMap`. -/
theorem lurothMap_apply (x : ℝ) :
    lurothMap x = (lurothDigit x : ℝ) * (((lurothDigit x : ℝ) + 1) * x - 1) := by rfl

/-- On each cylinder interval `(1 / (n + 1), 1 / n]` (`1 ≤ n`), `lurothMap` is affine. -/
theorem lurothMap_eq_on_Ioc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    lurothMap x = (n : ℝ) * (((n : ℝ) + 1) * x - 1) := by
  have hx01 : x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_trans (by positivity) hx.1,
      hx.2.trans (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity))⟩
  rw [lurothMap_apply, (lurothDigit_eq_iff_mem_Ioc hx01 hn).mpr hx]

/-- The Lüroth map carries `(0, 1]` into `(0, 1]`. -/
theorem lurothMap_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    lurothMap x ∈ Set.Ioc (0 : ℝ) 1 := by
  set n := lurothDigit x
  have hn : 1 ≤ n := one_le_lurothDigit hx
  have hxI : x ∈ Set.Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    (lurothDigit_eq_iff_mem_Ioc hx hn).mp rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lurothMap_apply]
  refine ⟨mul_pos hn_pos (sub_pos.mpr ((div_lt_iff₀' hn1_pos).mp hxI.1)), ?_⟩
  have h1 : ((n : ℝ) + 1) * ((n : ℝ) * x) ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right hn1_pos.le ((le_div_iff₀' hn_pos).mp hxI.2)
  linarith [show (n : ℝ) * (((n : ℝ) + 1) * x - 1) =
    ((n : ℝ) + 1) * ((n : ℝ) * x) - (n : ℝ) by ring]

/-- Iterates of `lurothMap` preserve membership in `(0, 1]`. -/
theorem lurothMap_iterate_mem_Ioc (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    lurothMap^[k] x ∈ Set.Ioc (0 : ℝ) 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (lurothMap_mem_Ioc hx)

/-- Measurability of `lurothMap : ℝ → ℝ`. -/
theorem measurable_lurothMap : Measurable lurothMap := by
  rw [lurothMap_def]
  have hcast : Measurable (fun x : ℝ ↦ (lurothDigit x : ℝ)) :=
    measurable_from_top.comp measurable_lurothDigit
  exact hcast.mul (((hcast.add measurable_const).mul measurable_id).sub measurable_const)

/-- Uniform probability measure on `(0, 1]`, given by Lebesgue measure restricted to `Ioc 0 1`. -/
def lurothUnitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `lurothUnitMeasure`. -/
theorem lurothUnitMeasure_def : lurothUnitMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by rfl

/-- `lurothUnitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLurothUnitMeasure :
    IsProbabilityMeasure lurothUnitMeasure := by
  refine ⟨?_⟩
  rw [lurothUnitMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc]
  norm_num

private def lurothBranchInterval (k : ℕ) : Set ℝ :=
  Set.Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))

private def lurothBranchMap (k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) + 1) * (((k : ℝ) + 2) * x - 1)

private lemma lurothBranchInterval_eq_Ioc (k : ℕ) :
    lurothBranchInterval k =
      Set.Ioc (1 / (((k + 1 : ℕ) : ℝ) + 1)) (1 / ((k + 1 : ℕ) : ℝ)) := by
  push_cast [lurothBranchInterval]; ring_nf

private lemma lurothBranchInterval_subset_Ioc (k : ℕ) :
    lurothBranchInterval k ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hx ↦ by
  rw [lurothBranchInterval_eq_Ioc] at hx
  exact ⟨lt_trans (by positivity) hx.1,
    hx.2.trans (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ k.zero_le) (by positivity))⟩

private lemma lurothDigit_eq_of_mem_lurothBranchInterval {k : ℕ} {x : ℝ}
    (hx : x ∈ lurothBranchInterval k) : lurothDigit x = k + 1 :=
  (lurothDigit_eq_iff_mem_Ioc (lurothBranchInterval_subset_Ioc k hx) (Nat.succ_pos k)).mpr
    (lurothBranchInterval_eq_Ioc k ▸ hx)

private lemma lurothMap_eq_lurothBranchMap {k : ℕ} {x : ℝ}
    (hx : x ∈ lurothBranchInterval k) : lurothMap x = lurothBranchMap k x := by
  rw [lurothMap_eq_on_Ioc (Nat.succ_pos k) (lurothBranchInterval_eq_Ioc k ▸ hx), lurothBranchMap]
  push_cast; ring

private lemma iUnion_lurothBranchInterval :
    (⋃ k : ℕ, lurothBranchInterval k) = Set.Ioc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨k, hk⟩ ↦ lurothBranchInterval_subset_Ioc k hk, fun hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (one_le_lurothDigit hx))
  have hxI := (lurothDigit_eq_iff_mem_Ioc hx (Nat.succ_pos m)).mp hm
  exact ⟨m, lurothBranchInterval_eq_Ioc m ▸ hxI⟩

private lemma pairwise_disjoint_lurothBranchInterval :
    Pairwise (Disjoint on lurothBranchInterval) := fun _ _ hij ↦
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (Nat.succ.inj
    ((lurothDigit_eq_of_mem_lurothBranchInterval hxi).symm.trans
      (lurothDigit_eq_of_mem_lurothBranchInterval hxj)))

private lemma preimage_lurothBranchMap_inter_Ioc (k : ℕ) (B : Set ℝ) :
    lurothMap ⁻¹' B ∩ lurothBranchInterval k =
      lurothBranchMap k ⁻¹' (B ∩ Set.Ioc (0 : ℝ) 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hxB, hxJ⟩
    have hL := lurothMap_eq_lurothBranchMap hxJ
    exact ⟨hL ▸ hxB, hL ▸ lurothMap_mem_Ioc (lurothBranchInterval_subset_Ioc k hxJ)⟩
  · rintro ⟨hxB, hx0, hx1⟩
    rw [lurothBranchMap] at hx0 hx1
    have hlt : 1 < ((k : ℝ) + 2) * x := by
      linarith [(mul_pos_iff_of_pos_left hk1_pos).mp hx0]
    have hle : ((k : ℝ) + 2) * x - 1 ≤ 1 / ((k : ℝ) + 1) := (le_div_iff₀' hk1_pos).mpr hx1
    have h2 : ((k : ℝ) + 2) * x ≤ ((k : ℝ) + 2) * (1 / ((k : ℝ) + 1)) := by
      have heq : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) * (1 / ((k : ℝ) + 1)) := by
        field_simp; ring
      linarith
    have hxJ : x ∈ lurothBranchInterval k :=
      ⟨(div_lt_iff₀' hk2_pos).mpr hlt, le_of_mul_le_mul_left h2 hk2_pos⟩
    exact ⟨lurothMap_eq_lurothBranchMap hxJ ▸ hxB, hxJ⟩

private lemma volume_preimage_lurothBranchMap (k : ℕ) (S : Set ℝ) :
    volume (lurothBranchMap k ⁻¹' S) = lurothPMF (k + 1) * volume S := by
  let c : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2)
  have hc_pos : 0 < c := by positivity
  have hpre :
      lurothBranchMap k ⁻¹' S = (c * ·) ⁻¹' ((-((k : ℝ) + 1) + ·) ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, lurothBranchMap, c]
    rw [show ((k : ℝ) + 1) * (((k : ℝ) + 2) * x - 1) =
      -((k : ℝ) + 1) + ((k : ℝ) + 1) * ((k : ℝ) + 2) * x by ring]
  rw [hpre, Real.volume_preimage_mul_left hc_pos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hc_pos), ENNReal.ofReal_inv_of_pos hc_pos,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
    ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    lurothPMF_apply_of_pos (Nat.succ_pos k)]
  push_cast; ring_nf

private lemma tsum_eq_tsum_succ_of_zero (f : ℕ → ℝ≥0∞) (hf0 : f 0 = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, f (k + 1) := by
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    (ENNReal.tendsto_nat_tsum f).comp (tendsto_add_atTop_nat 1)
  have ht2 :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n) atTop (𝓝 (∑' k : ℕ, f (k + 1))) := by
    simp_rw [Finset.sum_range_succ', hf0, add_zero]
    exact ENNReal.tendsto_nat_tsum (fun k ↦ f (k + 1))
  exact tendsto_nhds_unique ht1 ht2

private lemma lurothUnitMeasure_inter_preimage_lurothMap
    (A : Set ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    lurothUnitMeasure (lurothDigit ⁻¹' A ∩ lurothMap ⁻¹' B) =
      lurothMeasure A * lurothUnitMeasure B := by
  have hset :
      lurothDigit ⁻¹' A ∩ lurothMap ⁻¹' B ∩ Set.Ioc (0 : ℝ) 1 =
        ⋃ k : ℕ, (lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k)) := by
    rw [← iUnion_lurothBranchInterval, Set.inter_iUnion]
    exact Set.iUnion_congr fun k ↦ by ext x; simp only [Set.mem_inter_iff]; tauto
  have hmeas_branch : ∀ k : ℕ,
      MeasurableSet (lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k)) := fun _ ↦
    (measurable_lurothDigit .of_discrete).inter
      ((measurable_lurothMap hB).inter measurableSet_Ioc)
  have hdisj : Pairwise
      (Disjoint on fun k : ℕ ↦ lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k)) :=
    fun _ _ hij ↦ ((pairwise_disjoint_lurothBranchInterval hij).mono_left
      (Set.inter_subset_right.trans Set.inter_subset_right)).mono_right
      (Set.inter_subset_right.trans Set.inter_subset_right)
  have hterm : ∀ k : ℕ,
      volume (lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k)) =
        A.indicator lurothPMF (k + 1) * lurothUnitMeasure B := by
    intro k
    by_cases hk : k + 1 ∈ A
    · have hinter :
          lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k) =
            lurothMap ⁻¹' B ∩ lurothBranchInterval k := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h ↦ h.2,
          fun h ↦ ⟨(lurothDigit_eq_of_mem_lurothBranchInterval h.2).symm ▸ hk, h⟩⟩
      rw [hinter, preimage_lurothBranchMap_inter_Ioc, volume_preimage_lurothBranchMap,
        Set.indicator_of_mem hk, lurothUnitMeasure_def, Measure.restrict_apply hB]
    · have hempty :
          lurothDigit ⁻¹' A ∩ (lurothMap ⁻¹' B ∩ lurothBranchInterval k) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxA, -, hxJ⟩
        exact hk ((lurothDigit_eq_of_mem_lurothBranchInterval hxJ) ▸ hxA)
      rw [hempty, measure_empty, Set.indicator_of_notMem hk, zero_mul]
  have hmeas_lhs : MeasurableSet (lurothDigit ⁻¹' A ∩ lurothMap ⁻¹' B) :=
    (measurable_lurothDigit .of_discrete).inter (measurable_lurothMap hB)
  have h0 : A.indicator lurothPMF 0 = 0 := by by_cases hA : (0 : ℕ) ∈ A <;> simp [hA]
  conv_lhs =>
    rw [lurothUnitMeasure_def, Measure.restrict_apply hmeas_lhs, hset,
      measure_iUnion hdisj hmeas_branch]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, lurothMeasure_def, lurothPMF.toMeasure_apply .of_discrete,
    tsum_eq_tsum_succ_of_zero _ h0]

/-- The Lüroth map preserves `lurothUnitMeasure`. -/
theorem measurePreserving_lurothMap :
    MeasurePreserving lurothMap lurothUnitMeasure lurothUnitMeasure := by
  refine ⟨measurable_lurothMap, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_lurothMap hB]
  simpa using lurothUnitMeasure_inter_preimage_lurothMap Set.univ hB

/-- Pushforward of `lurothUnitMeasure` under `lurothDigit` is `lurothMeasure`. -/
theorem map_lurothDigit_lurothUnitMeasure :
    Measure.map lurothDigit lurothUnitMeasure = lurothMeasure := by
  ext A _
  rw [Measure.map_apply measurable_lurothDigit .of_discrete]
  simpa using lurothUnitMeasure_inter_preimage_lurothMap A MeasurableSet.univ

/-- The Lüroth digit sequence $X_k(x) = N(L^k(x))$ for $k \in \mathbb{N}$ on `ℝ`. -/
def lurothDigitSeq (k : ℕ) (x : ℝ) : ℕ := lurothDigit (lurothMap^[k] x)

/-- Definitional unfolding of `lurothDigitSeq`. -/
theorem lurothDigitSeq_def (k : ℕ) :
    lurothDigitSeq k = fun x : ℝ ↦ lurothDigit (lurothMap^[k] x) := by rfl

/-- Evaluation of `lurothDigitSeq`. -/
@[simp, grind =]
theorem lurothDigitSeq_apply (k : ℕ) (x : ℝ) :
    lurothDigitSeq k x = lurothDigit (lurothMap^[k] x) := by rfl

/-- Each coordinate `lurothDigitSeq k` is measurable. -/
theorem measurable_lurothDigitSeq (k : ℕ) : Measurable (lurothDigitSeq k) :=
  measurable_lurothDigit.comp (measurable_lurothMap.iterate k)

/-- For `x ∈ (0, 1]`, every digit `lurothDigitSeq k x` satisfies `1 ≤ lurothDigitSeq k x`. -/
theorem one_le_lurothDigitSeq (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ lurothDigitSeq k x :=
  one_le_lurothDigit (lurothMap_iterate_mem_Ioc k hx)

private lemma map_lurothDigitSeq_lurothUnitMeasure (k : ℕ) :
    Measure.map (lurothDigitSeq k) lurothUnitMeasure = lurothMeasure := by
  have hcomp : lurothDigitSeq k = lurothDigit ∘ lurothMap^[k] := by rfl
  rw [hcomp, ← Measure.map_map measurable_lurothDigit (measurable_lurothMap.iterate k),
    (measurePreserving_lurothMap.iterate k).map_eq, map_lurothDigit_lurothUnitMeasure]

private lemma lurothUnitMeasure_iInter_lt_lurothDigitSeq :
    ∀ (n : ℕ) (sets : ℕ → Set ℕ),
      lurothUnitMeasure (⋂ i < n, lurothDigitSeq i ⁻¹' sets i) =
        ∏ i ∈ Finset.range n, lurothMeasure (sets i)
  | 0, _ => by simp
  | n + 1, sets => by
    have hsplit : (⋂ i < n + 1, lurothDigitSeq i ⁻¹' sets i) =
        lurothDigit ⁻¹' sets 0 ∩
          lurothMap ⁻¹' (⋂ i < n, lurothDigitSeq i ⁻¹' sets (i + 1)) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, lurothDigitSeq_apply]
      constructor
      · intro hx
        refine ⟨by simpa using hx 0 (Nat.succ_pos n), fun i hi ↦ ?_⟩
        rw [← Function.iterate_succ_apply lurothMap i x]
        exact hx (i + 1) (Nat.succ_lt_succ hi)
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => rw [Function.iterate_succ_apply]; exact hrest i (Nat.lt_of_succ_lt_succ hi)
    have hmeas_tail : MeasurableSet (⋂ i < n, lurothDigitSeq i ⁻¹' sets (i + 1)) :=
      MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
        (measurable_lurothDigitSeq i) .of_discrete
    rw [hsplit, lurothUnitMeasure_inter_preimage_lurothMap (sets 0) hmeas_tail,
      lurothUnitMeasure_iInter_lt_lurothDigitSeq n (fun i ↦ sets (i + 1)),
      Finset.prod_range_succ']
    ring

/-- The Lüroth digit sequence `lurothDigitSeq` on `(ℝ, lurothUnitMeasure)` is an i.i.d. sequence
with common marginal law `lurothMeasure`. -/
theorem isIIDSample_lurothDigitSeq :
    ProbabilityTheory.IsIIDSample lurothDigitSeq lurothMeasure lurothUnitMeasure := by
  rw [ProbabilityTheory.isIIDSample_iff]
  refine ⟨?_, measurable_lurothDigitSeq, map_lurothDigitSeq_lurothUnitMeasure⟩
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let n : ℕ := S.sup id + 1
  let sets' : ℕ → Set ℕ := fun i ↦ if i ∈ S then sets i else Set.univ
  have hinter_eq :
      (⋂ i ∈ S, lurothDigitSeq i ⁻¹' sets i) = ⋂ i < n, lurothDigitSeq i ⁻¹' sets' i := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, sets']
    refine ⟨fun hx i _ ↦ ?_, fun hx i hiS ↦ ?_⟩
    · split_ifs with hiS
      · exact hx i hiS
      · trivial
    · have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiS)
      simpa [hiS] using hx i hin
  have hprod_eq :
      ∏ i ∈ S, lurothUnitMeasure (lurothDigitSeq i ⁻¹' sets i) =
        ∏ i ∈ Finset.range n, lurothMeasure (sets' i) := by
    have hmap : ∀ i : ℕ,
        lurothUnitMeasure (lurothDigitSeq i ⁻¹' sets i) = lurothMeasure (sets i) := fun i ↦ by
      rw [← Measure.map_apply (measurable_lurothDigitSeq i) .of_discrete,
        map_lurothDigitSeq_lurothUnitMeasure]
    simp_rw [hmap]
    have hsub : S ⊆ Finset.range n := fun i hiS ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiS))
    rw [← Finset.prod_subset hsub]
    · exact Finset.prod_congr rfl fun i hiS ↦ by simp [sets', hiS]
    · intro i _ hiS; simp [sets', hiS, measure_univ]
  rw [hinter_eq, hprod_eq, lurothUnitMeasure_iInter_lt_lurothDigitSeq]

end LurothDynamics

/-! ### 3. Sample Sum, Sample Maximum, and Infinite-Mean Strong Law -/

section SampleSumMaxAndSLLN

/-- Sample sum $S_k = \sum_{i=0}^{k-1} X_i$ as a real number. -/
def sampleSum {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, (X i ω : ℝ)

/-- Definitional unfolding of `sampleSum`. -/
theorem sampleSum_def {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) :
    sampleSum X k = fun ω : Ω ↦ ∑ i ∈ Finset.range k, (X i ω : ℝ) := by rfl

/-- Evaluation of `sampleSum`. -/
@[simp, grind =]
theorem sampleSum_apply {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    sampleSum X k ω = ∑ i ∈ Finset.range k, (X i ω : ℝ) := by rfl

/-- Empty sample sum equals `0`. -/
theorem sampleSum_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) : sampleSum X 0 ω = 0 := by simp

/-- Inductive step `sampleSum X (k + 1) ω = sampleSum X k ω + X k ω`. -/
theorem sampleSum_succ {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    sampleSum X (k + 1) ω = sampleSum X k ω + (X k ω : ℝ) := by simp [Finset.sum_range_succ]

/-- Measurability of `sampleSum X k` when each `X i` is measurable. -/
theorem measurable_sampleSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ}
    (hX : ∀ i : ℕ, Measurable (X i)) (k : ℕ) : Measurable (sampleSum X k) := by
  rw [sampleSum_def]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_from_top.comp (hX i)

/-- Sample maximum $M_k = \max_{i < k} X_i$ on `ℕ` (taking value `0` for `k = 0`). -/
def sampleMax {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  (Finset.range k).sup (fun i ↦ X i ω)

/-- Definitional unfolding of `sampleMax`. -/
theorem sampleMax_def {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) :
    sampleMax X k = fun ω : Ω ↦ (Finset.range k).sup (fun i ↦ X i ω) := by rfl

/-- Evaluation of `sampleMax`. -/
@[simp, grind =]
theorem sampleMax_apply {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    sampleMax X k ω = (Finset.range k).sup (fun i ↦ X i ω) := by rfl

/-- Empty sample maximum equals `0`. -/
theorem sampleMax_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) : sampleMax X 0 ω = 0 := by simp

/-- Inductive step `sampleMax X (k + 1) ω = max (sampleMax X k ω) (X k ω)`. -/
theorem sampleMax_succ {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    sampleMax X (k + 1) ω = max (sampleMax X k ω) (X k ω) := by
  simp only [sampleMax_apply, Finset.range_add_one, Finset.sup_insert, max_comm]

/-- Measurability of `sampleMax X k` when each `X i` is measurable. -/
theorem measurable_sampleMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ}
    (hX : ∀ i : ℕ, Measurable (X i)) (k : ℕ) : Measurable (sampleMax X k) := by
  induction k with
  | zero =>
    simpa only [sampleMax_def, Finset.range_zero, Finset.sup_empty] using measurable_const
  | succ k ih =>
    have heq : sampleMax X (k + 1) = fun ω ↦ max (sampleMax X k ω) (X k ω) := by
      ext ω; exact sampleMax_succ X k ω
    rw [heq]; exact ih.max (hX k)

/-- Characterization `sampleMax X k ω ≤ m ↔ ∀ i < k, X i ω ≤ m`. -/
theorem sampleMax_le_iff {Ω : Type*} (X : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) (m : ℕ) :
    sampleMax X k ω ≤ m ↔ ∀ i < k, X i ω ≤ m := by
  simp [sampleMax_apply, Finset.sup_le_iff]

/-- Strict characterization `sampleMax X k ω < m ↔ ∀ i < k, X i ω < m` for `1 ≤ k`. -/
theorem sampleMax_lt_iff {Ω : Type*} (X : ℕ → Ω → ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) (m : ℕ) :
    sampleMax X k ω < m ↔ ∀ i < k, X i ω < m := by
  rcases m with _ | m
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd (h 0 hk) (by omega)⟩
  · simp_rw [Nat.lt_succ_iff]; exact sampleMax_le_iff X k ω m

private lemma sum_Ico_one_div_succ_eq (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((n : ℝ) + 1) =
      (∑ i ∈ Finset.range (M + 1), (1 : ℝ) / ((i : ℝ) + 1)) - 1 := by
  have h := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)
    (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1))
  rw [Finset.range_eq_Ico]; linarith [show (1 : ℝ) / ((0 : ℝ) + 1) = 1 by norm_num]

private lemma tendsto_sum_Ico_one_div_succ :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((n : ℝ) + 1)) atTop atTop := by
  simp_rw [sum_Ico_one_div_succ_eq]
  exact ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
    (tendsto_add_atTop_nat 1)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr
      (fun M ↦ (sub_eq_add_neg _ 1).symm)

/-- The Lüroth distribution has infinite expectation: `∫⁻ n, (n : ℝ≥0∞) ∂lurothMeasure = ⊤`. -/
theorem lintegral_natCast_lurothMeasure :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂lurothMeasure = ⊤ := by
  rw [eq_top_iff]
  refine le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top tendsto_const_nhds fun K ↦ ?_
  obtain ⟨N, hN⟩ := (tendsto_sum_Ico_one_div_succ.eventually_ge_atTop (K : ℝ)).exists
  have hfin : ∀ n ∈ Finset.Ico 1 (N + 1),
      (n : ℝ≥0∞) * lurothMeasure {n} = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    rw [lurothMeasure_def, lurothPMF.toMeasure_apply_singleton n (measurableSet_singleton n),
      lurothPMF_apply_of_pos hn1]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hn_top), ← mul_assoc,
      ENNReal.mul_inv_cancel hn0 hn_top, one_mul, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  calc (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_le_ofReal hN
    _ = ∑ n ∈ Finset.Ico 1 (N + 1), (n : ℝ≥0∞) * lurothMeasure {n} := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity, Finset.sum_congr rfl hfin]
    _ = ∫⁻ x in (Finset.Ico 1 (N + 1) : Set ℕ), (x : ℝ≥0∞) ∂lurothMeasure :=
      (lintegral_finset (Finset.Ico 1 (N + 1)) (fun n : ℕ ↦ (n : ℝ≥0∞))).symm
    _ ≤ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂lurothMeasure := setLIntegral_le_lintegral _ _

/-- The identity `n ↦ (n : ℝ)` is not `lurothMeasure`-integrable. -/
theorem not_integrable_natCast_lurothMeasure :
    ¬ Integrable (fun n : ℕ ↦ (n : ℝ)) lurothMeasure := by
  intro hint
  have hfin : (∫⁻ n : ℕ, ‖(n : ℝ)‖ₑ ∂lurothMeasure) < ⊤ := hint.hasFiniteIntegral
  simp only [Real.eNorm_natCast, lintegral_natCast_lurothMeasure] at hfin
  exact lt_irrefl ⊤ hfin

/-- Infinite-mean strong law of large numbers for any i.i.d. sequence with law `lurothMeasure`:
almost surely `sampleSum X k ω / k → +∞`. -/
theorem ae_tendsto_sampleSum_div_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ sampleSum X k ω / (k : ℝ)) atTop atTop := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure_left
  let trunc : ℕ → ℕ → ℝ := fun M n ↦ ((min n M : ℕ) : ℝ)
  let c : ℕ → ℝ := fun M ↦ ∫ n : ℕ, trunc M n ∂lurothMeasure
  have htrunc_meas : ∀ M : ℕ, Measurable (trunc M) := fun _ ↦ .of_discrete
  have htrunc_nonneg : ∀ M n : ℕ, 0 ≤ trunc M n := fun _ _ ↦ Nat.cast_nonneg _
  have htrunc_int : ∀ M : ℕ, Integrable (trunc M) lurothMeasure := fun M ↦
    Integrable.of_bound (htrunc_meas M).aestronglyMeasurable (M : ℝ)
      (Eventually.of_forall fun n ↦ by
        dsimp only [trunc]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (min_le_right n M))
  have hlaw : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, trunc M (X i ω)) / (k : ℝ))
        atTop (𝓝 (c M)) := by
    intro M
    let Y : ℕ → Ω → ℝ := fun i ω ↦ trunc M (X i ω)
    have hY_int : Integrable (Y 0) μ :=
      Integrable.of_bound ((htrunc_meas M).comp (hX.measurable 0)).aestronglyMeasurable (M : ℝ)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Y, trunc]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (min_le_right _ M))
    have hY_indep : Pairwise ((· ⟂ᵢ[μ] ·) on Y) := fun _ _ hij ↦
      (hX.iIndepFun.indepFun hij).comp (htrunc_meas M) (htrunc_meas M)
    have hY_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
      (hX.identDistrib i 0).comp (htrunc_meas M)
    have hμ_int : μ[Y 0] = c M := by
      change ∫ ω, trunc M (X 0 ω) ∂μ = ∫ n : ℕ, trunc M n ∂lurothMeasure
      rw [← hX.map_eq 0, integral_map (hX.measurable 0).aemeasurable
        (htrunc_meas M).aestronglyMeasurable]
    simpa only [Y, hμ_int] using ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident
  have hc_tend : Tendsto c atTop atTop := by
    have hbound : ∀ M : ℕ, ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((n : ℝ) + 1) ≤ c M := by
      intro M
      have hset : (Finset.Ico 1 (M + 1) : Set ℕ) = ⋃ n ∈ Finset.Ico 1 (M + 1), ({n} : Set ℕ) := by
        ext x; simp
      have hmono := integral_mono
        ((htrunc_int M).indicator (Finset.measurableSet (Finset.Ico 1 (M + 1))))
        (htrunc_int M) fun n ↦ by
          rw [Set.indicator_apply]; split_ifs
          · exact le_rfl
          · exact htrunc_nonneg M n
      have hsum_ind :
          ∫ n : ℕ, (Finset.Ico 1 (M + 1) : Set ℕ).indicator (trunc M) n ∂lurothMeasure =
            ∑ n ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((n : ℝ) + 1) := by
        rw [integral_indicator (Finset.measurableSet _), hset,
          integral_biUnion_finset (Finset.Ico 1 (M + 1)) (s := fun n ↦ ({n} : Set ℕ))
            (fun _ _ ↦ measurableSet_singleton _) (fun a _ b _ hab ↦ by simp [hab])
            (fun _ _ ↦ (htrunc_int M).integrableOn)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [integral_singleton]
        simp only [trunc, min_eq_left hnM, smul_eq_mul, lurothMeasure_real_singleton hn1]
        field_simp
      exact hsum_ind ▸ hmono
    exact tendsto_atTop_mono hbound tendsto_sum_Ico_one_div_succ
  filter_upwards [ae_all_iff.mpr hlaw] with ω hω
  rw [tendsto_atTop_atTop]
  intro R
  obtain ⟨M, hM⟩ := (hc_tend.eventually_ge_atTop (R + 1)).exists
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((hω M).eventually (Ioi_mem_nhds (by linarith : R < c M)))
  refine ⟨K, fun k hk ↦ (hK k hk).le.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  rw [sampleSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (min_le_left _ M)

/-- Almost-sure divergence `sampleSum lurothDigitSeq k x / k → +∞` under `lurothUnitMeasure`. -/
theorem ae_tendsto_lurothDigitSeq_sampleSum_div_atTop :
    ∀ᵐ x ∂lurothUnitMeasure,
      Tendsto (fun k : ℕ ↦ sampleSum lurothDigitSeq k x / (k : ℝ)) atTop atTop :=
  ae_tendsto_sampleSum_div_atTop isIIDSample_lurothDigitSeq

end SampleSumMaxAndSLLN

end Papers.arxiv_2110_01132
