module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.SupercriticalRegime

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Matching Lower Bound and Two-Sided Big-Theta Supercritical Rates

Sharp lower-bound companion to `SupercriticalRegime` (`Section 3.1`, lines 533–570 of
`arXiv:2102.03040v1`), establishing that the polynomial decay rate in `Theorem 3.1`
(`\label{without_drones}`) is exact up to constant factors (`=Θ[atTop]`):

1. **Coarse-crossing avoidance set on `[0, 1]`**: excising radius-`R_n` balls around all dyadic
   intersections of levels `V < V_n - 3` leaves a measurable subset of `[0, 1]` of measure at
   least `1 / 2` on which `streetIsolationProb` is uniformly bounded below.
2. **Uniform harmonic-sum lower comparison**: explicit constant `C > 0` such that
   `(1 / 2) * harmonicIsolationSum p p' (C * n ^ (θ - d_r / 4)) ≤`
   `expectedIsolationProb n p (n ^ θ) p'` for all `n ≥ 17` and all `θ : ℝ` (including downstream
   `Section 3.2`).
3. **Two-sided `=Θ[atTop]` supercritical rates**: `expectedIsolationProb_isTheta`,
   `expectedIsolatedNodes_isTheta`, and `campbell_expectedIsolatedNodes_isTheta`.

## Main declarations

- `Papers.«arxiv-2102.03040».exists_const_harmonicIsolationSum_le_expectedIsolationProb`.
- `Papers.«arxiv-2102.03040».expectedIsolationProb_isTheta`,
  `Papers.«arxiv-2102.03040».expectedIsolatedNodes_isTheta`,
  `Papers.«arxiv-2102.03040».campbell_expectedIsolatedNodes_isTheta`.

## Source correspondence

- `Section 3.1` (`lines 533–570`, `Theorem 3.1` `\label{without_drones}`, `\label{theorelay}`,
  Eq. `\label{tight}`): `exists_const_harmonicIsolationSum_le_expectedIsolationProb`,
  `expectedIsolationProb_isTheta`, `expectedIsolatedNodes_isTheta`,
  `campbell_expectedIsolatedNodes_isTheta`.

## Formalization notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

section MatchingLowerBound

private lemma expectedIsolationProb_nonneg_aux (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ρ p' : ℝ) :
    0 ≤ expectedIsolationProb n p ρ p' := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  rw [expectedIsolationProb_def]
  refine tsum_nonneg fun H ↦ mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦
    (streetIsolationProb_pos ρ p' H x (radioRange n)).le

private lemma three_le_dyadicThreshold {n : ℕ} (hn : 17 ≤ n) :
    3 ≤ dyadicThreshold n := by
  by_contra hlt
  have hle : dyadicThreshold n ≤ 2 := by omega
  have hpow : (2 ^ dyadicThreshold n : ℝ) ≤ 4 := by
    have hnat : 2 ^ dyadicThreshold n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    exact_mod_cast hnat
  have hsqrt_le : Real.sqrt n ≤ 4 := (sqrt_le_two_pow_dyadicThreshold n).trans hpow
  have hsqrt_gt : (4 : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]
    have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

private lemma sum_two_pow_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma volume_diff_biUnion_Ioo_ge {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    1 - (S.card : ℝ) * (2 * R) ≤
      ((volume : Measure ℝ) (Icc (0 : ℝ) 1 \ ⋃ i ∈ S, Ioo (c i - R) (c i + R))).toReal := by
  let U : Set ℝ := ⋃ i ∈ S, Ioo (c i - R) (c i + R)
  have hvol_U : volume U ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * R)) := by
    calc volume U
        ≤ ∑ i ∈ S, volume (Ioo (c i - R) (c i + R)) := measure_biUnion_finset_le S _
      _ = ∑ _i ∈ S, ENNReal.ofReal (2 * R) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.volume_Ioo]
          congr 1
          ring
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) * (2 * R)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol_Icc : (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Icc]
  have hfinU : volume U ≠ ∞ := (hvol_U.trans_lt ENNReal.ofReal_lt_top).ne
  have hfinDiff : (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (by rw [hvol_Icc]; exact ENNReal.one_lt_top)).ne
  have hU_le : (volume U).toReal ≤ (S.card : ℝ) * (2 * R) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_U
  have h2 : ((volume : Measure ℝ) (Icc (0 : ℝ) 1)).toReal - (volume U).toReal ≤
      ((volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U)).toReal := by
    rcases le_total (volume U) ((volume : Measure ℝ) (Icc (0 : ℝ) 1)) with hle | hge
    · rw [← ENNReal.toReal_sub_of_le hle (by rw [hvol_Icc]; exact ENNReal.one_lt_top.ne)]
      exact ENNReal.toReal_mono hfinDiff le_measure_sdiff
    · have hle_real : ((volume : Measure ℝ) (Icc (0 : ℝ) 1)).toReal ≤ (volume U).toReal :=
        ENNReal.toReal_mono hfinU hge
      linarith [ENNReal.toReal_nonneg (a := (volume : Measure ℝ) (Icc (0 : ℝ) 1 \ U))]
  rw [hvol_Icc, ENNReal.toReal_one] at h2
  linarith

private lemma streetIsolationProb_lower_on_good_set {n : ℕ} (hn : 1 ≤ n)
    {ρ p' : ℝ} (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' < 1)
    {V₀ : ℕ} (hV₀ : V₀ ≤ dyadicThreshold n) (H : ℕ) {x : ℝ}
    (hx_good : ∀ i < V₀, ∀ k : Fin (2 ^ i), ¬ (|dyadicCoord i k - x| < radioRange n)) :
    Real.exp (-ρ * p' *
        (4 + 2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * p' *
          (2 / (1 - p')) ^ (dyadicThreshold n - V₀)) *
        ((1 - p') / 2) ^ (dyadicThreshold n + H)) ≤
      streetIsolationProb ρ p' H x (radioRange n) := by
  rw [streetIsolationProb_apply, Real.exp_le_exp]
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  have hsum_full := summable_coveredIntersectionsCount_mul_intersectionMean
    hρ hp'0 hp'1.le H x (radioRange n)
  let r : ℝ := (1 - p') / 2
  have hV_zero : ∀ V < V₀, coveredIntersectionsCount V x (radioRange n) = 0 := by
    intro V hV
    rw [coveredIntersectionsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    exact hx_good V hV k
  let f₁ : ℕ → ℝ := fun V ↦
    if V ∈ Finset.Ico V₀ (dyadicThreshold n) then 2 * intersectionMean ρ p' H V else 0
  let f₂ : ℕ → ℝ := fun V ↦
    4 * ((if dyadicThreshold n ≤ V then (2 ^ (V - dyadicThreshold n) : ℝ) else 0) *
      intersectionMean ρ p' H V)
  have hle_term : ∀ V : ℕ,
      (coveredIntersectionsCount V x (radioRange n) : ℝ) * intersectionMean ρ p' H V ≤
        f₁ V + f₂ V := by
    intro V
    dsimp only [f₁, f₂]
    by_cases h1 : V < V₀
    · have hnmem : V ∉ Finset.Ico V₀ (dyadicThreshold n) := by simp [Finset.mem_Ico, not_le.mpr h1]
      have hnle : ¬ dyadicThreshold n ≤ V := not_le.mpr (lt_of_lt_of_le h1 hV₀)
      simp only [hnmem, hnle, ↓reduceIte, zero_mul, mul_zero, add_zero]
      rw [hV_zero V h1, Nat.cast_zero, zero_mul]
    · by_cases h2 : V < dyadicThreshold n
      · have hmem : V ∈ Finset.Ico V₀ (dyadicThreshold n) :=
          Finset.mem_Ico.mpr ⟨not_lt.mp h1, h2⟩
        have hnle : ¬ dyadicThreshold n ≤ V := not_le.mpr h2
        simp only [hmem, hnle, ↓reduceIte, zero_mul, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast coveredIntersectionsCount_le_two_of_lt hn h2 x)
          (intersectionMean_nonneg hρ hp'1.le H V)
      · have hnmem : V ∉ Finset.Ico V₀ (dyadicThreshold n) := by simp [Finset.mem_Ico, h2]
        have hge : dyadicThreshold n ≤ V := not_lt.mp h2
        simp only [hnmem, hge, ↓reduceIte, zero_add]
        have hhigh : (coveredIntersectionsCount V x (radioRange n) : ℝ) ≤
            4 * (2 ^ (V - dyadicThreshold n) : ℝ) := by
          have hle2 := coveredIntersectionsCount_le_two_pow_add_two hn hge x
          have hcast : ((2 ^ (V - dyadicThreshold n + 2) : ℕ) : ℝ) =
              4 * (2 ^ (V - dyadicThreshold n) : ℝ) := by
            push_cast
            rw [pow_add]
            ring
          exact (Nat.cast_le.mpr hle2).trans_eq hcast
        calc (coveredIntersectionsCount V x (radioRange n) : ℝ) * intersectionMean ρ p' H V
            ≤ (4 * (2 ^ (V - dyadicThreshold n) : ℝ)) * intersectionMean ρ p' H V :=
              mul_le_mul_of_nonneg_right hhigh (intersectionMean_nonneg hρ hp'1.le H V)
          _ = 4 * ((2 ^ (V - dyadicThreshold n) : ℝ) * intersectionMean ρ p' H V) := by ring
  have hf₁_sum : Summable f₁ :=
    summable_of_ne_finset_zero (s := Finset.Ico V₀ (dyadicThreshold n)) fun V hV ↦ by
      simp only [f₁, hV, ↓reduceIte]
  have hf₂_sum : Summable f₂ := by
    refine Summable.mul_left 4 ?_
    refine Summable.of_nonneg_of_le
      (fun V ↦ mul_nonneg (by split_ifs <;> positivity) (intersectionMean_nonneg hρ hp'1.le H V))
      (fun V ↦ ?_)
      (summable_coveredIntersectionsCount_mul_intersectionMean hρ hp'0 hp'1.le H 0 (radioRange n))
    refine mul_le_mul_of_nonneg_right ?_ (intersectionMean_nonneg hρ hp'1.le H V)
    split_ifs with hV
    · exact_mod_cast two_pow_sub_le_coveredIntersectionsCount hn hV ⟨le_rfl, zero_le_one⟩
    · exact Nat.cast_nonneg _
  have htsum_le :
      (∑' V : ℕ, (coveredIntersectionsCount V x (radioRange n) : ℝ) * intersectionMean ρ p' H V) ≤
        (∑' V : ℕ, f₁ V) + ∑' V : ℕ, f₂ V :=
    (hsum_full.tsum_le_tsum hle_term (hf₁_sum.add hf₂_sum)).trans_eq (hf₁_sum.tsum_add hf₂_sum)
  have hf₂_val : ∑' V : ℕ, f₂ V = 4 * (ρ * p' * r ^ (dyadicThreshold n + H)) := by
    dsimp only [f₂, r]
    rw [tsum_mul_left, tsum_two_pow_sub_mul_intersectionMean n ρ hp'0 hp'1 H]
  have hf₁_le : ∑' V : ℕ, f₁ V ≤
      2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * ρ * (p') ^ 2 *
        (2 / (1 - p')) ^ (dyadicThreshold n - V₀) * r ^ (dyadicThreshold n + H) := by
    rw [tsum_eq_sum (s := Finset.Ico V₀ (dyadicThreshold n)) fun V hV ↦ by
      simp only [f₁, hV, ↓reduceIte]]
    have hterm_f₁ : ∀ V ∈ Finset.Ico V₀ (dyadicThreshold n),
        f₁ V ≤ 2 * ρ * (p') ^ 2 * (2 / (1 - p')) ^ (dyadicThreshold n - V₀) *
          r ^ (dyadicThreshold n + H) := by
      intro V hV
      have hV_mem := Finset.mem_Ico.mp hV
      simp only [f₁, hV, ↓reduceIte, intersectionMean_apply, intersectionProb_apply]
      have hr_cancel : r * (2 / (1 - p')) = 1 := by
        dsimp only [r]
        field_simp
      have hpow_HV : r ^ (H + V) =
          r ^ (dyadicThreshold n + H) * (2 / (1 - p')) ^ (dyadicThreshold n - V) := by
        have hidx : dyadicThreshold n + H = (H + V) + (dyadicThreshold n - V) := by omega
        rw [hidx, pow_add r (H + V) (dyadicThreshold n - V), mul_assoc, ← mul_pow,
          hr_cancel, one_pow, mul_one]
      have hmono : (2 / (1 - p') : ℝ) ^ (dyadicThreshold n - V) ≤
          (2 / (1 - p') : ℝ) ^ (dyadicThreshold n - V₀) :=
        pow_le_pow_right₀ (by rw [one_le_div hq']; linarith) (Nat.sub_le_sub_left hV_mem.1 _)
      change 2 * (ρ * ((p') ^ 2 * r ^ (H + V))) ≤ _
      rw [hpow_HV]
      calc 2 * (ρ * ((p') ^ 2 *
              (r ^ (dyadicThreshold n + H) * (2 / (1 - p')) ^ (dyadicThreshold n - V))))
          = (2 * ρ * (p') ^ 2 * r ^ (dyadicThreshold n + H)) *
              (2 / (1 - p')) ^ (dyadicThreshold n - V) := by ring
        _ ≤ (2 * ρ * (p') ^ 2 * r ^ (dyadicThreshold n + H)) *
              (2 / (1 - p')) ^ (dyadicThreshold n - V₀) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 * ρ * (p') ^ 2 * (2 / (1 - p')) ^ (dyadicThreshold n - V₀) *
              r ^ (dyadicThreshold n + H) := by ring
    calc ∑ V ∈ Finset.Ico V₀ (dyadicThreshold n), f₁ V
        ≤ ∑ _V ∈ Finset.Ico V₀ (dyadicThreshold n),
            (2 * ρ * (p') ^ 2 * (2 / (1 - p')) ^ (dyadicThreshold n - V₀) *
              r ^ (dyadicThreshold n + H)) := Finset.sum_le_sum hterm_f₁
      _ = 2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * ρ * (p') ^ 2 *
            (2 / (1 - p')) ^ (dyadicThreshold n - V₀) * r ^ (dyadicThreshold n + H) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          ring
  have hsum_bound :
      (∑' V : ℕ, (coveredIntersectionsCount V x (radioRange n) : ℝ) * intersectionMean ρ p' H V) ≤
        ρ * p' *
          (4 + 2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * p' *
            (2 / (1 - p')) ^ (dyadicThreshold n - V₀)) *
          r ^ (dyadicThreshold n + H) := by
    have hcomb :
        2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * ρ * (p') ^ 2 *
          (2 / (1 - p')) ^ (dyadicThreshold n - V₀) * r ^ (dyadicThreshold n + H) +
          4 * (ρ * p' * r ^ (dyadicThreshold n + H)) =
        ρ * p' *
          (4 + 2 * ((dyadicThreshold n - V₀ : ℕ) : ℝ) * p' *
            (2 / (1 - p')) ^ (dyadicThreshold n - V₀)) *
          r ^ (dyadicThreshold n + H) := by ring
    linarith
  dsimp only [r] at hsum_bound
  linarith

/-- Uniform lower comparison of `expectedIsolationProb n p (n ^ θ) p'` against
`(1 / 2) * harmonicIsolationSum p p' (C * n ^ (θ - gnbFractalDim p' / 4))` for all `n ≥ 17` and
all `θ : ℝ`, when `0 ≤ p < 1` and `0 < p' < 1`. -/
theorem exists_const_harmonicIsolationSum_le_expectedIsolationProb {p p' : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 17 ≤ n → ∀ θ : ℝ,
      (1 / 2 : ℝ) * harmonicIsolationSum p p' (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ≤
        expectedIsolationProb n p ((n : ℝ) ^ θ) p' := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq' : 0 < 1 - p' := sub_pos.mpr hp'1
  let C : ℝ := 4 + 6 * p' * (2 / (1 - p')) ^ 3
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun n hn17 θ ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have h3 : 3 ≤ dyadicThreshold n := three_le_dyadicThreshold hn17
  let V₀ : ℕ := dyadicThreshold n - 3
  have hV₀_le : V₀ ≤ dyadicThreshold n := Nat.sub_le _ _
  have hV₀_sub : dyadicThreshold n - V₀ = 3 := by omega
  let S : Finset ((i : ℕ) × Fin (2 ^ i)) := (Finset.range V₀).sigma fun _ ↦ Finset.univ
  let U : Set ℝ := ⋃ q ∈ S,
    Ioo (dyadicCoord q.1 q.2 - radioRange n) (dyadicCoord q.1 q.2 + radioRange n)
  let G : Set ℝ := Icc (0 : ℝ) 1 \ U
  have hGm : MeasurableSet G :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Ioo)
  have hG_sub : G ⊆ Icc (0 : ℝ) 1 := sdiff_subset
  have hG_fin : volume G < ∞ :=
    (measure_mono hG_sub).trans_lt (by simp [Real.volume_Icc])
  have hcard_lt : S.card < 2 ^ V₀ := by
    have hcard_eq : S.card = ∑ i ∈ Finset.range V₀, 2 ^ i := by
      simp [S, Finset.card_sigma]
    rw [hcard_eq]
    exact sum_two_pow_lt V₀
  have hwidth_le : (S.card : ℝ) * (2 * radioRange n) ≤ 1 / 2 := by
    have hcard_le : (S.card : ℝ) ≤ (2 ^ V₀ : ℝ) := by exact_mod_cast hcard_lt.le
    have hpow_lt : (2 ^ (V₀ + 2) : ℝ) < Real.sqrt n :=
      two_pow_lt_sqrt_of_lt_dyadicThreshold (by omega : V₀ + 2 < dyadicThreshold n)
    have h2V₀ : (2 ^ V₀ : ℝ) ≤ Real.sqrt n / 4 := by
      rw [pow_add] at hpow_lt
      norm_num at hpow_lt
      linarith
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    calc (S.card : ℝ) * (2 * radioRange n)
        ≤ (2 ^ V₀ : ℝ) * (2 * radioRange n) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by norm_num) (radioRange_pos hn1).le)
      _ ≤ (Real.sqrt n / 4) * (2 * (1 / Real.sqrt n)) := by
          rw [radioRange_apply]
          exact mul_le_mul_of_nonneg_right h2V₀ (by positivity)
      _ = 1 / 2 := by
          field_simp [hsqrt_pos.ne']
          ring
  have hvol_G : (1 / 2 : ℝ) ≤ (volume G).toReal := by
    have hv := volume_diff_biUnion_Ioo_ge S (fun q ↦ dyadicCoord q.1 q.2) (radioRange_pos hn1)
    dsimp only [U, G] at hv ⊢
    linarith
  have hscale := pow_dyadicThreshold_le_rpow hn1 hp'0.le hp'1
  have hterm_le : ∀ H : ℕ,
      (1 / 2 : ℝ) * (p * (1 - p) ^ H *
        Real.exp (-p' * ((1 - p') / 2) ^ H * (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)))) ≤
      p * (1 - p) ^ H *
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) := by
    intro H
    let L : ℝ := Real.exp (-p' * ((1 - p') / 2) ^ H * (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)))
    have hpt_G : ∀ x ∈ G, L ≤ streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) := by
      intro x hx
      have hx_good : ∀ i < V₀, ∀ k : Fin (2 ^ i), ¬ (|dyadicCoord i k - x| < radioRange n) := by
        intro i hi k hlt
        apply hx.2
        have hmemS : (⟨i, k⟩ : (j : ℕ) × Fin (2 ^ j)) ∈ S :=
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ k⟩
        refine mem_biUnion hmemS ?_
        rw [abs_sub_lt_iff] at hlt
        exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
      have hgood := streetIsolationProb_lower_on_good_set hn1 hρ hp'0.le hp'1 hV₀_le H hx_good
      rw [hV₀_sub] at hgood
      have hC_eq : (4 : ℝ) + 2 * ((3 : ℕ) : ℝ) * p' * (2 / (1 - p')) ^ 3 = C := by
        dsimp only [C]
        norm_num
      rw [hC_eq] at hgood
      refine le_trans ?_ hgood
      dsimp only [L]
      rw [Real.exp_le_exp]
      have hpow_add : ((1 - p') / 2) ^ (dyadicThreshold n + H) =
          ((1 - p') / 2) ^ dyadicThreshold n * ((1 - p') / 2) ^ H := pow_add _ _ _
      have hrpow_split : (n : ℝ) ^ (θ - gnbFractalDim p' / 4) =
          (n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, neg_div]
      have hmul_le : (n : ℝ) ^ θ * p' * C * ((1 - p') / 2) ^ H *
            ((1 - p') / 2) ^ dyadicThreshold n ≤
          (n : ℝ) ^ θ * p' * C * ((1 - p') / 2) ^ H *
            (n : ℝ) ^ (-gnbFractalDim p' / 4) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      have hlhs_eq : (n : ℝ) ^ θ * p' * C * ((1 - p') / 2) ^ (dyadicThreshold n + H) =
          (n : ℝ) ^ θ * p' * C * ((1 - p') / 2) ^ H *
            ((1 - p') / 2) ^ dyadicThreshold n := by
        rw [hpow_add]
        ring
      have hrhs_eq : p' * ((1 - p') / 2) ^ H * (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) =
          (n : ℝ) ^ θ * p' * C * ((1 - p') / 2) ^ H *
            (n : ℝ) ^ (-gnbFractalDim p' / 4) := by
        rw [hrpow_split]
        ring
      linarith
    have hint_Icc := integrableOn_streetIsolationProb hρ hp'0.le hp'1.le H (radioRange n)
    have hint_G : IntegrableOn
        (fun x : ℝ ↦ streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n)) G volume :=
      hint_Icc.mono_set hG_sub
    have hint_L : IntegrableOn (fun _ : ℝ ↦ L) G volume := integrableOn_const hG_fin.ne
    have hmono1 : ∫ _ in G, L ≤
        ∫ x in G, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
      setIntegral_mono_on hint_L hint_G hGm hpt_G
    have hmono2 : ∫ x in G, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) ≤
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
      setIntegral_mono_set hint_Icc
        (ae_of_all _ fun x ↦ (streetIsolationProb_pos _ _ _ _ _).le) hG_sub.eventuallySubset
    have hconst_G : (1 / 2 : ℝ) * L ≤ ∫ _ in G, L := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hvol_G (Real.exp_pos _).le
    have hL_le : (1 / 2 : ℝ) * L ≤
        ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
      hconst_G.trans (hmono1.trans hmono2)
    calc (1 / 2 : ℝ) * (p * (1 - p) ^ H * L)
        = p * (1 - p) ^ H * ((1 / 2 : ℝ) * L) := by ring
      _ ≤ p * (1 - p) ^ H *
            ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
  rw [harmonicIsolationSum_apply, expectedIsolationProb_def, ← tsum_mul_left]
  exact ((summable_harmonicIsolationSum hp0 hp1 hp'0.le hp'1.le (by positivity)).mul_left
    (1 / 2 : ℝ)).tsum_le_tsum hterm_le
    (summable_expectedIsolationProb_term n hp0 hp1 hρ hp'0.le hp'1.le)

/-- Two-sided supercritical Big-Theta asymptotic rate for the expected fraction of isolated mobile
nodes: for `0 < p < 1`, `0 < p' < 1`, and `gnbFractalDim p' / 4 < θ`,
`expectedIsolationProb n p (n ^ θ) p'` is
`=Θ[atTop] (fun n ↦ n ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *`
`(2 * θ - gnbFractalDim p' / 2)))`. -/
theorem expectedIsolationProb_isTheta {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedIsolationProb n p ((n : ℝ) ^ θ) p') =Θ[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) := by
  refine ⟨expectedIsolationProb_isBigO hp0 hp1 hp'0 hp'1 hθ, ?_⟩
  obtain ⟨c₁, _, hc₁_pos, _, hdyadic⟩ :=
    exists_dyadic_bounds_harmonicIsolationSum hp0 hp1 hp'0 hp'1
  obtain ⟨C, hC_pos, hlower⟩ :=
    exists_const_harmonicIsolationSum_le_expectedIsolationProb hp0.le hp1 hp'0 hp'1
  let δ : ℝ := isolationExponent p p'
  have hexp_pos : 0 < θ - gnbFractalDim p' / 4 := sub_pos.mpr hθ
  have htend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) atTop atTop :=
    Tendsto.const_mul_atTop hC_pos
      ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
  let c₀ : ℝ := (1 / 2 : ℝ) * c₁ * C ^ (-δ)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine IsBigO.of_bound c₀⁻¹ (eventually_atTop.mpr ⟨max N₁ 17, fun n hn ↦ ?_⟩)
  have hn17 : 17 ≤ n := (le_max_right N₁ 17).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hy1 : 1 ≤ C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := hN₁ n ((le_max_left N₁ 17).trans hn)
  have hge1 : c₁ * (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) ≤
      harmonicIsolationSum p p' (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) :=
    (hdyadic _ hy1).1
  have hrpow_eq : (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) =
      C ^ (-δ) * (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
        (2 * θ - gnbFractalDim p' / 2)) := by
    rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2
    have hid := isolationExponent_mul_sub_eq hp1 hp'0.le hp'1 θ
    dsimp only [δ]
    linarith
  have hge_full : c₀ * (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
        (2 * θ - gnbFractalDim p' / 2)) ≤
      expectedIsolationProb n p ((n : ℝ) ^ θ) p' := by
    calc c₀ * (n : ℝ) ^ (-((mobileFractalDim p - 2) / gnbFractalDim p') *
            (2 * θ - gnbFractalDim p' / 2))
        = (1 / 2 : ℝ) * (c₁ * (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ)) := by
          rw [hrpow_eq]
          dsimp only [c₀]
          ring
      _ ≤ (1 / 2 : ℝ) * harmonicIsolationSum p p' (C * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) :=
          mul_le_mul_of_nonneg_left hge1 (by norm_num)
      _ ≤ expectedIsolationProb n p ((n : ℝ) ^ θ) p' := hlower n hn17 θ
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (expectedIsolationProb_nonneg_aux n hp0.le hp1 ((n : ℝ) ^ θ) p'),
    inv_mul_eq_div, le_div_iff₀ hc₀_pos, mul_comm]
  exact hge_full

/-- Two-sided supercritical Big-Theta asymptotic rate for the expected total number `n * I_n` of
isolated mobile nodes: for `0 < p < 1`, `0 < p' < 1`, and `gnbFractalDim p' / 4 < θ`,
`expectedIsolatedNodes n p (n ^ θ) p'` is
`=Θ[atTop] (fun n ↦ n ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *`
`(2 * θ - gnbFractalDim p' / 2)))`. -/
theorem expectedIsolatedNodes_isTheta {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') =Θ[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) := by
  refine ⟨expectedIsolatedNodes_isBigO hp0 hp1 hp'0 hp'1 hθ, ?_⟩
  have hprod := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul
    (expectedIsolationProb_isTheta hp0 hp1 hp'0 hp'1 hθ).2
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (Eventually.of_forall fun n ↦ by dsimp only; rw [expectedIsolatedNodes_def])
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hn_pos, Real.rpow_one]
  congr 2
  ring

/-- Two-sided supercritical Big-Theta asymptotic rate formulated directly on the joint Poisson
point process expectation of isolated mobile nodes under `mobilePoissonLaw (n : ℝ) p` and
`gnbPoissonLaw (n ^ θ) p'`. -/
theorem campbell_expectedIsolatedNodes_isTheta {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦
      ∫ ω_m, (∫ ω_r,
        (∫ z, (if gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0
          then (1 : ℝ) else 0) ∂ω_m)
        ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) =Θ[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *
          (2 * θ - gnbFractalDim p' / 2))) := by
  refine ⟨campbell_expectedIsolatedNodes_isBigO hp0 hp1 hp'0 hp'1 hθ, ?_⟩
  exact (expectedIsolatedNodes_isTheta hp0 hp1 hp'0 hp'1 hθ).2.congr' EventuallyEq.rfl
    (Eventually.of_forall fun n ↦
      (campbell_expectedIsolatedNodes n hp0 hp1
        (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le).symm)

end MatchingLowerBound

end Papers.arxiv_2102_03040
