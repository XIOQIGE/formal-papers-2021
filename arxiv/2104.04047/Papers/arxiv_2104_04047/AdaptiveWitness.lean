module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptivePower

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Heterogeneous Section 3 Witness: `polyWeightExample 3 4` (`main.tex:367`)

This module verifies the polynomial vertex-weight profile `polyWeightExample 3 4`
($W^{\mathrm{raw}}_i = ((i + 1) / N)^{1 / (4(3 + 1))} = ((i + 1) / N)^{1 / 16}$) from
Section 3 (`main.tex:367`):

1. **Unscaled profile (`polyWeightExample 3 4`)**:
   - Satisfies `RankOneHeterogeneityCond (m := 3) W_raw n (1 / 2)` for $n_k = (k + 100)^2$,
     $N_k = (k + 100)^4$, so its adaptive null Type I error converges to $0$
     (`rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero`).
   - Note that $W^{\mathrm{raw}}_{\max} = 1$ (`wMax_polyWeightExample`), so $\rho_{k, S} > 1$
     cannot satisfy $\rho_{k, S} p_e \le 1$ at the heaviest hyperedge (where $p_e \approx 1$).
2. **`1 / 2`-scaled heterogeneous profile (`scaledPolyWeight34`)**:
   - Rescaling $W_{k, i} = \frac{1}{2} ((i + 1) / N_k)^{1 / 16}$ preserves the exact degree ratio
     $(W_{\max} / W_{\min})^3 = N_k^{3 / 16}$ while ensuring $W_{\max} = 1 / 2$ and hence
     $p_e \le 1 / 8$, so $\rho_{k, S} = 2$ (with constant separation $c = 1$) gives
     $\rho_{k, S} p_e \le 1 / 4 \le 1$, `RankOneHeterogeneityCond (m := 3) W n (1 / 2)`,
     `sInf (ρ * E₀[A_{D*_S}]) → ∞`, `hCond3`, and full asymptotic power
     `IsAsymptoticallyPowerful` via `thm3_adaptiveScanTest_asymptotically_powerful`.

## Main declarations

- `Papers.arxiv_2104_04047.thm3_polyWeightExample_3_4`: simultaneous verification of the unscaled
  `polyWeightExample 3 4` heterogeneity & Type I properties and full asymptotic power of the
  `1 / 2`-scaled heterogeneous `polyWeightExample 3 4` model at $m = 3$, $k_w = 4$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveWitnessPoly34

/-- `1 / 2`-rescaled polynomial weight profile $W_{k, i} = \frac{1}{2}((i + 1) / N)^{1 / 16}$ at
$m = 3$, $k_w = 4$, preserving `(wMax / wMin)^3 = N^(3 / 16)` while bounding edge probabilities
by $1 / 8$. -/
@[nolint defsWithUnderscore]
noncomputable def scaledPolyWeight34 (N : ℕ) (i : Fin N) : unitInterval :=
  ⟨(1 / 2 : ℝ) * (polyWeightExample 3 4 N i : ℝ),
    ⟨mul_nonneg (by norm_num) (unitInterval.nonneg _),
      by have := unitInterval.le_one (polyWeightExample 3 4 N i); linarith⟩⟩

private lemma coe_scaledPolyWeight34 (N : ℕ) (i : Fin N) :
    (scaledPolyWeight34 N i : ℝ) = (1 / 2 : ℝ) * (polyWeightExample 3 4 N i : ℝ) := rfl

private lemma wMax_scaledPolyWeight34 {N : ℕ} (hN : 0 < N) :
    wMax (scaledPolyWeight34 N) = 1 / 2 := by
  let i_max : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hcast : ((i_max : ℕ) + 1 : ℝ) = (N : ℝ) := by
    dsimp only [i_max]; exact_mod_cast Nat.sub_add_cancel hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply le_antisymm
  · rw [wMax_def]
    refine csSup_le ⟨(scaledPolyWeight34 N i_max : ℝ), Set.mem_range_self i_max⟩ ?_
    rintro _ ⟨i, rfl⟩
    dsimp only; rw [coe_scaledPolyWeight34]
    have h1 := unitInterval.le_one (polyWeightExample 3 4 N i)
    linarith
  · refine (le_wMax _ i_max).trans' ?_
    rw [coe_scaledPolyWeight34, coe_polyWeightExample, hcast, div_self hN_ne, Real.one_rpow,
      mul_one]

private lemma wMin_scaledPolyWeight34 {N : ℕ} (hN : 0 < N) :
    wMin (scaledPolyWeight34 N) = (1 / 2 : ℝ) * (1 / (N : ℝ)) ^ (1 / (16 : ℝ)) := by
  let i_min : Fin N := ⟨0, hN⟩
  apply le_antisymm
  · refine (wMin_le _ i_min).trans_eq ?_
    simp [coe_scaledPolyWeight34, coe_polyWeightExample, i_min]
    norm_num
  · rw [wMin_def]
    refine le_csInf ⟨(scaledPolyWeight34 N i_min : ℝ), Set.mem_range_self i_min⟩ ?_
    rintro _ ⟨i, rfl⟩
    dsimp only; rw [coe_scaledPolyWeight34, coe_polyWeightExample]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpow : (1 / ((4 : ℝ) * ((3 : ℝ) + 1))) = 1 / 16 := by norm_num
    rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by rfl, show ((3 : ℕ) : ℝ) = (3 : ℝ) by rfl, hpow]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos (i : ℕ)) (Nat.cast_nonneg N))
      (by positivity)

private lemma log_two_ge_half_aw : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h; linarith

private lemma log_two_ge_two_thirds_aw : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have hexp_half : Real.exp (2 / 3 : ℝ) ≤ 2 := by
    have h15 : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 15 : ℝ))]
    have hexp15 : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
      have hpos := Real.exp_pos (1 / 15 : ℝ)
      rw [Real.exp_neg] at h15
      have hmul := mul_le_mul_of_nonneg_right h15 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hpow10 : Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := hpow10
      _ ≤ (15 / 14 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexp15 10
      _ ≤ 2 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_half
  rwa [Real.log_exp] at hlog

private lemma choose_3_ge_cube_div_24_aw {x : ℕ} (hx : 10 ≤ x) :
    (x : ℝ) ^ 3 / 24 ≤ (x.choose 3 : ℝ) := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
  have hfact : (3 : ℕ).factorial = 6 := by decide
  rw [hfact] at hdf
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
  have hcast : 6 * (x.choose 3 : ℝ) = ((x : ℝ) - 2) * (((x : ℝ) - 1) * (x : ℝ)) := by
    have h1 : (6 * x.choose 3 : ℕ) = (x - 2) * ((x - 1) * x) := hdf.symm
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 2 ≤ x), Nat.cast_sub (by omega : 1 ≤ x)] at h2
    exact h2
  have hx1 : (x : ℝ) ≤ 2 * ((x : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 2 ≤ x)
    linarith
  have hx2 : (x : ℝ) ≤ 2 * ((x : ℝ) - 2) := by
    have : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 4 ≤ x)
    linarith
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith [mul_le_mul hx1 (mul_le_mul hx2 le_rfl hx0 (by linarith)) (by positivity) (by linarith)]

private lemma choose_3_le_cube_div_6_aw (x : ℕ) : (x.choose 3 : ℝ) ≤ (x : ℝ) ^ 3 / 6 := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
  have hfact : (3 : ℕ).factorial = 6 := by decide
  rw [hfact] at hdf
  have hle : 6 * x.choose 3 ≤ x ^ 3 := by
    rw [hdf.symm]; exact Nat.descFactorial_le_pow x 3
  have hcast : (6 : ℝ) * (x.choose 3 : ℝ) ≤ (x : ℝ) ^ 3 := by exact_mod_cast hle
  linarith

/-- **Verification of the Section 3 heterogeneous profile `polyWeightExample 3 4`
(`main.tex:367`)**: with $m = 3$, $k_w = 4$, $N_k = (k + 100)^4$, $n_k = (k + 100)^2 = \sqrt{N_k}$,
and $\delta_3 = 1 / 2$:
1. The unscaled profile `W_raw k := polyWeightExample 3 4 (N k)` satisfies
   `RankOneHeterogeneityCond (m := 3) W_raw n (1 / 2)` and Type I error control
   $\mathbb{P}_0(\widehat{T}_{n_k} \ge 1 + \epsilon / 3) \to 0$ for every $\epsilon > 0$, while
   `wMax (W_raw k) = 1` (`main.tex:367` uses $W_{\max} = 1$).
2. The `1 / 2`-scaled profile `W k := scaledPolyWeight34 (N k)` preserves the exact heterogeneity
   ratio `(wMax / wMin)^3 = (N k)^(3 / 16)` (`wMax = 1 / 2`), and together with constant signal
   factor `ρ k S = 2` (`c = 1 > 0` so `1 + c ≤ ρ` and `ρ * p_e ≤ 1 / 4 ≤ 1`) satisfies all
   hypotheses of Theorem 3.1 (`thm3_adaptiveScanTest_asymptotically_powerful`), hence is
   asymptotically powerful (`IsAsymptoticallyPowerful`) for every $\epsilon \in (0, 1)$. -/
theorem thm3_polyWeightExample_3_4 :
    let n : ℕ → ℕ := fun k ↦ (k + 100) ^ 2
    let N : ℕ → ℕ := fun k ↦ (k + 100) ^ 4
    let W_raw : ∀ k, Fin (N k) → unitInterval := fun k ↦ polyWeightExample 3 4 (N k)
    let W : ∀ k, Fin (N k) → unitInterval := fun k ↦ scaledPolyWeight34 (N k)
    let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun _ _ ↦ 2
    (∀ k, 3 ≤ n k ∧ n k < N k) ∧
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0) ∧
    (∀ k, wMax (W_raw k) = 1) ∧
    RankOneHeterogeneityCond (m := 3) W_raw n (1 / 2) ∧
    (∀ ε > (0 : ℝ), Filter.Tendsto (fun k ↦ (nullMeasure (rankOneProb (m := 3) (W_raw k))).real
      {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 1}) Filter.atTop (nhds 0)) ∧
    RankOneHeterogeneityCond (m := 3) W n (1 / 2) ∧
    (∀ k, wMax (W k) = 1 / 2 ∧
      (wMax (W k) / wMin (W k)) ^ 3 = (N k : ℝ) ^ ((3 : ℝ) / 16)) ∧
    (∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + (1 : ℝ) ≤ ρ k S ∧
      ∀ e ∈ subHyperedges 3 S, ρ k S * (rankOneProb (m := 3) (W k) e : ℝ) ≤ 1) ∧
    Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := 3) (W k))
        (optimalSignalSubset (rankOneProb (m := 3) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1)) ∧
      IsAsymptoticallyPowerful (fun k ↦ rankOneProb (m := 3) (W k)) n ρ
        (fun k ↦ adaptiveScanTest (n k) (1 + ε / 3))) := by
  intro n N W_raw W ρ
  have hk100 : ∀ k, 100 ≤ k + 100 := fun k ↦ by omega
  have hM_rge : ∀ k : ℕ, (100 : ℝ) ≤ (k : ℝ) + 100 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 100 := fun k ↦ by linarith [hM_rge k]
  have hn_cast : ∀ k, (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := fun k ↦ by dsimp [n]; push_cast; ring
  have hN_cast : ∀ k, (N k : ℝ) = ((k : ℝ) + 100) ^ 4 := fun k ↦ by dsimp [N]; push_cast; ring
  have hN_pos : ∀ k, 0 < N k := fun k ↦ by dsimp [N]; positivity
  have hn_lt_N : ∀ k, 3 ≤ n k ∧ n k < N k := fun k ↦ by
    have hn3 : 3 ≤ n k := by dsimp [n]; nlinarith [hk100 k]
    refine ⟨hn3, ?_⟩
    dsimp [n, N]
    calc (k + 100) ^ 2 = (k + 100) ^ 2 * 1 := by ring
      _ < (k + 100) ^ 2 * (k + 100) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow (by decide) (by omega)) (by positivity)
      _ = (k + 100) ^ 4 := by ring
  have hk_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 100) atTop atTop :=
    tendsto_atTop_add_const_right _ 100 tendsto_natCast_atTop_atTop
  have hn_top : Tendsto n atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 100)
  have hnoN : Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) atTop (nhds 0) := by
    have hEq : (fun k ↦ (n k : ℝ) / (N k : ℝ)) = fun k : ℕ ↦ 1 / ((k : ℝ) + 100) ^ 2 := by
      ext k; rw [hn_cast, hN_cast]; field_simp [(hM_pos k).ne']
    rw [hEq]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hk_top)
  have hwMax_raw : ∀ k, wMax (W_raw k) = 1 := fun k ↦ wMax_polyWeightExample 3 4 (hN_pos k)
  have hRatio_raw : ∀ k, (wMax (W_raw k) / wMin (W_raw k)) ^ 3 =
      ((k : ℝ) + 100) ^ (3 / 4 : ℝ) := fun k ↦ by
    rw [show (W_raw k) = polyWeightExample 3 4 (N k) from rfl,
      wMax_div_wMin_pow_polyWeightExample 3 4 (hN_pos k), hN_cast k,
      ← Real.rpow_natCast ((k : ℝ) + 100) 4, ← Real.rpow_mul (hM_pos k).le]
    congr 1; norm_num
  have hRatio_scaled : ∀ k, wMax (W k) = 1 / 2 ∧
      (wMax (W k) / wMin (W k)) ^ 3 = (N k : ℝ) ^ ((3 : ℝ) / 16) := fun k ↦ by
    have hN_rpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hN_pos k)
    refine ⟨show wMax (scaledPolyWeight34 (N k)) = 1 / 2 from
      wMax_scaledPolyWeight34 (hN_pos k), ?_⟩
    change (wMax (scaledPolyWeight34 (N k)) / wMin (scaledPolyWeight34 (N k))) ^ 3 =
      (N k : ℝ) ^ ((3 : ℝ) / 16)
    rw [wMax_scaledPolyWeight34 (hN_pos k), wMin_scaledPolyWeight34 (hN_pos k)]
    have hdiv : (1 / 2 : ℝ) / ((1 / 2 : ℝ) * (1 / (N k : ℝ)) ^ (1 / (16 : ℝ))) =
        (N k : ℝ) ^ (1 / (16 : ℝ)) := by
      rw [div_mul_eq_div_div, div_self (by norm_num), one_div, one_div,
        Real.inv_rpow hN_rpos.le, inv_inv]
    rw [hdiv, ← Real.rpow_natCast ((N k : ℝ) ^ (1 / (16 : ℝ))) 3, ← Real.rpow_mul hN_rpos.le]
    norm_num
  have hRatio_scaled_M : ∀ k, (wMax (W k) / wMin (W k)) ^ 3 = ((k : ℝ) + 100) ^ (3 / 4 : ℝ) :=
    fun k ↦ by
      rw [(hRatio_scaled k).2, hN_cast k, ← Real.rpow_natCast ((k : ℝ) + 100) 4,
        ← Real.rpow_mul (hM_pos k).le]
      norm_num
  have hRank1_raw : RankOneHeterogeneityCond (m := 3) W_raw n (1 / 2) := by
    rw [rankOneHeterogeneityCond_def]
    have hNotEven : ¬Even 3 := by decide
    refine ⟨by simp [hNotEven]; norm_num, Eventually.of_forall fun k ↦ ?_, ?_⟩
    · dsimp [W_raw]; rw [wMin_polyWeightExample 3 4 (hN_pos k)]
      exact Real.rpow_pos_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (hN_pos k))) _
    · have hbound : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hk_top)
      refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
        hbound
      · have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
        have hN_rpos : (0 : ℝ) < (N k : ℝ) := by rw [hN_cast]; positivity
        exact div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) 3)
          (le_min (Real.rpow_nonneg hn_pos.le _) (mul_nonneg (pow_nonneg (wMin_nonneg _) 3)
            (Real.rpow_nonneg (div_nonneg hN_rpos.le hn_pos.le) _)))
      · have hMk := hM_pos k
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 100 := by linarith [hM_rge k]
        rw [hRatio_raw k, show (W_raw k) = polyWeightExample 3 4 (N k) from rfl,
          wMin_polyWeightExample 3 4 (hN_pos k)]
        have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
          rw [hN_cast, hn_cast]; field_simp [hMk.ne']
        rw [hNn, hn_cast, hN_cast]
        have hpow_min :
            (1 / ((k : ℝ) + 100) ^ 4) ^ (1 / (((4 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1))) =
            ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ)) := by
          rw [show (1 / (((4 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1))) = (1 / 16 : ℝ) by norm_num,
            one_div, Real.inv_rpow (pow_pos hMk 4).le, ← Real.rpow_natCast ((k : ℝ) + 100) 4,
            ← Real.rpow_mul hMk.le, ← Real.rpow_neg hMk.le]
          norm_num
        have hpow_n : ((((k : ℝ) + 100) ^ 2) ^ (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1))) =
            ((k : ℝ) + 100) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) + 100) 2, ← Real.rpow_mul hMk.le]; norm_num
        have hpow_rhs : (((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) ^ 3 *
            (((k : ℝ) + 100) ^ 2) ^ (((3 : ℕ) : ℝ) - 1 - 1 / 2) =
            ((k : ℝ) + 100) ^ (9 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) 3,
            ← Real.rpow_mul hMk.le, ← Real.rpow_natCast ((k : ℝ) + 100) 2,
            ← Real.rpow_mul hMk.le, ← Real.rpow_add hMk]
          norm_num
        rw [hpow_min, hpow_n, hpow_rhs]
        have hmin_ge : ((k : ℝ) + 100) ^ (3 / 2 : ℝ) ≤
            min (((k : ℝ) + 100) ^ (3 / 2 : ℝ)) (((k : ℝ) + 100) ^ (9 / 4 : ℝ)) :=
          le_min le_rfl (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
        have hrpow_div :
            ((k : ℝ) + 100) ^ (3 / 4 : ℝ) / ((k : ℝ) + 100) ^ (3 / 2 : ℝ) =
              1 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ) := by
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hMk _).ne' (Real.rpow_pos_of_pos hMk _).ne',
            one_mul, ← Real.rpow_add hMk]
          congr 1; ring
        calc ((k : ℝ) + 100) ^ (3 / 4 : ℝ) /
              min (((k : ℝ) + 100) ^ (3 / 2 : ℝ)) (((k : ℝ) + 100) ^ (9 / 4 : ℝ))
            ≤ ((k : ℝ) + 100) ^ (3 / 4 : ℝ) / ((k : ℝ) + 100) ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hMk.le _)
                (Real.rpow_pos_of_pos hMk _) hmin_ge
          _ = 1 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ) := hrpow_div
  have hTypeI_raw : ∀ ε > (0 : ℝ), Filter.Tendsto (fun k ↦
      (nullMeasure (rankOneProb (m := 3) (W_raw k))).real
        {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 1}) Filter.atTop (nhds 0) :=
    fun _ hε ↦ rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero (by decide) W_raw hn_lt_N
      hn_top hnoN hRank1_raw hε
  have hRank1 : RankOneHeterogeneityCond (m := 3) W n (1 / 2) := by
    rw [rankOneHeterogeneityCond_def]
    have hNotEven : ¬Even 3 := by decide
    refine ⟨by simp [hNotEven]; norm_num, Eventually.of_forall fun k ↦ ?_, ?_⟩
    · change 0 < wMin (scaledPolyWeight34 (N k))
      rw [wMin_scaledPolyWeight34 (hN_pos k)]
      exact mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (hN_pos k))) _)
    · have hbound : Tendsto (fun k : ℕ ↦ 8 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
        have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 100) ^ (3 / 4 : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hk_top)
        have hmul := hbase.const_mul (8 : ℝ)
        rw [mul_zero] at hmul
        exact hmul.congr fun k ↦ by ring
      refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
        hbound
      · have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
        have hN_rpos : (0 : ℝ) < (N k : ℝ) := by rw [hN_cast]; positivity
        exact div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) 3)
          (le_min (Real.rpow_nonneg hn_pos.le _) (mul_nonneg (pow_nonneg (wMin_nonneg _) 3)
            (Real.rpow_nonneg (div_nonneg hN_rpos.le hn_pos.le) _)))
      · have hMk := hM_pos k
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 100 := by linarith [hM_rge k]
        rw [hRatio_scaled_M k]
        change ((k : ℝ) + 100) ^ (3 / 4 : ℝ) /
            min ((n k : ℝ) ^ ((3 : ℝ) / ((3 : ℕ) + 1)))
              ((wMin (scaledPolyWeight34 (N k))) ^ 3 *
                ((N k : ℝ) / (n k : ℝ)) ^ ((3 : ℝ) - 1 - 1 / 2)) ≤
          8 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ)
        rw [wMin_scaledPolyWeight34 (hN_pos k)]
        have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
          rw [hN_cast, hn_cast]; field_simp [hMk.ne']
        rw [hNn, hn_cast, hN_cast]
        have hpow_min : ((1 / 2 : ℝ) * (1 / ((k : ℝ) + 100) ^ 4) ^ (1 / (16 : ℝ))) ^ 3 =
            (1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (-(3 / 4 : ℝ)) := by
          have h1 : (1 / ((k : ℝ) + 100) ^ 4) ^ (1 / (16 : ℝ)) =
              ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ)) := by
            rw [one_div, Real.inv_rpow (pow_pos hMk 4).le,
              ← Real.rpow_natCast ((k : ℝ) + 100) 4, ← Real.rpow_mul hMk.le,
              ← Real.rpow_neg hMk.le]
            norm_num
          rw [mul_pow, h1, ← Real.rpow_natCast (((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) 3,
            ← Real.rpow_mul hMk.le]
          norm_num
        have hpow_n : ((((k : ℝ) + 100) ^ 2) ^ ((3 : ℝ) / ((3 : ℕ) + 1))) =
            ((k : ℝ) + 100) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) + 100) 2, ← Real.rpow_mul hMk.le]; norm_num
        have hpow_rhs : ((1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (-(3 / 4 : ℝ))) *
            (((k : ℝ) + 100) ^ 2) ^ ((3 : ℝ) - 1 - 1 / 2) =
            (1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (9 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_natCast ((k : ℝ) + 100) 2, ← Real.rpow_mul hMk.le,
            ← Real.rpow_add hMk]
          norm_num
        rw [hpow_min, hpow_n, hpow_rhs]
        have hmin_ge : (1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (3 / 2 : ℝ) ≤
            min (((k : ℝ) + 100) ^ (3 / 2 : ℝ)) ((1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (9 / 4 : ℝ)) := by
          refine le_min ?_ ?_
          · have hnn : 0 ≤ ((k : ℝ) + 100) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hMk.le _
            linarith
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)) (by norm_num)
        have hrpow_div :
            ((k : ℝ) + 100) ^ (3 / 4 : ℝ) / ((k : ℝ) + 100) ^ (3 / 2 : ℝ) =
              1 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ) := by
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hMk _).ne' (Real.rpow_pos_of_pos hMk _).ne',
            one_mul, ← Real.rpow_add hMk]
          congr 1; ring
        calc ((k : ℝ) + 100) ^ (3 / 4 : ℝ) /
              min (((k : ℝ) + 100) ^ (3 / 2 : ℝ))
                ((1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (9 / 4 : ℝ))
            ≤ ((k : ℝ) + 100) ^ (3 / 4 : ℝ) / ((1 / 8 : ℝ) * ((k : ℝ) + 100) ^ (3 / 2 : ℝ)) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hMk.le _)
                (mul_pos (by norm_num) (Real.rpow_pos_of_pos hMk _)) hmin_ge
          _ = 8 * (((k : ℝ) + 100) ^ (3 / 4 : ℝ) / ((k : ℝ) + 100) ^ (3 / 2 : ℝ)) := by ring
          _ = 8 / ((k : ℝ) + 100) ^ (3 / 4 : ℝ) := by rw [hrpow_div]; ring
  have hρ_sep : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 + (1 : ℝ) ≤ ρ k S ∧
      ∀ e ∈ subHyperedges 3 S, ρ k S * (rankOneProb (m := 3) (W k) e : ℝ) ≤ 1 := by
    intro k S _
    refine ⟨by dsimp [ρ]; norm_num, fun e _ ↦ ?_⟩
    have hprob_le : (rankOneProb (m := 3) (W k) e : ℝ) ≤ (wMax (W k)) ^ 3 := by
      rw [coe_rankOneProb]
      calc ∏ i ∈ (e : Finset (Fin (N k))), (W k i : ℝ)
          ≤ ∏ _i ∈ (e : Finset (Fin (N k))), wMax (W k) := by
            gcongr with i
            · exact fun _ _ ↦ unitInterval.nonneg _
            · exact le_wMax _ _
        _ = (wMax (W k)) ^ 3 := by rw [Finset.prod_const, card_coe_hyperedge]
    rw [(hRatio_scaled k).1] at hprob_le
    dsimp [ρ]; linarith
  have hρ_all : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges 3 S, ρ k S * (rankOneProb (m := 3) (W k) e : ℝ) ≤ 1 :=
    fun k S hS ↦ ⟨by linarith [(hρ_sep k S hS).1], (hρ_sep k S hS).2⟩
  have hkl_2_ge : (1 / 3 : ℝ) ≤ klRate (2 - 1) := by
    have h1 := log_two_ge_two_thirds_aw
    rw [klRate_apply]; norm_num; linarith
  have hExp_S_ge : ∀ k {S : Finset (Fin (N k))}, S.card = n k →
      ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 ≤
        nullExpectedEdges (rankOneProb (m := 3) (W k)) S := by
    intro k S hS
    have hMk := hM_pos k
    have hwmin : ((1 / 2 : ℝ) * ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) ^ 3 ≤
        (wMin (W k)) ^ 3 := by
      change ((1 / 2 : ℝ) * ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) ^ 3 ≤
        (wMin (scaledPolyWeight34 (N k))) ^ 3
      rw [wMin_scaledPolyWeight34 (hN_pos k), hN_cast k]
      have hpow : (1 / ((k : ℝ) + 100) ^ 4) ^ (1 / (16 : ℝ)) =
          ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ)) := by
        rw [one_div, Real.inv_rpow (pow_pos hMk 4).le, ← Real.rpow_natCast ((k : ℝ) + 100) 4,
          ← Real.rpow_mul hMk.le, ← Real.rpow_neg hMk.le]
        norm_num
      rw [hpow]
    have hn10 : 10 ≤ n k := by dsimp [n]; nlinarith [hk100 k]
    have hch : (n k : ℝ) ^ 3 / 24 ≤ (S.card.choose 3 : ℝ) := by
      rw [hS]; exact choose_3_ge_cube_div_24_aw hn10
    have h1 := nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (m := 3) (W k) S
    have halg : ((n k : ℝ) ^ 3 / 24) *
        ((1 / 2 : ℝ) * ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) ^ 3 =
        ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 := by
      rw [hn_cast, mul_pow, ← Real.rpow_natCast (((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) 3,
        ← Real.rpow_mul hMk.le, ← Real.rpow_natCast ((k : ℝ) + 100) 2]
      calc ((((k : ℝ) + 100) ^ (2 : ℝ)) ^ 3 / 24) *
            ((1 / 2 : ℝ) ^ 3 * ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ) * (3 : ℕ)))
          = (((k : ℝ) + 100) ^ (6 : ℝ) * ((k : ℝ) + 100) ^ (-(3 / 4 : ℝ))) / 192 := by
              rw [← Real.rpow_natCast (((k : ℝ) + 100) ^ (2 : ℝ)) 3, ← Real.rpow_mul hMk.le]
              norm_num; ring
        _ = ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 := by
              rw [← Real.rpow_add hMk]; congr 2; norm_num
    calc ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192
        = ((n k : ℝ) ^ 3 / 24) * ((1 / 2 : ℝ) * ((k : ℝ) + 100) ^ (-(1 / 4 : ℝ))) ^ 3 := halg.symm
      _ ≤ (S.card.choose 3 : ℝ) * (wMin (W k)) ^ 3 :=
          mul_le_mul hch hwmin (by positivity) (Nat.cast_nonneg _)
      _ ≤ nullExpectedEdges (rankOneProb (m := 3) (W k)) S := h1
  have hlog_le_M : ∀ k, Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 2 * ((k : ℝ) + 100) := fun k ↦ by
    have hMk := hM_pos k
    have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
      rw [hN_cast, hn_cast]; field_simp [hMk.ne']
    rw [hNn, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hMk]
  have hCond3_all : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ k (S : Finset (Fin (N k))),
      S.card = n k →
      1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := by
    intro ε hε k S hS
    have hMk := hM_pos k; have hMr := hM_rge k
    have hlog_pos : 0 < Real.log ((N k : ℝ) / (n k : ℝ)) := by
      have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
        rw [hN_cast, hn_cast]; field_simp [hMk.ne']
      rw [hNn, Real.log_pow, Nat.cast_ofNat]
      exact mul_pos (by norm_num) (Real.log_pos (by linarith))
    have hS3 : 3 ≤ S.card := by rw [hS]; exact (hn_lt_N k).1
    have hmax_ge :
        ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 ≤
          maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S := by
      rw [maxSubsetSignalRatio_def]
      have hsup := le_csSup
        ((S.powerset.finite_toSet.image (fun D : Finset (Fin (N k)) ↦
          subsetSignalRatio (rankOneProb (m := 3) (W k)) D)).bddAbove)
        (Set.mem_image_of_mem _ (Finset.mem_powerset.mpr Finset.Subset.rfl))
      refine le_trans ?_ hsup
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hS3, hS]
      have hden_le : (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 2 * ((k : ℝ) + 100) ^ 3 := by
        calc (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))
            = ((k : ℝ) + 100) ^ 2 * Real.log ((N k : ℝ) / (n k : ℝ)) := by rw [hn_cast]
          _ ≤ ((k : ℝ) + 100) ^ 2 * (2 * ((k : ℝ) + 100)) :=
              mul_le_mul_of_nonneg_left (hlog_le_M k) (sq_nonneg _)
          _ = 2 * ((k : ℝ) + 100) ^ 3 := by ring
      have hpow_div : ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 / (2 * ((k : ℝ) + 100) ^ 3) =
          ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 := by
        rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
        have hid : ((k : ℝ) + 100) ^ (21 / 4 : ℝ) =
            ((k : ℝ) + 100) ^ (9 / 4 : ℝ) * ((k : ℝ) + 100) ^ 3 := by
          rw [← Real.rpow_natCast ((k : ℝ) + 100) 3, ← Real.rpow_add hMk]; congr 1; norm_num
        rw [hid]; ring
      have hden_pos : 0 < (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) :=
        mul_pos (by rw [hn_cast]; positivity) hlog_pos
      have hnum_nn : 0 ≤ ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 :=
        div_nonneg (Real.rpow_nonneg hMk.le _) (by norm_num)
      calc ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384
          = ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 / (2 * ((k : ℝ) + 100) ^ 3) := hpow_div.symm
        _ ≤ nullExpectedEdges (rankOneProb (m := 3) (W k)) S /
              ((n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) :=
            div_le_div₀ (nullExpectedEdges_nonneg _ _) (hExp_S_ge k hS) hden_pos hden_le
    have hprod_ge : ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 1152 ≤
        maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := by
      have h1 := mul_le_mul hmax_ge hkl_2_ge (by positivity)
        (le_trans (div_nonneg (Real.rpow_nonneg hMk.le _) (by norm_num)) hmax_ge)
      have hid : ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 * (1 / 3 : ℝ) =
          ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 1152 := by ring
      exact hid ▸ h1
    have hpow2 : (30000 : ℝ) ≤ ((k : ℝ) + 100) ^ (9 / 4 : ℝ) := by
      have h100_2 : (10000 : ℝ) ≤ ((k : ℝ) + 100) ^ 2 := by nlinarith
      have h100_14 : (3 : ℝ) ≤ ((k : ℝ) + 100) ^ (1 / 4 : ℝ) := by
        have h34 : ((3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ((k : ℝ) + 100) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
        rwa [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
          Real.rpow_one] at h34
      have hadd : ((k : ℝ) + 100) ^ (9 / 4 : ℝ) =
          ((k : ℝ) + 100) ^ (2 : ℝ) * ((k : ℝ) + 100) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hMk]; congr 1; norm_num
      rw [hadd, Real.rpow_two]
      nlinarith
    have h2_le : (2 : ℝ) ≤
        maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := by
      calc (2 : ℝ) ≤ 30000 / 1152 := by norm_num
        _ ≤ ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 1152 :=
            div_le_div_of_nonneg_right hpow2 (by norm_num)
        _ ≤ maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S * klRate (ρ k S - 1) := hprod_ge
    linarith only [hε.2, h2_le]
  have hSignal : Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := 3) (W k))
        (optimalSignalSubset (rankOneProb (m := 3) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) atTop atTop := by
    have hlower_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 192) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 4)).comp hk_top).atTop_div_const
        (by norm_num)
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun k ↦ ?_) hlower_tend
    have hMk := hM_pos k
    rcases Finset.exists_subset_card_eq
      (by simp [(hn_lt_N k).2.le] : n k ≤ (Finset.univ : Finset (Fin (N k))).card) with ⟨S₀, _, hS₀⟩
    refine le_csInf ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    dsimp only
    let D := optimalSignalSubset (rankOneProb (m := 3) (W k)) S
    have hS3 : 3 ≤ S.card := by rw [hS]; exact (hn_lt_N k).1
    have hS_sig : ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 ≤
        subsetSignalRatio (rankOneProb (m := 3) (W k)) S := by
      have hlog_pos : 0 < Real.log ((N k : ℝ) / (n k : ℝ)) := by
        have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
          rw [hN_cast, hn_cast]; field_simp [hMk.ne']
        rw [hNn, Real.log_pow, Nat.cast_ofNat]
        exact mul_pos (by norm_num) (Real.log_pos (by linarith [hM_rge k]))
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hS3, hS]
      have hden_le : (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 2 * ((k : ℝ) + 100) ^ 3 := by
        calc (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))
            = ((k : ℝ) + 100) ^ 2 * Real.log ((N k : ℝ) / (n k : ℝ)) := by rw [hn_cast]
          _ ≤ ((k : ℝ) + 100) ^ 2 * (2 * ((k : ℝ) + 100)) :=
              mul_le_mul_of_nonneg_left (hlog_le_M k) (sq_nonneg _)
          _ = 2 * ((k : ℝ) + 100) ^ 3 := by ring
      have hpow_div : ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 / (2 * ((k : ℝ) + 100) ^ 3) =
          ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 := by
        rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
        have hid : ((k : ℝ) + 100) ^ (21 / 4 : ℝ) =
            ((k : ℝ) + 100) ^ (9 / 4 : ℝ) * ((k : ℝ) + 100) ^ 3 := by
          rw [← Real.rpow_natCast ((k : ℝ) + 100) 3, ← Real.rpow_add hMk]; congr 1; norm_num
        rw [hid]; ring
      have hden_pos : 0 < (n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ)) :=
        mul_pos (by rw [hn_cast]; positivity) hlog_pos
      calc ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384
          = ((k : ℝ) + 100) ^ (21 / 4 : ℝ) / 192 / (2 * ((k : ℝ) + 100) ^ 3) := hpow_div.symm
        _ ≤ nullExpectedEdges (rankOneProb (m := 3) (W k)) S /
              ((n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) :=
            div_le_div₀ (nullExpectedEdges_nonneg _ _) (hExp_S_ge k hS) hden_pos hden_le
    have hD_sig : subsetSignalRatio (rankOneProb (m := 3) (W k)) S ≤
        subsetSignalRatio (rankOneProb (m := 3) (W k)) D :=
      subsetSignalRatio_le_optimalSignalSubset _ Finset.Subset.rfl
    have hD_pos_sig : 0 < subsetSignalRatio (rankOneProb (m := 3) (W k)) D :=
      lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hMk _) (by norm_num)) (hS_sig.trans hD_sig)
    have hmax_pos : 0 < maxSubsetSignalRatio (rankOneProb (m := 3) (W k)) S := by
      rwa [← subsetSignalRatio_optimalSignalSubset]
    rcases card_optimalSignalSubset_ge_m (rankOneProb (m := 3) (W k)) hmax_pos with ⟨hD3, hDN, _⟩
    have hD3' : 3 ≤ D.card := hD3
    have hDN' : D.card < N k := hDN
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_D_pos : 0 < Real.log ((N k : ℝ) / (D.card : ℝ)) :=
      Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN'))
    have hD_log_ge : 1 ≤ (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) := by
      have hD_le_n : D.card ≤ n k := by
        dsimp [D]
        exact (optimalSignalSubset_card_le _ S).trans_eq hS
      have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
      have hN_rpos : (0 : ℝ) < (N k : ℝ) := by rw [hN_cast]; positivity
      have hlog_Nn_ge : 2 ≤ Real.log ((N k : ℝ) / (n k : ℝ)) := by
        have hNn : (N k : ℝ) / (n k : ℝ) = ((k : ℝ) + 100) ^ 2 := by
          rw [hN_cast, hn_cast]; field_simp [hMk.ne']
        rw [hNn, Real.log_pow, Nat.cast_ofNat]
        have hlog1 : 1 ≤ Real.log ((k : ℝ) + 100) := by
          calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [log_two_ge_half_aw]
            _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow, Nat.cast_ofNat]
            _ ≤ Real.log ((k : ℝ) + 100) := Real.log_le_log (by norm_num) (by linarith [hM_rge k])
        linarith
      have hlog_D_ge : 2 ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
        hlog_Nn_ge.trans (Real.log_le_log (div_pos hN_rpos hn_pos)
          (div_le_div_of_nonneg_left hN_rpos.le hD_pos (Nat.cast_le.mpr hD_le_n)))
      have hD1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.card)
      nlinarith
    have hE_eq : subsetSignalRatio (rankOneProb (m := 3) (W k)) D *
        ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) =
        nullExpectedEdges (rankOneProb (m := 3) (W k)) D := by
      dsimp only [D]
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hD3']
      exact div_mul_cancel₀ _ (mul_ne_zero hD_pos.ne' hlog_D_pos.ne')
    have hE_ge : ((k : ℝ) + 100) ^ (9 / 4 : ℝ) / 384 ≤
        nullExpectedEdges (rankOneProb (m := 3) (W k)) D := by
      rw [← hE_eq]
      have h1 := mul_le_mul (hS_sig.trans hD_sig) hD_log_ge zero_le_one
        (le_trans (div_nonneg (Real.rpow_nonneg hMk.le _) (by norm_num)) (hS_sig.trans hD_sig))
      linarith only [h1]
    dsimp [ρ]; linarith
  refine ⟨hn_lt_N, hn_top, hnoN, hwMax_raw, hRank1_raw, hTypeI_raw, hRank1, hRatio_scaled,
    hρ_sep, hSignal, fun ε hε ↦ ⟨hCond3_all ε hε, ?_⟩⟩
  exact thm3_adaptiveScanTest_asymptotically_powerful (by decide : 2 ≤ 3) W ρ
    hn_lt_N hn_top hρ_all zero_lt_one (fun k S hS ↦ (hρ_sep k S hS).1) hnoN hRank1 hSignal
    hε.1 (hCond3_all ε hε)

end AdaptiveWitnessPoly34

end Papers.arxiv_2104_04047
