module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.SinOneCatalan

/-!
# Local-in-Time Existence, Uniqueness, and Inviscid Blow-Up for Odd Sine Data

This module assembles the `CircleSobolev 3 ℂ` solution `u(t)` on `[0, 1 / 16)` starting from the
nonzero odd sine datum `φ(x) = 2 sin x` (`sinOneInitialData`), proving non-vacuity of
`IsLocalH3Solution`, local-in-time `H³` existence and uniqueness on odd sine-series data
(`exists_isLocalH3Solution_sinOne`, `exists_unique_isLocalH3Solution_sinOne`), and finite-time
inviscid (`κ = 0`) `L²` blow-up at `T ≤ 1 / 4` (`blowup_kappa_zero_sinOne`).

## Main declarations

* `Papers.arxiv_2108_11741.exists_isLocalH3Solution_sinOne`: explicit construction of a
  local-in-time `H³` solution on `[0, 1 / 16)` for every `κ ≥ 0` and `0 < α ≤ 1`.
* `Papers.arxiv_2108_11741.exists_unique_isLocalH3Solution_sinOne`: local existence and
  uniqueness of `IsLocalH3Solution` starting from `sinOneInitialData`.
* `Papers.arxiv_2108_11741.blowup_kappa_zero_sinOne`: inviscid (`κ = 0`) finite-time `L²`
  blow-up (`T ≤ 1 / 4`) on the constructed solution starting from `sinOneInitialData`.

## Source correspondence

* `main.tex`:
  - Theorem 2.1 (`\label{th21}`, lines 141–143) & Section 3 Duhamel system (`\eqref{e316}`–
    `\eqref{e317}`, lines 297–306): `Papers.arxiv_2108_11741.exists_isLocalH3Solution_sinOne`,
    `Papers.arxiv_2108_11741.exists_unique_isLocalH3Solution_sinOne`,
    `Papers.arxiv_2108_11741.blowup_kappa_zero_sinOne`.

## Formalization Notes

* Theorem 2.1 (`\label{th21}`, lines 141–143) claims local-in-time `H³` well-posedness for
  arbitrary `φ ∈ H³[-π, π]`, relying on the flawed energy inequality `\eqref{e21}`–`\eqref{e22}`
  (refuted on smooth general `H³` profiles in `Papers/arxiv_2108_11741/EnergyCounterexample.lean`).
  Within the odd sine-series subspace of Section 3 (`\eqref{e316}`–`\eqref{e317}`), the triangular
  Duhamel hierarchy yields genuine local-in-time `H³` existence and uniqueness
  (`exists_unique_isLocalH3Solution_sinOne`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

private def uSinOneCoeff (κ α t : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then 0
  else if 0 < k then -Complex.I * ((wSinOne κ α k.natAbs t : ℝ) : ℂ)
  else Complex.I * ((wSinOne κ α k.natAbs t : ℝ) : ℂ)

private lemma norm_uSinOneCoeff_le {κ α t : ℝ} (hκ : 0 ≤ κ)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) (k : ℤ) :
    ‖uSinOneCoeff κ α t k‖ ≤ (1 / 2 : ℝ) ^ (k.natAbs - 1) := by
  unfold uSinOneCoeff
  split_ifs with hk0 hkpos
  · simp
  · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
    obtain ⟨h0, hle⟩ := wSinOne_le_half_pow (α := α) hκ hn ht
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact hle
  · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
    obtain ⟨h0, hle⟩ := wSinOne_le_half_pow (α := α) hκ hn ht
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact hle

private def uSinOne (κ α : ℝ) (hκ : 0 ≤ κ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) : CircleSobolev 3 ℂ where
  coeff := uSinOneCoeff κ α t
  memℓp_weight_smul_coeff := by
    rw [memℓp_weight_smul_iff]
    have hdom := summable_weight_natCast_pow_mul_quarter_pow 6 0
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
    have hnorm := norm_uSinOneCoeff_le (α := α) hκ ht k
    have hsq : ‖uSinOneCoeff κ α t k‖ ^ 2 ≤ ((1 / 4 : ℝ) ^ (k.natAbs - 1)) := by
      calc ‖uSinOneCoeff κ α t k‖ ^ 2
          ≤ ((1 / 2 : ℝ) ^ (k.natAbs - 1)) ^ 2 := by gcongr
        _ = ((1 / 2 : ℝ) ^ 2) ^ (k.natAbs - 1) := pow_right_comm _ _ _
        _ = (1 / 4 : ℝ) ^ (k.natAbs - 1) := by norm_num
    have hw_sq : (weight 3 k) ^ 2 = weight ((6 : ℕ) : ℝ) k := by
      rw [weight_def, weight_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    calc (weight 3 k * ‖uSinOneCoeff κ α t k‖) ^ 2
        = (weight 3 k) ^ 2 * ‖uSinOneCoeff κ α t k‖ ^ 2 := mul_pow _ _ _
      _ = weight ((6 : ℕ) : ℝ) k * ‖uSinOneCoeff κ α t k‖ ^ 2 := by rw [hw_sq]
      _ ≤ weight ((6 : ℕ) : ℝ) k * ((1 / 4 : ℝ) ^ (k.natAbs - 1)) :=
          mul_le_mul_of_nonneg_left hsq (weight_nonneg _ k)
      _ = weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)) := by
          simp only [pow_zero, mul_one]

private lemma coeff_nonlocalTransportRHS_uSinOne {κ α : ℝ} (hκ : 0 ≤ κ)
    {hα : 0 < α} {hα1 : α ≤ 1} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)) (k : ℤ) :
    (nonlocalTransportRHS κ α hα hα1 (uSinOne κ α hκ ht)).coeff k =
      if k = 0 then 0
      else if 0 < k then -Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ)
      else Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ) := by
  have hpos_coeff : ∀ n : ℕ, 1 ≤ n →
      (uSinOne κ α hκ ht).coeff n = -Complex.I * ((wSinOne κ α n t : ℝ) : ℂ) := by
    intro n hn
    change uSinOneCoeff κ α t n = _
    unfold uSinOneCoeff
    have hne : (n : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℤ) < (n : ℤ) := by omega
    rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast]
  have hneg_coeff : ∀ n : ℕ, 1 ≤ n →
      (uSinOne κ α hκ ht).coeff (-(n : ℤ)) = Complex.I * ((wSinOne κ α n t : ℝ) : ℂ) := by
    intro n hn
    change uSinOneCoeff κ α t (-(n : ℤ)) = _
    unfold uSinOneCoeff
    have hne : (-(n : ℤ)) ≠ 0 := by omega
    have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
    rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hne : (n : ℤ) ≠ 0 := by omega
      have hpos : (0 : ℤ) < (n : ℤ) := by omega
      rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast]
      rw [coeff_nonlocalTransportRHS_natCast, hpos_coeff n hn, wSinOneDeriv_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
        have hm_ge : 1 ≤ n - l := by omega
        rw [hpos_coeff l hl_ge, hpos_coeff (n - l) hm_ge]
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
        calc Complex.I * ((l : ℂ) * (-Complex.I * ↑(wSinOne κ α l t)) *
              ((n - l : ℕ) : ℂ) * (-Complex.I * ↑(wSinOne κ α (n - l) t)))
            = (Complex.I * Complex.I) * Complex.I *
                ((l : ℂ) * ↑(wSinOne κ α l t) *
                  ((n - l : ℕ) : ℂ) * ↑(wSinOne κ α (n - l) t)) := by ring
          _ = -Complex.I * ((l : ℂ) * ↑(wSinOne κ α l t) *
                ((n - l : ℕ) : ℂ) * ↑(wSinOne κ α (n - l) t)) := by
              rw [Complex.I_mul_I]
              ring
      · simp only [Complex.ofReal_mul]
        ring
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hne : (-(n : ℤ)) ≠ 0 := by omega
      have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
      rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast]
      rw [coeff_nonlocalTransportRHS_neg_natCast, hneg_coeff n hn, wSinOneDeriv_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hl_lt : l < n := (Finset.mem_Ico.1 hl).2
        have hm_ge : 1 ≤ n - l := by omega
        rw [hneg_coeff l hl_ge, hneg_coeff (n - l) hm_ge]
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
        calc -Complex.I * ((l : ℂ) * (Complex.I * ↑(wSinOne κ α l t)) *
              ((n - l : ℕ) : ℂ) * (Complex.I * ↑(wSinOne κ α (n - l) t)))
            = Complex.I * (-(Complex.I * Complex.I)) *
                ((l : ℂ) * ↑(wSinOne κ α l t) *
                  ((n - l : ℕ) : ℂ) * ↑(wSinOne κ α (n - l) t)) := by ring
          _ = Complex.I * ((l : ℂ) * ↑(wSinOne κ α l t) *
                ((n - l : ℕ) : ℂ) * ↑(wSinOne κ α (n - l) t)) := by simp
      · simp only [Complex.ofReal_mul]
        ring

/-- Explicit local-in-time `H³` solution existence for the nonzero odd sine initial datum
`sinOneInitialData` (`φ(x) = 2 sin x`) on `[0, 1 / 16)` for every `κ ≥ 0` and `0 < α ≤ 1`. -/
theorem exists_isLocalH3Solution_sinOne (κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 sinOneInitialData (1 / 16) u ∧ u 0 ≠ 0 := by
  let u : ℝ → CircleSobolev 3 ℂ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) (1 / 16) then uSinOne κ α hκ ht else 0
  have hu_at : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 16)), u t = uSinOne κ α hκ ht := by
    intro t ht
    dsimp [u]
    exact dite_eq_left ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 16) := ⟨le_rfl, by norm_num⟩
  have hu0 : u 0 = sinOneInitialData := by
    rw [hu_at h0_mem]
    ext k
    change uSinOneCoeff κ α 0 k = _
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [uSinOneCoeff, isOddSineData_sinOneInitialData.coeff_zero]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hpos : (0 : ℤ) < (n : ℤ) := by omega
        have hne : (n : ℤ) ≠ 0 := by omega
        unfold uSinOneCoeff
        rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast, wSinOne_at_zero κ α hn]
        have hinit := ((isOddSineData_iff sinOneSeq sinOneInitialData).1
          isOddSineData_sinOneInitialData).2.2 n hn
        rw [hinit, Complex.ofReal_div]
        rfl
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [uSinOneCoeff, isOddSineData_sinOneInitialData.coeff_zero]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
        have hne : (-(n : ℤ)) ≠ 0 := by omega
        unfold uSinOneCoeff
        rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast,
          wSinOne_at_zero κ α hn]
        have hinit := IsOddSineData.coeff_neg_natCast isOddSineData_sinOneInitialData hn
        rw [hinit, Complex.ofReal_div]
        rfl
  refine ⟨u, ⟨by norm_num, hu0, ?_, ?_⟩, ?_⟩
  · have hsum3 := summable_weight_natCast_pow_mul_quarter_pow 6 6
    let L3 : ℝ := Real.sqrt (((2 + κ) ^ 2) *
      ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)))
    have hLip : LipschitzOnWith (Real.toNNReal L3) u (Set.Icc (0 : ℝ) (1 / 16)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, hu_at hs, hu_at ht]
      let diff3 := uSinOne κ α hκ hs - uSinOne κ α hκ ht
      have hdiff3_summ : Summable fun k : ℤ ↦ weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2 :=
        (hasSum_norm_sq diff3).summable
      have hsq_le : ‖diff3‖ ^ 2 ≤ (L3 * |s - t|) ^ 2 := by
        rw [← (hasSum_norm_sq diff3).tsum_eq]
        have hterm_le : ∀ k : ℤ,
            weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2 ≤
              (((2 + κ) ^ 2) * |s - t| ^ 2) *
                (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
          intro k
          dsimp [diff3]
          rw [coeff_sub, Pi.sub_apply]
          have hw_eq : weight (2 * 3) k = weight ((6 : ℕ) : ℝ) k := by norm_num
          rw [hw_eq]
          by_cases hk0 : k = 0
          · rw [hk0]
            simp [uSinOne, uSinOneCoeff]
          · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
            have hdiff_norm : ‖(uSinOne κ α hκ hs).coeff k - (uSinOne κ α hκ ht).coeff k‖ =
                |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t| := by
              change ‖uSinOneCoeff κ α s k - uSinOneCoeff κ α t k‖ = _
              unfold uSinOneCoeff
              split_ifs
              · rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              · rw [← mul_sub, norm_mul, Complex.norm_I, one_mul,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [hdiff_norm]
            have hLip_k := abs_wSinOne_sub_le hκ hα1 hn hs ht
            have hsq_k : |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t| ^ 2 ≤
                (((2 + κ) ^ 2) * |s - t| ^ 2) *
                  (((k.natAbs : ℝ) ^ 6) * ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
              calc |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t| ^ 2
                  ≤ (((2 + κ) * ((k.natAbs : ℝ) ^ 3) *
                      ((1 / 2 : ℝ) ^ (k.natAbs - 1))) * |s - t|) ^ 2 := by gcongr
                _ = (((2 + κ) ^ 2) * |s - t| ^ 2) *
                      (((k.natAbs : ℝ) ^ 6) * (((1 / 2 : ℝ) ^ (k.natAbs - 1)) ^ 2)) := by ring
                _ = (((2 + κ) ^ 2) * |s - t| ^ 2) *
                      (((k.natAbs : ℝ) ^ 6) * ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
                    have hq : ((1 / 2 : ℝ) ^ (k.natAbs - 1)) ^ 2 =
                        (1 / 4 : ℝ) ^ (k.natAbs - 1) := by
                      rw [pow_right_comm]
                      norm_num
                    rw [hq]
            calc weight ((6 : ℕ) : ℝ) k *
                  |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t| ^ 2
                ≤ weight ((6 : ℕ) : ℝ) k *
                    ((((2 + κ) ^ 2) * |s - t| ^ 2) *
                      (((k.natAbs : ℝ) ^ 6) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)))) :=
                  mul_le_mul_of_nonneg_left hsq_k (weight_nonneg _ k)
              _ = (((2 + κ) ^ 2) * |s - t| ^ 2) *
                    (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) *
                      ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by ring
        calc ∑' k : ℤ, weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2
            ≤ ∑' k : ℤ, (((2 + κ) ^ 2) * |s - t| ^ 2) *
                (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1))) :=
              hdiff3_summ.tsum_le_tsum hterm_le (hsum3.mul_left _)
          _ = (((2 + κ) ^ 2) * |s - t| ^ 2) *
                ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1)) := tsum_mul_left
          _ = (L3 ^ 2) * |s - t| ^ 2 := by
              have hnonneg_sum : 0 ≤ ((2 + κ) ^ 2) *
                  ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) *
                    ((1 / 4 : ℝ) ^ (k.natAbs - 1)) :=
                mul_nonneg (sq_nonneg _)
                  (tsum_nonneg fun k ↦ mul_nonneg
                    (mul_nonneg (weight_nonneg _ k) (by positivity)) (by positivity))
              dsimp [L3]
              rw [show ((6 : ℕ) : ℝ) = (6 : ℝ) from rfl] at hnonneg_sum
              rw [Real.sq_sqrt hnonneg_sum]
              ring
          _ = (L3 * |s - t|) ^ 2 := by ring
      have hL3_nonneg : 0 ≤ L3 := Real.sqrt_nonneg _
      have hnorm_le : ‖diff3‖ ≤ L3 * |s - t| :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL3_nonneg (abs_nonneg _))).1 hsq_le
      have hcoe : ((Real.toNNReal L3 : NNReal) : ℝ) = L3 := Real.coe_toNNReal L3 hL3_nonneg
      rw [hcoe]
      exact hnorm_le
    exact hLip.continuousOn.mono Set.Ico_subset_Icc_self
  · intro t ht
    have ht16 : t ∈ Set.Icc (0 : ℝ) (1 / 16) := Set.Ico_subset_Icc_self ht
    have hsum2 := summable_weight_natCast_pow_mul_quarter_pow 4 12
    let C2 : ℝ := Real.sqrt ((25 * ((2 + κ) ^ 4)) *
      ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)))
    have hrem : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 16),
        ‖inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s) -
            inclusion (by norm_num : (2 : ℝ) ≤ 3) (u t) -
            (s - t) • nonlocalTransportRHS κ α hα hα1 (u t)‖ ≤ C2 * |s - t| ^ 2 := by
      intro s hs
      have hs16 : s ∈ Set.Icc (0 : ℝ) (1 / 16) := Set.Ico_subset_Icc_self hs
      rw [hu_at hs16, hu_at ht16]
      let diff2 := inclusion (by norm_num : (2 : ℝ) ≤ 3) (uSinOne κ α hκ hs16) -
        inclusion (by norm_num : (2 : ℝ) ≤ 3) (uSinOne κ α hκ ht16) -
        (s - t) • nonlocalTransportRHS κ α hα hα1 (uSinOne κ α hκ ht16)
      have hdiff2_summ : Summable fun k : ℤ ↦ weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2 :=
        (hasSum_norm_sq diff2).summable
      have hsq_le : ‖diff2‖ ^ 2 ≤ (C2 * |s - t| ^ 2) ^ 2 := by
        rw [← (hasSum_norm_sq diff2).tsum_eq]
        have hterm_le : ∀ k : ℤ,
            weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2 ≤
              ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
          intro k
          dsimp [diff2]
          rw [coeff_sub, coeff_sub, coeff_real_smul, coeff_inclusion, coeff_inclusion,
            Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
            coeff_nonlocalTransportRHS_uSinOne hκ ht16 k]
          have hw_eq : weight (2 * 2) k = weight ((4 : ℕ) : ℝ) k := by norm_num
          rw [hw_eq]
          by_cases hk0 : k = 0
          · rw [hk0]
            simp [uSinOne, uSinOneCoeff]
          · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
            have hrem_norm : ‖(uSinOne κ α hκ hs16).coeff k - (uSinOne κ α hκ ht16).coeff k -
                ((s - t : ℝ) : ℂ) *
                  (if 0 < k then -Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ)
                   else Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ))‖ =
                |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                  (s - t) * wSinOneDeriv κ α k.natAbs t| := by
              change ‖uSinOneCoeff κ α s k - uSinOneCoeff κ α t k -
                ((s - t : ℝ) : ℂ) *
                  (if 0 < k then -Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ)
                   else Complex.I * ((wSinOneDeriv κ α k.natAbs t : ℝ) : ℂ))‖ = _
              unfold uSinOneCoeff
              simp only [hk0, ↓reduceIte]
              split_ifs
              · have hfac : -Complex.I * ↑(wSinOne κ α k.natAbs s) -
                    -Complex.I * ↑(wSinOne κ α k.natAbs t) -
                    ↑(s - t) * (-Complex.I * ↑(wSinOneDeriv κ α k.natAbs t)) =
                    -Complex.I * ↑(wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                      (s - t) * wSinOneDeriv κ α k.natAbs t) := by
                  push_cast
                  ring
                rw [hfac, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
              · have hfac : Complex.I * ↑(wSinOne κ α k.natAbs s) -
                    Complex.I * ↑(wSinOne κ α k.natAbs t) -
                    ↑(s - t) * (Complex.I * ↑(wSinOneDeriv κ α k.natAbs t)) =
                    Complex.I * ↑(wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                      (s - t) * wSinOneDeriv κ α k.natAbs t) := by
                  push_cast
                  ring
                rw [hfac, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
            simp only [hk0, ↓reduceIte]
            rw [hrem_norm]
            have hrem_k := abs_wSinOne_taylor_rem_le hκ hα1 hn hs16 ht16
            have hsq_k : |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                (s - t) * wSinOneDeriv κ α k.natAbs t| ^ 2 ≤
                ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                  (((k.natAbs : ℝ) ^ 12) * ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
              calc |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                    (s - t) * wSinOneDeriv κ α k.natAbs t| ^ 2
                  ≤ ((5 * ((2 + κ) ^ 2) * ((k.natAbs : ℝ) ^ 6) *
                      ((1 / 2 : ℝ) ^ (k.natAbs - 1))) * |s - t| ^ 2) ^ 2 := by gcongr
                _ = ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                      (((k.natAbs : ℝ) ^ 12) * (((1 / 2 : ℝ) ^ (k.natAbs - 1)) ^ 2)) := by ring
                _ = ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                      (((k.natAbs : ℝ) ^ 12) * ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by
                    have hq : ((1 / 2 : ℝ) ^ (k.natAbs - 1)) ^ 2 =
                        (1 / 4 : ℝ) ^ (k.natAbs - 1) := by
                      rw [pow_right_comm]
                      norm_num
                    rw [hq]
            calc weight ((4 : ℕ) : ℝ) k *
                  |wSinOne κ α k.natAbs s - wSinOne κ α k.natAbs t -
                    (s - t) * wSinOneDeriv κ α k.natAbs t| ^ 2
                ≤ weight ((4 : ℕ) : ℝ) k *
                    (((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                      (((k.natAbs : ℝ) ^ 12) * ((1 / 4 : ℝ) ^ (k.natAbs - 1)))) :=
                  mul_le_mul_of_nonneg_left hsq_k (weight_nonneg _ k)
              _ = ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                    (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) *
                      ((1 / 4 : ℝ) ^ (k.natAbs - 1))) := by ring
        calc ∑' k : ℤ, weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2
            ≤ ∑' k : ℤ, ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1))) :=
              hdiff2_summ.tsum_le_tsum hterm_le (hsum2.mul_left _)
          _ = ((25 * ((2 + κ) ^ 4)) * |s - t| ^ 4) *
                ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) *
                  ((1 / 4 : ℝ) ^ (k.natAbs - 1)) := tsum_mul_left
          _ = (C2 ^ 2) * |s - t| ^ 4 := by
              have hnonneg_sum : 0 ≤ (25 * ((2 + κ) ^ 4)) *
                  ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 12) *
                    ((1 / 4 : ℝ) ^ (k.natAbs - 1)) :=
                mul_nonneg (by positivity)
                  (tsum_nonneg fun k ↦ mul_nonneg
                    (mul_nonneg (weight_nonneg _ k) (by positivity)) (by positivity))
              dsimp [C2]
              rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) from rfl] at hnonneg_sum
              rw [Real.sq_sqrt hnonneg_sum]
              ring
          _ = (C2 * |s - t| ^ 2) ^ 2 := by ring
      have hC2_nonneg : 0 ≤ C2 := Real.sqrt_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC2_nonneg (sq_nonneg _))).1 hsq_le
    rw [hasDerivWithinAt_iff_isLittleO]
    have hbigO : (fun s : ℝ ↦
        inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s) -
          inclusion (by norm_num : (2 : ℝ) ≤ 3) (u t) -
          (s - t) • nonlocalTransportRHS κ α hα hα1 (u t)) =O[𝓝[Set.Ico 0 (1 / 16)] t]
        (fun s : ℝ ↦ |s - t| ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h1 := hrem s hs
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hlittleO : (fun s : ℝ ↦ |s - t| ^ 2) =o[𝓝[Set.Ico 0 (1 / 16)] t]
        (fun s : ℝ ↦ s - t) := by
      have h1 : (fun s : ℝ ↦ (s - t) ^ 2) =o[𝓝 t] (fun s : ℝ ↦ s - t) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        rw [Metric.eventually_nhds_iff]
        refine ⟨c, hc, fun s hs ↦ ?_⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using hs.le) (abs_nonneg _)
      refine (h1.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
      filter_upwards with s
      rw [sq_abs]
    exact hbigO.trans_isLittleO hlittleO
  · rw [hu0]
    exact sinOneInitialData_ne_zero

/-- Local existence and uniqueness of `IsLocalH3Solution` on the nonzero odd sine initial datum
`sinOneInitialData` (`φ(x) = 2 sin x`) for every `κ ≥ 0` and `0 < α ≤ 1`. -/
theorem exists_unique_isLocalH3Solution_sinOne (κ α : ℝ) (hκ : 0 ≤ κ) (hα : 0 < α) (hα1 : α ≤ 1) :
    (∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 sinOneInitialData (1 / 16) u ∧ u 0 ≠ 0) ∧
    (∀ {T₁ T₂ : ℝ} {u v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution κ α hα hα1 sinOneInitialData T₁ u →
      IsLocalH3Solution κ α hα hα1 sinOneInitialData T₂ v →
      ∀ t ∈ Set.Ico 0 (min T₁ T₂), u t = v t) :=
  ⟨exists_isLocalH3Solution_sinOne κ α hκ hα hα1,
    fun hu hv ↦ odd_local_h3_solution_unique hu hv isOddSineData_sinOneInitialData⟩

/-- Inviscid (`κ = 0`) finite-time `L²(-π, π]` blow-up on the constructed `H³` solution starting
from `sinOneInitialData` (`φ(x) = 2 sin x`): for every `t > 1 / 4`, the Catalan lower-bound
series diverges, and any `IsLocalH3Solution 0 α hα hα1 sinOneInitialData T u` satisfies
`T ≤ 1 / 4`. -/
theorem blowup_kappa_zero_sinOne {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (∀ t : ℝ, 1 / 4 < t → ∀ B : ℝ,
      ∃ N : ℕ, B < 4 * Real.pi *
        ∑ m ∈ Finset.range N,
          (((4 * t) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2) ∧
    (∀ {T : ℝ} {u : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution 0 α hα hα1 sinOneInitialData T u →
      T ≤ 1 / 4) := by
  have hdiv : ∀ t : ℝ, 1 / 4 < t → ∀ B : ℝ,
      ∃ N : ℕ, B < 4 * Real.pi *
        ∑ m ∈ Finset.range N,
          (((4 * t) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2 := by
    intro t ht B
    have ht0 : 0 < t := by linarith
    have h4t : 1 < 4 * t := by linarith
    let r : ℝ := (4 * t) ^ 2
    have hr : 1 < r := by dsimp [r]; nlinarith
    let η : ℝ := r - 1
    have hη : 0 < η := sub_pos.2 hr
    let c : ℝ := η ^ 7 / (((Nat.factorial 7 : ℕ) : ℝ) * (2 : ℝ) ^ 8)
    have hc : 0 < c := div_pos (pow_pos hη 7)
      (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos 7)) (by positivity))
    let B' : ℝ := max (B / (4 * Real.pi)) 0
    obtain ⟨K, hK⟩ := exists_nat_gt (B' / c + 14)
    let M : ℕ := max 14 K
    have hM7 : 7 ≤ M := by omega
    have hbin : (((M - 6 : ℕ) : ℝ) ^ 7) * η ^ 7 / ((Nat.factorial 7 : ℕ) : ℝ) ≤ r ^ M := by
      have h1 : ((Nat.choose M 7 : ℕ) : ℝ) * η ^ 7 ≤ r ^ M := by
        have hdecomp : r = η + 1 := by dsimp [η]; ring
        rw [hdecomp, add_pow]
        have hmem : 7 ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
        have hsingle := Finset.single_le_sum (f := fun i ↦ η ^ i * 1 ^ (M - i) * Nat.choose M i)
          (fun i _ ↦ by positivity) hmem
        simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle
      have hfact : (((M - 6 : ℕ) : ℝ) ^ 7) ≤
          ((Nat.choose M 7 : ℕ) : ℝ) * ((Nat.factorial 7 : ℕ) : ℝ) := by
        have hpow_desc : (M - 6) ^ 7 ≤ M.descFactorial 7 := by
          rw [Nat.descFactorial_eq_prod_range]
          calc (M - 6) ^ 7 = ∏ _ ∈ Finset.range 7, (M - 6) := by simp
            _ ≤ ∏ i ∈ Finset.range 7, (M - i) := by
                refine Finset.prod_le_prod fun i hi ↦ ?_
                rw [Finset.mem_range] at hi
                omega
        have hnat : (M - 6) ^ 7 ≤ Nat.choose M 7 * Nat.factorial 7 := by
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact hpow_desc
        exact_mod_cast hnat
      have hfact_pos : (0 : ℝ) < ((Nat.factorial 7 : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.factorial_pos 7)
      rw [div_le_iff₀ hfact_pos]
      calc (((M - 6 : ℕ) : ℝ) ^ 7) * η ^ 7
          ≤ (((Nat.choose M 7 : ℕ) : ℝ) * ((Nat.factorial 7 : ℕ) : ℝ)) * η ^ 7 := by gcongr
        _ = (((Nat.choose M 7 : ℕ) : ℝ) * η ^ 7) * ((Nat.factorial 7 : ℕ) : ℝ) := by ring
        _ ≤ r ^ M * ((Nat.factorial 7 : ℕ) : ℝ) := by gcongr
    have hden_le : (((M + 1) * (2 * M + 1) * (M + 1) : ℕ) : ℝ) ^ 2 ≤
        (2 : ℝ) ^ 8 * (((M - 6 : ℕ) : ℝ) ^ 6) := by
      have hnat : ((M + 1) * (2 * M + 1) * (M + 1)) ^ 2 ≤ 2 ^ 8 * (M - 6) ^ 6 := by
        have ha : M + 1 ≤ 2 * (M - 6) := by omega
        have hb : 2 * M + 1 ≤ 4 * (M - 6) := by omega
        calc ((M + 1) * (2 * M + 1) * (M + 1)) ^ 2
            ≤ ((2 * (M - 6)) * (4 * (M - 6)) * (2 * (M - 6))) ^ 2 := by gcongr
          _ = 2 ^ 8 * (M - 6) ^ 6 := by ring
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (((M + 1) * (2 * M + 1) * (M + 1) : ℕ) : ℝ) ^ 2 := by positivity
    have hM6_pos : (0 : ℝ) < ((M - 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 6)
    have hterm_ge : c * ((M - 6 : ℕ) : ℝ) ≤
        (((4 * t) ^ M) / (((M + 1) * (2 * M + 1) * (M + 1) : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, ← pow_right_comm]
      change c * ((M - 6 : ℕ) : ℝ) ≤ r ^ M /
        (((M + 1) * (2 * M + 1) * (M + 1) : ℕ) : ℝ) ^ 2
      rw [le_div_iff₀ hden_pos]
      calc (c * ((M - 6 : ℕ) : ℝ)) * (((M + 1) * (2 * M + 1) * (M + 1) : ℕ) : ℝ) ^ 2
          ≤ (c * ((M - 6 : ℕ) : ℝ)) * ((2 : ℝ) ^ 8 * (((M - 6 : ℕ) : ℝ) ^ 6)) := by gcongr
        _ = (((M - 6 : ℕ) : ℝ) ^ 7) * η ^ 7 / ((Nat.factorial 7 : ℕ) : ℝ) := by
            dsimp [c]
            field_simp
        _ ≤ r ^ M := hbin
    have hM_gt : B' < c * ((M - 6 : ℕ) : ℝ) := by
      have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 14 K
      have hsub : ((M - 6 : ℕ) : ℝ) = (M : ℝ) - 6 := Nat.cast_sub (by omega)
      have h1 : B' / c < ((M - 6 : ℕ) : ℝ) := by linarith
      rwa [div_lt_iff₀ hc, mul_comm] at h1
    refine ⟨M + 1, ?_⟩
    have hmemM : M ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_self M)
    have hsum_ge := Finset.single_le_sum
      (f := fun m : ℕ ↦ (((4 * t) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmemM
    have hgt_B' : B / (4 * Real.pi) <
        ∑ m ∈ Finset.range (M + 1),
          (((4 * t) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM_gt (hterm_ge.trans hsum_ge))
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hgt_B'
  refine ⟨hdiv, fun {T u} hu ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let t₀ : ℝ := (1 / 4 + T) / 2
  have ht₀_gt : 1 / 4 < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith
  have ht₀_pos : 0 ≤ t₀ := by linarith
  have ht₀_mem : t₀ ∈ Set.Ico 0 T := ⟨ht₀_pos, ht₀_lt⟩
  have hu_real := isRealProfile_of_isLocalH3Solution hu isOddSineData_sinOneInitialData
  have hu_odd := isOddProfile_of_isLocalH3Solution hu isOddSineData_sinOneInitialData
  have hamp_eq : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ico 0 T, modeAmp u n t = wSinOne 0 α n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn t ht
      rw [modeAmp_duhamel hu isOddSineData_sinOneInitialData hn ht]
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [← wSinOne_at_zero 0 α le_rfl, wSinOne_one, wSinOne_one]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [← wSinOne_at_zero 0 α (by omega : 1 ≤ m + 2), wSinOne_add_two, wSinOne_add_two]
        simp only [zero_mul, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
          zero_add]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hl_lt : l < m + 2 := (Finset.mem_Ico.1 hl).2
        have hm_ge : 1 ≤ m + 2 - l := by omega
        have hm_lt : m + 2 - l < m + 2 := by omega
        rw [ih l hl_lt hl_ge s hsT, ih (m + 2 - l) hm_lt hm_ge s hsT]
  let I : ℝ := ∫ x in -Real.pi..Real.pi,
    ‖toContinuousMap (2 * Real.pi) (by norm_num : (1 / 2 : ℝ) < 3) (u t₀) x‖ ^ 2
  obtain ⟨N, hN⟩ := hdiv t₀ ht₀_gt I
  have hpars := intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd
    (by norm_num : (1 / 2 : ℝ) < 3) (hu_real t₀ ht₀_mem) (hu_odd t₀ ht₀_mem)
  have hZ := (hasSum_norm_sq (inclusion (by norm_num : (0 : ℝ) ≤ 3) (u t₀))).summable
  have hnat : Summable fun m : ℕ ↦ ((Complex.I * (u t₀).coeff (m + 1)).re) ^ 2 := by
    have h1 : Summable fun k : ℤ ↦ ‖(u t₀).coeff k‖ ^ 2 := by
      refine hZ.congr fun k ↦ ?_
      rw [mul_zero, weight_zero_left, one_mul, coeff_inclusion]
    have h2 : Summable fun m : ℕ ↦ ‖(u t₀).coeff (((m + 1 : ℕ) : ℤ))‖ ^ 2 :=
      (summable_nat_add_iff 1).2 (h1.comp_injective Nat.cast_injective)
    refine h2.congr fun m ↦ ?_
    have hre : ‖(u t₀).coeff (((m + 1 : ℕ) : ℤ))‖ =
        ‖Complex.I * (u t₀).coeff (((m + 1 : ℕ) : ℤ))‖ := by simp
    rw [hre, I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile (hu_real t₀ ht₀_mem)
      (hu_odd t₀ ht₀_mem)]
    simp [Complex.norm_real]
  have hpartial := hnat.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hsum_le : ∑ m ∈ Finset.range N,
      (((4 * t₀) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2 ≤
      ∑ m ∈ Finset.range N, ((Complex.I * (u t₀).coeff (m + 1)).re) ^ 2 := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hcat_lb := catalan_mul_pow_le_wSinOne_zero_kappa α (m + 1) (by omega) t₀ ht₀_pos
    rw [Nat.add_sub_cancel] at hcat_lb
    have h4_lb := four_pow_le_catalan_mul m
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hden_pos : (0 : ℝ) < (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ) := by positivity
    have hw_eq : (Complex.I * (u t₀).coeff (m + 1)).re = wSinOne 0 α (m + 1) t₀ :=
      hamp_eq (m + 1) (by omega) t₀ ht₀_mem
    rw [hw_eq]
    have hterm : ((4 * t₀) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ) ≤
        wSinOne 0 α (m + 1) t₀ := by
      rw [div_le_iff₀ hden_pos, mul_pow]
      have hcast_den : (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ) =
          (((2 * m + 1) * (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      calc (4 : ℝ) ^ m * t₀ ^ m
          ≤ ((catalan m : ℝ) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ)) * t₀ ^ m := by gcongr
        _ = ((catalan m : ℝ) * t₀ ^ m) * (((2 * m + 1) * (m + 1) : ℕ) : ℝ) := by ring
        _ ≤ (((m + 1 : ℕ) : ℝ) * wSinOne 0 α (m + 1) t₀) *
              (((2 * m + 1) * (m + 1) : ℕ) : ℝ) := by gcongr
        _ = wSinOne 0 α (m + 1) t₀ * (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ) := by
              rw [hcast_den]
              ring
    gcongr
  have hbound : 4 * Real.pi * ∑ m ∈ Finset.range N,
      (((4 * t₀) ^ m) / (((m + 1) * (2 * m + 1) * (m + 1) : ℕ) : ℝ)) ^ 2 ≤ I := by
    dsimp [I]
    rw [hpars]
    exact mul_le_mul_of_nonneg_left (hsum_le.trans hpartial) (by positivity)
  linarith

end Papers.arxiv_2108_11741
