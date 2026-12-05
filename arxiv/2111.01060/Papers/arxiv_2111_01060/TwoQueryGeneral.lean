module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.TwoQueryClaim

import CslibFrontier.Probability.PMF.Uniform
import all Papers.arxiv_2111_01060.Defs
import all Papers.arxiv_2111_01060.Preliminaries

/-!
# Two-Query General Insdel LDC Exponential Lower Bounds (Section 3.2, Theorem 2)

This module proves Theorem 2 from Section 3.2 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
*Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions*
(`arXiv:2111.01060`), under standard Lean axioms: every binary $2$-query insdel LDC satisfies
$n \le C(\delta, \varepsilon) \log(2 m)$ and $m \ge \frac{1}{2}\exp(c_0(\delta, \varepsilon) n)$,
across the public-key (non-adaptive and adaptive), private-key (non-adaptive and adaptive), and
oblivious-channel-on-average (non-adaptive and adaptive) models.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryGeneralLogCoeff`,
  `Papers.arxiv_2111_01060.twoQueryGeneralExpRate`: Explicit positive logarithmic upper-bound
  coefficient $C(\delta, \varepsilon)$ and exponential lower-bound rate $c_0(\delta, \varepsilon)$.
* `Papers.arxiv_2111_01060.channel_eps_le_half`,
  `Papers.arxiv_2111_01060.channel_le_length`: Information-theoretic Fano upper bound
  $(1 - \mathcal{H}(1/2 + \varepsilon)) n \le m$ for channel-on-average LDCs.
* `Papers.arxiv_2111_01060.twoQueryGeneral_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_exp_lower_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_adaptive_exp_lower_bound`: Public-key bounds.
* `Papers.arxiv_2111_01060.twoQueryGeneral_privKey_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_privKey_exp_lower_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_privKey_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_privKey_adaptive_exp_lower_bound`: Private-key bounds.
* `Papers.arxiv_2111_01060.twoQueryGeneral_channel_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_channel_exp_lower_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_channel_adaptive_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryGeneral_channel_adaptive_exp_lower_bound`:
  Oblivious-channel-on-average bounds.

## Source correspondence

* Theorem 2 (`\label{thm:2QueryGeneralLowerBound}`, `intro.tex:77-80`, `2querylb.tex:266-282`) ↔
  `twoQueryGeneralLogCoeff`, `twoQueryGeneralExpRate`, `twoQueryGeneral_*`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Explicit constants for Theorem 2 -/

/-- Explicit logarithmic coefficient `C(δ, ε)` for the general 2-query insdel LDC upper bound
`n ≤ C(δ, ε) * Real.log (2 * m)`. -/
noncomputable def twoQueryGeneralLogCoeff (δ ε : ℝ) : ℝ :=
  max 0 (max
    (((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
      ((1 - binEntropy2 (1 / 2 + ε)) * Real.log 2))
    (8 / (twoQueryGamma δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)) * Real.log 2)))

/-- Explicit exponential rate `c₀(δ, ε) = (twoQueryGeneralLogCoeff δ ε)⁻¹` for the general 2-query
insdel LDC lower bound `Real.exp (c₀(δ, ε) * n) ≤ 2 * m`. -/
noncomputable def twoQueryGeneralExpRate (δ ε : ℝ) : ℝ :=
  (twoQueryGeneralLogCoeff δ ε)⁻¹

theorem twoQueryGeneralLogCoeff_nonneg (δ ε : ℝ) : 0 ≤ twoQueryGeneralLogCoeff δ ε :=
  le_max_left _ _

theorem twoQueryGeneralLogCoeff_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < twoQueryGeneralLogCoeff δ ε := by
  have hγ := twoQueryGamma_pos hδ0 hε0 hε1
  have hH4 :=
    one_sub_binEntropy2_half_add_pos (by linarith : 0 < ε / 4) (by linarith : ε / 4 ≤ 1 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 8 / (twoQueryGamma δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)) * Real.log 2) := by
    positivity
  exact lt_of_lt_of_le hpos ((le_max_right _ _).trans (le_max_right _ _))

theorem twoQueryGeneralExpRate_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < twoQueryGeneralExpRate δ ε :=
  inv_pos.mpr (twoQueryGeneralLogCoeff_pos hδ0 hε0 hε1)

private theorem one_sub_binEntropy2_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 - binEntropy2 (1 / 2 + ε) ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : 0 ≤ Real.binEntropy (1 / 2 + ε) :=
    Real.binEntropy_nonneg (by linarith) (by linarith)
  have hb2 : 0 ≤ binEntropy2 (1 / 2 + ε) := by
    rw [binEntropy2_def]
    exact div_nonneg hnn hlog2.le
  linarith

private theorem exp_lower_of_log_upper {n m : ℕ} {δ ε : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hlog : (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ))) :
    Real.exp (twoQueryGeneralExpRate δ ε * (n : ℝ)) ≤ 2 * (m : ℝ) := by
  have hC := twoQueryGeneralLogCoeff_pos hδ0 hε0 hε1
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hmul : twoQueryGeneralExpRate δ ε * (n : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    calc
      twoQueryGeneralExpRate δ ε * (n : ℝ)
        ≤ (twoQueryGeneralLogCoeff δ ε)⁻¹ *
            (twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hC.le)
      _ = Real.log (2 * (m : ℝ)) := inv_mul_cancel_left₀ hC.ne' _
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hm_pos)

/-! ### Channel-on-average parameter and Fano length bounds -/

/-- Any `(q, ε)` channel-on-average LDC with `1 ≤ n` automatically satisfies `ε ≤ 1 / 2`. -/
theorem channel_eps_le_half {q n m : ℕ} {ε : ℝ} {Ch : BoolChannel m}
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hn : 1 ≤ n) (hC : IsChannelLDCOnAverage q ε Ch C) :
    ε ≤ 1 / 2 := by
  obtain ⟨Dec, hDec⟩ := hC
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 := hDec i₀
  have hsum_Ch : ∀ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal = 1 := fun x ↦ by
    have hts := (Ch (C x)).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun y _ ↦ (Ch (C x)).apply_ne_top y), hts, ENNReal.toReal_one]
  have hle1 : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
      (Ch (C x) y).toReal * treeDecProb (Dec m i₀) y (x i₀) ≤ 1 := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
          (Ch (C x) y).toReal * treeDecProb (Dec m i₀) y (x i₀)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
              (treeDecProb_le_one _ _ _)) (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → Bool, (1 : ℝ) := by simp_rw [hsum_Ch]
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
          exact inv_mul_cancel₀ (by positivity)
  linarith

/-- Information-theoretic length bound for any `(q, ε)` channel-on-average LDC with `0 < ε`:
`(1 - binEntropy2 (1 / 2 + ε)) * n ≤ m` (in particular, `1 ≤ n` implies `1 ≤ m`). -/
theorem channel_le_length {q n m : ℕ} {ε : ℝ} {Ch : BoolChannel m}
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hε0 : 0 < ε) (hC : IsChannelLDCOnAverage q ε Ch C) :
    (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ) := by
  classical
  obtain ⟨Dec, hDec⟩ := hC
  have hdec_avg : ∀ i : Fin n, ∃ g : (Fin m → Bool) → Bool,
      1 / 2 + ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (Ch (C x) y).toReal * (if g y = x i then 1 else 0) := by
    intro i
    let μ := Dec m i
    let succ (t : QueryTree Bool Bool m q) : ℝ :=
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (Ch (C x) y).toReal * (if t.eval y = x i then 1 else 0)
    have hsucc_bnd : ∀ t, 0 ≤ succ t ∧ succ t ≤ 1 := fun t ↦ by
      have hsum_Ch : ∀ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal = 1 := fun x ↦ by
        have hts := (Ch (C x)).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun y _ ↦ (Ch (C x)).apply_ne_top y), hts, ENNReal.toReal_one]
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)),
        ?_⟩
      calc
        succ t ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
            (Ch (C x) y).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦
              mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
            (by positivity)
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → Bool, (1 : ℝ) := by simp_rw [hsum_Ch]
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
            exact inv_mul_cancel₀ (by positivity)
    have hsumm_mu : Summable fun t : QueryTree Bool Bool m q ↦ (μ t).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hts_mu : ∑' t : QueryTree Bool Bool m q, (μ t).toReal = 1 := by
      have hts := μ.tsum_coe
      rw [← ENNReal.tsum_toReal_eq (fun t ↦ μ.apply_ne_top t), hts, ENNReal.toReal_one]
    have hsumm_xy : ∀ (x : Fin n → Bool) (y : Fin m → Bool),
        Summable fun t : QueryTree Bool Bool m q ↦
          (μ t).toReal * ((Ch (C x) y).toReal * (if t.eval y = x i then 1 else 0)) := fun x y ↦
      hsumm_mu.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by
          by_cases h : t.eval y = x i
          · simp only [h, ↓reduceIte, mul_one]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
          · simp [h]))
    have hrew : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (Ch (C x) y).toReal * treeDecProb μ y (x i) =
        ∑' t : QueryTree Bool Bool m q, (μ t).toReal * succ t := by
      have hpt : ∀ (x : Fin n → Bool) (y : Fin m → Bool),
          (Ch (C x) y).toReal * treeDecProb μ y (x i) =
            ∑' t : QueryTree Bool Bool m q,
              (μ t).toReal * ((Ch (C x) y).toReal * (if t.eval y = x i then 1 else 0)) := by
        intro x y
        rw [treeDecProb_def, pmfEventProb_eq_toReal_tsum,
          ENNReal.tsum_toReal_eq (fun t ↦ by split_ifs <;> simp [μ.apply_ne_top t])]
        rw [← tsum_mul_left]
        refine tsum_congr fun t ↦ ?_
        by_cases h : t.eval y = x i <;> simp [h, mul_comm]
      simp_rw [hpt]
      have hinner : ∀ x : Fin n → Bool,
          (∑ y : Fin m → Bool, ∑' t : QueryTree Bool Bool m q,
            (μ t).toReal * ((Ch (C x) y).toReal * (if t.eval y = x i then 1 else 0))) =
          ∑' t : QueryTree Bool Bool m q, ∑ y : Fin m → Bool,
            (μ t).toReal * ((Ch (C x) y).toReal * (if t.eval y = x i then 1 else 0)) := fun x ↦
        (Summable.tsum_finsetSum fun y _ ↦ hsumm_xy x y).symm
      simp_rw [hinner]
      rw [← Summable.tsum_finsetSum (fun x _ ↦ summable_sum fun y _ ↦ hsumm_xy x y),
        ← tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      dsimp only [succ]
      simp_rw [← Finset.mul_sum]
      ring
    have hex_t : ∃ t : QueryTree Bool Bool m q, 1 / 2 + ε ≤ succ t := by
      by_contra hnot
      push Not at hnot
      have hsumm_lhs : Summable fun t : QueryTree Bool Bool m q ↦ (μ t).toReal * succ t :=
        hsumm_mu.of_nonneg_of_le
          (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (hsucc_bnd t).1)
          (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hsucc_bnd t).2)
      obtain ⟨t₀, ht₀⟩ := μ.support_nonempty
      have ht₀_pos : 0 < (μ t₀).toReal := ENNReal.toReal_pos ht₀ (μ.apply_ne_top t₀)
      have hlt := hsumm_lhs.tsum_lt_tsum
        (fun t ↦ mul_le_mul_of_nonneg_left (hnot t).le ENNReal.toReal_nonneg)
        (mul_lt_mul_of_pos_left (hnot t₀) ht₀_pos)
        (hsumm_mu.mul_right (1 / 2 + ε))
      rw [tsum_mul_right, hts_mu, one_mul, ← hrew] at hlt
      linarith [hDec i]
    obtain ⟨t, ht⟩ := hex_t
    exact ⟨t.eval, ht⟩
  let g : Fin n → (Fin m → Bool) → Bool := fun i ↦ Classical.choose (hdec_avg i)
  have hg_spec : ∀ i : Fin n,
      1 / 2 + ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (Ch (C x) y).toReal * (if g i y = x i then 1 else 0) :=
    fun i ↦ Classical.choose_spec (hdec_avg i)
  let ν : PMF ((Fin n → Bool) × (Fin m → Bool)) :=
    (uniformFintype (Fin n → Bool)).bind fun x ↦ (Ch (C x)).map fun y ↦ (x, y)
  have hν_val : ∀ x y, (ν (x, y)).toReal = ((2 : ℝ) ^ n)⁻¹ * (Ch (C x) y).toReal := fun x y ↦ by
    dsimp only [ν]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x' _ ↦
      ENNReal.mul_ne_top ((uniformFintype _).apply_ne_top x')
        (((Ch (C x')).map _).apply_ne_top _))]
    have hsingle : ∀ x' : Fin n → Bool, x' ≠ x →
        ((uniformFintype (Fin n → Bool) x') *
          ((Ch (C x')).map (fun y' ↦ (x', y')) (x, y))).toReal = 0 := fun x' hne ↦ by
      have h0 : (Ch (C x')).map (fun y' ↦ (x', y')) (x, y) = 0 := by
        rw [PMF.map_apply]; simp [hne.symm]
      simp [h0]
    rw [Finset.sum_eq_single x (fun x' _ hne ↦ hsingle x' hne)
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ x))), ENNReal.toReal_mul]
    congr 1
    · simp [Fintype.card_fin, Fintype.card_bool]
    · rw [PMF.map_apply]
      congr 1
      refine (tsum_congr fun y' ↦ ?_).trans (tsum_ite_eq y (Ch (C x)))
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy, Ne.symm hy]
  have hfst : ν.map Prod.fst = uniformFintype (Fin n → Bool) := by
    dsimp only [ν]
    rw [PMF.map_bind]
    have hconst : (fun x : Fin n → Bool ↦ ((Ch (C x)).map fun y ↦ (x, y)).map Prod.fst) =
        PMF.pure := by
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const (Ch (C x)) x
    rw [hconst, PMF.bind_pure]
  let T : Finset (Fin n) := Finset.univ
  have hunif : ν.map (fun z ↦ T.restrict z.1) = uniformFintype (T → Bool) := by
    have hcomp : ν.map (fun z ↦ T.restrict z.1) = (ν.map Prod.fst).map T.restrict := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hfst]
    exact Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict (π := fun _ ↦ Bool) T
  have hle := pmf_mul_card_le_logb_card ν Prod.fst Prod.snd
    T hε0.le hunif (fun i _ ↦ by
      refine ⟨g i, (hg_spec i).trans_eq ?_⟩
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hgy : g i y = x i <;> simp [hgy, hν_val])
  have hcard : (T.card : ℝ) = (n : ℝ) := by simp [T]
  have hlog : Real.logb 2 (Fintype.card (Fin m → Bool)) = (m : ℝ) := by
    simp [Real.logb_pow]
  rwa [hcard, hlog] at hle

/-! ### Common strip-counting proof of Theorem 2 (`thm:2QueryGeneralLowerBound`) -/

private theorem twoQueryGeneral_of_claim {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool))
    (hclaim : ∀ i : Fin n, ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ)) :
    (n : ℝ) ≤ (8 / (twoQueryGamma δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)) * Real.log 2)) *
      Real.log (2 * (m : ℝ)) := by
  classical
  let c := twoQueryGapConst ε
  let γ := twoQueryGamma δ ε
  let t := twoQueryNumStrips m ε
  have hc1 : 1 < c := one_lt_twoQueryGapConst hε0 hε1
  have hc2 : 2 < c := two_lt_twoQueryGapConst hε0 hε1
  have hγ_pos : 0 < γ := twoQueryGamma_pos hδ0 hε0 hε1
  have hH4 : 0 < 1 - binEntropy2 (1 / 2 + ε / 4) :=
    one_sub_binEntropy2_half_add_pos (by linarith : 0 < ε / 4) (by linarith : ε / 4 ≤ 1 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_pos : 1 ≤ t := twoQueryNumStrips_pos hm hε0 hε1
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_2m_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]; positivity
  let j : Fin n → Fin t := fun i ↦ Classical.choose (hclaim i)
  have hj_spec : ∀ i : Fin n,
      γ * (m : ℝ) * c ^ ((j i).1 + 1) ≤
        ((twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).card : ℝ) :=
    fun i ↦ Classical.choose_spec (hclaim i)
  have hsum_fib : (n : ℝ) =
      ∑ j₀ : Fin t, ((Finset.univ.filter fun i : Fin n ↦ j i = j₀).card : ℝ) := by
    have hnat : (Finset.univ : Finset (Fin n)).card =
        ∑ j₀ ∈ (Finset.univ : Finset (Fin t)),
          ((Finset.univ : Finset (Fin n)).filter fun i ↦ j i = j₀).card :=
      Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ (j i))
    simp only [Finset.card_univ, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hex_j0 : ∃ j₀ : Fin t,
      (n : ℝ) / (t : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ j i = j₀).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun j₀ _ ↦ hnot j₀
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hsum_fib] at hlt
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ ht_ne] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let I₀ := Finset.univ.filter fun i : Fin n ↦ j i = j₀
  let P := twoQueryStrip m c j₀.1
  have hcpow_pos : 0 < c ^ (j₀.1 + 1) := pow_pos (by linarith) _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlow : (n : ℝ) / (t : ℝ) * (γ * (m : ℝ) * c ^ (j₀.1 + 1)) ≤
      ∑ i : Fin n, ((P ∩ stdGoodSet C 2 ε i).card : ℝ) := by
    calc
      (n : ℝ) / (t : ℝ) * (γ * (m : ℝ) * c ^ (j₀.1 + 1))
        ≤ (I₀.card : ℝ) * (γ * (m : ℝ) * c ^ (j₀.1 + 1)) :=
          mul_le_mul_of_nonneg_right hj₀ (by positivity)
      _ = ∑ _i ∈ I₀, γ * (m : ℝ) * c ^ (j₀.1 + 1) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ I₀, ((P ∩ stdGoodSet C 2 ε i).card : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have heq : j i = j₀ := (Finset.mem_filter.mp hi).2
          have hs := hj_spec i
          rwa [heq] at hs
      _ ≤ ∑ i : Fin n, ((P ∩ stdGoodSet C 2 ε i).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I₀)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hswap : (∑ i : Fin n, ((P ∩ stdGoodSet C 2 ε i).card : ℝ)) =
      ∑ Q ∈ P, ((stdHeavyBitSet C 2 ε Q).card : ℝ) := by
    have hnat : ∑ i : Fin n, (P ∩ stdGoodSet C 2 ε i).card =
        ∑ Q ∈ P, (stdHeavyBitSet C 2 ε Q).card := by
      have h1 : ∀ i : Fin n, (P ∩ stdGoodSet C 2 ε i).card =
          ∑ Q ∈ P, if Q ∈ stdGoodSet C 2 ε i then 1 else 0 := fun i ↦ by
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      have h2 : ∀ Q ∈ P, (stdHeavyBitSet C 2 ε Q).card =
          ∑ i : Fin n, if Q ∈ stdGoodSet C 2 ε i then 1 else 0 := fun Q _ ↦ by
        have hset : stdHeavyBitSet C 2 ε Q =
            Finset.univ.filter fun i : Fin n ↦ Q ∈ stdGoodSet C 2 ε i := by
          ext i; simp [mem_heavyBitSet_iff]
        rw [hset, Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun Q hQ ↦ (h2 Q hQ).symm
    exact_mod_cast hnat
  have hup : (∑ Q ∈ P, ((stdHeavyBitSet C 2 ε Q).card : ℝ)) ≤
      (4 / (1 - binEntropy2 (1 / 2 + ε / 4))) * ((m : ℝ) * c ^ (j₀.1 + 1)) := by
    calc
      (∑ Q ∈ P, ((stdHeavyBitSet C 2 ε Q).card : ℝ))
        ≤ ∑ _Q ∈ P, (2 : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4)) :=
          Finset.sum_le_sum fun Q _ ↦ by
            simpa using card_stdHeavyBitSet_le C 2 hε0 Q
      _ = (P.card : ℝ) * ((2 : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) := by simp [nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ) * c ^ (j₀.1 + 1)) * ((2 : ℝ) / (1 - binEntropy2 (1 / 2 + ε / 4))) :=
          mul_le_mul_of_nonneg_right (card_twoQueryStrip_le m hc1 j₀.1) (by positivity)
      _ = (4 / (1 - binEntropy2 (1 / 2 + ε / 4))) * ((m : ℝ) * c ^ (j₀.1 + 1)) := by ring
  have hcomb : ((n : ℝ) / (t : ℝ) * γ) * ((m : ℝ) * c ^ (j₀.1 + 1)) ≤
      (4 / (1 - binEntropy2 (1 / 2 + ε / 4))) * ((m : ℝ) * c ^ (j₀.1 + 1)) := by
    have hle := hlow.trans (hswap ▸ hup)
    linarith
  have hcancel : (n : ℝ) / (t : ℝ) * γ ≤ 4 / (1 - binEntropy2 (1 / 2 + ε / 4)) :=
    le_of_mul_le_mul_right hcomb (mul_pos hm_pos hcpow_pos)
  have ht_posR : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_le_t : (n : ℝ) ≤ (4 / (γ * (1 - binEntropy2 (1 / 2 + ε / 4)))) * (t : ℝ) := by
    have h1 : (n : ℝ) / (t : ℝ) ≤ 4 / (γ * (1 - binEntropy2 (1 / 2 + ε / 4))) := by
      rw [le_div_iff₀ (mul_pos hγ_pos hH4)]
      rw [le_div_iff₀ hH4] at hcancel
      rwa [← mul_assoc]
    rwa [div_le_iff₀ ht_posR] at h1
  have ht_ub : (t : ℝ) ≤ (2 / Real.log 2) * Real.log (2 * (m : ℝ)) := by
    have hlogc : Real.log 2 < Real.log c := Real.log_lt_log (by norm_num) hc2
    have hlt_ceil : (t : ℝ) < Real.log (2 * (m : ℝ)) / Real.log c + 1 := by
      dsimp only [t, c]
      rw [twoQueryNumStrips_def]
      exact Nat.ceil_lt_add_one (div_nonneg hlog_2m_pos.le (hlog2.trans hlogc).le)
    have hdiv_le : Real.log (2 * (m : ℝ)) / Real.log c ≤ Real.log (2 * (m : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_left hlog_2m_pos.le hlog2 hlogc.le
    have h1_le : 1 ≤ Real.log (2 * (m : ℝ)) / Real.log 2 := by
      rw [one_le_div hlog2]
      exact Real.log_le_log (by norm_num) (by linarith)
    calc
      (t : ℝ) ≤ Real.log (2 * (m : ℝ)) / Real.log c + 1 := hlt_ceil.le
      _ ≤ Real.log (2 * (m : ℝ)) / Real.log 2 + Real.log (2 * (m : ℝ)) / Real.log 2 :=
          add_le_add hdiv_le h1_le
      _ = (2 / Real.log 2) * Real.log (2 * (m : ℝ)) := by ring
  calc
    (n : ℝ) ≤ (4 / (γ * (1 - binEntropy2 (1 / 2 + ε / 4)))) * (t : ℝ) := hn_le_t
    _ ≤ (4 / (γ * (1 - binEntropy2 (1 / 2 + ε / 4)))) *
          ((2 / Real.log 2) * Real.log (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_ub (by positivity)
    _ = (8 / (γ * (1 - binEntropy2 (1 / 2 + ε / 4)) * Real.log 2)) * Real.log (2 * (m : ℝ)) := by
        field_simp [hγ_pos.ne', hH4.ne', hlog2.ne']; ring

private theorem twoQueryGeneral_of_claim_le {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C : (Fin n → Bool) → (Fin m → Bool))
    (hclaim : ∀ i : Fin n, ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ)) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) := by
  have hgen := twoQueryGeneral_of_claim hm hδ0 hε0 hε1 C hclaim
  have hcoeff :
      8 / (twoQueryGamma δ ε * (1 - binEntropy2 (1 / 2 + ε / 4)) * Real.log 2) ≤
        twoQueryGeneralLogCoeff δ ε :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  exact hgen.trans (mul_le_mul_of_nonneg_right hcoeff hlog_pos)

private theorem twoQueryGeneral_small_m {n m : ℕ} {δ ε : ℝ} {M₀ : ℕ}
    (hM₀ : M₀ ≤ max 2 (twoQueryBadProbThresh δ (ε / 32)))
    (hm_lt : m < M₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnm : (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ)) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) := by
  have hden : 0 < 1 - binEntropy2 (1 / 2 + ε) := one_sub_binEntropy2_half_add_pos hε0 hε1
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · have hn0 : (n : ℝ) ≤ 0 := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n]
    have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
    simp [hn_eq]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hlog_le : Real.log 2 ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log (by norm_num) h2m
    have hm_le : (m : ℝ) ≤ ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) := by
      exact_mod_cast hm_lt.le.trans hM₀
    have hn_le : (n : ℝ) ≤
        ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) / (1 - binEntropy2 (1 / 2 + ε)) := by
      rw [le_div_iff₀ hden]; linarith
    have hcoeff_le :
        ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
          ((1 - binEntropy2 (1 / 2 + ε)) * Real.log 2) ≤
        twoQueryGeneralLogCoeff δ ε :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc
      (n : ℝ)
        ≤ (((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
            ((1 - binEntropy2 (1 / 2 + ε)) * Real.log 2)) * Real.log 2 := by
          have heq : (((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
              ((1 - binEntropy2 (1 / 2 + ε)) * Real.log 2)) * Real.log 2 =
              ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
                (1 - binEntropy2 (1 / 2 + ε)) := by
            field_simp [hlog2.ne', hden.ne']
          linarith
      _ ≤ (((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) /
            ((1 - binEntropy2 (1 / 2 + ε)) * Real.log 2)) * Real.log (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (hlog2.le.trans hlog_le)

/-! ### Theorem 2 (`thm:2QueryGeneralLowerBound`): public-key, private-key, and channel models -/

/-- **Theorem 2 (non-adaptive public-key, logarithmic form)** (`thm:2QueryGeneralLowerBound`,
`intro.tex:77-80`, `2querylb.tex:266-282`): every non-adaptive `(2, δ, ε)` binary insdel LDC with
`0 < δ` and `0 < ε` satisfies `n ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * m)`. -/
theorem twoQueryGeneral_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsNonAdaptiveInsdelLDC 2 δ ε C) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      exact mul_nonneg (twoQueryGeneralLogCoeff_nonneg δ ε) hlog
  · have hC_ad := hC.isInsdelLDC
    have hδ_lt : δ < 1 / 2 := hC_ad.delta_lt_half hn_pos hε0
    have hδ1 : δ ≤ 1 := by linarith
    have hε1 : ε ≤ 1 / 2 := hC_ad.eps_le_half hn_pos hδ0.le
    by_cases hm_big : max 2 (twoQueryBadProbThresh δ (ε / 4)) ≤ m
    · have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_big
      have hm_bad : twoQueryBadProbThresh δ (ε / 4) ≤ m := (le_max_right _ _).trans hm_big
      obtain ⟨Dec, hDec⟩ := hC
      have hclaim := claim_fraction_of_isNonAdaptiveInsdelLDC hm2 hδ0 hδ1 hε0 hε1 hm_bad hDec
      exact twoQueryGeneral_of_claim_le hm2 hδ0 hε0 hε1 C hclaim
    · have hm_lt : m < max 2 (twoQueryBadProbThresh δ (ε / 4)) := Nat.lt_of_not_ge hm_big
      have hM₀ : max 2 (twoQueryBadProbThresh δ (ε / 4)) ≤
          max 2 (twoQueryBadProbThresh δ (ε / 32)) :=
        max_le_max le_rfl (twoQueryBadProbThresh_anti (by positivity) (by linarith))
      have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hC_ad.le_length hδ0.le hε0
      have hden0 : 0 < 1 - binEntropy2 (1 / 2 + ε) := one_sub_binEntropy2_half_add_pos hε0 hε1
      have hden1 : 1 - binEntropy2 (1 / 2 + ε) ≤ 1 := one_sub_binEntropy2_le_one hε0 hε1
      have hnm : (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ) := by
        calc
          (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ 1 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hden1 (Nat.cast_nonneg n)
          _ = (n : ℝ) := one_mul _
          _ ≤ (m : ℝ) := hn_le_m
      exact twoQueryGeneral_small_m hM₀ hm_lt hε0 hε1 hnm

/-- **Theorem 2 (non-adaptive public-key, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ ε * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_exp_lower_bound {n m : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveInsdelLDC 2 δ ε C) :
    Real.exp (twoQueryGeneralExpRate δ ε * (n : ℝ)) ≤ 2 * (m : ℝ) := by
  have hC_ad := hC.isInsdelLDC
  have hm1 : 1 ≤ m := hn.trans (hC_ad.le_length hδ0.le hε0)
  have hε1 : ε ≤ 1 / 2 := hC_ad.eps_le_half hn hδ0.le
  exact exp_lower_of_log_upper hm1 hδ0 hε0 hε1 (twoQueryGeneral_upper_bound hδ0 hε0 hC)

/-- **Theorem 2 (adaptive public-key, logarithmic form)**:
`n ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * m)`. -/
theorem twoQueryGeneral_adaptive_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC 2 δ ε C) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * (m : ℝ)) :=
  twoQueryGeneral_upper_bound hδ0 (by positivity) (isNonAdaptiveInsdelLDC_of_isInsdelLDC_two hC)

/-- **Theorem 2 (adaptive public-key, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ (ε / 2) * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_adaptive_exp_lower_bound {n m : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsInsdelLDC 2 δ ε C) :
    Real.exp (twoQueryGeneralExpRate δ (ε / 2) * (n : ℝ)) ≤ 2 * (m : ℝ) :=
  twoQueryGeneral_exp_lower_bound hn hδ0 (by positivity)
    (isNonAdaptiveInsdelLDC_of_isInsdelLDC_two hC)

/-- **Theorem 2 (non-adaptive private-key, logarithmic form)** (`intro.tex:83-85`):
`n ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * m)` for any non-adaptive `(2, δ, ε)` private-key
insdel LDC with `0 < δ`, `0 < ε ≤ 1 / 2`, and `μ_err ≤ ε / 16`. -/
theorem twoQueryGeneral_privKey_upper_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    {S : NonAdaptivePrivKeyScheme Key Bool n m 2}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      exact mul_nonneg (twoQueryGeneralLogCoeff_nonneg δ ε) hlog
  · have hμ_half : μ_err < 1 / 2 := by linarith
    have hδ_lt : δ < 1 / 2 := privKey_delta_lt_half hn_pos hε0 hμ_half hS
    have hδ1 : δ ≤ 1 := by linarith
    by_cases hm_big : max 2 (twoQueryBadProbThresh δ (ε / 32)) ≤ m
    · have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_big
      have hm_bad : twoQueryBadProbThresh δ (ε / 32) ≤ m := (le_max_right _ _).trans hm_big
      obtain ⟨R, hR⟩ := claim_fraction_of_privKey hm2 hδ0 hδ1 hε0 hε1 hμ hm_bad hS
      exact twoQueryGeneral_of_claim_le hm2 hδ0 hε0 hε1 (S.enc R) hR
    · have hm_lt : m < max 2 (twoQueryBadProbThresh δ (ε / 32)) := Nat.lt_of_not_ge hm_big
      have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast privKey_le_length_of_lt_half hδ0.le hε0 hμ_half hS
      have hden1 : 1 - binEntropy2 (1 / 2 + ε) ≤ 1 := one_sub_binEntropy2_le_one hε0 hε1
      have hnm : (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ (m : ℝ) := by
        calc
          (1 - binEntropy2 (1 / 2 + ε)) * (n : ℝ) ≤ 1 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hden1 (Nat.cast_nonneg n)
          _ = (n : ℝ) := one_mul _
          _ ≤ (m : ℝ) := hn_le_m
      exact twoQueryGeneral_small_m le_rfl hm_lt hε0 hε1 hnm

/-- **Theorem 2 (non-adaptive private-key, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ ε * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_privKey_exp_lower_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    {S : NonAdaptivePrivKeyScheme Key Bool n m 2}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (twoQueryGeneralExpRate δ ε * (n : ℝ)) ≤ 2 * (m : ℝ) := by
  have hm1 : 1 ≤ m := hn.trans (privKey_le_length_of_lt_half hδ0.le hε0 (by linarith) hS)
  exact exp_lower_of_log_upper hm1 hδ0 hε0 hε1
    (twoQueryGeneral_privKey_upper_bound hδ0 hε0 hε1 hμ hS)

/-- **Theorem 2 (adaptive private-key, logarithmic form)**:
`n ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * m)`. -/
theorem twoQueryGeneral_privKey_adaptive_upper_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    {S : PrivKeyScheme Key Bool n m 2} (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * (m : ℝ)) := by
  obtain ⟨S_na, _, _, hS_na⟩ := isNonAdaptivePrivKey_of_privKey_two hS
  exact twoQueryGeneral_privKey_upper_bound hδ0 (by positivity) (by linarith) (by linarith) hS_na

/-- **Theorem 2 (adaptive private-key, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ (ε / 2) * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_privKey_adaptive_exp_lower_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    {S : PrivKeyScheme Key Bool n m 2} (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    Real.exp (twoQueryGeneralExpRate δ (ε / 2) * (n : ℝ)) ≤ 2 * (m : ℝ) := by
  obtain ⟨S_na, _, _, hS_na⟩ := isNonAdaptivePrivKey_of_privKey_two hS
  exact twoQueryGeneral_privKey_exp_lower_bound hn hδ0 (by positivity) (by linarith) (by linarith)
    hS_na

/-- **Theorem 2 (non-adaptive oblivious-channel-on-average, logarithmic form)**
(`intro.tex:202-234`): every code `C` that is non-adaptively `(2, ε)`-locally decodable on average
for `obliviousDelChannel (twoQueryDelPMF m _ _)` satisfies
`n ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * m)`. -/
theorem twoQueryGeneral_channel_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveChannelLDCOnAverage 2 ε (obliviousDelChannel (twoQueryDelPMF m hδ0.le hδ1))
      C) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ ε * Real.log (2 * (m : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      exact mul_nonneg (twoQueryGeneralLogCoeff_nonneg δ ε) hlog
  · have hC_ad := hC.isChannelLDCOnAverage
    have hε1 : ε ≤ 1 / 2 := channel_eps_le_half hn_pos hC_ad
    by_cases hm_big : max 2 (twoQueryBadProbThresh δ (ε / 8)) ≤ m
    · have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_big
      have hm_bad : twoQueryBadProbThresh δ (ε / 8) ≤ m := (le_max_right _ _).trans hm_big
      obtain ⟨Dec, hDec⟩ := hC
      have hclaim := claim_fraction_of_channel hm2 hδ0 hδ1 hε0 hε1 hm_bad hDec
      exact twoQueryGeneral_of_claim_le hm2 hδ0 hε0 hε1 C hclaim
    · have hm_lt : m < max 2 (twoQueryBadProbThresh δ (ε / 8)) := Nat.lt_of_not_ge hm_big
      have hM₀ : max 2 (twoQueryBadProbThresh δ (ε / 8)) ≤
          max 2 (twoQueryBadProbThresh δ (ε / 32)) :=
        max_le_max le_rfl (twoQueryBadProbThresh_anti (by positivity) (by linarith))
      exact twoQueryGeneral_small_m hM₀ hm_lt hε0 hε1 (channel_le_length hε0 hC_ad)

/-- **Theorem 2 (non-adaptive oblivious-channel-on-average, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ ε * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_channel_exp_lower_bound {n m : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveChannelLDCOnAverage 2 ε (obliviousDelChannel (twoQueryDelPMF m hδ0.le hδ1))
      C) :
    Real.exp (twoQueryGeneralExpRate δ ε * (n : ℝ)) ≤ 2 * (m : ℝ) := by
  have hC_ad := hC.isChannelLDCOnAverage
  have hε1 : ε ≤ 1 / 2 := channel_eps_le_half hn hC_ad
  have hlen := channel_le_length hε0 hC_ad
  have hden := one_sub_binEntropy2_half_add_pos hε0 hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hden hn_pos) hlen
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp at hm_pos
  exact exp_lower_of_log_upper hm1 hδ0 hε0 hε1
    (twoQueryGeneral_channel_upper_bound hδ0 hδ1 hε0 hC)

/-- **Theorem 2 (adaptive oblivious-channel-on-average, logarithmic form)**:
`n ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * m)`. -/
theorem twoQueryGeneral_channel_adaptive_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsChannelLDCOnAverage 2 ε (obliviousDelChannel (twoQueryDelPMF m hδ0.le hδ1)) C) :
    (n : ℝ) ≤ twoQueryGeneralLogCoeff δ (ε / 2) * Real.log (2 * (m : ℝ)) :=
  twoQueryGeneral_channel_upper_bound hδ0 hδ1 (by positivity)
    (isNonAdaptiveChannel_of_channel_two hC)

/-- **Theorem 2 (adaptive oblivious-channel-on-average, exponential form)**:
`Real.exp (twoQueryGeneralExpRate δ (ε / 2) * n) ≤ 2 * m` for `1 ≤ n`. -/
theorem twoQueryGeneral_channel_adaptive_exp_lower_bound {n m : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsChannelLDCOnAverage 2 ε (obliviousDelChannel (twoQueryDelPMF m hδ0.le hδ1)) C) :
    Real.exp (twoQueryGeneralExpRate δ (ε / 2) * (n : ℝ)) ≤ 2 * (m : ℝ) :=
  twoQueryGeneral_channel_exp_lower_bound hn hδ0 hδ1 (by positivity)
    (isNonAdaptiveChannel_of_channel_two hC)

end Papers.arxiv_2111_01060
