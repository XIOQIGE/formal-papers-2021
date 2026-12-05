module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02731.NegativeRegimeLimits
public import Papers.arxiv_2111_02731.PositiveRegimeLimits

/-!
# Negative-Regime Main Weak Limits (`arXiv:2111.02731v1`, Section 2, Theorems 1 (ii) & 3 (ii))

This module completes the negative-regime ($\alpha < 0$, $z < 0$) limit theorems of Dolera and
Favaro (`arXiv:2111.02731v1`, Section 2):

1. **NB-CPSM normalizer shift asymptotic (`tendsto_nbNormalizer_sub_div_nbNormalizer`,
   `main.tex` line 343)**:
   $$\lim_{n \to \infty} n^d
     \frac{\sum_{j=0}^{n-d} \mathscr{C}(n - d, j; \alpha) z^j}
          {\sum_{j=0}^{n} \mathscr{C}(n, j; \alpha) z^j} = 1.$$
2. **EP-SM negative-regime block count limit (`epBlockCount_neg_expected_deficit`,
   `tendsto_epBlockCount_neg`)**:
   for fixed $m \ge 1$, $K_n(\alpha, -m\alpha) \stackrel{w}{\longrightarrow} m$ as $n \to \infty$.
3. **Theorem 1 (ii) & Theorem 3 (ii)
   (`tendsto_nbBlockCount_div_rpow_neg`, `tendsto_nbCoord_neg`)**:
   - Combining Theorem 2 (ii) (`nbSamplingProb_eq_tsum_epSamplingProb`) with `\label{eq_teo4}`
     (`tendsto_tildeXMeasure_div_rpow`) and `\label{limit_k_neg}` (`tendsto_epBlockCount_neg`),
     $$\frac{K(\alpha, z, n)}{n^{-\alpha/(1-\alpha)}}
       \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1/(1-\alpha)}}{-\alpha}.$$
   - By falling-factorial moments and Carleman determinacy of the Poisson distribution,
     $$M_{r+1}(\alpha, z, n) \stackrel{w}{\longrightarrow}
       P_{\alpha (1-\alpha)_{(r)} z / (r+1)!}.$$
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

@[expose] public section

/-! ### 1. NB-CPSM Normalizer Shift Asymptotic (`main.tex` line 343) -/

private lemma ascPochhammer_eval_add_eq_mul_prod (a : ℝ) (k d : ℕ) :
    (ascPochhammer ℝ (k + d)).eval a =
      (ascPochhammer ℝ k).eval a *
        ∏ j ∈ Finset.range d, (a + (k : ℝ) + (j : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ih, Finset.prod_range_succ, Nat.cast_add]
    ring

private lemma negRegimeWeight_sub_div_negRegimeWeight {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ)
    {n d m : ℕ} (hd : d ≤ n) (hm : 1 ≤ m) :
    negRegimeWeight σ ζ (n - d) m / negRegimeWeight σ ζ n m =
      (∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ)))⁻¹ := by
  have hw_pos : 0 < negRegimeWeight σ ζ n m := negRegimeWeight_pos hσ hζ n hm
  rw [negRegimeWeight_def, ite_eq_left hm, negRegimeWeight_def, ite_eq_left hm]
  have hpref_ne : ζ ^ m / (m ! : ℝ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact div_ne_zero (pow_ne_zero m hζ.ne') hm_pos.ne'
  have hsplit := ascPochhammer_eval_add_eq_mul_prod ((m : ℝ) * σ) (n - d) d
  rw [Nat.sub_add_cancel hd] at hsplit
  have hpoch_nd_ne : (ascPochhammer ℝ (n - d)).eval ((m : ℝ) * σ) ≠ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : 0 < (m : ℝ) * σ := mul_pos hm_pos hσ
    induction (n - d) with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (by positivity)
  have hprod_ne :
      (∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [hsplit]
  field_simp [hpref_ne, hpoch_nd_ne, hprod_ne]

private lemma prod_range_le_pow {d : ℕ} {a : ℕ → ℝ} {b : ℝ} (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b)
    (hab : ∀ j, j < d → a j ≤ b) :
    ∏ j ∈ Finset.range d, a j ≤ b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul (ih fun j hj ↦ hab j (by omega)) (hab d (by omega)) (ha d) (pow_nonneg hb d)

private lemma pow_le_prod_range {d : ℕ} {a : ℝ} {b : ℕ → ℝ} (ha : 0 ≤ a)
    (hab : ∀ j, j < d → a ≤ b j) :
    a ^ d ≤ ∏ j ∈ Finset.range d, b j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul (ih fun j hj ↦ hab j (by omega)) (hab d (by omega)) ha
      (Finset.prod_nonneg fun j hj ↦ ha.trans (hab j (by have := Finset.mem_range.mp hj; omega)))

private lemma nbNormalizer_sub_div_sandwich {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {d n : ℕ} (hn : d + 1 ≤ n) :
    let γ : ℝ := -α / (1 - α)
    let c : ℝ := (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) + 1
    let L : ℝ := ((n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ))) ^ d
    let U : ℝ := ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ d
    let T : ℝ := (tildeXMeasure α z n).real {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)}
    L * (1 - T) ≤ (n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n) ∧
      (n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n) ≤
        U + ((d + 1 : ℝ) ^ d) * T := by
  intro γ c L U T
  set σ : ℝ := -α
  set ζ : ℝ := -z
  have hσ : 0 < σ := neg_pos.mpr hα
  have hζ : 0 < ζ := neg_pos.mpr hz
  have hnd1 : 1 ≤ n - d := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by
    have haz : 0 < α * z := mul_pos_of_neg_of_neg hα hz
    have hna : 0 < -α := neg_pos.mpr hα
    dsimp only [c]
    positivity
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hB_pos : 0 < nbNormalizer α z n := nbNormalizer_pos_of_neg hα hz hn1
  have hBnd_pos : 0 < nbNormalizer α z (n - d) := nbNormalizer_pos_of_neg hα hz hnd1
  let w : ℕ → ℝ := fun m ↦
    if 1 ≤ m then
      ∏ j ∈ Finset.range d,
        ((n : ℝ) / ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ)))
    else 0
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := by
    intro m
    dsimp only [w]
    split_ifs with hm
    · refine Finset.prod_nonneg fun j _ ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    · exact le_rfl
  have hrep :
      (n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n) =
        ∑' m : ℕ, tildeXPMF α z n m * w m := by
    have hhs := (hasSum_tildeXPMF hα hz hnd1).mul_left
      ((n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n))
    rw [mul_one] at hhs
    rw [← hhs.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : 1 ≤ m
    · dsimp only [w]
      rw [ite_eq_left hm, tildeXPMF_eq_negRegimeWeight_div hα (z := z) hnd1 m,
        tildeXPMF_eq_negRegimeWeight_div hα (z := z) hn1 m]
      have hrat := negRegimeWeight_sub_div_negRegimeWeight hσ hζ (by omega : d ≤ n) hm
      have hw_n_pos : 0 < negRegimeWeight σ ζ n m := negRegimeWeight_pos hσ hζ n hm
      have hw_nd_eq :
          negRegimeWeight σ ζ (n - d) m =
            negRegimeWeight σ ζ n m *
              (∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ)))⁻¹ := by
        rw [← hrat, mul_div_cancel₀ _ hw_n_pos.ne']
      rw [hw_nd_eq, ← Finset.prod_inv_distrib]
      have hprod_rew :
          (n : ℝ) ^ d *
              ∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))⁻¹ =
            ∏ j ∈ Finset.range d,
              ((n : ℝ) / ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))) := by
        have hd_card : (n : ℝ) ^ d = ∏ _ ∈ Finset.range d, (n : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hd_card, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [div_eq_mul_inv]
      have hB_ne := hB_pos.ne'
      have hBnd_ne := hBnd_pos.ne'
      calc
        (n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n) *
            ((Real.exp z / nbNormalizer α z (n - d)) *
              (negRegimeWeight σ ζ n m *
                ∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))⁻¹))
          = ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m) *
              ((n : ℝ) ^ d *
                ∏ j ∈ Finset.range d, ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))⁻¹) := by
              field_simp [hB_ne, hBnd_ne]
        _ = ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m) *
              ∏ j ∈ Finset.range d,
                ((n : ℝ) / ((m : ℝ) * σ + ((n - d : ℕ) : ℝ) + (j : ℝ))) := by
              rw [hprod_rew]
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [tildeXPMF_zero, w]
  have hw_le_U : ∀ m : ℕ, w m ≤ U := by
    intro m
    dsimp only [w, U]
    split_ifs with hm
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      refine prod_range_le_pow
        (fun j ↦ div_nonneg hn_pos.le (by dsimp only [σ]; positivity))
        (div_nonneg hn_pos.le hnd_pos.le) fun j _ ↦ ?_
      refine div_le_div_of_nonneg_left hn_pos.le hnd_pos ?_
      have h1 : 0 ≤ (m : ℝ) * σ := by positivity
      have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · exact pow_nonneg (div_nonneg hn_pos.le hnd_pos.le) d
  have hL_le_w : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c * (n : ℝ) ^ γ → L ≤ w m := by
    intro m hm hmc
    dsimp only [w, L]
    rw [ite_eq_left hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    refine pow_le_prod_range (by positivity) fun j hj ↦ ?_
    refine div_le_div_of_nonneg_left hn_pos.le (by dsimp only [σ]; positivity) ?_
    have h1 : (m : ℝ) * σ ≤ c * (n : ℝ) ^ γ * σ := mul_le_mul_of_nonneg_right hmc hσ.le
    have h2 : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have h3 : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hj.le
    dsimp only [σ]
    linarith
  have hU_le_pow : U ≤ (d + 1 : ℝ) ^ d := by
    dsimp only [U]
    refine pow_le_pow_left₀ (div_nonneg hn_pos.le hnd_pos.le) ?_ d
    rw [div_le_iff₀ hnd_pos]
    have h1 : (1 : ℝ) ≤ ((n - d : ℕ) : ℝ) := Nat.one_le_cast.mpr hnd1
    have hcast : ((n - d : ℕ) : ℝ) + (d : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : d ≤ n)
    nlinarith
  have hsumm_tw : Summable (fun m : ℕ ↦ tildeXPMF α z n m * w m) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (tildeXPMF_nonneg hα hz hn1 m) (hw_nn m))
      (fun m ↦ mul_le_mul_of_nonneg_left (hw_le_U m) (tildeXPMF_nonneg hα hz hn1 m))
      ((hasSum_tildeXPMF hα hz hn1).summable.mul_right U)
  let S : Set ℕ := {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}
  have htail_eq : T = ∑' m : ℕ, S.indicator (tildeXPMF α z n) m := by
    dsimp only [T]
    rw [measureReal_def, tildeXMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
    have hterm : ∀ m : ℕ,
        (ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m) S =
          ENNReal.ofReal (S.indicator (tildeXPMF α z n) m) := by
      intro m
      by_cases hm : m ∈ S
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem hm]
    rw [tsum_congr hterm]
    have hsumm := (hasSum_tildeXPMF hα hz hn1).summable.indicator S
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun m ↦
        indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m)]
  have hsumm_ind := (hasSum_tildeXPMF hα hz hn1).summable.indicator S
  constructor
  · rw [hrep, htail_eq]
    have hsumm_lhs :
        Summable (fun m : ℕ ↦
          L * (tildeXPMF α z n m - S.indicator (tildeXPMF α z n) m)) :=
      ((hasSum_tildeXPMF hα hz hn1).summable.sub hsumm_ind).mul_left L
    have hlow_id :
        L * (1 - ∑' m : ℕ, S.indicator (tildeXPMF α z n) m) =
          ∑' m : ℕ,
            L * (tildeXPMF α z n m - S.indicator (tildeXPMF α z n) m) := by
      rw [tsum_mul_left, (hasSum_tildeXPMF hα hz hn1).summable.tsum_sub hsumm_ind,
        (hasSum_tildeXPMF hα hz hn1).tsum_eq]
    rw [hlow_id]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_lhs hsumm_tw
    by_cases hm0 : m = 0
    · subst hm0
      have hind0 : S.indicator (tildeXPMF α z n) 0 = 0 :=
        Set.indicator_apply_eq_zero.mpr fun _ ↦ tildeXPMF_zero α z n
      simp [hind0, tildeXPMF_zero]
    · have hm1 : 1 ≤ m := by omega
      rcases lt_or_ge (m : ℝ) (c * (n : ℝ) ^ γ) with hlt | hge
      · have hnot : m ∉ S := not_le.mpr hlt
        rw [indicator_of_notMem hnot, sub_zero, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hL_le_w m hm1 hlt.le)
          (tildeXPMF_nonneg hα hz hn1 m)
      · have hmem : m ∈ S := hge
        rw [indicator_of_mem hmem, sub_self, mul_zero]
        exact mul_nonneg (tildeXPMF_nonneg hα hz hn1 m) (hw_nn m)
  · rw [hrep, htail_eq]
    have hsumm_rhs :
        Summable (fun m : ℕ ↦
          U * tildeXPMF α z n m +
            ((d + 1 : ℝ) ^ d) * S.indicator (tildeXPMF α z n) m) :=
      ((hasSum_tildeXPMF hα hz hn1).summable.mul_left U).add
        (hsumm_ind.mul_left ((d + 1 : ℝ) ^ d))
    have hhigh_id :
        U + ((d + 1 : ℝ) ^ d) * ∑' m : ℕ, S.indicator (tildeXPMF α z n) m =
          ∑' m : ℕ,
            (U * tildeXPMF α z n m +
              ((d + 1 : ℝ) ^ d) * S.indicator (tildeXPMF α z n) m) := by
      rw [((hasSum_tildeXPMF hα hz hn1).summable.mul_left U).tsum_add
          (hsumm_ind.mul_left ((d + 1 : ℝ) ^ d)),
        tsum_mul_left, tsum_mul_left, (hasSum_tildeXPMF hα hz hn1).tsum_eq, mul_one]
    rw [hhigh_id]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_tw hsumm_rhs
    by_cases hm : m ∈ S
    · rw [indicator_of_mem hm]
      have h1 : tildeXPMF α z n m * w m ≤
          tildeXPMF α z n m * ((d + 1 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left ((hw_le_U m).trans hU_le_pow)
          (tildeXPMF_nonneg hα hz hn1 m)
      have h2 : 0 ≤ U * tildeXPMF α z n m :=
        mul_nonneg (pow_nonneg (div_nonneg hn_pos.le hnd_pos.le) d)
          (tildeXPMF_nonneg hα hz hn1 m)
      linarith
    · rw [indicator_of_notMem hm, mul_zero, add_zero, mul_comm U]
      exact mul_le_mul_of_nonneg_left (hw_le_U m) (tildeXPMF_nonneg hα hz hn1 m)

/-- **Normalizer shift asymptotic** (`main.tex` line 343): for $\alpha < 0$, $z < 0$, and every
$d \in \mathbb{N}$,
$$\lim_{n \to \infty} n^d
  \frac{\sum_{j=0}^{n-d} \mathscr{C}(n - d, j; \alpha) z^j}
       {\sum_{j=0}^{n} \mathscr{C}(n, j; \alpha) z^j} = 1.$$ -/
theorem tendsto_nbNormalizer_sub_div_nbNormalizer {α z : ℝ} (hα : α < 0) (hz : z < 0) (d : ℕ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n))
      atTop (𝓝 1) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_neg hα hz hn).ne'
    simp [hB_ne]
  set σ : ℝ := -α
  have hσ : 0 < σ := neg_pos.mpr hα
  set γ : ℝ := -α / (1 - α)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h1 : 0 < -α := neg_pos.mpr hα
    have h2 : 0 < 1 - α := by linarith
    positivity
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one (by linarith)]
    linarith
  set c : ℝ := (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) + 1
  have hc_pos : 0 < c := by
    have haz : 0 < α * z := mul_pos_of_neg_of_neg hα hz
    have hna : 0 < -α := neg_pos.mpr hα
    dsimp only [c]
    positivity
  have hc_gt : (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) < c := by dsimp only [c]; linarith
  have hL_lim :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ))) ^ d)
        atTop (𝓝 1) := by
    have hbase :
        Tendsto (fun n : ℕ ↦
          (n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ))) atTop (𝓝 1) := by
      have hsub_zero :
          Tendsto (fun n : ℕ ↦
            1 - (n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ)))
            atTop (𝓝 0) := by
        have hdom :
            Tendsto (fun n : ℕ ↦ (c * σ) * (n : ℝ) ^ (γ - 1) + (d : ℝ) / (n : ℝ))
              atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (c * σ) * (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
            have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp
              tendsto_natCast_atTop_atTop
            have h0' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) :=
              h0.congr fun n ↦ by simp only [Function.comp_apply, neg_neg]
            simpa using h0'.const_mul (c * σ)
          have h2 : Tendsto (fun n : ℕ ↦ (d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using h1.add h2
        refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hdom
        · rw [sub_nonneg, div_le_one (by positivity)]
          have h1 : 0 ≤ c * (n : ℝ) ^ γ * (-α) := by positivity
          have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith
        · filter_upwards [eventually_ge_atTop (d + 1)] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hden_pos : 0 < c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ) := by positivity
          have hdiff :
              1 - (n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ)) =
                (c * σ * (n : ℝ) ^ γ + (d : ℝ)) /
                  (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ)) := by
            have h1 :
                (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ)) - (n : ℝ) =
                  c * σ * (n : ℝ) ^ γ + (d : ℝ) := by
              dsimp only [σ]
              ring
            rw [← h1, sub_div, div_self hden_pos.ne']
          rw [hdiff]
          have hden_ge : (n : ℝ) ≤ c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ) := by
            have h1 : 0 ≤ c * (n : ℝ) ^ γ * (-α) := by positivity
            have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            linarith
          calc
            (c * σ * (n : ℝ) ^ γ + (d : ℝ)) /
                (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ))
              ≤ (c * σ * (n : ℝ) ^ γ + (d : ℝ)) / (n : ℝ) :=
                div_le_div₀ (by positivity) le_rfl hn_pos hden_ge
            _ = (c * σ) * (n : ℝ) ^ (γ - 1) + (d : ℝ) / (n : ℝ) := by
                rw [add_div, mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
      simpa using h1
    simpa using hbase.pow d
  have hsub_nat : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d, fun n hn ↦ by omega⟩
  have hU_lim :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ d) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - d : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub :
          Tendsto (fun n : ℕ ↦ 1 + (d : ℝ) / ((n - d : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hden : Tendsto (fun n : ℕ ↦ ((n - d : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hsub_nat
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop hden)
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (d + 1)] with n hn
      have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((n - d : ℕ) : ℝ) + (d : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : d ≤ n)
      field_simp [hnd_pos.ne']
      linarith
    simpa using hbase.pow d
  have htail :
      Tendsto (fun n : ℕ ↦
        (tildeXMeasure α z n).real {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)}) atTop (𝓝 0) :=
    tendsto_tildeXMeasure_upper_tail hα hz hc_gt
  have hlow_seq :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (c * (n : ℝ) ^ γ * (-α) + (n : ℝ) + (d : ℝ))) ^ d *
          (1 - (tildeXMeasure α z n).real
            {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)})) atTop (𝓝 1) := by
    simpa using hL_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub htail)
  have hhigh_seq :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n - d : ℕ) : ℝ)) ^ d +
          ((d + 1 : ℝ) ^ d) * (tildeXMeasure α z n).real
            {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)}) atTop (𝓝 1) := by
    simpa using hU_lim.add (htail.const_mul ((d + 1 : ℝ) ^ d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_seq hhigh_seq ?_ ?_
  · filter_upwards [eventually_ge_atTop (d + 1)] with n hn
    exact (nbNormalizer_sub_div_sandwich hα hz hn).1
  · filter_upwards [eventually_ge_atTop (d + 1)] with n hn
    exact (nbNormalizer_sub_div_sandwich hα hz hn).2

/-! ### 2. EP-SM Negative-Regime Block Count Limit -/

private lemma sub_mul_epAscendingProd_neg (α : ℝ) (m k : ℕ) :
    ((m : ℝ) - (k : ℝ)) * epAscendingProd α (-(m : ℝ) * α) k =
      (m : ℝ) * epAscendingProd α (-((m - 1 : ℕ) : ℝ) * α) k := by
  have hprod_eq : ∀ j : ℕ,
      epAscendingProd α (-(j : ℝ) * α) k =
        (-α) ^ k * ∏ i ∈ Finset.range k, ((j : ℝ) - (i : ℝ)) := by
    intro j
    rw [epAscendingProd_def]
    have hcard : (-α) ^ k = ∏ _ ∈ Finset.range k, (-α) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod_eq m, hprod_eq (m - 1)]
  clear hprod_eq
  cases m with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.prod_range_succ']
      simp
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    have hshift :
        ((m : ℝ) + 1 - (k : ℝ)) * ∏ i ∈ Finset.range k, ((m : ℝ) + 1 - (i : ℝ)) =
          ((m : ℝ) + 1) * ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_succ]
        calc
          ((m : ℝ) + 1 - ((k : ℝ) + 1)) *
              ((∏ i ∈ Finset.range k, ((m : ℝ) + 1 - (i : ℝ))) * ((m : ℝ) + 1 - (k : ℝ)))
            = ((m : ℝ) + 1 - ((k : ℝ) + 1)) *
                (((m : ℝ) + 1 - (k : ℝ)) *
                  ∏ i ∈ Finset.range k, ((m : ℝ) + 1 - (i : ℝ))) := by ring
          _ = ((m : ℝ) + 1 - ((k : ℝ) + 1)) *
                (((m : ℝ) + 1) * ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) := by rw [ih]
          _ = ((m : ℝ) + 1) *
                ((∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) * ((m : ℝ) - (k : ℝ))) := by ring
    calc
      ((m : ℝ) + 1 - (k : ℝ)) * ((-α) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 1 - (i : ℝ)))
        = (-α) ^ k *
            (((m : ℝ) + 1 - (k : ℝ)) * ∏ i ∈ Finset.range k, ((m : ℝ) + 1 - (i : ℝ))) := by ring
      _ = (-α) ^ k * (((m : ℝ) + 1) * ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) := by
          rw [hshift]
      _ = ((m : ℝ) + 1) * ((-α) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) := by ring

private lemma epSamplingProb_neg_eq_zero_of_lt_blockCount {α : ℝ} (hα : α < 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : Fin n → ℕ} (hgt : m < blockCount x) :
    epSamplingProb α (-(m : ℝ) * α) n x = 0 := by
  by_cases hx : x ∈ freqVecs n
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_ne : -(m : ℝ) * α ≠ 0 := by nlinarith
    have hprod_zero : epAscendingProd α (-(m : ℝ) * α) (blockCount x) = 0 := by
      rw [epAscendingProd_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hgt) ?_
      ring
    rw [epSamplingProb_eq_div_ascPochhammer hθ_ne hn hx, hprod_zero, mul_zero, zero_mul, zero_div]
  · exact epSamplingProb_of_not_mem hx

/-- **Exact negative-regime EP-SM block-count deficit identity**: for $\alpha < 0$, $m \ge 1$,
and $n \ge 1$,
$$\sum_{x \in \mathrm{freqVecs}(n)} (m - \mathrm{blockCount}(x))\,
    p_{\mathrm{EP}}(\alpha, -m\alpha, n; x)
  = m\, \frac{((m - 1)(-\alpha))_{(n)}}{(m(-\alpha))_{(n)}}
  \le m \left(\frac{m(-\alpha)}{m(-\alpha) + n}\right)^{-\alpha}.$$ -/
theorem epBlockCount_neg_expected_deficit {α : ℝ} (hα : α < 0) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ x ∈ freqVecs n,
        ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x) =
      (m : ℝ) *
        ((ascPochhammer ℝ n).eval (((m - 1 : ℕ) : ℝ) * (-α)) /
          (ascPochhammer ℝ n).eval ((m : ℝ) * (-α))) ∧
    (∑ x ∈ freqVecs n,
        ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x) ≤
      (m : ℝ) * (((m : ℝ) * (-α)) / ((m : ℝ) * (-α) + (n : ℝ))) ^ (-α) := by
  set σ : ℝ := -α
  have hσ : 0 < σ := neg_pos.mpr hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < -(m : ℝ) * α := by nlinarith
  have hpoch_pos : ∀ (s : ℝ) (k : ℕ), 0 < s → 0 < (ascPochhammer ℝ k).eval s := by
    intro s k hs
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hpoch_m_pos : 0 < (ascPochhammer ℝ n).eval (-(m : ℝ) * α) := hpoch_pos _ n hθ_pos
  have hid :
      (∑ x ∈ freqVecs n,
          ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x) =
        (m : ℝ) *
          ((ascPochhammer ℝ n).eval (((m - 1 : ℕ) : ℝ) * σ) /
            (ascPochhammer ℝ n).eval ((m : ℝ) * σ)) := by
    have hterm :
        (∑ x ∈ freqVecs n,
            ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x) =
          ((m : ℝ) * (n ! : ℝ) / (ascPochhammer ℝ n).eval (-(m : ℝ) * α)) *
            ∑ x ∈ freqVecs n,
              epAscendingProd α (-((m - 1 : ℕ) : ℝ) * α) (blockCount x) *
                epBlockWeightOne α x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [epSamplingProb_eq_div_ascPochhammer hθ_pos.ne' hn hx]
      have hsub := sub_mul_epAscendingProd_neg α m (blockCount x)
      calc
        ((m : ℝ) - (blockCount x : ℝ)) *
            ((n ! : ℝ) * epAscendingProd α (-(m : ℝ) * α) (blockCount x) *
              epBlockWeightOne α x / (ascPochhammer ℝ n).eval (-(m : ℝ) * α))
          = ((n ! : ℝ) * (((m : ℝ) - (blockCount x : ℝ)) *
              epAscendingProd α (-(m : ℝ) * α) (blockCount x)) * epBlockWeightOne α x) /
              (ascPochhammer ℝ n).eval (-(m : ℝ) * α) := by ring
        _ = ((n ! : ℝ) * ((m : ℝ) * epAscendingProd α (-((m - 1 : ℕ) : ℝ) * α) (blockCount x)) *
              epBlockWeightOne α x) / (ascPochhammer ℝ n).eval (-(m : ℝ) * α) := by rw [hsub]
        _ = ((m : ℝ) * (n ! : ℝ) / (ascPochhammer ℝ n).eval (-(m : ℝ) * α)) *
              (epAscendingProd α (-((m - 1 : ℕ) : ℝ) * α) (blockCount x) *
                epBlockWeightOne α x) := by ring
    rw [hterm, sum_freqVecs_epAscendingProd_mul_epBlockWeightOne]
    have hn_fac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hneg1 : -((m - 1 : ℕ) : ℝ) * α = ((m - 1 : ℕ) : ℝ) * σ := by dsimp only [σ]; ring
    have hneg2 : -(m : ℝ) * α = (m : ℝ) * σ := by dsimp only [σ]; ring
    rw [hneg2] at hpoch_m_pos
    rw [hneg1, hneg2]
    field_simp [hpoch_m_pos.ne', hn_fac_ne]
  refine ⟨hid, ?_⟩
  rw [hid]
  refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, zero_div]
    positivity
  · have hm1_ge1 : 1 ≤ m - 1 := by omega
    have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    have hm_eq : (m : ℝ) * σ = ((m - 1 : ℕ) : ℝ) * σ + σ := by
      rw [← hsub]
      ring
    have hpoch_div :
        ∀ k : ℕ,
          (ascPochhammer ℝ k).eval ((m : ℝ) * σ) /
              (ascPochhammer ℝ k).eval (((m - 1 : ℕ) : ℝ) * σ) =
            ∏ i ∈ Finset.range k, (1 + σ / (((m - 1 : ℕ) : ℝ) * σ + (i : ℝ))) := by
      intro k
      rw [hm_eq]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ,
          mul_div_mul_comm, ih]
        congr 1
        have hd_ne : ((m - 1 : ℕ) : ℝ) * σ + (k : ℝ) ≠ 0 := by positivity
        field_simp [hd_ne]
        ring
    have hrat_eq :
        (ascPochhammer ℝ n).eval (((m - 1 : ℕ) : ℝ) * σ) /
            (ascPochhammer ℝ n).eval ((m : ℝ) * σ) =
          (∏ k ∈ Finset.range n, (1 + σ / (((m - 1 : ℕ) : ℝ) * σ + (k : ℝ))))⁻¹ := by
      have h1 := inv_div ((ascPochhammer ℝ n).eval ((m : ℝ) * σ))
        ((ascPochhammer ℝ n).eval (((m - 1 : ℕ) : ℝ) * σ))
      rw [hpoch_div n] at h1
      exact h1.symm
    rw [hrat_eq]
    have hprod_low := (prod_one_add_div_bounds hσ hm1_ge1 n).1
    rw [hsub] at hprod_low
    have hbase_pos : 0 < ((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ) := by positivity
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos hbase_pos σ) hprod_low
    rw [← Real.inv_rpow hbase_pos.le, inv_div] at h1
    exact h1

/-- **EP-SM negative-regime block count limit** (`main.tex`):
for $\alpha < 0$ and fixed $m \ge 1$, the Ewens–Pitman block count $K_n(\alpha, -m\alpha)$
converges weakly in `ProbabilityMeasure ℝ` as $n \to \infty$ to the point mass at $m$. -/
theorem tendsto_epBlockCount_neg {α : ℝ} (hα : α < 0) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (⟨(epSamplingMeasure α (-(m : ℝ) * α) n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_epSamplingMeasure hn
              (epSamplingProb_nonneg_of_neg hα hm hn)
              (by
                have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
                have hθ_pos : 0 < -(m : ℝ) * α := by nlinarith
                have hpos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (-(m : ℝ) * α + 1) := by
                  intro k
                  induction k with
                  | zero => simp
                  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
                exact (hpos (n - 1)).ne')) _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨Measure.dirac (m : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ) ⟨Measure.dirac (m : ℝ), inferInstance⟩) := by
  set σ : ℝ := -α
  have hσ : 0 < σ := neg_pos.mpr hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine tendsto_dirac_of_tendsto_measureReal_abs_sub_ge fun ε hε ↦ ?_
  have hlim_rhs :
      Tendsto (fun n : ℕ ↦
        ((m : ℝ) / ε) * (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ)
        atTop (𝓝 0) := by
    have hbase :
        Tendsto (fun n : ℕ ↦ ((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (m : ℝ) * σ + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop ((m : ℝ) * σ) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    have hpow :
        Tendsto (fun n : ℕ ↦ (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ)
          atTop (𝓝 0) := by
      change Tendsto
        ((fun x : ℝ ↦ x ^ σ) ∘ fun n : ℕ ↦ ((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ)))
        atTop (𝓝 0)
      simpa [Real.zero_rpow hσ.ne'] using
        ((Real.continuousAt_rpow_const (0 : ℝ) σ (Or.inr hσ.le)).tendsto).comp hbase
    simpa using hpow.const_mul ((m : ℝ) / ε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hθ_pos : 0 < -(m : ℝ) * α := by nlinarith
  have hden_ne : (ascPochhammer ℝ (n - 1)).eval (-(m : ℝ) * α + 1) ≠ 0 := by
    have hpos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (-(m : ℝ) * α + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
    exact (hpos (n - 1)).ne'
  have : IsProbabilityMeasure (epSamplingMeasure α (-(m : ℝ) * α) n) :=
    isProbabilityMeasure_epSamplingMeasure hn (epSamplingProb_nonneg_of_neg hα hm hn) hden_ne
  rw [dite_eq_left hn]
  change ((epSamplingMeasure α (-(m : ℝ) * α) n).map
      (fun x : Fin n → ℕ ↦ (blockCount x : ℝ))).real {y : ℝ | ε ≤ |y - (m : ℝ)|} ≤ _
  rw [map_measureReal_apply (Measurable.of_discrete (α := Fin n → ℕ))
    (measurableSet_le measurable_const (by fun_prop))]
  have hsupp_sum :
      ∑ x ∈ freqVecs n, (epSamplingMeasure α (-(m : ℝ) * α) n).real {x} = 1 := by
    have h1 : ∑ x ∈ freqVecs n, (epSamplingMeasure α (-(m : ℝ) * α) n).real {x} =
        ∑ x ∈ freqVecs n, epSamplingProb α (-(m : ℝ) * α) n x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureReal_def, epSamplingMeasure_singleton, ENNReal.toReal_ofReal
        (epSamplingProb_nonneg_of_neg hα hm hn x)]
    rw [h1]
    exact sum_freqVecs_epSamplingProb hn hden_ne
  have hmeas_sum :
      (epSamplingMeasure α (-(m : ℝ) * α) n).real
          ((fun x : Fin n → ℕ ↦ (blockCount x : ℝ)) ⁻¹' {y : ℝ | ε ≤ |y - (m : ℝ)|}) =
        ∑ x ∈ freqVecs n,
          (if ε ≤ |(blockCount x : ℝ) - (m : ℝ)| then
            epSamplingProb α (-(m : ℝ) * α) n x else 0) := by
    rw [measureReal_def,
      eq_finset_sum_dirac_of_finset_support (epSamplingMeasure α (-(m : ℝ) * α) n)
        (freqVecs n) hsupp_sum]
    have hfin : ∀ x : Fin n → ℕ,
        IsFiniteMeasure ((epSamplingMeasure α (-(m : ℝ) * α) n) {x} • Measure.dirac x) :=
      fun x ↦ ⟨by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
        exact measure_lt_top _ _⟩
    have hsum_apply : ∀ (t : Finset (Fin n → ℕ)) (A : Set (Fin n → ℕ)),
        (∑ x ∈ t, (epSamplingMeasure α (-(m : ℝ) * α) n) {x} • Measure.dirac x) A =
          ∑ x ∈ t, ((epSamplingMeasure α (-(m : ℝ) * α) n) {x} • Measure.dirac x) A := by
      intro t A
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    rw [hsum_apply, ENNReal.toReal_sum (s := freqVecs n) (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    split_ifs with hcond
    · have hmem : x ∈ (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)) ⁻¹' {y : ℝ | ε ≤ |y - (m : ℝ)|} :=
        hcond
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ← measureReal_def,
        measureReal_def, epSamplingMeasure_singleton,
        ENNReal.toReal_ofReal (epSamplingProb_nonneg_of_neg hα hm hn x)]
    · have hnot : x ∉ (fun x : Fin n → ℕ ↦ (blockCount x : ℝ)) ⁻¹' {y : ℝ | ε ≤ |y - (m : ℝ)|} :=
        hcond
      rw [Set.indicator_of_notMem hnot, mul_zero, ENNReal.toReal_zero]
  rw [hmeas_sum]
  have hmarkov :
      ε * (∑ x ∈ freqVecs n,
        if ε ≤ |(blockCount x : ℝ) - (m : ℝ)| then
          epSamplingProb α (-(m : ℝ) * α) n x else 0) ≤
      ∑ x ∈ freqVecs n,
        ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    by_cases hgt : m < blockCount x
    · rw [epSamplingProb_neg_eq_zero_of_lt_blockCount hα hm hn hgt]
      simp
    · push Not at hgt
      have hle_m : (blockCount x : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hgt
      split_ifs with hcond
      · have habs : |(blockCount x : ℝ) - (m : ℝ)| = (m : ℝ) - (blockCount x : ℝ) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle_m)]
          ring
        rw [habs] at hcond
        exact mul_le_mul_of_nonneg_right hcond (epSamplingProb_nonneg_of_neg hα hm hn x)
      · simpa using mul_nonneg (sub_nonneg.mpr hle_m) (epSamplingProb_nonneg_of_neg hα hm hn x)
  have hdef := (epBlockCount_neg_expected_deficit hα hm hn).2
  have h1 :
      ∑ x ∈ freqVecs n,
          (if ε ≤ |(blockCount x : ℝ) - (m : ℝ)| then
            epSamplingProb α (-(m : ℝ) * α) n x else 0) ≤
        (∑ x ∈ freqVecs n,
          ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x) / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact hmarkov
  refine h1.trans ?_
  rw [div_le_iff₀ hε]
  have hrew :
      ((m : ℝ) / ε) * (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ * ε =
        (m : ℝ) * (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ := by
    field_simp [hε.ne']
  rw [hrew]
  exact hdef

/-! ### 3. Theorem 1 (ii) &
Theorem 3 (ii) -/

/-- **Theorem 1 (ii), block count & Theorem 3 (ii)** (`main.tex`): for $\alpha < 0$ and $z < 0$,
$$\frac{K(\alpha, z, n)}{n^{-\alpha / (1 - \alpha)}}
  \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1 / (1 - \alpha)}}{-\alpha}$$
in `ProbabilityMeasure ℝ` as $n \to \infty$, derived via Theorem 2 (ii), and
`\label{limit_k_neg}`. -/
theorem tendsto_nbBlockCount_div_rpow_neg {α z : ℝ} (hα : α < 0) (hz : z < 0) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (⟨(nbSamplingMeasure α z n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ (-α / (1 - α))),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_nbSamplingMeasure
              (nbSamplingProb_nonneg_of_neg hα hz hn)
              (nbNormalizer_pos_of_neg hα hz hn).ne') _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨Measure.dirac ((α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)), inferInstance⟩ :
          ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨Measure.dirac ((α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)), inferInstance⟩) := by
  set σ : ℝ := -α
  have hσ : 0 < σ := neg_pos.mpr hα
  set γ : ℝ := -α / (1 - α)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h1 : 0 < -α := neg_pos.mpr hα
    have h2 : 0 < 1 - α := by linarith
    positivity
  set cstar : ℝ := (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)
  have hcstar_pos : 0 < cstar := by
    have haz : 0 < α * z := mul_pos_of_neg_of_neg hα hz
    have hna : 0 < -α := neg_pos.mpr hα
    dsimp only [cstar]
    positivity
  refine tendsto_dirac_of_tendsto_measureReal_abs_sub_ge fun ε hε ↦ ?_
  let clow : ℝ := max (cstar / 2) (cstar - ε / 2)
  let chigh : ℝ := cstar + ε / 2
  have hclow_pos : 0 < clow := lt_max_of_lt_left (by positivity)
  have hclow_lt : clow < cstar := max_lt (by linarith) (by linarith)
  have hchigh_pos : 0 < chigh := by dsimp only [chigh]; linarith
  have hchigh_gt : cstar < chigh := by dsimp only [chigh]; linarith
  let C : ℝ := ((chigh / (ε / 2)) * (chigh * σ) ^ σ)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hX_lim :
      Tendsto (fun n : ℕ ↦
        (tildeXMeasure α z n).real
          {m : ℕ | ε / 2 ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|})
        atTop (𝓝 0) := by
    have htail_sum :
        Tendsto (fun n : ℕ ↦
          (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} +
            (tildeXMeasure α z n).real {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)})
          atTop (𝓝 0) := by
      simpa using (tendsto_tildeXMeasure_lower_tail hα hz hclow_pos hclow_lt).add
        (tendsto_tildeXMeasure_upper_tail hα hz hchigh_gt)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail_sum
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hny_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    have : IsProbabilityMeasure (tildeXMeasure α z n) :=
      isProbabilityMeasure_tildeXMeasure hα hz hn1
    have hsub_union :
        {m : ℕ | ε / 2 ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|} ⊆
          {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} ∪
            {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)} := by
      intro m hm
      simp only [mem_ofPred_eq, mem_union] at hm ⊢
      rcases le_or_gt (m : ℝ) (clow * (n : ℝ) ^ γ) with hle | hgt
      · exact Or.inl hle
      · right
        have h1 : clow < (m : ℝ) / (n : ℝ) ^ γ := (lt_div_iff₀ hny_pos).mpr hgt
        have h2 : cstar - ε / 2 < (m : ℝ) / (n : ℝ) ^ γ :=
          lt_of_le_of_lt (le_max_right _ _) h1
        rcases le_total cstar ((m : ℝ) / (n : ℝ) ^ γ) with hge | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hm
          dsimp only [chigh]
          rw [← le_div_iff₀ hny_pos]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hlt)] at hm
          linarith
    calc
      (tildeXMeasure α z n).real {m : ℕ | ε / 2 ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|}
        ≤ (tildeXMeasure α z n).real
            ({m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} ∪
              {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)}) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
      _ ≤ (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} +
            (tildeXMeasure α z n).real {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)} :=
          measureReal_union_le _ _
  have hpow_lim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-γ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hX_lim.add hpow_lim)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hny_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have hB_pos : 0 < nbNormalizer α z n := nbNormalizer_pos_of_neg hα hz hn1
  have : IsProbabilityMeasure (nbSamplingMeasure α z n) :=
    isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_neg hα hz hn1) hB_pos.ne'
  rw [dite_eq_left hn1]
  change ((nbSamplingMeasure α z n).map
      (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ γ)).real
      {y : ℝ | ε ≤ |y - cstar|} ≤ _
  rw [map_measureReal_apply (Measurable.of_discrete (α := Fin n → ℕ))
    (measurableSet_le measurable_const (by fun_prop))]
  have hsupp_sum :
      ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} = 1 := by
    have h1 : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} =
        ∑ x ∈ freqVecs n, nbSamplingProb α z n x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
        (nbSamplingProb_nonneg_of_neg hα hz hn1 x)]
    rw [h1]
    exact sum_freqVecs_nbSamplingProb hB_pos.ne'
  let E : Finset (Fin n → ℕ) :=
    (freqVecs n).filter (fun x ↦ ε ≤ |(blockCount x : ℝ) / (n : ℝ) ^ γ - cstar|)
  have hmeas_E :
      (nbSamplingMeasure α z n).real
          ((fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ γ) ⁻¹'
            {y : ℝ | ε ≤ |y - cstar|}) =
        ∑ x ∈ E, nbSamplingProb α z n x := by
    rw [measureReal_def,
      eq_finset_sum_dirac_of_finset_support (nbSamplingMeasure α z n)
        (freqVecs n) hsupp_sum]
    have hfin : ∀ x : Fin n → ℕ,
        IsFiniteMeasure ((nbSamplingMeasure α z n) {x} • Measure.dirac x) :=
      fun x ↦ ⟨by simp [measure_lt_top]⟩
    have hsum_apply : ∀ (t : Finset (Fin n → ℕ)) (A : Set (Fin n → ℕ)),
        (∑ x ∈ t, (nbSamplingMeasure α z n) {x} • Measure.dirac x) A =
          ∑ x ∈ t, ((nbSamplingMeasure α z n) {x} • Measure.dirac x) A := by
      intro t A
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    rw [hsum_apply, ENNReal.toReal_sum (s := freqVecs n) (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    split_ifs with hcond
    · have hmem :
          x ∈ (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ γ) ⁻¹'
            {y : ℝ | ε ≤ |y - cstar|} := hcond
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, nbSamplingMeasure_singleton,
        ENNReal.toReal_ofReal (nbSamplingProb_nonneg_of_neg hα hz hn1 x)]
    · have hnot :
          x ∉ (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ γ) ⁻¹'
            {y : ℝ | ε ≤ |y - cstar|} := hcond
      rw [Set.indicator_of_notMem hnot, mul_zero, ENNReal.toReal_zero]
  rw [hmeas_E]
  have hmix :
      (∑ x ∈ E, nbSamplingProb α z n x) =
        ∑' m : ℕ, (∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x) * tildeXPMF α z n m := by
    have hterm_hs : ∀ x ∈ E,
        HasSum (fun m : ℕ ↦ epSamplingProb α (-(m : ℝ) * α) n x * tildeXPMF α z n m)
          (nbSamplingProb α z n x) := fun x _ ↦ hasSum_epSamplingProb_mul_tildeXPMF hα hz hn1 x
    have hsum_hs := hasSum_sum hterm_hs
    rw [← hsum_hs.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.sum_mul]
  rw [hmix]
  let S_far : Set ℕ := {m : ℕ | ε / 2 ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|}
  have hX_far_eq :
      (tildeXMeasure α z n).real S_far = ∑' m : ℕ, S_far.indicator (tildeXPMF α z n) m := by
    rw [measureReal_def, tildeXMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
    have hterm : ∀ m : ℕ,
        (ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m) S_far =
          ENNReal.ofReal (S_far.indicator (tildeXPMF α z n) m) := by
      intro m
      by_cases hm : m ∈ S_far
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
    simp_rw [hterm]
    have hsumm := (hasSum_tildeXPMF hα hz hn1).summable.indicator S_far
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun m ↦
        indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m)]
  have hsumm_lhs :
      Summable (fun m : ℕ ↦
        (∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x) * tildeXPMF α z n m) := by
    have hterm_hs : ∀ x ∈ E,
        HasSum (fun m : ℕ ↦ epSamplingProb α (-(m : ℝ) * α) n x * tildeXPMF α z n m)
          (nbSamplingProb α z n x) := fun x _ ↦ hasSum_epSamplingProb_mul_tildeXPMF hα hz hn1 x
    refine (hasSum_sum hterm_hs).summable.congr fun m ↦ ?_
    rw [Finset.sum_mul]
  have hsumm_rhs :
      Summable (fun m : ℕ ↦
        S_far.indicator (tildeXPMF α z n) m + (C * (n : ℝ) ^ (-γ)) * tildeXPMF α z n m) :=
    ((hasSum_tildeXPMF hα hz hn1).summable.indicator S_far).add
      ((hasSum_tildeXPMF hα hz hn1).summable.mul_left (C * (n : ℝ) ^ (-γ)))
  rw [hX_far_eq]
  have hrhs_id :
      (∑' m : ℕ, S_far.indicator (tildeXPMF α z n) m) + C * (n : ℝ) ^ (-γ) =
        ∑' m : ℕ,
          (S_far.indicator (tildeXPMF α z n) m + (C * (n : ℝ) ^ (-γ)) * tildeXPMF α z n m) := by
    rw [((hasSum_tildeXPMF hα hz hn1).summable.indicator S_far).tsum_add
        ((hasSum_tildeXPMF hα hz hn1).summable.mul_left (C * (n : ℝ) ^ (-γ))),
      tsum_mul_left, (hasSum_tildeXPMF hα hz hn1).tsum_eq, mul_one]
  rw [hrhs_id]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) hsumm_lhs hsumm_rhs
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [tildeXPMF_zero, indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) 0]
  have hm1 : 1 ≤ m := by omega
  have hsum_ep_nn : 0 ≤ ∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x :=
    Finset.sum_nonneg fun x _ ↦ epSamplingProb_nonneg_of_neg hα hm1 hn1 x
  by_cases hm_far : m ∈ S_far
  · rw [indicator_of_mem hm_far]
    have hsum_le1 : ∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x ≤ 1 := by
      have hsub : E ⊆ freqVecs n := Finset.filter_subset _ _
      have hden_ne : (ascPochhammer ℝ (n - 1)).eval (-(m : ℝ) * α + 1) ≠ 0 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hθ_pos : 0 < -(m : ℝ) * α := by nlinarith
        have hpos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (-(m : ℝ) * α + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
        exact (hpos (n - 1)).ne'
      calc
        ∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x
          ≤ ∑ x ∈ freqVecs n, epSamplingProb α (-(m : ℝ) * α) n x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun x _ _ ↦ epSamplingProb_nonneg_of_neg hα hm1 hn1 x
        _ = 1 := sum_freqVecs_epSamplingProb hn1 hden_ne
    have h1 : (∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x) * tildeXPMF α z n m ≤
        tildeXPMF α z n m := by
      simpa using mul_le_mul_of_nonneg_right hsum_le1 (tildeXPMF_nonneg hα hz hn1 m)
    have h2 : 0 ≤ (C * (n : ℝ) ^ (-γ)) * tildeXPMF α z n m :=
      mul_nonneg (by positivity) (tildeXPMF_nonneg hα hz hn1 m)
    linarith
  · rw [indicator_of_notMem hm_far, zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (tildeXPMF_nonneg hα hz hn1 m)
    have hm_near : |(m : ℝ) / (n : ℝ) ^ γ - cstar| < ε / 2 := not_le.mp hm_far
    have hm_le_chigh : (m : ℝ) ≤ chigh * (n : ℝ) ^ γ := by
      have h1 : (m : ℝ) / (n : ℝ) ^ γ ≤ chigh := by
        have h2 := (abs_lt.mp hm_near).2
        dsimp only [chigh]
        linarith
      exact (div_le_iff₀ hny_pos).mp h1
    have hmarkov_m :
        ((ε / 2) * (n : ℝ) ^ γ) * (∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x) ≤
          ∑ x ∈ freqVecs n,
            ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x := by
      rw [Finset.mul_sum]
      have hle_filter :
          (∑ x ∈ E, ((ε / 2) * (n : ℝ) ^ γ) * epSamplingProb α (-(m : ℝ) * α) n x) ≤
            ∑ x ∈ E,
              ((m : ℝ) - (blockCount x : ℝ)) * epSamplingProb α (-(m : ℝ) * α) n x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hx_far : ε ≤ |(blockCount x : ℝ) / (n : ℝ) ^ γ - cstar| :=
          (Finset.mem_filter.mp hx).2
        by_cases hgt : m < blockCount x
        · rw [epSamplingProb_neg_eq_zero_of_lt_blockCount hα hm1 hn1 hgt, mul_zero, mul_zero]
        · push Not at hgt
          have hle_m : (blockCount x : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hgt
          have htri :
              |(blockCount x : ℝ) / (n : ℝ) ^ γ - cstar| ≤
                |(blockCount x : ℝ) / (n : ℝ) ^ γ - (m : ℝ) / (n : ℝ) ^ γ| +
                  |(m : ℝ) / (n : ℝ) ^ γ - cstar| := by
            simpa using abs_add_le
              ((blockCount x : ℝ) / (n : ℝ) ^ γ - (m : ℝ) / (n : ℝ) ^ γ)
              ((m : ℝ) / (n : ℝ) ^ γ - cstar)
          have hdiff_ge :
              ε / 2 ≤ |(blockCount x : ℝ) / (n : ℝ) ^ γ - (m : ℝ) / (n : ℝ) ^ γ| := by
            linarith
          have habs_rew :
              |(blockCount x : ℝ) / (n : ℝ) ^ γ - (m : ℝ) / (n : ℝ) ^ γ| =
                ((m : ℝ) - (blockCount x : ℝ)) / (n : ℝ) ^ γ := by
            rw [← sub_div, abs_div, abs_of_pos hny_pos,
              abs_of_nonpos (sub_nonpos.mpr hle_m)]
            ring
          rw [habs_rew, le_div_iff₀ hny_pos] at hdiff_ge
          exact mul_le_mul_of_nonneg_right hdiff_ge (epSamplingProb_nonneg_of_neg hα hm1 hn1 x)
      refine hle_filter.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
      intro x _ _
      by_cases hgt : m < blockCount x
      · rw [epSamplingProb_neg_eq_zero_of_lt_blockCount hα hm1 hn1 hgt, mul_zero]
      · push Not at hgt
        exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt))
          (epSamplingProb_nonneg_of_neg hα hm1 hn1 x)
    have hdef_m := (epBlockCount_neg_expected_deficit hα hm1 hn1).2
    have hstep1 :
        ∑ x ∈ E, epSamplingProb α (-(m : ℝ) * α) n x ≤
          ((m : ℝ) * (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ) /
            ((ε / 2) * (n : ℝ) ^ γ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hmarkov_m.trans hdef_m
    refine hstep1.trans ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_le :
        ((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ)) ≤ (chigh * σ) * (n : ℝ) ^ (γ - 1) := by
      calc
        ((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))
          ≤ (chigh * σ * (n : ℝ) ^ γ) / (n : ℝ) := by
              refine div_le_div₀ (by positivity) ?_ hn_pos
                (by linarith [show 0 ≤ (m : ℝ) * σ by positivity])
              nlinarith
        _ = (chigh * σ) * (n : ℝ) ^ (γ - 1) := by
              rw [mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
    have hpow_le :
        (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ ≤
          ((chigh * σ) ^ σ) * (n : ℝ) ^ (-γ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hratio_le hσ.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le] at h1
      have hexp_eq : (γ - 1) * σ = -γ := by
        dsimp only [γ]
        have hne : 1 - α ≠ 0 := by linarith
        have hσ_eq : σ = -α := rfl
        rw [hσ_eq]
        field_simp [hne]
        ring
      rwa [hexp_eq] at h1
    calc
      ((m : ℝ) * (((m : ℝ) * σ) / ((m : ℝ) * σ + (n : ℝ))) ^ σ) / ((ε / 2) * (n : ℝ) ^ γ)
        ≤ ((chigh * (n : ℝ) ^ γ) * (((chigh * σ) ^ σ) * (n : ℝ) ^ (-γ))) /
            ((ε / 2) * (n : ℝ) ^ γ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hm_le_chigh hpow_le (by positivity) (by positivity)
      _ = C * (n : ℝ) ^ (-γ) := by
          dsimp only [C]
          have hny_ne : (n : ℝ) ^ γ ≠ 0 := hny_pos.ne'
          field_simp [hny_ne]

/-- **Theorem 1 (ii), coordinate counts** (`main.tex`): for $\alpha < 0$,
$z < 0$, and every $r \in \mathbb{N}$, the $(r+1)$-st partition frequency $M_{r+1}(\alpha, z, n)$
converges weakly in `ProbabilityMeasure ℝ` as $n \to \infty$ to a Poisson distribution with rate
$\lambda_r = \frac{\alpha (1 - \alpha)_{(r)}}{(r + 1)!} z$. -/
theorem tendsto_nbCoord_neg {α z : ℝ} (hα : α < 0) (hz : z < 0) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
      if hn : r < n then
        (⟨(nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_nbSamplingMeasure
              (nbSamplingProb_nonneg_of_neg hα hz (by omega))
              (nbNormalizer_pos_of_neg hα hz (by omega)).ne') _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨(ProbabilityTheory.poissonMeasure
            (Real.toNNReal (α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z))).map
            (Nat.cast : ℕ → ℝ),
          isProbabilityMeasure_map_of_discrete _ inferInstance _⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨(ProbabilityTheory.poissonMeasure
            (Real.toNNReal (α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z))).map
            (Nat.cast : ℕ → ℝ),
          isProbabilityMeasure_map_of_discrete _ inferInstance _⟩) := by
  have hpoch_all : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (1 - α) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
  have hpoch_r := hpoch_all r
  let lam : ℝ := α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z
  have hlam_nn : 0 ≤ lam := by
    have haz : 0 < α * z := mul_pos_of_neg_of_neg hα hz
    have hrew : lam = (α * z) * ((ascPochhammer ℝ r).eval (1 - α) / (((r + 1)! : ℝ))) := by
      dsimp only [lam]; ring
    rw [hrew]
    positivity
  let rlam : ℝ≥0 := Real.toNNReal lam
  have hrlam_coe : (rlam : ℝ) = lam := Real.coe_toNNReal lam hlam_nn
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨(ProbabilityTheory.poissonMeasure rlam).map (Nat.cast : ℕ → ℝ),
      isProbabilityMeasure_map_of_discrete _ inferInstance _⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if hn : r < n then
      ⟨(nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)),
        isProbabilityMeasure_map_of_discrete _
          (isProbabilityMeasure_nbSamplingMeasure
            (nbSamplingProb_nonneg_of_neg hα hz (by omega))
            (nbNormalizer_pos_of_neg hα hz (by omega)).ne') _⟩
    else μ_lim
  change Tendsto μs atTop (𝓝 μ_lim)
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    (isMomentDeterminate_poissonMeasure_map_natCast rlam) ?_ ?_
  · intro k
    refine Eventually.of_forall fun n ↦ ?_
    by_cases hn : r < n
    · simp only [μs, hn, ↓reduceDIte]
      have : IsProbabilityMeasure (nbSamplingMeasure α z n) :=
        isProbabilityMeasure_nbSamplingMeasure
          (nbSamplingProb_nonneg_of_neg hα hz (by omega))
          (nbNormalizer_pos_of_neg hα hz (by omega)).ne'
      have hsupp_sum : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} = 1 := by
        have h1 : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} =
            ∑ x ∈ freqVecs n, nbSamplingProb α z n x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
            (nbSamplingProb_nonneg_of_neg hα hz (by omega) x)]
        rw [h1]
        exact sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_neg hα hz (by omega)).ne'
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2
        (integrable_of_finset_support (nbSamplingMeasure α z n) (freqVecs n) hsupp_sum _)
    · simp only [μs, hn, ↓reduceDIte, μ_lim]
      have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam (Nat.cast_nonneg k)
      have h1 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (ProbabilityTheory.poissonMeasure rlam) := by
        simpa only [Real.rpow_natCast] using h
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2 h1
  · have hpois_mom : ∀ k : ℕ,
        (∫ x : ℝ, x ^ k ∂(μ_lim : Measure ℝ)) =
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * lam ^ j := by
      intro k
      change ∫ x : ℝ, x ^ k ∂((ProbabilityTheory.poissonMeasure rlam).map (Nat.cast : ℕ → ℝ)) = _
      rw [integral_map Measurable.of_discrete.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)]
      have hpt : (fun m : ℕ ↦ (m : ℝ) ^ k) =
          fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ) := by
        ext m
        have hm := congrArg (Polynomial.eval (m : ℝ))
          (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ k)
        rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hm
        simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          descPochhammer_eval_eq_descFactorial] at hm
        exact hm
      have hint_term : ∀ j : ℕ, j ≤ k →
          Integrable (fun m : ℕ ↦ (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ))
            (ProbabilityTheory.poissonMeasure rlam) := by
        intro j hj
        have hk_int := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam
          (Nat.cast_nonneg k)
        have hdom : Integrable (fun m : ℕ ↦ (Nat.stirlingSecond k j : ℝ) * (1 + (m : ℝ) ^ k))
            (ProbabilityTheory.poissonMeasure rlam) := by
          have h1 : Integrable (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ) ^ k)
              (ProbabilityTheory.poissonMeasure rlam) := by
            refine (integrable_const (1 : ℝ)).add ?_
            simpa only [Real.rpow_natCast] using hk_int
          exact h1.const_mul (Nat.stirlingSecond k j : ℝ)
        refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : (m.descFactorial j : ℝ) ≤ (m : ℝ) ^ j := by
          exact_mod_cast Nat.descFactorial_le_pow m j
        rcases eq_or_ne m 0 with rfl | hm0
        · cases j with
          | zero => simp
          | succ j =>
            simp only [Nat.descFactorial_succ, zero_tsub, zero_mul, CharP.cast_eq_zero]
            positivity
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
          have h2 : (m : ℝ) ^ j ≤ (m : ℝ) ^ k := pow_le_pow_right₀ hm1 hj
          linarith
      have hsum_int : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ k) →
          Integrable (fun m : ℕ ↦ ∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ))
            (ProbabilityTheory.poissonMeasure rlam) ∧
          (∫ m : ℕ, ∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ)
            ∂ProbabilityTheory.poissonMeasure rlam) =
          ∑ j ∈ s, ∫ m : ℕ, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ)
            ∂ProbabilityTheory.poissonMeasure rlam := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          have ha_le : a ≤ k := hs a (Finset.mem_insert_self a s)
          have hs_le : ∀ j ∈ s, j ≤ k := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
          obtain ⟨hint_s, heq_s⟩ := ih hs_le
          simp_rw [Finset.sum_insert ha]
          exact ⟨(hint_term a ha_le).add hint_s,
            by rw [integral_add (hint_term a ha_le) hint_s, heq_s]⟩
      rw [hpt, (hsum_int (Finset.range (k + 1)) fun j hj ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hhs := TauCeti.Probability.hasSum_descFactorial_poissonMeasure rlam j
      have hint_desc : Integrable (fun m : ℕ ↦ (m.descFactorial j : ℝ))
          (ProbabilityTheory.poissonMeasure rlam) := by
        have hk_j := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam
          (Nat.cast_nonneg j)
        refine hk_j.mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
        exact_mod_cast Nat.descFactorial_le_pow m j
      rw [ProbabilityTheory.poissonMeasure] at hint_desc ⊢
      rw [integral_sum_measure hint_desc]
      have hterm_eq :
          (fun m : ℕ ↦ ∫ x : ℕ, (x.descFactorial j : ℝ)
            ∂(ENNReal.ofReal (Real.exp (-(rlam : ℝ)) * (rlam : ℝ) ^ m / (m ! : ℝ)) •
              Measure.dirac m)) =
          fun m : ℕ ↦ Real.exp (-(rlam : ℝ)) * (rlam : ℝ) ^ m / (m ! : ℝ) *
            (m.descFactorial j : ℝ) := by
        ext m
        rw [integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simp_rw [hterm_eq]
      rw [hhs.tsum_eq, hrlam_coe]
    have hdesc_lim : ∀ j : ℕ,
        Tendsto (fun n : ℕ ↦
          if hn : r < n then
            ∑ x ∈ freqVecs n,
              ((descPochhammer ℝ j).eval (x ⟨r, hn⟩ : ℝ)) * nbSamplingProb α z n x
          else lam ^ j)
          atTop (𝓝 (lam ^ j)) := by
      intro j
      let d : ℕ := (r + 1) * j
      have hdesc_ratio :
          Tendsto (fun n : ℕ ↦ (n.descFactorial d : ℝ) / (n : ℝ) ^ d) atTop (𝓝 1) := by
        have hfactor : ∀ i : ℕ,
            Tendsto (fun n : ℕ ↦ (((n - i : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
          intro i
          have hsub : Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          refine hsub.congr' ?_
          filter_upwards [eventually_ge_atTop (i + 1)] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
          rw [hcast]
          field_simp [hn_pos.ne']
        have hprod :
            Tendsto (fun n : ℕ ↦
              ∏ i ∈ Finset.range d, (((n - i : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
          induction (Finset.range d) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            simpa using (hfactor a).mul ih
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop (d + 1)] with n hn
        have hdesc_eq : (n.descFactorial d : ℝ) =
            ∏ i ∈ Finset.range d, ((n - i : ℕ) : ℝ) := by
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, mul_comm, ih]
        have hpow_eq : (n : ℝ) ^ d = ∏ _ ∈ Finset.range d, (n : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hdesc_eq, hpow_eq, ← Finset.prod_div_distrib]
      have hnorm_lim := tendsto_nbNormalizer_sub_div_nbNormalizer hα hz d
      have hcomb :
          Tendsto (fun n : ℕ ↦
            ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) *
              ((n : ℝ) ^ d * (nbNormalizer α z (n - d) / nbNormalizer α z n)) *
              lam ^ j)
            atTop (𝓝 (lam ^ j)) := by
        simpa using ((hdesc_ratio.mul hnorm_lim).mul_const (lam ^ j))
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop (d + r + 1)] with n hn
      have hrn : r < n := by omega
      rw [dite_eq_left hrn]
      have hn1 : 1 ≤ n := by omega
      have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_neg hα hz hn1).ne'
      have hnd_fac_ne : (((n - d)! : ℝ)) ≠ 0 := by positivity
      have hn_pow_ne : ((n : ℝ) ^ d) ≠ 0 := by positivity
      have hfac_rel : (n ! : ℝ) = ((n - d)! : ℝ) * (n.descFactorial d : ℝ) := by
        have hd_le_n : d ≤ n := by omega
        exact_mod_cast (Nat.factorial_mul_descFactorial hd_le_n).symm
      have hsum_eq :
          (∑ x ∈ freqVecs n,
            ((descPochhammer ℝ j).eval (x ⟨r, hrn⟩ : ℝ)) * nbSamplingProb α z n x) =
          ((n ! : ℝ) / nbNormalizer α z n) *
            ∑ x ∈ freqVecs n,
              ((descPochhammer ℝ j).eval (x ⟨r, hrn⟩ : ℝ)) *
                (z ^ (blockCount x) * epBlockWeight α x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [nbSamplingProb_def, ite_eq_left hx]
        ring
      rw [hsum_eq, sum_freqVecs_descFactorial_mul n ⟨r, hrn⟩ j α z]
      have hd_le : (⟨r, hrn⟩ : Fin n).val + 1 = r + 1 := rfl
      rw [hd_le, ite_eq_left (by omega : d ≤ n), ← nbNormalizer_def, hfac_rel]
      dsimp only [lam, d] at hB_ne hnd_fac_ne hn_pow_ne ⊢
      field_simp [hB_ne, hnd_fac_ne, hn_pow_ne]
    intro k
    rw [hpois_mom k]
    have hsum_lim :
        ∀ s : Finset ℕ,
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ s,
              (Nat.stirlingSecond k j : ℝ) *
                (if hn : r < n then
                  ∑ x ∈ freqVecs n,
                    ((descPochhammer ℝ j).eval (x ⟨r, hn⟩ : ℝ)) * nbSamplingProb α z n x
                else lam ^ j))
            atTop
            (𝓝 (∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * lam ^ j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hdesc_lim a).const_mul _).add ih
    refine (hsum_lim (Finset.range (k + 1))).congr fun n ↦ ?_
    by_cases hn : r < n
    · simp only [μs, hn, ↓reduceDIte]
      symm
      change (∫ x : ℝ, x ^ k ∂((nbSamplingMeasure α z n).map
        (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)))) = _
      have hn1 : 1 ≤ n := by omega
      have : IsProbabilityMeasure (nbSamplingMeasure α z n) :=
        isProbabilityMeasure_nbSamplingMeasure
          (nbSamplingProb_nonneg_of_neg hα hz hn1)
          (nbNormalizer_pos_of_neg hα hz hn1).ne'
      have hsupp_sum : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} = 1 := by
        have h1 : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} =
            ∑ x ∈ freqVecs n, nbSamplingProb α z n x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
            (nbSamplingProb_nonneg_of_neg hα hz hn1 x)]
        rw [h1]
        exact sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_neg hα hz hn1).ne'
      rw [integral_map Measurable.of_discrete.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _),
        integral_eq_sum_of_finset_support (nbSamplingMeasure α z n) (freqVecs n) hsupp_sum]
      have heval_sum :
          (∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} * (x ⟨r, hn⟩ : ℝ) ^ k) =
          ∑ x ∈ freqVecs n, nbSamplingProb α z n x * (x ⟨r, hn⟩ : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
          (nbSamplingProb_nonneg_of_neg hα hz hn1 x)]
      rw [heval_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hm := congrArg (Polynomial.eval (x ⟨r, hn⟩ : ℝ))
        (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ k)
      rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hm
      simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hm
      rw [hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [μs, hn, ↓reduceDIte]
      exact (hpois_mom k).symm

/-! ### 4. Exact PGF of $\tilde{X}_{\alpha, z, n}$ (`main.tex` line 505 erratum) -/

/-- **Exact probability generating function of $\tilde{X}_{\alpha, z, n}$**: for $\alpha < 0$,
$z < 0$, $n \ge 1$, and $s > 0$,
$$\mathbb{E}\!\left[s^{\tilde{X}_{\alpha, z, n}}\right]
  = e^{z(1 - s)}\, \frac{B_n(\alpha, s z)}{B_n(\alpha, z)},$$
correcting the missing exponential factor $e^{z(1 - s)}$ in `main.tex` line 505. -/
theorem hasSum_pow_mul_tildeXPMF {α z s : ℝ} (hα : α < 0) (hz : z < 0) (hs : 0 < s)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ s ^ m * tildeXPMF α z n m)
      (Real.exp (z * (1 - s)) * (nbNormalizer α (s * z) n / nbNormalizer α z n)) := by
  have hsz : s * z < 0 := mul_neg_of_pos_of_neg hs hz
  have hB_pos : 0 < nbNormalizer α z n := nbNormalizer_pos_of_neg hα hz hn
  have hBsz_pos : 0 < nbNormalizer α (s * z) n := nbNormalizer_pos_of_neg hα hsz hn
  have hhs := (hasSum_tildeXPMF hα hsz hn).mul_left
    (Real.exp (z * (1 - s)) * (nbNormalizer α (s * z) n / nbNormalizer α z n))
  rw [mul_one] at hhs
  refine hhs.congr_fun fun m ↦ ?_
  by_cases hm : 1 ≤ m
  · simp only [tildeXPMF_def, ite_eq_left hm]
    have hpow : (-(s * z)) ^ m = s ^ m * (-z) ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    have hexp : Real.exp (z * (1 - s)) * Real.exp (s * z) = Real.exp z := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hB_ne := hB_pos.ne'
    have hBsz_ne := hBsz_pos.ne'
    symm
    calc
      Real.exp (z * (1 - s)) * (nbNormalizer α (s * z) n / nbNormalizer α z n) *
          ((nbNormalizer α (s * z) n)⁻¹ *
            (Real.exp (s * z) * ((-(s * z)) ^ m / (m.factorial : ℝ)) *
              (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α))))
        = (Real.exp (z * (1 - s)) * Real.exp (s * z)) *
            ((nbNormalizer α (s * z) n) * (nbNormalizer α (s * z) n)⁻¹) *
            (nbNormalizer α z n)⁻¹ *
            ((s ^ m * (-z) ^ m) / (m.factorial : ℝ)) *
            (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α)) := by
            rw [hpow]
            ring
      _ = Real.exp z * 1 * (nbNormalizer α z n)⁻¹ *
            ((s ^ m * (-z) ^ m) / (m.factorial : ℝ)) *
            (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α)) := by
            rw [hexp, mul_inv_cancel₀ hBsz_ne]
      _ = s ^ m * ((nbNormalizer α z n)⁻¹ *
            (Real.exp z * ((-z) ^ m / (m.factorial : ℝ)) *
              (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α)))) := by
            ring
  · simp [tildeXPMF_def, ite_eq_right hm]

/-- Concrete counterexample on genuine parameters ($\alpha = -1 < 0$, $z = -1 < 0$, $n = 1 \ge 1$,
$s = 1 / 2 \in [0, 1]$) showing that the unscaled ratio $B_n(\alpha, sz) / B_n(\alpha, z)$ in
`main.tex` line 505 differs from $\mathbb{E}[s^{\tilde{X}_{\alpha, z, n}}]$. -/
theorem tildeXPMF_pgf_counterexample_at_neg_one :
    (∑' m : ℕ, ((1 / 2 : ℝ)) ^ m * tildeXPMF (-1) (-1) 1 m) ≠
      nbNormalizer (-1) ((1 / 2 : ℝ) * (-1)) 1 / nbNormalizer (-1) (-1) 1 := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  have hz : (-1 : ℝ) < 0 := by norm_num
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hhs := hasSum_pow_mul_tildeXPMF hα hz hs (n := 1) le_rfl
  rw [hhs.tsum_eq]
  have hBsz_pos : 0 < nbNormalizer (-1) ((1 / 2 : ℝ) * (-1)) 1 :=
    nbNormalizer_pos_of_neg hα (mul_neg_of_pos_of_neg hs hz) le_rfl
  have hB_pos : 0 < nbNormalizer (-1) (-1) 1 :=
    nbNormalizer_pos_of_neg hα hz le_rfl
  have hrat_ne :
      nbNormalizer (-1) ((1 / 2 : ℝ) * (-1)) 1 / nbNormalizer (-1) (-1) 1 ≠ 0 :=
    div_ne_zero hBsz_pos.ne' hB_pos.ne'
  have hexp_ne : Real.exp ((-1 : ℝ) * (1 - 1 / 2)) ≠ 1 :=
    ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  intro heq
  apply hexp_ne
  exact mul_right_cancel₀ hrat_ne (heq.trans (one_mul _).symm)

end

end Papers.arxiv_2111_02731
