module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Li, Hongyu Qin, Jiwei Zhang,
   "Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations",
   arXiv:2101.04554, https://arxiv.org/abs/2101.04554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04554.ComplementaryConvolution

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Fractional Grönwall Inequality and Matrix Powers (Lemmas 3.3 and 2.2)

Formalizes the matrix power bounds (Lemma 3.3) and the refined discrete fractional Grönwall
inequality (Lemma 2.2) from Li, Qin, and Zhang (`arXiv:2101.04554`, `main.tex`), proved under
standard Lean axioms only:

- Nilpotency `lemma_3_3_i` ($J^i = 0$ for $i \ge n$).
- Analytic counterexample `lemma_3_3_ii_literal_false` showing that the literal statement of
  Lemma 3.3(ii) (omitting the factor $\Gamma(\alpha)^m$) fails for every $0 < \alpha < 1$,
  $\lambda > 0$, $\tau > 0$ at $m = 1$, $\sigma_2 = 0$.
- Repaired power bound `lemma_3_3_ii_repaired` with the exact factor $\Gamma(\alpha)^m$, and the
  Mittag-Leffler sum bound `sum_convMatrix_pow_mulVec_powerVec_le`.
- Cumulative matrix-power bounds `lemma_3_3_iii`, `lemma_3_3_iv`, `lemma_3_3_v`, `lemma_3_3_vi`,
  and `lemma_3_3_vi_literal`.
- Refined discrete fractional Grönwall inequality `lemma_2_2` (Lemma 2.2, eq. `frac-re`).
-/

namespace Papers.arxiv_2101_04554

open MeasureTheory NumericalAnalysis Set

public section

/-! ### Private Matrix, Mittag-Leffler, and Integral Helpers -/

private lemma convMatrix_nonneg {α lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (n : ℕ) (r c : Fin n) :
    0 ≤ convMatrix α lam τ n r c := by
  rw [convMatrix_apply]
  split_ifs
  · have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    have hp : 0 < compConv α (c.1 - r.1) := compConv_pos hα0 hα1 _
    positivity
  · exact le_rfl

private lemma matrix_pow_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r c, 0 ≤ A r c) : ∀ m : ℕ, ∀ r c, 0 ≤ (A ^ m) r c := by
  intro m
  induction m with
  | zero =>
    intro r c
    rw [pow_zero]
    by_cases h : r = c
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ m ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih r j) (hA j c)

private lemma mulVec_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r c, 0 ≤ A r c) {u v : Fin n → ℝ} (huv : ∀ c, u c ≤ v c) (r : Fin n) :
    A.mulVec u r ≤ A.mulVec v r := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (huv c) (hA r c)

private lemma convMatrix_mulVec_comp_sub (α lam τ : ℝ) (n : ℕ) (f : ℕ → ℝ) (r : Fin n) :
    (convMatrix α lam τ n).mulVec (fun c ↦ f (n - c.1)) r =
      (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
        ∑ i ∈ Finset.Ico 1 (n - r.1), compConv α (n - r.1 - i) * f i := by
  set c₀ := 2 * Real.Gamma (2 - α) * lam * τ ^ α
  simp only [Matrix.mulVec, dotProduct, convMatrix_apply]
  have hfilter :
      ∑ c : Fin n,
        (if r.1 < c.1 then c₀ * compConv α (c.1 - r.1) else 0) * f (n - c.1) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ r.1 < c.1),
        c₀ * (compConv α (c.1 - r.1) * f (n - c.1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> ring
  rw [hfilter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun c _ ↦ n - c.1) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_Ico]
    have := c.2
    omega
  · intro c₁ _ c₂ _ heq
    ext
    have h1 := c₁.2
    have h2 := c₂.2
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    refine ⟨⟨n - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    dsimp
    omega
  · intro c hc
    rw [Finset.mem_filter] at hc
    have h1 : n - r.1 - (n - c.1) = c.1 - r.1 := by have := c.2; omega
    rw [h1]

private lemma convMatrix_pow_eq_zero_of_lt (α lam τ : ℝ) (n : ℕ) :
    ∀ k : ℕ, ∀ r c : Fin n, c.1 < r.1 + k → ((convMatrix α lam τ n) ^ k) r c = 0 := by
  intro k
  induction k with
  | zero =>
    intro r c hlt
    rw [pow_zero]
    have hne : r ≠ c := fun h ↦ by subst h; omega
    exact Matrix.one_apply_ne hne
  | succ k ih =>
    intro r c hlt
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < r.1 + k
    · rw [ih r j hj, zero_mul]
    · have hnot : ¬ j.1 < c.1 := by omega
      rw [convMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]

private lemma mittagLeffler_mono {α β x y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLeffler α β x ≤ Real.mittagLeffler α β y := by
  have hx_sum := Real.hasSum_mittagLeffler hα β x
  have hy_sum := Real.hasSum_mittagLeffler hα β y
  rw [← hx_sum.tsum_eq, ← hy_sum.tsum_eq]
  refine hx_sum.summable.tsum_le_tsum (fun m ↦ ?_) hy_sum.summable
  have hG : 0 < Real.Gamma (α * (m : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy m) hG.le

private lemma one_le_gamma_mul_mittagLeffler {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 ≤ x) :
    1 ≤ Real.Gamma β * Real.mittagLeffler α β x := by
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have h0 : (Real.Gamma β)⁻¹ ≤ Real.mittagLeffler α β x := by
    rw [← Real.mittagLeffler_zero α β]
    exact mittagLeffler_mono hα hβ le_rfl hx
  calc (1 : ℝ) = Real.Gamma β * (Real.Gamma β)⁻¹ := (mul_inv_cancel₀ hG.ne').symm
    _ ≤ Real.Gamma β * Real.mittagLeffler α β x := mul_le_mul_of_nonneg_left h0 hG.le

private lemma gamma_two_sub_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (2 - α) < 1 := by
  set θ := 1 - α
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have h2α : Real.Gamma (2 - α) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ θ := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have : 2 - α - 1 = θ := by simp only [θ]; ring
    rw [this]
  have hG1 : (1 : ℝ) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) := by
    have h := Real.Gamma_eq_integral (show (0 : ℝ) < 1 by norm_num)
    rw [Real.Gamma_one] at h
    simpa [sub_self, Real.rpow_zero, mul_one] using h
  have hG2 : (1 : ℝ) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t := by
    have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one] at h
    simpa [Real.rpow_one] using h
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ θ) (Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 - α by linarith)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have : 2 - α - 1 = θ := by simp only [θ]; ring
    rw [this]
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 by norm_num)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [sub_self, Real.rpow_zero]
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    norm_num
  have hint_lin : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ((1 - θ) + θ * t)) (Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ ↦ (1 - θ) * Real.exp (-t) + θ * (Real.exp (-t) * t))
        (Ioi (0 : ℝ)) := (hint1.const_mul (1 - θ)).add (hint2.const_mul θ)
    refine h.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
  have hlin_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ((1 - θ) + θ * t) = 1 := by
    have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ((1 - θ) + θ * t) =
        ∫ t in Ioi (0 : ℝ), ((1 - θ) * Real.exp (-t) + θ * (Real.exp (-t) * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [heq, integral_add (hint1.const_mul (1 - θ)) (hint2.const_mul θ),
      integral_const_mul, integral_const_mul, ← hG1, ← hG2]
    ring
  have hpt_le : ∀ t ∈ Ioi (0 : ℝ), t ^ θ ≤ (1 - θ) + θ * t := by
    intro t ht
    have h := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - θ by linarith) hθ0.le
      zero_le_one ht.le (by ring)
    simpa [Real.one_rpow, one_mul, mul_one] using h
  have hpt_lt : ∀ t ∈ Ioi (1 : ℝ), t ^ θ < (1 - θ) + θ * t := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have h1 : Real.log (t ^ (-θ)) < t ^ (-θ) - 1 := by
      refine Real.log_lt_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _) ?_
      exact (Real.rpow_lt_one_of_one_lt_of_neg ht (by linarith)).ne
    have h2 : Real.log (t ^ (1 - θ)) < t ^ (1 - θ) - 1 := by
      refine Real.log_lt_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _) ?_
      exact (Real.one_lt_rpow ht (by linarith)).ne'
    rw [Real.log_rpow ht0] at h1 h2
    have hcomb : (1 : ℝ) < (1 - θ) * t ^ (-θ) + θ * t ^ (1 - θ) := by
      have hm1 := mul_lt_mul_of_pos_left h1 (show 0 < 1 - θ by linarith)
      have hm2 := mul_lt_mul_of_pos_left h2 hθ0
      linarith
    have hmul := mul_lt_mul_of_pos_right hcomb (Real.rpow_pos_of_pos ht0 θ)
    have hp1 : t ^ (-θ) * t ^ θ = 1 := by
      rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
    have hp2 : t ^ (1 - θ) * t ^ θ = t := by
      rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
    have hrhs : ((1 - θ) * t ^ (-θ) + θ * t ^ (1 - θ)) * t ^ θ = (1 - θ) + θ * t := by
      calc ((1 - θ) * t ^ (-θ) + θ * t ^ (1 - θ)) * t ^ θ
          = (1 - θ) * (t ^ (-θ) * t ^ θ) + θ * (t ^ (1 - θ) * t ^ θ) := by ring
        _ = (1 - θ) + θ * t := by rw [hp1, hp2]; ring
    linarith
  have hdiff_pos :
      0 < ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) * ((1 - θ) + θ * t) - Real.exp (-t) * t ^ θ) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (1 : ℝ) ⊆
          Function.support (fun t : ℝ ↦
            Real.exp (-t) * ((1 - θ) + θ * t) - Real.exp (-t) * t ^ θ) ∩ Ioi (0 : ℝ) := by
        intro t ht
        refine ⟨?_, lt_trans zero_lt_one ht⟩
        have hlt : Real.exp (-t) * t ^ θ < Real.exp (-t) * ((1 - θ) + θ * t) :=
          mul_lt_mul_of_pos_left (hpt_lt t ht) (Real.exp_pos _)
        exact (sub_pos.mpr hlt).ne'
      have hvol : (0 : ENNReal) < volume (Ioi (1 : ℝ)) := by simp
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hle : Real.exp (-t) * t ^ θ ≤ Real.exp (-t) * ((1 - θ) + θ * t) :=
        mul_le_mul_of_nonneg_left (hpt_le t ht) (Real.exp_pos _).le
      exact sub_nonneg.mpr hle
    · exact hint_lin.sub hint0
  rw [integral_sub hint_lin hint0, hlin_val, ← h2α] at hdiff_pos
  linarith

private lemma rpow_add_one_le {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    (s + 1) ^ α ≤ s ^ α + 1 := by
  have hs1 : 0 < s + 1 := by linarith
  have h1 : s / (s + 1) ≤ (s / (s + 1)) ^ α :=
    Real.self_le_rpow_of_le_one (by positivity) (by rw [div_le_one hs1]; linarith) hα1.le
  have h2 : 1 / (s + 1) ≤ (1 / (s + 1)) ^ α :=
    Real.self_le_rpow_of_le_one (by positivity) (by rw [div_le_one hs1]; linarith) hα1.le
  have hsum : (1 : ℝ) ≤ (s / (s + 1)) ^ α + (1 / (s + 1)) ^ α := by
    have hadd : s / (s + 1) + 1 / (s + 1) = 1 := by field_simp [hs1.ne']
    linarith
  rw [Real.div_rpow hs.le hs1.le, Real.div_rpow zero_le_one hs1.le, Real.one_rpow] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_pos_of_pos hs1 α).le
  have hne : (s + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hs1 α).ne'
  have hrhs : (s ^ α / (s + 1) ^ α + 1 / (s + 1) ^ α) * (s + 1) ^ α = s ^ α + 1 := by
    field_simp [hne]
  linarith

private lemma sum_integral_Ioo_nat' {g : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioo (a : ℝ) (b : ℝ))) :
    ∑ k ∈ Finset.Ico a b, ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), g s =
      ∫ s in Ioo (a : ℝ) (b : ℝ), g s := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsub1 : Ioo (a : ℝ) (b : ℝ) ⊆ Ioo (a : ℝ) ((b + 1 : ℕ) : ℝ) :=
      Ioo_subset_Ioo_right (by exact_mod_cast Nat.le_succ b)
    have hsub2 : Ioo (b : ℝ) ((b + 1 : ℕ) : ℝ) ⊆ Ioo (a : ℝ) ((b + 1 : ℕ) : ℝ) :=
      Ioo_subset_Ioo_left (by exact_mod_cast hab)
    have hg1 : IntegrableOn g (Ioo (a : ℝ) (b : ℝ)) := hg.mono_set hsub1
    have hg2 : IntegrableOn g (Ioo (b : ℝ) ((b + 1 : ℕ) : ℝ)) := hg.mono_set hsub2
    rw [Finset.sum_Ico_succ_top hab, ih hg1]
    have hi1 : IntervalIntegrable g volume (a : ℝ) (b : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hab)).mpr hg1
    have hi2 : IntervalIntegrable g volume (b : ℝ) ((b + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast Nat.le_succ b)).mpr hg2
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by exact_mod_cast hab),
      ← intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ b),
      ← intervalIntegral.integral_of_le (by exact_mod_cast (hab.trans (Nat.le_succ b)))]
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

private lemma l1Coeff_eq_integral_Ioo {α : ℝ} (hα1 : α < 1) {n k : ℕ} (hkn : k < n) :
    l1Coeff α (n - (k + 1)) =
      (1 - α) * ∫ s in Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (-α) := by
  have hk_lt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk_lt,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) (n : ℝ),
    integral_rpow (Or.inl (by linarith))]
  rw [l1Coeff_def]
  have h1 : ((n - (k + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    have : n - (k + 1) + 1 = n - k := by omega
    rw [this, Nat.cast_sub hkn.le]
  have h2 : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn]
  rw [h1, h2, show -α + 1 = 1 - α by ring]
  have hne : 1 - α ≠ 0 := by linarith
  field_simp [hne]

private lemma sum_compConv_mul_caputoL1Diff {α τ : ℝ} (hα1 : α < 1) (hτ : 0 < τ)
    (y : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k,
        compConv α (k - j) * (Real.Gamma (2 - α) * τ ^ α * caputoL1Diff α τ y j) =
      y k - y 0 := by
  have hτa : (0 : ℝ) < τ ^ α := Real.rpow_pos_of_pos hτ α
  calc ∑ j ∈ Finset.Icc 1 k,
          compConv α (k - j) * (Real.Gamma (2 - α) * τ ^ α * caputoL1Diff α τ y j)
      = ∑ j ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 j,
          compConv α (k - j) * l1Coeff α (j - m) * (y m - y (m - 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [caputoL1Diff_eq_sum_sub, mul_assoc (Real.Gamma (2 - α)), mul_div_cancel₀ _ hτa.ne',
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [l1Coeff_eq_gamma_mul_caputoL1Weight hα1]
        ring
    _ = ∑ m ∈ Finset.Icc 1 k,
          (∑ j ∈ Finset.Icc m k, compConv α (k - j) * l1Coeff α (j - m)) * (y m - y (m - 1)) := by
        simp_rw [Finset.sum_mul]
        have hlhs : ∑ j ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 j,
            compConv α (k - j) * l1Coeff α (j - m) * (y m - y (m - 1)) =
            ∑ j ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 k with m ≤ j,
              compConv α (k - j) * l1Coeff α (j - m) * (y m - y (m - 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hset : Finset.Icc 1 j = (Finset.Icc 1 k).filter (fun m ↦ m ≤ j) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hj).2; omega
          rw [hset]
        have hrhs : ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc m k,
            compConv α (k - j) * l1Coeff α (j - m) * (y m - y (m - 1)) =
            ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k with m ≤ j,
              compConv α (k - j) * l1Coeff α (j - m) * (y m - y (m - 1)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hset : Finset.Icc m k = (Finset.Icc 1 k).filter (fun j ↦ m ≤ j) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hm).1; omega
          rw [hset]
        rw [hlhs, hrhs]
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 k, (y m - y (m - 1)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk := (Finset.mem_Icc.mp hm).2
        rw [lemma_3_1_ii hα1 hmk, one_mul]
    _ = y k - y 0 := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        have hlen : k + 1 - 1 = k := by omega
        rw [hlen]
        have hterm : ∀ m ∈ Finset.range k, y (1 + m) - y (1 + m - 1) = y (m + 1) - y m := by
          intro m _
          rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]

private lemma le_pow_mulVec_add_sum {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : ∀ r c, 0 ≤ J r c) {Y b : Fin n → ℝ} (hstep : ∀ r, Y r ≤ J.mulVec Y r + b r) :
    ∀ m : ℕ, ∀ r : Fin n,
      Y r ≤ (J ^ m).mulVec Y r + ∑ j ∈ Finset.range m, (J ^ j).mulVec b r := by
  intro m
  induction m with
  | zero =>
    intro r
    simp
  | succ m ih =>
    intro r
    have hpow_nonneg := matrix_pow_nonneg hJ m
    have hmono : (J ^ m).mulVec Y r ≤ (J ^ m).mulVec (J.mulVec Y + b) r :=
      mulVec_mono hpow_nonneg (fun c ↦ hstep c) r
    have hadd : (J ^ m).mulVec (J.mulVec Y + b) r =
        (J ^ (m + 1)).mulVec Y r + (J ^ m).mulVec b r := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
      rfl
    rw [Finset.sum_range_succ]
    linarith [ih r, hmono, hadd]

/-! ### Lemma 3.3: Convolution Matrix Powers and Bounds -/

/-- Lemma 3.3(i) (`main.tex:610`): the strictly upper triangular $n \times n$ convolution
matrix `convMatrix α lam τ n` satisfies $J^i = 0$ for all $i \ge n$. -/
theorem lemma_3_3_i {α lam τ : ℝ} {n i : ℕ} (hi : n ≤ i) :
    (convMatrix α lam τ n) ^ i = 0 := by
  have hJn : (convMatrix α lam τ n) ^ n = 0 := by
    ext r c
    exact convMatrix_pow_eq_zero_of_lt α lam τ n n r c (by have := c.2; omega)
  have hsplit : i = n + (i - n) := by omega
  rw [hsplit, pow_add, hJn, zero_mul]

/-- Disproof of the literal statement of Lemma 3.3(ii) (`main.tex:611-615`): for every
$0 < \alpha < 1$, $\lambda > 0$, and $\tau > 0$, the literal bound (which omits the factor
$\Gamma(\alpha)^m$) fails at $m = 1$, $\sigma_2 = 0$ for sufficiently large $n$. -/
theorem lemma_3_3_ii_literal_false {α lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) :
    ∃ n : ℕ, 1 ≤ n ∧
      ¬ (∀ r : Fin n,
        ((convMatrix α lam τ n) ^ 1).mulVec (powerVec 0 n) r ≤
          (Real.Gamma (1 - 0) * (2 * Real.Gamma (2 - α) * lam * τ ^ α) ^ 1 /
            Real.Gamma (1 - 0 + 1 * α)) * ((n - r.1 : ℕ) : ℝ) ^ (1 * α - 0)) := by
  by_contra h
  push Not at h
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hGsub : 0 < 1 - Real.Gamma (2 - α) := sub_pos.mpr (gamma_two_sub_lt_one hα0 hα1)
  have hc₀ : 0 < 2 * Real.Gamma (2 - α) * lam * τ ^ α := by
    have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    positivity
  set S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, compConv α k
  -- Step 1: Extract the partial-sum bound `S m ≤ 1 + m^α / Γ(1 + α)` for every `m ≥ 1`.
  have hS_bound : ∀ m : ℕ, 1 ≤ m → S m ≤ 1 + (m : ℝ) ^ α / Real.Gamma (1 + α) := by
    intro m hm
    have hr := h m hm ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    simp only [pow_one, sub_zero, one_mul, Real.Gamma_one, Nat.sub_zero] at hr
    have hp0 : powerVec 0 m = fun c : Fin m ↦ (fun _ : ℕ ↦ (1 : ℝ)) (m - c.1) := by
      ext c; exact powerVec_zero m c
    rw [hp0, convMatrix_mulVec_comp_sub (f := fun _ ↦ 1)] at hr
    simp only [Nat.sub_zero, mul_one] at hr
    have hsum_eq : ∑ i ∈ Finset.Ico 1 m, compConv α (m - i) =
        ∑ k ∈ Finset.Ico 1 m, compConv α k := by
      refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨m - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hsum_eq] at hr
    have hle : ∑ k ∈ Finset.Ico 1 m, compConv α k ≤ (m : ℝ) ^ α / Real.Gamma (1 + α) := by
      have hmul : (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
            (∑ k ∈ Finset.Ico 1 m, compConv α k) ≤
          (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
            ((m : ℝ) ^ α / Real.Gamma (1 + α)) :=
        hr.trans_eq (by ring)
      exact le_of_mul_le_mul_left hmul hc₀
    have hS_split : S m = 1 + ∑ k ∈ Finset.Ico 1 m, compConv α k := by
      simp only [S]
      have hset : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert (by simp), compConv_zero]
    linarith
  -- Step 2: Derive `(1 - Γ(2 - α)) * n^α ≤ 1 + 1 / Γ(1 + α)` for all `n ≥ 1`.
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (1 - Real.Gamma (2 - α)) * (n : ℝ) ^ α ≤ 1 + 1 / Real.Gamma (1 + α) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    -- Summation by parts: `∑_{m=1}^n S_m * a_{n-m} = n`.
    have hsbp : ∑ m ∈ Finset.Icc 1 n, S m * l1Coeff α (n - m) = (n : ℝ) := by
      have h1 : ∑ m ∈ Finset.Icc 1 n, S m * l1Coeff α (n - m) =
          ∑ k ∈ Finset.range n,
            compConv α k * ∑ m ∈ Finset.Icc (k + 1) n, l1Coeff α (n - m) := by
        simp_rw [S, Finset.sum_mul, Finset.mul_sum]
        have hlhs : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range m,
              compConv α k * l1Coeff α (n - m) =
            ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range n with k < m,
              compConv α k * l1Coeff α (n - m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hset : Finset.range m = (Finset.range n).filter (fun k ↦ k < m) := by
            ext k; simp only [Finset.mem_range, Finset.mem_filter]
            have := (Finset.mem_Icc.mp hm).2; omega
          rw [hset]
        have hrhs : ∑ k ∈ Finset.range n, ∑ m ∈ Finset.Icc (k + 1) n,
              compConv α k * l1Coeff α (n - m) =
            ∑ k ∈ Finset.range n, ∑ m ∈ Finset.Icc 1 n with k < m,
              compConv α k * l1Coeff α (n - m) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hset : Finset.Icc (k + 1) n = (Finset.Icc 1 n).filter (fun m ↦ k < m) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          rw [hset]
        rw [hlhs, hrhs]
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [h1, ← sum_compConv_mul_rpow_one_sub hα1 n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      congr 1
      rw [← sum_l1Coeff_range hα1 (n - k)]
      refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m _; rfl
    -- Substitute `hS_bound`.
    have ha_sum : ∑ m ∈ Finset.Icc 1 n, l1Coeff α (n - m) = (n : ℝ) ^ (1 - α) := by
      rw [← sum_l1Coeff_range hα1 n]
      refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m _; rfl
    have hstep1 : (n : ℝ) ≤ (n : ℝ) ^ (1 - α) +
        (1 / Real.Gamma (1 + α)) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ α * l1Coeff α (n - m) := by
      calc (n : ℝ)
          = ∑ m ∈ Finset.Icc 1 n, S m * l1Coeff α (n - m) := hsbp.symm
        _ ≤ ∑ m ∈ Finset.Icc 1 n,
              (1 + (m : ℝ) ^ α / Real.Gamma (1 + α)) * l1Coeff α (n - m) :=
            Finset.sum_le_sum fun m hm ↦
              mul_le_mul_of_nonneg_right (hS_bound m (Finset.mem_Icc.mp hm).1)
                (l1Coeff_pos hα1 _).le
        _ = (∑ m ∈ Finset.Icc 1 n, l1Coeff α (n - m)) +
              (1 / Real.Gamma (1 + α)) *
                ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ α * l1Coeff α (n - m) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = (n : ℝ) ^ (1 - α) +
              (1 / Real.Gamma (1 + α)) *
                ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ α * l1Coeff α (n - m) := by
            rw [ha_sum]
    -- Integral upper bound on `∑ m ∈ Icc 1 n, m^α * a_{n - m}`.
    have hint_k : IntegrableOn (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α)) (Ioo (0 : ℝ) (n : ℝ)) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (n : ℝ) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α)) volume 0 (n : ℝ) := by
        simpa [sub_zero, sub_self] using (h0.comp_sub_left (n : ℝ)).symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hn_pos.le).mp h1
    have hint_s : IntegrableOn (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * s ^ α)
        (Ioo (0 : ℝ) (n : ℝ)) := by
      have hcont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Icc (0 : ℝ) (n : ℝ)) :=
        (Real.continuous_rpow_const hα0.le).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * s ^ α)
          (volume.restrict (Ioo (0 : ℝ) (n : ℝ))) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine ContinuousOn.mul ?_ (Real.continuous_rpow_const hα0.le).continuousOn
        exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_pos.mpr hs.2).ne'
      refine (hint_k.norm.const_mul M).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1.le, hs.2.le⟩) (norm_nonneg _)
    have hint_sum : IntegrableOn (fun s : ℝ ↦ (s ^ α + 1) * ((n : ℝ) - s) ^ (-α))
        (Ioo (0 : ℝ) (n : ℝ)) := by
      refine (hint_s.add hint_k).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.add_apply]; ring
    have hsum_int : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ α * l1Coeff α (n - m) ≤
        (1 - α) * ∫ s in Ioo (0 : ℝ) (n : ℝ), (s ^ α + 1) * ((n : ℝ) - s) ^ (-α) := by
      have hshift : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ α * l1Coeff α (n - m) =
          ∑ k ∈ Finset.Ico 0 n, ((k + 1 : ℕ) : ℝ) ^ α * l1Coeff α (n - (k + 1)) := by
        refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro m hm; rw [Finset.mem_Icc] at hm
          have : m - 1 + 1 = m := by omega
          rw [this]
      rw [hshift]
      have h0cast : (0 : ℝ) = ((0 : ℕ) : ℝ) := by simp
      rw [h0cast, ← sum_integral_Ioo_nat' (Nat.zero_le n) (by simpa using hint_sum),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [l1Coeff_eq_integral_Ioo hα1 hk.2, ← mul_assoc, mul_comm (((k + 1 : ℕ) : ℝ) ^ α),
        mul_assoc, ← integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hsub : Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ioo (0 : ℝ) (n : ℝ) :=
        Ioo_subset_Ioo (Nat.cast_nonneg k) (by exact_mod_cast hk.2)
      refine setIntegral_mono_on ((hint_k.mono_set hsub).const_mul _)
        (hint_sum.mono_set hsub) measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg k) hs.1
      have hns : 0 < (n : ℝ) - s := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
        linarith [hs.2]
      have hpow : ((k + 1 : ℕ) : ℝ) ^ α ≤ s ^ α + 1 := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ s + 1 := by push_cast; linarith [hs.1]
        exact (Real.rpow_le_rpow (by positivity) hle hα0.le).trans (rpow_add_one_le hα0 hα1 hs_pos)
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hns.le _)
    have heval1 : (1 - α) * ∫ s in Ioo (0 : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (-α) * s ^ α =
        Real.Gamma (2 - α) * Real.Gamma (1 + α) * (n : ℝ) := by
      have hrl := riemannLiouvilleIntegral_sub_rpow (α := 1 - α) (β := α) (a := 0) (x := (n : ℝ))
        (by linarith) (by linarith) hn_pos
      rw [riemannLiouvilleIntegral_def] at hrl
      simp only [sub_zero, smul_eq_mul, div_mul_eq_mul_div, integral_div] at hrl
      have hG1sub : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hmul := congr_arg (Real.Gamma (1 - α) * ·) hrl
      rw [mul_div_cancel₀ _ hG1sub.ne'] at hmul
      have hexp1 : 1 - α - 1 = -α := by ring
      have hexp2 : α + 1 = 1 + α := by ring
      have hexp3 : 1 - α + α + 1 = 2 := by ring
      have hexp4 : 1 - α + α = 1 := by ring
      rw [hexp1, hexp2, hexp3, hexp4, Real.rpow_one] at hmul
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one]
      rw [hG2, div_one] at hmul
      have hGrec : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
        rw [show (2 : ℝ) - α = (1 - α) + 1 by ring]
        exact Real.Gamma_add_one (by linarith)
      rw [hmul, hGrec]
      ring
    have heval2 : (1 - α) * ∫ s in Ioo (0 : ℝ) (n : ℝ), ((n : ℝ) - s) ^ (-α) =
        (n : ℝ) ^ (1 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn_pos.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) (n : ℝ),
        sub_self, sub_zero, integral_rpow (Or.inl (by linarith)),
        show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
      have hne : 1 - α ≠ 0 := by linarith
      field_simp [hne]
    have hint_eval : (1 - α) * ∫ s in Ioo (0 : ℝ) (n : ℝ), (s ^ α + 1) * ((n : ℝ) - s) ^ (-α) =
        Real.Gamma (2 - α) * Real.Gamma (1 + α) * (n : ℝ) + (n : ℝ) ^ (1 - α) := by
      have hcongr : ∫ s in Ioo (0 : ℝ) (n : ℝ), (s ^ α + 1) * ((n : ℝ) - s) ^ (-α) =
          ∫ s in Ioo (0 : ℝ) (n : ℝ),
            (((n : ℝ) - s) ^ (-α) * s ^ α + ((n : ℝ) - s) ^ (-α)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      rw [hcongr, integral_add hint_s hint_k, mul_add, heval1, heval2]
    have hstep2 : (n : ℝ) ≤ Real.Gamma (2 - α) * (n : ℝ) +
        (1 + 1 / Real.Gamma (1 + α)) * (n : ℝ) ^ (1 - α) := by
      have hmul := mul_le_mul_of_nonneg_left (hsum_int.trans_eq hint_eval)
        (show 0 ≤ 1 / Real.Gamma (1 + α) by positivity)
      have hsimp : (1 / Real.Gamma (1 + α)) *
          (Real.Gamma (2 - α) * Real.Gamma (1 + α) * (n : ℝ) + (n : ℝ) ^ (1 - α)) =
          Real.Gamma (2 - α) * (n : ℝ) + (1 / Real.Gamma (1 + α)) * (n : ℝ) ^ (1 - α) := by
        field_simp [hG1α.ne']
      linarith
    have hfactor : (n : ℝ) = (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hn_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
    have hpow_pos : 0 < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hn_pos _
    have hineq : ((1 - Real.Gamma (2 - α)) * (n : ℝ) ^ α) * (n : ℝ) ^ (1 - α) ≤
        (1 + 1 / Real.Gamma (1 + α)) * (n : ℝ) ^ (1 - α) := by
      nlinarith
    exact le_of_mul_le_mul_right hineq hpow_pos
  -- Step 3: Pick `n` large enough to contradict `hbound`.
  set M := (1 + 1 / Real.Gamma (1 + α)) / (1 - Real.Gamma (2 - α)) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (1 : ℝ) (M ^ (1 / α)))
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    exact_mod_cast this.le
  have hpow_gt : M < (n : ℝ) ^ α := by
    have hlt : M ^ (1 / α) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hM_pos.le _) hlt hα0
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hr
  have hcontra := hbound n hn1
  have hmul : (1 + 1 / Real.Gamma (1 + α)) + (1 - Real.Gamma (2 - α)) <
      (1 - Real.Gamma (2 - α)) * (n : ℝ) ^ α := by
    have h1 := mul_lt_mul_of_pos_left hpow_gt hGsub
    have h2 : (1 - Real.Gamma (2 - α)) * M =
        (1 + 1 / Real.Gamma (1 + α)) + (1 - Real.Gamma (2 - α)) := by
      simp only [M]; field_simp [hGsub.ne']
    linarith
  linarith

/-- Repaired Lemma 3.3(ii) (`main.tex:611-615`): restoring the missing factor $\Gamma(\alpha)^m$,
for all $0 < \alpha < 1$, $\sigma_2 < 1$, $\lambda \ge 0$, $\tau > 0$, $n, m \in \mathbb{N}$, and
$r \in \mathrm{Fin}\,n$,
$(J^m Z_2)_r \le \frac{\Gamma(1 - \sigma_2) (2 \Gamma(2 - \alpha) \Gamma(\alpha) \lambda
\tau^\alpha)^m}{\Gamma(1 - \sigma_2 + m \alpha)} (n - r)^{m\alpha - \sigma_2}$. -/
theorem lemma_3_3_ii_repaired {α σ₂ lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ₂ : σ₂ < 1) (hlam : 0 ≤ lam) (hτ : 0 < τ) (n m : ℕ) (r : Fin n) :
    ((convMatrix α lam τ n) ^ m).mulVec (powerVec σ₂ n) r ≤
      (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * τ ^ α) ^ m /
        Real.Gamma (1 - σ₂ + (m : ℝ) * α)) *
        ((n - r.1 : ℕ) : ℝ) ^ ((m : ℝ) * α - σ₂) := by
  induction m generalizing r with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, powerVec_apply, Nat.cast_zero, zero_mul, add_zero,
      mul_one, zero_sub]
    have hG : Real.Gamma (1 - σ₂) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [div_self hG, one_mul]
  | succ m ih =>
    set c_m := Real.Gamma (1 - σ₂) *
      (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * τ ^ α) ^ m /
      Real.Gamma (1 - σ₂ + (m : ℝ) * α)
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hG1 : 0 < Real.Gamma (1 - σ₂) := Real.Gamma_pos_of_pos (by linarith)
    have hGm : 0 < Real.Gamma (1 - σ₂ + (m : ℝ) * α) := Real.Gamma_pos_of_pos (by positivity)
    have hGm1 : 0 < Real.Gamma (1 - σ₂ + ((m + 1 : ℕ) : ℝ) * α) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    have hcm_nonneg : 0 ≤ c_m := by positivity
    have hmono : ((convMatrix α lam τ n) ^ (m + 1)).mulVec (powerVec σ₂ n) r ≤
        (convMatrix α lam τ n).mulVec
          (fun c ↦ c_m * ((n - c.1 : ℕ) : ℝ) ^ ((m : ℝ) * α - σ₂)) r := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact mulVec_mono (convMatrix_nonneg hα0 hα1 hlam hτ n) ih r
    refine hmono.trans ?_
    rw [convMatrix_mulVec_comp_sub (f := fun i ↦ c_m * (i : ℝ) ^ ((m : ℝ) * α - σ₂))]
    have hpull :
        ∑ i ∈ Finset.Ico 1 (n - r.1),
          compConv α (n - r.1 - i) * (c_m * (i : ℝ) ^ ((m : ℝ) * α - σ₂)) =
        c_m * ∑ i ∈ Finset.Ico 1 (n - r.1),
          compConv α (n - r.1 - i) * (i : ℝ) ^ (-(σ₂ - (m : ℝ) * α)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : (m : ℝ) * α - σ₂ = -(σ₂ - (m : ℝ) * α) := by ring
      rw [hexp]; ring
    rw [hpull]
    have hγ : σ₂ - (m : ℝ) * α < 1 := by
      have : 0 ≤ (m : ℝ) * α := by positivity
      linarith
    have hk : 1 ≤ n - r.1 := by have := r.2; omega
    have hsum := sum_compConv_mul_rpow_Ico_le hα0 hα1 hγ hk
    have hfac_nonneg : 0 ≤ (2 * Real.Gamma (2 - α) * lam * τ ^ α) * c_m := by positivity
    calc (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
          (c_m * ∑ i ∈ Finset.Ico 1 (n - r.1),
            compConv α (n - r.1 - i) * (i : ℝ) ^ (-(σ₂ - (m : ℝ) * α)))
        = ((2 * Real.Gamma (2 - α) * lam * τ ^ α) * c_m) *
            ∑ i ∈ Finset.Ico 1 (n - r.1),
              compConv α (n - r.1 - i) * (i : ℝ) ^ (-(σ₂ - (m : ℝ) * α)) := by ring
      _ ≤ ((2 * Real.Gamma (2 - α) * lam * τ ^ α) * c_m) *
            (Real.Gamma α *
              (Real.Gamma (1 - (σ₂ - (m : ℝ) * α)) /
                Real.Gamma (1 - (σ₂ - (m : ℝ) * α) + α)) *
              ((n - r.1 : ℕ) : ℝ) ^ (α - (σ₂ - (m : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left hsum hfac_nonneg
      _ = (Real.Gamma (1 - σ₂) *
            (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * τ ^ α) ^ (m + 1) /
            Real.Gamma (1 - σ₂ + ((m + 1 : ℕ) : ℝ) * α)) *
            ((n - r.1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α - σ₂) := by
          have heq1 : 1 - (σ₂ - (m : ℝ) * α) = 1 - σ₂ + (m : ℝ) * α := by ring
          have heq2 : 1 - (σ₂ - (m : ℝ) * α) + α = 1 - σ₂ + ((m + 1 : ℕ) : ℝ) * α := by
            push_cast; ring
          have heq3 : α - (σ₂ - (m : ℝ) * α) = ((m + 1 : ℕ) : ℝ) * α - σ₂ := by
            push_cast; ring
          rw [heq2, heq1, heq3, pow_succ]
          simp only [c_m]
          field_simp [hGm.ne', hGm1.ne']

/-- Mittag-Leffler upper bound for the full finite geometric sum
$\sum_{m = 0}^{n - 1} (J^m Z_\gamma)_r$ for any exponent $\gamma < 1$. -/
theorem sum_convMatrix_pow_mulVec_powerVec_le {α γ lam τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : γ < 1) (hlam : 0 ≤ lam) (hτ : 0 < τ) (n : ℕ) (r : Fin n) :
    (∑ m ∈ Finset.range n, ((convMatrix α lam τ n) ^ m).mulVec (powerVec γ n) r) ≤
      Real.Gamma (1 - γ) * ((n - r.1 : ℕ) : ℝ) ^ (-γ) *
        Real.mittagLeffler α (1 - γ)
          (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * (((n - r.1 : ℕ) : ℝ) * τ) ^ α) := by
  set k : ℕ := n - r.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := r.2; omega
    positivity
  set z := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * ((k : ℝ) * τ) ^ α
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hz_nonneg : 0 ≤ z := by positivity
  have hterm : ∀ m ∈ Finset.range n,
      ((convMatrix α lam τ n) ^ m).mulVec (powerVec γ n) r ≤
        (Real.Gamma (1 - γ) * (k : ℝ) ^ (-γ)) *
          (z ^ m / Real.Gamma (α * (m : ℝ) + (1 - γ))) := by
    intro m _
    refine (lemma_3_3_ii_repaired hα0 hα1 hγ hlam hτ n m r).trans_eq ?_
    have hpow : (k : ℝ) ^ ((m : ℝ) * α - γ) = (k : ℝ) ^ (-γ) * ((k : ℝ) ^ α) ^ m := by
      rw [show (m : ℝ) * α - γ = -γ + α * (m : ℝ) by ring,
        Real.rpow_add hk_pos, Real.rpow_mul hk_pos.le, Real.rpow_natCast]
    have hmul_pow : ((k : ℝ) * τ) ^ α = (k : ℝ) ^ α * τ ^ α :=
      Real.mul_rpow hk_pos.le hτ.le
    have hz_eq : z ^ m =
        (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * τ ^ α) ^ m * ((k : ℝ) ^ α) ^ m := by
      simp only [z, hmul_pow]
      rw [← mul_pow]
      congr 1; ring
    have hGeq : 1 - γ + (m : ℝ) * α = α * (m : ℝ) + (1 - γ) := by ring
    rw [hpow, hz_eq, hGeq]
    ring
  calc ∑ m ∈ Finset.range n, ((convMatrix α lam τ n) ^ m).mulVec (powerVec γ n) r
      ≤ ∑ m ∈ Finset.range n,
          (Real.Gamma (1 - γ) * (k : ℝ) ^ (-γ)) *
            (z ^ m / Real.Gamma (α * (m : ℝ) + (1 - γ))) :=
        Finset.sum_le_sum hterm
    _ = (Real.Gamma (1 - γ) * (k : ℝ) ^ (-γ)) *
          ∑ m ∈ Finset.range n, z ^ m / Real.Gamma (α * (m : ℝ) + (1 - γ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.Gamma (1 - γ) * (k : ℝ) ^ (-γ)) * Real.mittagLeffler α (1 - γ) z := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum := Real.hasSum_mittagLeffler hα0 (1 - γ) z
        exact sum_le_hasSum (Finset.range n) (fun m _ ↦
          div_nonneg (pow_nonneg hz_nonneg m)
            (Real.Gamma_pos_of_pos (by positivity)).le) hsum

/-- Lemma 3.3(iii) (`main.tex:616-619`): for $0 < \alpha < 1$, $\sigma_2 < 1$, $\lambda \ge 0$,
and $T > 0$, there exists $C > 0$ depending only on $\alpha, \sigma_2, \lambda, T$ such that
whenever $n \ge 1$, $i \ge n$, and $n \tau \le T$,
$\sum_{j = 1}^i (J^j Z_2)_r \le C \tau^\alpha (n - r)^{\alpha - \sigma_2}
E_{\alpha, 1 - \sigma_2}(2 \Gamma(2 - \alpha) \lambda ((n - r)\tau)^\alpha)$. -/
theorem lemma_3_3_iii {α σ₂ lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ₂ : σ₂ < 1) (hlam : 0 ≤ lam) (hT : 0 < T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n i : ℕ), 1 ≤ n → n ≤ i → (n : ℝ) * τ ≤ T →
      ∀ r : Fin n,
        (∑ j ∈ Finset.Icc 1 i, ((convMatrix α lam τ n) ^ j).mulVec (powerVec σ₂ n) r) ≤
          C * τ ^ α * (((n - r.1 : ℕ) : ℝ) ^ (α - σ₂) *
            Real.mittagLeffler α (1 - σ₂)
              (2 * Real.Gamma (2 - α) * lam * (((n - r.1 : ℕ) : ℝ) * τ) ^ α)) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (1 - σ₂) := Real.Gamma_pos_of_pos (by linarith)
  set zT := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * T ^ α
  have hzT_nonneg : 0 ≤ zT := by positivity
  have hMLT_pos : 0 < Real.mittagLeffler α (1 - σ₂ + α) zT :=
    Real.mittagLeffler_pos hα0 (by linarith) hzT_nonneg
  set C := (1 + 2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
    (Real.Gamma (1 - σ₂)) ^ 2 * Real.mittagLeffler α (1 - σ₂ + α) zT
  refine ⟨C, by positivity, fun τ hτ n i hn hni hnT r ↦ ?_⟩
  set k : ℕ := n - r.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := r.2; omega
    positivity
  have hkt_le : (k : ℝ) * τ ≤ T := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n r.1
    exact (mul_le_mul_of_nonneg_right hk_le hτ.le).trans hnT
  -- Truncate the sum to `j ∈ Ico 1 n` using `lemma_3_3_i`, then reindex `j = m + 1`.
  have htrunc :
      ∑ j ∈ Finset.Icc 1 i, ((convMatrix α lam τ n) ^ j).mulVec (powerVec σ₂ n) r =
      ∑ m ∈ Finset.range (n - 1),
        ((convMatrix α lam τ n) ^ (m + 1)).mulVec (powerVec σ₂ n) r := by
    have hsplit : ∑ j ∈ Finset.Icc 1 i,
          ((convMatrix α lam τ n) ^ j).mulVec (powerVec σ₂ n) r =
        ∑ j ∈ Finset.Ico 1 n,
          ((convMatrix α lam τ n) ^ j).mulVec (powerVec σ₂ n) r := by
      symm
      refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico] at hnot
        rw [lemma_3_3_i (show n ≤ j by omega), Matrix.zero_mulVec, Pi.zero_apply]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      have : j - 1 + 1 = j := by omega
      rw [this]
  rw [htrunc]
  set zk := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * ((k : ℝ) * τ) ^ α
  have hzk_nonneg : 0 ≤ zk := by positivity
  have hzk_le : zk ≤ zT := by
    simp only [zk, zT]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hkt_le hα0.le) (by positivity)
  have hterm : ∀ m ∈ Finset.range (n - 1),
      ((convMatrix α lam τ n) ^ (m + 1)).mulVec (powerVec σ₂ n) r ≤
        (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
          τ ^ α * (k : ℝ) ^ (α - σ₂)) *
          (zk ^ m / Real.Gamma (α * (m : ℝ) + (1 - σ₂ + α))) := by
    intro m _
    refine (lemma_3_3_ii_repaired hα0 hα1 hσ₂ hlam hτ n (m + 1) r).trans_eq ?_
    have hpow : (k : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α - σ₂) =
        (k : ℝ) ^ (α - σ₂) * ((k : ℝ) ^ α) ^ m := by
      rw [show ((m + 1 : ℕ) : ℝ) * α - σ₂ = (α - σ₂) + α * (m : ℝ) by push_cast; ring,
        Real.rpow_add hk_pos, Real.rpow_mul hk_pos.le, Real.rpow_natCast]
    have hmul_pow : ((k : ℝ) * τ) ^ α = (k : ℝ) ^ α * τ ^ α :=
      Real.mul_rpow hk_pos.le hτ.le
    have hzk_pow : zk ^ m =
        (2 * Real.Gamma (2 - α) * Real.Gamma α * lam * τ ^ α) ^ m * ((k : ℝ) ^ α) ^ m := by
      simp only [zk, hmul_pow]
      rw [← mul_pow]
      congr 1; ring
    have hGeq : 1 - σ₂ + ((m + 1 : ℕ) : ℝ) * α = α * (m : ℝ) + (1 - σ₂ + α) := by
      push_cast; ring
    rw [pow_succ', hpow, hzk_pow, hGeq]
    ring
  have hsum_le : ∑ m ∈ Finset.range (n - 1),
        ((convMatrix α lam τ n) ^ (m + 1)).mulVec (powerVec σ₂ n) r ≤
      (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
        τ ^ α * (k : ℝ) ^ (α - σ₂)) * Real.mittagLeffler α (1 - σ₂ + α) zT := by
    calc ∑ m ∈ Finset.range (n - 1),
            ((convMatrix α lam τ n) ^ (m + 1)).mulVec (powerVec σ₂ n) r
        ≤ ∑ m ∈ Finset.range (n - 1),
            (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
              τ ^ α * (k : ℝ) ^ (α - σ₂)) *
              (zk ^ m / Real.Gamma (α * (m : ℝ) + (1 - σ₂ + α))) :=
          Finset.sum_le_sum hterm
      _ = (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
            τ ^ α * (k : ℝ) ^ (α - σ₂)) *
            ∑ m ∈ Finset.range (n - 1), zk ^ m / Real.Gamma (α * (m : ℝ) + (1 - σ₂ + α)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
            τ ^ α * (k : ℝ) ^ (α - σ₂)) * Real.mittagLeffler α (1 - σ₂ + α) zk := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum := Real.hasSum_mittagLeffler hα0 (1 - σ₂ + α) zk
          exact sum_le_hasSum (Finset.range (n - 1)) (fun m _ ↦
            div_nonneg (pow_nonneg hzk_nonneg m)
              (Real.Gamma_pos_of_pos (by positivity)).le) hsum
      _ ≤ (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
            τ ^ α * (k : ℝ) ^ (α - σ₂)) * Real.mittagLeffler α (1 - σ₂ + α) zT :=
          mul_le_mul_of_nonneg_left
            (mittagLeffler_mono hα0 (by linarith) hzk_nonneg hzk_le) (by positivity)
  have h1_le : 1 ≤ Real.Gamma (1 - σ₂) *
      Real.mittagLeffler α (1 - σ₂) (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α) :=
    one_le_gamma_mul_mittagLeffler hα0 (by linarith) (by positivity)
  refine hsum_le.trans ?_
  have hbase_nonneg : 0 ≤ τ ^ α * (k : ℝ) ^ (α - σ₂) := by positivity
  calc (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
          τ ^ α * (k : ℝ) ^ (α - σ₂)) * Real.mittagLeffler α (1 - σ₂ + α) zT
      = (Real.Gamma (1 - σ₂) * (2 * Real.Gamma (2 - α) * Real.Gamma α * lam) *
          Real.mittagLeffler α (1 - σ₂ + α) zT * (τ ^ α * (k : ℝ) ^ (α - σ₂))) * 1 := by ring
    _ ≤ ((1 + 2 * Real.Gamma (2 - α) * Real.Gamma α * lam) * Real.Gamma (1 - σ₂) *
          Real.mittagLeffler α (1 - σ₂ + α) zT * (τ ^ α * (k : ℝ) ^ (α - σ₂))) *
          (Real.Gamma (1 - σ₂) *
            Real.mittagLeffler α (1 - σ₂)
              (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α)) := by
        refine mul_le_mul ?_ h1_le zero_le_one (by positivity)
        have hle_lam : 2 * Real.Gamma (2 - α) * Real.Gamma α * lam ≤
            1 + 2 * Real.Gamma (2 - α) * Real.Gamma α * lam := by linarith
        nlinarith [mul_nonneg (mul_nonneg hG1.le hMLT_pos.le) hbase_nonneg]
    _ = C * τ ^ α * ((k : ℝ) ^ (α - σ₂) *
          Real.mittagLeffler α (1 - σ₂)
            (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α)) := by
        simp only [C]; ring

/-- Lemma 3.3(iv) (`main.tex:620-622`): for $0 < \alpha < 1$ and $\sigma_1 > 1$, there exists
$C > 0$ depending only on $\alpha, \sigma_1$ such that for all $\lambda \ge 0$, $\tau > 0$,
$n \ge 1$, and $r \in \mathrm{Fin}\,n$,
$(J Z_1)_r \le C \cdot (2 \Gamma(2 - \alpha) \lambda \tau^\alpha) (n - r)^{\alpha - 1}$. -/
theorem lemma_3_3_iv {α σ₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ₁ : 1 < σ₁) :
    ∃ C > 0, ∀ (lam τ : ℝ), 0 ≤ lam → 0 < τ → ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n,
      (convMatrix α lam τ n).mulVec (powerVec σ₁ n) r ≤
        C * (2 * Real.Gamma (2 - α) * lam * τ ^ α) * ((n - r.1 : ℕ) : ℝ) ^ (α - 1) := by
  obtain ⟨C, hCpos, hC⟩ := lemma_3_2_gt_one hα0 hα1 hσ₁
  refine ⟨C, hCpos, fun lam τ hlam hτ n hn r ↦ ?_⟩
  have hpv : powerVec σ₁ n = fun c ↦ ((n - c.1 : ℕ) : ℝ) ^ (-σ₁) := by
    ext c; exact powerVec_apply σ₁ n c
  rw [hpv, convMatrix_mulVec_comp_sub (f := fun i ↦ (i : ℝ) ^ (-σ₁))]
  set k : ℕ := n - r.1
  have hk : 1 ≤ k := by have := r.2; omega
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  have hsub : ∑ i ∈ Finset.Ico 1 k, compConv α (k - i) * (i : ℝ) ^ (-σ₁) ≤
      ∑ i ∈ Finset.Icc 1 k, compConv α (k - i) * (i : ℝ) ^ (-σ₁) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ ?_)
    · rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc]; omega
    · exact mul_nonneg (compConv_pos hα0 hα1 _).le (Real.rpow_nonneg (Nat.cast_nonneg i) _)
  calc (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
        ∑ i ∈ Finset.Ico 1 k, compConv α (k - i) * (i : ℝ) ^ (-σ₁)
      ≤ (2 * Real.Gamma (2 - α) * lam * τ ^ α) * (C * (k : ℝ) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (hsub.trans (hC k hk)) (by positivity)
    _ = C * (2 * Real.Gamma (2 - α) * lam * τ ^ α) * (k : ℝ) ^ (α - 1) := by ring

/-- Lemma 3.3(v) (`main.tex:623-627`): for $0 < \alpha < 1$, $\sigma_1 > 1$, $\lambda \ge 0$,
and $T > 0$, there exists $C > 0$ depending only on $\alpha, \sigma_1, \lambda, T$ such that
whenever $n \ge 1$ and $n \tau \le T$,
$\sum_{j = 1}^\infty (J^j Z_1)_r \le C (2 \Gamma(2 - \alpha) \lambda \tau^\alpha)
(n - r)^{\alpha - 1} E_{\alpha, \alpha}(2 \Gamma(2 - \alpha) \lambda ((n - r)\tau)^\alpha)$. -/
theorem lemma_3_3_v {α σ₁ lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ₁ : 1 < σ₁) (hlam : 0 ≤ lam) (hT : 0 < T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n → (n : ℝ) * τ ≤ T → ∀ r : Fin n,
      (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec σ₁ n) r) ≤
        C * (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
          (((n - r.1 : ℕ) : ℝ) ^ (α - 1) *
            Real.mittagLeffler α α
              (2 * Real.Gamma (2 - α) * lam * (((n - r.1 : ℕ) : ℝ) * τ) ^ α)) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lemma_3_3_iv hα0 hα1 hσ₁
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set zT := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * T ^ α
  have hzT_nonneg : 0 ≤ zT := by positivity
  have hMLT_pos : 0 < Real.mittagLeffler α α zT :=
    Real.mittagLeffler_pos hα0 hα0 hzT_nonneg
  set C := C₁ * (Real.Gamma α) ^ 2 * Real.mittagLeffler α α zT
  refine ⟨C, by positivity, fun τ hτ n hn hnT r ↦ ?_⟩
  set k : ℕ := n - r.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by have := r.2; omega
    positivity
  have hkt_le : (k : ℝ) * τ ≤ T := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n r.1
    exact (mul_le_mul_of_nonneg_right hk_le hτ.le).trans hnT
  have htsum : (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec σ₁ n) r) =
      ∑ j ∈ Finset.range n, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec σ₁ n) r := by
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [lemma_3_3_i (show n ≤ j + 1 by omega), Matrix.zero_mulVec, Pi.zero_apply]
  rw [htsum]
  set c_fac := C₁ * (2 * Real.Gamma (2 - α) * lam * τ ^ α)
  have hcfac_nonneg : 0 ≤ c_fac := by positivity
  have hJ1 : ∀ c : Fin n,
      (convMatrix α lam τ n).mulVec (powerVec σ₁ n) c ≤ c_fac * powerVec (1 - α) n c := by
    intro c
    rw [powerVec_apply, show -(1 - α) = α - 1 by ring]
    exact hC₁ lam τ hlam hτ n hn c
  have hsum_step :
      ∑ j ∈ Finset.range n, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec σ₁ n) r ≤
        c_fac * ∑ j ∈ Finset.range n,
          ((convMatrix α lam τ n) ^ j).mulVec (powerVec (1 - α) n) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have hpow := matrix_pow_nonneg (convMatrix_nonneg hα0 hα1 hlam hτ n) j
    have hmono := mulVec_mono hpow hJ1 r
    have hsmul : ((convMatrix α lam τ n) ^ j).mulVec (fun c ↦ c_fac * powerVec (1 - α) n c) r =
        c_fac * ((convMatrix α lam τ n) ^ j).mulVec (powerVec (1 - α) n) r := by
      have hfun : (fun c ↦ c_fac * powerVec (1 - α) n c) = c_fac • powerVec (1 - α) n := rfl
      rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact hmono.trans_eq hsmul
  have hML_bound := sum_convMatrix_pow_mulVec_powerVec_le hα0 hα1 (show 1 - α < 1 by linarith)
    hlam hτ n r
  rw [show 1 - (1 - α) = α by ring, show -(1 - α) = α - 1 by ring] at hML_bound
  set zk := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * ((k : ℝ) * τ) ^ α
  have hzk_le : zk ≤ zT := by
    simp only [zk, zT]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hkt_le hα0.le) (by positivity)
  have hML_mono : Real.mittagLeffler α α zk ≤ Real.mittagLeffler α α zT :=
    mittagLeffler_mono hα0 hα0 (by positivity) hzk_le
  have h1_le : 1 ≤ Real.Gamma α *
      Real.mittagLeffler α α (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α) :=
    one_le_gamma_mul_mittagLeffler hα0 hα0 (by positivity)
  calc ∑ j ∈ Finset.range n, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec σ₁ n) r
      ≤ c_fac * (Real.Gamma α * (k : ℝ) ^ (α - 1) * Real.mittagLeffler α α zk) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left hML_bound hcfac_nonneg)
    _ ≤ c_fac * (Real.Gamma α * (k : ℝ) ^ (α - 1) * Real.mittagLeffler α α zT) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hML_mono (by positivity)) hcfac_nonneg
    _ = (c_fac * Real.Gamma α * (k : ℝ) ^ (α - 1) * Real.mittagLeffler α α zT) * 1 := by ring
    _ ≤ (c_fac * Real.Gamma α * (k : ℝ) ^ (α - 1) * Real.mittagLeffler α α zT) *
          (Real.Gamma α *
            Real.mittagLeffler α α (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α)) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = C * (2 * Real.Gamma (2 - α) * lam * τ ^ α) *
          ((k : ℝ) ^ (α - 1) *
            Real.mittagLeffler α α (2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α)) := by
        simp only [C, c_fac]; ring

/-- Lemma 3.3(vi) (`main.tex:628-631`, $\sigma_2 = 0$ specialization with $E_{\alpha, 1}$):
for $0 < \alpha < 1$, $\lambda \ge 0$, and $T > 0$, there exists $C > 0$ depending only on
$\alpha, \lambda, T$ such that whenever $n \ge 1$ and $n \tau \le T$,
$\sum_{j = 1}^\infty (J^j Z_3)_r \le C \tau^\alpha (n - r)^\alpha
E_{\alpha, 1}(2 \Gamma(2 - \alpha) \lambda ((n - r)\tau)^\alpha)$. -/
theorem lemma_3_3_vi {α lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) (hT : 0 < T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n → (n : ℝ) * τ ≤ T → ∀ r : Fin n,
      (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec 0 n) r) ≤
        C * τ ^ α * (((n - r.1 : ℕ) : ℝ) ^ α *
          Real.mittagLeffler α 1
            (2 * Real.Gamma (2 - α) * lam * (((n - r.1 : ℕ) : ℝ) * τ) ^ α)) := by
  obtain ⟨C, hCpos, hC⟩ := lemma_3_3_iii (σ₂ := 0) hα0 hα1 zero_lt_one hlam hT
  refine ⟨C, hCpos, fun τ hτ n hn hnT r ↦ ?_⟩
  have htsum : (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec 0 n) r) =
      ∑ j ∈ Finset.Icc 1 n, ((convMatrix α lam τ n) ^ j).mulVec (powerVec 0 n) r := by
    rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [lemma_3_3_i (show n ≤ j + 1 by omega), Matrix.zero_mulVec, Pi.zero_apply]]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [htsum]
  simpa only [sub_zero] using hC τ hτ n n hn le_rfl hnT r

/-- Literal statement of Lemma 3.3(vi) (`main.tex:628-631`) with $E_{\alpha, 1 - \sigma_2}$:
also holds on $n \tau \le T$ for any $\sigma_2 < 1$, since $E_{\alpha, 1}$ and
$E_{\alpha, 1 - \sigma_2}$ are bounded above and below by positive constants on $[0, T]$. -/
theorem lemma_3_3_vi_literal {α σ₂ lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ₂ : σ₂ < 1) (hlam : 0 ≤ lam) (hT : 0 < T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n → (n : ℝ) * τ ≤ T → ∀ r : Fin n,
      (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec 0 n) r) ≤
        C * τ ^ α * (((n - r.1 : ℕ) : ℝ) ^ α *
          Real.mittagLeffler α (1 - σ₂)
            (2 * Real.Gamma (2 - α) * lam * (((n - r.1 : ℕ) : ℝ) * τ) ^ α)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := lemma_3_3_vi hα0 hα1 hlam hT
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (1 - σ₂) := Real.Gamma_pos_of_pos (by linarith)
  set wT := 2 * Real.Gamma (2 - α) * lam * T ^ α
  have hML1_pos : 0 < Real.mittagLeffler α 1 wT :=
    Real.mittagLeffler_pos hα0 zero_lt_one (by positivity)
  set C := C₀ * Real.mittagLeffler α 1 wT * Real.Gamma (1 - σ₂)
  refine ⟨C, by positivity, fun τ hτ n hn hnT r ↦ ?_⟩
  set k : ℕ := n - r.1
  have hkt_le : (k : ℝ) * τ ≤ T := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n r.1
    exact (mul_le_mul_of_nonneg_right hk_le hτ.le).trans hnT
  set wk := 2 * Real.Gamma (2 - α) * lam * ((k : ℝ) * τ) ^ α
  have hwk_le : wk ≤ wT := by
    simp only [wk, wT]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hkt_le hα0.le) (by positivity)
  have hML1_le : Real.mittagLeffler α 1 wk ≤ Real.mittagLeffler α 1 wT :=
    mittagLeffler_mono hα0 zero_lt_one (by positivity) hwk_le
  have h1_le : 1 ≤ Real.Gamma (1 - σ₂) * Real.mittagLeffler α (1 - σ₂) wk :=
    one_le_gamma_mul_mittagLeffler hα0 (by linarith) (by positivity)
  calc (∑' j : ℕ, ((convMatrix α lam τ n) ^ (j + 1)).mulVec (powerVec 0 n) r)
      ≤ C₀ * τ ^ α * ((k : ℝ) ^ α * Real.mittagLeffler α 1 wk) := hC₀ τ hτ n hn hnT r
    _ ≤ C₀ * τ ^ α * ((k : ℝ) ^ α * Real.mittagLeffler α 1 wT) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hML1_le (by positivity)) (by positivity)
    _ = (C₀ * τ ^ α * (k : ℝ) ^ α * Real.mittagLeffler α 1 wT) * 1 := by ring
    _ ≤ (C₀ * τ ^ α * (k : ℝ) ^ α * Real.mittagLeffler α 1 wT) *
          (Real.Gamma (1 - σ₂) * Real.mittagLeffler α (1 - σ₂) wk) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = C * τ ^ α * ((k : ℝ) ^ α * Real.mittagLeffler α (1 - σ₂) wk) := by
        simp only [C]; ring

/-! ### Lemma 2.2: Refined Discrete Fractional Grönwall Inequality -/

/-- Lemma 2.2 (`DGineq`, eq. `frac-re`, `main.tex:312-322, 682-742`): refined discrete fractional
Grönwall inequality for the L1 difference operator. For $0 < \alpha < 1$, $\sigma_1 > 1$,
$\sigma_2 < 1$, $\lambda > 0$, and $T > 0$, there exists $C > 0$ depending only on
$\alpha, \sigma_1, \sigma_2, \lambda, T$ such that whenever $0 < \tau \le
(2 \Gamma(2 - \alpha) \lambda)^{-1/\alpha}$, $N \ge 1$, $N \tau \le T$,
$\mu_1, \mu_2, \eta \ge 0$, and $y_i \ge 0$ satisfies
$D_\tau^\alpha y_n \le \lambda y_n + \mu_1 n^{-\sigma_1} + \mu_2 n^{-\sigma_2} + \eta$
for $1 \le n \le N$, then
$y_n \le C (y_0 + \mu_1 \tau^\alpha n^{\alpha - 1} + \mu_2 \tau^\alpha n^{\alpha - \sigma_2} +
\eta \tau^\alpha n^\alpha)$ for all $1 \le n \le N$. -/
theorem lemma_2_2 {α σ₁ σ₂ lam T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ₁ : 1 < σ₁) (hσ₂ : σ₂ < 1) (hlam : 0 < lam) (hT : 0 < T) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ →
      τ ≤ (1 / (2 * Real.Gamma (2 - α) * lam)) ^ (1 / α) →
      ∀ (N : ℕ), 1 ≤ N → (N : ℝ) * τ ≤ T →
      ∀ (μ₁ μ₂ η : ℝ), 0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ η →
      ∀ (y : ℕ → ℝ), (∀ i ≤ N, 0 ≤ y i) →
        (∀ n, 1 ≤ n → n ≤ N →
          caputoL1Diff α τ y n ≤
            lam * y n + μ₁ * (n : ℝ) ^ (-σ₁) + μ₂ * (n : ℝ) ^ (-σ₂) + η) →
        ∀ n, 1 ≤ n → n ≤ N →
          y n ≤ C * (y 0 + μ₁ * τ ^ α * (n : ℝ) ^ (α - 1) +
            μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂) + η * τ ^ α * (n : ℝ) ^ α) := by
  obtain ⟨K₁, hK₁pos, hK₁⟩ := lemma_3_2_gt_one hα0 hα1 hσ₁
  obtain ⟨K₂, hK₂pos, hK₂⟩ := lemma_3_2_lt_one hα0 hα1 hσ₂
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hGσ₂ : 0 < Real.Gamma (1 - σ₂) := Real.Gamma_pos_of_pos (by linarith)
  have hGσ₂α : 0 < Real.Gamma (1 - σ₂ + α) := Real.Gamma_pos_of_pos (by linarith)
  set K₂' := K₂ * Real.Gamma (1 - σ₂) / Real.Gamma (1 - σ₂ + α)
  have hK₂'pos : 0 < K₂' := by positivity
  set zT := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * T ^ α
  have hzT_nonneg : 0 ≤ zT := by positivity
  set C₀ := 2 * Real.mittagLeffler α 1 zT
  set C₁ := 2 * Real.Gamma (2 - α) * K₁ * Real.Gamma α * Real.mittagLeffler α α zT
  set C₂ := 2 * Real.Gamma (2 - α) * K₂' * Real.Gamma (1 - σ₂ + α) *
    Real.mittagLeffler α (1 - σ₂ + α) zT
  set C₃ := 2 * Real.mittagLeffler α (1 + α) zT
  have hC₀ : 0 < C₀ := mul_pos two_pos (Real.mittagLeffler_pos hα0 zero_lt_one hzT_nonneg)
  have hC₁ : 0 < C₁ := by
    have := Real.mittagLeffler_pos hα0 hα0 hzT_nonneg
    positivity
  have hC₂ : 0 < C₂ := by
    have := Real.mittagLeffler_pos (β := 1 - σ₂ + α) hα0 (by linarith) hzT_nonneg
    positivity
  have hC₃ : 0 < C₃ := mul_pos two_pos (Real.mittagLeffler_pos hα0 (by linarith) hzT_nonneg)
  set C := max (max C₀ C₁) (max C₂ C₃)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun τ hτ hτ_le N hN hNT μ₁ μ₂ η hμ₁ hμ₂ hη y hy_nonneg hineq n hn1 hnN ↦ ?_⟩
  -- Step 1: Extract `Γ(2 - α) * lam * τ^α ≤ 1 / 2` from the step-size bound.
  have hstep_half : Real.Gamma (2 - α) * lam * τ ^ α ≤ 1 / 2 := by
    have hbase_pos : 0 < 1 / (2 * Real.Gamma (2 - α) * lam) := by positivity
    have hpow := Real.rpow_le_rpow hτ.le hτ_le hα0.le
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ Real.Gamma (2 - α) * lam by positivity)
    have hsimp : Real.Gamma (2 - α) * lam * (1 / (2 * Real.Gamma (2 - α) * lam)) = 1 / 2 := by
      field_simp [hG2α.ne', hlam.ne']
    linarith
  -- Step 2: Pointwise convolution inequality at every `1 ≤ k ≤ N`.
  set A₀ := 2 * y 0
  set A₁ := 2 * Real.Gamma (2 - α) * K₁ * μ₁ * τ ^ α
  set A₂ := 2 * Real.Gamma (2 - α) * K₂' * μ₂ * τ ^ α
  set A₃ := (2 / Real.Gamma (1 + α)) * η * τ ^ α
  have hA₀ : 0 ≤ A₀ := mul_nonneg zero_le_two (hy_nonneg 0 (Nat.zero_le N))
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have hconv_k : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      y k ≤ 2 * Real.Gamma (2 - α) * lam * τ ^ α *
          (∑ j ∈ Finset.Ico 1 k, compConv α (k - j) * y j) +
        (A₀ + A₁ * (k : ℝ) ^ (α - 1) + A₂ * (k : ℝ) ^ (α - σ₂) + A₃ * (k : ℝ) ^ α) := by
    intro k hk1 hkN
    have hτa : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    have htele := sum_compConv_mul_caputoL1Diff hα1 hτ y hk1
    have hsum_le : y k - y 0 ≤
        ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) *
          (Real.Gamma (2 - α) * τ ^ α *
            (lam * y j + μ₁ * (j : ℝ) ^ (-σ₁) + μ₂ * (j : ℝ) ^ (-σ₂) + η)) := by
      rw [← htele]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hineq j hj1 (hjk.trans hkN)) (by positivity))
        (compConv_pos hα0 hα1 _).le
    have hdecomp :
        ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) *
          (Real.Gamma (2 - α) * τ ^ α *
            (lam * y j + μ₁ * (j : ℝ) ^ (-σ₁) + μ₂ * (j : ℝ) ^ (-σ₂) + η)) =
        (Real.Gamma (2 - α) * lam * τ ^ α) * (∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * y j) +
        (Real.Gamma (2 - α) * μ₁ * τ ^ α) *
          (∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₁)) +
        (Real.Gamma (2 - α) * μ₂ * τ ^ α) *
          (∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₂)) +
        (η * τ ^ α) * (Real.Gamma (2 - α) * ∑ j ∈ Finset.Icc 1 k, compConv α (k - j)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdecomp] at hsum_le
    have hsplit_y : ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * y j =
        (∑ j ∈ Finset.Ico 1 k, compConv α (k - j) * y j) + y k := by
      have hset : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert (by simp), Nat.sub_self, compConv_zero, one_mul, add_comm]
    rw [hsplit_y, mul_add] at hsum_le
    have hhalf_yk : Real.Gamma (2 - α) * lam * τ ^ α * y k ≤ (1 / 2) * y k :=
      mul_le_mul_of_nonneg_right hstep_half (hy_nonneg k hkN)
    have hS1 : ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₁) ≤
        K₁ * (k : ℝ) ^ (α - 1) := hK₁ k hk1
    have hS2 : ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₂) ≤
        K₂' * (k : ℝ) ^ (α - σ₂) := by
      have h := hK₂ k hk1
      have hmul := mul_le_mul_of_nonneg_left h hGσ₂.le
      have hlhs : Real.Gamma (1 - σ₂) *
          ((1 / Real.Gamma (1 - σ₂)) *
            ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₂)) =
          ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) * (j : ℝ) ^ (-σ₂) := by
        field_simp [hGσ₂.ne']
      have hrhs : Real.Gamma (1 - σ₂) * (K₂ * ((k : ℝ) ^ (α - σ₂) / Real.Gamma (1 - σ₂ + α))) =
          K₂' * (k : ℝ) ^ (α - σ₂) := by
        simp only [K₂']; ring
      linarith
    have hS3 : Real.Gamma (2 - α) * ∑ j ∈ Finset.Icc 1 k, compConv α (k - j) ≤
        (k : ℝ) ^ α / Real.Gamma (1 + α) := lemma_3_1_iii hα0 hα1 hk1
    have hb1 := mul_le_mul_of_nonneg_left hS1
      (show 0 ≤ Real.Gamma (2 - α) * μ₁ * τ ^ α by positivity)
    have hb2 := mul_le_mul_of_nonneg_left hS2
      (show 0 ≤ Real.Gamma (2 - α) * μ₂ * τ ^ α by positivity)
    have hb3 := mul_le_mul_of_nonneg_left hS3 (show 0 ≤ η * τ ^ α by positivity)
    have hA1eq : 2 * (Real.Gamma (2 - α) * μ₁ * τ ^ α * (K₁ * (k : ℝ) ^ (α - 1))) =
        A₁ * (k : ℝ) ^ (α - 1) := by simp only [A₁]; ring
    have hA2eq : 2 * (Real.Gamma (2 - α) * μ₂ * τ ^ α * (K₂' * (k : ℝ) ^ (α - σ₂))) =
        A₂ * (k : ℝ) ^ (α - σ₂) := by simp only [A₂]; ring
    have hA3eq : 2 * (η * τ ^ α * ((k : ℝ) ^ α / Real.Gamma (1 + α))) =
        A₃ * (k : ℝ) ^ α := by simp only [A₃]; ring
    linarith
  -- Step 3: Matrix form `Y ≤ J *ᵥ Y + b` and iteration up to `n` using nilpotency `J^n = 0`.
  set J := convMatrix α lam τ n
  set Y : Fin n → ℝ := fun r ↦ y (n - r.1)
  set b : Fin n → ℝ := fun r ↦
    A₀ * powerVec 0 n r + A₁ * powerVec (1 - α) n r +
      A₂ * powerVec (σ₂ - α) n r + A₃ * powerVec (-α) n r
  have hY_step : ∀ r : Fin n, Y r ≤ J.mulVec Y r + b r := by
    intro r
    set k := n - r.1
    have hk1 : 1 ≤ k := by have := r.2; omega
    have hkN : k ≤ N := by omega
    have hJeq : J.mulVec Y r =
        2 * Real.Gamma (2 - α) * lam * τ ^ α *
          ∑ j ∈ Finset.Ico 1 k, compConv α (k - j) * y j :=
      convMatrix_mulVec_comp_sub α lam τ n y r
    have hbeq : b r = A₀ + A₁ * (k : ℝ) ^ (α - 1) + A₂ * (k : ℝ) ^ (α - σ₂) + A₃ * (k : ℝ) ^ α := by
      simp only [b, powerVec_apply, neg_zero, Real.rpow_zero, mul_one, k,
        show -(1 - α) = α - 1 by ring, show -(σ₂ - α) = α - σ₂ by ring, neg_neg]
    rw [hJeq, hbeq]
    exact hconv_k k hk1 hkN
  have hJ_nonneg := convMatrix_nonneg hα0 hα1 hlam.le hτ n
  have hiter := le_pow_mulVec_add_sum hJ_nonneg hY_step n
  -- Step 4: Evaluate at `r₀ = ⟨0, _⟩` (`k = n`) and apply `sum_convMatrix_pow_mulVec_powerVec_le`.
  set r₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  have hr₀_iter := hiter r₀
  rw [lemma_3_3_i (le_refl n), Matrix.zero_mulVec, Pi.zero_apply, zero_add] at hr₀_iter
  have hb_split :
      ∑ j ∈ Finset.range n, (J ^ j).mulVec b r₀ =
      A₀ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec 0 n) r₀) +
      A₁ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (1 - α) n) r₀) +
      A₂ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (σ₂ - α) n) r₀) +
      A₃ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (-α) n) r₀) := by
    have hbfun : b = A₀ • powerVec 0 n + A₁ • powerVec (1 - α) n +
        A₂ • powerVec (σ₂ - α) n + A₃ • powerVec (-α) n := by
      ext r; simp [b, smul_eq_mul]
    rw [hbfun]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hb_split] at hr₀_iter
  have hnt_le : (n : ℝ) * τ ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hτ.le).trans hNT
  set zn := 2 * Real.Gamma (2 - α) * Real.Gamma α * lam * ((n : ℝ) * τ) ^ α
  have hzn_le : zn ≤ zT := by
    simp only [zn, zT]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hnt_le hα0.le) (by positivity)
  have hS0 : ∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec 0 n) r₀ ≤
      Real.mittagLeffler α 1 zT := by
    have h := sum_convMatrix_pow_mulVec_powerVec_le hα0 hα1 zero_lt_one hlam.le hτ n r₀
    simp only [r₀, Nat.sub_zero, sub_zero, Real.Gamma_one, neg_zero, Real.rpow_zero, mul_one,
      one_mul] at h
    exact h.trans (mittagLeffler_mono hα0 zero_lt_one (by positivity) hzn_le)
  have hS1 : ∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (1 - α) n) r₀ ≤
      Real.Gamma α * (n : ℝ) ^ (α - 1) * Real.mittagLeffler α α zT := by
    have h := sum_convMatrix_pow_mulVec_powerVec_le hα0 hα1 (show 1 - α < 1 by linarith)
      hlam.le hτ n r₀
    simp only [r₀, Nat.sub_zero, show 1 - (1 - α) = α by ring,
      show -(1 - α) = α - 1 by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mittagLeffler_mono hα0 hα0 (by positivity) hzn_le) (by positivity))
  have hS2 : ∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (σ₂ - α) n) r₀ ≤
      Real.Gamma (1 - σ₂ + α) * (n : ℝ) ^ (α - σ₂) * Real.mittagLeffler α (1 - σ₂ + α) zT := by
    have h := sum_convMatrix_pow_mulVec_powerVec_le hα0 hα1 (show σ₂ - α < 1 by linarith)
      hlam.le hτ n r₀
    simp only [r₀, Nat.sub_zero, show 1 - (σ₂ - α) = 1 - σ₂ + α by ring,
      show -(σ₂ - α) = α - σ₂ by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mittagLeffler_mono hα0 (by linarith) (by positivity) hzn_le) (by positivity))
  have hS3 : ∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (-α) n) r₀ ≤
      Real.Gamma (1 + α) * (n : ℝ) ^ α * Real.mittagLeffler α (1 + α) zT := by
    have h := sum_convMatrix_pow_mulVec_powerVec_le hα0 hα1 (show -α < 1 by linarith)
      hlam.le hτ n r₀
    simp only [r₀, Nat.sub_zero, sub_neg_eq_add, neg_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mittagLeffler_mono hα0 (by linarith) (by positivity) hzn_le) (by positivity))
  have hT0 : A₀ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec 0 n) r₀) ≤ C₀ * y 0 := by
    have h := mul_le_mul_of_nonneg_left hS0 hA₀
    simp only [A₀, C₀] at h ⊢; linarith
  have hT1 : A₁ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (1 - α) n) r₀) ≤
      C₁ * (μ₁ * τ ^ α * (n : ℝ) ^ (α - 1)) := by
    have h := mul_le_mul_of_nonneg_left hS1 hA₁
    simp only [A₁, C₁] at h ⊢; linarith
  have hT2 : A₂ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (σ₂ - α) n) r₀) ≤
      C₂ * (μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂)) := by
    have h := mul_le_mul_of_nonneg_left hS2 hA₂
    simp only [A₂, C₂] at h ⊢; linarith
  have hT3 : A₃ * (∑ j ∈ Finset.range n, (J ^ j).mulVec (powerVec (-α) n) r₀) ≤
      C₃ * (η * τ ^ α * (n : ℝ) ^ α) := by
    have h := mul_le_mul_of_nonneg_left hS3 hA₃
    have heq : A₃ * (Real.Gamma (1 + α) * (n : ℝ) ^ α * Real.mittagLeffler α (1 + α) zT) =
        C₃ * (η * τ ^ α * (n : ℝ) ^ α) := by
      simp only [A₃, C₃]; field_simp [hG1α.ne']
    linarith
  have hC₀_le : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₃_le : C₃ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy0_nn : 0 ≤ y 0 := hy_nonneg 0 (Nat.zero_le N)
  have ht1_nn : 0 ≤ μ₁ * τ ^ α * (n : ℝ) ^ (α - 1) := by positivity
  have ht2_nn : 0 ≤ μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂) := by positivity
  have ht3_nn : 0 ≤ η * τ ^ α * (n : ℝ) ^ α := by positivity
  have hyn : Y r₀ = y n := by simp [Y, r₀]
  rw [hyn] at hr₀_iter
  calc y n
      ≤ C₀ * y 0 + C₁ * (μ₁ * τ ^ α * (n : ℝ) ^ (α - 1)) +
          C₂ * (μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂)) + C₃ * (η * τ ^ α * (n : ℝ) ^ α) := by
        linarith
    _ ≤ C * y 0 + C * (μ₁ * τ ^ α * (n : ℝ) ^ (α - 1)) +
          C * (μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂)) + C * (η * τ ^ α * (n : ℝ) ^ α) := by
        gcongr
    _ = C * (y 0 + μ₁ * τ ^ α * (n : ℝ) ^ (α - 1) +
          μ₂ * τ ^ α * (n : ℝ) ^ (α - σ₂) + η * τ ^ α * (n : ℝ) ^ α) := by ring

end

end Papers.arxiv_2101_04554
