module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Root-Bound Probability for Random Polynomials (Section 5)

Formalization of the random-polynomial root-bound probability estimate (Lemma 5.2)
from Section 5 of Wenyuan Wu and Changbo Chen, *"A Companion Curve
Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`).

## Main declarations

- `lem_prob`: lower bound `> 1 - 1 / N` on the probability that `c_n ≠ 0` and all complex roots
  of a degree-`n` real polynomial with i.i.d. uniform coefficients on `[-1, 1]` have modulus
  strictly less than `N + 1`.

## Source correspondence

- Lemma 5.2 (Section 5): `lem_prob`.

## Formalization notes

None in Lemma 5.2 itself; discrepancies and repairs for the downstream error-bound
corollaries (Corollary 5.3, Corollary 5.4, and Corollary 5.5 / Eq. (5.3)) are formalized
in `Papers.«arxiv-2101.12453».ErrorEstimates`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2101_12453

section RandomPolynomialProb

private lemma uniformMeasure_neg_one_one_Ioo {t : ℝ} :
    TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioo (-t) t) =
      ENNReal.ofReal (min 1 t) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : (1 : ℝ) - (-1) = 2 := by norm_num
  rcases le_or_gt t 1 with ht1 | ht1
  · have hinter : Set.Ioo (-t) t ∩ Set.Ioc (-1) 1 = Set.Ioo (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, by linarith⟩⟩
    rw [hinter, Real.volume_Ioo, hsub]
    have h2t : t - -t = 2 * t := by ring
    rw [h2t, min_eq_right ht1, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have hinter : Set.Ioo (-t) t ∩ Set.Ioc (-1) 1 = Set.Ioc (-1) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩
    rw [hinter, Real.volume_Ioc, hsub, min_eq_left ht1.le, ENNReal.ofReal_one,
      ENNReal.inv_mul_cancel (by simp) (by simp)]

private lemma norm_lt_of_monic_isRoot_coeff_lt {n : ℕ} (hn : 1 ≤ n)
    {p : Polynomial ℂ} (hmon : p.Monic) (hdeg : p.natDegree = n) {z : ℂ} (hz : p.IsRoot z)
    {N : ℝ} (hN : 0 < N) (hcoeff : ∀ k < n, ‖p.coeff k‖ < N) :
    ‖z‖ < N + 1 := by
  by_contra hle
  have hle' : N + 1 ≤ ‖z‖ := not_lt.mp hle
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz1_pos : 0 < ‖z‖ - 1 := by linarith
  have hN_le : N ≤ ‖z‖ - 1 := by linarith
  have heval : (∑ k ∈ Finset.range n, p.coeff k * z ^ k) + z ^ n = 0 := by
    have h0 : p.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ] at h0
    have hcn : p.coeff n = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    simpa [hcn] using h0
  have hzn_eq : z ^ n = -∑ k ∈ Finset.range n, p.coeff k * z ^ k :=
    eq_neg_of_add_eq_zero_right heval
  have hnorm_le : ‖z‖ ^ n ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k := by
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by rw [hzn_eq, norm_neg]
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, norm_pow]
  have hsum_lt : ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k <
      ∑ k ∈ Finset.range n, N * ‖z‖ ^ k :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩ fun k hk ↦
      mul_lt_mul_of_pos_right (hcoeff k (Finset.mem_range.mp hk)) (pow_pos hz_pos k)
  have hgeom : N * ∑ k ∈ Finset.range n, ‖z‖ ^ k ≤ ‖z‖ ^ n - 1 := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, ‖z‖ ^ k :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg hz_pos.le k
    calc N * ∑ k ∈ Finset.range n, ‖z‖ ^ k
        ≤ (‖z‖ - 1) * ∑ k ∈ Finset.range n, ‖z‖ ^ k := mul_le_mul_of_nonneg_right hN_le hsum_nn
      _ = (∑ k ∈ Finset.range n, ‖z‖ ^ k) * (‖z‖ - 1) := mul_comm _ _
      _ = ‖z‖ ^ n - 1 := geom_sum_mul ‖z‖ n
  rw [← Finset.mul_sum] at hsum_lt
  linarith

private lemma lintegral_Ioo_mul_pow (n : ℕ) {N : ℝ} (hN : 0 < N) :
    ∫⁻ y in Set.Ioo (0 : ℝ) (1 / N), ENNReal.ofReal ((y * N) ^ n) =
      ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) := by
  have hle : (0 : ℝ) ≤ 1 / N := by positivity
  have hint : ∫ y in (0 : ℝ)..(1 / N), (y * N) ^ n = 1 / ((n + 1 : ℝ) * N) := by
    have hfun : (fun y : ℝ ↦ (y * N) ^ n) = fun y ↦ N ^ n * y ^ n := by
      ext y
      rw [mul_pow, mul_comm]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    have hN0 : N ≠ 0 := hN.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [one_div, inv_pow]
    field_simp [hN0, hn1]
    rw [← pow_succ]
  have hnonneg : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / N), 0 ≤ (y * N) ^ n := fun y hy ↦
    pow_nonneg (mul_nonneg hy.1.le hN.le) n
  have hintble : IntegrableOn (fun y : ℝ ↦ (y * N) ^ n) (Set.Ioc 0 (1 / N)) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hof : ENNReal.ofReal (∫ y in Set.Ioc (0 : ℝ) (1 / N), (y * N) ^ n) =
      ∫⁻ y in Set.Ioc (0 : ℝ) (1 / N), ENNReal.ofReal ((y * N) ^ n) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintble
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
  rw [← intervalIntegral.integral_of_le hle, hint] at hof
  rw [hof, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

private lemma lintegral_Ioo_neg_mul_pow (n : ℕ) {N : ℝ} (hN : 0 < N) :
    ∫⁻ y in Set.Ioo (-(1 / N)) (0 : ℝ), ENNReal.ofReal ((-y * N) ^ n) =
      ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) := by
  have hle : -(1 / N) ≤ (0 : ℝ) := by
    have : 0 < 1 / N := by positivity
    linarith
  have hint : ∫ y in (-(1 / N) : ℝ)..0, (-y * N) ^ n = 1 / ((n + 1 : ℝ) * N) := by
    have hfun : (fun y : ℝ ↦ (-y * N) ^ n) = fun y ↦ ((-y) * N) ^ n := rfl
    rw [hfun, intervalIntegral.integral_comp_neg (fun y ↦ (y * N) ^ n), neg_zero, neg_neg]
    have hfun2 : (fun y : ℝ ↦ (y * N) ^ n) = fun y ↦ N ^ n * y ^ n := by
      ext y
      rw [mul_pow, mul_comm]
    rw [hfun2, intervalIntegral.integral_const_mul, integral_pow]
    have hN0 : N ≠ 0 := hN.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [one_div, inv_pow]
    field_simp [hN0, hn1]
    rw [← pow_succ]
  have hnonneg : ∀ y ∈ Set.Ioc (-(1 / N)) (0 : ℝ), 0 ≤ (-y * N) ^ n := fun y hy ↦
    pow_nonneg (mul_nonneg (neg_nonneg.mpr hy.2) hN.le) n
  have hintble : IntegrableOn (fun y : ℝ ↦ (-y * N) ^ n) (Set.Ioc (-(1 / N)) 0) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hof : ENNReal.ofReal (∫ y in Set.Ioc (-(1 / N)) 0, (-y * N) ^ n) =
      ∫⁻ y in Set.Ioc (-(1 / N)) 0, ENNReal.ofReal ((-y * N) ^ n) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintble
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
  rw [← intervalIntegral.integral_of_le hle, hint] at hof
  rw [hof, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

/-- **Lemma 5.2.** For `n ≥ 1` and `N > 0`, if `c₀, ..., c_n` are i.i.d.
uniformly distributed on `[-1, 1]`, the probability that `c_n ≠ 0` and every complex root `z` of
`∑ i, c_i β^i` satisfies `‖z‖ < N + 1` is strictly greater than `1 - 1 / N`. -/
theorem lem_prob {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) :
    ENNReal.ofReal (1 - 1 / N) <
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.uniformMeasure (-1) 1)
        {c : Fin (n + 1) → ℝ | c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 ∧
          ∀ z : ℂ,
            (∑ i : Fin (n + 1),
              Polynomial.C (c i : ℂ) * Polynomial.X ^ (i : ℕ)).IsRoot z →
              ‖z‖ < N + 1} := by
  let μ₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ μ₁
  let A : Set (Fin (n + 1) → ℝ) :=
    {c | c (Fin.last n) ≠ 0 ∧ ∀ i : Fin n, |c i.castSucc| < |c (Fin.last n)| * N}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {c : Fin (n + 1) → ℝ | c (Fin.last n) ≠ 0} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_pi_apply (Fin.last n))
    have h2 : MeasurableSet {c : Fin (n + 1) → ℝ |
        ∀ i : Fin n, |c i.castSucc| < |c (Fin.last n)| * N} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt
          (continuous_abs.comp (continuous_apply i.castSucc)).measurable
          ((continuous_abs.comp (continuous_apply (Fin.last n))).mul continuous_const).measurable
    exact h1.inter h2
  have hA_sub : A ⊆ {c : Fin (n + 1) → ℝ | c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 ∧
      ∀ z : ℂ,
        (∑ i : Fin (n + 1),
          Polynomial.C (c i : ℂ) * Polynomial.X ^ (i : ℕ)).IsRoot z →
          ‖z‖ < N + 1} := by
    intro c hc
    have hc_ne : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := hc.1
    refine ⟨hc_ne, fun z hz ↦ ?_⟩
    let g : Polynomial ℂ :=
      ∑ i : Fin (n + 1), Polynomial.C (c i : ℂ) * Polynomial.X ^ (i : ℕ)
    have hg_coeff : ∀ (j : ℕ) (hj : j ≤ n),
        g.coeff j = (c ⟨j, Nat.lt_succ_of_le hj⟩ : ℂ) := by
      intro j hj
      dsimp only [g]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
      · simp
      · intro i _ hi
        have hne : j ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hg_coeff_gt : ∀ j : ℕ, n < j → g.coeff j = 0 := by
      intro j hj
      dsimp only [g]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : j ≠ (i : ℕ) := by omega
      simp [hne]
    have hg_deg : g.natDegree = n := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_coeff_gt) ?_
      rw [hg_coeff n le_rfl]
      exact Complex.ofReal_ne_zero.mpr hc_ne
    have hc_cplx_ne : (c ⟨n, Nat.lt_succ_self n⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hc_ne
    let p : Polynomial ℂ := Polynomial.C ((c ⟨n, Nat.lt_succ_self n⟩ : ℂ)⁻¹) * g
    have hp_deg : p.natDegree = n := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hc_cplx_ne), hg_deg]
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, Polynomial.coeff_C_mul,
        hg_coeff n le_rfl, inv_mul_cancel₀ hc_cplx_ne]
    have hp_root : p.IsRoot z := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_mul, hz.eq_zero, mul_zero]
    have hp_coeff_lt : ∀ k < n, ‖p.coeff k‖ < N := by
      intro k hk
      rw [Polynomial.coeff_C_mul, hg_coeff k hk.le, norm_mul, norm_inv,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hbound : |c ⟨k, Nat.lt_succ_of_le hk.le⟩| < |c ⟨n, Nat.lt_succ_self n⟩| * N :=
        hc.2 ⟨k, hk⟩
      have hcn_pos : 0 < |c ⟨n, Nat.lt_succ_self n⟩| := abs_pos.mpr hc_ne
      rw [inv_mul_eq_div, div_lt_iff₀ hcn_pos]
      simpa [mul_comm] using hbound
    exact norm_lt_of_monic_isRoot_coeff_lt hn hp_monic hp_deg hp_root hN hp_coeff_lt
  refine lt_of_lt_of_le ?_ (measure_mono hA_sub)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hmp : MeasurePreserving e μ (μ₁.prod (Measure.pi fun _ : Fin n ↦ μ₁)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₁) (Fin.last n)
  have hμA : μ A =
      ∫⁻ y : ℝ, (if y = 0 then 0 else ENNReal.ofReal (min 1 (|y| * N)) ^ n) ∂μ₁ := by
    have hpre : μ A = (μ₁.prod (Measure.pi fun _ : Fin n ↦ μ₁)) (e.symm ⁻¹' A) := by
      rw [← hmp.symm.measure_preimage hA_meas.nullMeasurableSet]
    rw [hpre, Measure.prod_apply (hmp.symm.measurable hA_meas)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y = 0
    · subst hy
      have hempty : Prod.mk (0 : ℝ) ⁻¹' (e.symm ⁻¹' A) = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hv
        apply hv.1
        simp [e]
      simp [hempty]
    · have hbox : Prod.mk y ⁻¹' (e.symm ⁻¹' A) =
          Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-(|y| * N)) (|y| * N) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, A, Set.mem_ofPred_eq]
        constructor
        · intro hv i
          have hi := hv.2 i
          have hvi : (e.symm (y, v)) i.castSucc = v i := by simp [e]
          rw [hvi] at hi
          have hlast : (e.symm (y, v)) (Fin.last n) = y := by simp [e]
          rw [hlast] at hi
          exact abs_lt.mp hi
        · intro hv
          refine ⟨?_, fun i ↦ ?_⟩
          · have hlast : (e.symm (y, v)) (Fin.last n) = y := by simp [e]
            rwa [hlast]
          · have hvi : (e.symm (y, v)) i.castSucc = v i := by simp [e]
            have hlast : (e.symm (y, v)) (Fin.last n) = y := by simp [e]
            rw [hvi, hlast]
            exact abs_lt.mpr (hv i)
      rw [hbox, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        uniformMeasure_neg_one_one_Ioo, ite_eq_right (fun h ↦ absurd h hy)]
  rw [hμA]
  by_cases hN1 : N ≤ 1
  · have hzero : ENNReal.ofReal (1 - 1 / N) = 0 := by
      refine ENNReal.ofReal_of_nonpos ?_
      have h1N : 1 ≤ 1 / N := (one_le_div hN).mpr hN1
      linarith
    rw [hzero]
    let S₀ : Set ℝ := Set.Ioo (1 / 2) 1
    have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo
    have hmono : ∫⁻ _ in S₀, ENNReal.ofReal ((N / 2) ^ n) ∂μ₁ ≤
        ∫⁻ y : ℝ, (if y = 0 then 0 else ENNReal.ofReal (min 1 (|y| * N)) ^ n) ∂μ₁ := by
      refine (setLIntegral_mono_ae' hS₀_meas ?_).trans (setLIntegral_le_lintegral S₀ _)
      filter_upwards with y hy
      have hy_pos : 0 < y := by linarith [hy.1]
      have hy_ne : y ≠ 0 := hy_pos.ne'
      rw [ite_eq_right (fun h ↦ absurd h hy_ne), ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)
      refine le_min ?_ ?_
      · linarith
      · rw [abs_of_pos hy_pos]
        nlinarith [hy.1]
    have hμS₀ : μ₁ S₀ = ENNReal.ofReal (1 / 4) := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hinter : S₀ ∩ Set.Ioc (-1) 1 = S₀ := by
        ext y
        simp only [S₀, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, by linarith⟩⟩
      rw [hinter, Real.volume_Ioo]
      have hsub1 : (1 : ℝ) - (-1) = 2 := by norm_num
      have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub1, hsub2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hpos : 0 < ∫⁻ _ in S₀, ENNReal.ofReal ((N / 2) ^ n) ∂μ₁ := by
      rw [setLIntegral_const, hμS₀, ← ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.ofReal_pos]
      positivity
    exact hpos.trans_le hmono
  · have hNgt : 1 < N := lt_of_not_ge hN1
    have hinvN : 1 / N < 1 := (div_lt_one hN).mpr hNgt
    have hinvN_pos : 0 < 1 / N := by positivity
    let S₁ : Set ℝ := Set.Ioo (-1) (-(1 / N))
    let S₂ : Set ℝ := Set.Ioo (1 / N) 1
    let S₃ : Set ℝ := Set.Ioo 0 (1 / N)
    let S₄ : Set ℝ := Set.Ioo (-(1 / N)) 0
    let F : ℝ → ℝ≥0∞ := fun y ↦
      if y = 0 then 0 else ENNReal.ofReal (min 1 (|y| * N)) ^ n
    have hdisj₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y h1 h2 ↦ by
      linarith [h1.2, h2.1]
    have hdisj₃₄ : Disjoint S₃ S₄ := Set.disjoint_left.mpr fun y h3 h4 ↦ by
      linarith [h3.1, h4.2]
    have hdisj₁₂₃₄ : Disjoint (S₁ ∪ S₂) (S₃ ∪ S₄) := by
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      refine ⟨⟨Set.disjoint_left.mpr fun y h1 h3 ↦ by linarith [h1.2, h3.1],
          Set.disjoint_left.mpr fun y h1 h4 ↦ by linarith [h1.2, h4.1]⟩,
        ⟨Set.disjoint_left.mpr fun y h2 h3 ↦ by linarith [h2.1, h3.2],
          Set.disjoint_left.mpr fun y h2 h4 ↦ by linarith [h2.1, h4.2]⟩⟩
    have hsub : (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) ⊆ Set.Ioc (-1) 1 := by
      rintro y ((h | h) | (h | h))
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2.le⟩
      · exact ⟨by linarith [h.1], (h.2.trans hinvN).le⟩
      · exact ⟨by linarith [h.1, hinvN], h.2.le.trans zero_le_one⟩
    have hμ_eq : ∫⁻ y, F y ∂μ₁ = (ENNReal.ofReal 2)⁻¹ * ∫⁻ y in Set.Ioc (-1) 1, F y := by
      dsimp only [μ₁]
      rw [TauCeti.Probability.uniformMeasure_eq_smul, lintegral_smul_measure]
      have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
      rw [h2, smul_eq_mul]
    have hS₂ : MeasurableSet S₂ := measurableSet_Ioo
    have hS₄ : MeasurableSet S₄ := measurableSet_Ioo
    have hS₃₄ : MeasurableSet (S₃ ∪ S₄) := measurableSet_Ioo.union measurableSet_Ioo
    have hsplit : ((∫⁻ y in S₁, F y) + (∫⁻ y in S₂, F y)) +
        ((∫⁻ y in S₃, F y) + (∫⁻ y in S₄, F y)) ≤ ∫⁻ y in Set.Ioc (-1) 1, F y := by
      rw [← lintegral_union hS₂ hdisj₁₂, ← lintegral_union hS₄ hdisj₃₄,
        ← lintegral_union hS₃₄ hdisj₁₂₃₄]
      exact lintegral_mono_set hsub
    have hI₁ : ∫⁻ y in S₁, F y = ENNReal.ofReal (1 - 1 / N) := by
      have hcongr : ∫⁻ y in S₁, F y = ∫⁻ _ in S₁, (1 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_neg : y < 0 := by linarith [hy.2, hinvN_pos]
        have hyN : 1 ≤ |y| * N := by
          rw [abs_of_neg hy_neg]
          have hlt : 1 / N < -y := by linarith [hy.2]
          calc (1 : ℝ) = (1 / N) * N := by field_simp [hN.ne']
            _ ≤ -y * N := mul_le_mul_of_nonneg_right hlt.le hN.le
        simp only [F, ite_eq_right (fun h ↦ absurd h hy_neg.ne), min_eq_left hyN,
          ENNReal.ofReal_one, one_pow]
      rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo]
      congr 1
      ring
    have hI₂ : ∫⁻ y in S₂, F y = ENNReal.ofReal (1 - 1 / N) := by
      have hcongr : ∫⁻ y in S₂, F y = ∫⁻ _ in S₂, (1 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_pos : 0 < y := lt_trans hinvN_pos hy.1
        have hyN : 1 ≤ |y| * N := by
          rw [abs_of_pos hy_pos]
          calc (1 : ℝ) = (1 / N) * N := by field_simp [hN.ne']
            _ ≤ y * N := mul_le_mul_of_nonneg_right hy.1.le hN.le
        simp only [F, ite_eq_right (fun h ↦ absurd h hy_pos.ne'), min_eq_left hyN,
          ENNReal.ofReal_one, one_pow]
      rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo]
    have hI₃ : ∫⁻ y in S₃, F y = ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) := by
      have hcongr : ∫⁻ y in S₃, F y = ∫⁻ y in S₃, ENNReal.ofReal ((y * N) ^ n) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_pos : 0 < y := hy.1
        have hyN : |y| * N ≤ 1 := by
          rw [abs_of_pos hy_pos]
          calc y * N ≤ (1 / N) * N := mul_le_mul_of_nonneg_right hy.2.le hN.le
            _ = 1 := by field_simp [hN.ne']
        rw [abs_of_pos hy_pos] at hyN
        simp only [F, ite_eq_right (fun h ↦ absurd h hy_pos.ne'), abs_of_pos hy_pos]
        rw [min_eq_right hyN, ENNReal.ofReal_pow (mul_nonneg hy_pos.le hN.le)]
      rw [hcongr, lintegral_Ioo_mul_pow n hN]
    have hI₄ : ∫⁻ y in S₄, F y = ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) := by
      have hcongr : ∫⁻ y in S₄, F y = ∫⁻ y in S₄, ENNReal.ofReal ((-y * N) ^ n) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_neg : y < 0 := hy.2
        have hyN : |y| * N ≤ 1 := by
          rw [abs_of_neg hy_neg]
          have hlt : -y < 1 / N := by linarith [hy.1]
          calc -y * N ≤ (1 / N) * N := mul_le_mul_of_nonneg_right hlt.le hN.le
            _ = 1 := by field_simp [hN.ne']
        rw [abs_of_neg hy_neg] at hyN
        simp only [F, ite_eq_right (fun h ↦ absurd h hy_neg.ne), abs_of_neg hy_neg]
        rw [min_eq_right hyN, ENNReal.ofReal_pow (mul_nonneg (neg_nonneg.mpr hy_neg.le) hN.le)]
      rw [hcongr, lintegral_Ioo_neg_mul_pow n hN]
    have hsum_val : ENNReal.ofReal (1 - 1 / N + 1 / ((n + 1 : ℝ) * N)) ≤ ∫⁻ y, F y ∂μ₁ := by
      rw [hμ_eq]
      have hcomb : (ENNReal.ofReal 2)⁻¹ *
          (ENNReal.ofReal (1 - 1 / N) + ENNReal.ofReal (1 - 1 / N) +
            (ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) + ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)))) =
          ENNReal.ofReal (1 - 1 / N + 1 / ((n + 1 : ℝ) * N)) := by
        have h1 : (0 : ℝ) ≤ 1 - 1 / N := by linarith
        have h2 : (0 : ℝ) ≤ 1 / ((n + 1 : ℝ) * N) := by positivity
        rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add h2 h2,
          ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      rw [← hcomb]
      gcongr
      calc ENNReal.ofReal (1 - 1 / N) + ENNReal.ofReal (1 - 1 / N) +
            (ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)) + ENNReal.ofReal (1 / ((n + 1 : ℝ) * N)))
          = ((∫⁻ y in S₁, F y) + (∫⁻ y in S₂, F y)) +
              ((∫⁻ y in S₃, F y) + (∫⁻ y in S₄, F y)) := by rw [hI₁, hI₂, hI₃, hI₄]
        _ ≤ ∫⁻ y in Set.Ioc (-1) 1, F y := hsplit
    have hlt : ENNReal.ofReal (1 - 1 / N) <
        ENNReal.ofReal (1 - 1 / N + 1 / ((n + 1 : ℝ) * N)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff]
      · exact lt_add_of_pos_right _ (by positivity)
      · positivity
    exact hlt.trans_le hsum_val

end RandomPolynomialProb

end Papers.arxiv_2101_12453
