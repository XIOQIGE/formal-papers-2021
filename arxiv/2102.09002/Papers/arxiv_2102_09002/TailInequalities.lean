module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding, Chernoff, and Okamoto Tail Inequalities

Formalizes Lemmas 1 and 2 (`\label{lem:hoeffding}` and `\label{lem:chernoff}`) of Section 2.1 of
Ioannis Caragiannis, George Christodoulou, and Nicos Protopapas,
*Impartial selection with prior information* (`arXiv:2102.09002`), together with finite-sum,
symmetry, and stochastic-domination lemmas for `Bin(n, p)`.

## Main definitions

- `halfI`: the unit-interval element `1 / 2 : unitInterval`.

## Main results

- `hoeffding_inequality` (`\label{lem:hoeffding}`): Hoeffding's inequality for independent bounded
  random variables, derived from Mathlib's sub-Gaussian MGF library.
- `chernoff_okamoto_upper` (`\label{eq:okamoto}`), `chernoff_upper` (`\label{eq:chernoff-upper}`),
  `chernoff_okamoto_lower` (`\label{eq:okamoto-lower}`), `chernoff_lower`
  (`\label{eq:chernoff-lower}`), and `chernoff_bounds` (`\label{lem:chernoff}`): Okamoto and
  standard multiplicative Chernoff bounds for `Bin(n, p)`.
- `binomial_tail_ge_mono_p`, `binomial_tail_gt_mono_p`, `binomial_tail_lt_anti_p`: stochastic
  domination of `Bin(n, p)` in `p`.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

/-- The probability `1 / 2` in `unitInterval`. -/
noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Value of `halfI` as a real number. -/
@[simp]
theorem coe_halfI : (halfI : ℝ) = 1 / 2 := by
  unfold halfI; rfl

/-- Symmetry of `halfI`: `σ halfI = halfI`. -/
@[simp]
theorem symm_halfI : σ halfI = halfI := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-! ### Finite-sum representation, symmetry, and monotonicity of `Bin(n, p)` -/

private theorem measure_finsetSum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The `Bin(n, p)` probability of any decidable predicate `P : ℕ → Prop` equals the finite sum
over `k ∈ Finset.Iic n` satisfying `P k`. -/
theorem binomial_real_setOf_eq_sum (n : ℕ) (p : I) (P : ℕ → Prop) [DecidablePred P] :
    Bin(n, p).real {k | P k} =
      ∑ k ∈ (Finset.Iic n).filter P,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [measureReal_def, binomial_eq_sum_dirac, measure_finsetSum_apply]
  have hterm : ∀ k ∈ Finset.Iic n,
      (ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
          Measure.dirac k) {m | P m} =
        if P k then
          ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))
        else 0 := fun k _ ↦ by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' k MeasurableSet.of_discrete]
    by_cases hPk : P k <;> simp [Set.indicator, hPk]
  rw [Finset.sum_congr rfl hterm, ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact ENNReal.toReal_ofReal binomial_nonneg
    · simp
  · intro k _
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top

/-- Singleton probability of `Bin(n, 1/2)`. -/
theorem binomial_half_real_singleton {n k : ℕ} (hk : k ≤ n) :
    Bin(n, halfI).real {k} = (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  rw [binomial_real_singleton, coe_halfI]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, one_div]

/-- Reflection symmetry of the binomial distribution: `Bin(n, p)[B ≤ x] = Bin(n, 1 - p)[B ≥ n - x]`.
-/
theorem binomial_real_le_eq_symm_ge (n : ℕ) (p : I) (x : ℝ) :
    Bin(n, p).real {k | (k : ℝ) ≤ x} = Bin(n, σ p).real {k | (n : ℝ) - x ≤ (k : ℝ)} := by
  classical
  rw [binomial_real_setOf_eq_sum, binomial_real_setOf_eq_sum]
  refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk ⊢
    refine ⟨Nat.sub_le n k, ?_⟩
    rw [Nat.cast_sub hk.1]
    linarith [hk.2]
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hk₁ hk₂
    dsimp only at hEq
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hm
    refine ⟨n - m, ?_, Nat.sub_sub_self hm.1⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic]
    refine ⟨Nat.sub_le n m, ?_⟩
    rw [Nat.cast_sub hm.1]
    linarith [hm.2]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk
    rw [Nat.choose_symm hk.1, Nat.sub_sub_self hk.1, unitInterval.coe_symm_eq]
    have h1 : (1 : ℝ) - (1 - (p : ℝ)) = (p : ℝ) := by ring
    rw [h1]
    ring

/-- For `B ~ Bin(n, 1/2)`, `Pr[B ≤ n / 2] ≥ 1 / 2`. -/
theorem binomial_half_real_le_half_ge_half (n : ℕ) :
    (1 : ℝ) / 2 ≤ Bin(n, halfI).real {k | (k : ℝ) ≤ (n : ℝ) / 2} := by
  have hsym : Bin(n, halfI).real {k | (k : ℝ) ≤ (n : ℝ) / 2} =
      Bin(n, halfI).real {k | (n : ℝ) / 2 ≤ (k : ℝ)} := by
    rw [binomial_real_le_eq_symm_ge, symm_halfI]
    congr 1; ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hunion : (Set.univ : Set ℕ) =
      {k : ℕ | (k : ℝ) ≤ (n : ℝ) / 2} ∪ {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)} := by
    ext k; simp [le_total]
  have h1 : (1 : ℝ) ≤ Bin(n, halfI).real {k | (k : ℝ) ≤ (n : ℝ) / 2} +
      Bin(n, halfI).real {k | (n : ℝ) / 2 ≤ (k : ℝ)} := by
    calc (1 : ℝ) = Bin(n, halfI).real Set.univ := probReal_univ.symm
      _ = Bin(n, halfI).real
            ({k : ℕ | (k : ℝ) ≤ (n : ℝ) / 2} ∪ {k : ℕ | (n : ℝ) / 2 ≤ (k : ℝ)}) := by
          rw [hunion]
      _ ≤ Bin(n, halfI).real {k | (k : ℝ) ≤ (n : ℝ) / 2} +
            Bin(n, halfI).real {k | (n : ℝ) / 2 ≤ (k : ℝ)} :=
          measureReal_union_le _ _
  linarith

/-- Binomial tail sum `T(n, p, c) = ∑_{k=c}^n choose(n, k) p^k (1-p)^(n-k)`. -/
private def binomTailSum (n : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Iic n).filter (fun k ↦ c ≤ k),
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private theorem binomTailSum_zero_c (n : ℕ) (p : ℝ) : binomTailSum n p 0 = 1 := by
  unfold binomTailSum
  have hf : (Finset.Iic n).filter (fun k ↦ 0 ≤ k) = Finset.range (n + 1) := by
    ext k; simp
  rw [hf]
  have h := add_pow p (1 - p) n
  simp only [add_sub_cancel, one_pow] at h
  calc (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := h.symm

private theorem binomTailSum_anti_c (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    binomTailSum n p c₂ ≤ binomTailSum n p c₁ := by
  unfold binomTailSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ ?_)
  · simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hc.trans hk.2⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem binomTailSum_succ (n : ℕ) (p : ℝ) (c : ℕ) :
    binomTailSum (n + 1) p (c + 1) =
      p * binomTailSum n p c + (1 - p) * binomTailSum n p (c + 1) := by
  unfold binomTailSum
  have hsplit : ∀ k ∈ (Finset.Iic (n + 1)).filter (fun k ↦ c + 1 ≤ k),
      ((n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) =
        p * ((n.choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - (k - 1))) +
        (1 - p) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic] at hk
    rcases k with _ | m
    · omega
    have hmn : m ≤ n := by omega
    have hsub0 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub0, Nat.choose_succ_succ, Nat.cast_add]
    by_cases hm_eq : m = n
    · rw [hm_eq]
      have h0 : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
      rw [h0]
      simp [pow_succ]
      ring
    · have h1 : n + 1 - (m + 1) = n - m := by omega
      have h2 : n - m = (n - (m + 1)) + 1 := by omega
      rw [h1, pow_succ, h2, pow_succ]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Iic] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hk₁ hk₂
      dsimp only at hEq
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hm
      refine ⟨m + 1, ?_, Nat.add_sub_cancel m 1⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic]
      omega
    · intro _ _; rfl
  · congr 1
    by_cases hcn : c + 1 ≤ n + 1
    · have hfilt : (Finset.Iic (n + 1)).filter (fun k ↦ c + 1 ≤ k) =
          insert (n + 1) ((Finset.Iic n).filter (fun k ↦ c + 1 ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hfilt, Finset.sum_insert (by simp)]
      simp
    · have hfilt : (Finset.Iic (n + 1)).filter (fun k ↦ c + 1 ≤ k) =
          (Finset.Iic n).filter (fun k ↦ c + 1 ≤ k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Iic]
        omega
      rw [hfilt]

private theorem binomTailSum_mono_p (n : ℕ) :
    ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → ∀ c : ℕ,
      binomTailSum n p c ≤ binomTailSum n q c := by
  induction n with
  | zero =>
    intro p q _ _ _ c
    unfold binomTailSum
    refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_Iic, Nat.le_zero] at hk
    simp [hk.1]
  | succ n ih =>
    intro p q hp0 hpq hq1 c
    cases c with
    | zero =>
      rw [binomTailSum_zero_c, binomTailSum_zero_c]
    | succ c =>
      rw [binomTailSum_succ, binomTailSum_succ]
      have h1 : binomTailSum n p c ≤ binomTailSum n q c := ih hp0 hpq hq1 c
      have h2 : binomTailSum n p (c + 1) ≤ binomTailSum n q (c + 1) := ih hp0 hpq hq1 (c + 1)
      have h3 : binomTailSum n q (c + 1) ≤ binomTailSum n q c :=
        binomTailSum_anti_c n (hp0.trans hpq) hq1 (Nat.le_succ c)
      have hp1 : 0 ≤ 1 - p := by linarith
      nlinarith

/-- Stochastic domination of `Bin(n, p)` in `p`: `Pr[Bin(n, p) ≥ c]` is nondecreasing in `p`. -/
theorem binomial_tail_ge_mono_p (n c : ℕ) {p q : I} (hpq : p ≤ q) :
    Bin(n, p).real {k | c ≤ k} ≤ Bin(n, q).real {k | c ≤ k} := by
  rw [binomial_real_setOf_eq_sum, binomial_real_setOf_eq_sum]
  exact binomTailSum_mono_p n p.2.1 hpq q.2.2 c

/-- Stochastic domination of `Bin(n, p)` in `p` for strict upper tails `Pr[B > c]`. -/
theorem binomial_tail_gt_mono_p (n c : ℕ) {p q : I} (hpq : p ≤ q) :
    Bin(n, p).real {k | c < k} ≤ Bin(n, q).real {k | c < k} := by
  simpa [Nat.succ_le_iff] using binomial_tail_ge_mono_p n (c + 1) hpq

/-- Stochastic domination of `Bin(n, p)` in `p` for strict lower tails `Pr[B < c]`. -/
theorem binomial_tail_lt_anti_p (n c : ℕ) {p q : I} (hpq : p ≤ q) :
    Bin(n, q).real {k | k < c} ≤ Bin(n, p).real {k | k < c} := by
  have hcomp : ∀ r : I, Bin(n, r).real {k | k < c} = 1 - Bin(n, r).real {k | c ≤ k} := fun r ↦ by
    have heq : {k : ℕ | k < c} = ({k : ℕ | c ≤ k})ᶜ := by ext k; simp
    rw [heq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  rw [hcomp p, hcomp q]
  linarith [binomial_tail_ge_mono_p n c hpq]

/-! ### Lemma 1: Hoeffding's inequality (`\label{lem:hoeffding}`) -/

/-- **Lemma 1 (`\label{lem:hoeffding}`, Hoeffding 1963)**:
For independent random variables `X_j` bounded a.s. in `[a_j, b_j]` over `j ∈ s`,
`E[∑ X_j] = ∑ E[X_j]` and for every `ν ≥ 0`,
`Pr[|∑ X_j - E[∑ X_j]| ≥ ν] ≤ 2 exp(-2 ν² / ∑ (b_j - a_j)²)`. -/
theorem hoeffding_inequality {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (h_indep : iIndepFun X P)
    (h_meas : ∀ j ∈ s, AEMeasurable (X j) P)
    (h_bdd : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (a j) (b j))
    {ν : ℝ} (hν : 0 ≤ ν) :
    (∫ ω, ∑ j ∈ s, X j ω ∂P) = (∑ j ∈ s, ∫ ω, X j ω ∂P) ∧
      P.real {ω | ν ≤ |(∑ j ∈ s, X j ω) - ∫ ω', ∑ j ∈ s, X j ω' ∂P|} ≤
        2 * Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) := by
  have h_int : ∀ j ∈ s, Integrable (X j) P := fun j hj ↦
    Integrable.of_mem_Icc (a j) (b j) (h_meas j hj) (h_bdd j hj)
  have h_exp : (∫ ω, ∑ j ∈ s, X j ω ∂P) = ∑ j ∈ s, ∫ ω, X j ω ∂P :=
    MeasureTheory.integral_finsetSum s h_int
  refine ⟨h_exp, ?_⟩
  rw [h_exp]
  let Y : ι → Ω → ℝ := fun j ω ↦ X j ω - ∫ ω', X j ω' ∂P
  let c : ι → ℝ≥0 := fun j ↦ (‖b j - a j‖₊ / 2) ^ 2
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun j x ↦ x - ∫ ω', X j ω' ∂P) (fun _ ↦ measurable_id.sub_const _)
  have hY_subG : ∀ j ∈ s, HasSubgaussianMGF (Y j) (c j) P := fun j hj ↦
    hasSubgaussianMGF_of_mem_Icc (h_meas j hj) (h_bdd j hj)
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ j ∈ s, Y j ω) (∑ j ∈ s, c j) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
  have hc_cast : (2 * ((∑ j ∈ s, c j : ℝ≥0) : ℝ)) = (∑ j ∈ s, (b j - a j) ^ 2) / 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hexp_eq :
      -ν ^ 2 / (2 * ((∑ j ∈ s, c j : ℝ≥0) : ℝ)) = -(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2 := by
    rw [hc_cast]
    by_cases h0 : (∑ j ∈ s, (b j - a j) ^ 2) = 0
    · simp [h0]
    · field_simp [h0]
  have h_upper : P.real {ω | ν ≤ ∑ j ∈ s, Y j ω} ≤
      Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) :=
    (hsum_subG.measure_ge_le hν).trans_eq (by rw [hexp_eq])
  have h_lower : P.real {ω | ν ≤ -(∑ j ∈ s, Y j ω)} ≤
      Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) :=
    (hsum_subG.neg.measure_ge_le hν).trans_eq (by rw [hexp_eq])
  have h_set :
      {ω | ν ≤ |(∑ j ∈ s, X j ω) - ∑ j ∈ s, ∫ ω', X j ω' ∂P|} ⊆
        {ω | ν ≤ ∑ j ∈ s, Y j ω} ∪ {ω | ν ≤ -(∑ j ∈ s, Y j ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hdiff : (∑ j ∈ s, X j ω) - ∑ j ∈ s, ∫ ω', X j ω' ∂P = ∑ j ∈ s, Y j ω := by
      simp [Y, Finset.sum_sub_distrib]
    rw [hdiff] at hω
    exact le_abs.mp hω
  calc P.real {ω | ν ≤ |(∑ j ∈ s, X j ω) - ∑ j ∈ s, ∫ ω', X j ω' ∂P|}
      ≤ P.real ({ω | ν ≤ ∑ j ∈ s, Y j ω} ∪ {ω | ν ≤ -(∑ j ∈ s, Y j ω)}) :=
        measureReal_mono h_set
    _ ≤ P.real {ω | ν ≤ ∑ j ∈ s, Y j ω} + P.real {ω | ν ≤ -(∑ j ∈ s, Y j ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) +
          Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) :=
        add_le_add h_upper h_lower
    _ = 2 * Real.exp (-(2 * ν ^ 2) / ∑ j ∈ s, (b j - a j) ^ 2) := by ring

/-! ### Lemma 2: Chernoff and Okamoto bounds (`\label{lem:chernoff}`) -/

/-- Universal Cramér-Chernoff MGF upper bound for `Bin(n, p)`:
for every `t ≥ 0`, `Pr[B ≥ x] ≤ exp(-t x) (1 - p + p exp t)^n`. -/
theorem binomial_chernoff_mgf_upper (n : ℕ) (p : I) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
      Real.exp (-t * x) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n := by
  classical
  rw [binomial_real_setOf_eq_sum]
  calc (∑ k ∈ (Finset.Iic n).filter (fun k : ℕ ↦ x ≤ (k : ℝ)),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))
      ≤ ∑ k ∈ (Finset.Iic n).filter (fun k : ℕ ↦ x ≤ (k : ℝ)),
          Real.exp (-t * x) *
            ((n.choose k : ℝ) * ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [Finset.mem_filter] at hk
        have hexp : (1 : ℝ) ≤ Real.exp (-t * x) * (Real.exp t) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [hk.2])
        have hnn : 0 ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
          binomial_nonneg
        calc (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
            = 1 * ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := (one_mul _).symm
          _ ≤ (Real.exp (-t * x) * (Real.exp t) ^ k) *
                ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) :=
              mul_le_mul_of_nonneg_right hexp hnn
          _ = Real.exp (-t * x) *
                ((n.choose k : ℝ) * ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
              rw [mul_pow]; ring
    _ ≤ ∑ k ∈ Finset.Iic n,
          Real.exp (-t * x) *
            ((n.choose k : ℝ) * ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        have hp0 : 0 ≤ (p : ℝ) := p.2.1
        have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
        positivity
    _ = Real.exp (-t * x) *
          ∑ k ∈ Finset.range (n + 1),
            ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.range_succ_eq_Iic]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = Real.exp (-t * x) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n := by
        rw [← add_pow, add_comm]

/-- Binary KL divergence bound for Okamoto's inequality: for `1/2 ≤ p ≤ q < 1`,
`q log(q/p) + (1-q) log((1-q)/(1-p)) ≥ (q - p)² / (2 p (1 - p))`. -/
private theorem kl_ge_sq_div_two_mul_var {p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p ≤ q) (hq1 : q < 1) :
    (q - p) ^ 2 / (2 * p * (1 - p)) ≤
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 1 - p := by linarith
  let f : ℝ → ℝ := fun u ↦
    u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)) -
      (u - p) ^ 2 / (2 * p * (1 - p))
  let g : ℝ → ℝ := fun u ↦
    Real.log (u / p) - Real.log ((1 - u) / (1 - p)) - (u - p) / (p * (1 - p))
  have hlog1_deriv : ∀ u ∈ Set.Icc p q, HasDerivAt (fun t ↦ Real.log (t / p)) (1 / u) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hp0 hu.1
    have hdiv : HasDerivAt (fun t ↦ t / p) (1 / p) u := (hasDerivAt_id u).div_const p
    have hl := hdiv.log (ne_of_gt (div_pos hu0 hp0))
    convert hl using 1
    field_simp [ne_of_gt hp0, ne_of_gt hu0]
  have hlog2_deriv : ∀ u ∈ Set.Icc p q,
      HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - p))) (-1 / (1 - u)) u := by
    intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hl := (hs.div_const (1 - p)).log (ne_of_gt (div_pos hu1 hp1))
    convert hl using 1
    field_simp [ne_of_gt hp1, ne_of_gt hu1]
  have hf_deriv : ∀ u ∈ Set.Icc p q, HasDerivAt f (g u) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hp0 hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have h1 : HasDerivAt (fun t ↦ t * Real.log (t / p)) (1 * Real.log (u / p) + u * (1 / u)) u :=
      (hasDerivAt_id u).mul (hlog1_deriv u hu)
    have h2 : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - p)))
        ((-1) * Real.log ((1 - u) / (1 - p)) + (1 - u) * (-1 / (1 - u))) u := by
      have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      exact hs.mul (hlog2_deriv u hu)
    have h3 : HasDerivAt (fun t ↦ (t - p) ^ 2 / (2 * p * (1 - p)))
        ((2 * (u - p)) / (2 * p * (1 - p))) u := by
      have hs : HasDerivAt (fun t ↦ (t - p) ^ 2) (2 * (u - p) ^ (2 - 1) * 1) u :=
        ((hasDerivAt_id u).sub_const p).pow 2
      simpa using hs.div_const (2 * p * (1 - p))
    convert (h1.add h2).sub h3 using 1
    simp only [g]
    field_simp [ne_of_gt hu0, ne_of_gt hu1, ne_of_gt hp0, ne_of_gt hp1]
    ring
  have hg_deriv : ∀ u ∈ Set.Icc p q,
      HasDerivAt g (1 / (u * (1 - u)) - 1 / (p * (1 - p))) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hp0 hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have h3 : HasDerivAt (fun t ↦ (t - p) / (p * (1 - p))) (1 / (p * (1 - p))) u := by
      simpa using ((hasDerivAt_id u).sub_const p).div_const (p * (1 - p))
    convert ((hlog1_deriv u hu).sub (hlog2_deriv u hu)).sub h3 using 1
    field_simp [ne_of_gt hu0, ne_of_gt hu1, ne_of_gt hp0, ne_of_gt hp1]
    ring
  have hg_nonneg : ∀ u ∈ Set.Icc p q, 0 ≤ g u := by
    have hg_mono : MonotoneOn g (Set.Icc p q) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc p q) ?_ ?_ ?_
      · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc p q := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have hu0 : 0 < u := lt_of_lt_of_le hp0 hu'.1
        have hu1 : 0 < 1 - u := by linarith [hu'.2]
        have hvar : u * (1 - u) ≤ p * (1 - p) := by nlinarith [hu'.1, hp]
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (mul_pos hu0 hu1) hvar
    intro u hu
    have hgp : g p = 0 := by simp [g, div_self (ne_of_gt hp0), div_self (ne_of_gt hp1)]
    rw [← hgp]
    exact hg_mono ⟨le_rfl, hpq⟩ hu hu.1
  have hf_mono : MonotoneOn f (Set.Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q) ?_ ?_ ?_
    · exact fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc p q := interior_subset hu
      rw [(hf_deriv u hu').deriv]
      exact hg_nonneg u hu'
  have hfp : f p = 0 := by simp [f, div_self (ne_of_gt hp0), div_self (ne_of_gt hp1)]
  have hfq : 0 ≤ f q := by
    rw [← hfp]
    exact hf_mono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  dsimp only [f] at hfq
  linarith

/-- **Lemma 2 (`\label{eq:okamoto}`, Okamoto upper tail)**:
For `B ~ Bin(n, p)` with `μ = n * p ≥ n / 2` and `x ≥ μ`,
`Pr[B ≥ x] ≤ exp(-(x - μ)² n / (2 μ (n - μ)))`. -/
theorem chernoff_okamoto_upper (n : ℕ) (p : I) {x : ℝ}
    (hμ : (n : ℝ) / 2 ≤ (n : ℝ) * (p : ℝ)) (hx : (n : ℝ) * (p : ℝ) ≤ x) :
    Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
      Real.exp (-((x - (n : ℝ) * (p : ℝ)) ^ 2 * (n : ℝ)) /
        (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ)))) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp_ge_half : (1 : ℝ) / 2 ≤ (p : ℝ) := by nlinarith
  by_cases hp1 : (p : ℝ) = 1
  · simp only [hp1, mul_one, sub_self, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hp_lt_one : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
  by_cases hxn : (n : ℝ) < x
  · classical
    have hzero : Bin(n, p).real {k | x ≤ (k : ℝ)} = 0 := by
      rw [binomial_real_setOf_eq_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Iic] at hk
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk.1
      linarith [hk.2]
    rw [hzero]
    exact (Real.exp_pos _).le
  push Not at hxn
  by_cases hxq : x = (n : ℝ)
  · subst hxq
    classical
    have hsing : Bin(n, p).real {k | (n : ℝ) ≤ (k : ℝ)} = (p : ℝ) ^ n := by
      rw [binomial_real_setOf_eq_sum]
      have hf : (Finset.Iic n).filter (fun k : ℕ ↦ (n : ℝ) ≤ (k : ℝ)) = {n} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, Nat.cast_le]
        omega
      rw [hf, Finset.sum_singleton]
      simp
    rw [hsing]
    have hp0 : 0 < (p : ℝ) := by linarith
    have hlog : (1 - (p : ℝ)) / (2 * (p : ℝ)) ≤ -Real.log (p : ℝ) := by
      have hlp : 1 - (p : ℝ) ≤ -Real.log (p : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hp0]
      have h2p : (1 : ℝ) ≤ 2 * (p : ℝ) := by linarith
      exact (div_le_self (by linarith) h2p).trans hlp
    have hexp_eq :
        -(((n : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ))) =
        -((n : ℝ) * ((1 - (p : ℝ)) / (2 * (p : ℝ)))) := by
      have hp0' : (p : ℝ) ≠ 0 := ne_of_gt hp0
      have h1p : (1 - (p : ℝ)) ≠ 0 := by linarith
      field_simp [ne_of_gt hn_pos, hp0', h1p]
    rw [hexp_eq]
    calc (p : ℝ) ^ n = (Real.exp (Real.log (p : ℝ))) ^ n := by rw [Real.exp_log hp0]
      _ = Real.exp ((n : ℝ) * Real.log (p : ℝ)) := (Real.exp_nat_mul _ n).symm
      _ ≤ Real.exp (-((n : ℝ) * ((1 - (p : ℝ)) / (2 * (p : ℝ))))) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hn_pos, hlog]
  set q : ℝ := x / (n : ℝ)
  have hpq : (p : ℝ) ≤ q := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hq1 : q < 1 := (div_lt_one hn_pos).mpr (lt_of_le_of_ne hxn hxq)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hx_eq : x = (n : ℝ) * q := (mul_div_cancel₀ x (ne_of_gt hn_pos)).symm
  let t : ℝ := Real.log ((q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)))
  have ht0 : 0 ≤ t := by
    apply Real.log_nonneg
    rw [one_le_div (mul_pos hp0 h1q)]
    nlinarith
  have hmgf := binomial_chernoff_mgf_upper n p x ht0
  have hbase : (1 - (p : ℝ)) + (p : ℝ) * Real.exp t = (1 - (p : ℝ)) / (1 - q) := by
    rw [Real.exp_log (div_pos (mul_pos hq0 h1p) (mul_pos hp0 h1q))]
    field_simp [ne_of_gt hp0, ne_of_gt h1q]
    ring
  have hkl_eq :
      Real.exp (-t * x) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n =
        Real.exp (-(n : ℝ) * (q * Real.log (q / (p : ℝ)) +
          (1 - q) * Real.log ((1 - q) / (1 - (p : ℝ))))) := by
    rw [hbase]
    have hpos : 0 < (1 - (p : ℝ)) / (1 - q) := div_pos h1p h1q
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have ht_eq : t = Real.log (q / (p : ℝ)) - Real.log ((1 - q) / (1 - (p : ℝ))) := by
      simp only [t]
      have hr : (q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)) =
          (q / (p : ℝ)) / ((1 - q) / (1 - (p : ℝ))) := by
        field_simp [ne_of_gt hp0, ne_of_gt h1p, ne_of_gt h1q]
      rw [hr, Real.log_div (ne_of_gt (div_pos hq0 hp0)) (ne_of_gt (div_pos h1q h1p))]
    have hlog_inv : Real.log ((1 - (p : ℝ)) / (1 - q)) = -Real.log ((1 - q) / (1 - (p : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    rw [hx_eq, ht_eq, hlog_inv]
    ring
  have hkl := kl_ge_sq_div_two_mul_var hp_ge_half hpq hq1
  have hexp_eq :
      -((x - (n : ℝ) * (p : ℝ)) ^ 2 * (n : ℝ)) /
        (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ))) =
      -(n : ℝ) * ((q - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ)))) := by
    rw [hx_eq]
    field_simp [ne_of_gt hn_pos, ne_of_gt hp0, ne_of_gt h1p]
  calc Bin(n, p).real {k | x ≤ (k : ℝ)}
      ≤ Real.exp (-t * x) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n := hmgf
    _ = Real.exp (-(n : ℝ) * (q * Real.log (q / (p : ℝ)) +
          (1 - q) * Real.log ((1 - q) / (1 - (p : ℝ))))) := hkl_eq
    _ ≤ Real.exp (-(n : ℝ) * ((q - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hn_pos, hkl]
    _ = Real.exp (-((x - (n : ℝ) * (p : ℝ)) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ)))) := by
        rw [hexp_eq]

/-- Auxiliary elementary inequality: for `δ ∈ [0, 1]`, `(1 + δ) log(1 + δ) - δ ≥ δ² / 3`. -/
private theorem one_add_mul_log_sub_ge_sq_div_three {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let f : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u - u ^ 2 / 3
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - 2 * u / 3
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g u) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have ha : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa using ha.log (ne_of_gt hu1)
    have hmul : HasDerivAt (fun t ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := ha.mul hlog
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 3) (2 * u / 3) u := by
      convert (hasDerivAt_pow 2 u).div_const 3 using 1
      ring
    have hcomb : HasDerivAt f
        (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1 - 2 * u / 3) u :=
      (hmul.sub (hasDerivAt_id u)).sub hsq
    refine hcomb.congr_deriv ?_
    dsimp only [g]
    field_simp [ne_of_gt hu1]
    ring
  have hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u := by
    intro u hu
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ Real.log (1 + t)) := by
      have hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx' : 1 + x ∈ Set.Ioi (0 : ℝ) := by simp; linarith [hx.1]
      have hy' : 1 + y ∈ Set.Ioi (0 : ℝ) := by simp; linarith [hy.1]
      have hlin : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
        calc a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
          _ = 1 + (a * x + b * y) := by rw [hab]
      simpa [smul_eq_mul, hlin] using hlog.2 hx' hy' ha hb hab
    have h01 := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr hu.2) hu.1 (by ring : (1 - u) + u = 1)
    simp only [smul_eq_mul, add_zero, mul_zero, zero_add, mul_one, Real.log_one] at h01
    have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2] at h01
    simp only [g]
    nlinarith [hu.1]
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      rw [(hf_deriv u hu').deriv]
      exact hg_nonneg u hu'
  have hf0 : f 0 = 0 := by simp [f]
  have hfd : 0 ≤ f δ := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  dsimp only [f] at hfd
  linarith

/-- **Lemma 2 (`\label{eq:chernoff-upper}`, standard multiplicative Chernoff upper tail)**:
For `B ~ Bin(n, p)` with `μ = n * p` and `μ ≤ x ≤ 2 * μ`,
`Pr[B ≥ x] ≤ exp(-(x - μ)² / (3 μ))`. -/
theorem chernoff_upper (n : ℕ) (p : I) {x : ℝ}
    (hx_lo : (n : ℝ) * (p : ℝ) ≤ x) (hx_hi : x ≤ 2 * ((n : ℝ) * (p : ℝ))) :
    Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
      Real.exp (-((x - (n : ℝ) * (p : ℝ)) ^ 2) / (3 * ((n : ℝ) * (p : ℝ)))) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  by_cases hμ0 : μ = 0
  · simp only [hμ0, mul_zero, div_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hμ_pos : 0 < μ := lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg n) p.2.1) (Ne.symm hμ0)
  set δ : ℝ := (x - μ) / μ
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hx_lo) hμ_pos.le
  have hδ1 : δ ≤ 1 := (div_le_one hμ_pos).mpr (by linarith)
  let t : ℝ := Real.log (1 + δ)
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmgf := binomial_chernoff_mgf_upper n p x ht0
  have h1p : (1 - (p : ℝ)) + (p : ℝ) * Real.exp t ≤ Real.exp ((p : ℝ) * (Real.exp t - 1)) := by
    have h := Real.add_one_le_exp ((p : ℝ) * (Real.exp t - 1))
    linarith
  have h1p_nn : 0 ≤ (1 - (p : ℝ)) + (p : ℝ) * Real.exp t := by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    positivity
  have hpow : ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n ≤
      Real.exp (μ * (Real.exp t - 1)) := by
    calc ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n
        ≤ (Real.exp ((p : ℝ) * (Real.exp t - 1))) ^ n :=
          pow_le_pow_left₀ h1p_nn h1p n
      _ = Real.exp (μ * (Real.exp t - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [μ]; ring
  have hcomb :
      Real.exp (-t * x) * Real.exp (μ * (Real.exp t - 1)) =
        Real.exp (-(μ * ((1 + δ) * Real.log (1 + δ) - δ))) := by
    rw [← Real.exp_add]
    congr 1
    have hxt : x = (1 + δ) * μ := by simp only [δ]; field_simp [ne_of_gt hμ_pos]; ring
    have het : Real.exp t = 1 + δ := Real.exp_log (by linarith)
    rw [hxt, het]
    simp only [t]
    ring
  have hkl := one_add_mul_log_sub_ge_sq_div_three hδ0 hδ1
  have hexp_eq : -((x - μ) ^ 2) / (3 * μ) = -(μ * (δ ^ 2 / 3)) := by
    simp only [δ]
    field_simp [ne_of_gt hμ_pos]
  calc Bin(n, p).real {k | x ≤ (k : ℝ)}
      ≤ Real.exp (-t * x) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ^ n := hmgf
    _ ≤ Real.exp (-t * x) * Real.exp (μ * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-(μ * ((1 + δ) * Real.log (1 + δ) - δ))) := hcomb
    _ ≤ Real.exp (-(μ * (δ ^ 2 / 3))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hμ_pos, hkl]
    _ = Real.exp (-((x - μ) ^ 2) / (3 * μ)) := by rw [hexp_eq]

/-- **Lemma 2 (`\label{eq:okamoto-lower}`, Okamoto lower tail)**:
For `B ~ Bin(n, p)` with `μ = n * p ≤ n / 2` and `x ≤ μ`,
`Pr[B ≤ x] ≤ exp(-(μ - x)² n / (2 μ (n - μ)))`. -/
theorem chernoff_okamoto_lower (n : ℕ) (p : I) {x : ℝ}
    (hμ : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) / 2) (hx : x ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {k | (k : ℝ) ≤ x} ≤
      Real.exp (-(((n : ℝ) * (p : ℝ) - x) ^ 2 * (n : ℝ)) /
        (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ)))) := by
  rw [binomial_real_le_eq_symm_ge]
  have hμ' : (n : ℝ) / 2 ≤ (n : ℝ) * (σ p : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hx' : (n : ℝ) * (σ p : ℝ) ≤ (n : ℝ) - x := by
    rw [unitInterval.coe_symm_eq]; linarith
  have h := chernoff_okamoto_upper n (σ p) hμ' hx'
  refine h.trans_eq ?_
  congr 1
  rw [unitInterval.coe_symm_eq]
  ring

/-- **Lemma 2 (`\label{eq:chernoff-lower}`, standard multiplicative Chernoff lower tail)**:
For `B ~ Bin(n, p)` with `μ = n * p` and `2 * μ - n ≤ x ≤ μ`,
`Pr[B ≤ x] ≤ exp(-(μ - x)² / (3 (n - μ)))`. -/
theorem chernoff_lower (n : ℕ) (p : I) {x : ℝ}
    (hx_lo : 2 * ((n : ℝ) * (p : ℝ)) - (n : ℝ) ≤ x) (hx_hi : x ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {k | (k : ℝ) ≤ x} ≤
      Real.exp (-(((n : ℝ) * (p : ℝ) - x) ^ 2) / (3 * ((n : ℝ) - (n : ℝ) * (p : ℝ)))) := by
  rw [binomial_real_le_eq_symm_ge]
  have hlo' : (n : ℝ) * (σ p : ℝ) ≤ (n : ℝ) - x := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hhi' : (n : ℝ) - x ≤ 2 * ((n : ℝ) * (σ p : ℝ)) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have h := chernoff_upper n (σ p) hlo' hhi'
  refine h.trans_eq ?_
  congr 1
  rw [unitInterval.coe_symm_eq]
  ring

/-- **Lemma 2 (`\label{lem:chernoff}`, combined statement)**:
Bundles all four Chernoff and Okamoto inequalities for `B ~ Bin(n, p)` (`μ = n * p`). -/
theorem chernoff_bounds (n : ℕ) (p : I) :
    (∀ x, (n : ℝ) * (p : ℝ) ≤ x → (n : ℝ) / 2 ≤ (n : ℝ) * (p : ℝ) →
      Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
        Real.exp (-((x - (n : ℝ) * (p : ℝ)) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ))))) ∧
    (∀ x, (n : ℝ) * (p : ℝ) ≤ x → (n : ℝ) * (p : ℝ) < (n : ℝ) / 2 →
      x ≤ 2 * ((n : ℝ) * (p : ℝ)) →
      Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
        Real.exp (-((x - (n : ℝ) * (p : ℝ)) ^ 2) / (3 * ((n : ℝ) * (p : ℝ))))) ∧
    (∀ x, x ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ (n : ℝ) / 2 →
      Bin(n, p).real {k | (k : ℝ) ≤ x} ≤
        Real.exp (-(((n : ℝ) * (p : ℝ) - x) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) - (n : ℝ) * (p : ℝ))))) ∧
    (∀ x, x ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) / 2 < (n : ℝ) * (p : ℝ) →
      2 * ((n : ℝ) * (p : ℝ)) - (n : ℝ) ≤ x →
      Bin(n, p).real {k | (k : ℝ) ≤ x} ≤
        Real.exp (-(((n : ℝ) * (p : ℝ) - x) ^ 2) /
          (3 * ((n : ℝ) - (n : ℝ) * (p : ℝ))))) :=
  ⟨fun _ hx hμ ↦ chernoff_okamoto_upper n p hμ hx,
   fun _ hx _ hx2 ↦ chernoff_upper n p hx hx2,
   fun _ hx hμ ↦ chernoff_okamoto_lower n p hμ hx,
   fun _ hx _ hx2 ↦ chernoff_lower n p hx2 hx⟩

end Papers.arxiv_2102_09002
