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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Compound Binomial Anti-Concentration and Deletion Mixture Concentration

This module formalizes the probabilistic building blocks used in the analysis of random deletion
channels in Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally
Decodable and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under
standard Lean axioms:

1. **Compound Binomial Anti-Concentration**: For $n \in \mathbb{N}$, $0 \le s < t \le 1$, and
   $0 \le k \le n$, the compound distribution $B(n, \mathbf{U}[s, t])$ assigns probability at most
   $\frac{1}{(t - s)(n + 1)}$ to outcome $k$, proved via the telescoping binomial tail identity.
2. **Independent Coordinate Deletions and Hoeffding Concentration**: Product Bernoulli deletion
   distributions `indepDelPMF`, disjoint-region factorization, uniform-rate block deletion mixtures
   `uniformRateDelPMF`, closure under random set union via `InIndepDelHull`, and Hoeffding's upper
   tail bound for heterogeneous deletion probabilities.

## Main declarations

* `Papers.arxiv_2111_01060.compoundBinomMass`, `Papers.arxiv_2111_01060.compoundBinomPMF`:
  Probability mass and `PMF` of the compound binomial distribution $B(n, \mathbf{U}[s, t])$.
* `Papers.arxiv_2111_01060.compoundBinomMass_le`,
  `Papers.arxiv_2111_01060.compoundBinomPMF_toReal_le`: Anti-concentration upper bound
  $\Pr[X = k] \le \frac{1}{(t - s)(n + 1)}$.
* `Papers.arxiv_2111_01060.indepDelPMF`, `Papers.arxiv_2111_01060.uniformRateDelPMF`,
  `Papers.arxiv_2111_01060.pmfUnion`, `Papers.arxiv_2111_01060.InIndepDelHull`:
  Coordinate-independent deletion distributions, uniform-rate block mixtures, union composition,
  and the sub-Bernoulli mixture hull.
* `Papers.arxiv_2111_01060.indepDelPMF_card_inter_ge_le_exp`,
  `Papers.arxiv_2111_01060.InIndepDelHull.card_inter_ge_le_exp`: Hoeffding concentration bound
  for the number of deletions in any coordinate subset $S$.

## Source correspondence

* Compound binomial notation $B(n, \mathbf{U}[a, b])$ (`prelim.tex:122-124`) ↔
  `compoundBinomMass`, `compoundBinomPMF`, `uniformRateDelPMF`.
* Lemma 2 (`\label{lem:compound-anticoncentration}`, `prelim.tex:127-153`) ↔
  `compoundBinomMass_le`, `compoundBinomPMF_toReal_le`, `uniformRateDelPMF_card_inter_eq_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

private theorem intervalIntegrable_and_integral_finset_sum {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert hi]; exact hfi.add his
    · simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hfi his, hsum]

private theorem intervalIntegrable_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b :=
  (intervalIntegrable_and_integral_finset_sum hf).1

private theorem intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x :=
  (intervalIntegrable_and_integral_finset_sum hf).2

/-! ### Compound binomial distribution $B(n, \mathbf{U}[s, t])$ and anti-concentration -/

/-- Probability mass $\frac{1}{t - s} \int_s^t \binom{n}{k} x^k (1 - x)^{n - k}\,dx$ of outcome $k$
under the compound binomial distribution $B(n, \mathbf{U}[s, t])$. -/
noncomputable def compoundBinomMass (n k : ℕ) (s t : ℝ) : ℝ :=
  (t - s)⁻¹ * ∫ x in s..t, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

theorem compoundBinomMass_def (n k : ℕ) (s t : ℝ) :
    compoundBinomMass n k s t =
      (t - s)⁻¹ * ∫ x in s..t, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  rfl

private noncomputable def binomTailPoly (n k : ℕ) (x : ℝ) : ℝ :=
  ((n + 1 : ℝ))⁻¹ *
    ∑ j ∈ Finset.Icc (k + 1) (n + 1), ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j)

private theorem hasDerivAt_binomTerm (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (N.choose j : ℝ) * y ^ j * (1 - y) ^ (N - j))
      ((N : ℝ) * (((N - 1).choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (N - j) -
        if j < N then ((N - 1).choose j : ℝ) * x ^ j * (1 - x) ^ (N - 1 - j) else 0)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have habs1 : ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) =
      ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m i
  by_cases hlt : i + 1 < m + 1
  · obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := ⟨m - i - 1, by omega⟩
    have hsub1 : m + 1 - (i + 1) = d + 1 := by omega
    have hsub2 : m - (i + 1) = d := by omega
    rw [hsub1, hsub2]
    simp only [hlt, ↓reduceIte]
    have habs2 : ((m + 1 : ℕ) : ℝ) * (m.choose (i + 1) : ℝ) =
        ((m + 1).choose (i + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
      have hch := Nat.choose_mul_succ_eq m (i + 1)
      rw [hsub1] at hch
      have hchR : (m.choose (i + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1).choose (i + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast hch
      linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ ((m + 1).choose (i + 1) : ℝ) * y ^ (i + 1))
        (((m + 1).choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * x ^ i)) x :=
      (hasDerivAt_pow (i + 1) x).const_mul _
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - x) ^ d * (-1)) x :=
      (((hasDerivAt_id x).const_sub (1 : ℝ)).pow (d + 1)).congr_deriv
        (by dsimp only [id]; push_cast; ring)
    refine (hd1.mul hd2).congr_deriv ?_
    calc
      ((m + 1).choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * x ^ i) * (1 - x) ^ (d + 1) +
          ((m + 1).choose (i + 1) : ℝ) * x ^ (i + 1) * (((d + 1 : ℕ) : ℝ) * (1 - x) ^ d * (-1))
        = (((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * x ^ i * (1 - x) ^ (d + 1) -
            (((m + 1).choose (i + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)) * x ^ (i + 1) * (1 - x) ^ d := by
          ring
      _ = ((m + 1 : ℕ) : ℝ) * ((m.choose i : ℝ) * x ^ i * (1 - x) ^ (d + 1) -
            (m.choose (i + 1) : ℝ) * x ^ (i + 1) * (1 - x) ^ d) := by
          rw [← habs1, ← habs2]
          ring
  · have hi_eq : i = m := by omega
    subst hi_eq
    simp only [Nat.sub_self, pow_zero, mul_one, lt_irrefl, ↓reduceIte, sub_zero, Nat.choose_self,
      Nat.cast_one, one_mul]
    exact (hasDerivAt_pow (i + 1) x).congr_deriv (by push_cast; ring)

private theorem hasDerivAt_binomTailPoly {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    HasDerivAt (binomTailPoly n k)
      ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) x := by
  unfold binomTailPoly
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.Icc (k + 1) (n + 1),
        ((n + 1).choose j : ℝ) * y ^ j * (1 - y) ^ (n + 1 - j))
      (∑ j ∈ Finset.Icc (k + 1) (n + 1),
        ((n + 1 : ℕ) : ℝ) * ((n.choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (n + 1 - j) -
          if j < n + 1 then (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) else 0)) x := by
    have hmem_deriv : ∀ j ∈ Finset.Icc (k + 1) (n + 1),
        HasDerivAt (fun y : ℝ ↦ ((n + 1).choose j : ℝ) * y ^ j * (1 - y) ^ (n + 1 - j))
          (((n + 1 : ℕ) : ℝ) * ((n.choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (n + 1 - j) -
            if j < n + 1 then (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) else 0)) x := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      simpa using hasDerivAt_binomTerm (n + 1) j (by omega) hj.2 x
    revert hmem_deriv
    generalize Finset.Icc (k + 1) (n + 1) = s
    intro hmem_deriv
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasDerivAt_const x (0 : ℝ)
    | @insert j s hj ih =>
      have h1 := hmem_deriv j (Finset.mem_insert_self j s)
      have h2 := ih fun i hi ↦ hmem_deriv i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert hj]
      exact h1.add h2
  refine ((hasDerivAt_const x (((n + 1 : ℝ))⁻¹)).mul hsum).congr_deriv ?_
  rw [zero_mul, zero_add]
  let term (i : ℕ) : ℝ :=
    if i ≤ n then (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) else 0
  have htel : (∑ j ∈ Finset.Icc (k + 1) (n + 1),
      ((n + 1 : ℕ) : ℝ) * ((n.choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (n + 1 - j) -
        if j < n + 1 then (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) else 0)) =
      ((n + 1 : ℕ) : ℝ) * term k := by
    rw [← Finset.mul_sum]
    congr 1
    have hrew : (∑ j ∈ Finset.Icc (k + 1) (n + 1),
        ((n.choose (j - 1) : ℝ) * x ^ (j - 1) * (1 - x) ^ (n + 1 - j) -
          if j < n + 1 then (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) else 0)) =
        ∑ i ∈ Finset.range (n + 1 - k), (term (k + i) - term (k + (i + 1))) := by
      refine Finset.sum_bij (fun j _ ↦ j - (k + 1)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨k + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : k + (j - (k + 1)) = j - 1 := by omega
        have hj2 : k + (j - (k + 1) + 1) = j := by omega
        have hsub : n - (j - 1) = n + 1 - j := by omega
        have hle1 : j - 1 ≤ n := by omega
        have hiff : (j ≤ n) ↔ (j < n + 1) := by omega
        dsimp only [term]
        rw [hj1, hj2]
        simp only [hle1, ↓reduceIte, hsub]
        by_cases hjn : j ≤ n
        · have hjlt : j < n + 1 := hiff.mp hjn
          simp [hjn, hjlt]
        · have hjlt : ¬ j < n + 1 := mt hiff.mpr hjn
          simp [hjn, hjlt]
    rw [hrew, Finset.sum_range_sub']
    have hlast : term (k + (n + 1 - k)) = 0 := by
      have heq : k + (n + 1 - k) = n + 1 := by omega
      dsimp only [term]
      rw [heq]
      simp
    rw [Nat.add_zero, hlast, sub_zero]
  rw [htel]
  dsimp only [term]
  simp only [hk, ↓reduceIte]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  field_simp [hpos.ne']

private theorem integral_binomTerm_eq_sub {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    (∫ x in a..b, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) =
      binomTailPoly n k b - binomTailPoly n k a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_binomTailPoly hk x) ?_
  apply Continuous.intervalIntegrable
  fun_prop

private theorem binomTailPoly_nonneg {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomTailPoly n k x := by
  dsimp only [binomTailPoly]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

private theorem binomTailPoly_le_inv {n k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binomTailPoly n k x ≤ ((n + 1 : ℝ))⁻¹ := by
  dsimp only [binomTailPoly]
  have hsub : Finset.Icc (k + 1) (n + 1) ⊆ Finset.range (n + 2) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  have hsum_le : (∑ j ∈ Finset.Icc (k + 1) (n + 1),
      ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j)) ≤
      ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    positivity
  have hbinom : (∑ j ∈ Finset.range (n + 2),
      ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j)) = 1 := by
    have hrng : n + 2 = n + 1 + 1 := rfl
    rw [hrng]
    calc
      (∑ j ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j))
        = ∑ j ∈ Finset.range (n + 1 + 1),
            x ^ j * (1 - x) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (x + (1 - x)) ^ (n + 1) := (add_pow x (1 - x) (n + 1)).symm
      _ = 1 := by simp
  rw [hbinom] at hsum_le
  calc
    ((n + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.Icc (k + 1) (n + 1),
        ((n + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n + 1 - j)
      ≤ ((n + 1 : ℝ))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((n + 1 : ℝ))⁻¹ := mul_one _

/-- Compound binomial anti-concentration: for `0 ≤ s < t ≤ 1` and `k ≤ n`,
`compoundBinomMass n k s t ≤ 1 / ((t - s) * (n + 1))`. -/
theorem compoundBinomMass_le {n k : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hk : k ≤ n) :
    compoundBinomMass n k s t ≤ 1 / ((t - s) * (n + 1)) := by
  rw [compoundBinomMass, integral_binomTerm_eq_sub hk s t]
  have hts : 0 < t - s := sub_pos.mpr hst
  have hs1 : s ≤ 1 := hst.le.trans ht
  have ht0 : 0 ≤ t := hs.trans hst.le
  have hdiff : binomTailPoly n k t - binomTailPoly n k s ≤ ((n + 1 : ℝ))⁻¹ :=
    (sub_le_self _ (binomTailPoly_nonneg hs hs1)).trans (binomTailPoly_le_inv ht0 ht)
  calc
    (t - s)⁻¹ * (binomTailPoly n k t - binomTailPoly n k s)
      ≤ (t - s)⁻¹ * ((n + 1 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hts.le)
    _ = 1 / ((t - s) * (n + 1)) := by rw [← mul_inv, one_div]

theorem compoundBinomMass_nonneg (n k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    0 ≤ compoundBinomMass n k s t := by
  rw [compoundBinomMass]
  refine mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hst).le) ?_
  refine intervalIntegral.integral_nonneg hst.le fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hs.trans hx.1
  have hx1 : x ≤ 1 := hx.2.trans ht
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

theorem sum_compoundBinomMass (n : ℕ) {s t : ℝ} (hst : s < t) :
    (∑ k : Fin (n + 1), compoundBinomMass n k.1 s t) = 1 := by
  have hts : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  simp only [compoundBinomMass, ← Finset.mul_sum]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntervalIntegrable (fun x : ℝ ↦ (n.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (n - k.1))
        MeasureTheory.volume s t := fun _ _ ↦ by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral_finset_sum hint]
  have hfun : (fun x : ℝ ↦ ∑ k : Fin (n + 1),
      (n.choose k.1 : ℝ) * x ^ k.1 * (1 - x) ^ (n - k.1)) = fun _ ↦ (1 : ℝ) := by
    ext x
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) (n + 1)]
    calc
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
        = ∑ k ∈ Finset.range (n + 1), x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (x + (1 - x)) ^ n := (add_pow x (1 - x) n).symm
      _ = 1 := by simp
  rw [hfun, intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hts]

/-- Probability mass function of the compound binomial distribution $B(n, \mathbf{U}[s, t])$ on
`Fin (n + 1)`. -/
noncomputable def compoundBinomPMF (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun k : Fin (n + 1) ↦ ENNReal.ofReal (compoundBinomMass n k.1 s t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ compoundBinomMass_nonneg n k.1 hs hst ht,
      sum_compoundBinomMass n hst, ENNReal.ofReal_one])

@[simp]
theorem compoundBinomPMF_toReal (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (k : Fin (n + 1)) :
    (compoundBinomPMF n hs hst ht k).toReal = compoundBinomMass n k.1 s t := by
  simp [compoundBinomPMF, ENNReal.toReal_ofReal (compoundBinomMass_nonneg n k.1 hs hst ht)]

/-- Anti-concentration of `compoundBinomPMF`: every outcome `k : Fin (n + 1)` has probability at
most `1 / ((t - s) * (n + 1))`. -/
theorem compoundBinomPMF_toReal_le (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (k : Fin (n + 1)) :
    (compoundBinomPMF n hs hst ht k).toReal ≤ 1 / ((t - s) * (n + 1)) := by
  rw [compoundBinomPMF_toReal]
  exact compoundBinomMass_le hs hst ht (Nat.lt_succ_iff.mp k.2)

/-! ### Independent coordinate deletions, Hoeffding bound, and uniform-rate block mixtures -/

/-- Probability weight $\prod_{j < N} p_j^{[j \in D]} (1 - p_j)^{[j \notin D]}$ of a deletion set
`D ⊆ Fin N` under independent coordinate deletion probabilities `p : Fin N → ℝ`. -/
def indepDelWeight {N : ℕ} (p : Fin N → ℝ) (D : Finset (Fin N)) : ℝ :=
  ∏ j : Fin N, if j ∈ D then p j else 1 - p j

theorem indepDelWeight_nonneg {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (D : Finset (Fin N)) :
    0 ≤ indepDelWeight p D := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hp0 j
  · linarith [hp1 j]

private def boolVecEquivFinsetFin (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun v := Finset.univ.filter fun j ↦ v j = true
  invFun D j := decide (j ∈ D)
  left_inv v := by ext j; simp
  right_inv D := by ext j; simp

/-- Product-sum factorization over `Finset (Fin N)` weighted by `indepDelWeight p`. -/
theorem sum_indepDelWeight_mul_prod {N : ℕ} (p : Fin N → ℝ) (w : Fin N → Bool → ℝ) :
    (∑ D : Finset (Fin N), indepDelWeight p D * ∏ j : Fin N, w j (decide (j ∈ D))) =
      ∏ j : Fin N, ((1 - p j) * w j false + p j * w j true) := by
  rw [← Equiv.sum_comp (boolVecEquivFinsetFin N)]
  have hterm : ∀ v : Fin N → Bool,
      indepDelWeight p (boolVecEquivFinsetFin N v) *
        (∏ j : Fin N, w j (decide (j ∈ boolVecEquivFinsetFin N v))) =
        ∏ j : Fin N, ((if v j then p j else 1 - p j) * w j (v j)) := by
    intro v
    rw [indepDelWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [boolVecEquivFinsetFin]
  simp_rw [hterm]
  rw [(Fintype.prod_sum (fun j (b : Bool) ↦ (if b then p j else 1 - p j) * w j b)).symm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp
  ring

theorem sum_indepDelWeight {N : ℕ} (p : Fin N → ℝ) :
    (∑ D : Finset (Fin N), indepDelWeight p D) = 1 := by
  have h := sum_indepDelWeight_mul_prod p (fun _ _ ↦ (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, sub_add_cancel] at h
  exact h

/-- `PMF` on `Finset (Fin N)` deleting each coordinate `j` independently with probability `p j`. -/
noncomputable def indepDelPMF {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    PMF (Finset (Fin N)) :=
  PMF.ofFintype (fun D ↦ ENNReal.ofReal (indepDelWeight p D)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun D _ ↦ indepDelWeight_nonneg hp0 hp1 D,
      sum_indepDelWeight, ENNReal.ofReal_one])

@[simp]
theorem indepDelPMF_toReal {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (D : Finset (Fin N)) :
    (indepDelPMF p hp0 hp1 D).toReal = indepDelWeight p D := by
  simp [indepDelPMF, ENNReal.toReal_ofReal (indepDelWeight_nonneg hp0 hp1 D)]

/-- Factorization of `indepDelPMF` across a coordinate subset `S` and its complement `Sᶜ`. -/
theorem expect_indepDelPMF_inter_compl_mul {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (S : Finset (Fin N))
    (g₁ g₂ : Finset (Fin N) → ℝ) :
    (∑ D : Finset (Fin N),
      (indepDelPMF p hp0 hp1 D).toReal * (g₁ (D ∩ S) * g₂ (D ∩ Sᶜ))) =
      (∑ D : Finset (Fin N), (indepDelPMF p hp0 hp1 D).toReal * g₁ (D ∩ S)) *
        (∑ D : Finset (Fin N), (indepDelPMF p hp0 hp1 D).toReal * g₂ (D ∩ Sᶜ)) := by
  simp only [indepDelPMF_toReal]
  let e : Finset (Fin N) ≃ {A : Finset (Fin N) // A ⊆ S} × {B : Finset (Fin N) // B ⊆ Sᶜ} :=
    { toFun := fun D ↦ (⟨D ∩ S, Finset.inter_subset_right⟩, ⟨D ∩ Sᶜ, Finset.inter_subset_right⟩)
      invFun := fun P ↦ P.1.1 ∪ P.2.1
      left_inv := fun D ↦ by
        ext j
        by_cases hj : j ∈ S <;> simp
      right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          ext j
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hjAB, hjS⟩
            rcases hjAB with hjA | hjB
            · exact hjA
            · exact False.elim ((Finset.mem_compl.mp (hB hjB)) hjS)
          · intro hjA
            exact ⟨Or.inl hjA, hA hjA⟩
        · apply Subtype.ext
          ext j
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro ⟨hjAB, hjS⟩
            rcases hjAB with hjA | hjB
            · exact False.elim (hjS (hA hjA))
            · exact hjB
          · intro hjB
            exact ⟨Or.inr hjB, Finset.mem_compl.mp (hB hjB)⟩ }
  let wS (A : {A : Finset (Fin N) // A ⊆ S}) : ℝ :=
    ∏ j ∈ S, if j ∈ A.1 then p j else 1 - p j
  let wSc (B : {B : Finset (Fin N) // B ⊆ Sᶜ}) : ℝ :=
    ∏ j ∈ Sᶜ, if j ∈ B.1 then p j else 1 - p j
  have hfact : ∀ D : Finset (Fin N), indepDelWeight p D = wS (e D).1 * wSc (e D).2 := by
    intro D
    rw [indepDelWeight, ← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [e, hj]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [e, hj]
  have hsum_wS : (∑ A : {A : Finset (Fin N) // A ⊆ S}, wS A) = 1 := by
    let eS : (S → Bool) ≃ {A : Finset (Fin N) // A ⊆ S} :=
      { toFun := fun v ↦ ⟨(S.attach.filter fun j ↦ v j = true).map
          ⟨Subtype.val, Subtype.val_injective⟩, by
          intro x hx
          rw [Finset.mem_map] at hx
          rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
          exact hy⟩
        invFun := fun A j ↦ decide (j.1 ∈ A.1)
        left_inv := fun v ↦ by ext ⟨j, hj⟩; cases h : v ⟨j, hj⟩ <;> simp [h, hj]
        right_inv := fun ⟨A, hA⟩ ↦ by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk, decide_eq_true_eq]
          exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hA hx⟩, hx, rfl⟩⟩ }
    rw [← Equiv.sum_comp eS]
    have h1 : ∀ v : S → Bool, wS (eS v) =
        ∏ j : S, (if v j then p j.1 else 1 - p j.1) := by
      intro v
      dsimp only [wS]
      rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [eS, hj]
    simp_rw [h1]
    rw [(Fintype.prod_sum (fun (j : S) (b : Bool) ↦ if b then p j.1 else 1 - p j.1)).symm]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  have hsum_wSc : (∑ B : {B : Finset (Fin N) // B ⊆ Sᶜ}, wSc B) = 1 := by
    let eSc : ((Sᶜ : Finset (Fin N)) → Bool) ≃ {B : Finset (Fin N) // B ⊆ Sᶜ} :=
      { toFun := fun v ↦ ⟨(Sᶜ.attach.filter fun j ↦ v j = true).map
          ⟨Subtype.val, Subtype.val_injective⟩, by
          intro x hx
          rw [Finset.mem_map] at hx
          rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
          exact hy⟩
        invFun := fun B j ↦ decide (j.1 ∈ B.1)
        left_inv := fun v ↦ by
          ext ⟨j, hj⟩; cases h : v ⟨j, hj⟩ <;> simp [h, Finset.mem_compl.mp hj]
        right_inv := fun ⟨B, hB⟩ ↦ by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk, decide_eq_true_eq]
          exact ⟨fun ⟨⟨y, _⟩, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, hB hx⟩, hx, rfl⟩⟩ }
    rw [← Equiv.sum_comp eSc]
    have h1 : ∀ v : (Sᶜ : Finset (Fin N)) → Bool, wSc (eSc v) =
        ∏ j : (Sᶜ : Finset (Fin N)), (if v j then p j.1 else 1 - p j.1) := by
      intro v
      dsimp only [wSc]
      rw [← Finset.prod_attach Sᶜ]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
      simp [eSc, Finset.mem_compl.mp hj]
    simp_rw [h1]
    rw [(Fintype.prod_sum
      (fun (j : (Sᶜ : Finset (Fin N))) (b : Bool) ↦ if b then p j.1 else 1 - p j.1)).symm]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    simp
  have hLHS : (∑ D : Finset (Fin N), indepDelWeight p D * (g₁ (D ∩ S) * g₂ (D ∩ Sᶜ))) =
      (∑ A : {A : Finset (Fin N) // A ⊆ S}, wS A * g₁ A.1) *
        (∑ B : {B : Finset (Fin N) // B ⊆ Sᶜ}, wSc B * g₂ B.1) := by
    rw [← e.symm.sum_comp]
    have h2 : ∀ P : {A : Finset (Fin N) // A ⊆ S} × {B : Finset (Fin N) // B ⊆ Sᶜ},
        indepDelWeight p (e.symm P) * (g₁ ((e.symm P) ∩ S) * g₂ ((e.symm P) ∩ Sᶜ)) =
          (wS P.1 * g₁ P.1.1) * (wSc P.2 * g₂ P.2.1) := by
      intro P
      have heP : e (e.symm P) = P := e.apply_symm_apply P
      have hA : (e.symm P) ∩ S = P.1.1 := congrArg (fun Q ↦ Q.1.1) heP
      have hB : (e.symm P) ∩ Sᶜ = P.2.1 := congrArg (fun Q ↦ Q.2.1) heP
      rw [hfact (e.symm P), heP, hA, hB]
      ring
    simp_rw [h2]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
  have hR1 : (∑ D : Finset (Fin N), indepDelWeight p D * g₁ (D ∩ S)) =
      ∑ A : {A : Finset (Fin N) // A ⊆ S}, wS A * g₁ A.1 := by
    rw [← e.symm.sum_comp]
    have h2 : ∀ P : {A : Finset (Fin N) // A ⊆ S} × {B : Finset (Fin N) // B ⊆ Sᶜ},
        indepDelWeight p (e.symm P) * g₁ ((e.symm P) ∩ S) =
          (wS P.1 * g₁ P.1.1) * wSc P.2 := by
      intro P
      have heP : e (e.symm P) = P := e.apply_symm_apply P
      have hA : (e.symm P) ∩ S = P.1.1 := congrArg (fun Q ↦ Q.1.1) heP
      rw [hfact (e.symm P), heP, hA]
      ring
    simp_rw [h2]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hsum_wSc, mul_one]
  have hR2 : (∑ D : Finset (Fin N), indepDelWeight p D * g₂ (D ∩ Sᶜ)) =
      ∑ B : {B : Finset (Fin N) // B ⊆ Sᶜ}, wSc B * g₂ B.1 := by
    rw [← e.symm.sum_comp]
    have h2 : ∀ P : {A : Finset (Fin N) // A ⊆ S} × {B : Finset (Fin N) // B ⊆ Sᶜ},
        indepDelWeight p (e.symm P) * g₂ ((e.symm P) ∩ Sᶜ) =
          wS P.1 * (wSc P.2 * g₂ P.2.1) := by
      intro P
      have heP : e (e.symm P) = P := e.apply_symm_apply P
      have hB : (e.symm P) ∩ Sᶜ = P.2.1 := congrArg (fun Q ↦ Q.2.1) heP
      rw [hfact (e.symm P), heP, hB]
      ring
    simp_rw [h2]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hsum_wS, one_mul]
  rw [hLHS, hR1, hR2]

private theorem bernoulli_mgf_le_exp_sq_div_eight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p)) ≤ Real.exp (lam ^ 2 / 8) := by
  have hden : ∀ t : ℝ, 0 < (1 - p) + p * Real.exp t := fun t ↦ by
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp
    · have hexp : 0 < p * Real.exp t := mul_pos hp_pos (Real.exp_pos t)
      linarith
  let φ (t : ℝ) : ℝ := p * t + t ^ 2 / 8 - Real.log ((1 - p) + p * Real.exp t)
  let ψ (t : ℝ) : ℝ := p + t / 4 - p * Real.exp t / ((1 - p) + p * Real.exp t)
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ p * s + s ^ 2 / 8) (p + t / 4) t := by
      have hp_lin : HasDerivAt (fun s ↦ p * s) (p * 1) t := (hasDerivAt_id t).const_mul p
      have hsq : HasDerivAt (fun s ↦ s ^ 2 / 8) ((2 : ℝ) * t ^ 1 / 8) t :=
        (hasDerivAt_pow 2 t).div_const 8
      exact (hp_lin.add hsq).congr_deriv (by ring)
    have hd_in : HasDerivAt (fun s ↦ (1 - p) + p * Real.exp s) (p * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have hd_log : HasDerivAt (fun s ↦ Real.log ((1 - p) + p * Real.exp s))
        (p * Real.exp t / ((1 - p) + p * Real.exp t)) t :=
      hd_in.log (hden t).ne'
    exact hd1.sub hd_log
  have hderiv_ψ : ∀ t : ℝ,
      let θ := p * Real.exp t / ((1 - p) + p * Real.exp t)
      HasDerivAt ψ ((θ - 1 / 2) ^ 2) t := fun t ↦ by
    dsimp only
    let g (s : ℝ) : ℝ := (1 - p) + p * Real.exp s
    have hg : HasDerivAt g (p * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have hf : HasDerivAt (fun s ↦ p * Real.exp s) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hquot : HasDerivAt (fun s ↦ p * Real.exp s / g s)
        ((p * Real.exp t * g t - p * Real.exp t * (p * Real.exp t)) / (g t) ^ 2) t :=
      hf.div hg (hden t).ne'
    have hlin : HasDerivAt (fun s ↦ p + s / 4) (1 / 4) t :=
      (((hasDerivAt_id t).div_const 4).const_add p).congr_deriv (by norm_num)
    refine (hlin.sub hquot).congr_deriv ?_
    have hgt : g t ≠ 0 := (hden t).ne'
    dsimp only [g] at hgt ⊢
    field_simp [hgt]
    ring
  have hψ_mono : Monotone ψ := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv_ψ t).differentiableAt) fun t ↦ ?_
    rw [(hderiv_ψ t).deriv]
    exact sq_nonneg _
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [Real.exp_zero]
    ring_nf
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv_φ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv_φ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv_φ t).deriv, ← hψ0]
    exact hψ_mono ht.le
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [Real.exp_zero, mul_one, sub_add_cancel, Real.log_one]
    ring
  have hφ_nonneg : 0 ≤ φ lam := by
    rw [← hφ0]
    exact hφ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hlam hlam
  have hlog_le : Real.log ((1 - p) + p * Real.exp lam) ≤ p * lam + lam ^ 2 / 8 := by
    dsimp only [φ] at hφ_nonneg
    linarith
  have hexp_le : (1 - p) + p * Real.exp lam ≤ Real.exp (p * lam + lam ^ 2 / 8) := by
    rw [← Real.exp_log (hden lam)]
    exact Real.exp_le_exp.mpr hlog_le
  calc
    (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p))
      = Real.exp (-lam * p) * ((1 - p) + p * Real.exp lam) := by
        have h1 : Real.exp (-lam * p) * Real.exp lam = Real.exp (lam * (1 - p)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (1 - p) * Real.exp (-lam * p) + p * Real.exp (lam * (1 - p))
            = (1 - p) * Real.exp (-lam * p) + p * (Real.exp (-lam * p) * Real.exp lam) := by
              rw [h1]
          _ = Real.exp (-lam * p) * ((1 - p) + p * Real.exp lam) := by ring
    _ ≤ Real.exp (-lam * p) * Real.exp (p * lam + lam ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Hoeffding's Inequality** for independent heterogeneous coordinate deletions: if each
coordinate `j ∈ S` (`S.Nonempty`) is deleted independently with probability `p j ≤ q`, then for
every `t ≥ 0`,
`Pr[|D ∩ S| ≥ q |S| + t] ≤ exp(- 2 t² / |S|)`. -/
theorem indepDelPMF_card_inter_ge_le_exp {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {S : Finset (Fin N)} (hS : S.Nonempty)
    {q t : ℝ} (hq : ∀ j ∈ S, p j ≤ q) (ht : 0 ≤ t) :
    (∑ D : Finset (Fin N),
      if q * (S.card : ℝ) + t ≤ ((D ∩ S).card : ℝ) then (indepDelPMF p hp0 hp1 D).toReal else 0) ≤
      Real.exp (-2 * t ^ 2 / (S.card : ℝ)) := by
  simp only [indepDelPMF_toReal]
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let lam : ℝ := 4 * t / (S.card : ℝ)
  have hlam : 0 ≤ lam := by positivity
  let w (j : Fin N) (b : Bool) : ℝ :=
    if j ∈ S then
      if b then Real.exp (lam * (1 - p j)) else Real.exp (-lam * p j)
    else 1
  have hsum_p : (∑ j ∈ S, p j) ≤ q * (S.card : ℝ) := by
    calc
      (∑ j ∈ S, p j) ≤ ∑ _j ∈ S, q := Finset.sum_le_sum hq
      _ = q * (S.card : ℝ) := by simp [mul_comm]
  have hprod_eq : ∀ D : Finset (Fin N),
      (∏ j : Fin N, w j (decide (j ∈ D))) =
        Real.exp (lam * (((D ∩ S).card : ℝ) - ∑ j ∈ S, p j)) := by
    intro D
    rw [← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
    have hcompl : (∏ j ∈ Sᶜ, w j (decide (j ∈ D))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjS : j ∉ S := Finset.mem_compl.mp hj
      simp [w, hjS]
    rw [hcompl, mul_one]
    have hSprod : (∏ j ∈ S, w j (decide (j ∈ D))) =
        ∏ j ∈ S, Real.exp (lam * ((if j ∈ D then (1 : ℝ) else 0) - p j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      by_cases hjD : j ∈ D <;> simp [w, hj, hjD, mul_sub, mul_one]
    rw [hSprod, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hcard : (∑ j ∈ S, if j ∈ D then (1 : ℝ) else 0) = ((D ∩ S).card : ℝ) := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      push_cast
      rfl
    rw [hcard]
  have hpoint : ∀ D : Finset (Fin N),
      (if q * (S.card : ℝ) + t ≤ ((D ∩ S).card : ℝ) then indepDelWeight p D else 0) ≤
        Real.exp (-lam * t) * (indepDelWeight p D * ∏ j : Fin N, w j (decide (j ∈ D))) := by
    intro D
    have hw_pos : 0 ≤ indepDelWeight p D := indepDelWeight_nonneg hp0 hp1 D
    split_ifs with hge
    · rw [hprod_eq D, mul_left_comm, ← Real.exp_add]
      have hexp_ge : (1 : ℝ) ≤ Real.exp (-lam * t + lam * (((D ∩ S).card : ℝ) - ∑ j ∈ S, p j)) := by
        rw [Real.one_le_exp_iff]
        have hdiff : t ≤ ((D ∩ S).card : ℝ) - ∑ j ∈ S, p j := by linarith
        nlinarith
      exact le_mul_of_one_le_right hw_pos hexp_ge
    · refine mul_nonneg (Real.exp_pos _).le (mul_nonneg hw_pos ?_)
      rw [hprod_eq D]
      exact (Real.exp_pos _).le
  calc
    (∑ D : Finset (Fin N),
        if q * (S.card : ℝ) + t ≤ ((D ∩ S).card : ℝ) then indepDelWeight p D else 0)
      ≤ ∑ D : Finset (Fin N),
          Real.exp (-lam * t) * (indepDelWeight p D * ∏ j : Fin N, w j (decide (j ∈ D))) :=
        Finset.sum_le_sum fun D _ ↦ hpoint D
    _ = Real.exp (-lam * t) *
          ∏ j : Fin N, ((1 - p j) * w j false + p j * w j true) := by
        rw [← Finset.mul_sum, sum_indepDelWeight_mul_prod]
    _ ≤ Real.exp (-lam * t) * Real.exp ((S.card : ℝ) * (lam ^ 2 / 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
        have hc1 : (∏ j ∈ Sᶜ, ((1 - p j) * w j false + p j * w j true)) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hjS : j ∉ S := Finset.mem_compl.mp hj
          simp [w, hjS]
        rw [hc1, mul_one]
        have hprod_le : ∀ (T : Finset (Fin N)),
            (∀ j ∈ T, 0 ≤ (1 - p j) * w j false + p j * w j true) →
            (∀ j ∈ T, (1 - p j) * w j false + p j * w j true ≤ Real.exp (lam ^ 2 / 8)) →
            (∏ j ∈ T, ((1 - p j) * w j false + p j * w j true)) ≤
              ∏ _j ∈ T, Real.exp (lam ^ 2 / 8) := by
          intro T h0 hle
          classical
          induction T using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            refine mul_le_mul (hle j (Finset.mem_insert_self j s))
              (ih (fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk))
                (fun k hk ↦ hle k (Finset.mem_insert_of_mem hk)))
              (Finset.prod_nonneg fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk))
              (Real.exp_pos _).le
        calc
          (∏ j ∈ S, ((1 - p j) * w j false + p j * w j true))
            ≤ ∏ _j ∈ S, Real.exp (lam ^ 2 / 8) := by
              refine hprod_le S (fun j hj ↦ ?_) (fun j hj ↦ ?_)
              · simp only [w, hj, ↓reduceIte, Bool.false_eq_true]
                have h1 : 0 ≤ 1 - p j := sub_nonneg.mpr (hp1 j)
                have h2 : 0 ≤ p j := hp0 j
                positivity
              · simp only [w, hj, ↓reduceIte, Bool.false_eq_true]
                exact bernoulli_mgf_le_exp_sq_div_eight (hp0 j) (hp1 j) hlam
          _ = Real.exp ((S.card : ℝ) * (lam ^ 2 / 8)) := by
              rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ = Real.exp (-2 * t ^ 2 / (S.card : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [lam]
        field_simp [hScard.ne']
        ring

/-- Union of two independent random deletion sets `D₁ ~ μ₁` and `D₂ ~ μ₂`. -/
noncomputable def pmfUnion {N : ℕ} (μ₁ μ₂ : PMF (Finset (Fin N))) : PMF (Finset (Fin N)) :=
  μ₁.bind fun D₁ ↦ μ₂.map fun D₂ ↦ D₁ ∪ D₂

theorem expect_pmfUnion {N : ℕ} (μ₁ μ₂ : PMF (Finset (Fin N))) (f : Finset (Fin N) → ℝ) :
    (∑ D : Finset (Fin N), (pmfUnion μ₁ μ₂ D).toReal * f D) =
      ∑ D₁ : Finset (Fin N), (μ₁ D₁).toReal *
        ∑ D₂ : Finset (Fin N), (μ₂ D₂).toReal * f (D₁ ∪ D₂) := by
  have hbind : ∀ D : Finset (Fin N),
      (pmfUnion μ₁ μ₂ D).toReal =
        ∑ D₁ : Finset (Fin N), (μ₁ D₁).toReal *
          ∑ D₂ : Finset (Fin N), if D₁ ∪ D₂ = D then (μ₂ D₂).toReal else 0 := by
    intro D
    dsimp only [pmfUnion]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun D₁ _ ↦
      ENNReal.mul_ne_top (μ₁.apply_ne_top D₁) ((μ₂.map _).apply_ne_top D))]
    refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun D₂ _ ↦ by split_ifs <;> simp [μ₂.apply_ne_top])]
    congr 1
    refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
    by_cases h : D₁ ∪ D₂ = D
    · simp [h]
    · have h' : D ≠ D₁ ∪ D₂ := Ne.symm h
      simp [h, h']
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
  have hpull : (∑ x : Finset (Fin N), (μ₁ D₁).toReal *
      (∑ D₂ : Finset (Fin N), if D₁ ∪ D₂ = x then (μ₂ D₂).toReal else 0) * f x) =
      (μ₁ D₁).toReal * ∑ x : Finset (Fin N),
        (∑ D₂ : Finset (Fin N), if D₁ ∪ D₂ = x then (μ₂ D₂).toReal else 0) * f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
  simp

theorem pmfUnion_comm {N : ℕ} (μ₁ μ₂ : PMF (Finset (Fin N))) :
    pmfUnion μ₁ μ₂ = pmfUnion μ₂ μ₁ := by
  ext D
  rw [← ENNReal.toReal_eq_toReal_iff' ((pmfUnion μ₁ μ₂).apply_ne_top D)
    ((pmfUnion μ₂ μ₁).apply_ne_top D)]
  have h1 := expect_pmfUnion μ₁ μ₂ (fun S ↦ if S = D then 1 else 0)
  have h2 := expect_pmfUnion μ₂ μ₁ (fun S ↦ if S = D then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
  rw [h1, h2]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D₂ _ ↦ Finset.sum_congr rfl fun D₁ _ ↦ ?_
  rw [Finset.union_comm]
  split_ifs <;> ring

theorem pmfUnion_indepDelPMF {N : ℕ} (p₁ p₂ : Fin N → ℝ)
    (hp₁0 : ∀ j, 0 ≤ p₁ j) (hp₁1 : ∀ j, p₁ j ≤ 1)
    (hp₂0 : ∀ j, 0 ≤ p₂ j) (hp₂1 : ∀ j, p₂ j ≤ 1) :
    pmfUnion (indepDelPMF p₁ hp₁0 hp₁1) (indepDelPMF p₂ hp₂0 hp₂1) =
      indepDelPMF (fun j ↦ 1 - (1 - p₁ j) * (1 - p₂ j))
        (fun j ↦ by nlinarith [hp₁0 j, hp₁1 j, hp₂0 j, hp₂1 j])
        (fun j ↦ by nlinarith [hp₁0 j, hp₁1 j, hp₂0 j, hp₂1 j]) := by
  ext D
  rw [← ENNReal.toReal_eq_toReal_iff' ((pmfUnion _ _).apply_ne_top D)
    ((indepDelPMF _ _ _).apply_ne_top D)]
  let f (S : Finset (Fin N)) : ℝ :=
    ∏ j : Fin N, if j ∈ D then (if j ∈ S then 1 else 0) else (if j ∈ S then 0 else 1)
  have hf_eq : ∀ S : Finset (Fin N), f S = if S = D then 1 else 0 := by
    intro S
    by_cases hSD : S = D
    · subst hSD
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj : j ∈ S <;> simp [hj]
    · simp only [hSD, ↓reduceIte]
      have hex : ∃ j, (j ∈ S ∧ j ∉ D) ∨ (j ∉ S ∧ j ∈ D) := by
        by_contra hall
        apply hSD
        ext j
        constructor
        · intro hjS
          by_contra hjD
          exact hall ⟨j, Or.inl ⟨hjS, hjD⟩⟩
        · intro hjD
          by_contra hjS
          exact hall ⟨j, Or.inr ⟨hjS, hjD⟩⟩
      rcases hex with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hL := expect_pmfUnion (indepDelPMF p₁ hp₁0 hp₁1) (indepDelPMF p₂ hp₂0 hp₂1) f
  have hLHS_id : (∑ S : Finset (Fin N),
      (pmfUnion (indepDelPMF p₁ hp₁0 hp₁1) (indepDelPMF p₂ hp₂0 hp₂1) S).toReal * f S) =
      (pmfUnion (indepDelPMF p₁ hp₁0 hp₁1) (indepDelPMF p₂ hp₂0 hp₂1) D).toReal := by
    simp_rw [hf_eq]
    simp
  rw [hLHS_id] at hL
  rw [hL, indepDelPMF_toReal]
  simp only [indepDelPMF_toReal]
  have hinner : ∀ D₁ : Finset (Fin N),
      (∑ D₂ : Finset (Fin N), indepDelWeight p₂ D₂ * f (D₁ ∪ D₂)) =
        ∏ j : Fin N, if j ∈ D then (if j ∈ D₁ then 1 else p₂ j)
          else (if j ∈ D₁ then 0 else 1 - p₂ j) := by
    intro D₁
    let w₂ (j : Fin N) (b : Bool) : ℝ :=
      if j ∈ D then (if j ∈ D₁ ∨ b = true then 1 else 0)
      else (if j ∈ D₁ ∨ b = true then 0 else 1)
    have hfw₂ : ∀ D₂ : Finset (Fin N), f (D₁ ∪ D₂) = ∏ j : Fin N, w₂ j (decide (j ∈ D₂)) := by
      intro D₂
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [w₂]
    simp_rw [hfw₂]
    rw [sum_indepDelWeight_mul_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hjD : j ∈ D <;> by_cases hj1 : j ∈ D₁ <;> simp [w₂, hjD, hj1]
  simp_rw [hinner]
  let w₁ (j : Fin N) (b : Bool) : ℝ :=
    if j ∈ D then (if b = true then 1 else p₂ j) else (if b = true then 0 else 1 - p₂ j)
  have hw₁_eq : ∀ D₁ : Finset (Fin N),
      (∏ j : Fin N, if j ∈ D then (if j ∈ D₁ then 1 else p₂ j)
        else (if j ∈ D₁ then 0 else 1 - p₂ j)) =
      ∏ j : Fin N, w₁ j (decide (j ∈ D₁)) := by
    intro D₁
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj1 : j ∈ D₁ <;> simp [w₁, hj1]
  simp_rw [hw₁_eq]
  rw [sum_indepDelWeight_mul_prod, indepDelWeight]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hjD : j ∈ D
  · simp [w₁, hjD]; ring
  · simp [w₁, hjD]

private theorem indepDelWeight_block_eq {N : ℕ} (B D : Finset (Fin N)) (q : ℝ) :
    indepDelWeight (fun j ↦ if j ∈ B then q else 0) D =
      if D ⊆ B then q ^ D.card * (1 - q) ^ (B.card - D.card) else 0 := by
  rw [indepDelWeight, ← Finset.union_compl B, Finset.prod_union disjoint_compl_right]
  by_cases hDB : D ⊆ B
  · simp only [hDB, ↓reduceIte]
    have hc : (∏ j ∈ Bᶜ, if j ∈ D then (if j ∈ B then q else 0)
        else 1 - (if j ∈ B then q else 0)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjB : j ∉ B := Finset.mem_compl.mp hj
      have hjD : j ∉ D := fun h ↦ hjB (hDB h)
      simp [hjB, hjD]
    rw [hc, mul_one]
    nth_rw 1 [(Finset.union_sdiff_of_subset hDB).symm]
    rw [Finset.prod_union disjoint_sdiff_self_right]
    congr 1
    · calc
        (∏ j ∈ D, if j ∈ D then (if j ∈ B then q else 0)
            else 1 - (if j ∈ B then q else 0))
          = ∏ _j ∈ D, q := Finset.prod_congr rfl fun j hj ↦ by simp [hj, hDB hj]
        _ = q ^ D.card := Finset.prod_const q
    · calc
        (∏ j ∈ B \ D, if j ∈ D then (if j ∈ B then q else 0)
            else 1 - (if j ∈ B then q else 0))
          = ∏ _j ∈ B \ D, (1 - q) := Finset.prod_congr rfl fun j hj ↦ by
              rw [Finset.mem_sdiff] at hj
              simp [hj.1, hj.2]
        _ = (1 - q) ^ (B.card - D.card) := by
              rw [Finset.prod_const, Finset.card_sdiff_of_subset hDB]
  · simp only [hDB, ↓reduceIte]
    have hex : ∃ j ∈ D, j ∉ B := by
      by_contra hall
      exact hDB fun j hj ↦ Classical.not_not.mp (fun hnot ↦ hall ⟨j, hj, hnot⟩)
    rcases hex with ⟨j₀, hj₀D, hj₀B⟩
    have hc0 : (∏ j ∈ Bᶜ, if j ∈ D then (if j ∈ B then q else 0)
        else 1 - (if j ∈ B then q else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hj₀B) ?_
      simp [hj₀D, hj₀B]
    rw [hc0, mul_zero]

private theorem continuous_indepDelWeight_block {N : ℕ} (B D : Finset (Fin N)) :
    Continuous (fun q : ℝ ↦ indepDelWeight (fun j ↦ if j ∈ B then q else 0) D) := by
  simp_rw [indepDelWeight_block_eq B D]
  by_cases hDB : D ⊆ B <;> simp only [hDB, ↓reduceIte] <;> fun_prop

/-- Weight of a deletion subset `D ⊆ Fin N` under a uniform deletion rate `q ~ U[a, b]` applied
independently to coordinates in block `B` (and rate `0` outside `B`). -/
noncomputable def uniformRateDelWeight {N : ℕ} (B : Finset (Fin N)) (a b : ℝ)
    (D : Finset (Fin N)) : ℝ :=
  if D ⊆ B then
    if a = b then a ^ D.card * (1 - a) ^ (B.card - D.card)
    else (b - a)⁻¹ * ∫ q in a..b, q ^ D.card * (1 - q) ^ (B.card - D.card)
  else 0

theorem uniformRateDelWeight_eq_integral {N : ℕ} (B : Finset (Fin N)) {a b : ℝ} (hab : a < b)
    (D : Finset (Fin N)) :
    uniformRateDelWeight B a b D =
      (b - a)⁻¹ * ∫ q in a..b, indepDelWeight (fun j ↦ if j ∈ B then q else 0) D := by
  dsimp only [uniformRateDelWeight]
  simp only [hab.ne, ↓reduceIte]
  simp_rw [indepDelWeight_block_eq B D]
  by_cases hDB : D ⊆ B <;> simp [hDB]

theorem uniformRateDelWeight_nonneg {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (D : Finset (Fin N)) :
    0 ≤ uniformRateDelWeight B a b D := by
  rcases hab.eq_or_lt with rfl | hlt
  · dsimp only [uniformRateDelWeight]
    simp only [↓reduceIte]
    split_ifs
    · have h1 : 0 ≤ 1 - a := sub_nonneg.mpr hb
      positivity
    · exact le_rfl
  · rw [uniformRateDelWeight_eq_integral B hlt D]
    refine mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlt).le) ?_
    refine intervalIntegral.integral_nonneg hlt.le fun q hq ↦ ?_
    exact indepDelWeight_nonneg
      (fun j ↦ by split_ifs <;> linarith [hq.1])
      (fun j ↦ by split_ifs <;> linarith [hq.2]) D

theorem expect_uniformRateDelWeight_eq_integral {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (hab : a < b) (f : Finset (Fin N) → ℝ) :
    (∑ D : Finset (Fin N), uniformRateDelWeight B a b D * f D) =
      (b - a)⁻¹ * ∫ q in a..b,
        ∑ D : Finset (Fin N), indepDelWeight (fun j ↦ if j ∈ B then q else 0) D * f D := by
  simp_rw [uniformRateDelWeight_eq_integral B hab, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← intervalIntegral.integral_mul_const]
  have hint : ∀ D ∈ (Finset.univ : Finset (Finset (Fin N))),
      IntervalIntegrable (fun q : ℝ ↦ indepDelWeight (fun j ↦ if j ∈ B then q else 0) D * f D)
        MeasureTheory.volume a b := fun D _ ↦
    ((continuous_indepDelWeight_block B D).mul continuous_const).intervalIntegrable a b
  rw [← intervalIntegral_finset_sum hint]

theorem sum_uniformRateDelWeight {N : ℕ} (B : Finset (Fin N)) {a b : ℝ} (hab : a ≤ b) :
    (∑ D : Finset (Fin N), uniformRateDelWeight B a b D) = 1 := by
  rcases hab.eq_or_lt with rfl | hlt
  · have heq : ∀ D : Finset (Fin N),
        uniformRateDelWeight B a a D = indepDelWeight (fun j ↦ if j ∈ B then a else 0) D := by
      intro D
      dsimp only [uniformRateDelWeight]
      simp only [↓reduceIte]
      exact (indepDelWeight_block_eq B D a).symm
    simp_rw [heq]
    exact sum_indepDelWeight _
  · have h := expect_uniformRateDelWeight_eq_integral B hlt (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sum_indepDelWeight, intervalIntegral.integral_const, smul_eq_mul] at h
    rw [h, inv_mul_cancel₀ (sub_pos.mpr hlt).ne']

/-- `PMF` on `Finset (Fin N)` picking `q ~ U[a, b]` and deleting each coordinate in `B`
independently with probability `q` (and `0` outside `B`). -/
noncomputable def uniformRateDelPMF {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : PMF (Finset (Fin N)) :=
  PMF.ofFintype (fun D ↦ ENNReal.ofReal (uniformRateDelWeight B a b D)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun D _ ↦ uniformRateDelWeight_nonneg B ha hab hb D,
      sum_uniformRateDelWeight B hab, ENNReal.ofReal_one])

@[simp]
theorem uniformRateDelPMF_toReal {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (D : Finset (Fin N)) :
    (uniformRateDelPMF B ha hab hb D).toReal = uniformRateDelWeight B a b D := by
  simp [uniformRateDelPMF, ENNReal.toReal_ofReal (uniformRateDelWeight_nonneg B ha hab hb D)]

theorem uniformRateDelPMF_subset {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {D : Finset (Fin N)}
    (hsupp : (uniformRateDelPMF B ha hab hb D).toReal ≠ 0) :
    D ⊆ B := by
  rw [uniformRateDelPMF_toReal] at hsupp
  by_contra hnot
  apply hsupp
  simp [uniformRateDelWeight, hnot]

/-- Under `uniformRateDelPMF B ha hab hb` (`a < b`), for any `S ⊆ B` and `k ≤ S.card`, the
probability that `|D ∩ S| = k` equals `compoundBinomMass S.card k a b`, hence is at most
`1 / ((b - a) * (S.card + 1))`. -/
theorem uniformRateDelPMF_card_inter_eq_le {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {S : Finset (Fin N)} (hSB : S ⊆ B)
    {k : ℕ} (hk : k ≤ S.card) :
    (∑ D : Finset (Fin N),
      if (D ∩ S).card = k then (uniformRateDelPMF B ha hab.le hb D).toReal else 0) ≤
      1 / ((b - a) * (S.card + 1)) := by
  have hexp : (∑ D : Finset (Fin N),
      if (D ∩ S).card = k then (uniformRateDelPMF B ha hab.le hb D).toReal else 0) =
      compoundBinomMass S.card k a b := by
    simp only [uniformRateDelPMF_toReal]
    have hrew : ∀ D : Finset (Fin N),
        (if (D ∩ S).card = k then uniformRateDelWeight B a b D else 0) =
          uniformRateDelWeight B a b D * (if (D ∩ S).card = k then 1 else 0) := fun D ↦ by
      split_ifs <;> ring
    simp_rw [hrew]
    rw [expect_uniformRateDelWeight_eq_integral B hab, compoundBinomMass]
    congr 1
    refine intervalIntegral.integral_congr fun q _ ↦ ?_
    let pq (j : Fin N) : ℝ := if j ∈ B then q else 0
    have hsplit : ∀ D : Finset (Fin N),
        (if (D ∩ S).card = k then (1 : ℝ) else 0) =
          ∑ A ∈ S.powersetCard k, if D ∩ S = A then 1 else 0 := by
      intro D
      by_cases hcard : (D ∩ S).card = k
      · simp only [hcard, ↓reduceIte]
        have hmem : D ∩ S ∈ S.powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard⟩
        rw [Finset.sum_eq_single (D ∩ S)
          (fun A _ hne ↦ by simp [hne.symm])
          (fun hnot ↦ False.elim (hnot hmem))]
        simp
      · simp only [hcard, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        rw [Finset.mem_powersetCard] at hA
        have hne : D ∩ S ≠ A := fun heq ↦ hcard (heq ▸ hA.2)
        simp [hne]
    simp_rw [hsplit, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hA_val : ∀ A ∈ S.powersetCard k,
        (∑ D : Finset (Fin N), indepDelWeight pq D * (if D ∩ S = A then 1 else 0)) =
          q ^ k * (1 - q) ^ (S.card - k) := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      let wA (j : Fin N) (bv : Bool) : ℝ :=
        if j ∈ S then (if j ∈ A then (if bv then 1 else 0) else (if bv then 0 else 1)) else 1
      have hwA : ∀ D : Finset (Fin N),
          (if D ∩ S = A then (1 : ℝ) else 0) = ∏ j : Fin N, wA j (decide (j ∈ D)) := by
        intro D
        by_cases hDA : D ∩ S = A
        · simp only [hDA, ↓reduceIte]
          symm
          refine Finset.prod_eq_one fun j _ ↦ ?_
          by_cases hjS : j ∈ S
          · by_cases hjA : j ∈ A
            · have hjD : j ∈ D := (Finset.mem_inter.mp (hDA ▸ hjA)).1
              simp [wA, hjS, hjA, hjD]
            · have hjD : j ∉ D := fun hd ↦ hjA (hDA ▸ Finset.mem_inter.mpr ⟨hd, hjS⟩)
              simp [wA, hjS, hjA, hjD]
          · simp [wA, hjS]
        · simp only [hDA, ↓reduceIte]
          symm
          have hex : ∃ j ∈ S, (j ∈ D ∧ j ∉ A) ∨ (j ∉ D ∧ j ∈ A) := by
            by_contra hall
            apply hDA
            ext j
            constructor
            · intro hj
              rcases Finset.mem_inter.mp hj with ⟨hjD, hjS⟩
              by_contra hjA
              exact hall ⟨j, hjS, Or.inl ⟨hjD, hjA⟩⟩
            · intro hjA
              have hjS : j ∈ S := hA.1 hjA
              refine Finset.mem_inter.mpr ⟨?_, hjS⟩
              by_contra hjD
              exact hall ⟨j, hjS, Or.inr ⟨hjD, hjA⟩⟩
          rcases hex with ⟨j₀, hj₀S, hj₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [wA, hj₀S, h1, h2]
      simp_rw [hwA]
      rw [sum_indepDelWeight_mul_prod, ← Finset.union_compl S,
        Finset.prod_union disjoint_compl_right]
      have hc : (∏ j ∈ Sᶜ, ((1 - pq j) * wA j false + pq j * wA j true)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjS : j ∉ S := Finset.mem_compl.mp hj
        simp [wA, hjS]
      rw [hc, mul_one]
      nth_rw 1 [(Finset.union_sdiff_of_subset hA.1).symm]
      rw [Finset.prod_union disjoint_sdiff_self_right]
      congr 1
      · calc
          (∏ j ∈ A, ((1 - pq j) * wA j false + pq j * wA j true))
            = ∏ _j ∈ A, q := Finset.prod_congr rfl fun j hj ↦ by
                have hjS : j ∈ S := hA.1 hj
                have hjB : j ∈ B := hSB hjS
                simp [wA, pq, hj, hjS, hjB]
          _ = q ^ k := by rw [Finset.prod_const, hA.2]
      · calc
          (∏ j ∈ S \ A, ((1 - pq j) * wA j false + pq j * wA j true))
            = ∏ _j ∈ S \ A, (1 - q) := Finset.prod_congr rfl fun j hj ↦ by
                rw [Finset.mem_sdiff] at hj
                have hjB : j ∈ B := hSB hj.1
                simp [wA, pq, hj.1, hj.2, hjB]
          _ = (1 - q) ^ (S.card - k) := by
                rw [Finset.prod_const, Finset.card_sdiff_of_subset hA.1, hA.2]
    rw [Finset.sum_congr rfl hA_val, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [hexp]
  exact compoundBinomMass_le ha hab hb hk

/-- Sub-Bernoulli mixture hull `InIndepDelHull u μ`: every nonnegative linear expectation
inequality valid for all `indepDelPMF p` with `0 ≤ p ≤ u` also holds for `μ`. -/
def InIndepDelHull {N : ℕ} (u : Fin N → ℝ) (μ : PMF (Finset (Fin N))) : Prop :=
  ∀ (f g : Finset (Fin N) → ℝ), (∀ D, 0 ≤ f D) → (∀ D, 0 ≤ g D) →
    (∀ (p : Fin N → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1),
      (∀ j, p j ≤ u j) →
      (∑ D : Finset (Fin N), (indepDelPMF p hp0 hp1 D).toReal * f D) ≤
        ∑ D : Finset (Fin N), (indepDelPMF p hp0 hp1 D).toReal * g D) →
    (∑ D : Finset (Fin N), (μ D).toReal * f D) ≤ ∑ D : Finset (Fin N), (μ D).toReal * g D

theorem InIndepDelHull.indepDel {N : ℕ} {p u : Fin N → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpu : ∀ j, p j ≤ u j) :
    InIndepDelHull u (indepDelPMF p hp0 hp1) :=
  fun _ _ _ _ h ↦ h p hp0 hp1 hpu

theorem InIndepDelHull.mono {N : ℕ} {u₁ u₂ : Fin N → ℝ} {μ : PMF (Finset (Fin N))}
    (h : InIndepDelHull u₁ μ) (hle : ∀ j, u₁ j ≤ u₂ j) :
    InIndepDelHull u₂ μ :=
  fun f g hf hg hineq ↦ h f g hf hg fun p hp0 hp1 hp ↦ hineq p hp0 hp1 fun j ↦ (hp j).trans (hle j)

theorem InIndepDelHull.pure_empty {N : ℕ} :
    InIndepDelHull (fun _ : Fin N ↦ (0 : ℝ)) (PMF.pure ∅) := by
  have heq : (PMF.pure (∅ : Finset (Fin N))) =
      indepDelPMF (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) := by
    ext D
    rw [← ENNReal.toReal_eq_toReal_iff' ((PMF.pure ∅).apply_ne_top D)
      ((indepDelPMF _ _ _).apply_ne_top D), indepDelPMF_toReal, indepDelWeight, PMF.pure_apply]
    by_cases hD : D = ∅
    · subst hD
      simp
    · simp only [hD, ↓reduceIte, ENNReal.toReal_zero]
      rcases Finset.nonempty_iff_ne_empty.mpr hD with ⟨j₀, hj₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀]
  rw [heq]
  exact InIndepDelHull.indepDel _ _ fun _ ↦ le_rfl

theorem InIndepDelHull.uniformRate {N : ℕ} (B : Finset (Fin N)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    InIndepDelHull (fun j ↦ if j ∈ B then b else 0) (uniformRateDelPMF B ha hab hb) := by
  intro f g hf hg hineq
  simp only [uniformRateDelPMF_toReal]
  rcases hab.eq_or_lt with rfl | hlt
  · have heq : ∀ D : Finset (Fin N),
        uniformRateDelWeight B a a D = indepDelWeight (fun j ↦ if j ∈ B then a else 0) D := by
      intro D
      dsimp only [uniformRateDelWeight]
      simp only [↓reduceIte]
      exact (indepDelWeight_block_eq B D a).symm
    simp_rw [heq]
    have hp0 : ∀ j : Fin N, 0 ≤ (if j ∈ B then a else 0) := fun j ↦ by split_ifs <;> linarith
    have hp1 : ∀ j : Fin N, (if j ∈ B then a else 0) ≤ 1 := fun j ↦ by split_ifs <;> linarith
    have h := hineq _ hp0 hp1 fun _ ↦ le_rfl
    simpa [indepDelPMF_toReal] using h
  · rw [expect_uniformRateDelWeight_eq_integral B hlt f,
      expect_uniformRateDelWeight_eq_integral B hlt g]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hlt).le)
    have hint (h : Finset (Fin N) → ℝ) :
        IntervalIntegrable
          (fun q : ℝ ↦ ∑ D : Finset (Fin N),
            indepDelWeight (fun j ↦ if j ∈ B then q else 0) D * h D)
          MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum fun D _ ↦
        ((continuous_indepDelWeight_block B D).mul continuous_const).intervalIntegrable a b
    refine intervalIntegral.integral_mono_on hlt.le (hint f) (hint g) fun q hq ↦ ?_
    have hp0 : ∀ j : Fin N, 0 ≤ (if j ∈ B then q else 0) :=
      fun j ↦ by split_ifs <;> linarith [hq.1]
    have hp1 : ∀ j : Fin N, (if j ∈ B then q else 0) ≤ 1 :=
      fun j ↦ by split_ifs <;> linarith [hq.2]
    have hpu : ∀ j : Fin N, (if j ∈ B then q else 0) ≤ (if j ∈ B then b else 0) :=
      fun j ↦ by split_ifs <;> linarith [hq.2]
    have h := hineq _ hp0 hp1 hpu
    simpa [indepDelPMF_toReal] using h

theorem InIndepDelHull.union {N : ℕ} {u₁ u₂ : Fin N → ℝ} {μ₁ μ₂ : PMF (Finset (Fin N))}
    (h₁ : InIndepDelHull u₁ μ₁) (h₂ : InIndepDelHull u₂ μ₂) :
    InIndepDelHull (fun j ↦ u₁ j + u₂ j) (pmfUnion μ₁ μ₂) := by
  intro f g hf hg hineq
  rw [expect_pmfUnion, expect_pmfUnion]
  let F₁ (D₁ : Finset (Fin N)) : ℝ := ∑ D₂ : Finset (Fin N), (μ₂ D₂).toReal * f (D₁ ∪ D₂)
  let G₁ (D₁ : Finset (Fin N)) : ℝ := ∑ D₂ : Finset (Fin N), (μ₂ D₂).toReal * g (D₁ ∪ D₂)
  have hF₁ : ∀ D₁, 0 ≤ F₁ D₁ := fun D₁ ↦
    Finset.sum_nonneg fun D₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf _)
  have hG₁ : ∀ D₁, 0 ≤ G₁ D₁ := fun D₁ ↦
    Finset.sum_nonneg fun D₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg _)
  refine h₁ F₁ G₁ hF₁ hG₁ fun p₁ hp₁0 hp₁1 hpu₁ ↦ ?_
  dsimp only [F₁, G₁]
  have hswap (h : Finset (Fin N) → ℝ) :
      (∑ D₁ : Finset (Fin N), (indepDelPMF p₁ hp₁0 hp₁1 D₁).toReal *
        ∑ D₂ : Finset (Fin N), (μ₂ D₂).toReal * h (D₁ ∪ D₂)) =
      ∑ D₂ : Finset (Fin N), (μ₂ D₂).toReal *
        ∑ D₁ : Finset (Fin N), (indepDelPMF p₁ hp₁0 hp₁1 D₁).toReal * h (D₁ ∪ D₂) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₂ _ ↦ Finset.sum_congr rfl fun D₁ _ ↦ by ring
  rw [hswap f, hswap g]
  let F₂ (D₂ : Finset (Fin N)) : ℝ :=
    ∑ D₁ : Finset (Fin N), (indepDelPMF p₁ hp₁0 hp₁1 D₁).toReal * f (D₁ ∪ D₂)
  let G₂ (D₂ : Finset (Fin N)) : ℝ :=
    ∑ D₁ : Finset (Fin N), (indepDelPMF p₁ hp₁0 hp₁1 D₁).toReal * g (D₁ ∪ D₂)
  have hF₂ : ∀ D₂, 0 ≤ F₂ D₂ := fun D₂ ↦
    Finset.sum_nonneg fun D₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf _)
  have hG₂ : ∀ D₂, 0 ≤ G₂ D₂ := fun D₂ ↦
    Finset.sum_nonneg fun D₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg _)
  refine h₂ F₂ G₂ hF₂ hG₂ fun p₂ hp₂0 hp₂1 hpu₂ ↦ ?_
  have hback (h : Finset (Fin N) → ℝ) :
      (∑ D₂ : Finset (Fin N), (indepDelPMF p₂ hp₂0 hp₂1 D₂).toReal *
        ∑ D₁ : Finset (Fin N), (indepDelPMF p₁ hp₁0 hp₁1 D₁).toReal * h (D₁ ∪ D₂)) =
      ∑ D : Finset (Fin N),
        (pmfUnion (indepDelPMF p₁ hp₁0 hp₁1) (indepDelPMF p₂ hp₂0 hp₂1) D).toReal * h D := by
    rw [expect_pmfUnion]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₂ _ ↦ Finset.sum_congr rfl fun D₁ _ ↦ by ring
  rw [hback f, hback g, pmfUnion_indepDelPMF]
  refine hineq _ _ _ fun j ↦ ?_
  have hprod_nonneg : 0 ≤ p₁ j * p₂ j := mul_nonneg (hp₁0 j) (hp₂0 j)
  linarith [hpu₁ j, hpu₂ j]

/-- Probability upper bound transported through `InIndepDelHull`: if `Pr[P] ≤ c` for every
`indepDelPMF p` with `p ≤ u`, then `Pr_μ[P] ≤ c`. -/
theorem InIndepDelHull.prob_le {N : ℕ} {u : Fin N → ℝ} {μ : PMF (Finset (Fin N))}
    (hμ : InIndepDelHull u μ) (P : Finset (Fin N) → Prop) [DecidablePred P] {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (p : Fin N → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1),
      (∀ j, p j ≤ u j) →
      (∑ D : Finset (Fin N), if P D then (indepDelPMF p hp0 hp1 D).toReal else 0) ≤ c) :
    (∑ D : Finset (Fin N), if P D then (μ D).toReal else 0) ≤ c := by
  have hineq := hμ (fun D ↦ if P D then 1 else 0) (fun _ ↦ c)
    (fun D ↦ by split_ifs <;> norm_num) (fun _ ↦ hc) fun p hp0 hp1 hpu ↦ by
      have h1 : (∑ D : Finset (Fin N),
          (indepDelPMF p hp0 hp1 D).toReal * (if P D then (1 : ℝ) else 0)) =
          ∑ D : Finset (Fin N), if P D then (indepDelPMF p hp0 hp1 D).toReal else 0 :=
        Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
      have h2 : (∑ D : Finset (Fin N), (indepDelPMF p hp0 hp1 D).toReal * c) = c := by
        rw [← Finset.sum_mul]
        simp [sum_indepDelWeight]
      rw [h1, h2]
      exact h p hp0 hp1 hpu
  have h1 : (∑ D : Finset (Fin N), (μ D).toReal * (if P D then (1 : ℝ) else 0)) =
      ∑ D : Finset (Fin N), if P D then (μ D).toReal else 0 :=
    Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  have h2 : (∑ D : Finset (Fin N), (μ D).toReal * c) = c := by
    rw [← Finset.sum_mul]
    have hsum1 : (∑ D : Finset (Fin N), (μ D).toReal) = 1 := by
      have hts := μ.tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun D _ ↦ μ.apply_ne_top D), hts, ENNReal.toReal_one]
    rw [hsum1, one_mul]
  rw [← h1, ← h2]
  exact hineq

/-- Relative probability bound transported through `InIndepDelHull`: if `Pr[P] ≤ c * Pr[Q]` for
every `indepDelPMF p` with `p ≤ u`, then `Pr_μ[P] ≤ c * Pr_μ[Q]`. -/
theorem InIndepDelHull.prob_le_mul_prob {N : ℕ} {u : Fin N → ℝ} {μ : PMF (Finset (Fin N))}
    (hμ : InIndepDelHull u μ) (P Q : Finset (Fin N) → Prop) [DecidablePred P] [DecidablePred Q]
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (p : Fin N → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1),
      (∀ j, p j ≤ u j) →
      (∑ D : Finset (Fin N), if P D then (indepDelPMF p hp0 hp1 D).toReal else 0) ≤
        c * ∑ D : Finset (Fin N), if Q D then (indepDelPMF p hp0 hp1 D).toReal else 0) :
    (∑ D : Finset (Fin N), if P D then (μ D).toReal else 0) ≤
      c * ∑ D : Finset (Fin N), if Q D then (μ D).toReal else 0 := by
  have hineq := hμ (fun D ↦ if P D then 1 else 0) (fun D ↦ if Q D then c else 0)
    (fun D ↦ by split_ifs <;> norm_num) (fun D ↦ by split_ifs <;> linarith) fun p hp0 hp1 hpu ↦ by
      have h1 : (∑ D : Finset (Fin N),
          (indepDelPMF p hp0 hp1 D).toReal * (if P D then (1 : ℝ) else 0)) =
          ∑ D : Finset (Fin N), if P D then (indepDelPMF p hp0 hp1 D).toReal else 0 :=
        Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
      have h2 : (∑ D : Finset (Fin N),
          (indepDelPMF p hp0 hp1 D).toReal * (if Q D then c else 0)) =
          c * ∑ D : Finset (Fin N), if Q D then (indepDelPMF p hp0 hp1 D).toReal else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      exact h p hp0 hp1 hpu
  have h1 : (∑ D : Finset (Fin N), (μ D).toReal * (if P D then (1 : ℝ) else 0)) =
      ∑ D : Finset (Fin N), if P D then (μ D).toReal else 0 :=
    Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  have h2 : (∑ D : Finset (Fin N), (μ D).toReal * (if Q D then c else 0)) =
      c * ∑ D : Finset (Fin N), if Q D then (μ D).toReal else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  rw [← h1, ← h2]
  exact hineq

/-- **Hoeffding's Inequality** for any deletion distribution `μ` in `InIndepDelHull u`: if
`u j ≤ q` for all `j ∈ S` (`S.Nonempty`), then for all `t ≥ 0`,
`Pr_μ[|D ∩ S| ≥ q |S| + t] ≤ exp(- 2 t² / |S|)`. -/
theorem InIndepDelHull.card_inter_ge_le_exp {N : ℕ} {u : Fin N → ℝ} {μ : PMF (Finset (Fin N))}
    (hμ : InIndepDelHull u μ) {S : Finset (Fin N)} (hS : S.Nonempty) {q t : ℝ}
    (hq : ∀ j ∈ S, u j ≤ q) (ht : 0 ≤ t) :
    (∑ D : Finset (Fin N),
      if q * (S.card : ℝ) + t ≤ ((D ∩ S).card : ℝ) then (μ D).toReal else 0) ≤
      Real.exp (-2 * t ^ 2 / (S.card : ℝ)) :=
  hμ.prob_le _ (Real.exp_pos _).le fun p hp0 hp1 hpu ↦
    indepDelPMF_card_inter_ge_le_exp p hp0 hp1 hS (fun j hj ↦ (hpu j).trans (hq j hj)) ht

end Papers.arxiv_2111_01060
