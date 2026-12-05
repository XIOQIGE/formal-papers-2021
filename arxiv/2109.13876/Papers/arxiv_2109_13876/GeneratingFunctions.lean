module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Mathews, Cameron Crowe, Rami Vanguri,
   Margaret Callahan, Travis Hollmann, Saad Nadeem, "An exact test for significance of clusters
   in binary data", arXiv:2109.13876, https://arxiv.org/abs/2109.13876. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2109_13876.IntersectionCounting
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CDF Generating Function, Incomplete Beta Identity, and Hadamard Ratio

This module formalizes Section 2.4 of Mathews, Crowe, Vanguri, Callahan, Hollmann, and Nadeem,
*An exact test for significance of clusters in binary data* (`arXiv:2109.13876`).

## Main declarations

- **Cumulative configuration count and generating series**:
  - `cumConfigCount`, `cumConfigCount_def`: cumulative count of `n × k` binary configurations
    with fixed column sums `v` and incidence statistic `I ≤ i`.
  - `cumGenSeries`, `cumGenSeries_def`: cumulative generating series
    `∑ u ≤ i, \binom{n}{u} (f(t) - t₁ ⋯ tₖ)^{n - u} (t₁ ⋯ tₖ)^u` in `ℤ[[t₁, ..., tₖ]]`.
  - `coeff_cumGenSeries_eq_sum_emptyInterCount`, `coeff_cumGenSeries_eq_cumConfigCount`:
    coefficient extraction showing `cumGenSeries n k i` tabulates `cumConfigCount n k v i`.
- **Unit inversion and formal binomial-beta factorization**:
  - `constantCoeff_featurePoly`, `isUnit_featurePoly`: `f(t)` has constant term `1` and is a unit
    in `ℤ[[t₁, ..., tₖ]]`.
  - `ratioSeries`, `ratioSeries_def`, `featurePoly_mul_ratioSeries`: formal series ratio
    `(t₁ ⋯ tₖ) / f(t)`.
  - `binomCdfPoly`, `binomCdfPoly_def`, `cumGenSeries_eq_featurePoly_pow_mul_binomCdfPoly`:
    factorization of `cumGenSeries n k i` as `f(t)ⁿ` times the binomial CDF polynomial evaluated
    at `ratioSeries k`.
- **Regularized incomplete beta identity**:
  - `binomCdfPoly_eval_eq_regularizedIncompleteBeta`,
    `sum_choose_mul_pow_eq_regularizedIncompleteBeta`,
    `aeval_binomCdfPoly_eq_regularizedIncompleteBeta`: equality of the binomial cumulative
    distribution polynomial on `[0, 1]` with
    `TauCeti.regularizedIncompleteBeta (n - i) (i + 1) (1 - p)`.
- **Total configurations generating function and Hadamard coefficient-wise ratio**:
  - `coeff_featurePoly_pow_eq_totalConfigs`: `f(t)ⁿ` tabulates `|(fixedColSumsConfigs n k v)|`.
  - `cdfHadamardRatioSeries`, `coeff_cdfHadamardRatioSeries`,
    `coeff_cdfHadamardRatioSeries_eq_cdf`: coefficient-wise (Hadamard) quotient of `cumGenSeries`
    by `f(t)ⁿ` in `ℚ[[t₁, ..., tₖ]]`, whose `t^v` coefficient is the rational null-model CDF
    `∑ u ≤ i, p(I = u)`.
  - `cdfHadamardRatioSeries_ne_binomCdfSeries`: explicit witness showing the coefficient-wise
    Hadamard quotient does not equal the formal series substitution `binomCdfPoly` at `ratioSeries`.

## Source correspondence

- **Section 2.4 (Cumulative generating function)**: `cumConfigCount`, `cumGenSeries`,
  `coeff_cumGenSeries_eq_sum_emptyInterCount`, `coeff_cumGenSeries_eq_cumConfigCount`.
- **Section 2.4 (Factorization and incomplete beta identity)**: `constantCoeff_featurePoly`,
  `isUnit_featurePoly`, `ratioSeries`, `featurePoly_mul_ratioSeries`, `binomCdfPoly`,
  `cumGenSeries_eq_featurePoly_pow_mul_binomCdfPoly`,
  `binomCdfPoly_eval_eq_regularizedIncompleteBeta`,
  `sum_choose_mul_pow_eq_regularizedIncompleteBeta`.
- **Section 2.4 (Total configurations and Hadamard ratio)**:
  `coeff_featurePoly_pow_eq_totalConfigs`, `cdfHadamardRatioSeries`,
  `coeff_cdfHadamardRatioSeries_eq_cdf`, `cdfHadamardRatioSeries_ne_binomCdfSeries`.

## Formalization Notes

None in Section 2.4.
-/

@[expose] public section

namespace Papers.arxiv_2109_13876

open scoped BigOperators

/-! ### Cumulative configuration count and generating series -/

/-- Cumulative number of `n × k` binary configurations with fixed column sums `v` and incidence
statistic at most `i`. -/
def cumConfigCount (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) : ℤ :=
  ∑ u ∈ Finset.Iic i, ((configsWithIncidence n k v u).card : ℤ)

theorem cumConfigCount_def (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    cumConfigCount n k v i = ∑ u ∈ Finset.Iic i, ((configsWithIncidence n k v u).card : ℤ) :=
  rfl

/-- Generating series `∑ u ≤ i, \binom{n}{u} (f(t) - t₁ ⋯ tₖ)^{n - u} (t₁ ⋯ tₖ)^u` in
`ℤ[[t₁, ..., tₖ]]` for configurations with incidence statistic at most `i`. -/
noncomputable def cumGenSeries (n k i : ℕ) : MvPowerSeries (Fin k) ℤ :=
  ∑ u ∈ Finset.Iic i,
    (n.choose u : ℤ) •
      ((featurePoly k - allFeaturesMonomial k) ^ (n - u) * allFeaturesMonomial k ^ u)

theorem cumGenSeries_def (n k i : ℕ) :
    cumGenSeries n k i =
      ∑ u ∈ Finset.Iic i,
        (n.choose u : ℤ) •
          ((featurePoly k - allFeaturesMonomial k) ^ (n - u) * allFeaturesMonomial k ^ u) :=
  rfl

private lemma sum_univ_single_one_eq (k : ℕ) :
    (∑ j : Fin k, Finsupp.single j 1) = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) := by
  ext j
  simp [Finsupp.single_apply]

private lemma allFeaturesMonomial_eq_monomial (k : ℕ) :
    allFeaturesMonomial k =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) 1 := by
  rw [allFeaturesMonomial_eq_featureMonomial, featureMonomial_eq_monomial, sum_univ_single_one_eq]

private lemma allFeaturesMonomial_pow_eq_monomial (k u : ℕ) :
    allFeaturesMonomial k ^ u =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun _ ↦ u)) 1 := by
  induction u with
  | zero =>
    have hzero : Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ 0) = 0 := by
      ext j
      simp
    rw [pow_zero, hzero, MvPowerSeries.monomial_zero_one]
  | succ u ih =>
    have hadd : Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ u + 1) =
        Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ u) +
          Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ 1) := by
      ext j
      simp
    rw [pow_succ, ih, allFeaturesMonomial_eq_monomial, MvPowerSeries.monomial_mul_monomial,
      mul_one, hadd]

private lemma coeff_sub_pow_mul_allFeaturesMonomial_pow (m u k : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
        ((featurePoly k - allFeaturesMonomial k) ^ m * allFeaturesMonomial k ^ u) =
      if ∀ j, u ≤ v j then emptyInterCount m k (fun j ↦ v j - u) else 0 := by
  rw [allFeaturesMonomial_pow_eq_monomial, MvPowerSeries.coeff_mul_monomial]
  have hle : Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ u) ≤
      Finsupp.equivFunOnFinite.symm v ↔ ∀ j, u ≤ v j := by
    rw [Finsupp.le_def]
    simp
  refine if_congr hle ?_ rfl
  have hsub : Finsupp.equivFunOnFinite.symm v -
      Finsupp.equivFunOnFinite.symm (fun _ : Fin k ↦ u) =
      Finsupp.equivFunOnFinite.symm (fun j ↦ v j - u) := by
    ext j
    simp
  rw [hsub, mul_one, ← emptyInterCount_def]

/-- Coefficient of `t₁^{v₁} ⋯ tₖ^{vₖ}` in `cumGenSeries n k i` expressed via `emptyInterCount`.
-/
theorem coeff_cumGenSeries_eq_sum_emptyInterCount (n k i : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v) (cumGenSeries n k i) =
      ∑ u ∈ Finset.Iic i,
        if ∀ j, u ≤ v j then
          (n.choose u : ℤ) * emptyInterCount (n - u) k (fun j ↦ v j - u)
        else 0 := by
  rw [cumGenSeries_def, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, smul_eq_mul, coeff_sub_pow_mul_allFeaturesMonomial_pow, mul_ite, mul_zero]

/-- The coefficient of `t₁^{v₁} ⋯ tₖ^{vₖ}` in `cumGenSeries n k i` equals the cumulative
configuration count `cumConfigCount n k v i`. -/
theorem coeff_cumGenSeries_eq_cumConfigCount (n k i : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v) (cumGenSeries n k i) =
      cumConfigCount n k v i := by
  rw [coeff_cumGenSeries_eq_sum_emptyInterCount n k i v, cumConfigCount_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases le_or_gt u n with hun | hnu
  · split_ifs with huv
    · exact (card_configsWithIncidence_eq_choose_mul_emptyInterCount hun huv).symm
    · push Not at huv
      rw [card_configsWithIncidence_eq_zero_of_lt huv, Nat.cast_zero]
  · have hch : n.choose u = 0 := Nat.choose_eq_zero_of_lt hnu
    have hcard : (configsWithIncidence n k v u).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro M hM
      rw [mem_configsWithIncidence_iff] at hM
      have hle : incidenceStat M ≤ n := incidenceStat_le_rows M
      omega
    simp [hch, hcard]

/-! ### Unit inversion and formal binomial-beta factorization -/

/-- The constant term of `f(t) = ∏ j, (1 + t_j)` is `1`. -/
theorem constantCoeff_featurePoly (k : ℕ) : MvPowerSeries.constantCoeff (featurePoly k) = 1 := by
  rw [featurePoly_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_add, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_X, add_zero]

/-- The feature generating polynomial `f(t)` is a unit in `ℤ[[t₁, ..., tₖ]]`. -/
theorem isUnit_featurePoly (k : ℕ) : IsUnit (featurePoly k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_featurePoly]
  exact isUnit_one

/-- The formal power series ratio `(t₁ ⋯ tₖ) / f(t)` in `ℤ[[t₁, ..., tₖ]]`. -/
noncomputable def ratioSeries (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  allFeaturesMonomial k * (isUnit_featurePoly k).unit⁻¹

theorem ratioSeries_def (k : ℕ) :
    ratioSeries k = allFeaturesMonomial k * (isUnit_featurePoly k).unit⁻¹ :=
  rfl

@[simp]
theorem featurePoly_mul_ratioSeries (k : ℕ) :
    featurePoly k * ratioSeries k = allFeaturesMonomial k := by
  rw [ratioSeries_def, mul_left_comm]
  nth_rw 1 [← (isUnit_featurePoly k).unit_spec]
  rw [Units.mul_inv, mul_one]

/-- The univariate binomial CDF polynomial `∑ u ≤ i, \binom{n}{u} X^u (1 - X)^{n - u}` over `ℤ`.
-/
noncomputable def binomCdfPoly (n i : ℕ) : Polynomial ℤ :=
  ∑ u ∈ Finset.Iic i,
    Polynomial.C (n.choose u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (n - u)

theorem binomCdfPoly_def (n i : ℕ) :
    binomCdfPoly n i =
      ∑ u ∈ Finset.Iic i,
        Polynomial.C (n.choose u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (n - u) :=
  rfl

/-- Formal factorization of the cumulative generating series `cumGenSeries n k i` as `f(t)ⁿ`
times `binomCdfPoly n i` evaluated at `ratioSeries k`. -/
theorem cumGenSeries_eq_featurePoly_pow_mul_binomCdfPoly {n k i : ℕ} (hi : i ≤ n) :
    cumGenSeries n k i =
      featurePoly k ^ n * Polynomial.aeval (ratioSeries k) (binomCdfPoly n i) := by
  rw [cumGenSeries_def, binomCdfPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_Iic] at hu
  have hun : u ≤ n := hu.trans hi
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def]
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hsplit : featurePoly k ^ n = featurePoly k ^ (n - u) * featurePoly k ^ u := by
    rw [← pow_add, Nat.sub_add_cancel hun]
  have hsub : featurePoly k * (1 - ratioSeries k) = featurePoly k - allFeaturesMonomial k := by
    rw [mul_sub, mul_one, featurePoly_mul_ratioSeries]
  rw [hsplit, ← hsub, ← featurePoly_mul_ratioSeries k, mul_pow, mul_pow]
  ring

/-! ### Regularized incomplete beta identity -/

/-- The binomial cumulative sum on `p ∈ [0, 1]` equals the regularized incomplete beta value
`I_{1 - p}(n - i, i + 1)`. -/
theorem binomCdfPoly_eval_eq_regularizedIncompleteBeta {n i : ℕ} (hi : i ≤ n) (p : unitInterval) :
    ∑ u ∈ Finset.Iic i, (n.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (n - u) =
      TauCeti.regularizedIncompleteBeta ((n : ℝ) - i) ((i : ℝ) + 1) (1 - (p : ℝ)) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have h1p0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  by_cases hin : i = n
  · subst hin
    have hsum : ∑ u ∈ Finset.Iic i, (i.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (i - u) =
        ((p : ℝ) + (1 - (p : ℝ))) ^ i := by
      rw [← Nat.range_succ_eq_Iic, add_pow]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hsum, add_sub_cancel, one_pow, sub_self, eq_comm]
    exact TauCeti.regularizedIncompleteBeta_zero_left (by positivity) h1p0
  · have hlt : i < n := lt_of_le_of_ne hi hin
    have htot := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
      (m := 0) (n := n) p
    rw [Nat.cast_zero, sub_zero,
      TauCeti.regularizedIncompleteBeta_zero_left (by positivity) hp0] at htot
    have htail := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
      (m := i + 1) (n := n) p
    have harg : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 = (n : ℝ) - i := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [harg] at htail
    have hpart : Finset.Icc 0 n = Finset.Iic i ∪ Finset.Icc (i + 1) n := by
      ext u
      simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_union, Finset.mem_Iic]
      omega
    have hdisj : Disjoint (Finset.Iic i) (Finset.Icc (i + 1) n) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Iic] at hu1
      simp only [Finset.mem_Icc] at hu2
      omega
    rw [hpart, Finset.sum_union hdisj, htail] at htot
    have hsum : ∑ u ∈ Finset.Iic i, (n.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (n - u) =
        1 - TauCeti.regularizedIncompleteBeta ((i + 1 : ℕ) : ℝ) ((n : ℝ) - i) (p : ℝ) := by
      linarith
    have ha : (0 : ℝ) < (n : ℝ) - i := by
      have : (i : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hb : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hbi : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have hsymm := TauCeti.regularizedIncompleteBeta_symm ha hb (1 - (p : ℝ))
    rw [sub_sub_cancel] at hsymm
    rw [hbi] at hsum
    rw [hsum, hsymm]

/-- Real-parameter form of the binomial CDF identity via `TauCeti.regularizedIncompleteBeta` for
`0 ≤ p ≤ 1` and `i ≤ n`. -/
theorem sum_choose_mul_pow_eq_regularizedIncompleteBeta {n i : ℕ} (hi : i ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ u ∈ Finset.Iic i, (n.choose u : ℝ) * p ^ u * (1 - p) ^ (n - u) =
      TauCeti.regularizedIncompleteBeta ((n : ℝ) - i) ((i : ℝ) + 1) (1 - p) :=
  binomCdfPoly_eval_eq_regularizedIncompleteBeta hi ⟨p, hp0, hp1⟩

/-- Evaluation of `binomCdfPoly n i` at `p : unitInterval` via `Polynomial.aeval` equals
`TauCeti.regularizedIncompleteBeta ((n : ℝ) - i) ((i : ℝ) + 1) (1 - (p : ℝ))`. -/
theorem aeval_binomCdfPoly_eq_regularizedIncompleteBeta {n i : ℕ} (hi : i ≤ n) (p : unitInterval) :
    Polynomial.aeval (p : ℝ) (binomCdfPoly n i) =
      TauCeti.regularizedIncompleteBeta ((n : ℝ) - i) ((i : ℝ) + 1) (1 - (p : ℝ)) := by
  rw [binomCdfPoly_def, map_sum]
  have hsum : (∑ u ∈ Finset.Iic i,
      Polynomial.aeval (p : ℝ)
        (Polynomial.C (n.choose u : ℤ) * Polynomial.X ^ u * (1 - Polynomial.X) ^ (n - u))) =
      ∑ u ∈ Finset.Iic i, (n.choose u : ℝ) * (p : ℝ) ^ u * (1 - (p : ℝ)) ^ (n - u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hsum, binomCdfPoly_eval_eq_regularizedIncompleteBeta hi p]

/-! ### Total configurations generating function and Hadamard coefficient-wise ratio -/

private lemma coeff_prod_featureMonomial_eq_ite_colSums (n k : ℕ)
    (J : Fin n → Finset (Fin k)) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
        (∏ s : Fin n, featureMonomial k (J s)) =
      if colSums (rowSubsetsEquivMatrix n k J) = v then 1 else 0 := by
  rw [prod_featureMonomial_eq, MvPowerSeries.coeff_monomial]
  have heq : Finsupp.equivFunOnFinite.symm v =
      (∑ j : Fin k, Finsupp.single j (colSums (rowSubsetsEquivMatrix n k J) j)) ↔
      colSums (rowSubsetsEquivMatrix n k J) = v := by
    constructor
    · intro h
      ext j
      have hj := DFunLike.congr_fun h j
      simpa [Finsupp.single_apply] using hj.symm
    · rintro rfl
      ext j
      simp [Finsupp.single_apply]
  exact if_congr heq rfl rfl

/-- The coefficient of `t₁^{v₁} ⋯ tₖ^{vₖ}` in `f(t)ⁿ` counts the total number of `n × k`
binary configurations with column sums `v`. -/
theorem coeff_featurePoly_pow_eq_totalConfigs (n k : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v) (featurePoly k ^ n) =
      ((fixedColSumsConfigs n k v).card : ℤ) := by
  classical
  rw [featurePoly_eq_sum_featureMonomial, Finset.sum_pow', map_sum]
  simp_rw [coeff_prod_featureMonomial_eq_ite_colSums, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun J _ ↦ rowSubsetsEquivMatrix n k J) ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
      true_and] at hJ
    rw [mem_fixedColSumsConfigs_iff]
    exact hJ
  · intro J₁ _ J₂ _ h
    exact (rowSubsetsEquivMatrix n k).injective h
  · intro M hM
    rw [mem_fixedColSumsConfigs_iff] at hM
    refine ⟨(rowSubsetsEquivMatrix n k).symm M, ?_,
      (rowSubsetsEquivMatrix n k).apply_symm_apply M⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and,
      (rowSubsetsEquivMatrix n k).apply_symm_apply]
    exact hM

/-- Coefficient-wise (Hadamard) quotient of `cumGenSeries n k i` by `f(t)ⁿ` in `ℚ[[t₁, ..., tₖ]]`.
-/
noncomputable def cdfHadamardRatioSeries (n k i : ℕ) : MvPowerSeries (Fin k) ℚ :=
  fun e ↦ (MvPowerSeries.coeff (R := ℤ) e (cumGenSeries n k i) : ℚ) /
    (MvPowerSeries.coeff (R := ℤ) e (featurePoly k ^ n) : ℚ)

@[simp]
theorem coeff_cdfHadamardRatioSeries (n k i : ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (cdfHadamardRatioSeries n k i) =
      (MvPowerSeries.coeff (R := ℤ) e (cumGenSeries n k i) : ℚ) /
        (MvPowerSeries.coeff (R := ℤ) e (featurePoly k ^ n) : ℚ) :=
  rfl

/-- The coefficient of `t₁^{v₁} ⋯ tₖ^{vₖ}` in the Hadamard quotient series
`cdfHadamardRatioSeries n k i` equals the rational null-model CDF `∑ u ≤ i, p(I = u)`. -/
theorem coeff_cdfHadamardRatioSeries_eq_cdf (n k i : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v) (cdfHadamardRatioSeries n k i) =
      ∑ u ∈ Finset.Iic i, incidencePMFRat n k v u := by
  rw [coeff_cdfHadamardRatioSeries, coeff_cumGenSeries_eq_cumConfigCount n k i v,
    cumConfigCount_def, coeff_featurePoly_pow_eq_totalConfigs, card_fixedColSumsConfigs]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact (incidencePMFRat_eq_div n k v u).symm

private lemma ratioSeries_one_add_X_mul :
    ratioSeries 1 + MvPowerSeries.X 0 * ratioSeries 1 = MvPowerSeries.X 0 := by
  have hmul := featurePoly_mul_ratioSeries 1
  have hf1 : featurePoly 1 = 1 + MvPowerSeries.X 0 := by
    rw [featurePoly_def, Fin.prod_univ_one]
  have ha1 : allFeaturesMonomial 1 = MvPowerSeries.X 0 := by
    rw [allFeaturesMonomial_def, Fin.prod_univ_one]
  rwa [hf1, ha1, add_mul, one_mul] at hmul

private lemma coeff_zero_ratioSeries_one :
    MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ) (ratioSeries 1) = 0 := by
  have hcoeff := congrArg (MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ)) ratioSeries_one_add_X_mul
  rw [map_add, MvPowerSeries.coeff_zero_X_mul, add_zero, MvPowerSeries.coeff_zero_X] at hcoeff
  exact hcoeff

private lemma coeff_single_ratioSeries_one :
    MvPowerSeries.coeff (Finsupp.single 0 1) (ratioSeries 1) = 1 := by
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) ratioSeries_one_add_X_mul
  rw [map_add, MvPowerSeries.coeff_index_single_self_X] at hcoeff
  have hterm :
      MvPowerSeries.coeff (Finsupp.single 0 1) (MvPowerSeries.X 0 * ratioSeries 1) = 0 := by
    have hX0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℤ) =
        MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
    rw [hX0, MvPowerSeries.coeff_monomial_mul, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      tsub_self, one_mul, coeff_zero_ratioSeries_one]
  rw [hterm, add_zero] at hcoeff
  exact hcoeff

/-- The coefficient-wise Hadamard ratio series is distinct from the formal power-series
substitution of `binomCdfPoly` at `ratioSeries`, witnessed at `(n, k, i) = (1, 1, 0)` on the
monomial `t₀`. -/
theorem cdfHadamardRatioSeries_ne_binomCdfSeries :
    cdfHadamardRatioSeries 1 1 0 ≠
      Polynomial.aeval (MvPowerSeries.map (Int.castRingHom ℚ) (ratioSeries 1))
        (binomCdfPoly 1 0) := by
  intro heq
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) heq
  have hv : Finsupp.single (0 : Fin 1) 1 =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 ↦ 1) :=
    Finsupp.ext fun j ↦ by
      fin_cases j
      simp
  have hlhs : MvPowerSeries.coeff (Finsupp.single 0 1) (cdfHadamardRatioSeries 1 1 0) = 0 := by
    rw [hv, coeff_cdfHadamardRatioSeries_eq_cdf 1 1 0 (fun _ ↦ 1)]
    have hIic0 : Finset.Iic 0 = {0} := rfl
    rw [hIic0, Finset.sum_singleton, incidencePMFRat_eq_div]
    have hcard0 : (configsWithIncidence 1 1 (fun _ : Fin 1 ↦ 1) 0).card = 0 := by
      decide
    rw [hcard0, Nat.cast_zero, zero_div]
  have hrhs : MvPowerSeries.coeff (Finsupp.single 0 1)
      (Polynomial.aeval (MvPowerSeries.map (Int.castRingHom ℚ) (ratioSeries 1))
        (binomCdfPoly 1 0)) = -1 := by
    have hpoly : binomCdfPoly 1 0 = 1 - Polynomial.X := by
      rw [binomCdfPoly_def]
      have hIic0 : Finset.Iic 0 = {0} := rfl
      rw [hIic0, Finset.sum_singleton]
      simp
    rw [hpoly, map_sub, map_one, Polynomial.aeval_X, map_sub, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_map, coeff_single_ratioSeries_one]
    have hne : (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
      intro h0
      have := DFunLike.congr_fun h0 0
      simp at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    norm_num
  rw [hlhs, hrhs] at hcoeff
  norm_num at hcoeff

/-! ### Concrete 4 × 3 benchmark verification -/

theorem example_cumConfigCount_one :
    cumConfigCount 4 3 exampleColSums3 1 = 72 := by
  rw [cumConfigCount_def]
  have hIic1 : Finset.Iic 1 = {0, 1} := rfl
  rw [hIic1, Finset.sum_pair (by decide), example_configsWithIncidence_card_zero,
    example_configsWithIncidence_card_one]
  norm_num

theorem example_coeff_cdfHadamardRatioSeries_one :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm exampleColSums3)
        (cdfHadamardRatioSeries 4 3 1) = 3 / 4 := by
  rw [coeff_cdfHadamardRatioSeries_eq_cdf 4 3 1 exampleColSums3]
  have hIic1 : Finset.Iic 1 = {0, 1} := rfl
  rw [hIic1, Finset.sum_pair (by decide), example_incidencePMFRat_zero,
    example_incidencePMFRat_one]
  norm_num

end Papers.arxiv_2109_13876
