module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.ImprovementB
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import PaperLib.Combinatorics.Enumerative.DArcais
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import TauCeti.RingTheory.PowerSeries.Log
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Powers of the Dedekind Eta Function and D'Arcais Polynomials

Formalization of the divisor-sum polynomial preliminaries, formal logarithmic and exponential
$q$-series identities, analytic Euler-product and D'Arcais generating identities on the unit disc,
Fourier coefficients of $\eta(\tau)^r$, and the Ramanujan $\tau$-function / Lehmer conjecture
correspondences from Section 1 and Section 3.4 of Heim and Neuhauser (`arXiv:2101.04654`). (Growth
estimates, Table 4, Corollary `top`, Proposition `κ = 10.815`, Eq `improve`, and the negative-ray
sign law appear in `Papers.arxiv_2101_04654.DedekindEtaBounds`.)

## Main declarations

* `sigma1Seq`, `pPoly_sigma1Seq_eq_dArcais`, `etaPowerCoeff`: the sum-of-divisors sequence
  $\sigma(n)$, identification of $P_n^{\sigma, \mathrm{id}}(x)$ with the canonical D'Arcais
  polynomial `Polynomial.dArcais K n` from `PaperLib.Combinatorics.Enumerative.DArcais`, and
  the integer Fourier coefficients $a_n(r)$ of $\eta(\tau)^r$.
* `sigma1_one_to_fifteen`: small-index divisor values (with degree and leading-coefficient results
  reused directly from `Polynomial.degree_dArcais`, `Polynomial.natDegree_dArcais`, and
  `Polynomial.leadingCoeff_dArcais`).
* `logOf_pentagonalSeries`, `logOf_pentagonalSeries_field`, `pentagonalSeries_eq_exp_subst`,
  `pentagonalSeries_eq_exp_subst_field`, `tprod_one_sub_X_pow_eq_exp_subst`,
  `logOf_partitionSeries`, `dArcais_eval_neg_int`, `dArcais_isIntValued`: formal power series
  identities, $a_n(r) = P_n^{\sigma}(-r)$, and integer-valuedness of $P_n^{\sigma}(x)$.
* `tprod_one_sub_pow_cpow_hasProd_exp`, `eulerProd_hasProd_exp_tsum_sigma`,
  `eulerProd_eq_exp_tsum_sigma`, `dArcais_hasSum_exp_tsum_sigma`,
  `tprod_one_sub_pow_cpow_eq_tsum_dArcais`, `tprod_one_sub_pow_zpow_hasSum`,
  `tprod_one_sub_pow_zpow_eq_tsum`, `eta_zpow_eq_cexp_mul_tsum`,
  `eta_zpow_eq_cexp_mul_tprod_zpow`, `eta_zpow_hasSum`, `eta_zpow_neg_eq_tsum_dArcais`,
  `ramanujanTau_eq_etaPowerCoeff`, `ramanujanTau_eq_eval_dArcais`,
  `lehmerTauConjecture_iff_dArcais`, `lehmerTauConjecture_iff_etaPowerCoeff`: analytic Euler
  product identities on the unit disc, Dedekind $\eta$-power $q$-expansions,
  $\tau(n) = a_{n-1}(24) = P_{n-1}^{\sigma}(-24)$, and equivalence with Lehmer's conjecture.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Introduction Eq (`eq:1`), degree and integer-valuedness (L148, L211):
    `etaPowerCoeff`, `tprod_one_sub_pow_zpow_eq_tsum`, `eta_zpow_eq_cexp_mul_tprod_zpow`,
    `eta_zpow_eq_cexp_mul_tsum`, `eta_zpow_hasSum`, `Polynomial.degree_dArcais`,
    `dArcais_eval_neg_int`, `dArcais_isIntValued`.
  * Section 3.4, Euler product, D'Arcais generating function, Eq (`ON`) outer equality, and
    Ramanujan $\tau$ / Lehmer conjecture remarks (L204--210, L850--863):
    `pPoly_sigma1Seq_eq_dArcais`, `eulerProd_hasProd_exp_tsum_sigma`,
    `eulerProd_eq_exp_tsum_sigma`, `tprod_one_sub_pow_cpow_hasProd_exp`,
    `dArcais_hasSum_exp_tsum_sigma`, `tprod_one_sub_pow_cpow_eq_tsum_dArcais`,
    `eta_zpow_neg_eq_tsum_dArcais`, `ramanujanTau_eq_etaPowerCoeff`,
    `ramanujanTau_eq_eval_dArcais`, `lehmerTauConjecture_iff_dArcais`,
    `lehmerTauConjecture_iff_etaPowerCoeff`.

## Formalization notes

None. (Note: in Eq (`eq:1`), $a_n(r) = P_n^\sigma(-r)$, so
$\tau(n) = P_{n-1}^\sigma(-24) = a_{n-1}(24)$.)
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal NNReal Topology UpperHalfPlane

section DivisorAndPoly

/-- The sum-of-divisors sequence `n ↦ (ArithmeticFunction.sigma 1 n : K)` valued in `K`. -/
def sigma1Seq (K : Type*) [Semiring K] (n : ℕ) : K :=
  (ArithmeticFunction.sigma 1 n : K)

/-- Unapplied definitional identity for `sigma1Seq`. -/
theorem sigma1Seq_def (K : Type*) [Semiring K] :
    sigma1Seq K = fun n ↦ (ArithmeticFunction.sigma 1 n : K) := by
  rfl

/-- Applied definitional simplification for `sigma1Seq`. -/
@[simp]
theorem sigma1Seq_apply (K : Type*) [Semiring K] (n : ℕ) :
    sigma1Seq K n = (ArithmeticFunction.sigma 1 n : K) := by
  rfl

private lemma sigma_one_eq_sum_Icc (k : ℕ) :
    ArithmeticFunction.sigma 1 k = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ k), d := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ArithmeticFunction.sigma_one_apply]
    rfl

private lemma sigma1_val_1 : ArithmeticFunction.sigma 1 1 = 1 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_2 : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_3 : ArithmeticFunction.sigma 1 3 = 4 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_4 : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_5 : ArithmeticFunction.sigma 1 5 = 6 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_6 : ArithmeticFunction.sigma 1 6 = 12 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_7 : ArithmeticFunction.sigma 1 7 = 8 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_8 : ArithmeticFunction.sigma 1 8 = 15 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_9 : ArithmeticFunction.sigma 1 9 = 13 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_10 : ArithmeticFunction.sigma 1 10 = 18 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_11 : ArithmeticFunction.sigma 1 11 = 12 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_12 : ArithmeticFunction.sigma 1 12 = 28 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_13 : ArithmeticFunction.sigma 1 13 = 14 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_14 : ArithmeticFunction.sigma 1 14 = 24 := by
  rw [sigma_one_eq_sum_Icc]; decide
private lemma sigma1_val_15 : ArithmeticFunction.sigma 1 15 = 24 := by
  rw [sigma_one_eq_sum_Icc]; decide

/-- Value `sigma1Seq K 0 = 0`. -/
theorem sigma1Seq_zero (K : Type*) [Semiring K] : sigma1Seq K 0 = 0 := by
  simp

/-- Value `sigma1Seq K 1 = 1`. -/
theorem sigma1Seq_one (K : Type*) [Semiring K] : sigma1Seq K 1 = 1 := by
  simp

/-- Value `sigma1Seq K 2 = 3`. -/
theorem sigma1Seq_two (K : Type*) [Semiring K] : sigma1Seq K 2 = 3 := by
  simp [sigma1_val_2]

/-- Exact values of `ArithmeticFunction.sigma 1 k` for `1 ≤ k ≤ 15`. -/
theorem sigma1_one_to_fifteen :
    ((List.range 15).map fun k ↦ ArithmeticFunction.sigma 1 (k + 1)) =
      [1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24] := by
  have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  rw [sigma1_val_1, sigma1_val_2, sigma1_val_3, sigma1_val_4, sigma1_val_5, sigma1_val_6,
    sigma1_val_7, sigma1_val_8, sigma1_val_9, sigma1_val_10, sigma1_val_11, sigma1_val_12,
    sigma1_val_13, sigma1_val_14, sigma1_val_15]

/-- Identification of the specialized recursive polynomials `pPoly (sigma1Seq K) n` with
`PaperLib`'s canonical D'Arcais polynomials `Polynomial.dArcais K n` (Section 3.4, L860--861). -/
theorem pPoly_sigma1Seq_eq_dArcais (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    pPoly (sigma1Seq K) n = Polynomial.dArcais K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [pPoly_zero, Polynomial.dArcais_zero]
    | succ m =>
      rw [pPoly_succ, Polynomial.dArcais_of_one_le K (Nat.succ_pos m), one_div]
      have hcast : (m : K) + 1 = ((m + 1 : ℕ) : K) := by push_cast; rfl
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [sigma1Seq_apply, ih (m + 1 - k) (by omega)]

/-- Integer Fourier coefficients $a_n(r)$ of $\eta(\tau)^r = q^{r/24} \sum_{n=0}^\infty a_n(r) q^n$
from Eq (`eq:1`). -/
noncomputable def etaPowerCoeff (r : ℤ) (n : ℕ) : ℤ :=
  (if 0 ≤ r then PowerSeries.pentagonalSeries ℤ ^ r.toNat
   else Nat.Partition.partitionSeries ℤ ^ (-r).toNat).coeff n

/-- Definitional expansion of `etaPowerCoeff`. -/
theorem etaPowerCoeff_def (r : ℤ) (n : ℕ) :
    etaPowerCoeff r n =
      (if 0 ≤ r then PowerSeries.pentagonalSeries ℤ ^ r.toNat
       else Nat.Partition.partitionSeries ℤ ^ (-r).toNat).coeff n := by
  rfl

private lemma constantCoeff_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (PowerSeries.pentagonalSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal (R := R) 0
  have hp0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  simpa [hp0] using h

/-- Constant coefficient `etaPowerCoeff r 0 = 1`. -/
@[simp, grind =]
theorem etaPowerCoeff_zero (r : ℤ) : etaPowerCoeff r 0 = 1 := by
  rw [etaPowerCoeff_def]
  split_ifs with hr
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      constantCoeff_pentagonalSeries ℤ, one_pow]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      Nat.Partition.constantCoeff_partitionSeries, one_pow]

/-- Zero-exponent Fourier coefficient `etaPowerCoeff 0 n = if n = 0 then 1 else 0`. -/
theorem etaPowerCoeff_zero_exponent (n : ℕ) :
    etaPowerCoeff 0 n = if n = 0 then 1 else 0 := by
  rw [etaPowerCoeff_def, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), Int.toNat_zero, pow_zero,
    PowerSeries.coeff_one]

end DivisorAndPoly

section FormalIdentities

open scoped PowerSeries PowerSeries.WithPiTopology

private lemma logOf_one_sub_X_pow {K : Type*} [CommRing K] [Algebra ℚ K] (m : ℕ) :
    PowerSeries.logOf (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (if m + 1 ∣ n then -((m + 1 : ℕ) : K) else 0) := by
  have hconst : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) = 1 := by
    simp [map_sub, map_pow]
  rw [PowerSeries.logOf_eq_mk_iff hconst]
  ext n
  have hlhs :
      PowerSeries.coeff n
          ((PowerSeries.mk fun k ↦ if m + 1 ∣ k + 1 then -((m + 1 : ℕ) : K) else 0) *
            (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) =
        (if m + 1 ∣ n + 1 then -((m + 1 : ℕ) : K) else 0) -
          (if m + 1 ≤ n then
            (if m + 1 ∣ n - m then -((m + 1 : ℕ) : K) else 0) else 0) := by
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
    congr 1
    by_cases hn : m + 1 ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show k + (m + 1) - m = k + 1 by omega]
      rw [PowerSeries.coeff_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]
      simp
    · have hlt : n < m + 1 := Nat.lt_of_not_le hn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), PowerSeries.coeff_mul_X_pow',
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
  have hrhs :
      PowerSeries.coeff n (PowerSeries.derivative (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) =
        if n = m then -((m + 1 : ℕ) : K) else 0 := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, map_neg, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel,
      ← map_natCast (PowerSeries.C (R := K)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : n = m <;> simp [h]
  rw [hlhs, hrhs]
  by_cases hlt : n < m
  · have hndvd : ¬ m + 1 ∣ n + 1 := by
      intro h
      have := Nat.le_of_dvd (Nat.succ_pos n) h
      omega
    simp [hndvd, Nat.ne_of_lt hlt, Nat.not_le.mpr (by omega : n < m + 1)]
  · by_cases heq : n = m
    · subst heq
      simp
    · have hgt : m + 1 ≤ n := by omega
      have hiff : m + 1 ∣ n + 1 ↔ m + 1 ∣ n - m := by
        rw [show n + 1 = (n - m) + (m + 1) by omega]
        exact Nat.dvd_add_self_right
      simp only [hgt, ↓reduceIte, heq]
      by_cases hdvd : m + 1 ∣ n - m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hdvd) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hdvd),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), sub_zero]

private lemma constantCoeff_prod_one_sub_X_pow {K : Type*} [CommRing K] (s : Finset ℕ) :
    PowerSeries.constantCoeff (∏ m ∈ s, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun m _ ↦ by simp [map_sub, map_pow]

private lemma logOf_prod_one_sub_X_pow {K : Type*} [CommRing K] [Algebra ℚ K] (s : Finset ℕ) :
    PowerSeries.logOf (∏ m ∈ s, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) =
      PowerSeries.mk fun n ↦
        (n : ℚ)⁻¹ • ∑ m ∈ s, if m + 1 ∣ n then -((m + 1 : ℕ) : K) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.logOf_one, Finset.sum_empty, smul_zero]
    ext n
    simp
  | insert a s ha ih =>
    have hconst_a : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧) ^ (a + 1)) = 1 := by
      simp [map_sub, map_pow]
    have hconst_s :
        PowerSeries.constantCoeff (∏ m ∈ s, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))) = 1 :=
      constantCoeff_prod_one_sub_X_pow s
    rw [Finset.prod_insert ha, PowerSeries.logOf_mul hconst_a hconst_s, logOf_one_sub_X_pow a, ih]
    ext n
    simp only [map_add, PowerSeries.coeff_mk, Finset.sum_insert ha, smul_add]

private lemma sum_ite_dvd_eq_neg_sigma {K : Type*} [CommRing K] {N : ℕ} {s : Finset ℕ}
    (hs : Finset.range (N + 1) ⊆ s) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N + 1) :
    (∑ m ∈ s, if m + 1 ∣ n then -((m + 1 : ℕ) : K) else 0) =
      -(ArithmeticFunction.sigma 1 n : K) := by
  classical
  rw [sigma_one_eq_sum_Icc, Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun d _ ↦ d - 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    refine ⟨hs (Finset.mem_range.mpr (by omega)), ?_⟩
    rw [Nat.sub_add_cancel hd.1.1]
    exact hd.2
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    omega
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm_le : m + 1 ≤ n := Nat.le_of_dvd hn1 hm.2
    refine ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, hm.2⟩, ?_⟩
    omega
  · intro d hd
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [Nat.sub_add_cancel h1]

private lemma ratCast_inv_smul_eq_div {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (a : K) :
    (n : ℚ)⁻¹ • a = if n = 0 then 0 else a / (n : K) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), Algebra.smul_def, map_inv₀, map_natCast,
      div_eq_inv_mul]

/-- Formal logarithmic series for Euler's pentagonal product (Eq (20)):
$\log \prod_{m=1}^\infty (1 - q^m) = -\sum_{n=1}^\infty \sigma(n) \frac{q^n}{n}$. -/
theorem logOf_pentagonalSeries {K : Type*} [CommRing K] [Algebra ℚ K] :
    PowerSeries.logOf (PowerSeries.pentagonalSeries K) =
      -PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.pentagonalSeries K) = 1 :=
    constantCoeff_pentagonalSeries K
  have hneg :
      -PowerSeries.mk (fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K)) =
        PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (-(ArithmeticFunction.sigma 1 n : K)) := by
    ext n
    simp [smul_neg]
  rw [hneg, PowerSeries.logOf_eq_mk_iff hconst]
  ext N
  have hev_prod :
      ∀ᶠ s : Finset ℕ in Filter.atTop,
        ∀ k ∈ Finset.range (N + 2),
          (∏ m ∈ s, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))).coeff k =
            (PowerSeries.pentagonalSeries K).coeff k :=
    (Filter.eventually_all_finset (Finset.range (N + 2))).mpr fun k _ ↦
      PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq K k
  have hev_sub : ∀ᶠ s : Finset ℕ in Filter.atTop, Finset.range (N + 1) ⊆ s :=
    Filter.eventually_ge_atTop (Finset.range (N + 1))
  obtain ⟨s, hs_prod, hs_sub⟩ := (hev_prod.and hev_sub).exists
  let P : K⟦X⟧ := ∏ m ∈ s, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1))
  have hP_const : PowerSeries.constantCoeff P = 1 := constantCoeff_prod_one_sub_X_pow s
  have hP_log := PowerSeries.logDeriv_mul P hP_const
  have hP_coeff_eq : ∀ k ≤ N + 1, P.coeff k = (PowerSeries.pentagonalSeries K).coeff k :=
    fun k hk ↦ hs_prod k (Finset.mem_range.mpr (by omega))
  have hlogDeriv_eq : ∀ k ≤ N,
      (PowerSeries.logDeriv P).coeff k = -(ArithmeticFunction.sigma 1 (k + 1) : K) := by
    intro k hk
    rw [PowerSeries.coeff_logDeriv, logOf_prod_one_sub_X_pow s, PowerSeries.coeff_mk,
      sum_ite_dvd_eq_neg_sigma hs_sub (Nat.succ_pos k) (by omega), smul_mul_assoc,
      mul_comm (-(ArithmeticFunction.sigma 1 (k + 1) : K))]
    have hq_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hmul : ((k + 1 : ℕ) : K) * -(ArithmeticFunction.sigma 1 (k + 1) : K) =
        ((k + 1 : ℕ) : ℚ) • -(ArithmeticFunction.sigma 1 (k + 1) : K) := by
      rw [Nat.cast_smul_eq_nsmul ℚ (k + 1) (-(ArithmeticFunction.sigma 1 (k + 1) : K)),
        nsmul_eq_mul]
    rw [show ((k : K) + 1) = ((k + 1 : ℕ) : K) by push_cast; rfl, hmul, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hq_ne), one_smul]
  have hN := congrArg (PowerSeries.coeff N) hP_log
  rw [PowerSeries.coeff_derivative, hP_coeff_eq (N + 1) le_rfl,
    ← PowerSeries.coeff_derivative] at hN
  rw [← hN, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_mem := Finset.mem_antidiagonal.mp hij
  have hij1 : ij.1 ≤ N := by omega
  have hij2 : ij.2 ≤ N + 1 := by omega
  rw [PowerSeries.coeff_mk, hlogDeriv_eq ij.1 hij1, hP_coeff_eq ij.2 hij2]

/-- Field specialization of `logOf_pentagonalSeries` written with division in `K`. -/
theorem logOf_pentagonalSeries_field {K : Type*} [Field K] [Algebra ℚ K] :
    PowerSeries.logOf (PowerSeries.pentagonalSeries K) =
      -PowerSeries.mk fun n ↦
        if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K) := by
  rw [logOf_pentagonalSeries]
  congr 1
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ratCast_inv_smul_eq_div]

/-- Formal exponential identity for Euler's pentagonal product (Eq (20)):
$\prod_{m=1}^\infty (1 - q^m) = \exp(-\sum_{n=1}^\infty \sigma(n) \frac{q^n}{n})$. -/
theorem pentagonalSeries_eq_exp_subst {K : Type*} [CommRing K] [Algebra ℚ K] :
    PowerSeries.pentagonalSeries K =
      (PowerSeries.exp K).subst
        (-PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K)) := by
  rw [← logOf_pentagonalSeries, PowerSeries.subst_exp_logOf (constantCoeff_pentagonalSeries K)]

/-- Field specialization of `pentagonalSeries_eq_exp_subst` written with division in `K`. -/
theorem pentagonalSeries_eq_exp_subst_field {K : Type*} [Field K] [Algebra ℚ K] :
    PowerSeries.pentagonalSeries K =
      (PowerSeries.exp K).subst
        (-PowerSeries.mk fun n ↦
          if n = 0 then 0 else (ArithmeticFunction.sigma 1 n : K) / (n : K)) := by
  rw [← logOf_pentagonalSeries_field,
    PowerSeries.subst_exp_logOf (constantCoeff_pentagonalSeries K)]

/-- Formal `PowerSeries.WithPiTopology` infinite-product form of Eq (20). -/
theorem tprod_one_sub_X_pow_eq_exp_subst {K : Type*} [CommRing K] [Algebra ℚ K]
    [TopologicalSpace K] [T2Space K] :
    ∏' m : ℕ, (1 - (PowerSeries.X : K⟦X⟧) ^ (m + 1)) =
      (PowerSeries.exp K).subst
        (-PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K)) := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow, pentagonalSeries_eq_exp_subst]

/-- Formal logarithmic series for the partition generating function. -/
theorem logOf_partitionSeries {K : Type*} [CommRing K] [Algebra ℚ K] :
    PowerSeries.logOf (Nat.Partition.partitionSeries K) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K) := by
  have hmul := Nat.Partition.partitionSeries_mul_pentagonalSeries K
  have hp_const : PowerSeries.constantCoeff (Nat.Partition.partitionSeries K) = 1 := by simp
  have hlog :
      (PowerSeries.logOf (Nat.Partition.partitionSeries K) -
          PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 n : K)) = 0 := by
    rw [sub_eq_add_neg, ← logOf_pentagonalSeries,
      ← PowerSeries.logOf_mul hp_const (constantCoeff_pentagonalSeries K), hmul,
      PowerSeries.logOf_one]
  exact eq_of_sub_eq_zero hlog

private lemma logOf_pow {K : Type*} [CommRing K] [Algebra ℚ K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (k : ℕ) :
    PowerSeries.logOf (f ^ k) = k • PowerSeries.logOf f := by
  induction k with
  | zero => simp [PowerSeries.logOf_one]
  | succ m ih =>
    have hfm : PowerSeries.constantCoeff (f ^ m) = 1 := by
      rw [map_pow, hf, one_pow]
    rw [pow_succ, PowerSeries.logOf_mul hfm hf, ih, succ_nsmul]

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Identification `(Polynomial.dArcais ℚ n).eval (-r : ℚ) = (etaPowerCoeff r n : ℚ)` for all
`r : ℤ` and `n : ℕ`, i.e., $a_n(r) = P_n^{\sigma}(-r)$. -/
theorem dArcais_eval_neg_int (r : ℤ) (n : ℕ) :
    (Polynomial.dArcais ℚ n).eval (-r : ℚ) = (etaPowerCoeff r n : ℚ) := by
  let G : ℚ⟦X⟧ := PowerSeries.mk fun k ↦
    if k = 0 then 0 else (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ)
  have hG_eq : (PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • (ArithmeticFunction.sigma 1 k : ℚ)) = G := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ratCast_inv_smul_eq_div]
  have hgen := pPoly_generating_series (sigma1Seq ℚ) (-r : ℚ)
  have hgen' :
      (PowerSeries.exp ℚ).subst (PowerSeries.C (-r : ℚ) * G) =
        PowerSeries.mk fun k ↦ (Polynomial.dArcais ℚ k).eval (-r : ℚ) := by
    simpa [pPoly_sigma1Seq_eq_dArcais, sigma1Seq_apply, G] using hgen
  have hsubst_eq :
      (PowerSeries.exp ℚ).subst (PowerSeries.C (-r : ℚ) * G) =
        if 0 ≤ r then PowerSeries.pentagonalSeries ℚ ^ r.toNat
        else Nat.Partition.partitionSeries ℚ ^ (-r).toNat := by
    by_cases hr : 0 ≤ r
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      have hconst :
          PowerSeries.constantCoeff (PowerSeries.pentagonalSeries ℚ ^ r.toNat) = 1 := by
        rw [map_pow, constantCoeff_pentagonalSeries ℚ, one_pow]
      have hlog :
          PowerSeries.logOf (PowerSeries.pentagonalSeries ℚ ^ r.toNat) =
            PowerSeries.C (-r : ℚ) * G := by
        rw [logOf_pow (constantCoeff_pentagonalSeries ℚ) r.toNat, logOf_pentagonalSeries, hG_eq,
          nsmul_eq_mul, mul_neg, ← neg_mul, ← map_natCast (PowerSeries.C (R := ℚ)),
          ← map_neg (PowerSeries.C (R := ℚ))]
        congr 2
        exact_mod_cast (by omega : -(r.toNat : ℤ) = -r)
      rw [← hlog, PowerSeries.subst_exp_logOf hconst]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
      have hconst :
          PowerSeries.constantCoeff (Nat.Partition.partitionSeries ℚ ^ (-r).toNat) = 1 := by
        rw [map_pow, Nat.Partition.constantCoeff_partitionSeries, one_pow]
      have hlog :
          PowerSeries.logOf (Nat.Partition.partitionSeries ℚ ^ (-r).toNat) =
            PowerSeries.C (-r : ℚ) * G := by
        rw [logOf_pow (Nat.Partition.constantCoeff_partitionSeries ℚ) (-r).toNat,
          logOf_partitionSeries, hG_eq, nsmul_eq_mul,
          ← map_natCast (PowerSeries.C (R := ℚ))]
        congr 2
        exact_mod_cast (by omega : ((-r).toNat : ℤ) = -r)
      rw [← hlog, PowerSeries.subst_exp_logOf hconst]
  have hcoeff := congrArg (PowerSeries.coeff n) (hgen'.symm.trans hsubst_eq)
  rw [PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff, etaPowerCoeff_def]
  split_ifs with hr
  · have hmap : PowerSeries.pentagonalSeries ℚ ^ r.toNat =
        PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.pentagonalSeries ℤ ^ r.toNat) := by
      rw [map_pow, map_pentagonalSeries]
    rw [hmap, PowerSeries.coeff_map, eq_intCast]
  · have hmap : Nat.Partition.partitionSeries ℚ ^ (-r).toNat =
        PowerSeries.map (Int.castRingHom ℚ) (Nat.Partition.partitionSeries ℤ ^ (-r).toNat) := by
      rw [map_pow, Nat.Partition.map_partitionSeries]
    rw [hmap, PowerSeries.coeff_map, eq_intCast]

/-- The D'Arcais polynomials $P_n^{\sigma}(x)$ are integer-valued at all integers (`L211`). -/
theorem dArcais_isIntValued (n : ℕ) (m : ℤ) :
    ∃ c : ℤ, (Polynomial.dArcais ℚ n).eval (m : ℚ) = (c : ℚ) := by
  refine ⟨etaPowerCoeff (-m) n, ?_⟩
  simpa using dArcais_eval_neg_int (-m) n

end FormalIdentities

section AnalyticIdentities

open UpperHalfPlane

private lemma sigma1_le_sq (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
  simpa using ArithmeticFunction.sigma_le_pow_succ 1 n

private lemma summable_sigma_mul_pow_real {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℕ ↦ (ArithmeticFunction.sigma 1 (k + 1) : ℝ) * r ^ k := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  have hbase : Summable fun k : ℕ ↦ (2 : ℝ) * (((k + 2).choose 2 : ℕ) : ℝ) * r ^ k := by
    have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hnorm).summable.mul_left 2
    refine hs.congr fun k ↦ ?_
    ring
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbase
  have hsq : (ArithmeticFunction.sigma 1 (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast sigma1_le_sq (k + 1)
  have hch : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) * (((k + 2).choose 2 : ℕ) : ℝ) := by
    have hch2 : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (k + 1)).two_dvd)
    have hch_r :
        (2 : ℝ) * (((k + 2).choose 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hch2
    have h12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
    rw [hch_r, sq]
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  exact mul_le_mul_of_nonneg_right (hsq.trans hch) (pow_nonneg hr₀ k)

private lemma summable_sigma_div_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1) := by
  have hr : Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * ‖q‖ ^ n :=
    summable_sigma_mul_pow_real (norm_nonneg q) hq
  refine Summable.of_norm_bounded hr fun n ↦ ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  have hle :
      (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ (n + 1) ≤
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * ‖q‖ ^ n := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv :
        (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          (ArithmeticFunction.sigma 1 (n + 1) : ℝ) :=
      div_le_self (by positivity) hn1
    have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) n) hq.le
    exact mul_le_mul hdiv hpow (pow_nonneg (norm_nonneg q) (n + 1)) (by positivity)
  simpa using hle

private lemma summable_sigma_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (summable_sigma_mul_pow_real (norm_nonneg q) hq) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]

private lemma summable_double_log_pnat {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun c : ℕ+ × ℕ+ ↦ q ^ ((c.1 : ℕ) * (c.2 : ℕ)) / (c.2 : ℂ) := by
  have hbase : Summable fun c : ℕ+ × ℕ+ ↦ ((c.2 : ℕ) : ℝ) ^ 0 * ‖q‖ ^ ((c.1 : ℕ) * (c.2 : ℕ)) :=
    summable_prod_mul_pow 0 (by simpa using hq)
  refine Summable.of_norm_bounded hbase fun c ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hc2 : (1 : ℝ) ≤ (c.2 : ℕ) := by exact_mod_cast c.2.pos
  simpa using div_le_self (pow_nonneg (norm_nonneg q) _) hc2

private lemma tsum_neg_log_one_sub_pow_eq {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ -Complex.log (1 - q ^ (m + 1)))
      (∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1)) := by
  let f : ℕ+ × ℕ+ → ℂ := fun c ↦ q ^ ((c.1 : ℕ) * (c.2 : ℕ)) / (c.2 : ℂ)
  have hf : Summable f := summable_double_log_pnat hq
  have hlog_pnat : ∀ m : ℕ+,
      HasSum (fun k : ℕ+ ↦ f (m, k)) (-Complex.log (1 - q ^ (m : ℕ))) := by
    intro m
    have hqm : ‖q ^ (m : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (PNat.ne_zero m)
    have hs := Complex.hasSum_taylorSeries_neg_log' hqm
    have hs' : HasSum (fun k : ℕ ↦ f (m, Equiv.pnatEquivNat.symm k))
        (-Complex.log (1 - q ^ (m : ℕ))) := by
      refine hs.congr_fun fun k ↦ ?_
      dsimp [f]
      have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
      rw [hval, ← pow_mul, mul_comm (m : ℕ) (k + 1)]
      push_cast
      rfl
    exact (Equiv.pnatEquivNat.symm.hasSum_iff).mp hs'
  have hm_sum : HasSum (fun m : ℕ+ ↦ -Complex.log (1 - q ^ (m : ℕ))) (∑' c : ℕ+ × ℕ+, f c) := by
    have hprod := hf.tsum_prod
    have hsumm_row : Summable fun m : ℕ+ ↦ ∑' k : ℕ+, f (m, k) := hf.prod
    have heq_row : (fun m : ℕ+ ↦ ∑' k : ℕ+, f (m, k)) =
        fun m : ℕ+ ↦ -Complex.log (1 - q ^ (m : ℕ)) := by
      ext m
      exact (hlog_pnat m).tsum_eq
    have hsum_row : Summable fun m : ℕ+ ↦ -Complex.log (1 - q ^ (m : ℕ)) := by
      simpa only [heq_row] using hsumm_row
    have heq_tsum : ∑' c : ℕ+ × ℕ+, f c = ∑' m : ℕ+, -Complex.log (1 - q ^ (m : ℕ)) := by
      rw [hprod]
      exact tsum_congr fun m ↦ (hlog_pnat m).tsum_eq
    rw [heq_tsum]
    exact hsum_row.hasSum
  have hσ_eq :
      ∑' c : ℕ+ × ℕ+, f c =
        ∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1) := by
    have hf_sig : Summable (f ∘ sigmaAntidiagonalEquivProd) :=
      sigmaAntidiagonalEquivProd.summable_iff.mpr hf
    have hsig_eq :
        ∑' c : ℕ+ × ℕ+, f c =
          ∑' p : (Σ n : ℕ+, (n : ℕ).divisorsAntidiagonal),
            (f ∘ sigmaAntidiagonalEquivProd) p :=
      (sigmaAntidiagonalEquivProd.tsum_eq f).symm
    rw [hsig_eq, hf_sig.tsum_sigma]
    have hpnat :
        (∑' n : ℕ+, ∑' x : (n : ℕ).divisorsAntidiagonal,
            (f ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
          ∑' n : ℕ+, ((ArithmeticFunction.sigma 1 n : ℂ) / (n : ℂ)) * q ^ (n : ℕ) := by
      refine tsum_congr fun n ↦ ?_
      rw [tsum_fintype, Finset.univ_eq_attach]
      have hsum_anti :
          (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach,
              (f ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
            ∑ d ∈ (n : ℕ).divisors, (d : ℂ) / ((n : ℕ) : ℂ) * q ^ (n : ℕ) := by
        have h1 :
            (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach,
                (f ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
              ∑ x ∈ (n : ℕ).divisorsAntidiagonal, q ^ (x.1 * x.2) / (x.2 : ℂ) := by
          have h1' :
              (∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach,
                  (f ∘ sigmaAntidiagonalEquivProd) ⟨n, x⟩) =
                ∑ x ∈ (n : ℕ).divisorsAntidiagonal.attach, q ^ (x.1.1 * x.1.2) / (x.1.2 : ℂ) :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [h1', Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
            (fun x ↦ q ^ (x.1 * x.2) / (x.2 : ℂ))]
        rw [h1, Nat.sum_divisorsAntidiagonal fun a b ↦ q ^ (a * b) / (b : ℂ)]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_dvd : d ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hmul : d * ((n : ℕ) / d) = (n : ℕ) := Nat.mul_div_cancel' hd_dvd
        have hnd_pos : 0 < (n : ℕ) / d := Nat.div_pos (Nat.le_of_dvd n.pos hd_dvd) hd_pos
        have hnd_ne : (((n : ℕ) / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnd_pos.ne'
        have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero n)
        have hmul_c : (d : ℂ) * (((n : ℕ) / d : ℕ) : ℂ) = ((n : ℕ) : ℂ) := by
          exact_mod_cast hmul
        rw [hmul]
        field_simp [hnd_ne, hn_ne]
        rw [← hmul_c]
        ring
      rw [hsum_anti, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
        ← ArithmeticFunction.sigma_one_apply]
    rw [hpnat, tsum_pnat_eq_tsum_succ
      (f := fun k : ℕ ↦ ((ArithmeticFunction.sigma 1 k : ℂ) / (k : ℂ)) * q ^ k)]
  rw [hσ_eq] at hm_sum
  have hnat := (Equiv.pnatEquivNat.symm.hasSum_iff).mpr hm_sum
  refine hnat.congr_fun fun m ↦ ?_
  rfl

/-- Analytic Euler product with arbitrary complex exponent `-z` on the unit disc `‖q‖ < 1`:
`∏' m, (1 - q^(m+1))^{-z} = exp(z * ∑' n, (σ(n+1)/(n+1)) * q^(n+1))`. -/
theorem tprod_one_sub_pow_cpow_hasProd_exp (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ (-z))
      (Complex.exp (z * ∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1))) := by
  have hs := tsum_neg_log_one_sub_pow_eq hq
  have htend :
      Filter.Tendsto
        (fun s : Finset ℕ ↦
          Complex.exp (z * ∑ m ∈ s, -Complex.log (1 - q ^ (m + 1))))
        Filter.atTop
        (𝓝 (Complex.exp (z * ∑' n : ℕ,
          ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((continuous_const_mul z).continuousAt.tendsto.comp hs)
  rw [HasProd]
  refine htend.congr fun s ↦ ?_
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  have hne : 1 - q ^ (m + 1) ≠ 0 := by
    intro h0
    have h1 : q ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hqm
    exact lt_irrefl _ hqm
  rw [Complex.cpow_def_of_ne_zero hne]
  congr 1
  ring

/-- Analytic Euler product (Section 3.4, Eq (20), L853) on the unit disc `‖q‖ < 1`:
$\prod_{m=1}^{\infty} (1 - q^m) = \exp\left(-\sum_{n=1}^{\infty} \sigma(n) \frac{q^n}{n}\right)$. -/
theorem eulerProd_hasProd_exp_tsum_sigma {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1))
      (Complex.exp (-∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1))) := by
  have hp := tprod_one_sub_pow_cpow_hasProd_exp (-1 : ℂ) hq
  simpa using hp

/-- `tprod` form of `eulerProd_hasProd_exp_tsum_sigma` for `‖q‖ < 1`. -/
theorem eulerProd_eq_exp_tsum_sigma {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1))) =
      Complex.exp
        (-∑' n : ℕ, ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1)) :=
  (eulerProd_hasProd_exp_tsum_sigma hq).tprod_eq

private lemma ofScalars_sigma_radius_ge_one (z : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun k : ℕ ↦ z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ))).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
  have hr_nn : r.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hr
    simpa using this
  have hsum : Summable fun k : ℕ ↦
      ‖FormalMultilinearSeries.ofScalars ℂ
          (fun m : ℕ ↦ z * (ArithmeticFunction.sigma 1 (m + 1) : ℂ)) k‖ * r.toReal ^ k := by
    simp_rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, Complex.norm_natCast]
    simpa [mul_assoc] using (summable_sigma_mul_pow_real ENNReal.toReal_nonneg hr_nn).mul_left ‖z‖
  rw [← ENNReal.ofReal_toReal hr_ne, ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
  exact FormalMultilinearSeries.le_radius_of_summable _ hsum

private lemma ofScalars_sigma_div_radius_ge_one (z : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun k : ℕ ↦ if k = 0 then (0 : ℂ)
        else z * ((ArithmeticFunction.sigma 1 k : ℂ) / (k : ℂ)))).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne : r ≠ ⊤ := ne_top_of_lt hr
  have hr_nn : r.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hr
    simpa using this
  have hsum : Summable fun k : ℕ ↦
      ‖FormalMultilinearSeries.ofScalars ℂ
          (fun m : ℕ ↦ if m = 0 then (0 : ℂ)
            else z * ((ArithmeticFunction.sigma 1 m : ℂ) / (m : ℂ))) k‖ * r.toReal ^ k := by
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    rw [← summable_nat_add_iff 1]
    have hbd :
        Summable fun k : ℕ ↦ ‖z‖ * ((ArithmeticFunction.sigma 1 (k + 1) : ℝ) * r.toReal ^ k) :=
      (summable_sigma_mul_pow_real ENNReal.toReal_nonneg hr_nn).mul_left ‖z‖
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbd
    simp only [Nat.succ_ne_zero, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast]
    have h1 : (ArithmeticFunction.sigma 1 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        (ArithmeticFunction.sigma 1 (k + 1) : ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)
    have h2 : r.toReal ^ (k + 1) ≤ r.toReal ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg ENNReal.toReal_nonneg k) hr_nn.le
    calc
      ‖z‖ * ((ArithmeticFunction.sigma 1 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) * r.toReal ^ (k + 1)
          ≤ ‖z‖ * (ArithmeticFunction.sigma 1 (k + 1) : ℝ) * r.toReal ^ (k + 1) := by gcongr
      _ ≤ ‖z‖ * (ArithmeticFunction.sigma 1 (k + 1) : ℝ) * r.toReal ^ k := by gcongr
      _ = ‖z‖ * ((ArithmeticFunction.sigma 1 (k + 1) : ℝ) * r.toReal ^ k) := by ring
  rw [← ENNReal.ofReal_toReal hr_ne, ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
  exact FormalMultilinearSeries.le_radius_of_summable _ hsum

private lemma iteratedDeriv_zero_eq_factorial_of_hasFPowerSeriesOnBall
    {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞} (_hr : 0 < r)
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  have han : AnalyticAt ℂ f 0 := hf.analyticAt
  have heq :
      FormalMultilinearSeries.ofScalars ℂ (fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)) =
        FormalMultilinearSeries.ofScalars ℂ c :=
    han.hasFPowerSeriesAt.eq_formalMultilinearSeries hf.hasFPowerSeriesAt
  have hfun :=
    FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ) heq
  have hn := congrFun hfun n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_eq_iff hfac).mp hn |>.trans (mul_comm _ _)

/-- Analytic D'Arcais generating series identity on the unit disc `‖q‖ < 1` (Section 3.4, Eq (21),
L858): $\sum_{n=0}^{\infty} P_n^{\sigma}(z) q^n = \exp(z \sum_{n=1}^{\infty} \sigma(n) q^n / n)$. -/
theorem dArcais_hasSum_exp_tsum_sigma (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.dArcais ℂ n).eval z * q ^ n)
      (Complex.exp (z * ∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1))) := by
  let b : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else z * ((ArithmeticFunction.sigma 1 k : ℂ) / (k : ℂ))
  let L : ℂ → ℂ := fun w ↦ ∑' k : ℕ, b k * w ^ k
  let M : ℂ → ℂ := fun w ↦ ∑' k : ℕ, (z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ)) * w ^ k
  let F : ℂ → ℂ := fun w ↦ Complex.exp (L w)
  have hL_eq : ∀ w : ℂ, ‖w‖ < 1 →
      L w = z * ∑' n : ℕ,
        ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1) := by
    intro w hw
    have hs : Summable fun k : ℕ ↦ b k * w ^ k := by
      rw [← summable_nat_add_iff 1]
      simpa [b, mul_assoc] using (summable_sigma_div_mul_pow hw).mul_left z
    dsimp [L]
    rw [hs.tsum_eq_zero_add]
    have hb0 : b 0 = 0 := by simp [b]
    rw [hb0, zero_mul, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp [b, mul_assoc]
  have hL_ps : HasFPowerSeriesOnBall L (FormalMultilinearSeries.ofScalars ℂ b) 0 1 := by
    have hps := (FormalMultilinearSeries.ofScalars ℂ b).hasFPowerSeriesOnBall
      (lt_of_lt_of_le zero_lt_one (ofScalars_sigma_div_radius_ge_one z))
    have hL_sum : L = (FormalMultilinearSeries.ofScalars ℂ b).sum := by
      ext w
      simp [L, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
    rw [← hL_sum] at hps
    exact hps.mono zero_lt_one (ofScalars_sigma_div_radius_ge_one z)
  have hM_ps :
      HasFPowerSeriesOnBall M
        (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ)))
        0 1 := by
    have hps := (FormalMultilinearSeries.ofScalars ℂ
      (fun k ↦ z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ))).hasFPowerSeriesOnBall
      (lt_of_lt_of_le zero_lt_one (ofScalars_sigma_radius_ge_one z))
    have hM_sum : M = (FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ))).sum := by
      ext w
      simp [M, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
    rw [← hM_sum] at hps
    exact hps.mono zero_lt_one (ofScalars_sigma_radius_ge_one z)
  have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (M w) w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    let R : ℝ := (‖w‖ + 1) / 2
    have hR₀ : 0 < R := by dsimp [R]; linarith [norm_nonneg w]
    have hR₁ : R < 1 := by dsimp [R]; linarith
    have hwR : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    let g : ℕ → ℂ → ℂ := fun k y ↦ b k * y ^ k
    let g' : ℕ → ℂ → ℂ := fun k y ↦
      if k = 0 then 0 else (z * (ArithmeticFunction.sigma 1 k : ℂ)) * y ^ (k - 1)
    let u : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else ‖z‖ * (ArithmeticFunction.sigma 1 k : ℝ) * R ^ (k - 1)
    have hu : Summable u := by
      rw [← summable_nat_add_iff 1]
      simpa [u, mul_assoc] using (summable_sigma_mul_pow_real hR₀.le hR₁).mul_left ‖z‖
    have hg : ∀ k y, y ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k y) y := by
      intro k y _
      cases k with
      | zero =>
        simp only [g, g', b, ↓reduceIte, zero_mul]
        exact hasDerivAt_const y 0
      | succ m =>
        simp only [g, g', b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hd := (hasDerivAt_pow (m + 1) y).const_mul
          (z * ((ArithmeticFunction.sigma 1 (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)))
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        convert hd using 1
        rw [Nat.add_sub_cancel]
        field_simp [hm1]
    have hg' : ∀ k y, y ∈ Metric.ball (0 : ℂ) R → ‖g' k y‖ ≤ u k := by
      intro k y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      cases k with
      | zero => simp [g', u]
      | succ m =>
        simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow,
          Complex.norm_natCast]
        have hpow : ‖y‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg y) hy.le m
        have h1 : ‖z‖ * (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * ‖y‖ ^ m ≤
            ‖z‖ * (ArithmeticFunction.sigma 1 (m + 1) : ℝ) * R ^ m := by gcongr
        simpa [mul_assoc] using h1
    have hg0 : Summable fun k ↦ g k 0 := by
      have hzero : (fun k : ℕ ↦ g k 0) = 0 := by
        ext k
        cases k <;> simp [g, b]
      rw [hzero]
      exact summable_zero
    have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR₀) hg0 hwR
    have hM_sum : ∑' k, g' k w = M w := by
      have hs' : Summable fun k ↦ g' k w := by
        refine Summable.of_norm_bounded hu fun k ↦ hg' k w hwR
      rw [hs'.tsum_eq_zero_add]
      have hg'0 : g' 0 w = 0 := by simp [g']
      rw [hg'0, zero_add]
      rfl
    rwa [hM_sum] at hd
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := by
    have hL_diff : DifferentiableOn ℂ L (Metric.ball (0 : ℂ) 1) := by
      have he : Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = Metric.ball (0 : ℂ) 1 := by
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa [he] using hL_ps.differentiableOn
    exact Complex.differentiable_exp.comp_differentiableOn hL_diff
  have hF_an0 : AnalyticAt ℂ F 0 := hL_ps.analyticAt.cexp'
  have hM_an0 : AnalyticAt ℂ M 0 := hM_ps.analyticAt
  have hF_deriv_eq : deriv F =ᶠ[𝓝 0] M * F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    exact ((hL_deriv w hw).cexp).deriv.trans (mul_comm _ _)
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  have hc_eval : ∀ n : ℕ, c n = (Polynomial.dArcais ℂ n).eval z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        have hL0 : L 0 = 0 := by
          have hb0 : ∀ k : ℕ, b k * (0 : ℂ) ^ k = 0 := fun k ↦ by cases k <;> simp [b]
          dsimp [L]
          simp_rw [hb0]
          exact tsum_zero
        simp [c, F, hL0]
      | succ m =>
        have hcd_M : ContDiffAt ℂ m M 0 := hM_an0.contDiffAt
        have hcd_F : ContDiffAt ℂ m F 0 := hF_an0.contDiffAt
        have hiter :
            iteratedDeriv (m + 1) F 0 =
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℂ) * iteratedDeriv k M 0 * iteratedDeriv (m - k) F 0 := by
          rw [iteratedDeriv_succ', hF_deriv_eq.iteratedDeriv_eq m, iteratedDeriv_mul hcd_M hcd_F]
        have hM_iter : ∀ k : ℕ,
            iteratedDeriv k M 0 =
              (k.factorial : ℂ) * (z * (ArithmeticFunction.sigma 1 (k + 1) : ℂ)) :=
          iteratedDeriv_zero_eq_factorial_of_hasFPowerSeriesOnBall zero_lt_one hM_ps
        have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        dsimp [c]
        rw [hiter, Finset.sum_div, Polynomial.eval_dArcais_of_one_le (Nat.succ_pos m) z]
        have hreidx :
            ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℂ) * iteratedDeriv k M 0 * iteratedDeriv (m - k) F 0 /
                  ((m + 1).factorial : ℂ) =
              ∑ k ∈ Finset.Icc 1 (m + 1),
                (z / ((m + 1 : ℕ) : ℂ)) *
                  ((ArithmeticFunction.sigma 1 k : ℂ) *
                    (Polynomial.dArcais ℂ (m + 1 - k)).eval z) := by
          have himg : (Finset.range (m + 1)).image (· + 1) = Finset.Icc 1 (m + 1) := by
            ext k
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
            constructor
            · rintro ⟨a, ha, rfl⟩
              omega
            · intro hk
              exact ⟨k - 1, by omega, by omega⟩
          rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < m + 1 := Finset.mem_range.mp hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk_lt
          have hsub : m + 1 - (k + 1) = m - k := by omega
          have hih : iteratedDeriv (m - k) F 0 / ((m - k).factorial : ℂ) =
              (Polynomial.dArcais ℂ (m - k)).eval z := ih (m - k) (by omega)
          rw [hM_iter k, hsub, ← hih]
          have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
              (m.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
          have hmk_fac : ((m - k).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
          have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp [hm1_ne, hmf, hmk_fac]
          calc
            (m.choose k : ℂ) * (k.factorial : ℂ) * z * iteratedDeriv (m - k) F 0 *
                ((m - k).factorial : ℂ)
                = ((m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ)) *
                    (z * iteratedDeriv (m - k) F 0) := by ring
            _ = z * iteratedDeriv (m - k) F 0 * (m.factorial : ℂ) := by rw [hch]; ring
        rw [hreidx, Finset.mul_sum]
  let R : ℝ≥0 := ⟨(‖q‖ + 1) / 2, by positivity⟩
  have hR_pos : 0 < R := by change 0 < (‖q‖ + 1) / 2; positivity
  have hR_lt1 : (R : ℝ) < 1 := by change (‖q‖ + 1) / 2 < 1; linarith
  have hcl : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hR_lt1
  have hps_ball := (hF_diff.mono hcl).hasFPowerSeriesOnBall hR_pos
  have heq_ps : cauchyPowerSeries F 0 R = FormalMultilinearSeries.ofScalars ℂ c :=
    hps_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hF_an0.hasFPowerSeriesAt
  rw [heq_ps] at hps_ball
  have hq_mem : q ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    change ‖q‖ < (‖q‖ + 1) / 2
    linarith
  have hsum := hps_ball.hasSum hq_mem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hc_eval] at hsum
  dsimp [F] at hsum
  rw [zero_add] at hsum
  rwa [← hL_eq q hq]

/-- Analytic D'Arcais generating identity (Section 3.4, Eq (21), and outer equality of Eq (`ON`)):
for all `z : ℂ` and `‖q‖ < 1`,
`∏' m, (1 - q ^ (m + 1)) ^ (-z) = ∑' n, (Polynomial.dArcais ℂ n).eval z * q ^ n`. -/
theorem tprod_one_sub_pow_cpow_eq_tsum_dArcais (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) ^ (-z)) =
      ∑' n : ℕ, (Polynomial.dArcais ℂ n).eval z * q ^ n :=
  ((tprod_one_sub_pow_cpow_hasProd_exp z hq).tprod_eq).trans
    (dArcais_hasSum_exp_tsum_sigma z hq).tsum_eq.symm

/-- Integer-exponent Fourier expansion for `∏' m, (1 - q ^ (m + 1)) ^ r` on `‖q‖ < 1`:
`HasSum (fun n ↦ (etaPowerCoeff r n : ℂ) * q ^ n) ((∏' m, (1 - q ^ (m + 1))) ^ r)`. -/
theorem tprod_one_sub_pow_zpow_hasSum (r : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (etaPowerCoeff r n : ℂ) * q ^ n)
      ((∏' m : ℕ, (1 - q ^ (m + 1))) ^ r) := by
  have hsum := dArcais_hasSum_exp_tsum_sigma (-r : ℂ) hq
  have hprod :
      (∏' m : ℕ, (1 - q ^ (m + 1))) ^ r =
        Complex.exp ((-r : ℂ) * ∑' n : ℕ,
          ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ)) * q ^ (n + 1)) := by
    rw [eulerProd_eq_exp_tsum_sigma hq, ← Complex.exp_int_mul]
    congr 1
    ring
  have hcoeff : ∀ n : ℕ, (Polynomial.dArcais ℂ n).eval (-r : ℂ) = (etaPowerCoeff r n : ℂ) := by
    intro n
    have hmap := Polynomial.map_dArcais (algebraMap ℚ ℂ) n
    have hq_val := congrArg (algebraMap ℚ ℂ) (dArcais_eval_neg_int r n)
    have hhom :
        ((Polynomial.dArcais ℚ n).map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ (-r : ℚ)) =
          algebraMap ℚ ℂ ((Polynomial.dArcais ℚ n).eval (-r : ℚ)) := by
      rw [Polynomial.eval_map_apply]
    rw [hmap] at hhom
    simpa [hhom] using hhom.trans hq_val
  rw [← hprod] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [hcoeff n]

/-- Factorwise integer-exponent Euler-product expansion for `∏' m, (1 - q ^ (m + 1)) ^ r` on
`‖q‖ < 1` (Introduction Eq (`eq:1`)):
`∏' m, (1 - q ^ (m + 1)) ^ r = ∑' n, a_n(r) * q ^ n`. -/
theorem tprod_one_sub_pow_zpow_eq_tsum (r : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - q ^ (m + 1)) ^ r) = ∑' n : ℕ, (etaPowerCoeff r n : ℂ) * q ^ n := by
  have hid := tprod_one_sub_pow_cpow_eq_tsum_dArcais (-r : ℂ) hq
  have hprod :
      (∏' m : ℕ, (1 - q ^ (m + 1)) ^ r) = ∏' m : ℕ, (1 - q ^ (m + 1)) ^ (-(-r : ℂ)) := by
    refine tprod_congr fun m ↦ ?_
    rw [neg_neg, Complex.cpow_intCast]
  have hsum :
      (∑' n : ℕ, (Polynomial.dArcais ℂ n).eval (-r : ℂ) * q ^ n) =
        ∑' n : ℕ, (etaPowerCoeff r n : ℂ) * q ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hmap := Polynomial.map_dArcais (algebraMap ℚ ℂ) n
    have hq_val := congrArg (algebraMap ℚ ℂ) (dArcais_eval_neg_int r n)
    have hhom :
        ((Polynomial.dArcais ℚ n).map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ (-r : ℚ)) =
          algebraMap ℚ ℂ ((Polynomial.dArcais ℚ n).eval (-r : ℚ)) := by
      rw [Polynomial.eval_map_apply]
    rw [hmap] at hhom
    have hcoeff : (Polynomial.dArcais ℂ n).eval (-r : ℂ) = (etaPowerCoeff r n : ℂ) := by
      simpa [hhom] using hhom.trans hq_val
    rw [hcoeff]
  exact hprod.trans (hid.trans hsum)

/-- Dedekind $\eta$-power $q$-expansion identity (Introduction Eq (`eq:1`)) on the upper half-plane
for `0 < τ.im` and `r : ℤ`, with $q = e^{2\pi i \tau}$:
`η τ ^ r = cexp (r * (2 * π * I * τ / 24)) * ∑' n, a_n(r) * q ^ n`. -/
theorem eta_zpow_eq_cexp_mul_tsum (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ^ r =
      Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) *
        ∑' n : ℕ, (etaPowerCoeff r n : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ n := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_zpow, ← Complex.exp_int_mul,
    (tprod_one_sub_pow_zpow_hasSum r hq).tsum_eq]

/-- Dedekind $\eta$-power product identity (Introduction Eq (`eq:1`)) on the upper half-plane
for `0 < τ.im` and `r : ℤ`, with $q = e^{2\pi i \tau}$:
`η τ ^ r = cexp (r * (2 * π * I * τ / 24)) * ∏' m, (1 - q ^ (m + 1)) ^ r`. -/
theorem eta_zpow_eq_cexp_mul_tprod_zpow (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ^ r =
      Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) *
        ∏' m : ℕ, (1 - (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ (m + 1)) ^ r := by
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [eta_zpow_eq_cexp_mul_tsum r hτ, tprod_one_sub_pow_zpow_eq_tsum r hq]

/-- `HasSum` version of `eta_zpow_eq_cexp_mul_tsum` (Eq (`eq:1`)) for `0 < τ.im` and `r : ℤ`. -/
theorem eta_zpow_hasSum (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) *
          ((etaPowerCoeff r n : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ n))
      (ModularForm.eta τ ^ r) := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hs := (tprod_one_sub_pow_zpow_hasSum r hq).mul_left
    (Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)))
  have hmul :
      Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) *
          (∏' m : ℕ, (1 - q ^ (m + 1))) ^ r =
        ModularForm.eta τ ^ r := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_zpow, ← Complex.exp_int_mul]
  rw [hmul] at hs
  exact hs

/-- Eq (`ON`) outer equality for integer `r : ℤ` and `0 < τ.im`:
$q^{r/24} \eta(\tau)^{-r} = \sum_{n=0}^{\infty} P_n^{\sigma}(r) q^n$. -/
theorem eta_zpow_neg_eq_tsum_dArcais (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * τ / 24)) * ModularForm.eta τ ^ (-r) =
      ∑' n : ℕ,
        (Polynomial.dArcais ℂ n).eval (r : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ n := by
  rw [eta_zpow_eq_cexp_mul_tsum (-r) hτ, ← mul_assoc, ← Complex.exp_add]
  have h0 :
      (r : ℂ) * (2 * Real.pi * Complex.I * τ / 24) +
        ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I * τ / 24) = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, one_mul]
  refine tsum_congr fun n ↦ ?_
  have hmap := Polynomial.map_dArcais (algebraMap ℚ ℂ) n
  have hq_val := congrArg (algebraMap ℚ ℂ) (dArcais_eval_neg_int (-r) n)
  push_cast at hq_val
  rw [neg_neg] at hq_val
  have hhom :
      ((Polynomial.dArcais ℚ n).map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ (r : ℚ)) =
        algebraMap ℚ ℂ ((Polynomial.dArcais ℚ n).eval (r : ℚ)) := by
    rw [Polynomial.eval_map_apply]
  rw [hmap] at hhom
  have hcoeff : (Polynomial.dArcais ℂ n).eval (r : ℂ) = (etaPowerCoeff (-r) n : ℂ) := by
    simpa [hhom] using hhom.trans hq_val
  rw [hcoeff]

/-- Exact identification of Ramanujan's $\tau$-function with Fourier coefficients of
$\eta(\tau)^{24}$ (Section 3.4, L862): `ModularForm.ramanujanTau (n + 1) = etaPowerCoeff 24 n`. -/
theorem ramanujanTau_succ_eq_etaPowerCoeff (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) = etaPowerCoeff 24 n := by
  let a : ℕ → ℂ := fun k ↦ ((etaPowerCoeff 24 k - ModularForm.ramanujanTau (k + 1) : ℤ) : ℂ)
  let f : ℂ → ℂ := fun q ↦ ∑' k : ℕ, a k * q ^ k
  have hdisc_sum : ∀ τ : ℍ,
      HasSum (fun k : ℕ ↦ (etaPowerCoeff 24 k : ℂ) * (Function.Periodic.qParam 1 (τ : ℂ)) ^ (k + 1))
        (ModularForm.discriminant τ) := by
    intro τ
    let q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
    have hq_norm : ‖q‖ < 1 := by
      simpa [q, Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hm : Multipliable fun m : ℕ ↦ 1 - ModularForm.eta_q m (τ : ℂ) := by
      simpa [ModularForm.eta_q_eq_pow, q, Function.Periodic.qParam] using
        TauCeti.multipliable_one_sub_pow_mul hq_norm (1 : ℂ)
    have htprod :
        ∏' m : ℕ, (1 - ModularForm.eta_q m (τ : ℂ)) ^ 24 =
          (∏' m : ℕ, (1 - q ^ (m + 1))) ^ (24 : ℤ) := by
      rw [hm.tprod_pow 24]
      simp [ModularForm.eta_q_eq_pow, q, Function.Periodic.qParam]
    have hs := (tprod_one_sub_pow_zpow_hasSum 24 hq_norm).mul_left q
    rw [ModularForm.discriminant_eq_q_prod τ, htprod]
    refine hs.congr_fun fun k ↦ ?_
    rw [pow_succ']
    ring
  have htau_sum : ∀ τ : ℍ,
      HasSum (fun k : ℕ ↦ (ModularForm.ramanujanTau (k + 1) : ℂ) *
          (Function.Periodic.qParam 1 (τ : ℂ)) ^ (k + 1))
        (ModularForm.discriminant τ) := by
    intro τ
    have h0 := ModularForm.hasSum_ramanujanTau_qParam τ
    have hs0 := (hasSum_nat_add_iff' 1).mpr (by simpa only [smul_eq_mul] using h0)
    rw [Finset.sum_range_one, ModularForm.ramanujanTau_zero, Int.cast_zero, zero_mul,
      sub_zero] at hs0
    exact hs0
  have hf_zero : ∀ y : ℝ, 0 < y →
      f (Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (y : ℂ)))) = 0 := by
    intro y hy
    let τ : ℍ := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
    let q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have hdiff := (hdisc_sum τ).sub (htau_sum τ)
    rw [sub_self] at hdiff
    have hdiff' := hdiff.mul_left q⁻¹
    rw [mul_zero] at hdiff'
    have heq_f : f q = 0 := by
      dsimp [f]
      rw [← hdiff'.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      dsimp [a]
      rw [pow_succ']
      field_simp [hq_ne]
      push_cast
      ring
    simpa [q, τ, Function.Periodic.qParam] using heq_f
  let τ₀ : ℍ := ⟨Complex.I / 2, by norm_num⟩
  let q₀ : ℂ := Function.Periodic.qParam 1 (τ₀ : ℂ)
  have hq₀_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq₀_lt1 : ‖q₀‖ < 1 := by
    simpa [q₀, Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ₀
  have hsum_a : Summable fun k : ℕ ↦ ‖a k‖ * ‖q₀‖ ^ k := by
    have hs1 : Summable fun k : ℕ ↦ ‖(etaPowerCoeff 24 k : ℂ) * q₀ ^ k‖ :=
      ((tprod_one_sub_pow_zpow_hasSum 24 hq₀_lt1).summable).norm
    have hs2 : Summable fun k : ℕ ↦ ‖(ModularForm.ramanujanTau (k + 1) : ℂ) * q₀ ^ k‖ := by
      have ht := (((htau_sum τ₀).mul_left q₀⁻¹).summable).norm
      refine ht.congr fun k ↦ ?_
      change ‖q₀⁻¹ * ((ModularForm.ramanujanTau (k + 1) : ℂ) * q₀ ^ (k + 1))‖ =
        ‖(ModularForm.ramanujanTau (k + 1) : ℂ) * q₀ ^ k‖
      simp only [norm_mul, norm_inv, norm_pow]
      rw [pow_succ']
      field_simp [hq₀_pos.ne']
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hs1.add hs2)
    have htri : ‖a k‖ ≤ ‖(etaPowerCoeff 24 k : ℂ)‖ + ‖(ModularForm.ramanujanTau (k + 1) : ℂ)‖ := by
      dsimp [a]
      push_cast
      exact norm_sub_le _ _
    have hmul : ‖a k‖ * ‖q₀‖ ^ k ≤
        ‖(etaPowerCoeff 24 k : ℂ) * q₀ ^ k‖ +
          ‖(ModularForm.ramanujanTau (k + 1) : ℂ) * q₀ ^ k‖ := by
      rw [norm_mul, norm_mul, norm_pow]
      nlinarith [pow_nonneg (norm_nonneg q₀) k]
    exact hmul
  have hr_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hq₀_pos) ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg q₀)]
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum_a
  have hps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0
      (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    have hps' := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hr_pos
    have hf_sum : f = (FormalMultilinearSeries.ofScalars ℂ a).sum := by
      ext w
      simp [f, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
    rwa [← hf_sum] at hps'
  have han0 : AnalyticAt ℂ f 0 := hps.analyticAt
  have hfreq : ∃ᶠ q in 𝓝[≠] (0 : ℂ), f q = 0 := by
    let seq : ℕ → ℂ := fun k ↦ Complex.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) : ℝ))
    have htend : Filter.Tendsto seq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
      · have hre : Filter.Tendsto (fun k : ℕ ↦ -(2 * Real.pi * ((k + 1 : ℕ) : ℝ)))
            Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_)
        · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (Real.tendsto_exp_atBot.comp hre)).congr fun k ↦ by simp [seq]
        · obtain ⟨N, hN⟩ := exists_nat_gt (M / (2 * Real.pi))
          refine ⟨N, fun k hk ↦ ?_⟩
          have h1 : M / (2 * Real.pi) < ((k + 1 : ℕ) : ℝ) := by
            have hk_lt : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            push_cast
            linarith
          have h2pi : 0 < 2 * Real.pi := by positivity
          have := (div_lt_iff₀' h2pi).mp h1
          exact this.le
      · exact Filter.Eventually.of_forall fun k ↦ Complex.exp_ne_zero _
    refine htend.frequently (Filter.Frequently.of_forall fun k ↦ ?_)
    have heq :
        seq k =
          Complex.exp (2 * Real.pi * Complex.I * (Complex.I * (((k + 1 : ℕ) : ℝ) : ℂ))) := by
      dsimp [seq]
      congr 1
      push_cast
      calc
        -(2 * (Real.pi : ℂ) * ((k : ℂ) + 1))
            = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * ((k : ℂ) + 1) := by
              rw [Complex.I_mul_I]; ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((k : ℂ) + 1)) := by ring
    rw [heq]
    exact hf_zero ((k + 1 : ℕ) : ℝ) (by positivity)
  have hev : f =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
    (han0.frequently_zero_iff_eventually_zero).mp hfreq
  have hfn := iteratedDeriv_zero_eq_factorial_of_hasFPowerSeriesOnBall hr_pos hps n
  have hderiv0 : iteratedDeriv n f 0 = 0 := by
    rw [hev.iteratedDeriv_eq n]
    simp
  rw [hderiv0] at hfn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have han : a n = 0 := (mul_eq_zero.mp hfn.symm).resolve_left hfac
  have hint : etaPowerCoeff 24 n - ModularForm.ramanujanTau (n + 1) = 0 := by
    exact Int.cast_injective (α := ℂ) (by simpa [a] using han)
  exact (sub_eq_zero.mp hint).symm

/-- Exact identification of Ramanujan's $\tau$-function with `etaPowerCoeff 24 (n - 1)` for `1 ≤ n`
(Section 3.4, L862): $\tau(n) = a_{n-1}(24)$. -/
theorem ramanujanTau_eq_etaPowerCoeff {n : ℕ} (hn : 1 ≤ n) :
    ModularForm.ramanujanTau n = etaPowerCoeff 24 (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using ramanujanTau_succ_eq_etaPowerCoeff m

/-- Exact identification of Ramanujan's $\tau$-function with D'Arcais polynomials at `-24`
(Section 3.4, L862): $\tau(n) = P_{n-1}^{\sigma}(-24)$ for `1 ≤ n`. -/
theorem ramanujanTau_eq_eval_dArcais {n : ℕ} (hn : 1 ≤ n) :
    (ModularForm.ramanujanTau n : ℚ) = (Polynomial.dArcais ℚ (n - 1)).eval (-24 : ℚ) := by
  rw [ramanujanTau_eq_etaPowerCoeff hn, ← dArcais_eval_neg_int 24 (n - 1)]
  norm_num

/-- Equivalence between Lehmer's conjecture and non-vanishing of `etaPowerCoeff 24 n` (`L863`). -/
theorem lehmerTauConjecture_iff_etaPowerCoeff :
    ModularForm.LehmerTauConjecture ↔ ∀ n : ℕ, etaPowerCoeff 24 n ≠ 0 := by
  rw [ModularForm.lehmerTauConjecture_def]
  constructor
  · intro h n
    rw [← ramanujanTau_succ_eq_etaPowerCoeff n]
    exact h (n + 1) (Nat.succ_pos n)
  · intro h n hn
    rw [ramanujanTau_eq_etaPowerCoeff hn]
    exact h (n - 1)

/-- Equivalence between Lehmer's conjecture and non-vanishing of `P_n^σ(-24)` (`L863`). -/
theorem lehmerTauConjecture_iff_dArcais :
    ModularForm.LehmerTauConjecture ↔ ∀ n : ℕ, (Polynomial.dArcais ℚ n).eval (-24 : ℚ) ≠ 0 := by
  rw [lehmerTauConjecture_iff_etaPowerCoeff]
  refine forall_congr' fun n ↦ ?_
  have heq : (Polynomial.dArcais ℚ n).eval (-24 : ℚ) = (etaPowerCoeff 24 n : ℚ) := by
    simpa using dArcais_eval_neg_int 24 n
  rw [heq, ne_eq, ne_eq, Int.cast_eq_zero]

end AnalyticIdentities

end Papers.arxiv_2101_04654
