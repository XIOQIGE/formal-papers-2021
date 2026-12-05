module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.NumberTheory.SumPrimePow

/-!
# Core Notation, Densities, and Mertens Estimates for Unit Fractions

This module establishes the foundational definitions, reciprocal-sum identities, natural and
logarithmic density APIs, extremal unit-fraction-avoiding reciprocal sum function, and quantitative
prime-power and prime Mertens estimates under standard Lean axioms for `arXiv:2112.03726v2`.

## Main declarations

- **Reciprocal sums**: `Papers.arxiv_2112_03726.recSum`, `recSum_def`, `recSum_empty`,
  `recSum_singleton`, `recSum_insert`, `recSum_union`, `recSum_biUnion`, `recSum_sdiff`,
  `recSum_erase`, `recSum_nonneg`, `recSum_eq_zero_iff`, `recSum_pos_iff`, `recSum_mono`,
  `recSum_strictMono`, `cast_recSum`, `card_div_le_recSum`, `recSum_two_three_six`.
- **Exact prime-power divisor subsets and weighted sums**:
  `Papers.arxiv_2112_03726.exactDivSub`, `Papers.arxiv_2112_03726.primePowersIn`,
  `Papers.arxiv_2112_03726.recSumAt`, prime-valuation characterizations, factorization product
  and $\omega(n)$-counting bijections, `lcm_eq_lcm_primePowersIn`, pruning removal lemmas, and
  double-counting identity `sum_recSumAt_div_eq_sum_omega_div`.
- **Natural and logarithmic densities**:
  `Papers.arxiv_2112_03726.upperNaturalDensity_pos_of_hasAsymptoticDensity_pos` and finite-union
  subadditivity `upperNaturalDensity_biUnion_le` (on canonical
  `ProbabilityTheory.lowerAsymptoticDensity`, `Dynamics.upperNaturalDensity`, and
  `ProbabilityTheory.HasAsymptoticDensity`), `Papers.arxiv_2112_03726.prefixRecSum`,
  `Papers.arxiv_2112_03726.lowerLogarithmicDensity`,
  `Papers.arxiv_2112_03726.upperLogarithmicDensity`, and
  `upperLogarithmicDensity_le_upperNaturalDensity`.
- **Extremal unit-fraction-avoiding reciprocal sum**:
  `Papers.arxiv_2112_03726.HasUnitFracSubset`, `Papers.arxiv_2112_03726.maxUnitFracAvoid`,
  attainment `exists_mem_eq_maxUnitFracAvoid`, monotonicity, and small-value evaluations.
- **Mertens estimates**:
  `Papers.arxiv_2112_03726.exists_abs_sum_primePow_inv_sub_log_log_sub_le`,
  `Papers.arxiv_2112_03726.sum_primePow_inv_Ioc_le`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_Ioc_le`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_le`,
  `Papers.arxiv_2112_03726.eventually_sum_primePow_inv_le`,
  `Papers.arxiv_2112_03726.exists_prod_prime_one_sub_inv_asymp`,
  `Papers.arxiv_2112_03726.exists_prod_prime_Icc_one_sub_asymp`, and
  `Papers.arxiv_2112_03726.exists_prod_prime_Ioc_one_sub_asymp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 65–76: natural densities $\underline{d}(A), \overline{d}(A)$, logarithmic densities
  $\underline{\delta}(A), \overline{\delta}(A)$, and $\overline{\delta}(A) \le \overline{d}(A)$.
- Line 82 and line 588: extremal unit-fraction-avoiding reciprocal sum $\lambda(N)$.
- Lines 102–121: $R(A)$, $A_q$, $\mathcal{Q}_A$, and $R(A; q)$.
- Lines 125–132: prime-power reciprocal sum estimate and
  prime Euler-product asymptotic bound.

## Formalization Notes

None.
-/

public section
open Filter Finset
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2112_03726

/-! ### Part 1: Reciprocal sum $R(A)$ -/
section RecSum
/-- The rational reciprocal sum $R(A) = \sum_{n \in A} \frac{1}{n}$ of a finite set $A \subseteq
\mathbb{N}$ (with $1 / 0 = 0$ in $\mathbb{Q}$). -/
def recSum (A : Finset ℕ) : ℚ := ∑ n ∈ A, (1 / (n : ℚ))
/-- Defining equation for `recSum`. -/
lemma recSum_def (A : Finset ℕ) : recSum A = ∑ n ∈ A, (1 / (n : ℚ)) :=
  by rfl
/-- The reciprocal sum of the empty set is $0$. -/
@[simp, grind =] lemma recSum_empty : recSum ∅ = 0 := by simp [recSum_def]
/-- The reciprocal sum of a singleton $\{n\}$ equals $1 / n$ in $\mathbb{Q}$. -/
@[simp, grind =] lemma recSum_singleton (n : ℕ) : recSum {n} = 1 / (n : ℚ) := by simp [recSum_def]
/-- Inserting a fresh element $a \notin A$ adds $1 / a$ to `recSum A`. -/
lemma recSum_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) :
    recSum (insert a A) = 1 / (a : ℚ) + recSum A := Finset.sum_insert ha
/-- Additivity of `recSum` across disjoint finite sets. -/
lemma recSum_union {A B : Finset ℕ} (h : Disjoint A B) :
    recSum (A ∪ B) = recSum A + recSum B := Finset.sum_union h
/-- Subadditivity of `recSum` on an arbitrary union of two finite sets. -/
lemma recSum_union_le (A B : Finset ℕ) : recSum (A ∪ B) ≤ recSum A + recSum B := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n : ℕ ↦ 1 / (n : ℚ))
  have h0 : 0 ≤ ∑ n ∈ A ∩ B, (1 / (n : ℚ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [recSum_def, recSum_def, recSum_def]; linarith
/-- Additivity of `recSum` across pairwise disjoint indexed unions. -/
lemma recSum_biUnion {ι : Type*} {s : Finset ι} {f : ι → Finset ℕ}
    (h : (s : Set ι).PairwiseDisjoint f) : recSum (s.biUnion f) = ∑ i ∈ s, recSum (f i) :=
  Finset.sum_biUnion h
/-- Subtracting a subset $B \subseteq A$ subtracts `recSum B` from `recSum A`. -/
lemma recSum_sdiff {A B : Finset ℕ} (h : B ⊆ A) : recSum (A \ B) = recSum A - recSum B :=
  Finset.sum_sdiff_eq_sub h
/-- Covering upper bound `recSum A ≤ recSum (A \ B) + recSum B` for arbitrary finite sets. -/
lemma recSum_le_recSum_sdiff_add (A B : Finset ℕ) : recSum A ≤ recSum (A \ B) + recSum B := by
  have hsub : A ⊆ (A \ B) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ hxB
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (recSum_union_le (A \ B) B)
/-- Erasing $x \in A$ subtracts $1 / x$ from `recSum A`. -/
lemma recSum_erase {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    recSum (A.erase x) = recSum A - 1 / (x : ℚ) := by
  rw [recSum_def, recSum_def, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add A (fun n : ℕ ↦ 1 / (n : ℚ)) hx
/-- Every reciprocal sum `recSum A` is nonnegative. -/
lemma recSum_nonneg (A : Finset ℕ) : 0 ≤ recSum A := Finset.sum_nonneg fun _ _ ↦ by positivity
/-- `recSum A = 0` holds if and only if every element of $A$ equals $0$. -/
lemma recSum_eq_zero_iff {A : Finset ℕ} : recSum A = 0 ↔ ∀ n ∈ A, n = 0 := by
  rw [recSum_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  exact forall₂_congr fun _ _ ↦ by simp
/-- When $A$ contains only positive integers, `recSum A = 0` iff $A = \emptyset$. -/
lemma recSum_eq_zero_iff_empty {A : Finset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    recSum A = 0 ↔ A = ∅ := by
  rw [recSum_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun n ↦
    ⟨fun h hn ↦ absurd (h hn) (hA n hn).ne', fun h hn ↦ False.elim (h hn)⟩
/-- `0 < recSum A` holds if and only if $A$ contains at least one positive integer. -/
lemma recSum_pos_iff {A : Finset ℕ} : 0 < recSum A ↔ ∃ n ∈ A, 0 < n := by
  rw [lt_iff_le_and_ne, and_iff_right (recSum_nonneg A), ne_comm, ne_eq, recSum_eq_zero_iff]
  push Not
  exact exists_congr fun n ↦ and_congr_right' Nat.pos_iff_ne_zero.symm
/-- When $A$ contains only positive integers, `0 < recSum A` iff $A$ is nonempty. -/
lemma recSum_pos_iff_nonempty {A : Finset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    0 < recSum A ↔ A.Nonempty := by
  rw [recSum_pos_iff, Finset.Nonempty]
  exact exists_congr fun n ↦ ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, hA n hn⟩⟩
/-- Monotonicity of `recSum` under finite-set inclusion $A \subseteq B$. -/
lemma recSum_mono {A B : Finset ℕ} (h : A ⊆ B) : recSum A ≤ recSum B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by positivity
/-- Strict monotonicity of `recSum` when $A \subset B$ and $B \setminus A$ has positive elements. -/
lemma recSum_strictMono {A B : Finset ℕ} (h : A ⊂ B) (hpos : ∀ n ∈ B \ A, 0 < n) :
    recSum A < recSum B := by
  obtain ⟨x, hx⟩ := Finset.exists_of_ssubset h
  have hxpos : 0 < recSum (B \ A) :=
    recSum_pos_iff.mpr ⟨x, Finset.mem_sdiff.mpr hx, hpos x (Finset.mem_sdiff.mpr hx)⟩
  linarith [recSum_sdiff h.subset]
/-- Casting `recSum A` from $\mathbb{Q}$ to $\mathbb{R}$ gives $\sum_{n \in A} \frac{1}{n}$. -/
lemma cast_recSum (A : Finset ℕ) : ((recSum A : ℚ) : ℝ) = ∑ n ∈ A, (1 / (n : ℝ)) := by
  simp [recSum_def]
/-- Two-sided cardinality-versus-reciprocal-sum estimate on $[M, N]$: for $A \subseteq [M, N]$
with $0 < M$, $|A| / N \le R(A) \le |A| / M$. -/
theorem card_div_le_recSum {A : Finset ℕ} {M N : ℕ} (hA : A ⊆ Finset.Icc M N) (hM : 0 < M) :
    (A.card : ℝ) / (N : ℝ) ≤ (recSum A : ℝ) ∧ (recSum A : ℝ) ≤ (A.card : ℝ) / (M : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [cast_recSum]
    exact ⟨(show (A.card : ℝ) / (N : ℝ) = ∑ _n ∈ A, (1 / (N : ℝ)) by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]).trans_le
        (Finset.sum_le_sum fun n hn ↦ one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (hM.trans_le (Finset.mem_Icc.mp (hA hn)).1))
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (hA hn)).2)),
      (Finset.sum_le_sum fun n hn ↦
        one_div_le_one_div_of_le hM_pos (Nat.cast_le.mpr (Finset.mem_Icc.mp (hA hn)).1)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])⟩
/-- Harmonic upper bound `(recSum (Finset.Icc 1 N) : ℝ) ≤ log N + 1` for all $N \in \mathbb{N}$. -/
theorem cast_recSum_Icc_one_le (N : ℕ) :
    (recSum (Finset.Icc 1 N) : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  rw [cast_recSum]; simpa only [one_div, add_comm] using h
/-- Harmonic lower bound `log (N + 1) ≤ (recSum (Finset.Icc 1 N) : ℝ)` for $N \in \mathbb{N}$. -/
theorem log_add_one_le_cast_recSum_Icc_one (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ (recSum (Finset.Icc 1 N) : ℝ) := by
  rw [cast_recSum]; exact EulerProduct.log_add_one_le_sum_Icc_one_div N
/-- Classical Egyptian-fraction sanity check: $\frac{1}{2} + \frac{1}{3} + \frac{1}{6} = 1$. -/
theorem recSum_two_three_six : recSum {2, 3, 6} = 1 := by norm_num [recSum_def]
end RecSum

/-! ### Part 2: Exact prime-power divisor subsets $A_q$, $\mathcal{Q}_A$, and $R(A; q)$ -/
section ExactDivSubAndPrimePowers
/-- The subset $A_q = \{n \in A : q \mid n \text{ and } \gcd(q, n / q) = 1\}$ of elements of $A$
having $q$ as a unitary divisor. -/
def exactDivSub (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  A.filter (fun n ↦ q ∣ n ∧ q.Coprime (n / q))
/-- Defining equation for `exactDivSub`. -/
lemma exactDivSub_def (A : Finset ℕ) (q : ℕ) :
    exactDivSub A q = A.filter (fun n ↦ q ∣ n ∧ q.Coprime (n / q)) :=
  by rfl
/-- Membership characterization for `exactDivSub A q`. -/
@[simp, grind =] lemma mem_exactDivSub {A : Finset ℕ} {q n : ℕ} :
    n ∈ exactDivSub A q ↔ n ∈ A ∧ q ∣ n ∧ q.Coprime (n / q) := Finset.mem_filter
/-- The unitary-divisor subset of the empty set is empty. -/
@[simp, grind =] lemma exactDivSub_empty (q : ℕ) : exactDivSub ∅ q = ∅ := by simp [exactDivSub_def]
/-- At $q = 0$, `exactDivSub A 0` is always empty since $\gcd(0, 0) = 0 \ne 1$. -/
@[simp, grind =] lemma exactDivSub_zero (A : Finset ℕ) : exactDivSub A 0 = ∅ := by
  ext n; simp [mem_exactDivSub]
/-- Every element of `exactDivSub A q` belongs to $A$. -/
lemma exactDivSub_subset (A : Finset ℕ) (q : ℕ) : exactDivSub A q ⊆ A := Finset.filter_subset _ A
/-- Monotonicity of `exactDivSub` in the ambient set $A$. -/
lemma exactDivSub_mono {A B : Finset ℕ} (h : A ⊆ B) (q : ℕ) :
    exactDivSub A q ⊆ exactDivSub B q := Finset.filter_subset_filter _ h
/-- Compatibility of `exactDivSub` with set difference. -/
lemma exactDivSub_sdiff (A B : Finset ℕ) (q : ℕ) :
    exactDivSub (A \ B) q = exactDivSub A q \ exactDivSub B q := by
  ext n; simp only [Finset.mem_sdiff, mem_exactDivSub]; tauto
/-- Compatibility of `exactDivSub` with `Finset.erase`. -/
lemma exactDivSub_erase (A : Finset ℕ) (x q : ℕ) :
    exactDivSub (A.erase x) q = (exactDivSub A q).erase x := by
  ext n; simp only [Finset.mem_erase, mem_exactDivSub]; tauto
/-- For any $q \ne 1$, $0$ never belongs to `exactDivSub A q` because $\gcd(q, 0) = q \ne 1$. -/
lemma zero_notMem_exactDivSub_of_ne_one (A : Finset ℕ) {q : ℕ} (hq : q ≠ 1) :
    0 ∉ exactDivSub A q := by simp [mem_exactDivSub, hq]
/-- Removing `exactDivSub A q` from $A$ leaves no elements with unitary divisor $q$. -/
@[simp, grind =] lemma exactDivSub_sdiff_exactDivSub_self (A : Finset ℕ) (q : ℕ) :
    exactDivSub (A \ exactDivSub A q) q = ∅ := by ext n; simp [exactDivSub_sdiff]

/-- Prime-valuation characterization of $A_{p^r}$: for prime $p$ and $r \ge 1$, $n \in A_{p^r}$
holds if and only if $n \in A$ and $v_p(n) = r$ (unconditionally, including when $0 \in A$). -/
theorem mem_exactDivSub_primePow_iff {A : Finset ℕ} {p r n : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    n ∈ exactDivSub A (p ^ r) ↔ n ∈ A ∧ n.factorization p = r := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hp.ne_one]; omega
  · rw [mem_exactDivSub]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hdvd, hcop⟩ ↦ ?_, fun hfac ↦ ?_⟩
    · have hp_cop : p.Coprime (n / p ^ r) := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
      have hnot_dvd : ¬ p ∣ n / p ^ r := hp.coprime_iff_not_dvd.mp hp_cop
      have hmul : p ^ r * (n / p ^ r) = n := Nat.mul_div_cancel' hdvd
      have hq_ne : n / p ^ r ≠ 0 := fun h0 ↦ hn0 (by rw [← hmul, h0, mul_zero])
      have hf := congrArg (fun m : ℕ ↦ m.factorization p) hmul
      rw [Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hq_ne, Finsupp.coe_add, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero] at hf
      exact hf.symm
    · have hdvd : p ^ r ∣ n := hfac ▸ Nat.ordProj_dvd n p
      have hnot_dvd : ¬ p ∣ n / p ^ r := by simpa only [hfac] using Nat.not_dvd_ordCompl hp hn0
      exact ⟨hdvd, (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left r⟩

/-- `ordProj` characterization of $A_{p^r}$: for prime $p$ and $r \ge 1$, $n \in A_{p^r}$ holds
if and only if $n \in A$ and $\mathrm{ordProj}_p(n) = p^r$. -/
theorem mem_exactDivSub_primePow_iff_ordProj {A : Finset ℕ} {p r n : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) : n ∈ exactDivSub A (p ^ r) ↔ n ∈ A ∧ p ^ n.factorization p = p ^ r := by
  rw [mem_exactDivSub_primePow_iff hp hr, Nat.pow_right_inj hp.one_lt]

/-- Distinct positive powers of the same prime $p$ give disjoint subsets $A_{p^a}$ and $A_{p^b}$. -/
theorem exactDivSub_disjoint_of_same_prime (A : Finset ℕ) {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    Disjoint (exactDivSub A (p ^ a)) (exactDivSub A (p ^ b)) :=
  Finset.disjoint_left.mpr fun _ hna hnb ↦ hab <|
    ((mem_exactDivSub_primePow_iff hp ha).mp hna).2.symm.trans
      ((mem_exactDivSub_primePow_iff hp hb).mp hnb).2

/-- The finite set $\mathcal{Q}_A = \{q \text{ prime power} : A_q \ne \emptyset\}$ of prime powers
appearing as unitary prime-power factors of elements of $A$. -/
def primePowersIn (A : Finset ℕ) : Finset ℕ :=
  (A.biUnion Nat.divisors).filter (fun q ↦ IsPrimePow q ∧ (exactDivSub A q).Nonempty)
/-- Defining equation for `primePowersIn`. -/
lemma primePowersIn_def (A : Finset ℕ) :
    primePowersIn A =
      (A.biUnion Nat.divisors).filter (fun q ↦ IsPrimePow q ∧ (exactDivSub A q).Nonempty) :=
  by rfl
/-- Unconditional membership characterization: $q \in \mathcal{Q}_A$ iff $q$ is a prime power and
$A_q$ is nonempty. -/
@[simp, grind =] theorem mem_primePowersIn {A : Finset ℕ} {q : ℕ} :
    q ∈ primePowersIn A ↔ IsPrimePow q ∧ (exactDivSub A q).Nonempty := by
  rw [primePowersIn_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hpp, n, hn⟩ ↦ ⟨?_, hpp, n, hn⟩⟩
  rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, hcop⟩
  have hn0 : n ≠ 0 := by
    rintro rfl; simp only [Nat.zero_div, Nat.coprime_zero_right] at hcop; exact hpp.ne_one hcop
  exact Finset.mem_biUnion.mpr ⟨n, hnA, Nat.mem_divisors.mpr ⟨hdvd, hn0⟩⟩
/-- For the empty set, $\mathcal{Q}_\emptyset = \emptyset$. -/
@[simp, grind =] lemma primePowersIn_empty : primePowersIn ∅ = ∅ := by ext q; simp
/-- Monotonicity of $\mathcal{Q}_A$ under inclusion $A \subseteq B$. -/
lemma primePowersIn_mono {A B : Finset ℕ} (h : A ⊆ B) :
    primePowersIn A ⊆ primePowersIn B := fun _ hq ↦
  let ⟨hpp, hne⟩ := mem_primePowersIn.mp hq
  mem_primePowersIn.mpr ⟨hpp, hne.mono (exactDivSub_mono h _)⟩
/-- Every $q \in \mathcal{Q}_A$ is a prime power. -/
lemma isPrimePow_of_mem_primePowersIn {A : Finset ℕ} {q : ℕ} (hq : q ∈ primePowersIn A) :
    IsPrimePow q := (mem_primePowersIn.mp hq).1
/-- Every $q \in \mathcal{Q}_A$ has nonempty `exactDivSub A q`. -/
lemma nonempty_exactDivSub_of_mem_primePowersIn {A : Finset ℕ} {q : ℕ}
    (hq : q ∈ primePowersIn A) : (exactDivSub A q).Nonempty := (mem_primePowersIn.mp hq).2
/-- Every $q \in \mathcal{Q}_A$ satisfies $2 \le q$. -/
lemma two_le_of_mem_primePowersIn {A : Finset ℕ} {q : ℕ} (hq : q ∈ primePowersIn A) :
    2 ≤ q := (isPrimePow_of_mem_primePowersIn hq).two_le
/-- Every $q \in \mathcal{Q}_A$ is strictly positive. -/
lemma pos_of_mem_primePowersIn {A : Finset ℕ} {q : ℕ} (hq : q ∈ primePowersIn A) :
    0 < q := Nat.zero_lt_of_lt (two_le_of_mem_primePowersIn hq)

/-- If every element of $A$ is at most $N$, then $\mathcal{Q}_A \subseteq
\mathrm{primePowersLE}(N)$. -/
theorem primePowersIn_subset_primePowersLE {A : Finset ℕ} {N : ℕ} (hA : ∀ n ∈ A, n ≤ N) :
    primePowersIn A ⊆ Nat.primePowersLE N := fun q hq ↦ by
  rcases mem_primePowersIn.mp hq with ⟨hpp, n, hn⟩
  rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, hcop⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp only [Nat.zero_div, Nat.coprime_zero_right] at hcop; exact hpp.ne_one hcop
  exact Nat.mem_primePowersLE.mpr ⟨(Nat.le_of_dvd hn_pos hdvd).trans (hA n hnA), hpp⟩

/-- If $A \subseteq \{1, \dots, N\}$, every prime power $q \in \mathcal{Q}_A$ satisfies
$q \le N$. -/
lemma le_of_mem_primePowersIn {A : Finset ℕ} {N q : ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hq : q ∈ primePowersIn A) : q ≤ N :=
  (Nat.mem_primePowersLE.mp
    (primePowersIn_subset_primePowersLE (fun _ hn ↦ (Finset.mem_Icc.mp (hA hn)).2) hq)).1

/-- Removing $A_q$ from $A$ eliminates $q$ from $\mathcal{Q}_{A \setminus A_q}$. -/
lemma notMem_primePowersIn_sdiff_exactDivSub (A : Finset ℕ) (q : ℕ) :
    q ∉ primePowersIn (A \ exactDivSub A q) := by simp [mem_primePowersIn]

/-- Bijection between the distinct prime factors of $n \in A$ ($n \ne 0$) and the prime powers
$q \in \mathcal{Q}_A$ satisfying $n \in A_q$, given by $p \mapsto p^{v_p(n)}$. -/
theorem image_primeFactors_ordProj_eq_filter_primePowersIn {A : Finset ℕ} {n : ℕ}
    (hnA : n ∈ A) (hn0 : n ≠ 0) :
    n.primeFactors.image (fun p ↦ p ^ n.factorization p) =
      (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q) := by
  ext q
  simp only [Finset.mem_image, Nat.mem_primeFactors, Finset.mem_filter, mem_primePowersIn]
  constructor
  · rintro ⟨p, ⟨hp, hdvd, _⟩, rfl⟩
    have hr : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hdvd
    have hpp : IsPrimePow (p ^ n.factorization p) :=
      (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hp, hr, rfl⟩
    have hn_mem : n ∈ exactDivSub A (p ^ n.factorization p) :=
      (mem_exactDivSub_primePow_iff hp hr).mpr ⟨hnA, rfl⟩
    exact ⟨⟨hpp, ⟨n, hn_mem⟩⟩, hn_mem⟩
  · rintro ⟨⟨hpp, _⟩, hn_mem⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hpp
    have hfac : n.factorization p = r := ((mem_exactDivSub_primePow_iff hp hr).mp hn_mem).2
    have hdvd : p ∣ n := (dvd_pow_self p (by omega)).trans (mem_exactDivSub.mp hn_mem).2.1
    exact ⟨p, ⟨hp, hdvd, hn0⟩, hfac ▸ rfl⟩

private lemma injOn_ordProj_primeFactors (n : ℕ) :
    Set.InjOn (fun p : ℕ ↦ p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  rcases Nat.mem_primeFactors.mp hp₁ with ⟨hp₁_prime, hdvd₁, hn0⟩
  rcases Nat.mem_primeFactors.mp hp₂ with ⟨hp₂_prime, _, _⟩
  have hr₁ : 1 ≤ n.factorization p₁ := hp₁_prime.factorization_pos_of_dvd hn0 hdvd₁
  have hp₁_dvd : p₁ ∣ p₂ ^ n.factorization p₂ := heq ▸ dvd_pow_self p₁ (by omega)
  exact ((hp₂_prime.dvd_iff_eq hp₁_prime.ne_one).mp (hp₁_prime.dvd_of_dvd_pow hp₁_dvd)).symm

/-- For every nonzero $n \in A$, the number of prime powers $q \in \mathcal{Q}_A$ with $n \in A_q$
equals $\omega(n)$. -/
theorem card_filter_mem_exactDivSub_eq_omega {A : Finset ℕ} {n : ℕ} (hnA : n ∈ A) (hn0 : n ≠ 0) :
    ((primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q)).card =
      ArithmeticFunction.cardDistinctFactors n := by
  rw [← image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn0,
    Finset.card_image_of_injOn (injOn_ordProj_primeFactors n),
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- For every nonzero $n \in A$, the product of all $q \in \mathcal{Q}_A$ with $n \in A_q$ equals
$n$. -/
theorem prod_filter_mem_exactDivSub_eq {A : Finset ℕ} {n : ℕ} (hnA : n ∈ A) (hn0 : n ≠ 0) :
    (∏ q ∈ (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q), q) = n := by
  rw [← image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn0,
    Finset.prod_image (injOn_ordProj_primeFactors n)]
  exact (Nat.prod_primeFactors_pow_factorization hn0).symm

/-- For every positive integer $n$, $n = \prod_{q \in \mathcal{Q}_{\{n\}}} q$ and
$|\mathcal{Q}_{\{n\}}| = \omega(n)$. -/
theorem prod_primePowers_eq_self {n : ℕ} (hn : 1 ≤ n) :
    (∏ q ∈ primePowersIn {n}, q) = n ∧
      (primePowersIn {n}).card = ArithmeticFunction.cardDistinctFactors n := by
  have hn0 : n ≠ 0 := by omega
  have hfilter : (primePowersIn ({n} : Finset ℕ)).filter (fun q ↦ n ∈ exactDivSub {n} q) =
      primePowersIn {n} := Finset.filter_true_of_mem fun q hq ↦ by
    obtain ⟨m, hm⟩ := (mem_primePowersIn.mp hq).2
    exact (Finset.mem_singleton.mp (exactDivSub_subset {n} q hm)) ▸ hm
  rw [← hfilter]
  exact ⟨prod_filter_mem_exactDivSub_eq (Finset.mem_singleton_self n) hn0,
    card_filter_mem_exactDivSub_eq_omega (Finset.mem_singleton_self n) hn0⟩

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {L : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ q ∈ S, q ∣ L) : (∏ q ∈ S, q) ∣ L := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert] at hcop
    rcases Set.pairwise_insert.mp hcop with ⟨hpair_s, ha_cop⟩
    rw [Finset.prod_insert ha]
    have hcop_prod : a.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦ (ha_cop q hq (fun h ↦ ha (h ▸ hq))).1
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hpair_s fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

/-- If $A$ consists of positive integers, the least common multiple of $A$ coincides with the
least common multiple $[\mathcal{Q}_A]$ of `primePowersIn A`. -/
theorem lcm_eq_lcm_primePowersIn {A : Finset ℕ} (hA : ∀ n ∈ A, 0 < n) :
    A.lcm id = (primePowersIn A).lcm id := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun n hnA ↦ ?_) (Finset.lcm_dvd fun q hq ↦ ?_)
  · have hn0 : n ≠ 0 := (hA n hnA).ne'
    set S := (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q)
    have hcop : (S : Set ℕ).Pairwise Nat.Coprime := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hq₁' : q₁ ∈ n.primeFactors.image (fun p ↦ p ^ n.factorization p) := by
        rwa [image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn0]
      have hq₂' : q₂ ∈ n.primeFactors.image (fun p ↦ p ^ n.factorization p) := by
        rwa [image_primeFactors_ordProj_eq_filter_primePowersIn hnA hn0]
      rcases Finset.mem_image.mp hq₁' with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq₂' with ⟨p₂, hp₂, rfl⟩
      have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun p ↦ p ^ n.factorization p) h)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
        (Nat.prime_of_mem_primeFactors hp₂)).mpr hp_ne).pow _ _
    rw [id, ← prod_filter_mem_exactDivSub_eq hnA hn0]
    exact prod_dvd_of_pairwise_coprime hcop fun q hq ↦ Finset.dvd_lcm (Finset.mem_filter.mp hq).1
  · obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
    rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, _⟩
    exact hdvd.trans (Finset.dvd_lcm hnA)

/-- The weighted unitary-divisor reciprocal sum $R(A; q) = \sum_{n \in A_q} \frac{q}{n}$. -/
def recSumAt (A : Finset ℕ) (q : ℕ) : ℚ := ∑ n ∈ exactDivSub A q, ((q : ℚ) / (n : ℚ))
/-- Defining equation for `recSumAt`. -/
lemma recSumAt_def (A : Finset ℕ) (q : ℕ) :
    recSumAt A q = ∑ n ∈ exactDivSub A q, ((q : ℚ) / (n : ℚ)) :=
  by rfl
/-- `recSumAt` on the empty set is $0$. -/
@[simp, grind =] lemma recSumAt_empty (q : ℕ) : recSumAt ∅ q = 0 := by simp [recSumAt_def]
/-- `recSumAt` at $q = 0$ is $0$. -/
@[simp, grind =] lemma recSumAt_zero (A : Finset ℕ) : recSumAt A 0 = 0 := by simp [recSumAt_def]
/-- `recSumAt A q` is nonnegative for all $A$ and $q$. -/
lemma recSumAt_nonneg (A : Finset ℕ) (q : ℕ) : 0 ≤ recSumAt A q :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
/-- Monotonicity of `recSumAt` in the ambient set $A$. -/
lemma recSumAt_mono {A B : Finset ℕ} (h : A ⊆ B) (q : ℕ) : recSumAt A q ≤ recSumAt B q :=
  Finset.sum_le_sum_of_subset_of_nonneg (exactDivSub_mono h q) fun _ _ _ ↦ by positivity
/-- Unconditional scaling relation $q \cdot R(A_q) = R(A; q)$ for all $q \in \mathbb{N}$. -/
lemma mul_recSum_exactDivSub (A : Finset ℕ) (q : ℕ) :
    (q : ℚ) * recSum (exactDivSub A q) = recSumAt A q := by
  rw [recSum_def, recSumAt_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_one_div (q : ℚ) _
/-- For $q \ne 0$, $R(A_q) = R(A; q) / q$. -/
lemma recSum_exactDivSub_eq {A : Finset ℕ} {q : ℕ} (hq : q ≠ 0) :
    recSum (exactDivSub A q) = recSumAt A q / (q : ℚ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hq), mul_comm, mul_recSum_exactDivSub]
/-- Pruning identity: for $q \ne 0$, $R(A \setminus A_q) = R(A) - R(A; q) / q$. -/
lemma recSum_sdiff_exactDivSub {A : Finset ℕ} {q : ℕ} (hq : q ≠ 0) :
    recSum (A \ exactDivSub A q) = recSum A - recSumAt A q / (q : ℚ) := by
  rw [recSum_sdiff (exactDivSub_subset A q), recSum_exactDivSub_eq hq]
/-- Compatibility of `recSumAt` with set difference $B \subseteq A$. -/
lemma recSumAt_sdiff {A B : Finset ℕ} (h : B ⊆ A) (q : ℕ) :
    recSumAt (A \ B) q = recSumAt A q - recSumAt B q := by
  rw [recSumAt_def, exactDivSub_sdiff, Finset.sum_sdiff_eq_sub (exactDivSub_mono h q),
    ← recSumAt_def, ← recSumAt_def]
/-- Erasing $x \notin A_q$ leaves `recSumAt A q` unchanged. -/
lemma recSumAt_erase_of_notMem {A : Finset ℕ} {x q : ℕ} (hx : x ∉ exactDivSub A q) :
    recSumAt (A.erase x) q = recSumAt A q := by
  rw [recSumAt_def, exactDivSub_erase, Finset.erase_eq_of_notMem hx, ← recSumAt_def]
/-- Erasing $x \in A_q$ subtracts $q / x$ from `recSumAt A q`. -/
lemma recSumAt_erase_of_mem {A : Finset ℕ} {x q : ℕ} (hx : x ∈ exactDivSub A q) :
    recSumAt (A.erase x) q = recSumAt A q - (q : ℚ) / (x : ℚ) := by
  rw [recSumAt_def, exactDivSub_erase, eq_sub_iff_add_eq, recSumAt_def]
  exact Finset.sum_erase_add (exactDivSub A q) (fun n : ℕ ↦ (q : ℚ) / (n : ℚ)) hx
/-- Casting `recSumAt A q` from $\mathbb{Q}$ to $\mathbb{R}$ gives
$\sum_{n \in A_q} \frac{q}{n}$. -/
lemma cast_recSumAt (A : Finset ℕ) (q : ℕ) :
    ((recSumAt A q : ℚ) : ℝ) = ∑ n ∈ exactDivSub A q, ((q : ℝ) / (n : ℝ)) := by simp [recSumAt_def]

/-- Double-counting identity $\sum_{q \in \mathcal{Q}_A} \frac{R(A; q)}{q} =
\sum_{n \in A} \frac{\omega(n)}{n}$ (valid for all $A : \mathrm{Finset}\ \mathbb{N}$). -/
theorem sum_recSumAt_div_eq_sum_omega_div (A : Finset ℕ) :
    (∑ q ∈ primePowersIn A, (recSumAt A q / (q : ℚ))) =
      ∑ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℚ) / (n : ℚ) := by
  have hlhs : (∑ q ∈ primePowersIn A, (recSumAt A q / (q : ℚ))) =
      ∑ q ∈ primePowersIn A, ∑ n ∈ A, if n ∈ exactDivSub A q then (1 / (n : ℚ)) else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← recSum_exactDivSub_eq (pos_of_mem_primePowersIn hq).ne', recSum_def]
    have hfilt : (A.filter (fun n ↦ n ∈ exactDivSub A q)) = exactDivSub A q :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (exactDivSub_subset A q))
    rw [← Finset.sum_filter, hfilt]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hnA ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_mem_exactDivSub_eq_omega hnA hn0, mul_one_div]
end ExactDivSubAndPrimePowers

/-! ### Part 3: Natural and Logarithmic Densities -/
section Densities
/-- Every subset $A \subseteq \mathbb{N}$ of positive asymptotic natural density $d > 0$ has
positive upper natural density. -/
theorem upperNaturalDensity_pos_of_hasAsymptoticDensity_pos {A : Set ℕ} {d : ℝ}
    (h : ProbabilityTheory.HasAsymptoticDensity A d) (hd : 0 < d) :
    0 < Dynamics.upperNaturalDensity A :=
  h.upperNaturalDensity_eq.symm ▸ hd

/-- Binary subadditivity of upper natural density. -/
theorem upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B := by
  let uA : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)
  let uB : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)
  have hcard (N : ℕ) : Dynamics.prefixCardIcc (A ∪ B) N ≤
      Dynamics.prefixCardIcc A N + Dynamics.prefixCardIcc B N := by
    rw [Dynamics.prefixCardIcc_def, Set.union_inter_distrib_right A B (Set.Icc 1 N)]
    exact Set.ncard_union_le _ _
  rw [Dynamics.upperNaturalDensity_def, Dynamics.upperNaturalDensity_def,
    Dynamics.upperNaturalDensity_def]
  calc Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ)) Filter.atTop
      ≤ Filter.limsup (uA + uB) Filter.atTop :=
        Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun N ↦ by
            change (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ) ≤ uA N + uB N
            dsimp only [uA, uB]; rw [← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hcard N) (Nat.cast_nonneg N))
          (Dynamics.isCoboundedUnder_prefixCardIcc_div (A ∪ B))
          (Filter.isBoundedUnder_le_add (Dynamics.isBoundedUnder_prefixCardIcc_div A)
            (Dynamics.isBoundedUnder_prefixCardIcc_div B))
    _ ≤ Filter.limsup uA Filter.atTop + Filter.limsup uB Filter.atTop :=
        limsup_add_le (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩)
          (Dynamics.isBoundedUnder_prefixCardIcc_div A)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div B)
          (Dynamics.isBoundedUnder_prefixCardIcc_div B)

/-- Finite-union subadditivity of upper natural density:
$\overline{d}\bigl(\bigcup_{i \in s} f_i\bigr) \le \sum_{i \in s} \overline{d}(f_i)$. -/
theorem upperNaturalDensity_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) :
    Dynamics.upperNaturalDensity (⋃ i ∈ s, f i) ≤
      ∑ i ∈ s, Dynamics.upperNaturalDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dynamics.upperNaturalDensity_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    linarith [upperNaturalDensity_union_le (f a) (⋃ i ∈ s, f i)]

/-- Decidability-free partial reciprocal sum $\sum_{n \in A \cap [1, N]} \frac{1}{n}$ of a subset
$A \subseteq \mathbb{N}$ up to $N$. -/
noncomputable def prefixRecSum (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) n
/-- Defining equation for `prefixRecSum`. -/
lemma prefixRecSum_def (A : Set ℕ) (N : ℕ) :
    prefixRecSum A N = ∑ n ∈ Finset.Icc 1 N, A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) n :=
  by rfl
/-- `prefixRecSum A 0` vanishes since $[1, 0] = \emptyset$. -/
@[simp, grind =] lemma prefixRecSum_zero (A : Set ℕ) : prefixRecSum A 0 = 0 := by
  simp [prefixRecSum_def]
/-- `prefixRecSum ∅ N` vanishes for every $N \in \mathbb{N}$. -/
@[simp, grind =] lemma prefixRecSum_empty (N : ℕ) : prefixRecSum ∅ N = 0 := by
  simp [prefixRecSum_def]
/-- When membership in $A$ is decidable, `prefixRecSum A N` coincides with
`(recSum ((Finset.Icc 1 N).filter (· ∈ A)) : ℝ)`. -/
theorem prefixRecSum_eq_cast_recSum_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    prefixRecSum A N = (recSum ((Finset.Icc 1 N).filter (· ∈ A)) : ℝ) := by
  rw [prefixRecSum_def, cast_recSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
/-- Every partial reciprocal sum `prefixRecSum A N` is nonnegative. -/
theorem prefixRecSum_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ prefixRecSum A N :=
  Finset.sum_nonneg fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n
/-- Monotonicity of `prefixRecSum` under set inclusion $A \subseteq B$. -/
theorem prefixRecSum_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    prefixRecSum A N ≤ prefixRecSum B N :=
  Finset.sum_le_sum fun n _ ↦ Set.indicator_le_indicator_of_subset h (fun _ ↦ by positivity) n
/-- Monotonicity of `prefixRecSum A N` in the cutoff $N$. -/
theorem prefixRecSum_mono_nat (A : Set ℕ) {M N : ℕ} (h : M ≤ N) :
    prefixRecSum A M ≤ prefixRecSum A N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun n _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n
/-- Harmonic upper bound `prefixRecSum A N ≤ log N + 1` valid for all $N \in \mathbb{N}$. -/
theorem prefixRecSum_le_log_add_one (A : Set ℕ) (N : ℕ) :
    prefixRecSum A N ≤ Real.log (N : ℝ) + 1 := by
  calc prefixRecSum A N
      ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) :=
        Finset.sum_le_sum fun n _ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) n
    _ = (recSum (Finset.Icc 1 N) : ℝ) := (cast_recSum _).symm
    _ ≤ Real.log (N : ℝ) + 1 := cast_recSum_Icc_one_le N

/-- The lower logarithmic density
$\underline{\delta}(A) = \liminf_{N \to \infty} (\log N)^{-1} \sum_{n \in A \cap [1, N]} 1 / n$. -/
noncomputable def lowerLogarithmicDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) Filter.atTop
/-- Defining equation for `lowerLogarithmicDensity`. -/
lemma lowerLogarithmicDensity_def (A : Set ℕ) :
    lowerLogarithmicDensity A =
      Filter.liminf (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) Filter.atTop :=
  by rfl
/-- The upper logarithmic density
$\overline{\delta}(A) = \limsup_{N \to \infty} (\log N)^{-1} \sum_{n \in A \cap [1, N]} 1 / n$. -/
noncomputable def upperLogarithmicDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) Filter.atTop
/-- Defining equation for `upperLogarithmicDensity`. -/
lemma upperLogarithmicDensity_def (A : Set ℕ) :
    upperLogarithmicDensity A =
      Filter.limsup (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) Filter.atTop :=
  by rfl
/-- Every logarithmic density ratio `prefixRecSum A N / log N` is nonnegative. -/
theorem prefixRecSum_div_log_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ prefixRecSum A N / Real.log (N : ℝ) :=
  div_nonneg (prefixRecSum_nonneg A N) (Real.log_natCast_nonneg N)

/-- For $N \ge 3$, `prefixRecSum A N / log N ≤ 2`. -/
theorem prefixRecSum_div_log_le_two (A : Set ℕ) {N : ℕ} (hN : 3 ≤ N) :
    prefixRecSum A N / Real.log (N : ℝ) ≤ 2 := by
  have hexp : Real.exp 1 < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog0 : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog1
  calc prefixRecSum A N / Real.log (N : ℝ)
      ≤ (Real.log (N : ℝ) + 1) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right (prefixRecSum_le_log_add_one A N) hlog0.le
    _ ≤ (Real.log (N : ℝ) + Real.log (N : ℝ)) / Real.log (N : ℝ) := by gcongr
    _ = 2 := by field_simp [hlog0.ne']; ring

/-- Upper-boundedness guard for `Filter.limsup` of `prefixRecSum A N / log N`. -/
theorem isBoundedUnder_prefixRecSum_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) :=
  ⟨2, Filter.eventually_map.mpr
    ((Filter.eventually_ge_atTop 3).mono fun _ hN ↦ prefixRecSum_div_log_le_two A hN)⟩
/-- Coboundedness guard for `Filter.limsup` of `prefixRecSum A N / log N`. -/
theorem isCoboundedUnder_prefixRecSum_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (prefixRecSum_div_log_nonneg A)
/-- Lower-boundedness guard for `Filter.liminf` of `prefixRecSum A N / log N`. -/
theorem isBoundedUnder_ge_prefixRecSum_div_log (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, prefixRecSum_div_log_nonneg A⟩
/-- Coboundedness guard for `Filter.liminf` of `prefixRecSum A N / log N`. -/
theorem isCoboundedUnder_ge_prefixRecSum_div_log (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ prefixRecSum A N / Real.log (N : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop
    ((Filter.eventually_ge_atTop 3).mono fun _ hN ↦ prefixRecSum_div_log_le_two A hN)
/-- Lower logarithmic density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem lowerLogarithmicDensity_nonneg (A : Set ℕ) : 0 ≤ lowerLogarithmicDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_prefixRecSum_div_log A)
    (Filter.Eventually.of_forall (prefixRecSum_div_log_nonneg A))
/-- Lower logarithmic density never exceeds upper logarithmic density. -/
theorem lowerLogarithmicDensity_le_upperLogarithmicDensity (A : Set ℕ) :
    lowerLogarithmicDensity A ≤ upperLogarithmicDensity A :=
  Filter.liminf_le_limsup (isBoundedUnder_prefixRecSum_div_log A)
    (isBoundedUnder_ge_prefixRecSum_div_log A)
/-- Upper logarithmic density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem upperLogarithmicDensity_nonneg (A : Set ℕ) : 0 ≤ upperLogarithmicDensity A :=
  (lowerLogarithmicDensity_nonneg A).trans (lowerLogarithmicDensity_le_upperLogarithmicDensity A)
/-- Monotonicity of upper logarithmic density under set inclusion. -/
theorem upperLogarithmicDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    upperLogarithmicDensity A ≤ upperLogarithmicDensity B :=
  Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun N ↦
      div_le_div_of_nonneg_right (prefixRecSum_mono h N) (Real.log_natCast_nonneg N))
    (isCoboundedUnder_prefixRecSum_div_log A) (isBoundedUnder_prefixRecSum_div_log B)
/-- Monotonicity of lower logarithmic density under set inclusion. -/
theorem lowerLogarithmicDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    lowerLogarithmicDensity A ≤ lowerLogarithmicDensity B :=
  Filter.liminf_le_liminf
    (Filter.Eventually.of_forall fun N ↦
      div_le_div_of_nonneg_right (prefixRecSum_mono h N) (Real.log_natCast_nonneg N))
    (isBoundedUnder_ge_prefixRecSum_div_log A) (isCoboundedUnder_ge_prefixRecSum_div_log B)

private lemma prefixCardIcc_eq_sum_indicator (A : Set ℕ) (n : ℕ) :
    (Dynamics.prefixCardIcc A n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, A.indicator (fun _ : ℕ ↦ (1 : ℝ)) k := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ A <;> simp [hk]

private lemma prefixRecSum_abel_sum (A : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    prefixRecSum A N =
      (∑ n ∈ Finset.Ico 1 N,
          (Dynamics.prefixCardIcc A n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) +
        (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    by_cases h1 : 1 ∈ A <;> simp [prefixRecSum_def, prefixCardIcc_eq_sum_indicator, h1]
  | succ m hm ih =>
    have hrec : prefixRecSum A (m + 1) =
        prefixRecSum A m + A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) (m + 1) := by
      rw [prefixRecSum_def, prefixRecSum_def, Finset.sum_Icc_succ_top (by omega)]
    have hcard : (Dynamics.prefixCardIcc A (m + 1) : ℝ) - (Dynamics.prefixCardIcc A m : ℝ) =
        A.indicator (fun _ : ℕ ↦ (1 : ℝ)) (m + 1) := by
      rw [prefixCardIcc_eq_sum_indicator, prefixCardIcc_eq_sum_indicator,
        Finset.sum_Icc_succ_top (by omega)]; ring
    have hind : A.indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) (m + 1) =
        ((Dynamics.prefixCardIcc A (m + 1) : ℝ) - (Dynamics.prefixCardIcc A m : ℝ)) /
          ((m + 1 : ℕ) : ℝ) := by
      rw [hcard]; by_cases hmem : m + 1 ∈ A <;> simp [hmem, one_div]
    rw [hrec, ih, hind, Finset.sum_Ico_succ_top hm]; ring

private lemma sum_tele_inv (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) + 1 / (N : ℝ) = 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm]; linarith

private lemma sum_mul_inv_diff_eq_harmonic (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) + 1 =
      ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : (m : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) = 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith

/-- **Partial summation inequality between logarithmic and natural upper densities**: for every
subset $A \subseteq \mathbb{N}$, $\overline{\delta}(A) \le \overline{d}(A)$. -/
theorem upperLogarithmicDensity_le_upperNaturalDensity (A : Set ℕ) :
    upperLogarithmicDensity A ≤ Dynamics.upperNaturalDensity A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set α : ℝ := Dynamics.upperNaturalDensity A + ε
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (Dynamics.upperNaturalDensity_nonneg A) hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp <|
    Filter.eventually_lt_of_limsup_lt (by
        simpa only [Dynamics.upperNaturalDensity_def] using lt_add_of_pos_right _ hε)
      (Dynamics.isBoundedUnder_prefixCardIcc_div A)
  have hc_bound (n : ℕ) : (Dynamics.prefixCardIcc A n : ℝ) ≤ (M : ℝ) + α * (n : ℝ) := by
    rcases lt_or_ge n M with hlt | hge
    · have h1 : (Dynamics.prefixCardIcc A n : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Dynamics.prefixCardIcc_le A n)
      have h2 : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hlt.le
      linarith [mul_nonneg hα_pos.le (Nat.cast_nonneg n)]
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hlt : (Dynamics.prefixCardIcc A n : ℝ) < α * (n : ℝ) :=
          (div_lt_iff₀ hn_pos).mp (hM n hge)
        linarith [Nat.cast_nonneg (α := ℝ) M]
  have hrec_bound {N : ℕ} (hN : 1 ≤ N) :
      prefixRecSum A N ≤ (M : ℝ) + α * (Real.log (N : ℝ) + 1) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdiv_eq : ((M : ℝ) + α * (N : ℝ)) / (N : ℝ) = (M : ℝ) * (1 / (N : ℝ)) + α := by
      field_simp [hN_pos.ne']
    calc prefixRecSum A N
        = (∑ n ∈ Finset.Ico 1 N, (Dynamics.prefixCardIcc A n : ℝ) *
            (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) +
          (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) := prefixRecSum_abel_sum A hN
      _ ≤ (∑ n ∈ Finset.Ico 1 N, ((M : ℝ) + α * (n : ℝ)) *
            (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) + ((M : ℝ) + α * (N : ℝ)) / (N : ℝ) := by
          refine add_le_add (Finset.sum_le_sum fun n hn ↦ ?_)
            (div_le_div_of_nonneg_right (hc_bound N) hN_pos.le)
          have hdiff : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Finset.mem_Ico.mp hn).1)
              (Nat.cast_le.mpr (Nat.le_succ n)))
          exact mul_le_mul_of_nonneg_right (hc_bound n) hdiff
      _ = (M : ℝ) * ((∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) +
              1 / (N : ℝ)) +
          α * ((∑ n ∈ Finset.Ico 1 N, (n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) + 1) := by
          rw [hdiv_eq]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ = (M : ℝ) + α * (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) := by
          rw [sum_tele_inv N hN, mul_one, sum_mul_inv_diff_eq_harmonic N hN]
      _ ≤ (M : ℝ) + α * (Real.log (N : ℝ) + 1) := by
          rw [← cast_recSum]
          linarith [mul_le_mul_of_nonneg_left (cast_recSum_Icc_one_le N) hα_pos.le]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ α + ((M : ℝ) + α) / Real.log (N : ℝ))
      Filter.atTop (𝓝 α) := by
    simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  calc upperLogarithmicDensity A
      ≤ Filter.limsup (fun N : ℕ ↦ α + ((M : ℝ) + α) / Real.log (N : ℝ)) Filter.atTop := by
        refine Filter.limsup_le_limsup ?_
          (isCoboundedUnder_prefixRecSum_div_log A) hlim.isBoundedUnder_le
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast one_lt_two.trans_le hN)
        calc prefixRecSum A N / Real.log (N : ℝ)
            ≤ ((M : ℝ) + α * (Real.log (N : ℝ) + 1)) / Real.log (N : ℝ) :=
              div_le_div_of_nonneg_right (hrec_bound (by omega)) hlog.le
          _ = α + ((M : ℝ) + α) / Real.log (N : ℝ) := by field_simp [hlog.ne']; ring
    _ = α := hlim.limsup_eq

/-- Upper logarithmic density is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem upperLogarithmicDensity_le_one (A : Set ℕ) : upperLogarithmicDensity A ≤ 1 :=
  (upperLogarithmicDensity_le_upperNaturalDensity A).trans (Dynamics.upperNaturalDensity_le_one A)
/-- Lower logarithmic density is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem lowerLogarithmicDensity_le_one (A : Set ℕ) : lowerLogarithmicDensity A ≤ 1 :=
  (lowerLogarithmicDensity_le_upperLogarithmicDensity A).trans (upperLogarithmicDensity_le_one A)
/-- Positive upper logarithmic density implies positive upper natural density. -/
theorem pos_upperNaturalDensity_of_pos_upperLogarithmicDensity {A : Set ℕ}
    (h : 0 < upperLogarithmicDensity A) : 0 < Dynamics.upperNaturalDensity A :=
  h.trans_le (upperLogarithmicDensity_le_upperNaturalDensity A)
end Densities

/-! ### Part 4: Extremal unit-fraction-avoiding reciprocal sum $\lambda(N)$ -/
section MaxUnitFracAvoid
/-- Predicate expressing that a finite set $A \subseteq \mathbb{N}$ contains a subset
$S \subseteq A$ whose reciprocals sum to $1$. -/
def HasUnitFracSubset (A : Finset ℕ) : Prop := ∃ S ⊆ A, recSum S = 1
/-- Defining equation for `HasUnitFracSubset`. -/
lemma hasUnitFracSubset_def (A : Finset ℕ) : HasUnitFracSubset A = (∃ S ⊆ A, recSum S = 1) :=
  by rfl
/-- Logical characterization of `HasUnitFracSubset`. -/
@[simp, grind =] lemma hasUnitFracSubset_iff (A : Finset ℕ) :
    HasUnitFracSubset A ↔ ∃ S ⊆ A, recSum S = 1 := by rfl
/-- The empty set has no subset with reciprocal sum $1$. -/
lemma not_hasUnitFracSubset_empty : ¬ HasUnitFracSubset ∅ := by
  simp
/-- Monotonicity of `HasUnitFracSubset` under inclusion $A \subseteq B$. -/
lemma HasUnitFracSubset.mono {A B : Finset ℕ} (hAB : A ⊆ B) (h : HasUnitFracSubset A) :
    HasUnitFracSubset B := let ⟨S, hSA, hS⟩ := h; ⟨S, hSA.trans hAB, hS⟩
/-- If `recSum A < 1`, then $A$ cannot contain a subset with reciprocal sum $1$. -/
lemma not_hasUnitFracSubset_of_recSum_lt_one {A : Finset ℕ} (h : recSum A < 1) :
    ¬ HasUnitFracSubset A := fun ⟨_, hSA, hS⟩ ↦ by linarith [recSum_mono hSA]
/-- The singleton $\{1\}$ satisfies `HasUnitFracSubset {1}`. -/
lemma hasUnitFracSubset_singleton_one : HasUnitFracSubset {1} := ⟨{1}, Subset.rfl, by simp⟩

/-- Extremal unit-fraction-avoiding reciprocal sum $\lambda(N)$: the maximum of $R(A)$ as $A$
ranges over subsets $A \subseteq \{1, \dots, N\}$ having no subset $S \subseteq A$ with
$R(S) = 1$. -/
noncomputable def maxUnitFracAvoid (N : ℕ) : ℝ :=
  sSup ((fun A : Finset ℕ ↦ (recSum A : ℝ)) ''
    {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A})
/-- Defining equation for `maxUnitFracAvoid`. -/
lemma maxUnitFracAvoid_def (N : ℕ) :
    maxUnitFracAvoid N = sSup ((fun A : Finset ℕ ↦ (recSum A : ℝ)) ''
      {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A}) :=
  by rfl

private theorem finite_image_unitFracAvoid (N : ℕ) :
    (((fun A : Finset ℕ ↦ (recSum A : ℝ)) ''
      {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A})).Finite :=
  Set.Finite.image _ (((Finset.Icc 1 N).powerset.finite_toSet).subset fun _ hA ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hA.1))

private theorem nonempty_image_unitFracAvoid (N : ℕ) :
    (((fun A : Finset ℕ ↦ (recSum A : ℝ)) ''
      {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A})).Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset _, not_hasUnitFracSubset_empty⟩, by simp⟩

/-- Every unit-fraction-avoiding subset $A \subseteq \{1, \dots, N\}$ satisfies
$R(A) \le \lambda(N)$. -/
theorem le_maxUnitFracAvoid {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (havoid : ¬ HasUnitFracSubset A) : (recSum A : ℝ) ≤ maxUnitFracAvoid N :=
  le_csSup (finite_image_unitFracAvoid N).bddAbove ⟨A, ⟨hA, havoid⟩, rfl⟩

/-- Universal-bound characterization of $\lambda(N) \le b$. -/
theorem maxUnitFracAvoid_le_iff {N : ℕ} {b : ℝ} :
    maxUnitFracAvoid N ≤ b ↔
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → ¬ HasUnitFracSubset A → (recSum A : ℝ) ≤ b := by
  rw [maxUnitFracAvoid_def, csSup_le_iff (finite_image_unitFracAvoid N).bddAbove
    (nonempty_image_unitFracAvoid N)]
  exact ⟨fun h A hA havoid ↦ h (recSum A : ℝ) ⟨A, ⟨hA, havoid⟩, rfl⟩,
    by rintro h _ ⟨A, ⟨hA, havoid⟩, rfl⟩; exact h A hA havoid⟩

/-- Attainment of $\lambda(N)$: for every $N \in \mathbb{N}$, there exists a subset
$A \subseteq \{1, \dots, N\}$ avoiding unit-fraction subsets with $R(A) = \lambda(N)$. -/
theorem exists_mem_eq_maxUnitFracAvoid (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A ∧
      (recSum A : ℝ) = maxUnitFracAvoid N := by
  classical
  let F : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun A ↦ ¬ HasUnitFracSubset A)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), not_hasUnitFracSubset_empty⟩⟩
  have hset : (F : Set (Finset ℕ)) =
      {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ ¬ HasUnitFracSubset A} := by ext A; simp [F]
  have hsup : F.sup' hne (fun A ↦ (recSum A : ℝ)) = maxUnitFracAvoid N := by
    rw [Finset.sup'_eq_csSup_image, hset, maxUnitFracAvoid_def]
  obtain ⟨A, hAF, heq⟩ := Finset.exists_mem_eq_sup' hne (fun A ↦ (recSum A : ℝ))
  rcases Finset.mem_filter.mp hAF with ⟨hpow, havoid⟩
  exact ⟨A, Finset.mem_powerset.mp hpow, havoid, heq.symm.trans hsup⟩

/-- Contrapositive extremal criterion: any $A \subseteq \{1, \dots, N\}$ with $R(A) > \lambda(N)$
contains a subset $S \subseteq A$ with $R(S) = 1$. -/
theorem hasUnitFracSubset_of_maxUnitFracAvoid_lt {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hlt : maxUnitFracAvoid N < (recSum A : ℝ)) :
    HasUnitFracSubset A := by by_contra havoid; exact hlt.not_ge (le_maxUnitFracAvoid hA havoid)
/-- $\lambda(N)$ is nonnegative for every $N \in \mathbb{N}$. -/
theorem maxUnitFracAvoid_nonneg (N : ℕ) : 0 ≤ maxUnitFracAvoid N := by
  simpa using le_maxUnitFracAvoid (Finset.empty_subset (Finset.Icc 1 N))
    not_hasUnitFracSubset_empty
/-- Monotonicity of $\lambda(N)$ in $N$. -/
theorem maxUnitFracAvoid_mono {M N : ℕ} (h : M ≤ N) :
    maxUnitFracAvoid M ≤ maxUnitFracAvoid N :=
  maxUnitFracAvoid_le_iff.mpr fun _ hA havoid ↦
    le_maxUnitFracAvoid (hA.trans (Finset.Icc_subset_Icc_right h)) havoid
/-- At $N = 0$, $\lambda(0) = 0$. -/
@[simp, grind =] theorem maxUnitFracAvoid_zero : maxUnitFracAvoid 0 = 0 := by
  refine le_antisymm (maxUnitFracAvoid_le_iff.mpr fun A hA _ ↦ ?_) (maxUnitFracAvoid_nonneg 0)
  simp [Finset.subset_empty.mp (by simpa using hA)]
/-- At $N = 1$, $\lambda(1) = 0$ since $\{1\}$ already sums to $1$. -/
@[simp, grind =] theorem maxUnitFracAvoid_one : maxUnitFracAvoid 1 = 0 := by
  refine le_antisymm (maxUnitFracAvoid_le_iff.mpr fun A hA havoid ↦ ?_) (maxUnitFracAvoid_nonneg 1)
  rcases Finset.subset_singleton_iff.mp (by simpa using hA : A ⊆ {1}) with rfl | rfl
  · simp
  · exact False.elim (havoid hasUnitFracSubset_singleton_one)
/-- At $N = 2$, $\lambda(2) = 1 / 2$, attained uniquely by $A = \{2\}$. -/
theorem maxUnitFracAvoid_two : maxUnitFracAvoid 2 = 1 / 2 := by
  refine le_antisymm (maxUnitFracAvoid_le_iff.mpr fun A hA havoid ↦ ?_) ?_
  · have h1_notMem : 1 ∉ A := fun h1 ↦
      havoid (hasUnitFracSubset_singleton_one.mono (Finset.singleton_subset_iff.mpr h1))
    have hsub2 : A ⊆ {2} := fun x hx ↦ by
      have hxIcc := Finset.mem_Icc.mp (hA hx)
      have hx_ne : x ≠ 1 := fun h ↦ h1_notMem (h ▸ hx)
      exact Finset.mem_singleton.mpr (by omega)
    simpa [recSum_singleton] using (Rat.cast_le (K := ℝ)).mpr (recSum_mono hsub2)
  · have h2_sub : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
    have h2_avoid : ¬ HasUnitFracSubset {2} :=
      not_hasUnitFracSubset_of_recSum_lt_one (by norm_num [recSum_singleton])
    simpa [recSum_singleton] using le_maxUnitFracAvoid h2_sub h2_avoid
end MaxUnitFracAvoid

/-! ### Part 5: Quantitative Prime-Power and Prime Mertens Estimates -/
section MertensEstimates
private noncomputable def primeHigherPowTerm (p : ℕ) : ℝ :=
  if p.Prime then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0

private lemma primeHigherPowTerm_nonneg (p : ℕ) : 0 ≤ primeHigherPowTerm p := by
  unfold primeHigherPowTerm; split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg zero_le_one (by nlinarith)
  · exact le_rfl

private lemma summable_primeHigherPowTerm : Summable primeHigherPowTerm := by
  refine (EulerProduct.summable_prime_one_div_sq.mul_left 2).of_nonneg_of_le
    primeHigherPowTerm_nonneg fun p ↦ ?_
  unfold primeHigherPowTerm; split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [show 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]
    nlinarith
  · rw [mul_zero]

private lemma sum_Icc_inv_mul_sub_one {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc a b, 1 / ((m : ℝ) * ((m : ℝ) - 1))) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have ha1 : (a : ℝ) - 1 ≠ 0 := by linarith
    have ha0 : (a : ℝ) ≠ 0 := by linarith
    field_simp; ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (ha.trans hk)
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
    have hstep : 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) =
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; field_simp; ring
    linarith

private lemma sum_geom_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.Icc 1 m, (1 / ((p ^ k : ℕ) : ℝ))) =
      1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) -
        1 / ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton, pow_one, pow_one]; ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
    have hstep : 1 / ((p ^ (k + 1) : ℕ) : ℝ) =
        1 / ((p : ℝ) ^ k * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1)) := by
      rw [Nat.cast_pow, pow_succ]; field_simp
    linarith

private lemma sum_primePowersLE_decomp (N : ℕ) :
    (∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) =
      (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))) -
        (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) := by
  let f : ℕ → ℝ := fun n ↦ if IsPrimePow n then 1 / (n : ℝ) else 0
  have hf_lhs : ∑ n ∈ Finset.Icc 1 N, f n = ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ)) := by
    dsimp only [f]; rw [← Finset.sum_filter]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primePowersLE]
    exact ⟨fun ⟨⟨_, hN⟩, hpp⟩ ↦ ⟨hN, hpp⟩, fun ⟨hN, hpp⟩ ↦ ⟨⟨hpp.one_lt.le, hN⟩, hpp⟩⟩
  rw [← hf_lhs, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log (f := f) (fun _ hn ↦ ite_eq_right hn) N]
  have hrhs : (∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 1 (p.log N), f (p ^ k)) =
      ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) -
        1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Nat.mem_primesLE.mp hp with ⟨hpN, hp_prime⟩
    have hinner : (∑ k ∈ Finset.Icc 1 (p.log N), f (p ^ k)) =
        ∑ k ∈ Finset.Icc 1 (p.log N), (1 / ((p ^ k : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦
        ite_eq_left ((isPrimePow_nat_iff _).mpr ⟨p, k, hp_prime, (Finset.mem_Icc.mp hk).1, rfl⟩)
    rw [hinner, sum_geom_prime_pow hp_prime (Nat.log_pos hp_prime.one_lt hpN)]
  rw [hrhs, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma tsum_primeHigherPowTerm_sub_sum_le {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑' p : ℕ, primeHigherPowTerm p) -
        (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ∧
      (∑' p : ℕ, primeHigherPowTerm p) -
        (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 / (N : ℝ) := by
  have hsum_Icc : (∑ p ∈ Finset.Icc 0 N, primeHigherPowTerm p) =
      ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]; rfl
  rw [← hsum_Icc]
  refine ⟨sub_nonneg.mpr
    (summable_primeHigherPowTerm.sum_le_tsum _ fun p _ ↦ primeHigherPowTerm_nonneg p), ?_⟩
  rw [sub_le_iff_le_add']
  refine summable_primeHigherPowTerm.tsum_le_of_sum_le fun s ↦ ?_
  let M : ℕ := max (N + 1) (s.sup id)
  have hsub : s ⊆ Finset.Icc 0 M := fun p hp ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have hsplit : Finset.Icc 0 M = Finset.Icc 0 N ∪ Finset.Icc (N + 1) M := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]
    have : N + 1 ≤ M := le_max_left _ _; omega
  have hdisj : Disjoint (Finset.Icc 0 N) (Finset.Icc (N + 1) M) :=
    Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega
  have htail_le : ∑ p ∈ Finset.Icc (N + 1) M, primeHigherPowTerm p ≤ 1 / (N : ℝ) := by
    calc ∑ p ∈ Finset.Icc (N + 1) M, primeHigherPowTerm p
        ≤ ∑ m ∈ Finset.Icc (N + 1) M, 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          unfold primeHigherPowTerm; split_ifs with hp
          · exact le_rfl
          · have hm2 : (2 : ℝ) ≤ m := by
              exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; omega)
            exact div_nonneg zero_le_one (by nlinarith)
      _ = 1 / (N : ℝ) - 1 / (M : ℝ) := by
          rw [sum_Icc_inv_mul_sub_one (by omega : 2 ≤ N + 1) (le_max_left (N + 1) _),
            Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      _ ≤ 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  calc ∑ p ∈ s, primeHigherPowTerm p
      ≤ ∑ p ∈ Finset.Icc 0 M, primeHigherPowTerm p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ primeHigherPowTerm_nonneg p
    _ = (∑ p ∈ Finset.Icc 0 N, primeHigherPowTerm p) +
          ∑ p ∈ Finset.Icc (N + 1) M, primeHigherPowTerm p := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ (∑ p ∈ Finset.Icc 0 N, primeHigherPowTerm p) + 1 / (N : ℝ) :=
        add_le_add_right htail_le _

private lemma sum_omitted_primePow_le {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) ∧
      (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) ≤
        4 / Real.sqrt (N : ℝ) := by
  have hnonneg : 0 ≤ ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1)) :=
    Finset.sum_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
  refine ⟨hnonneg, ?_⟩
  set S := Nat.sqrt N
  have hS_pos : 1 ≤ S := Nat.sqrt_pos.mpr (by omega)
  set Ps := (Nat.primesLE N).filter (· ≤ S)
  set Pl := (Nat.primesLE N).filter (fun p ↦ ¬ p ≤ S)
  have hunion : Ps ∪ Pl = Nat.primesLE N := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint Ps Pl := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [← hunion, Finset.sum_union hdisj]
  have hsmall : (∑ p ∈ Ps, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) ≤
      2 / Real.sqrt (N : ℝ) := by
    have hcard : Ps.card ≤ S :=
      (Finset.card_le_card fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpS⟩
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpP).2.pos, hpS⟩).trans (by simp)
    have hterm : ∀ p ∈ Ps, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1)) ≤ 2 / (N : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hlt : (N : ℝ) < (p : ℝ) ^ (p.log N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self hp_prime.one_lt N
      rw [pow_succ] at hlt
      have hpk : 0 < (p : ℝ) ^ (p.log N) := by positivity
      exact (div_le_div_iff₀ (mul_pos hpk (by linarith)) (by positivity)).mpr (by nlinarith)
    have hS_le : (S : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    have hN_pos : (0 : ℝ) < N := by positivity
    calc (∑ p ∈ Ps, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1)))
        ≤ ∑ _p ∈ Ps, (2 / (N : ℝ)) := Finset.sum_le_sum hterm
      _ = (Ps.card : ℝ) * (2 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (N : ℝ) * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hS_le) (by positivity)
      _ = 2 / Real.sqrt (N : ℝ) := by
          have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
          have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp [hN_pos.ne']; linarith
  have hlarge : (∑ p ∈ Pl, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) ≤
      2 / Real.sqrt (N : ℝ) := by
    by_cases hSN : S + 1 ≤ N
    · have hsub : Pl ⊆ Finset.Icc (S + 1) N := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hgt⟩
        exact Finset.mem_Icc.mpr ⟨by omega, (Nat.mem_primesLE.mp hpP).1⟩
      have h1 : (∑ p ∈ Pl, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))) ≤
          ∑ p ∈ Pl, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := Finset.sum_le_sum fun p hp ↦ by
        rcases Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1 with ⟨hpN, hp_prime⟩
        have hm : 1 ≤ p.log N := Nat.log_pos hp_prime.one_lt hpN
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
        have hpow : (p : ℝ) ≤ (p : ℝ) ^ (p.log N) := by
          simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (p : ℝ)) hm
        exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right hpow (by linarith))
      have h2 : (∑ p ∈ Pl, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 / (S : ℝ) := by
        calc (∑ p ∈ Pl, 1 / ((p : ℝ) * ((p : ℝ) - 1)))
            ≤ ∑ m ∈ Finset.Icc (S + 1) N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ by
                have hm2 : (2 : ℝ) ≤ m := by
                  exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; omega)
                exact div_nonneg zero_le_one (by nlinarith)
          _ = 1 / (S : ℝ) - 1 / (N : ℝ) := by
              rw [sum_Icc_inv_mul_sub_one (by omega : 2 ≤ S + 1) hSN,
                Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          _ ≤ 1 / (S : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      have hsqrt_lt : Real.sqrt (N : ℝ) ≤ 2 * (S : ℝ) := by
        have hlt_sq : (N : ℝ) < ((S + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast Nat.lt_succ_sqrt N
        have hle_2S : ((S + 1 : ℕ) : ℝ) ≤ 2 * (S : ℝ) := by
          have : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
          push_cast; linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity,
          hlt_sq.le.trans (pow_le_pow_left₀ (by positivity) hle_2S 2)⟩
      have hinv : 1 / (S : ℝ) ≤ 2 / Real.sqrt (N : ℝ) :=
        (div_le_div_iff₀ (Nat.cast_pos.mpr hS_pos) (Real.sqrt_pos.mpr (by positivity))).mpr
          (by linarith)
      exact h1.trans (h2.trans hinv)
    · have hempty : Pl = ∅ := by
        ext p; simp only [Pl, Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, _⟩, _⟩; omega
      rw [hempty, Finset.sum_empty]; positivity
  exact (add_le_add hsmall hlarge).trans_eq (by ring)

private lemma abs_sum_primePow_inv_sub_log_log_sub_le_explicit {X : ℝ} (hX : 2 ≤ X) :
    |(∑ q ∈ Nat.primePowersLE ⌊X⌋₊, (1 / (q : ℝ))) - Real.log (Real.log X) -
        (EulerProduct.meisselMertensConstant + ∑' p : ℕ, primeHigherPowTerm p)| ≤
      33 / Real.log X := by
  set N : ℕ := ⌊X⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hX
  have hX0 : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_le_2N : X ≤ 2 * (N : ℝ) := by
    have hlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hlog_le_4sqrt : Real.log X ≤ 4 * Real.sqrt (N : ℝ) := by
    have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0.le
    have hlog_eq : Real.log X = 2 * Real.log (Real.sqrt X) := by
      conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    have hlog_sqrt : Real.log (Real.sqrt X) ≤ Real.sqrt X :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX0)).trans (by linarith)
    have hsqrt_2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_X : Real.sqrt X ≤ 2 * Real.sqrt (N : ℝ) := by
      calc Real.sqrt X ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hX_le_2N
        _ = Real.sqrt 2 * Real.sqrt (N : ℝ) := Real.sqrt_mul zero_le_two (N : ℝ)
        _ ≤ 2 * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hsqrt_2 (Real.sqrt_nonneg _)
    linarith
  have hinv_sqrt : 1 / Real.sqrt (N : ℝ) ≤ 4 / Real.log X :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hlogX_pos).mpr (by linarith)
  have hinv_N : 1 / (N : ℝ) ≤ 2 / Real.log X := by
    have hlog_lt_X : Real.log X < X := by linarith [Real.log_le_sub_one_of_pos hX0]
    exact (div_le_div_iff₀ (by positivity) hlogX_pos).mpr (by linarith)
  have hmert := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hX
  rw [EulerProduct.mertensSecondSum_eq] at hmert
  obtain ⟨htail0, htail⟩ := tsum_primeHigherPowTerm_sub_sum_le hN2
  obtain ⟨homit0, homit⟩ := sum_omitted_primePow_le hN2
  rw [sum_primePowersLE_decomp N]
  set E₁ := (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ))) - Real.log (Real.log X) -
    EulerProduct.meisselMertensConstant
  set E₂ := (∑' p : ℕ, primeHigherPowTerm p) -
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))
  set E₃ := ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) ^ (p.log N) * ((p : ℝ) - 1))
  have halg : (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ))) +
      (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))) - E₃ -
      Real.log (Real.log X) -
      (EulerProduct.meisselMertensConstant + ∑' p : ℕ, primeHigherPowTerm p) =
      E₁ - (E₂ + E₃) := by dsimp only [E₁, E₂, E₃]; ring
  rw [halg]
  calc |E₁ - (E₂ + E₃)|
      ≤ |E₁| + |E₂ + E₃| := abs_sub _ _
    _ = |E₁| + E₂ + E₃ := by rw [abs_of_nonneg (add_nonneg htail0 homit0)]; ring
    _ ≤ 15 / Real.log X + 2 / Real.log X + 4 * (4 / Real.log X) := by
        have h3 : E₃ ≤ 4 * (4 / Real.log X) := homit.trans (by
          simpa [div_eq_mul_inv, mul_comm] using
            mul_le_mul_of_nonneg_left hinv_sqrt (by norm_num : (0 : ℝ) ≤ 4))
        linarith [htail.trans hinv_N]
    _ = 33 / Real.log X := by ring

/-- **Prime-power Mertens reciprocal-sum estimate**: there exist constants $c \in \mathbb{R}$ and
$C > 0$ such that for every $X \ge 2$,
$\bigl|\sum_{q \le X,\, q \text{ prime power}} \frac{1}{q} - \log\log X - c\bigr| \le
\frac{C}{\log X}$. -/
theorem exists_abs_sum_primePow_inv_sub_log_log_sub_le :
    ∃ c C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |(∑ q ∈ Nat.primePowersLE ⌊X⌋₊, (1 / (q : ℝ))) - Real.log (Real.log X) - c| ≤
        C / Real.log X :=
  ⟨EulerProduct.meisselMertensConstant + ∑' p : ℕ, primeHigherPowTerm p, 33, by norm_num,
    fun _ hX ↦ abs_sum_primePow_inv_sub_log_log_sub_le_explicit hX⟩

/-- Interval prime-power reciprocal-sum bound: for $2 \le Y \le X$,
$\sum_{Y < q \le X,\, q \text{ prime power}} \frac{1}{q} \le \log\bigl(\frac{\log X}{\log Y}\bigr) +
\frac{66}{\log Y}$. -/
theorem sum_primePow_inv_Ioc_le {Y X : ℝ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    (∑ q ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter IsPrimePow, (1 / (q : ℝ))) ≤
      Real.log (Real.log X / Real.log Y) + 66 / Real.log Y := by
  have hX : 2 ≤ X := hY.trans hYX
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsub : Nat.primePowersLE ⌊Y⌋₊ ⊆ Nat.primePowersLE ⌊X⌋₊ := fun q hq ↦ by
    rcases Nat.mem_primePowersLE.mp hq with ⟨hqY, hpp⟩
    exact Nat.mem_primePowersLE.mpr ⟨hqY.trans (Nat.floor_mono hYX), hpp⟩
  have hsdiff : (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter IsPrimePow =
      Nat.primePowersLE ⌊X⌋₊ \ Nat.primePowersLE ⌊Y⌋₊ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primePowersLE]
    exact ⟨fun ⟨⟨h1, h2⟩, hpp⟩ ↦ ⟨⟨h2, hpp⟩, fun ⟨hle, _⟩ ↦ by omega⟩,
      fun ⟨⟨h2, hpp⟩, hnot⟩ ↦ ⟨⟨Nat.lt_of_not_ge fun hle ↦ hnot ⟨hle, hpp⟩, h2⟩, hpp⟩⟩
  rw [hsdiff, Finset.sum_sdiff_eq_sub (f := fun q : ℕ ↦ 1 / (q : ℝ)) hsub,
    Real.log_div hlogX.ne' hlogY.ne']
  set SX := ∑ x ∈ Nat.primePowersLE ⌊X⌋₊, (1 / (x : ℝ))
  set SY := ∑ x ∈ Nat.primePowersLE ⌊Y⌋₊, (1 / (x : ℝ))
  set c := EulerProduct.meisselMertensConstant + ∑' p : ℕ, primeHigherPowTerm p
  have h1 : SX - Real.log (Real.log X) - c ≤ 33 / Real.log X :=
    (abs_le.mp (abs_sum_primePow_inv_sub_log_log_sub_le_explicit hX)).2
  have h2 : -(33 / Real.log Y) ≤ SY - Real.log (Real.log Y) - c :=
    (abs_le.mp (abs_sum_primePow_inv_sub_log_log_sub_le_explicit hY)).1
  have hdiv : 33 / Real.log X ≤ 33 / Real.log Y :=
    div_le_div_of_nonneg_left (by norm_num) hlogY (Real.log_le_log (by linarith) hYX)
  have h66 : 33 / Real.log Y + 33 / Real.log Y = 66 / Real.log Y := by ring
  linarith

/-- Existential interval prime-power reciprocal-sum bound for $2 \le Y \le X$. -/
theorem exists_sum_primePow_inv_Ioc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y X : ℝ, 2 ≤ Y → Y ≤ X →
      (∑ q ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter IsPrimePow, (1 / (q : ℝ))) ≤
        Real.log (Real.log X / Real.log Y) + C / Real.log Y :=
  ⟨66, by norm_num, fun _ _ hY hYX ↦ sum_primePow_inv_Ioc_le hY hYX⟩

/-- Unconditional upper bound $\sum_{q \le N} \frac{1}{q} \le \log\log N + C$ for all $N \ge 2$. -/
theorem exists_sum_primePow_inv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) ≤ Real.log (Real.log (N : ℝ)) + C := by
  obtain ⟨c, C₀, hC₀, hbound⟩ := exists_abs_sum_primePow_inv_sub_log_log_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨|c| + C₀ / Real.log 2 + 1, by positivity, fun N hN ↦ ?_⟩
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hfl : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  have hb := (abs_le.mp (hfl ▸ hbound (N : ℝ) hNR)).2
  have hdiv : C₀ / Real.log (N : ℝ) ≤ C₀ / Real.log 2 :=
    div_le_div_of_nonneg_left hC₀.le hlog2 (Real.log_le_log zero_lt_two hNR)
  linarith [le_abs_self c]

/-- Asymptotic upper bound: for every $\varepsilon > 0$, eventually
$\sum_{q \le N} \frac{1}{q} \le (1 + \varepsilon) \log\log N$. -/
theorem eventually_sum_primePow_inv_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) ≤
        (1 + ε) * Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_sum_primePow_inv_le
  have hll : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 3,
    (hll.const_mul_atTop hε).eventually_ge_atTop C] with N hN hlarge
  linarith [hC N (by omega)]

/-- **Prime Euler-product Mertens asymptotic bound**: there exist constants $c_1, c_2 > 0$ such
that for every $X \ge 2$,
$c_1 \log X \le \prod_{p \le X} (1 - 1 / p)^{-1} \le c_2 \log X$. -/
theorem exists_prod_prime_one_sub_inv_asymp :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ X : ℝ, 2 ≤ X →
      c₁ * Real.log X ≤ ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - 1 / (p : ℝ))⁻¹ ∧
        (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤ c₂ * Real.log X := by
  obtain ⟨C, hC_pos, hC⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₂ : ℝ := Real.exp Real.eulerMascheroniConstant + C / Real.log 2
  refine ⟨1, c₂, zero_lt_one, add_pos (Real.exp_pos _) (div_pos hC_pos hlog2), fun X hX ↦ ?_⟩
  rw [← EulerProduct.filter_Icc_one_prime_eq_primesLE]
  constructor
  · simpa only [one_mul] using EulerProduct.log_le_prod_floor_prime_one_sub_inv (by linarith)
  · rw [EulerProduct.prod_prime_one_sub_inv_eq_prod_div_sub_one]
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    have hub := (abs_le.mp (hC X hX)).2
    have hdiv : C / Real.log X ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC_pos.le hlog2 (Real.log_le_log zero_lt_two hX)
    exact (div_le_iff₀ hlogX).mp (by linarith)

/-- **Interval prime Euler-product asymptotic bound on $(y, z]$**: there exist constants
$c_1, c_2 > 0$ such that for all real numbers $2 \le y \le z$,
$c_1 \frac{\log y}{\log z} \le \prod_{y < p \le z} (1 - 1 / p) \le c_2 \frac{\log y}{\log z}$. -/
theorem exists_prod_prime_Ioc_one_sub_asymp :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      c₁ * (Real.log y / Real.log z) ≤
          (∏ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
        (∏ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
          c₂ * (Real.log y / Real.log z) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hprod⟩ := exists_prod_prime_one_sub_inv_asymp
  refine ⟨a₁ / a₂, a₂ / a₁, div_pos ha₁ ha₂, div_pos ha₂ ha₁, fun y z hy hyz ↦ ?_⟩
  have hz : 2 ≤ z := hy.trans hyz
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  obtain ⟨hy_lo, hy_hi⟩ := hprod y hy
  obtain ⟨hz_lo, hz_hi⟩ := hprod z hz
  set Py : ℝ := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹
  set Pz : ℝ := ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))⁻¹
  have hPy_pos : 0 < Py := lt_of_lt_of_le (mul_pos ha₁ hly) hy_lo
  have hPz_pos : 0 < Pz := lt_of_lt_of_le (mul_pos ha₁ hlz) hz_lo
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := fun p hp ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hpy, hpp⟩
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyz), hpp⟩
  have hsdiff : (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime =
      Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h2, hp⟩, fun ⟨hle, _⟩ ↦ by omega⟩,
      fun ⟨⟨h2, hp⟩, hnot⟩ ↦ ⟨⟨Nat.lt_of_not_ge fun hle ↦ hnot ⟨hle, hp⟩, h2⟩, hp⟩⟩
  have hprod_eq : (∏ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      Py / Pz := by
    rw [hsdiff]
    have hsplit : (∏ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) * Py = Pz :=
      Finset.prod_sdiff hsub
    have hinv : (∏ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) =
        (∏ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)))⁻¹ :=
      Finset.prod_inv_distrib (f := fun p : ℕ ↦ 1 - 1 / (p : ℝ))
    rw [hinv] at hsplit
    have hne : (∏ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      have hdiv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      linarith
    rw [eq_div_iff hPz_pos.ne', ← hsplit, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hprod_eq]
  exact ⟨(by ring : (a₁ / a₂) * (Real.log y / Real.log z) =
      (a₁ * Real.log y) / (a₂ * Real.log z)).trans_le (div_le_div₀ hPy_pos.le hy_lo hPz_pos hz_hi),
    (div_le_div₀ (by positivity) hy_hi (mul_pos ha₁ hlz) hz_lo).trans_eq (by ring)⟩

/-- **Interval prime Euler-product asymptotic bound on $[y, z]$**: there exist constants
$c_1, c_2 > 0$ such that for all real numbers $2 \le y \le z$,
$c_1 \frac{\log y}{\log z} \le \prod_{y \le p \le z} (1 - 1 / p) \le c_2 \frac{\log y}{\log z}$. -/
theorem exists_prod_prime_Icc_one_sub_asymp :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      c₁ * (Real.log y / Real.log z) ≤
          (∏ p ∈ (Finset.Icc ⌈y⌉₊ ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
        (∏ p ∈ (Finset.Icc ⌈y⌉₊ ⌊z⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
          c₂ * (Real.log y / Real.log z) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hIoc⟩ := exists_prod_prime_Ioc_one_sub_asymp
  refine ⟨b₁ / 2, b₂, by positivity, hb₂, fun y z hy hyz ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hIoc y z hy hyz
  set S_Ioc := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
  set S_Icc := (Finset.Icc ⌈y⌉₊ ⌊z⌋₊).filter Nat.Prime
  have hIoc_pos : 0 ≤ ∏ p ∈ S_Ioc, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    linarith [one_div_le_one_div_of_le two_pos hp2]
  have hly : 0 ≤ Real.log y / Real.log z :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  by_cases hceil : ⌊y⌋₊ < ⌈y⌉₊
  · have hset_eq : S_Icc = S_Ioc := by
      ext p; simp only [S_Icc, S_Ioc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hle_succ : ⌈y⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.ceil_le_floor_add_one y
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩
    rw [hset_eq]
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hly).trans hlo, hhi⟩
  · have hy_eq : ⌈y⌉₊ = ⌊y⌋₊ := le_antisymm (not_lt.mp hceil) (Nat.floor_le_ceil y)
    by_cases hp0 : (⌊y⌋₊).Prime
    · have hmem : ⌊y⌋₊ ∈ S_Icc :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_eq.le, Nat.floor_mono hyz⟩, hp0⟩
      have herase : S_Icc.erase ⌊y⌋₊ = S_Ioc := by
        ext p; simp only [S_Icc, S_Ioc, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_Ioc, hy_eq]
        exact ⟨fun ⟨hne, ⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨by omega, ⟨by omega, h2⟩, hp⟩⟩
      have hfactor : (∏ p ∈ S_Icc, (1 - 1 / (p : ℝ))) =
          (1 - 1 / (⌊y⌋₊ : ℝ)) * ∏ p ∈ S_Ioc, (1 - 1 / (p : ℝ)) := by
        rw [← Finset.mul_prod_erase S_Icc (fun p : ℕ ↦ 1 - 1 / (p : ℝ)) hmem, herase]
      have hp2 : (2 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hp0.two_le
      have hf_lo : 1 / 2 ≤ 1 - 1 / (⌊y⌋₊ : ℝ) := by
        linarith [one_div_le_one_div_of_le two_pos hp2]
      have hf_hi : 1 - 1 / (⌊y⌋₊ : ℝ) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ 1 / (⌊y⌋₊ : ℝ) by positivity]
      rw [hfactor]
      exact ⟨(by ring : (b₁ / 2) * (Real.log y / Real.log z) =
          (1 / 2) * (b₁ * (Real.log y / Real.log z))).trans_le
          (mul_le_mul hf_lo hlo (mul_nonneg hb₁.le hly) (by linarith)),
        (mul_le_mul_of_nonneg_right hf_hi hIoc_pos).trans (by rwa [one_mul])⟩
    · have hset_eq : S_Icc = S_Ioc := by
        ext p; simp only [S_Icc, S_Ioc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hy_eq]
        refine ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨?_, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact False.elim (hp0 hp)
        · exact hlt
      rw [hset_eq]
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hly).trans hlo, hhi⟩
end MertensEstimates

end Papers.arxiv_2112_03726
