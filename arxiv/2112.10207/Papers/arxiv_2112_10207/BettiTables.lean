module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.HerzogKuhl
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti

import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Additivity
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Subset-Sum Power Ideals and Graded Betti Tables

In `MvPolynomial (Fin (r + 1)) K` (modeling $R = K[t_0, t_1, \dots, t_r]$ with `X 0` for $t_0$ and
`X i.succ` for $t_1, \dots, t_r$), this module formalizes the subset-sum linear forms
$t_S = \sum_{i \in S} t_i$ and $t_{S, 0} = t_0 + t_S$, the homogeneous subset-sum power ideals
$I_r^{(d)} = \langle (t_0 + t_S)^d : S \subseteq [r] \rangle$, and their graded Betti tables in
standard Lean axioms:

1. **Subset-sum power ideals, binomial difference powers, and Artinian quotients**:
   we prove $(b - a)^{2d - 1} \in \langle a^d, b^d \rangle$ for $d \ge 1$ in any commutative ring,
   deduce $t_i^{2d - 1} \in I_r^{(d)}$, the $r = 1$ reduction
   $t_1^{2n - 1} \in I_1^{(n)} = \langle t_0^n, (t_0 + t_1)^n \rangle$, and finite generation of
   $K[t_0, \dots, t_r] / I_r^{(d)}$ as a $K$-module for $d \ge 1$, and state the multi-variable
   membership conjecture $(t_1 \cdots t_r)^{2n - 1} \in I_r^{(nr)}$.
2. **Graded Betti tables of $K[t_0, \dots, t_r] / I_r^{(d)}$**:
   we prove the complete $r = 1$ Betti table formula unconditionally over any field $K$ for all
   $d \ge 1$ via the weighted Koszul resolution of the weakly regular sequence
   $(t_0^d, (t_0 + t_1)^d)$, formulate the conjectured $r = 2$ Betti table for $d \ge 2$, establish
   that the zeroth alternating Betti moment vanishes for every finite-dimensional graded
   $K[t_0, \dots, t_r]$-module, refute the printed $r = 3$ Betti table formula for all $d \ge 1$
   over every field $K$ (including $K = \mathbb{Q}$, $d = 3$), and formulate the repaired $r = 3$
   Betti table conjecture whose alternating sum vanishes for all $d \ge 1$.

## Main declarations

* `Papers.«arxiv-2112.10207».subsetSumVar`, `Papers.«arxiv-2112.10207».shiftedSubsetSumVar`,
  `Papers.«arxiv-2112.10207».subsetPowerIdeal`: $t_S$, $t_{S, 0}$, and $I_r^{(d)}$.
* `Papers.«arxiv-2112.10207».sub_pow_two_mul_sub_one_mem_span_pow`,
  `Papers.«arxiv-2112.10207».X_succ_pow_two_mul_sub_one_mem_subsetPowerIdeal`,
  `Papers.«arxiv-2112.10207».prod_vars_pow_mem_subsetPowerIdeal_one`,
  `Papers.«arxiv-2112.10207».moduleFinite_quotient_subsetPowerIdeal`,
  `Papers.«arxiv-2112.10207».MoreVariablesConjecture`: binomial difference-power membership, $r = 1$
  reduction, $K$-finiteness of $R / I_r^{(d)}$, and the general $r \ge 2$ conjecture.
* `Papers.«arxiv-2112.10207».isHomogeneous_subsetPowerIdeal`,
  `Papers.«arxiv-2112.10207».subsetPowerQuotientObj`,
  `Papers.«arxiv-2112.10207».subsetPowerBettiSeries`,
  `Papers.«arxiv-2112.10207».subsetPowerBettiTableEntry`: graded quotient module and Betti table
  entries of $R / I_r^{(d)}$.
* `Papers.«arxiv-2112.10207».bettiTableR1Formula`,
  `Papers.«arxiv-2112.10207».subsetPowerBettiTableEntry_one`,
  `Papers.«arxiv-2112.10207».subsetPowerBettiTableEntry_one_values`: unconditional proof of the
  $r = 1$ Betti table.
* `Papers.«arxiv-2112.10207».bettiTableR2Formula`,
  `Papers.«arxiv-2112.10207».BettiTableR2ConjectureAt`,
  `Papers.«arxiv-2112.10207».BettiTableR2Conjecture`: conjectured $r = 2$ Betti table.
* `Papers.«arxiv-2112.10207».polyBettiMoment_zero_eq_zero_of_moduleFinite`,
  `Papers.«arxiv-2112.10207».printedBettiTableR3Formula`,
  `Papers.«arxiv-2112.10207».PrintedBettiTableR3At`,
  `Papers.«arxiv-2112.10207».not_printedBettiTableR3At`,
  `Papers.«arxiv-2112.10207».not_printedBettiTableR3At_rat_three`,
  `Papers.«arxiv-2112.10207».bettiTableR3Formula`,
  `Papers.«arxiv-2112.10207».BettiTableR3Conjecture`,
  `Papers.«arxiv-2112.10207».alternatingSum_bettiTableR3Formula_eq_zero`: refutation of the printed
  $r = 3$ table and statement of the repaired $r = 3$ Betti table conjecture.

## Source correspondence

* `main.tex` (`\label{sect:openproblems}`, Section 4.1, lines
  578–588, and `\label{Conj:more variables}`): `subsetSumVar`, `shiftedSubsetSumVar`,
  `subsetPowerIdeal`, `MoreVariablesConjecture`, `sub_pow_two_mul_sub_one_mem_span_pow`,
  `prod_vars_pow_mem_subsetPowerIdeal_one`, `moduleFinite_quotient_subsetPowerIdeal`.
* `main.tex` (Section 4.2, lines 591–703, TikZ Betti tables for
  $r = 1, 2, 3$): `subsetPowerQuotientObj`, `subsetPowerBettiTableEntry`,
  `subsetPowerBettiTableEntry_one`, `BettiTableR2Conjecture`, `PrintedBettiTableR3At`,
  `not_printedBettiTableR3At`, `BettiTableR3Conjecture`.
-/

public section

open scoped BigOperators DirectSum LaurentPolynomial

namespace Papers.arxiv_2112_10207

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### Subset-sum linear forms, power ideals, and Artinian quotients -/

/-- For a subset `S ⊆ {0, …, r - 1}`, the linear form `t_S = ∑_{i ∈ S} X i.succ` in
`MvPolynomial (Fin (r + 1)) K`, where `X 0` represents `t_0` and `X i.succ` represents `t_{i+1}`. -/
noncomputable def subsetSumVar (K : Type*) [CommSemiring K] {r : ℕ}
    (S : Finset (Fin r)) : MvPolynomial (Fin (r + 1)) K :=
  ∑ i ∈ S, MvPolynomial.X i.succ

/-- Definitional formula for `subsetSumVar`. -/
theorem subsetSumVar_def (K : Type*) [CommSemiring K] {r : ℕ} (S : Finset (Fin r)) :
    subsetSumVar K S = ∑ i ∈ S, MvPolynomial.X i.succ := by
  rfl

/-- The subset-sum linear form of the empty set is `0`. -/
@[simp, grind =]
theorem subsetSumVar_empty (K : Type*) [CommSemiring K] {r : ℕ} :
    subsetSumVar K (∅ : Finset (Fin r)) = 0 := by
  simp [subsetSumVar_def]

/-- The subset-sum linear form of a singleton `{i}` is `X i.succ`. -/
@[simp, grind =]
theorem subsetSumVar_singleton (K : Type*) [CommSemiring K] {r : ℕ} (i : Fin r) :
    subsetSumVar K ({i} : Finset (Fin r)) = MvPolynomial.X i.succ := by
  simp [subsetSumVar_def]

/-- The shifted subset-sum linear form `t_{S, 0} = t_0 + t_S = X 0 + subsetSumVar K S` in
`MvPolynomial (Fin (r + 1)) K`. -/
noncomputable def shiftedSubsetSumVar (K : Type*) [CommSemiring K] {r : ℕ}
    (S : Finset (Fin r)) : MvPolynomial (Fin (r + 1)) K :=
  MvPolynomial.X 0 + subsetSumVar K S

/-- Definitional formula for `shiftedSubsetSumVar`. -/
theorem shiftedSubsetSumVar_def (K : Type*) [CommSemiring K] {r : ℕ} (S : Finset (Fin r)) :
    shiftedSubsetSumVar K S = MvPolynomial.X 0 + subsetSumVar K S := by
  rfl

/-- On the empty subset, `shiftedSubsetSumVar K ∅` equals the distinguished variable `X 0`. -/
@[simp, grind =]
theorem shiftedSubsetSumVar_empty (K : Type*) [CommSemiring K] {r : ℕ} :
    shiftedSubsetSumVar K (∅ : Finset (Fin r)) = MvPolynomial.X 0 := by
  simp [shiftedSubsetSumVar_def]

/-- On a singleton `{i}`, `shiftedSubsetSumVar K {i}` equals `X 0 + X i.succ`. -/
@[simp, grind =]
theorem shiftedSubsetSumVar_singleton (K : Type*) [CommSemiring K] {r : ℕ} (i : Fin r) :
    shiftedSubsetSumVar K ({i} : Finset (Fin r)) = MvPolynomial.X 0 + MvPolynomial.X i.succ := by
  simp [shiftedSubsetSumVar_def]

/-- The homogeneous ideal `I_r^{(d)} = ⟨(t_0 + t_S)^d : S ⊆ [r]⟩` in `MvPolynomial (Fin (r + 1)) K`
generated by the `d`-th powers of all shifted subset-sum linear forms. -/
noncomputable def subsetPowerIdeal (K : Type*) [CommSemiring K] (r d : ℕ) :
    Ideal (MvPolynomial (Fin (r + 1)) K) :=
  Ideal.span { (shiftedSubsetSumVar K S) ^ d | S : Finset (Fin r) }

/-- Definitional formula for `subsetPowerIdeal`. -/
theorem subsetPowerIdeal_def (K : Type*) [CommSemiring K] (r d : ℕ) :
    subsetPowerIdeal K r d =
      Ideal.span { (shiftedSubsetSumVar K S) ^ d | S : Finset (Fin r) } := by
  rfl

/-- Every generator `(shiftedSubsetSumVar K S) ^ d` belongs to `subsetPowerIdeal K r d`. -/
theorem shiftedSubsetSumVar_pow_mem_subsetPowerIdeal (K : Type*) [CommSemiring K] {r : ℕ}
    (d : ℕ) (S : Finset (Fin r)) :
    (shiftedSubsetSumVar K S) ^ d ∈ subsetPowerIdeal K r d := by
  rw [subsetPowerIdeal_def]
  exact Ideal.subset_span ⟨S, rfl⟩

/-- The `d`-th power `X 0 ^ d` of `t_0` belongs to `subsetPowerIdeal K r d`. -/
theorem X_zero_pow_mem_subsetPowerIdeal (K : Type*) [CommSemiring K] (r d : ℕ) :
    (MvPolynomial.X (0 : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) K) ^ d ∈
      subsetPowerIdeal K r d := by
  simpa using shiftedSubsetSumVar_pow_mem_subsetPowerIdeal K d (∅ : Finset (Fin r))

/-- Instance at fixed `(r, n)` of the multi-variable monomial power membership statement
`(t_1 ⋯ t_r)^{2n - 1} ∈ I_r^{(nr)}`. -/
def MoreVariablesConjectureAt (K : Type*) [CommSemiring K] (r n : ℕ) : Prop :=
  (∏ i : Fin r, (MvPolynomial.X i.succ : MvPolynomial (Fin (r + 1)) K)) ^ (2 * n - 1) ∈
    subsetPowerIdeal K r (n * r)

/-- Definitional formula for `MoreVariablesConjectureAt`. -/
theorem moreVariablesConjectureAt_def (K : Type*) [CommSemiring K] (r n : ℕ) :
    MoreVariablesConjectureAt K r n =
      ((∏ i : Fin r, (MvPolynomial.X i.succ : MvPolynomial (Fin (r + 1)) K)) ^ (2 * n - 1) ∈
        subsetPowerIdeal K r (n * r)) := by
  rfl

/-- Unfolding equivalence for `MoreVariablesConjectureAt`. -/
@[grind =]
theorem moreVariablesConjectureAt_iff (K : Type*) [CommSemiring K] (r n : ℕ) :
    MoreVariablesConjectureAt K r n ↔
      (∏ i : Fin r, (MvPolynomial.X i.succ : MvPolynomial (Fin (r + 1)) K)) ^ (2 * n - 1) ∈
        subsetPowerIdeal K r (n * r) := by
  rfl

/-- Open conjecture that for all `r ≥ 2` and `n ≥ 1`, the monomial power `(t_1 ⋯ t_r)^{2n - 1}`
belongs to the subset-sum power ideal `I_r^{(nr)}`. -/
def MoreVariablesConjecture (K : Type*) [CommSemiring K] : Prop :=
  ∀ r n : ℕ, 2 ≤ r → 1 ≤ n → MoreVariablesConjectureAt K r n

/-- Definitional formula for `MoreVariablesConjecture`. -/
theorem moreVariablesConjecture_def (K : Type*) [CommSemiring K] :
    MoreVariablesConjecture K = ∀ r n : ℕ, 2 ≤ r → 1 ≤ n → MoreVariablesConjectureAt K r n := by
  rfl

/-- Unfolding equivalence for `MoreVariablesConjecture`. -/
@[grind =]
theorem moreVariablesConjecture_iff (K : Type*) [CommSemiring K] :
    MoreVariablesConjecture K ↔ ∀ r n : ℕ, 2 ≤ r → 1 ≤ n → MoreVariablesConjectureAt K r n := by
  rfl

/-- In any commutative ring `R`, for `a, b : R` and `1 ≤ d`, the odd power `(b - a) ^ (2 * d - 1)`
belongs to `Ideal.span {a ^ d, b ^ d}`. -/
theorem sub_pow_two_mul_sub_one_mem_span_pow {R : Type*} [CommRing R] (a b : R) {d : ℕ}
    (hd : 1 ≤ d) :
    (b - a) ^ (2 * d - 1) ∈ Ideal.span ({a ^ d, b ^ d} : Set R) := by
  have hodd : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
  let N := 2 * (d - 1) + 1
  change (b - a) ^ (2 * d - 1) ∈ _
  rw [hodd, show 2 * (d - 1) + 1 = N from rfl, sub_eq_add_neg, add_pow]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpigeon : d ≤ m ∨ d ≤ N - m := by omega
  rcases hpigeon with hdm | hdn
  · have hbm : b ^ m = b ^ (m - d) * b ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hdm]
    have hfac : b ^ m * (-a) ^ (N - m) * (N.choose m : R) =
        (b ^ (m - d) * (-a) ^ (N - m) * (N.choose m : R)) * b ^ d := by
      rw [hbm]
      ring
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · have ham : (-a) ^ (N - m) = ((-1 : R) ^ (N - m) * a ^ (N - m - d)) * a ^ d := by
      rw [neg_eq_neg_one_mul a, mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hdn]
    have hfac : b ^ m * (-a) ^ (N - m) * (N.choose m : R) =
        (b ^ m * (-1 : R) ^ (N - m) * a ^ (N - m - d) * (N.choose m : R)) * a ^ d := by
      rw [ham]
      ring
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- Over any commutative ring `K`, for `1 ≤ d` and `i : Fin r`, the `(2 * d - 1)`-th power of
`X i.succ` belongs to `subsetPowerIdeal K r d`. -/
theorem X_succ_pow_two_mul_sub_one_mem_subsetPowerIdeal (K : Type*) [CommRing K] (r : ℕ) {d : ℕ}
    (hd : 1 ≤ d) (i : Fin r) :
    (MvPolynomial.X i.succ : MvPolynomial (Fin (r + 1)) K) ^ (2 * d - 1) ∈
      subsetPowerIdeal K r d := by
  have hdiff : (MvPolynomial.X i.succ : MvPolynomial (Fin (r + 1)) K) =
      shiftedSubsetSumVar K {i} - shiftedSubsetSumVar K ∅ := by
    simp [add_sub_cancel_left]
  rw [hdiff]
  refine Ideal.span_le.mpr ?_
    (sub_pow_two_mul_sub_one_mem_span_pow (shiftedSubsetSumVar K ∅) (shiftedSubsetSumVar K {i}) hd)
  rintro _ (rfl | rfl)
  · exact shiftedSubsetSumVar_pow_mem_subsetPowerIdeal K d ∅
  · exact shiftedSubsetSumVar_pow_mem_subsetPowerIdeal K d {i}

/-- Over any commutative ring `K` and `1 ≤ d`, every coordinate variable `X j` (`j : Fin (r + 1)`)
has `(2 * d - 1)`-th power in `subsetPowerIdeal K r d`. -/
theorem X_pow_two_mul_sub_one_mem_subsetPowerIdeal (K : Type*) [CommRing K] (r : ℕ) {d : ℕ}
    (hd : 1 ≤ d) (j : Fin (r + 1)) :
    (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) K) ^ (2 * d - 1) ∈
      subsetPowerIdeal K r d := by
  refine Fin.cases ?_ (fun i ↦ X_succ_pow_two_mul_sub_one_mem_subsetPowerIdeal K r hd i) j
  have hexp : 2 * d - 1 = (d - 1) + d := by omega
  rw [hexp, pow_add]
  exact Ideal.mul_mem_left _ _ (X_zero_pow_mem_subsetPowerIdeal K r d)

/-- Unconditional `r = 1` case of the subset-sum power membership problem: for `1 ≤ n`,
`(∏ i : Fin 1, X i.succ) ^ (2 * n - 1) ∈ subsetPowerIdeal K 1 n`. -/
theorem prod_vars_pow_mem_subsetPowerIdeal_one (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    (∏ i : Fin 1, (MvPolynomial.X i.succ : MvPolynomial (Fin 2) K)) ^ (2 * n - 1) ∈
      subsetPowerIdeal K 1 n := by
  rw [Fin.prod_univ_one]
  exact X_succ_pow_two_mul_sub_one_mem_subsetPowerIdeal K 1 hn 0

/-- At `r = 1`, `MoreVariablesConjectureAt K 1 n` holds unconditionally for all `1 ≤ n`. -/
theorem moreVariablesConjectureAt_one (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    MoreVariablesConjectureAt K 1 n := by
  rw [moreVariablesConjectureAt_iff, mul_one]
  exact prod_vars_pow_mem_subsetPowerIdeal_one K hn

/-- Over any commutative ring `K` and `1 ≤ d`, the quotient `MvPolynomial (Fin (r + 1)) K ⧸
subsetPowerIdeal K r d` is finitely generated as a `K`-module (hence finite-dimensional when `K` is
a field). -/
theorem moduleFinite_quotient_subsetPowerIdeal (K : Type*) [CommRing K] (r : ℕ) {d : ℕ}
    (hd : 1 ≤ d) :
    Module.Finite K (MvPolynomial (Fin (r + 1)) K ⧸ subsetPowerIdeal K r d) := by
  classical
  let N := 2 * d - 1
  let I := subsetPowerIdeal K r d
  let box : Finset (Fin (r + 1) →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range N).image Finsupp.equivFunOnFinite.symm
  let gen : Finset (MvPolynomial (Fin (r + 1)) K ⧸ I) :=
    box.image fun e ↦ Ideal.Quotient.mk I (MvPolynomial.monomial e 1)
  let W : Submodule K (MvPolynomial (Fin (r + 1)) K ⧸ I) :=
    Submodule.span K (gen : Set (MvPolynomial (Fin (r + 1)) K ⧸ I))
  have htop : W = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    induction y using Quotient.inductionOn' with
    | h f =>
      change Ideal.Quotient.mk I f ∈ W
      rw [MvPolynomial.as_sum f, map_sum]
      refine W.sum_mem fun e _ ↦ ?_
      have hsmul : Ideal.Quotient.mk I (MvPolynomial.monomial e (f.coeff e)) =
          f.coeff e • Ideal.Quotient.mk I (MvPolynomial.monomial e 1) := by
        symm
        rw [← Ideal.Quotient.mkₐ_eq_mk K I, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul,
          mul_one]
      rw [hsmul]
      refine W.smul_mem (f.coeff e) ?_
      by_cases hall : ∀ j : Fin (r + 1), e j < N
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, ?_, rfl⟩))
        refine Finset.mem_image.mpr ⟨fun j ↦ e j, ?_, by ext j; rfl⟩
        exact Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (hall j)
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hle : Finsupp.single j₀ N ≤ e := fun j ↦ by
          by_cases hjj : j = j₀
          · subst hjj
            simpa using hj₀
          · rw [Finsupp.single_eq_of_ne hjj]
            exact Nat.zero_le _
        have hmon : (MvPolynomial.monomial e 1 : MvPolynomial (Fin (r + 1)) K) =
            MvPolynomial.monomial (e - Finsupp.single j₀ N) 1 *
              (MvPolynomial.X j₀ : MvPolynomial (Fin (r + 1)) K) ^ N := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
            tsub_add_cancel_of_le hle]
        have hmem : (MvPolynomial.monomial e 1 : MvPolynomial (Fin (r + 1)) K) ∈ I := by
          rw [hmon]
          exact Ideal.mul_mem_left _ _ (X_pow_two_mul_sub_one_mem_subsetPowerIdeal K r hd j₀)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
        exact W.zero_mem
  exact ⟨⟨gen, htop⟩⟩

/-! ### Graded quotient object and graded Betti table of `I_r^{(d)}` -/

private theorem shiftedSubsetSumVar_mem_mvPolynomialGrade_one (K : Type*) [CommRing K] {r : ℕ}
    (S : Finset (Fin r)) :
    shiftedSubsetSumVar K S ∈ TauCeti.mvPolynomialGrade (Fin (r + 1)) K 1 := by
  rw [shiftedSubsetSumVar_def, subsetSumVar_def]
  exact Submodule.add_mem _ (TauCeti.X_mem_mvPolynomialGrade_one (Fin (r + 1)) K 0)
    (Submodule.sum_mem _ fun i _ ↦ TauCeti.X_mem_mvPolynomialGrade_one (Fin (r + 1)) K i.succ)

private theorem shiftedSubsetSumVar_pow_mem_mvPolynomialGrade (K : Type*) [CommRing K] {r : ℕ}
    (d : ℕ) (S : Finset (Fin r)) :
    (shiftedSubsetSumVar K S) ^ d ∈ TauCeti.mvPolynomialGrade (Fin (r + 1)) K (d : ℤ) := by
  simpa using SetLike.pow_mem_graded d (shiftedSubsetSumVar_mem_mvPolynomialGrade_one K S)

/-- For every commutative ring `K` and `r, d : ℕ`, `subsetPowerIdeal K r d` is homogeneous with
respect to the standard `ℤ`-grading `TauCeti.mvPolynomialGrade (Fin (r + 1)) K`. -/
theorem isHomogeneous_subsetPowerIdeal (K : Type*) [CommRing K] (r d : ℕ) :
    (subsetPowerIdeal K r d).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin (r + 1)) K) := by
  rw [subsetPowerIdeal_def]
  exact Ideal.homogeneous_span _ _ fun _ ⟨S, hS⟩ ↦
    hS ▸ ⟨(d : ℤ), shiftedSubsetSumVar_pow_mem_mvPolynomialGrade K d S⟩

/-- The graded quotient `MvPolynomial (Fin (r + 1)) K ⧸ subsetPowerIdeal K r d` as an object of
`TauCeti.GradedModuleCat.{0}`. -/
noncomputable def subsetPowerQuotientObj (K : Type) [CommRing K] (r d : ℕ) :
    TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K) :=
  TauCeti.quotientIdealObj (Fin (r + 1)) K (subsetPowerIdeal K r d)
    (isHomogeneous_subsetPowerIdeal K r d)

/-- Definitional formula for `subsetPowerQuotientObj`. -/
theorem subsetPowerQuotientObj_def (K : Type) [CommRing K] (r d : ℕ) :
    subsetPowerQuotientObj K r d =
      TauCeti.quotientIdealObj (Fin (r + 1)) K (subsetPowerIdeal K r d)
        (isHomogeneous_subsetPowerIdeal K r d) := by
  rfl

/-- `subsetPowerQuotientObj K r d` is finitely generated over `MvPolynomial (Fin (r + 1)) K`. -/
instance instModuleFiniteSubsetPowerQuotientObj (K : Type) [CommRing K] (r d : ℕ) :
    Module.Finite (MvPolynomial (Fin (r + 1)) K) (subsetPowerQuotientObj K r d) :=
  inferInstanceAs
    (Module.Finite (MvPolynomial (Fin (r + 1)) K)
      (TauCeti.quotientIdealObj (Fin (r + 1)) K (subsetPowerIdeal K r d)
        (isHomogeneous_subsetPowerIdeal K r d)))

/-- For `1 ≤ d`, `subsetPowerQuotientObj K r d` is finitely generated as a `K`-module. -/
theorem moduleFinite_subsetPowerQuotientObj (K : Type) [CommRing K] (r : ℕ) {d : ℕ}
    (hd : 1 ≤ d) :
    Module.Finite K (subsetPowerQuotientObj K r d) :=
  moduleFinite_quotient_subsetPowerIdeal K r hd

/-- The bigraded Betti Poincaré series of `subsetPowerQuotientObj K r d` over a field `K`. -/
noncomputable def subsetPowerBettiSeries (K : Type) [Field K] (r d : ℕ) :
    TauCeti.Bigraded.Series :=
  TauCeti.polyBettiSeries (subsetPowerQuotientObj K r d)

/-- Definitional formula for `subsetPowerBettiSeries`. -/
theorem subsetPowerBettiSeries_def (K : Type) [Field K] (r d : ℕ) :
    subsetPowerBettiSeries K r d = TauCeti.polyBettiSeries (subsetPowerQuotientObj K r d) := by
  rfl

/-- The Eisenbud–Macaulay2 graded Betti table entry of `subsetPowerQuotientObj K r d` in row
`row : ℤ` and homological column `col : ℕ`. -/
noncomputable def subsetPowerBettiTableEntry (K : Type) [Field K] (r d : ℕ)
    (row : ℤ) (col : ℕ) : ℕ :=
  TauCeti.Bigraded.bettiTableEntry (subsetPowerBettiSeries K r d) row col

/-- Definitional formula for `subsetPowerBettiTableEntry`. -/
theorem subsetPowerBettiTableEntry_def (K : Type) [Field K] (r d : ℕ) (row : ℤ) (col : ℕ) :
    subsetPowerBettiTableEntry K r d row col =
      TauCeti.Bigraded.bettiTableEntry (subsetPowerBettiSeries K r d) row col := by
  rfl

/-- Each Betti table entry in row `row` and column `col` equals the graded Betti number
`polyBetti (subsetPowerQuotientObj K r d) col (col + row)`. -/
@[simp, grind =]
theorem subsetPowerBettiTableEntry_eq_polyBetti (K : Type) [Field K] (r d : ℕ)
    (row : ℤ) (col : ℕ) :
    subsetPowerBettiTableEntry K r d row col =
      TauCeti.polyBetti (subsetPowerQuotientObj K r d) col ((col : ℤ) + row) := by
  rw [subsetPowerBettiTableEntry_def, TauCeti.Bigraded.bettiTableEntry_def,
    subsetPowerBettiSeries_def, TauCeti.coeff_polyBettiSeries_natCast]

/-! ### Unconditional proof of the `r = 1` Betti table -/

/-- Closed-form Betti table formula for `K[t_0, t_1] ⧸ I_1^{(d)}`: `1` at `(0, 0)`, `2` at
`(d - 1, 1)`, `1` at `(2d - 2, 2)`, and `0` elsewhere. -/
def bettiTableR1Formula (d : ℕ) (row : ℤ) (col : ℕ) : ℕ :=
  if col = 0 ∧ row = 0 then 1
  else if col = 1 ∧ row = (d : ℤ) - 1 then 2
  else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 1
  else 0

/-- Definitional formula for `bettiTableR1Formula`. -/
theorem bettiTableR1Formula_def (d : ℕ) (row : ℤ) (col : ℕ) :
    bettiTableR1Formula d row col =
      if col = 0 ∧ row = 0 then 1
      else if col = 1 ∧ row = (d : ℤ) - 1 then 2
      else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 1
      else 0 := by
  rfl

private noncomputable def r1GenSeq (K : Type*) [CommSemiring K] (d : ℕ) :
    Fin 2 → MvPolynomial (Fin 2) K :=
  ![(MvPolynomial.X 0) ^ d, (MvPolynomial.X 0 + MvPolynomial.X 1) ^ d]

private theorem subsetPowerIdeal_one_eq_span_range (K : Type*) [CommSemiring K] (d : ℕ) :
    subsetPowerIdeal K 1 d = Ideal.span (Set.range (r1GenSeq K d)) := by
  rw [subsetPowerIdeal_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨S, rfl⟩
    have hsub : S ⊆ ({0} : Finset (Fin 1)) := fun x _ ↦ by
      rw [Finset.mem_singleton]
      exact Fin.eq_zero x
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact ⟨0, by simp [r1GenSeq]⟩
    · exact ⟨1, by simp [r1GenSeq]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨∅, by simp [r1GenSeq]⟩
    · exact ⟨{0}, by simp [r1GenSeq]⟩

private theorem r1GenSeq_mem_mvPolynomialGrade (K : Type*) [CommRing K] (d : ℕ) (i : Fin 2) :
    r1GenSeq K d i ∈ TauCeti.mvPolynomialGrade (Fin 2) K (d : ℤ) := by
  fin_cases i
  · simpa [r1GenSeq] using
      SetLike.pow_mem_graded d (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) K 0)
  · have hsum : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∈
        TauCeti.mvPolynomialGrade (Fin 2) K 1 :=
      Submodule.add_mem _ (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) K 0)
        (TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) K 1)
    simpa [r1GenSeq] using SetLike.pow_mem_graded d hsum

private theorem isWeaklyRegular_r1GenSeq (K : Type) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    IsWeaklyRegular (MvPolynomial (Fin 2) K) (List.ofFn (r1GenSeq K d)) := by
  let x0 : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  have hX := MvPolynomial.isWeaklyRegular_map_X (R := K) [(0 : Fin 2), 1] (by decide)
  rw [List.map_cons, List.map_singleton, isWeaklyRegular_cons_iff'] at hX
  rw [List.map_singleton, isWeaklyRegular_singleton_iff] at hX
  have hquot_eq :
      Ideal.Quotient.mk (Ideal.span {x0}) (x0 + x1) = Ideal.Quotient.mk (Ideal.span {x0}) x1 := by
    rw [Ideal.Quotient.eq, add_sub_cancel_right]
    exact Ideal.mem_span_singleton_self x0
  have h0_sum_d : IsWeaklyRegular (MvPolynomial (Fin 2) K) [x0, (x0 + x1) ^ d] := by
    rw [isWeaklyRegular_cons_iff', List.map_singleton, isWeaklyRegular_singleton_iff, map_pow,
      hquot_eq]
    exact ⟨hX.1, hX.2.pow d⟩
  have hsum_d_0 : IsWeaklyRegular (MvPolynomial (Fin 2) K) [(x0 + x1) ^ d, x0] := by
    refine TauCeti.isWeaklyRegular_of_perm_mvPolynomialGrade h0_sum_d (List.Perm.swap _ _ [])
      fun f hf ↦ ?_
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ⟨1, le_rfl, TauCeti.X_mem_mvPolynomialGrade_one (Fin 2) K 0⟩
    · rcases List.mem_singleton.mp hf' with rfl
      exact ⟨d, hd, r1GenSeq_mem_mvPolynomialGrade K d 1⟩
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hsum_d_0
  have hsum_d_0_d : IsWeaklyRegular (MvPolynomial (Fin 2) K) [(x0 + x1) ^ d, x0 ^ d] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hsum_d_0.1, hsum_d_0.2.pow d⟩
  have hofFn : List.ofFn (r1GenSeq K d) = [x0 ^ d, (x0 + x1) ^ d] := by
    simp [r1GenSeq, x0, x1]
  rw [hofFn]
  refine TauCeti.isWeaklyRegular_of_perm_mvPolynomialGrade hsum_d_0_d (List.Perm.swap _ _ [])
    fun f hf ↦ ?_
  rcases List.mem_cons.mp hf with rfl | hf'
  · exact ⟨d, hd, r1GenSeq_mem_mvPolynomialGrade K d 1⟩
  · rcases List.mem_singleton.mp hf' with rfl
    exact ⟨d, hd, r1GenSeq_mem_mvPolynomialGrade K d 0⟩

/-- Over any field `K` and any `1 ≤ d`, the graded Betti table of `K[t_0, t_1] ⧸ I_1^{(d)}` equals
`bettiTableR1Formula d`. -/
theorem subsetPowerBettiTableEntry_one (K : Type) [Field K] {d : ℕ} (hd : 1 ≤ d)
    (row : ℤ) (col : ℕ) :
    subsetPowerBettiTableEntry K 1 d row col = bettiTableR1Formula d row col := by
  rw [subsetPowerBettiTableEntry_eq_polyBetti, subsetPowerQuotientObj_def]
  have heq := subsetPowerIdeal_one_eq_span_range K d
  have hIspan : (Ideal.span (Set.range (r1GenSeq K d))).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Fin 2) K) :=
    heq ▸ isHomogeneous_subsetPowerIdeal K 1 d
  have hobj :
      TauCeti.quotientIdealObj (Fin 2) K (subsetPowerIdeal K 1 d)
        (isHomogeneous_subsetPowerIdeal K 1 d) =
      TauCeti.quotientIdealObj (Fin 2) K (Ideal.span (Set.range (r1GenSeq K d))) hIspan := by
    congr 1
  rw [hobj,
    TauCeti.polyBetti_quotientIdealObj_of_isWeaklyRegular (d := fun _ : Fin 2 ↦ d)
      (fun _ ↦ hd) (r1GenSeq_mem_mvPolynomialGrade K d) (isWeaklyRegular_r1GenSeq K hd) hIspan]
  have hsum : ∀ s : Set.powersetCard (Fin 2) col,
      (∑ _m ∈ s.val, (d : ℤ)) = (col : ℤ) * (d : ℤ) := fun s ↦ by
    rw [Finset.sum_const, Set.powersetCard.card_eq, nsmul_eq_mul]
  simp_rw [hsum, Finset.filter_const]
  rw [apply_ite Finset.card, Finset.card_empty, Finset.card_univ,
    TauCeti.fintype_card_powersetCard_fin]
  match col with
  | 0 =>
    simp [bettiTableR1Formula_def]
    split_ifs <;> omega
  | 1 =>
    simp [bettiTableR1Formula_def]
    split_ifs <;> omega
  | 2 =>
    simp [bettiTableR1Formula_def]
    split_ifs <;> omega
  | m + 3 =>
    have hchoose : Nat.choose 2 (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hne1 : m + 3 ≠ 1 := by omega
    have hne2 : m + 3 ≠ 2 := by omega
    simp [hchoose, bettiTableR1Formula_def, hne1, hne2]

/-- Explicit nonzero cell values and off-support vanishing of the `r = 1` Betti table over any
field `K` for `1 ≤ d`: `(0, 0) ↦ 1`, `(d - 1, 1) ↦ 2`, `(2d - 2, 2) ↦ 1`, and `0` elsewhere. -/
theorem subsetPowerBettiTableEntry_one_values (K : Type) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    subsetPowerBettiTableEntry K 1 d 0 0 = 1 ∧
      subsetPowerBettiTableEntry K 1 d ((d : ℤ) - 1) 1 = 2 ∧
      subsetPowerBettiTableEntry K 1 d (2 * (d : ℤ) - 2) 2 = 1 ∧
      ∀ (row : ℤ) (col : ℕ),
        (row, col) ≠ (0, 0) →
        (row, col) ≠ ((d : ℤ) - 1, 1) →
        (row, col) ≠ (2 * (d : ℤ) - 2, 2) →
        subsetPowerBettiTableEntry K 1 d row col = 0 := by
  simp_rw [subsetPowerBettiTableEntry_one K hd, bettiTableR1Formula_def]
  refine ⟨by simp, by simp, by simp, fun row col h0 h1 h2 ↦ ?_⟩
  have hc0 : ¬ (col = 0 ∧ row = 0) := fun ⟨hc, hr⟩ ↦ h0 (Prod.ext hr hc)
  have hc1 : ¬ (col = 1 ∧ row = (d : ℤ) - 1) := fun ⟨hc, hr⟩ ↦ h1 (Prod.ext hr hc)
  have hc2 : ¬ (col = 2 ∧ row = 2 * (d : ℤ) - 2) := fun ⟨hc, hr⟩ ↦ h2 (Prod.ext hr hc)
  simp [hc0, hc1, hc2]

/-! ### Conjectured `r = 2` Betti table -/

/-- Conjectured Betti table formula for `K[t_0, t_1, t_2] ⧸ I_2^{(d)}` (`d ≥ 2`): `1` at `(0, 0)`,
`4` at `(d - 1, 1)`, `d` at `(2d - 3, 2)`, `3` at `(2d - 2, 2)`, `d` at `(2d - 2, 3)`, and `0`
elsewhere. -/
def bettiTableR2Formula (d : ℕ) (row : ℤ) (col : ℕ) : ℕ :=
  if col = 0 ∧ row = 0 then 1
  else if col = 1 ∧ row = (d : ℤ) - 1 then 4
  else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then d
  else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 3
  else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then d
  else 0

/-- Definitional formula for `bettiTableR2Formula`. -/
theorem bettiTableR2Formula_def (d : ℕ) (row : ℤ) (col : ℕ) :
    bettiTableR2Formula d row col =
      if col = 0 ∧ row = 0 then 1
      else if col = 1 ∧ row = (d : ℤ) - 1 then 4
      else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then d
      else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 3
      else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then d
      else 0 := by
  rfl

/-- Instance at degree `d` of the conjectured `r = 2` graded Betti table of `I_2^{(d)}`. -/
def BettiTableR2ConjectureAt (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (row : ℤ) (col : ℕ), subsetPowerBettiTableEntry K 2 d row col = bettiTableR2Formula d row col

/-- Definitional formula for `BettiTableR2ConjectureAt`. -/
theorem bettiTableR2ConjectureAt_def (K : Type) [Field K] (d : ℕ) :
    BettiTableR2ConjectureAt K d =
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 2 d row col = bettiTableR2Formula d row col := by
  rfl

/-- Unfolding equivalence for `BettiTableR2ConjectureAt`. -/
@[grind =]
theorem bettiTableR2ConjectureAt_iff (K : Type) [Field K] (d : ℕ) :
    BettiTableR2ConjectureAt K d ↔
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 2 d row col = bettiTableR2Formula d row col := by
  rfl

/-- Open conjecture that for every `d ≥ 2`, the graded Betti table of
`K[t_0, t_1, t_2] ⧸ I_2^{(d)}` is given by `bettiTableR2Formula d`. -/
def BettiTableR2Conjecture (K : Type) [Field K] : Prop :=
  ∀ d : ℕ, 2 ≤ d → BettiTableR2ConjectureAt K d

/-- Definitional formula for `BettiTableR2Conjecture`. -/
theorem bettiTableR2Conjecture_def (K : Type) [Field K] :
    BettiTableR2Conjecture K = ∀ d : ℕ, 2 ≤ d → BettiTableR2ConjectureAt K d := by
  rfl

/-- Unfolding equivalence for `BettiTableR2Conjecture`. -/
@[grind =]
theorem bettiTableR2Conjecture_iff (K : Type) [Field K] :
    BettiTableR2Conjecture K ↔ ∀ d : ℕ, 2 ≤ d → BettiTableR2ConjectureAt K d := by
  rfl

/-! ### Zeroth alternating Betti moment of finite-dimensional graded modules -/

private theorem exists_iso_residueShift_of_simple (K : Type) [Field K] (r : ℕ)
    (S : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
    [Module.Finite K S] [Simple S] :
    ∃ p : ℤ, Nonempty
      ((TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K).shiftObj p ≅ S) := by
  classical
  have hnotZero : ¬ IsZero S := Simple.not_isZero S
  have hnt : Nontrivial S := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnotZero ((IsZero.iff_id_eq_zero S).mpr
      (TauCeti.GradedModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)))
  let supp : Finset ℤ := S.grading.finite_piece_ne_bot.toFinset
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ q : ℤ, S.grading.piece q = ⊥ := fun q ↦ by
      by_contra hne
      have hmem : q ∈ supp := S.grading.finite_piece_ne_bot.mem_toFinset.mpr hne
      rw [hempty] at hmem
      exact Finset.notMem_empty q hmem
    have htop : (⊤ : Submodule K S) = ⊥ := by
      rw [← S.grading.isInternal.submodule_iSup_eq_top]
      exact iSup_eq_bot.mpr hall
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    exact hxy (((Submodule.eq_bot_iff _).mp htop x Submodule.mem_top).trans
      ((Submodule.eq_bot_iff _).mp htop y Submodule.mem_top).symm)
  let p : ℤ := supp.max' hsupp_ne
  have hp_ne : S.grading.piece p ≠ ⊥ :=
    S.grading.finite_piece_ne_bot.mem_toFinset.mp (supp.max'_mem hsupp_ne)
  have hgt_bot : ∀ q : ℤ, p < q → S.grading.piece q = ⊥ := fun q hq ↦ by
    by_contra hne
    exact absurd (supp.le_max' q (S.grading.finite_piece_ne_bot.mem_toFinset.mpr hne))
      (not_le.mpr hq)
  obtain ⟨x, hxp, hx0⟩ : ∃ x ∈ S.grading.piece p, x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp_ne ((Submodule.eq_bot_iff _).mpr hall)
  let toX : MvPolynomial (Fin (r + 1)) K →ₗ[MvPolynomial (Fin (r + 1)) K] S :=
    LinearMap.toSpanSingleton (MvPolynomial (Fin (r + 1)) K) S x
  have hker_vars : TauCeti.idealOfVars (Fin (r + 1)) K ≤ LinearMap.ker toX := by
    change Ideal.span (Set.range (MvPolynomial.X : Fin (r + 1) → _)) ≤ LinearMap.ker toX
    rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    change (MvPolynomial.X v : MvPolynomial (Fin (r + 1)) K) • x = 0
    have hmem : (MvPolynomial.X v : MvPolynomial (Fin (r + 1)) K) • x ∈
        S.grading.piece (1 + p) :=
      SetLike.GradedSMul.smul_mem (TauCeti.X_mem_mvPolynomialGrade_one (Fin (r + 1)) K v) hxp
    rwa [hgt_bot (1 + p) (by omega), Submodule.mem_bot] at hmem
  have hker_ne_top : LinearMap.ker toX ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : MvPolynomial (Fin (r + 1)) K) ∈ LinearMap.ker toX := htop ▸ Submodule.mem_top
    change (1 : MvPolynomial (Fin (r + 1)) K) • x = 0 at h1
    rw [one_smul] at h1
    exact hx0 h1
  have hker_eq : LinearMap.ker toX = TauCeti.idealOfVars (Fin (r + 1)) K :=
    ((TauCeti.idealOfVars_isMaximal (Fin (r + 1)) K).eq_of_le hker_ne_top hker_vars).symm
  let fLin :
      (TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K).shiftObj p →ₗ[MvPolynomial (Fin (r + 1)) K]
        S :=
    Submodule.liftQ (TauCeti.idealOfVars (Fin (r + 1)) K) toX hker_vars
  let fHom : (TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K).shiftObj p ⟶ S :=
    TauCeti.GradedModuleCat.ofHom fLin <|
      TauCeti.LinearMap.isHomogeneous_def.mpr fun q y hy ↦ by
        rw [add_zero]
        rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff,
          TauCeti.mem_quotientIdealGrading_piece_iff] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        change a • x ∈ S.grading.piece q
        simpa [sub_add_cancel] using SetLike.GradedSMul.smul_mem ha hxp
  have hf_inj : Function.Injective fHom.hom :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ toX hker_vars hker_eq.le)
  have : Mono fHom := (TauCeti.GradedModuleCat.mono_iff_injective fHom).mpr hf_inj
  have hf_ne : fHom ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h0)
      (Ideal.Quotient.mk (TauCeti.idealOfVars (Fin (r + 1)) K) 1)
    change (1 : MvPolynomial (Fin (r + 1)) K) • x = 0 at h1
    rw [one_smul] at h1
    exact hx0 h1
  have : IsIso fHom := (Simple.mono_isIso_iff_nonzero fHom).mpr hf_ne
  exact ⟨p, ⟨asIso fHom⟩⟩

private theorem polyBetti_mvPolynomialResidueObj (K : Type) [Field K] (r : ℕ) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K) i j =
      if j = (i : ℤ) then (r + 1).choose i else 0 := by
  let u : Fin (r + 1) → MvPolynomial (Fin (r + 1)) K := MvPolynomial.X
  have hreg : IsWeaklyRegular (MvPolynomial (Fin (r + 1)) K) (List.ofFn u) := by
    rw [List.ofFn_eq_map]
    exact MvPolynomial.isWeaklyRegular_map_X (List.finRange (r + 1)) (List.nodup_finRange (r + 1))
  rw [TauCeti.polyBetti_quotientIdealObj_of_isWeaklyRegular (u := u)
      (d := fun _ : Fin (r + 1) ↦ 1) (fun _ ↦ le_rfl)
      (fun v ↦ TauCeti.X_mem_mvPolynomialGrade_one (Fin (r + 1)) K v) hreg
      (TauCeti.isHomogeneous_idealOfVars (Fin (r + 1)) K)]
  simp only [Nat.cast_one]
  have hsum : ∀ s : Set.powersetCard (Fin (r + 1)) i, (∑ _m ∈ s.val, (1 : ℤ)) = (i : ℤ) :=
    fun s ↦ by rw [Finset.sum_const, Set.powersetCard.card_eq, nsmul_eq_mul, mul_one]
  simp_rw [hsum, Finset.filter_const]
  rw [apply_ite Finset.card, Finset.card_empty, Finset.card_univ,
    TauCeti.fintype_card_powersetCard_fin]
  split_ifs <;> first | rfl | omega

private theorem bettiMoment_zero_residueShift (K : Type) [Field K] (r : ℕ) (p : ℤ)
    [Module.Finite (MvPolynomial (Fin (r + 1)) K)
      ((TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K).shiftObj p)] :
    TauCeti.Bigraded.bettiMoment
        (TauCeti.polyBettiSeries ((TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K).shiftObj p))
        0 = 0 := by
  let k₀ := TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K
  have hseries : TauCeti.polyBettiSeries (k₀.shiftObj p) =
      ∑ i ∈ Finset.range (r + 2),
        AddMonoidAlgebra.single ((i : ℤ), (i : ℤ) + p) ((r + 1).choose i) := by
    ext ⟨m, j⟩
    rw [TauCeti.coeff_polyBettiSeries, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Prod.mk.injEq, Nat.cast_inj]
      rw [TauCeti.polyBetti_shiftObj, polyBetti_mvPolynomialResidueObj]
      by_cases hlt : m < r + 2
      · rw [Finset.sum_eq_single m]
        · by_cases hjp : j - p = (m : ℤ)
          · have hj : (m : ℤ) + p = j := by omega
            simp [hjp, hj]
          · have hj : (m : ℤ) + p ≠ j := by omega
            simp [hjp, hj]
        · intro i _ him
          simp [him]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hlt) hnot
      · have hchoose : (r + 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hzero : ∑ x ∈ Finset.range (r + 2),
            (if x = m ∧ (x : ℤ) + p = j then (r + 1).choose x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hxm : x ≠ m := by
              have hxr := Finset.mem_range.mp hx
              omega
            simp [hxm]
        rw [hzero, hchoose, ite_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ((i : ℤ), (i : ℤ) + p) ≠ (m, j) := fun heq ↦
        hm (Prod.mk.inj heq |>.1 ▸ Int.natCast_nonneg i)
      simp [hne]
  have hmom_sum : ∀ s : Finset ℕ,
      TauCeti.Bigraded.bettiMoment
          (∑ i ∈ s, AddMonoidAlgebra.single ((i : ℤ), (i : ℤ) + p) ((r + 1).choose i)) 0 =
        ∑ i ∈ s, (-1 : ℤ) ^ i * ((r + 1).choose i : ℤ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, TauCeti.Bigraded.bettiMoment_add, ih,
        TauCeti.Bigraded.bettiMoment_single, pow_zero, mul_one, Int.coe_negOnePow_natCast,
        Finset.sum_insert hat]
  change TauCeti.Bigraded.bettiMoment (TauCeti.polyBettiSeries (k₀.shiftObj p)) 0 = 0
  rw [hseries, hmom_sum]
  have halt := add_pow (-1 : ℤ) (1 : ℤ) (r + 1)
  simpa [zero_pow (Nat.succ_ne_zero r)] using halt.symm

private theorem laurentEval_one_invert (f : ℤ[T;T⁻¹]) :
    TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.invert f) =
      TauCeti.laurentEval (1 : ℤˣ) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n a =>
    have hmul : (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) * LaurentPolynomial.T n = 1 := by
      calc (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) * LaurentPolynomial.T n
          = LaurentPolynomial.T (-n + n) := (LaurentPolynomial.T_add (-n) n).symm
        _ = LaurentPolynomial.T 0 := by rw [neg_add_cancel]
        _ = 1 := LaurentPolynomial.T_zero
    have hprod : TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) *
        TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T n : ℤ[T;T⁻¹]) = 1 := by
      rw [← map_mul, hmul, map_one]
    have hT : TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) =
        TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T n : ℤ[T;T⁻¹]) := by
      have ha0 : TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) ≠ 0 := by
        intro h0; simp [h0] at hprod
      have hb0 : TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T n : ℤ[T;T⁻¹]) ≠ 0 := by
        intro h0; simp [h0] at hprod
      rcases (by omega :
          TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹]) ≤ -1 ∨
          1 ≤ TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T (-n) : ℤ[T;T⁻¹])) with ha | ha <;>
        rcases (by omega :
          TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T n : ℤ[T;T⁻¹]) ≤ -1 ∨
          1 ≤ TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.T n : ℤ[T;T⁻¹])) with hb | hb <;>
        nlinarith
    have hinv :
        LaurentPolynomial.invert ((LaurentPolynomial.C a : ℤ[T;T⁻¹]) * LaurentPolynomial.T n) =
          (LaurentPolynomial.C a : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-n) := by
      calc LaurentPolynomial.invert
            ((LaurentPolynomial.C a : ℤ[T;T⁻¹]) * LaurentPolynomial.T n)
          = LaurentPolynomial.invert (LaurentPolynomial.C a : ℤ[T;T⁻¹]) *
              LaurentPolynomial.invert (LaurentPolynomial.T n : ℤ[T;T⁻¹]) := map_mul _ _ _
        _ = (LaurentPolynomial.C a : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-n) := by
              rw [LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    rw [hinv, map_mul, map_mul, hT]

private theorem isGradedEulerAdmissible_of_moduleFinite (K : Type) [Field K] (r : ℕ)
    (X : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
    [Module.Finite (MvPolynomial (Fin (r + 1)) K) X] :
    TauCeti.IsGradedEulerAdmissible.{0} K
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
      X (TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K) :=
  ⟨TauCeti.GradedModuleCat.isGradedExtInternallyFinite_of_finite.{0} X _,
    ⟨r + 2, ⟨fun _ hn j ↦ TauCeti.subsingleton_gradedExt_of_gt_card X (by simp; omega) j⟩⟩⟩

private theorem bettiMoment_zero_eq_laurentEval_gradedExtEuler (K : Type) [Field K] (r : ℕ)
    (X : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
    [Module.Finite (MvPolynomial (Fin (r + 1)) K) X] :
    TauCeti.Bigraded.bettiMoment (TauCeti.polyBettiSeries X) 0 =
      TauCeti.laurentEval (1 : ℤˣ)
        (TauCeti.gradedExtEuler K
          (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
          (isGradedEulerAdmissible_of_moduleFinite K r X)) := by
  let hadm := isGradedEulerAdmissible_of_moduleFinite K r X
  have hbd : TauCeti.IsGradedExtBoundedBy.{0}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
      X (TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K) (r + 2) :=
    ⟨fun _ hn j ↦ TauCeti.subsingleton_gradedExt_of_gt_card X (by simp; omega) j⟩
  have hseries_eq : TauCeti.polyBettiSeries X =
      TauCeti.bigradedExtPoincareSeries.{0} K
        (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
        hadm.internallyFinite (r + 2) := by
    ext ⟨m, j⟩
    cases m with
    | ofNat n =>
      change (TauCeti.polyBettiSeries X).coeff ((n : ℤ), j) =
        (TauCeti.bigradedExtPoincareSeries.{0} K _ hadm.internallyFinite (r + 2)).coeff ((n : ℤ), j)
      rw [TauCeti.coeff_polyBettiSeries_natCast, TauCeti.coeff_bigradedExtPoincareSeries]
      by_cases hn : n < r + 2
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, TauCeti.polyBetti_def]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
        exact TauCeti.polyBetti_eq_zero_of_gt_card X (by simp; omega) j
    | negSucc n =>
      rw [TauCeti.coeff_polyBettiSeries, ite_eq_right_iff.mpr fun h ↦ by omega,
        TauCeti.coeff_bigradedExtPoincareSeries_negSucc]
  rw [TauCeti.Bigraded.bettiMoment_def, Function.iterate_zero_apply, hseries_eq,
    ← TauCeti.invert_gradedExtEuler_eq_euler_bigradedExtPoincareSeries K _ hadm hbd,
    laurentEval_one_invert]

/-- Over a polynomial ring `MvPolynomial (Fin (r + 1)) K` in `r + 1 ≥ 1` variables over a field
`K`, every graded module `M` that is finite-dimensional over `K` has vanishing zeroth alternating
Betti moment `bettiMoment (polyBettiSeries M) 0 = 0`. -/
theorem polyBettiMoment_zero_eq_zero_of_moduleFinite (K : Type) [Field K] (r : ℕ)
    (M : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
    [Module.Finite (MvPolynomial (Fin (r + 1)) K) M] [Module.Finite K M] :
    TauCeti.Bigraded.bettiMoment (TauCeti.polyBettiSeries M) 0 = 0 := by
  let e := TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade (Fin (r + 1)) K)
  let k₀ := TauCeti.mvPolynomialResidueObj (Fin (r + 1)) K
  let admOfFinK : ∀ (X : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K)),
      [Module.Finite K X] → TauCeti.IsGradedEulerAdmissible.{0} K e X k₀ := fun X _ ↦ by
    have : Module.Finite (MvPolynomial (Fin (r + 1)) K) X :=
      Module.Finite.of_restrictScalars_finite K (MvPolynomial (Fin (r + 1)) K) X
    exact isGradedEulerAdmissible_of_moduleFinite K r X
  rw [bettiMoment_zero_eq_laurentEval_gradedExtEuler K r M]
  have hvan : ∀ (X : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K)),
      [Module.Finite K X] →
      TauCeti.laurentEval (1 : ℤˣ) (TauCeti.gradedExtEuler K e (admOfFinK X)) = 0 := by
    intro X _
    refine X.finite_induction
      (fun Z ↦ ∀ (hadm : TauCeti.IsGradedEulerAdmissible.{0} K e Z k₀),
        TauCeti.laurentEval (1 : ℤˣ) (TauCeti.gradedExtEuler K e hadm) = 0)
      (fun Z hZ hadm ↦ ?_)
      (fun S hSfin hSsimp hadm ↦ ?_)
      (fun { C } _ _ hC ih₁ ih₃ hadm ↦ ?_)
      (admOfFinK X)
    · have hbd0 : TauCeti.IsGradedExtBoundedBy.{0} e Z k₀ 0 :=
        ⟨fun n _ _ ↦ TauCeti.subsingleton_ext_of_isZero_left hZ _ n⟩
      rw [TauCeti.gradedExtEuler_eq_zero_of_isGradedExtBoundedBy_zero K e hadm hbd0, map_zero]
    · have : Module.Finite K S := hSfin
      have : Simple S := hSsimp
      have : Module.Finite (MvPolynomial (Fin (r + 1)) K) S :=
        Module.Finite.of_restrictScalars_finite K (MvPolynomial (Fin (r + 1)) K) S
      obtain ⟨p, ⟨iso⟩⟩ := exists_iso_residueShift_of_simple K r S
      have : Module.Finite (MvPolynomial (Fin (r + 1)) K) (k₀.shiftObj p) :=
        inferInstanceAs (Module.Finite (MvPolynomial (Fin (r + 1)) K) k₀)
      have heq_adm : hadm = isGradedEulerAdmissible_of_moduleFinite K r S :=
        Subsingleton.elim _ _
      rw [heq_adm, ← bettiMoment_zero_eq_laurentEval_gradedExtEuler K r S,
        TauCeti.polyBettiSeries_of_iso iso.symm]
      exact bettiMoment_zero_residueShift K r p
    · have h₁ := admOfFinK C.X₁
      have h₃ := admOfFinK C.X₃
      have heq_adm : hadm = h₁.of_shortExact₂' hC h₃ := Subsingleton.elim _ _
      rw [heq_adm, TauCeti.gradedExtEuler_shortExact₁ hC k₀ h₁ h₃, map_add, ih₁ h₁, ih₃ h₃,
        add_zero]
  exact hvan M

/-- For every field `K`, `r : ℕ`, and `1 ≤ d`, the zeroth alternating Betti moment of
`subsetPowerBettiSeries K r d` equals `0`. -/
theorem subsetPowerBettiMoment_zero_eq_zero (K : Type) [Field K] (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.Bigraded.bettiMoment (subsetPowerBettiSeries K r d) 0 = 0 := by
  have : Module.Finite K (subsetPowerQuotientObj K r d) :=
    moduleFinite_subsetPowerQuotientObj K r hd
  rw [subsetPowerBettiSeries_def]
  exact polyBettiMoment_zero_eq_zero_of_moduleFinite K r (subsetPowerQuotientObj K r d)

/-! ### `r = 3` Betti table: refutation of the printed corner entry and repaired conjecture -/

/-- Exact printed Betti table formula for `K[t_0, t_1, t_2, t_3] ⧸ I_3^{(d)}`, carrying the printed
bottom-right `(2d - 2, 4)` entry `d * (d - 1) / 2`. -/
def printedBettiTableR3Formula (d : ℕ) (row : ℤ) (col : ℕ) : ℕ :=
  if col = 0 ∧ row = 0 then 1
  else if col = 1 ∧ row = (d : ℤ) - 1 then 8
  else if col = 2 ∧ row = 2 * (d : ℤ) - 4 then (d - 1) * d / 2
  else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then 4 * d
  else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 6
  else if col = 3 ∧ row = 2 * (d : ℤ) - 3 then (d - 1) * (d + 1)
  else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then 4 * d
  else if col = 4 ∧ row = 2 * (d : ℤ) - 2 then d * (d - 1) / 2
  else 0

/-- Definitional formula for `printedBettiTableR3Formula`. -/
theorem printedBettiTableR3Formula_def (d : ℕ) (row : ℤ) (col : ℕ) :
    printedBettiTableR3Formula d row col =
      if col = 0 ∧ row = 0 then 1
      else if col = 1 ∧ row = (d : ℤ) - 1 then 8
      else if col = 2 ∧ row = 2 * (d : ℤ) - 4 then (d - 1) * d / 2
      else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then 4 * d
      else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 6
      else if col = 3 ∧ row = 2 * (d : ℤ) - 3 then (d - 1) * (d + 1)
      else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then 4 * d
      else if col = 4 ∧ row = 2 * (d : ℤ) - 2 then d * (d - 1) / 2
      else 0 := by
  rfl

/-- Predicate asserting that the graded Betti table of `K[t_0, t_1, t_2, t_3] ⧸ I_3^{(d)}` equals
`printedBettiTableR3Formula d` in every row and column. -/
def PrintedBettiTableR3At (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (row : ℤ) (col : ℕ),
    subsetPowerBettiTableEntry K 3 d row col = printedBettiTableR3Formula d row col

/-- Definitional formula for `PrintedBettiTableR3At`. -/
theorem printedBettiTableR3At_def (K : Type) [Field K] (d : ℕ) :
    PrintedBettiTableR3At K d =
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 3 d row col = printedBettiTableR3Formula d row col := by
  rfl

/-- Unfolding equivalence for `PrintedBettiTableR3At`. -/
@[grind =]
theorem printedBettiTableR3At_iff (K : Type) [Field K] (d : ℕ) :
    PrintedBettiTableR3At K d ↔
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 3 d row col = printedBettiTableR3Formula d row col := by
  rfl

/-- Repaired Betti table formula for `K[t_0, t_1, t_2, t_3] ⧸ I_3^{(d)}` (`d ≥ 3`), replacing the
`(2d - 2, 4)` corner entry by `d * (d + 1) / 2`. -/
def bettiTableR3Formula (d : ℕ) (row : ℤ) (col : ℕ) : ℕ :=
  if col = 0 ∧ row = 0 then 1
  else if col = 1 ∧ row = (d : ℤ) - 1 then 8
  else if col = 2 ∧ row = 2 * (d : ℤ) - 4 then (d - 1) * d / 2
  else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then 4 * d
  else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 6
  else if col = 3 ∧ row = 2 * (d : ℤ) - 3 then (d - 1) * (d + 1)
  else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then 4 * d
  else if col = 4 ∧ row = 2 * (d : ℤ) - 2 then d * (d + 1) / 2
  else 0

/-- Definitional formula for `bettiTableR3Formula`. -/
theorem bettiTableR3Formula_def (d : ℕ) (row : ℤ) (col : ℕ) :
    bettiTableR3Formula d row col =
      if col = 0 ∧ row = 0 then 1
      else if col = 1 ∧ row = (d : ℤ) - 1 then 8
      else if col = 2 ∧ row = 2 * (d : ℤ) - 4 then (d - 1) * d / 2
      else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then 4 * d
      else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 6
      else if col = 3 ∧ row = 2 * (d : ℤ) - 3 then (d - 1) * (d + 1)
      else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then 4 * d
      else if col = 4 ∧ row = 2 * (d : ℤ) - 2 then d * (d + 1) / 2
      else 0 := by
  rfl

/-- Instance at degree `d` of the repaired `r = 3` graded Betti table conjecture for `I_3^{(d)}`. -/
def BettiTableR3ConjectureAt (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (row : ℤ) (col : ℕ), subsetPowerBettiTableEntry K 3 d row col = bettiTableR3Formula d row col

/-- Definitional formula for `BettiTableR3ConjectureAt`. -/
theorem bettiTableR3ConjectureAt_def (K : Type) [Field K] (d : ℕ) :
    BettiTableR3ConjectureAt K d =
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 3 d row col = bettiTableR3Formula d row col := by
  rfl

/-- Unfolding equivalence for `BettiTableR3ConjectureAt`. -/
@[grind =]
theorem bettiTableR3ConjectureAt_iff (K : Type) [Field K] (d : ℕ) :
    BettiTableR3ConjectureAt K d ↔
      ∀ (row : ℤ) (col : ℕ),
        subsetPowerBettiTableEntry K 3 d row col = bettiTableR3Formula d row col := by
  rfl

/-- Open conjecture that for every `d ≥ 3`, the graded Betti table of
`K[t_0, t_1, t_2, t_3] ⧸ I_3^{(d)}` is given by `bettiTableR3Formula d`. -/
def BettiTableR3Conjecture (K : Type) [Field K] : Prop :=
  ∀ d : ℕ, 3 ≤ d → BettiTableR3ConjectureAt K d

/-- Definitional formula for `BettiTableR3Conjecture`. -/
theorem bettiTableR3Conjecture_def (K : Type) [Field K] :
    BettiTableR3Conjecture K = ∀ d : ℕ, 3 ≤ d → BettiTableR3ConjectureAt K d := by
  rfl

/-- Unfolding equivalence for `BettiTableR3Conjecture`. -/
@[grind =]
theorem bettiTableR3Conjecture_iff (K : Type) [Field K] :
    BettiTableR3Conjecture K ↔ ∀ d : ℕ, 3 ≤ d → BettiTableR3ConjectureAt K d := by
  rfl

private noncomputable def r3TableSeriesWithCorner (d corner : ℕ) : TauCeti.Bigraded.Series :=
  AddMonoidAlgebra.single (0, 0) 1 +
    AddMonoidAlgebra.single (1, (d : ℤ)) 8 +
    AddMonoidAlgebra.single (2, 2 * (d : ℤ) - 2) ((d - 1) * d / 2) +
    AddMonoidAlgebra.single (2, 2 * (d : ℤ) - 1) (4 * d) +
    AddMonoidAlgebra.single (2, 2 * (d : ℤ)) 6 +
    AddMonoidAlgebra.single (3, 2 * (d : ℤ)) ((d - 1) * (d + 1)) +
    AddMonoidAlgebra.single (3, 2 * (d : ℤ) + 1) (4 * d) +
    AddMonoidAlgebra.single (4, 2 * (d : ℤ) + 2) corner

private theorem coeff_r3TableSeriesWithCorner_of_neg (d corner : ℕ) {m : ℤ} (hm : m < 0) (a : ℤ) :
    (r3TableSeriesWithCorner d corner).coeff (m, a) = 0 := by
  simp only [r3TableSeriesWithCorner, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  have h0 : (0 : ℤ) ≠ m := by omega
  have h1 : (1 : ℤ) ≠ m := by omega
  have h2 : (2 : ℤ) ≠ m := by omega
  have h3 : (3 : ℤ) ≠ m := by omega
  have h4 : (4 : ℤ) ≠ m := by omega
  simp [h0, h1, h2, h3, h4]

private theorem bettiTableEntry_r3TableSeriesWithCorner (d corner : ℕ) (row : ℤ) (col : ℕ) :
    TauCeti.Bigraded.bettiTableEntry (r3TableSeriesWithCorner d corner) row col =
      if col = 0 ∧ row = 0 then 1
      else if col = 1 ∧ row = (d : ℤ) - 1 then 8
      else if col = 2 ∧ row = 2 * (d : ℤ) - 4 then (d - 1) * d / 2
      else if col = 2 ∧ row = 2 * (d : ℤ) - 3 then 4 * d
      else if col = 2 ∧ row = 2 * (d : ℤ) - 2 then 6
      else if col = 3 ∧ row = 2 * (d : ℤ) - 3 then (d - 1) * (d + 1)
      else if col = 3 ∧ row = 2 * (d : ℤ) - 2 then 4 * d
      else if col = 4 ∧ row = 2 * (d : ℤ) - 2 then corner
      else 0 := by
  simp only [r3TableSeriesWithCorner, TauCeti.Bigraded.bettiTableEntry_add,
    TauCeti.Bigraded.bettiTableEntry_single]
  match col with
  | 0 =>
    simp
    split_ifs <;> omega
  | 1 =>
    simp
    split_ifs <;> omega
  | 2 =>
    simp only [Nat.cast_ofNat, OfNat.zero_ne_ofNat, false_and, ↓reduceIte, OfNat.one_ne_ofNat,
      add_zero, true_and, zero_add, OfNat.ofNat_eq_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    split_ifs <;> first | rfl | omega
  | 3 =>
    simp only [Nat.cast_ofNat, OfNat.zero_ne_ofNat, false_and, ↓reduceIte, OfNat.one_ne_ofNat,
      add_zero, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, true_and, zero_add, Nat.succ_ne_self,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    split_ifs <;> first | rfl | omega
  | 4 =>
    simp only [Nat.cast_ofNat, OfNat.zero_ne_ofNat, false_and, ↓reduceIte, OfNat.one_ne_ofNat,
      add_zero, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, true_and, zero_add, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, Nat.succ_ne_self]
    split_ifs <;> first | rfl | omega
  | n + 5 =>
    repeat rw [ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem bettiMoment_zero_r3TableSeriesWithCorner (d corner : ℕ) :
    TauCeti.Bigraded.bettiMoment (r3TableSeriesWithCorner d corner) 0 =
      1 - 8 + (((d - 1) * d / 2 : ℕ) : ℤ) + (4 * d : ℤ) + 6 -
        (((d - 1) * (d + 1) : ℕ) : ℤ) - (4 * d : ℤ) + (corner : ℤ) := by
  simp only [r3TableSeriesWithCorner, TauCeti.Bigraded.bettiMoment_add,
    TauCeti.Bigraded.bettiMoment_single, pow_zero, mul_one]
  have hp0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
  have hp1 : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
  have hp2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
  have hp3 : ((3 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hp4 : ((4 : ℤ).negOnePow : ℤ) = 1 := by decide
  rw [hp0, hp1, hp2, hp3, hp4]
  push_cast
  ring

private theorem two_mul_choose_two_pred_int (d : ℕ) (hd : 1 ≤ d) :
    2 * (((d - 1) * d / 2 : ℕ) : ℤ) = ((d : ℤ) - 1) * (d : ℤ) := by
  have heven : 2 ∣ (d - 1) * d := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k - 1) * k, by ring_nf⟩
    · exact ⟨k * (2 * k + 1), by
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]
        ring⟩
  have hmul : 2 * ((d - 1) * d / 2) = (d - 1) * d := Nat.mul_div_cancel' heven
  have hcast : ((2 * ((d - 1) * d / 2) : ℕ) : ℤ) = (((d - 1) * d : ℕ) : ℤ) :=
    congrArg Nat.cast hmul
  simpa [Nat.cast_mul, Nat.cast_sub hd] using hcast

private theorem two_mul_choose_two_succ_int (d : ℕ) :
    2 * ((d * (d + 1) / 2 : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) + 1) := by
  have heven : 2 ∣ d * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hmul : 2 * (d * (d + 1) / 2) = d * (d + 1) := Nat.mul_div_cancel' heven
  have hcast : ((2 * (d * (d + 1) / 2) : ℕ) : ℤ) = ((d * (d + 1) : ℕ) : ℤ) :=
    congrArg Nat.cast hmul
  simpa [Nat.cast_mul, Nat.cast_add] using hcast

/-- For every `1 ≤ d`, the alternating sum of the repaired `r = 3` Betti table entries equals `0`.
-/
theorem alternatingSum_bettiTableR3Formula_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℤ) - 8 + ((((d - 1) * d / 2 : ℕ) : ℤ) + (4 * d : ℤ) + 6) -
        ((((d - 1) * (d + 1) : ℕ) : ℤ) + (4 * d : ℤ)) +
        ((d * (d + 1) / 2 : ℕ) : ℤ) = 0 := by
  have h1 := two_mul_choose_two_pred_int d hd
  have h2 := two_mul_choose_two_succ_int d
  have h3 : (((d - 1) * (d + 1) : ℕ) : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  linarith

private theorem coeff_polyBettiSeries_negSucc (K : Type) [Field K] (r : ℕ)
    (X : TauCeti.GradedModuleCat.{0} (TauCeti.mvPolynomialGrade (Fin (r + 1)) K))
    [Module.Finite (MvPolynomial (Fin (r + 1)) K) X] (n : ℕ) (a : ℤ) :
    (TauCeti.polyBettiSeries X).coeff (Int.negSucc n, a) = 0 := by
  rw [TauCeti.coeff_polyBettiSeries, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- **Refutation of the printed `r = 3` Betti table formula**: over EVERY field `K` and for EVERY
`1 ≤ d`, `PrintedBettiTableR3At K d` is false. -/
theorem not_printedBettiTableR3At (K : Type) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    ¬ PrintedBettiTableR3At K d := by
  intro hprint
  have hseries : subsetPowerBettiSeries K 3 d = r3TableSeriesWithCorner d (d * (d - 1) / 2) := by
    ext ⟨m, a⟩
    cases m with
    | ofNat col =>
      have ha : a = (col : ℤ) + (a - (col : ℤ)) := by omega
      change (subsetPowerBettiSeries K 3 d).coeff ((col : ℤ), a) =
        (r3TableSeriesWithCorner d (d * (d - 1) / 2)).coeff ((col : ℤ), a)
      rw [ha, ← TauCeti.Bigraded.bettiTableEntry_def, ← subsetPowerBettiTableEntry_def,
        ← TauCeti.Bigraded.bettiTableEntry_def,
        hprint (a - (col : ℤ)) col, bettiTableEntry_r3TableSeriesWithCorner,
        printedBettiTableR3Formula_def]
    | negSucc n =>
      rw [subsetPowerBettiSeries_def,
        coeff_polyBettiSeries_negSucc K 3 (subsetPowerQuotientObj K 3 d) n a,
        coeff_r3TableSeriesWithCorner_of_neg _ _ (Int.negSucc_lt_zero n)]
  have hmom0 := subsetPowerBettiMoment_zero_eq_zero K 3 hd
  rw [hseries, bettiMoment_zero_r3TableSeriesWithCorner] at hmom0
  have hcomm : d * (d - 1) = (d - 1) * d := Nat.mul_comm d (d - 1)
  rw [hcomm] at hmom0
  have h1 := two_mul_choose_two_pred_int d hd
  have h3 : (((d - 1) * (d + 1) : ℕ) : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  have hd_zero : (d : ℤ) = 0 := by linarith
  omega

/-- Concrete characteristic-zero counterexample to the printed `r = 3` Betti table at `K = ℚ` and
`d = 3`. -/
theorem not_printedBettiTableR3At_rat_three : ¬ PrintedBettiTableR3At ℚ 3 :=
  not_printedBettiTableR3At ℚ (by decide)

end Papers.arxiv_2112_10207
