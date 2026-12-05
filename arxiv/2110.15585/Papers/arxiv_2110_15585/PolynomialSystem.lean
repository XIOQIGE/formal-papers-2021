module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucien Lapierre, Petr Lisonek,
   "Non-existence results for vectorial bent functions with Dillon exponent", arXiv:2110.15585
   (v1), https://arxiv.org/abs/2110.15585. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.BinaryCongruence
public import Papers.arxiv_2110_15585.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Kloosterman-16 Condition and the Bivariate Polynomial System

This module formalizes Section 2 (through equation `(9)`) of `arXiv:2110.15585v1`
(*Non-existence results for vectorial bent functions with Dillon exponent* by Lucien Lapierre and
Petr Lisoněk). All declarations reside in `namespace Papers.arxiv_2110_15585` and are proved
under standard Lean axioms.

## Main declarations

- `absTrace_eq_zero_and_subtrace_eq_zero_of_sixteen_dvd`,
  `absTrace_eq_zero_and_subtrace_eq_zero_of_kloostermanZero`,
  `absTrace_mul_eq_zero_and_subtrace_mul_eq_zero_of_forall_unitCoset`: Proposition 2.1 (the
  modulo-16 Kloosterman trace/subtrace vanishing criterion) and its specialization across the
  multiplicative unit coset $a K^\times$.
- `traceCoeffPoly`, `subtraceCoeffPoly`, `tracePolyC`, `subtracePolyD`: the coefficient
  polynomials $C_i(A), D_i(A) \in \mathbb{F}_2[A]$ and the polynomials
  $C(b, u), D(b, u) \in M[u]$ of degrees at most $2^k - 2$, together with defining formulas,
  coefficient formulas, and degree bounds.
- `two_pow_mod_two_pow_sub_one`, `traceCoeffPoly_one_eq`, `aeval_traceCoeffPoly_one`,
  `subtraceCoeffPoly_one_eq`, `aeval_subtraceCoeffPoly_one`: modular exponent reduction mod
  $2^k - 1$ and closed forms for $C_1(A)$ and $D_1(A)$ when $m = 3k$.
- `eval_tracePolyC_eq_absTrace`, `eval_subtracePolyD_eq_subtrace`,
  `eval_subtracePolyD_zero_ne_subtrace_example`: evaluation identities $\mathrm{Tr}_{2^m}(bz) =
  C(b, z)$ for all $z \in K$ and $\mathrm{S}_{2^m}(bz) = D(b, z)$ for $z \in K^\times$,
  together with a counterexample at $k = 2, m = 6, b = 1, z = 0$ demonstrating the necessity of
  $z \neq 0$ for $D$.
- `X_pow_sub_X_dvd_of_forall_eval_eq_zero`, `tracePolyC_eq_zero_of_forall_eval_eq_zero`,
  `aeval_traceCoeffPoly_one_eq_zero`, `subtracePolyD_eq_zero_of_forall_eval_eq_zero`,
  `aeval_subtraceCoeffPoly_one_eq_zero`: vanishing of $C(a, u), D(a, u), C_1(a), D_1(a)$ from
  evaluation vanishing on $K$ and $K^\times$.
- `auxPolyG`, `subtraceCoeffPoly_one_eq_auxPolyG_pow`, `auxPolyG_add_X_pow_mul_std`,
  `auxPolyG_add_X_pow_mul_traceCoeffPoly_one`,
  `pow_two_pow_sub_one_mem_range_of_kloostermanCoset`,
  `pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_kloostermanCoset`: the auxiliary polynomial
  $G(A)$ with $D_1(A) = G(A)^{2^{k-1}}$, the identity $G(A) + A^{2^k} C_1(A) =
  A^{2^k+1}(A^{2^k-1} + (A^{2^k-1})^{2^k})$, and the resulting consequences
  $a^{2^k-1} \in K$ and $a^{3(2^k-1)} + 1 = 0$ whenever $\mathcal{K}_{2^{3k}}(u) = 0$ for all
  $u \in a K^\times$.
-/

public section

namespace Papers.arxiv_2110_15585

open FiniteField

/-! ### 1. Proposition 2.1 and the Unit-Coset Condition -/

section KloostermanSixteen

/-- Proposition 2.1: over a finite field `F` of characteristic `2` with `[F : 𝔽₂] ≥ 4`, if
`a ≠ 0` and `16 ∣ binaryKloostermanSum F a`, then `absTrace (binaryDegree F) a = 0` and
`subtrace (binaryDegree F) a = 0`. -/
theorem absTrace_eq_zero_and_subtrace_eq_zero_of_sixteen_dvd {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hm : 4 ≤ binaryDegree F) {a : F} (ha : a ≠ 0)
    (hdvd : (16 : ℤ) ∣ binaryKloostermanSum F a) :
    absTrace (binaryDegree F) a = 0 ∧ subtrace (binaryDegree F) a = 0 :=
  absTrace_eq_zero_and_subtrace_eq_zero_of_dvd_binaryKloostermanSum hm ha hdvd

/-- Corollary of Proposition 2.1 for Kloosterman zeros: if `[F : 𝔽₂] ≥ 4` and `a` is a
Kloosterman zero in `F`, then both `absTrace (binaryDegree F) a = 0` and
`subtrace (binaryDegree F) a = 0`. -/
theorem absTrace_eq_zero_and_subtrace_eq_zero_of_kloostermanZero {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hm : 4 ≤ binaryDegree F) {a : F} (hzero : IsKloostermanZero F a) :
    absTrace (binaryDegree F) a = 0 ∧ subtrace (binaryDegree F) a = 0 := by
  rw [isKloostermanZero_iff] at hzero
  exact absTrace_eq_zero_and_subtrace_eq_zero_of_sixteen_dvd hm hzero.1
    (hzero.2 ▸ dvd_zero (16 : ℤ))

/-- If `[M : 𝔽₂] ≥ 4`, `a ≠ 0`, and `binaryKloostermanSum M u = 0` for all `u ∈ unitCoset K a`,
then `absTrace (binaryDegree M) (a * algebraMap K M z) = 0` and
`subtrace (binaryDegree M) (a * algebraMap K M z) = 0` for every `z : K`. -/
theorem absTrace_mul_eq_zero_and_subtrace_mul_eq_zero_of_forall_unitCoset {K M : Type*} [Field K]
    [Field M] [Fintype M] [CharP M 2] [Algebra K M] (hm : 4 ≤ binaryDegree M) {a : M}
    (ha : a ≠ 0) (hcoset : ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0) :
    ∀ z : K,
      absTrace (binaryDegree M) (a * algebraMap K M z) = 0 ∧
        subtrace (binaryDegree M) (a * algebraMap K M z) = 0 := by
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, mul_zero, absTrace_zero_arg, subtrace_zero_arg]
    exact ⟨rfl, rfl⟩
  · have hmem : a * algebraMap K M z ∈ unitCoset K a := mul_algebraMap_mem_unitCoset K a hz
    have hne : a * algebraMap K M z ≠ 0 := ne_zero_of_mem_unitCoset ha hmem
    have hk0 : binaryKloostermanSum M (a * algebraMap K M z) = 0 := hcoset _ hmem
    exact absTrace_eq_zero_and_subtrace_eq_zero_of_sixteen_dvd hm hne (hk0 ▸ dvd_zero (16 : ℤ))

end KloostermanSixteen

/-! ### 2. Bivariate Polynomial System `C`, `D` and Coefficient Polynomials `Cᵢ`, `Dᵢ` -/

section PolynomialDefinitions

private lemma four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk

private lemma coeff_finset_sum {M ι : Type*} [CommRing M] (s : Finset ι) (f : ι → Polynomial M)
    (i : ℕ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff M i) f s

private lemma eval_finset_sum {M ι : Type*} [CommRing M] (s : Finset ι) (f : ι → Polynomial M)
    (a : M) :
    (∑ x ∈ s, f x).eval a = ∑ x ∈ s, (f x).eval a := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom a) f s

/-- Coefficient polynomial $C_i(A) \in \mathbb{F}_2[A]$ collecting exponents $2^s$ with
$2^s \bmod (2^k - 1) = i$ for $0 \le s < m$. -/
noncomputable def traceCoeffPoly (k m i : ℕ) : Polynomial (ZMod 2) :=
  ∑ s ∈ Finset.range m, if 2 ^ s % (2 ^ k - 1) = i then Polynomial.X ^ 2 ^ s else 0

/-- Defining sum expansion for `traceCoeffPoly`. -/
theorem traceCoeffPoly_def (k m i : ℕ) :
    traceCoeffPoly k m i =
      ∑ s ∈ Finset.range m, if 2 ^ s % (2 ^ k - 1) = i then Polynomial.X ^ 2 ^ s else 0 := by
  rfl

/-- Evaluation of `traceCoeffPoly k m i` in any `ZMod 2`-algebra `M`. -/
theorem aeval_traceCoeffPoly {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (k m i : ℕ) (b : M) :
    Polynomial.aeval b (traceCoeffPoly k m i) =
      ∑ s ∈ Finset.range m, if 2 ^ s % (2 ^ k - 1) = i then b ^ 2 ^ s else 0 := by
  rw [traceCoeffPoly_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [map_pow]

/-- Coefficient polynomial $D_i(A) \in \mathbb{F}_2[A]$ collecting exponents $2^s + 2^j$ with
$(2^s + 2^j) \bmod (2^k - 1) = i$ for $0 \le s < j < m$. -/
noncomputable def subtraceCoeffPoly (k m i : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
    if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = i then Polynomial.X ^ (2 ^ s + 2 ^ j) else 0

/-- Defining double-sum expansion for `subtraceCoeffPoly`. -/
theorem subtraceCoeffPoly_def (k m i : ℕ) :
    subtraceCoeffPoly k m i =
      ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
        if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = i then Polynomial.X ^ (2 ^ s + 2 ^ j) else 0 := by
  rfl

/-- Evaluation of `subtraceCoeffPoly k m i` in any `ZMod 2`-algebra `M`. -/
theorem aeval_subtraceCoeffPoly {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (k m i : ℕ)
    (b : M) :
    Polynomial.aeval b (subtraceCoeffPoly k m i) =
      ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
        if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = i then b ^ (2 ^ s + 2 ^ j) else 0 := by
  rw [subtraceCoeffPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [map_pow]

/-- The univariate polynomial $C(b, u) = \sum_{0 \le s < m} b^{2^s} u^{2^s \bmod (2^k - 1)}$ in
$M[u]$. -/
noncomputable def tracePolyC {M : Type*} [CommRing M] (k m : ℕ) (b : M) : Polynomial M :=
  ∑ s ∈ Finset.range m, Polynomial.C (b ^ 2 ^ s) * Polynomial.X ^ (2 ^ s % (2 ^ k - 1))

/-- Defining sum expansion for `tracePolyC`. -/
theorem tracePolyC_def {M : Type*} [CommRing M] (k m : ℕ) (b : M) :
    tracePolyC k m b =
      ∑ s ∈ Finset.range m, Polynomial.C (b ^ 2 ^ s) * Polynomial.X ^ (2 ^ s % (2 ^ k - 1)) := by
  rfl

/-- Coefficient formula for `tracePolyC k m b`. -/
theorem coeff_tracePolyC {M : Type*} [CommRing M] (k m : ℕ) (b : M) (i : ℕ) :
    (tracePolyC k m b).coeff i =
      ∑ s ∈ Finset.range m, if 2 ^ s % (2 ^ k - 1) = i then b ^ 2 ^ s else 0 := by
  rw [tracePolyC_def, coeff_finset_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Coefficient formula for `tracePolyC k m b` in terms of `Polynomial.aeval b (traceCoeffPoly k m
i)`. -/
theorem coeff_tracePolyC_eq_aeval {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (k m : ℕ) (b : M)
    (i : ℕ) :
    (tracePolyC k m b).coeff i = Polynomial.aeval b (traceCoeffPoly k m i) := by
  rw [coeff_tracePolyC, aeval_traceCoeffPoly]

/-- Expansion of `tracePolyC k m b` as $\sum_{i = 0}^{2^k - 2} C_i(b) u^i$ when $k \ge 2$. -/
theorem tracePolyC_eq_sum_range {M : Type*} [CommRing M] [Algebra (ZMod 2) M] {k : ℕ}
    (hk : 2 ≤ k) (m : ℕ) (b : M) :
    tracePolyC k m b =
      ∑ i ∈ Finset.range (2 ^ k - 1),
        Polynomial.C (Polynomial.aeval b (traceCoeffPoly k m i)) * Polynomial.X ^ i := by
  have h4 := four_le_two_pow hk
  ext n
  rw [coeff_tracePolyC_eq_aeval, coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < 2 ^ k - 1
  · symm
    calc
      ∑ i ∈ Finset.range (2 ^ k - 1),
          (if n = i then Polynomial.aeval b (traceCoeffPoly k m i) else 0)
          = ∑ i ∈ Finset.range (2 ^ k - 1),
              (if i = n then Polynomial.aeval b (traceCoeffPoly k m i) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [eq_comm]
      _ = Polynomial.aeval b (traceCoeffPoly k m n) := by
            rw [Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hn) h]
  · have hzero : (∑ i ∈ Finset.range (2 ^ k - 1),
        (if n = i then Polynomial.aeval b (traceCoeffPoly k m i) else 0)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hi; omega)
    rw [hzero, aeval_traceCoeffPoly]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hlt : 2 ^ s % (2 ^ k - 1) < 2 ^ k - 1 := Nat.mod_lt _ (by omega)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Degree bound `(tracePolyC k m b).natDegree ≤ 2 ^ k - 2` for `k ≥ 2`. -/
theorem natDegree_tracePolyC_le {M : Type*} [CommRing M] {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (b : M) :
    (tracePolyC k m b).natDegree ≤ 2 ^ k - 2 := by
  have h4 := four_le_two_pow hk
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_tracePolyC]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hlt : 2 ^ s % (2 ^ k - 1) < 2 ^ k - 1 := Nat.mod_lt _ (by omega)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The univariate polynomial
$D(b, u) = \sum_{0 \le s < j < m} b^{2^s + 2^j} u^{(2^s + 2^j) \bmod (2^k - 1)}$ in $M[u]$. -/
noncomputable def subtracePolyD {M : Type*} [CommRing M] (k m : ℕ) (b : M) : Polynomial M :=
  ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
    Polynomial.C (b ^ (2 ^ s + 2 ^ j)) * Polynomial.X ^ ((2 ^ s + 2 ^ j) % (2 ^ k - 1))

/-- Defining double-sum expansion for `subtracePolyD`. -/
theorem subtracePolyD_def {M : Type*} [CommRing M] (k m : ℕ) (b : M) :
    subtracePolyD k m b =
      ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
        Polynomial.C (b ^ (2 ^ s + 2 ^ j)) * Polynomial.X ^ ((2 ^ s + 2 ^ j) % (2 ^ k - 1)) := by
  rfl

/-- Coefficient formula for `subtracePolyD k m b`. -/
theorem coeff_subtracePolyD {M : Type*} [CommRing M] (k m : ℕ) (b : M) (i : ℕ) :
    (subtracePolyD k m b).coeff i =
      ∑ j ∈ Finset.range m, ∑ s ∈ Finset.range j,
        if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = i then b ^ (2 ^ s + 2 ^ j) else 0 := by
  rw [subtracePolyD_def, coeff_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Coefficient formula for `subtracePolyD k m b` in terms of `Polynomial.aeval b
(subtraceCoeffPoly k m i)`. -/
theorem coeff_subtracePolyD_eq_aeval {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (k m : ℕ)
    (b : M) (i : ℕ) :
    (subtracePolyD k m b).coeff i = Polynomial.aeval b (subtraceCoeffPoly k m i) := by
  rw [coeff_subtracePolyD, aeval_subtraceCoeffPoly]

/-- Expansion of `subtracePolyD k m b` as $\sum_{i = 0}^{2^k - 2} D_i(b) u^i$ when $k \ge 2$. -/
theorem subtracePolyD_eq_sum_range {M : Type*} [CommRing M] [Algebra (ZMod 2) M] {k : ℕ}
    (hk : 2 ≤ k) (m : ℕ) (b : M) :
    subtracePolyD k m b =
      ∑ i ∈ Finset.range (2 ^ k - 1),
        Polynomial.C (Polynomial.aeval b (subtraceCoeffPoly k m i)) * Polynomial.X ^ i := by
  have h4 := four_le_two_pow hk
  ext n
  rw [coeff_subtracePolyD_eq_aeval, coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < 2 ^ k - 1
  · symm
    calc
      ∑ i ∈ Finset.range (2 ^ k - 1),
          (if n = i then Polynomial.aeval b (subtraceCoeffPoly k m i) else 0)
          = ∑ i ∈ Finset.range (2 ^ k - 1),
              (if i = n then Polynomial.aeval b (subtraceCoeffPoly k m i) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [eq_comm]
      _ = Polynomial.aeval b (subtraceCoeffPoly k m n) := by
            rw [Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hn) h]
  · have hzero : (∑ i ∈ Finset.range (2 ^ k - 1),
        (if n = i then Polynomial.aeval b (subtraceCoeffPoly k m i) else 0)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hi; omega)
    rw [hzero, aeval_subtraceCoeffPoly]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hlt : (2 ^ s + 2 ^ j) % (2 ^ k - 1) < 2 ^ k - 1 := Nat.mod_lt _ (by omega)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Degree bound `(subtracePolyD k m b).natDegree ≤ 2 ^ k - 2` for `k ≥ 2`. -/
theorem natDegree_subtracePolyD_le {M : Type*} [CommRing M] {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (b : M) :
    (subtracePolyD k m b).natDegree ≤ 2 ^ k - 2 := by
  have h4 := four_le_two_pow hk
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_subtracePolyD]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  have hlt : (2 ^ s + 2 ^ j) % (2 ^ k - 1) < 2 ^ k - 1 := Nat.mod_lt _ (by omega)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

end PolynomialDefinitions

/-! ### 3. Modular Exponent Reduction and Closed Forms for `C₁` and `D₁` -/

section ClosedForms

private lemma two_pow_sub_one_dvd_two_pow_mul_sub_one (k t : ℕ) :
    2 ^ k - 1 ∣ 2 ^ (t * k) - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2 : 1 ≤ 2 ^ (t * k) := Nat.one_le_two_pow
    have h3 : 2 ^ (t * k) ≤ 2 ^ (t * k) * 2 ^ k := Nat.le_mul_of_pos_right _ h1
    have hsplit : 2 ^ ((t + 1) * k) - 1 = 2 ^ (t * k) * (2 ^ k - 1) + (2 ^ (t * k) - 1) := by
      rw [add_mul, one_mul, pow_add, Nat.mul_sub_one]
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_left _ _) ih

/-- Equation `(6)`: for `k ≥ 2`, `t * k ≤ s < (t + 1) * k`,
`2 ^ s % (2 ^ k - 1) = 2 ^ (s - t * k)`. -/
theorem two_pow_mod_two_pow_sub_one {k t s : ℕ} (hk : 2 ≤ k) (hlo : t * k ≤ s)
    (hhi : s < (t + 1) * k) :
    2 ^ s % (2 ^ k - 1) = 2 ^ (s - t * k) := by
  obtain ⟨q, hq⟩ := two_pow_sub_one_dvd_two_pow_mul_sub_one k t
  have h1 : 1 ≤ 2 ^ (t * k) := Nat.one_le_two_pow
  have hpow_split : 2 ^ s = 2 ^ (s - t * k) + (2 ^ k - 1) * (2 ^ (s - t * k) * q) := by
    calc
      2 ^ s = 2 ^ (s - t * k + t * k) := by rw [Nat.sub_add_cancel hlo]
      _ = 2 ^ (s - t * k) * 2 ^ (t * k) := pow_add _ _ _
      _ = 2 ^ (s - t * k) * ((2 ^ (t * k) - 1) + 1) := by rw [Nat.sub_add_cancel h1]
      _ = 2 ^ (s - t * k) + (2 ^ k - 1) * (2 ^ (s - t * k) * q) := by rw [hq]; ring
  rw [add_mul, one_mul] at hhi
  have hrem_lt : s - t * k ≤ k - 1 := by omega
  have h2rem_lt : 2 ^ (s - t * k) < 2 ^ k - 1 := by
    have hle1 : 2 ^ (s - t * k) ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hrem_lt
    have h2k1 : 2 ≤ 2 ^ (k - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 1 by omega)
    have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      calc
        2 ^ k = 2 ^ (1 + (k - 1)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 2 * 2 ^ (k - 1) := by rw [pow_add, pow_one]
    omega
  rw [hpow_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2rem_lt]

private lemma two_pow_mod_eq_two_pow_mod_of_ge_two {k u : ℕ} (hk : 2 ≤ k) :
    2 ^ u % (2 ^ k - 1) = 2 ^ (u % k) := by
  have hk_pos : 0 < k := by omega
  have hdiv_le : (u / k) * k ≤ u := by simpa [mul_comm] using Nat.div_mul_le_self u k
  have hlt_succ : u < (u / k + 1) * k := by simpa [mul_comm] using Nat.lt_mul_div_succ u hk_pos
  have h := two_pow_mod_two_pow_sub_one hk hdiv_le hlt_succ
  have hrem : u - (u / k) * k = u % k := by
    have hdiv := Nat.div_add_mod u k
    rw [mul_comm] at hdiv
    omega
  rwa [hrem] at h

/-- Closed form for `traceCoeffPoly k (3 * k) 1` when `k ≥ 2`. -/
theorem traceCoeffPoly_one_eq {k : ℕ} (hk : 2 ≤ k) :
    traceCoeffPoly k (3 * k) 1 =
      Polynomial.X + Polynomial.X ^ 2 ^ k + Polynomial.X ^ 2 ^ (2 * k) := by
  have hk_pos : 0 < k := by omega
  have hpow_eq_one : ∀ r : ℕ, (2 ^ r = 1) ↔ r = 0 := fun r ↦ by
    cases r with
    | zero => simp
    | succ r =>
      have hge : 2 ≤ 2 ^ (r + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r + 1 by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
      omega
  have hblock : ∀ t : ℕ,
      (∑ r ∈ Finset.range k,
        if 2 ^ (t * k + r) % (2 ^ k - 1) = 1 then
          (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ (t * k + r) else 0) =
        Polynomial.X ^ 2 ^ (t * k) := fun t ↦ by
    have hterm : ∀ r ∈ Finset.range k,
        (if 2 ^ (t * k + r) % (2 ^ k - 1) = 1 then
          (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ (t * k + r) else 0) =
            if r = 0 then Polynomial.X ^ 2 ^ (t * k + r) else 0 := fun r hr ↦ by
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hmod := two_pow_mod_two_pow_sub_one (t := t) (s := t * k + r) hk (by omega)
        (by rw [add_mul, one_mul]; omega)
      simp only [hmod, show t * k + r - t * k = r by omega, hpow_eq_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk_pos) h, add_zero]
  conv_lhs =>
    rw [traceCoeffPoly_def, show 3 * k = 2 * k + k by omega, Finset.sum_range_add,
      show 2 * k = k + k by omega, Finset.sum_range_add]
  have hb0 := hblock 0
  have hb1 := hblock 1
  have hb2 := hblock 2
  simp only [zero_mul, zero_add, pow_zero, pow_one, one_mul] at hb0 hb1
  rw [hb0, hb1, show k + k = 2 * k by omega, hb2]

/-- Evaluation of `traceCoeffPoly k (3 * k) 1` in any `ZMod 2`-algebra `M` (`k ≥ 2`). -/
theorem aeval_traceCoeffPoly_one {M : Type*} [CommRing M] [Algebra (ZMod 2) M] {k : ℕ}
    (hk : 2 ≤ k) (a : M) :
    Polynomial.aeval a (traceCoeffPoly k (3 * k) 1) = a + a ^ 2 ^ k + a ^ 2 ^ (2 * k) := by
  rw [traceCoeffPoly_one_eq hk, map_add, map_add, Polynomial.aeval_X, map_pow, Polynomial.aeval_X,
    map_pow, Polynomial.aeval_X]

private lemma two_pow_add_two_pow_mod_eq_one_iff {k a b : ℕ} (hk : 2 ≤ k) (ha : a < k)
    (hb : b < k) :
    (2 ^ a + 2 ^ b) % (2 ^ k - 1) = 1 ↔ a = k - 1 ∧ b = k - 1 := by
  have h4 := four_le_two_pow hk
  have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ (1 + (k - 1)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 * 2 ^ (k - 1) := by rw [pow_add, pow_one]
  constructor
  · intro hmod
    by_contra hne
    have hsum_le : 2 ^ a + 2 ^ b ≤ 2 ^ k - 1 := by
      have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        calc
          2 ^ (k - 1) = 2 ^ (1 + (k - 2)) := by rw [show 1 + (k - 2) = k - 1 by omega]
          _ = 2 * 2 ^ (k - 2) := by rw [pow_add, pow_one]
      by_cases ha_top : a = k - 1
      · have hba : 2 ^ b ≤ 2 ^ (k - 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [ha_top]
        omega
      · have haa : 2 ^ a ≤ 2 ^ (k - 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hbb : 2 ^ b ≤ 2 ^ (k - 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
    have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rcases Nat.eq_or_lt_of_le hsum_le with heq | hlt
    · rw [heq, Nat.mod_self] at hmod
      exact one_ne_zero hmod.symm
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
  · rintro ⟨rfl, rfl⟩
    have heq : 2 ^ (k - 1) + 2 ^ (k - 1) = 1 + (2 ^ k - 1) * 1 := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma two_pow_add_two_pow_mod_eq_one_of_lt_three_mul {k s j : ℕ} (hk : 2 ≤ k)
    (hs : s < 3 * k) (hj : j < 3 * k) :
    (2 ^ s + 2 ^ j) % (2 ^ k - 1) = 1 ↔
      (s = k - 1 ∨ s = 2 * k - 1 ∨ s = 3 * k - 1) ∧
        (j = k - 1 ∨ j = 2 * k - 1 ∨ j = 3 * k - 1) := by
  have hk_pos : 0 < k := by omega
  have hrem_iff : ∀ u : ℕ, u < 3 * k →
      (u % k = k - 1 ↔ u = k - 1 ∨ u = 2 * k - 1 ∨ u = 3 * k - 1) := fun u hu ↦ by
    constructor
    · intro hrem
      have hdiv := Nat.div_add_mod u k
      rw [hrem] at hdiv
      have hq : u / k < 3 := Nat.div_lt_of_lt_mul (by omega)
      rcases hq_val : u / k with _ | _ | _ | n
      · rw [hq_val] at hdiv; left; omega
      · rw [hq_val] at hdiv; right; left; omega
      · rw [hq_val] at hdiv; right; right; omega
      · exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) (hq_val ▸ hq))
    · rintro (rfl | rfl | rfl)
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show 2 * k - 1 = k * 1 + (k - 1) by omega, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [show 3 * k - 1 = k * 2 + (k - 1) by omega, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
  have hadd : (2 ^ s + 2 ^ j) % (2 ^ k - 1) = (2 ^ (s % k) + 2 ^ (j % k)) % (2 ^ k - 1) := by
    calc
      (2 ^ s + 2 ^ j) % (2 ^ k - 1)
          = (2 ^ s % (2 ^ k - 1) + 2 ^ j % (2 ^ k - 1)) % (2 ^ k - 1) := Nat.add_mod _ _ _
      _ = (2 ^ (s % k) + 2 ^ (j % k)) % (2 ^ k - 1) := by
          rw [two_pow_mod_eq_two_pow_mod_of_ge_two hk, two_pow_mod_eq_two_pow_mod_of_ge_two hk]
  rw [hadd, two_pow_add_two_pow_mod_eq_one_iff hk (Nat.mod_lt _ hk_pos) (Nat.mod_lt _ hk_pos),
    hrem_iff s hs, hrem_iff j hj]

/-- Closed form for `subtraceCoeffPoly k (3 * k) 1` when `k ≥ 2`. -/
theorem subtraceCoeffPoly_one_eq {k : ℕ} (hk : 2 ≤ k) :
    subtraceCoeffPoly k (3 * k) 1 =
      Polynomial.X ^ (2 ^ (k - 1) + 2 ^ (2 * k - 1)) +
        Polynomial.X ^ (2 ^ (k - 1) + 2 ^ (3 * k - 1)) +
        Polynomial.X ^ (2 ^ (2 * k - 1) + 2 ^ (3 * k - 1)) := by
  rw [subtraceCoeffPoly_def]
  let f : ℕ → ℕ → Polynomial (ZMod 2) := fun s j ↦ Polynomial.X ^ (2 ^ s + 2 ^ j)
  have hpair : ∀ j ∈ Finset.range (3 * k), ∀ s ∈ Finset.range j,
      (if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = 1 then f s j else 0) =
        (if j = 2 * k - 1 ∧ s = k - 1 then f s j else 0) +
          (if j = 3 * k - 1 ∧ s = k - 1 then f s j else 0) +
          (if j = 3 * k - 1 ∧ s = 2 * k - 1 then f s j else 0) := fun j hj s hs ↦ by
    have hj_lt : j < 3 * k := Finset.mem_range.mp hj
    have hs_lt : s < j := Finset.mem_range.mp hs
    simp only [two_pow_add_two_pow_mod_eq_one_of_lt_three_mul hk (hs_lt.trans hj_lt) hj_lt]
    by_cases h2 : j = 2 * k - 1 <;> by_cases h3 : j = 3 * k - 1 <;>
      by_cases hs1 : s = k - 1 <;> by_cases hs2 : s = 2 * k - 1 <;> simp_all <;> omega
  have hsingleton : ∀ J S : ℕ, S < J → J < 3 * k →
      (∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
        if j = J ∧ s = S then f s j else 0) = f S J := fun J S hSJ hJm ↦ by
    have hinner : ∀ j ∈ Finset.range (3 * k),
        (∑ s ∈ Finset.range j, if j = J ∧ s = S then f s j else 0) =
          if j = J then ∑ s ∈ Finset.range j, if s = S then f s j else 0 else 0 := fun j _ ↦ by
      by_cases hj : j = J
      · simp [hj]
      · simp [hj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hJm) h,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hSJ) h]
  calc
    ∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
        (if (2 ^ s + 2 ^ j) % (2 ^ k - 1) = 1 then f s j else 0)
        = ∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
            ((if j = 2 * k - 1 ∧ s = k - 1 then f s j else 0) +
              (if j = 3 * k - 1 ∧ s = k - 1 then f s j else 0) +
              (if j = 3 * k - 1 ∧ s = 2 * k - 1 then f s j else 0)) :=
          Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ hpair j hj s hs
    _ = (∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
            if j = 2 * k - 1 ∧ s = k - 1 then f s j else 0) +
          (∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
            if j = 3 * k - 1 ∧ s = k - 1 then f s j else 0) +
          (∑ j ∈ Finset.range (3 * k), ∑ s ∈ Finset.range j,
            if j = 3 * k - 1 ∧ s = 2 * k - 1 then f s j else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = f (k - 1) (2 * k - 1) + f (k - 1) (3 * k - 1) + f (2 * k - 1) (3 * k - 1) := by
          rw [hsingleton (2 * k - 1) (k - 1) (by omega) (by omega),
            hsingleton (3 * k - 1) (k - 1) (by omega) (by omega),
            hsingleton (3 * k - 1) (2 * k - 1) (by omega) (by omega)]

/-- Evaluation of `subtraceCoeffPoly k (3 * k) 1` in any `ZMod 2`-algebra `M` (`k ≥ 2`). -/
theorem aeval_subtraceCoeffPoly_one {M : Type*} [CommRing M] [Algebra (ZMod 2) M] {k : ℕ}
    (hk : 2 ≤ k) (a : M) :
    Polynomial.aeval a (subtraceCoeffPoly k (3 * k) 1) =
      a ^ (2 ^ (k - 1) + 2 ^ (2 * k - 1)) +
        a ^ (2 ^ (k - 1) + 2 ^ (3 * k - 1)) +
        a ^ (2 ^ (2 * k - 1) + 2 ^ (3 * k - 1)) := by
  rw [subtraceCoeffPoly_one_eq hk, map_add, map_add, map_pow, map_pow, map_pow,
    Polynomial.aeval_X]

end ClosedForms

/-! ### 4. Evaluation Bridge, Zero-Evaluation Rigidity, and Sharpness at `z = 0` -/

section EvaluationAndVanishing

private lemma algebraMap_pow_two_pow_sub_one_eq_one {K M : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Algebra K M] {z : K} (hz : z ≠ 0) :
    (algebraMap K M z) ^ (2 ^ binaryDegree K - 1) = 1 := by
  let _ := Fintype.ofFinite K
  rw [← map_pow, ← card_eq_two_pow_binaryDegree K, FiniteField.pow_card_sub_one_eq_one z hz,
    map_one]

private lemma pow_mod_two_pow_sub_one_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {u : M}
    {d : ℕ} (hu : u ^ d = 1) (e : ℕ) :
    u ^ (e % d) = u ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e d]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

/-- For `k = binaryDegree K ≥ 2`, `(tracePolyC k m b).eval (algebraMap K M z) = absTrace m (b *
algebraMap K M z)` for every `z : K`. -/
theorem eval_tracePolyC_eq_absTrace {K M : Type*} [Field K] [Finite K] [CharP K 2] [Field M]
    [Algebra K M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (b : M) (z : K) :
    (tracePolyC (binaryDegree K) m b).eval (algebraMap K M z) =
      absTrace m (b * algebraMap K M z) := by
  let k := binaryDegree K
  rw [tracePolyC_def, eval_finset_sum]
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, mul_zero, absTrace_zero_arg]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hmod_pos : 0 < 2 ^ s % (2 ^ k - 1) := by
      rw [two_pow_mod_eq_two_pow_mod_of_ge_two hk]
      exact Nat.two_pow_pos _
    rw [zero_pow hmod_pos.ne', mul_zero]
  · rw [absTrace_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_mod_two_pow_sub_one_eq_pow_of_pow_eq_one (algebraMap_pow_two_pow_sub_one_eq_one hz),
      mul_pow]

/-- For `z ≠ 0` in `K`,
`(subtracePolyD (binaryDegree K) m b).eval (algebraMap K M z) =
subtrace m (b * algebraMap K M z)`. -/
theorem eval_subtracePolyD_eq_subtrace {K M : Type*} [Field K] [Finite K] [CharP K 2] [Field M]
    [Algebra K M] (m : ℕ) (b : M) {z : K} (hz : z ≠ 0) :
    (subtracePolyD (binaryDegree K) m b).eval (algebraMap K M z) =
      subtrace m (b * algebraMap K M z) := by
  rw [subtracePolyD_def, subtrace_def, eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    pow_mod_two_pow_sub_one_eq_pow_of_pow_eq_one (algebraMap_pow_two_pow_sub_one_eq_one hz),
    mul_pow]

/-- Necessity of the nonzero guard `z ≠ 0` in `eval_subtracePolyD_eq_subtrace`: at `k = 2`,
`m = 6`, `b = 1`, `z = 0`, we have `(subtracePolyD 2 6 1).eval 0 = 1 ≠ 0 = subtrace 6 (1 * 0)`. -/
theorem eval_subtracePolyD_zero_ne_subtrace_example :
    (subtracePolyD 2 6 (1 : ZMod 2)).eval 0 ≠ subtrace 6 ((1 : ZMod 2) * 0) := by
  have hlhs : (subtracePolyD 2 6 (1 : ZMod 2)).eval 0 = 1 := by
    rw [subtracePolyD_def, eval_finset_sum]
    simp_rw [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul]
    decide
  have hrhs : subtrace 6 ((1 : ZMod 2) * 0) = 0 := by rw [mul_zero, subtrace_zero_arg]
  rw [hlhs, hrhs]
  decide

/-- Any polynomial `P : Polynomial M` vanishing on all `algebraMap K M z` (`z : K`) is divisible
by `X ^ 2 ^ binaryDegree K - X`. -/
theorem X_pow_sub_X_dvd_of_forall_eval_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Algebra K M] {P : Polynomial M}
    (heval : ∀ z : K, P.eval (algebraMap K M z) = 0) :
    Polynomial.X ^ 2 ^ binaryDegree K - Polynomial.X ∣ P := by
  classical
  let _ := Fintype.ofFinite K
  let S : Finset M := Finset.univ.image (algebraMap K M)
  let R : Polynomial M := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hS_card : S.card = 2 ^ binaryDegree K := by
    rw [Finset.card_image_of_injective _ (algebraMap K M).injective, Finset.card_univ,
      card_eq_two_pow_binaryDegree K]
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic S _ fun r _ ↦ Polynomial.monic_X_sub_C r
  have hR_deg : R.natDegree = 2 ^ binaryDegree K := by
    rw [Polynomial.natDegree_prod_of_monic S _ fun r _ ↦ Polynomial.monic_X_sub_C r]
    simp [hS_card]
  have hcop : Set.Pairwise (S : Set M) fun r₁ r₂ ↦
      IsCoprime (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) := by
    intro r₁ _ r₂ _ hne
    refine ⟨Polynomial.C (r₂ - r₁)⁻¹, -Polynomial.C (r₂ - r₁)⁻¹, ?_⟩
    have hdiff : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    calc
      Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
          -Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₂)
          = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  have hdvd_of_eval : ∀ f : Polynomial M, (∀ r ∈ S, f.eval r = 0) → R ∣ f := fun f hf ↦
    Finset.prod_dvd_of_coprime hcop fun r hr ↦ Polynomial.dvd_iff_isRoot.mpr (hf r hr)
  let Q : Polynomial M := Polynomial.X ^ 2 ^ binaryDegree K - Polynomial.X
  have hpow_gt : 1 < 2 ^ binaryDegree K :=
    Nat.one_lt_pow (Nat.ne_of_gt (binaryDegree_pos K)) (by decide : 1 < 2)
  have hQ_deg : Q.natDegree = 2 ^ binaryDegree K := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hpow_gt
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X_pow_sub
      (lt_of_le_of_lt Polynomial.degree_X_le (by exact_mod_cast hpow_gt))
  have hRQ : R ∣ Q := by
    apply hdvd_of_eval Q
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨z, _, rfl⟩
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      ← card_eq_two_pow_binaryDegree K, FiniteField.pow_card, sub_self]
  have hQ_eq_R : Q = R :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hR_monic hQ_monic hRQ (by rw [hQ_deg, hR_deg])
  change Q ∣ P
  rw [hQ_eq_R]
  apply hdvd_of_eval P
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨z, _, rfl⟩
  exact heval z

/-- If `[K : 𝔽₂] ≥ 2` and `(tracePolyC (binaryDegree K) m a).eval (algebraMap K M z) = 0` for
all `z : K`, then `tracePolyC (binaryDegree K) m a = 0`. -/
theorem tracePolyC_eq_zero_of_forall_eval_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Algebra K M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (heval : ∀ z : K, (tracePolyC (binaryDegree K) m a).eval (algebraMap K M z) = 0) :
    tracePolyC (binaryDegree K) m a = 0 := by
  by_contra hne
  have hdvd : Polynomial.X ^ 2 ^ binaryDegree K - Polynomial.X ∣
      tracePolyC (binaryDegree K) m a :=
    X_pow_sub_X_dvd_of_forall_eval_eq_zero heval
  have hdeg_le : (Polynomial.X ^ 2 ^ binaryDegree K - (Polynomial.X : Polynomial M)).natDegree ≤
      (tracePolyC (binaryDegree K) m a).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  have h4 := four_le_two_pow hk
  have hQ_deg :
      (Polynomial.X ^ 2 ^ binaryDegree K - (Polynomial.X : Polynomial M)).natDegree =
        2 ^ binaryDegree K := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
  have hC_deg := natDegree_tracePolyC_le hk m a
  omega

/-- Vanishing of all `aeval a (traceCoeffPoly (binaryDegree K) m i)` when
`∀ z : K, absTrace m (a * algebraMap K M z) = 0` and `[K : 𝔽₂] ≥ 2`. -/
theorem aeval_traceCoeffPoly_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2] [Field M]
    [Algebra K M] [Algebra (ZMod 2) M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (htr : ∀ z : K, absTrace m (a * algebraMap K M z) = 0) (i : ℕ) :
    Polynomial.aeval a (traceCoeffPoly (binaryDegree K) m i) = 0 := by
  have heval : ∀ z : K, (tracePolyC (binaryDegree K) m a).eval (algebraMap K M z) = 0 := by
    intro z
    rw [eval_tracePolyC_eq_absTrace hk m a z, htr z]
  have hC0 : tracePolyC (binaryDegree K) m a = 0 :=
    tracePolyC_eq_zero_of_forall_eval_eq_zero hk m a heval
  rw [← coeff_tracePolyC_eq_aeval, hC0, Polynomial.coeff_zero]

/-- Specialization `C₁(a) = 0`. -/
theorem aeval_traceCoeffPoly_one_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2] [Field M]
    [Algebra K M] [Algebra (ZMod 2) M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (htr : ∀ z : K, absTrace m (a * algebraMap K M z) = 0) :
    Polynomial.aeval a (traceCoeffPoly (binaryDegree K) m 1) = 0 :=
  aeval_traceCoeffPoly_eq_zero hk m a htr 1

/-- If `[K : 𝔽₂] ≥ 2` and `(subtracePolyD (binaryDegree K) m a).eval (algebraMap K M z) = 0` for
every nonzero `z ∈ K^\times`, then `subtracePolyD (binaryDegree K) m a = 0`. -/
theorem subtracePolyD_eq_zero_of_forall_eval_eq_zero {K M : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Algebra K M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (heval : ∀ z : K, z ≠ 0 →
      (subtracePolyD (binaryDegree K) m a).eval (algebraMap K M z) = 0) :
    subtracePolyD (binaryDegree K) m a = 0 := by
  classical
  let _ := Fintype.ofFinite K
  by_contra hne
  let T : Finset M := (Finset.univ : Finset Kˣ).image fun u : Kˣ ↦ algebraMap K M (u : K)
  have hinj : Function.Injective fun u : Kˣ ↦ algebraMap K M (u : K) :=
    (algebraMap K M).injective.comp Units.val_injective
  have hT_card : T.card = 2 ^ binaryDegree K - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_units, Nat.card_eq_fintype_card, card_eq_two_pow_binaryDegree K]
  have hT_sub : T ⊆ (subtracePolyD (binaryDegree K) m a).roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact heval (u : K) u.ne_zero
  have hcard_le : T.card ≤ (subtracePolyD (binaryDegree K) m a).natDegree :=
    (Finset.card_le_card hT_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have hD_deg := natDegree_subtracePolyD_le hk m a
  have h4 := four_le_two_pow hk
  omega

/-- Vanishing of all `aeval a (subtraceCoeffPoly (binaryDegree K) m i)` when
`∀ z : K, z ≠ 0 → subtrace m (a * algebraMap K M z) = 0` and `[K : 𝔽₂] ≥ 2`. -/
theorem aeval_subtraceCoeffPoly_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2] [Field M]
    [Algebra K M] [Algebra (ZMod 2) M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (hsub : ∀ z : K, z ≠ 0 → subtrace m (a * algebraMap K M z) = 0) (i : ℕ) :
    Polynomial.aeval a (subtraceCoeffPoly (binaryDegree K) m i) = 0 := by
  have heval : ∀ z : K, z ≠ 0 →
      (subtracePolyD (binaryDegree K) m a).eval (algebraMap K M z) = 0 := by
    intro z hz
    rw [eval_subtracePolyD_eq_subtrace m a hz, hsub z hz]
  have hD0 : subtracePolyD (binaryDegree K) m a = 0 :=
    subtracePolyD_eq_zero_of_forall_eval_eq_zero hk m a heval
  rw [← coeff_subtracePolyD_eq_aeval, hD0, Polynomial.coeff_zero]

/-- Specialization `D₁(a) = 0`. -/
theorem aeval_subtraceCoeffPoly_one_eq_zero {K M : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Algebra K M] [Algebra (ZMod 2) M] (hk : 2 ≤ binaryDegree K) (m : ℕ) (a : M)
    (hsub : ∀ z : K, z ≠ 0 → subtrace m (a * algebraMap K M z) = 0) :
    Polynomial.aeval a (subtraceCoeffPoly (binaryDegree K) m 1) = 0 :=
  aeval_subtraceCoeffPoly_eq_zero hk m a hsub 1

end EvaluationAndVanishing

/-! ### 5. Auxiliary Polynomial `G(A)` and Final Power Relations -/

section FinalRelations

/-- Auxiliary polynomial
$G(A) = A^{2^k + 1} + A^{2^{2k} + 1} + A^{2^{2k} + 2^k} \in \mathbb{F}_2[A]$. -/
noncomputable def auxPolyG (k : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ (2 * k) + 1) +
    Polynomial.X ^ (2 ^ (2 * k) + 2 ^ k)

/-- Defining formula for `auxPolyG`. -/
theorem auxPolyG_def (k : ℕ) :
    auxPolyG k =
      Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ (2 * k) + 1) +
        Polynomial.X ^ (2 ^ (2 * k) + 2 ^ k) := by
  rfl

/-- Evaluation of `auxPolyG k` in any `ZMod 2`-algebra `M`. -/
theorem aeval_auxPolyG {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (k : ℕ) (a : M) :
    Polynomial.aeval a (auxPolyG k) =
      a ^ (2 ^ k + 1) + a ^ (2 ^ (2 * k) + 1) + a ^ (2 ^ (2 * k) + 2 ^ k) := by
  rw [auxPolyG_def, map_add, map_add, map_pow, map_pow, map_pow, Polynomial.aeval_X]

/-- Equation `(8)`: $D_1(A) = G(A)^{2^{k - 1}}$ in $\mathbb{F}_2[A]$ for
$k \ge 2$. -/
theorem subtraceCoeffPoly_one_eq_auxPolyG_pow {k : ℕ} (hk : 2 ≤ k) :
    subtraceCoeffPoly k (3 * k) 1 = auxPolyG k ^ 2 ^ (k - 1) := by
  rw [subtraceCoeffPoly_one_eq hk, auxPolyG_def,
    add_pow_char_pow _ _ 2 (k - 1), add_pow_char_pow _ _ 2 (k - 1)]
  simp only [← pow_mul]
  have he1 : (2 ^ k + 1) * 2 ^ (k - 1) = 2 ^ (k - 1) + 2 ^ (2 * k - 1) := by
    rw [add_mul, one_mul, ← pow_add, show k + (k - 1) = 2 * k - 1 by omega, add_comm]
  have he2 : (2 ^ (2 * k) + 1) * 2 ^ (k - 1) = 2 ^ (k - 1) + 2 ^ (3 * k - 1) := by
    rw [add_mul, one_mul, ← pow_add, show 2 * k + (k - 1) = 3 * k - 1 by omega, add_comm]
  have he3 : (2 ^ (2 * k) + 2 ^ k) * 2 ^ (k - 1) = 2 ^ (2 * k - 1) + 2 ^ (3 * k - 1) := by
    rw [add_mul, ← pow_add, ← pow_add, show 2 * k + (k - 1) = 3 * k - 1 by omega,
      show k + (k - 1) = 2 * k - 1 by omega, add_comm]
  rw [he1, he2, he3]

/-- Polynomial identity
$G(A) + A^{2^k} (A + A^{2^k} + A^{2^{2k}}) = A^{2^k + 1}(A^{2^k - 1} + (A^{2^k - 1})^{2^k})$
for all $k \ge 1$. -/
theorem auxPolyG_add_X_pow_mul_std {k : ℕ} (hk : 1 ≤ k) :
    auxPolyG k +
        Polynomial.X ^ 2 ^ k *
          (Polynomial.X + Polynomial.X ^ 2 ^ k + Polynomial.X ^ 2 ^ (2 * k)) =
      Polynomial.X ^ (2 ^ k + 1) *
        (Polynomial.X ^ (2 ^ k - 1) + (Polynomial.X ^ (2 ^ k - 1)) ^ 2 ^ k) := by
  have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle_2k : 2 ^ k ≤ 2 ^ (2 * k) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hexp1 : 2 ^ k + 1 + (2 ^ k - 1) = 2 ^ k + 2 ^ k := by omega
  have hexp2 : 2 ^ k + 1 + (2 ^ k - 1) * 2 ^ k = 2 ^ (2 * k) + 1 := by
    rw [Nat.sub_mul, one_mul, ← pow_add, show k + k = 2 * k by omega]
    omega
  have hlhs :
      auxPolyG k +
          Polynomial.X ^ 2 ^ k *
            (Polynomial.X + Polynomial.X ^ 2 ^ k + Polynomial.X ^ 2 ^ (2 * k)) =
        (Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ (2 * k) + 1) +
          Polynomial.X ^ (2 ^ (2 * k) + 2 ^ k)) +
          (Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ k + 2 ^ k) +
            Polynomial.X ^ (2 ^ (2 * k) + 2 ^ k)) := by
    rw [auxPolyG_def, mul_add, mul_add,
      show (Polynomial.X : Polynomial (ZMod 2)) ^ 2 ^ k * Polynomial.X =
        Polynomial.X ^ (2 ^ k + 1) from by rw [← pow_succ],
      ← pow_add, ← pow_add, add_comm (2 ^ k) (2 ^ (2 * k))]
  have hrhs :
      (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ k + 1) *
          (Polynomial.X ^ (2 ^ k - 1) + (Polynomial.X ^ (2 ^ k - 1)) ^ 2 ^ k) =
        Polynomial.X ^ (2 ^ k + 2 ^ k) + Polynomial.X ^ (2 ^ (2 * k) + 1) := by
    rw [mul_add, ← pow_mul, ← pow_add, ← pow_add, hexp1, hexp2]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  rw [hlhs, hrhs]
  linear_combination (Polynomial.X ^ (2 ^ k + 1) + Polynomial.X ^ (2 ^ (2 * k) + 2 ^ k)) * h2

/-- Equation `(9)`:
$G(A) + A^{2^k} C_1(A) = A^{2^k + 1}(A^{2^k - 1} + (A^{2^k - 1})^{2^k})$ in $\mathbb{F}_2[A]$
for $k \ge 2$. -/
theorem auxPolyG_add_X_pow_mul_traceCoeffPoly_one {k : ℕ} (hk : 2 ≤ k) :
    auxPolyG k + Polynomial.X ^ 2 ^ k * traceCoeffPoly k (3 * k) 1 =
      Polynomial.X ^ (2 ^ k + 1) *
        (Polynomial.X ^ (2 ^ k - 1) + (Polynomial.X ^ (2 ^ k - 1)) ^ 2 ^ k) := by
  rw [traceCoeffPoly_one_eq hk]
  exact auxPolyG_add_X_pow_mul_std (by omega)

/-- Under the hypotheses $k = [K : \mathbb{F}_2] \ge 2$, $[M : \mathbb{F}_2] = 3k$,
$a \neq 0$, and $\mathcal{K}_{2^{3k}}(u) = 0$ for all $u \in a K^\times$, the element
$a^{2^k - 1}$ lies in $K$. -/
theorem pow_two_pow_sub_one_mem_range_of_kloostermanCoset {K M : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Fintype M] [CharP M 2] [Algebra K M] (hk : 2 ≤ binaryDegree K)
    (hdeg : binaryDegree M = 3 * binaryDegree K) {a : M} (ha : a ≠ 0)
    (hcoset : ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0) :
    a ^ (2 ^ binaryDegree K - 1) ∈ Set.range (algebraMap K M) := by
  let k := binaryDegree K
  have hm : 4 ≤ binaryDegree M := by omega
  have hS := absTrace_mul_eq_zero_and_subtrace_mul_eq_zero_of_forall_unitCoset hm ha hcoset
  let _ := ZMod.algebra M 2
  have hC1 : Polynomial.aeval a (traceCoeffPoly k (3 * k) 1) = 0 := by
    rw [← hdeg]
    exact aeval_traceCoeffPoly_one_eq_zero hk (binaryDegree M) a fun z ↦ (hS z).1
  have hD1 : Polynomial.aeval a (subtraceCoeffPoly k (3 * k) 1) = 0 := by
    rw [← hdeg]
    exact aeval_subtraceCoeffPoly_one_eq_zero hk (binaryDegree M) a fun z _ ↦ (hS z).2
  have hG_pow : (Polynomial.aeval a (auxPolyG k)) ^ 2 ^ (k - 1) = 0 := by
    rw [← map_pow, ← subtraceCoeffPoly_one_eq_auxPolyG_pow hk]
    exact hD1
  have hG : Polynomial.aeval a (auxPolyG k) = 0 := eq_zero_of_pow_eq_zero hG_pow
  have hfin := congrArg (Polynomial.aeval a) (auxPolyG_add_X_pow_mul_traceCoeffPoly_one hk)
  change Polynomial.aeval a (auxPolyG k + Polynomial.X ^ 2 ^ k * traceCoeffPoly k (3 * k) 1) =
      Polynomial.aeval a
        (Polynomial.X ^ (2 ^ k + 1) *
          (Polynomial.X ^ (2 ^ k - 1) + (Polynomial.X ^ (2 ^ k - 1)) ^ 2 ^ k)) at hfin
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, hG, hC1, mul_zero, add_zero] at hfin
  have ha_pow_ne : a ^ (2 ^ k + 1) ≠ 0 := pow_ne_zero _ ha
  have hsum0 : a ^ (2 ^ k - 1) + (a ^ (2 ^ k - 1)) ^ 2 ^ k = 0 :=
    (mul_eq_zero.mp hfin.symm).resolve_left ha_pow_ne
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  have hfix : (a ^ (2 ^ k - 1)) ^ 2 ^ k = a ^ (2 ^ k - 1) := by
    linear_combination hsum0 - a ^ (2 ^ k - 1) * h2
  exact mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr hfix

/-- Under the hypotheses $k = [K : \mathbb{F}_2] \ge 2$, $[M : \mathbb{F}_2] = 3k$,
$a \neq 0$, and $\mathcal{K}_{2^{3k}}(u) = 0$ for all $u \in a K^\times$, we have
$a^{3(2^k - 1)} + 1 = 0$. -/
theorem pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_kloostermanCoset {K M : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Fintype M] [CharP M 2] [Algebra K M]
    (hk : 2 ≤ binaryDegree K) (hdeg : binaryDegree M = 3 * binaryDegree K) {a : M} (ha : a ≠ 0)
    (hcoset : ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0) :
    a ^ (3 * (2 ^ binaryDegree K - 1)) + 1 = 0 := by
  let k := binaryDegree K
  have hmem : a ^ (2 ^ k - 1) ∈ Set.range (algebraMap K M) :=
    pow_two_pow_sub_one_mem_range_of_kloostermanCoset hk hdeg ha hcoset
  have hfix : (a ^ (2 ^ k - 1)) ^ 2 ^ k = a ^ (2 ^ k - 1) :=
    mem_range_algebraMap_iff_pow_two_pow_eq_self.mp hmem
  have hfix2 : (a ^ (2 ^ k - 1)) ^ 2 ^ (2 * k) = a ^ (2 ^ k - 1) := by
    rw [show 2 * k = k + k by omega, pow_add, pow_mul, hfix, hfix]
  have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : (2 ^ k - 1) * (2 ^ (2 * k) + 2 ^ k + 1) = 2 ^ (3 * k) - 1 := by
    have hpow2k : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    have hpow3k : 2 ^ (3 * k) = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm 3 k]
    have hq3 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [hpow2k, hpow3k]
    zify [hq, hq3]
    ring
  have ha_card : a ^ (2 ^ (3 * k) - 1) = 1 := by
    rw [← hdeg, ← card_eq_two_pow_binaryDegree M]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hcube : (a ^ (2 ^ k - 1)) ^ 3 = 1 := by
    calc
      (a ^ (2 ^ k - 1)) ^ 3
          = a ^ (2 ^ k - 1) * a ^ (2 ^ k - 1) * a ^ (2 ^ k - 1) := by ring
      _ = (a ^ (2 ^ k - 1)) ^ 2 ^ (2 * k) * (a ^ (2 ^ k - 1)) ^ 2 ^ k * a ^ (2 ^ k - 1) := by
          rw [hfix2, hfix]
      _ = (a ^ (2 ^ k - 1)) ^ (2 ^ (2 * k) + 2 ^ k + 1) := by
          rw [pow_add, pow_add, pow_one]
      _ = a ^ ((2 ^ k - 1) * (2 ^ (2 * k) + 2 ^ k + 1)) := by rw [← pow_mul]
      _ = a ^ (2 ^ (3 * k) - 1) := by rw [hexp]
      _ = 1 := ha_card
  rw [← pow_mul, mul_comm (2 ^ k - 1) 3] at hcube
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  linear_combination hcube + h2

end FinalRelations

end Papers.arxiv_2110_15585

end
