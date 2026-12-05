module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galamo Monkam, "The generalization of
   Schr\"oder's theorem (1871): The multinomial theorem for formal power series under
   composition", arXiv:2103.02427 (v1), https://arxiv.org/abs/2103.02427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Iterated Formal Power Series Composition and the Multinomial Theorem

This module formalizes the foundational definitions and background results on formal power series
with zero constant term, composition, multiplication, iterated composition $f^{(n)}$, the
multinomial theorem under multiplication, and nested simplex sums.

## Main declarations

* `Papers.arxiv_2103_02427.zeroConstSeries`: the set $\mathbb{X}(R)$ of formal power series over
  $R$ with zero constant coefficient.
* `Papers.arxiv_2103_02427.compIter`: the $n$-fold compositional iterate $f^{(n)}$ of a formal
  power series $f \in R\llbracket X \rrbracket$.
* `Papers.arxiv_2103_02427.multinomialIndices`: exponent tuples $(r_1, \dots, r_k)$ with
  $\sum_{j=1}^k r_j = i$ and $\sum_{j=1}^k j r_j = k$.
* `Papers.arxiv_2103_02427.multinomialMvPoly`: universal integer multivariate polynomial in
  $k - i + 1$ variables expressing the coefficient of $X^k$ in $f^i$.
* `Papers.arxiv_2103_02427.coeff_pow_one_eq`: base case $a_k^{[1]} = a_k$ of Definition 2.2.1.
* `Papers.arxiv_2103_02427.coeff_pow_eq_sum_multinomial`: the multinomial theorem for formal
  power series under multiplication.
* `Papers.arxiv_2103_02427.nestedRangeSum`: $\alpha$-fold nested simplex sum over non-negative
  integer indices with bounded partial sums.

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Section 1 (`main.tex:98-99`): $n$-fold composition $f^{(n)}$.
  - Section 2.1, Definition (`main.tex:107-115`): $\mathbb{X}(S)$, formal power series with zero
    constant term.
  - Section 2.1, Definition (`main.tex:116-124`): composition $(f \circ g)(x)$ and multiplication
    $(f \cdot g)(x)$.
  - Section 2.2, Definition (`main.tex:131-141`): coefficients $a_k^{[i]}$ of $(f(x))^i$.
  - Section 2.2, `` (`main.tex:142-157`): The Multinomial Theorem (parts (i), (ii),
    (iii)).
  - Section 2.3 (`main.tex:167`): conjugation invariance of $f^{(n)}$.

## Formalization Notes

None in the definitions and results covered by this module (in Definition 2.1.2(2) at
`main.tex:123`, for series with zero constant term, $g_0 a_n = g_n a_0 = 0$, so the sum from
$j = 1$ to $n$ coincides with the full convolution sum $\sum_{j=0}^n g_j a_{n-j}$).
-/

public section

namespace Papers.arxiv_2103_02427

open PowerSeries
open scoped BigOperators Nat

section ZeroConstAndComp

variable {R : Type*}

/-- The set $\mathbb{X}(R)$ of univariate formal power series over $R$ with zero constant term,
i.e., series of the form $\sum_{k=1}^{\infty} a_k X^k$. -/
def zeroConstSeries (R : Type*) [Semiring R] : Set R⟦X⟧ :=
  {f : R⟦X⟧ | constantCoeff f = 0}

@[simp]
lemma mem_zeroConstSeries_iff [Semiring R] (f : R⟦X⟧) :
    f ∈ zeroConstSeries R ↔ constantCoeff f = 0 :=
  Iff.rfl

/-- `X` belongs to $\mathbb{X}(R)$. -/
lemma X_mem_zeroConstSeries [Semiring R] : (X : R⟦X⟧) ∈ zeroConstSeries R :=
  constantCoeff_X

section CommRing

variable [CommRing R]

/-- Composition of formal power series in $\mathbb{X}(R)$ stays in $\mathbb{X}(R)$. -/
lemma subst_mem_zeroConstSeries {f g : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (hg : g ∈ zeroConstSeries R) :
    f.subst g ∈ zeroConstSeries R :=
  constantCoeff_subst_eq_zero hg f hf

/-- Finite-sum coefficient formula for composition of formal power series in $\mathbb{X}(R)$:
$[X^n](f \circ g) = \sum_{i=1}^n a_i [X^n](g^i)$ for all $n \in \mathbb{N}$. -/
theorem coeff_subst_zeroConst {f g : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (hg : g ∈ zeroConstSeries R) (n : ℕ) :
    coeff n (f.subst g) = ∑ i ∈ Finset.Icc 1 n, coeff i f * coeff n (g ^ i) := by
  rw [coeff_subst_eq_sum_range f hg n]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  rw [coeff_zero_eq_constantCoeff, hf, zero_mul, zero_add]
  rfl

/-- Multiplication formula for formal power series in $\mathbb{X}(R)$:
$[X^n](f \cdot g) = \sum_{j=1}^n g_j f_{n-j}$ for all $n \in \mathbb{N}$. -/
theorem coeff_mul_zeroConst {f g : R⟦X⟧}
    (hg : g ∈ zeroConstSeries R) (n : ℕ) :
    coeff n (f * g) = ∑ j ∈ Finset.Icc 1 n, coeff j g * coeff (n - j) f := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  dsimp only
  rw [coeff_zero_eq_constantCoeff, hg, zero_mul, zero_add]
  rfl

/-- The $n$-fold compositional iterate $f^{(n)}$ of a formal power series
$f \in R\llbracket X \rrbracket$, with $f^{(0)} = X$ and $f^{(n+1)} = f^{(n)} \circ f$. -/
noncomputable def compIter (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => X
  | n + 1 => (compIter f n).subst f

@[simp]
lemma compIter_zero (f : R⟦X⟧) : compIter f 0 = X := by
  simp [compIter]

@[simp]
lemma compIter_succ (f : R⟦X⟧) (n : ℕ) :
    compIter f (n + 1) = (compIter f n).subst f := by
  simp [compIter]

lemma compIter_one (f : R⟦X⟧) (hf : f ∈ zeroConstSeries R) :
    compIter f 1 = f := by
  rw [compIter_succ, compIter_zero, subst_X (.of_constantCoeff_zero' hf)]

/-- Iterated composition stays in $\mathbb{X}(R)$ when $f \in \mathbb{X}(R)$. -/
lemma compIter_mem_zeroConstSeries {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    compIter f n ∈ zeroConstSeries R := by
  induction n with
  | zero => simp
  | succ n ih => exact subst_mem_zeroConstSeries ih hf

/-- Left/right associativity for iterated composition: $f^{(n+1)} = f \circ f^{(n)}$. -/
lemma compIter_succ_left {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) (n : ℕ) :
    compIter f (n + 1) = f.subst (compIter f n) := by
  induction n with
  | zero =>
    rw [compIter_one f hf, compIter_zero, X_subst]
  | succ n ih =>
    have hfn : HasSubst (compIter f n) :=
      .of_constantCoeff_zero' (compIter_mem_zeroConstSeries hf n)
    have hf' : HasSubst f := .of_constantCoeff_zero' hf
    rw [compIter_succ]
    conv_lhs => rw [ih]
    rw [subst_comp_subst_apply hfn hf', ← compIter_succ]

/-- Multiplicativity of iteration indices under composition:
$f^{(m)} \circ f^{(n)} = f^{(m + n)}$ for $f \in \mathbb{X}(R)$. -/
lemma compIter_subst_compIter {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) (m n : ℕ) :
    (compIter f m).subst (compIter f n) = compIter f (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf' : HasSubst f := .of_constantCoeff_zero' hf
    have hfn : HasSubst (compIter f n) :=
      .of_constantCoeff_zero' (compIter_mem_zeroConstSeries hf n)
    rw [compIter_succ, ← subst_comp_subst_apply hfn hf', ih, ← compIter_succ, Nat.add_assoc]

/-- Conjugation invariance of iterated composition for formal power series with zero constant
term: if $\phi \circ \psi = X$, $\psi \circ \phi = X$, and $f = \phi \circ g \circ \psi$, then
$f^{(n)} = \phi \circ g^{(n)} \circ \psi$. -/
theorem compIter_conj {f g φ ψ : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (hg : g ∈ zeroConstSeries R)
    (hφ : φ ∈ zeroConstSeries R) (hψ : ψ ∈ zeroConstSeries R)
    (hφψ : φ.subst ψ = X) (hψφ : ψ.subst φ = X)
    (hconj : f = φ.subst (g.subst ψ)) (n : ℕ) :
    compIter f n = φ.subst ((compIter g n).subst ψ) := by
  have hφ' : HasSubst φ := .of_constantCoeff_zero' hφ
  have hψ' : HasSubst ψ := .of_constantCoeff_zero' hψ
  have hg' : HasSubst g := .of_constantCoeff_zero' hg
  have hf' : HasSubst f := .of_constantCoeff_zero' hf
  induction n with
  | zero =>
    simpa [compIter_zero, subst_X hψ'] using hφψ.symm
  | succ n ih =>
    have hgn : HasSubst (compIter g n) :=
      .of_constantCoeff_zero' (compIter_mem_zeroConstSeries hg n)
    have hgnψ : HasSubst ((compIter g n).subst ψ) :=
      .of_constantCoeff_zero' (subst_mem_zeroConstSeries (compIter_mem_zeroConstSeries hg n) hψ)
    have hgψ : HasSubst (g.subst ψ) :=
      .of_constantCoeff_zero' (subst_mem_zeroConstSeries hg hψ)
    have hφgψ : HasSubst (φ.subst (g.subst ψ)) := by
      rw [← hconj]; exact hf'
    calc
      compIter f (n + 1)
        = PowerSeries.subst (PowerSeries.subst (PowerSeries.subst ψ g) φ)
            (PowerSeries.subst (PowerSeries.subst ψ (compIter g n)) φ) := by
            rw [compIter_succ, ih, hconj]
      _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.subst (PowerSeries.subst ψ g) φ)
            (PowerSeries.subst ψ (compIter g n))) φ := by
            rw [subst_comp_subst_apply hgnψ hφgψ]
      _ = PowerSeries.subst
            (PowerSeries.subst
              (PowerSeries.subst (PowerSeries.subst (PowerSeries.subst ψ g) φ) ψ)
              (compIter g n)) φ := by
            rw [subst_comp_subst_apply hψ' hφgψ]
      _ = PowerSeries.subst
            (PowerSeries.subst
              (PowerSeries.subst (PowerSeries.subst ψ g) (PowerSeries.subst φ ψ))
              (compIter g n)) φ := by
            rw [← subst_comp_subst_apply hφ' hgψ]
      _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.subst ψ g) (compIter g n)) φ := by
            rw [hψφ, subst_X hgψ]
      _ = PowerSeries.subst (PowerSeries.subst ψ (PowerSeries.subst g (compIter g n))) φ := by
            rw [← subst_comp_subst_apply hg' hψ']
      _ = PowerSeries.subst (PowerSeries.subst ψ (compIter g (n + 1))) φ := by
            rw [← compIter_succ]

/-- Bridge between `compIter` on `TauCeti.FormalCoordinate.toPowerSeries` and group powers. -/
lemma compIter_formalCoordinate (φ : TauCeti.FormalCoordinate R) (n : ℕ) :
    compIter φ.toPowerSeries n = (φ ^ n).toPowerSeries := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [compIter_succ, ih, pow_succ, TauCeti.FormalCoordinate.toPowerSeries_mul]

/-- Conjugation invariance on `TauCeti.FormalCoordinate`: $(φ g φ^{-1})^n = φ g^n φ^{-1}$. -/
lemma formalCoordinate_conj_pow (φ g : TauCeti.FormalCoordinate R) (n : ℕ) :
    (φ * g * φ⁻¹) ^ n = φ * g ^ n * φ⁻¹ := by
  rw [conj_pow]

end CommRing

end ZeroConstAndComp

section MultinomialMultiplication

/-- For $f \in \mathbb{X}(R)$, $[X^k](f^i) = 0$ whenever $k < i$. -/
lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {i k : ℕ} (hk : k < i) :
    coeff k (f ^ i) = 0 := by
  have hdvd : X ^ i ∣ f ^ i := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) i
  exact (X_pow_dvd_iff.mp hdvd) k hk

/-- Diagonal coefficient of $f^i$ for $f \in \mathbb{X}(R)$: $[X^i](f^i) = a_1^i$. -/
lemma coeff_pow_self {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (i : ℕ) :
    coeff i (f ^ i) = (coeff 1 f) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', coeff_mul, pow_succ']
    rw [Finset.sum_eq_single (1, i)]
    · dsimp only
      rw [ih]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      rcases lt_trichotomy a 1 with ha | ha | ha
      · have ha0 : a = 0 := by omega
        subst ha0
        dsimp only
        rw [coeff_zero_eq_constantCoeff, hf, zero_mul]
      · exfalso
        apply hne
        ext <;> omega
      · have hb : b < i := by omega
        dsimp only
        rw [coeff_pow_eq_zero_of_lt hf hb, mul_zero]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_antidiagonal]
      omega

/-- $[X^k](f^1) = a_k$. -/
lemma coeff_pow_one_eq {R : Type*} [Semiring R] (f : R⟦X⟧) (k : ℕ) :
    coeff k (f ^ 1) = coeff k f := by
  rw [pow_one]

/-- Part (ii) of the Multinomial Theorem (``): $[X^k](f^2) = \sum_{j=1}^{k-1} a_j a_{k-j}$
for $f \in \mathbb{X}(R)$ and all $k \ge 1$. -/
theorem coeff_sq_eq_sum {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k : ℕ} (hk : 1 ≤ k) :
    coeff k (f ^ 2) = ∑ j ∈ Finset.Ico 1 k, coeff j f * coeff (k - j) f := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  dsimp only
  rw [coeff_zero_eq_constantCoeff, hf, zero_mul, zero_add]
  rw [Finset.sum_Ico_succ_top hk]
  rw [Nat.sub_self, coeff_zero_eq_constantCoeff, hf, mul_zero, add_zero]

/-- Explicit small-degree power coefficients ($k \le 5$) for $f \in \mathbb{X}(R)$ used in
Sections 2.2, 4, 8.1, 8.2, and 9.2. -/
lemma coeff_three_pow_two {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 3 (f ^ 2) = 2 * coeff 1 f * coeff 2 f := by
  rw [coeff_sq_eq_sum hf (by omega)]
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide)]
  ring

lemma coeff_four_pow_two {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 4 (f ^ 2) = 2 * coeff 1 f * coeff 3 f + (coeff 2 f) ^ 2 := by
  rw [coeff_sq_eq_sum hf (by omega)]
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

lemma coeff_five_pow_two {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 5 (f ^ 2) = 2 * coeff 1 f * coeff 4 f + 2 * coeff 2 f * coeff 3 f := by
  rw [coeff_sq_eq_sum hf (by omega)]
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

lemma coeff_four_pow_three {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 4 (f ^ 3) = 3 * (coeff 1 f) ^ 2 * coeff 2 f := by
  rw [pow_succ, coeff_mul]
  have hA4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [hA4]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  dsimp only
  rw [coeff_pow_eq_zero_of_lt hf (by omega : 0 < 2),
    coeff_pow_eq_zero_of_lt hf (by omega : 1 < 2),
    coeff_pow_self hf 2, coeff_three_pow_two hf,
    coeff_zero_eq_constantCoeff, hf]
  ring

lemma coeff_five_pow_three {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 5 (f ^ 3) = 3 * (coeff 1 f) ^ 2 * coeff 3 f + 3 * coeff 1 f * (coeff 2 f) ^ 2 := by
  rw [pow_succ, coeff_mul]
  have hA5 : Finset.antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  rw [hA5]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  dsimp only
  rw [coeff_pow_eq_zero_of_lt hf (by omega : 0 < 2),
    coeff_pow_eq_zero_of_lt hf (by omega : 1 < 2),
    coeff_pow_self hf 2, coeff_three_pow_two hf, coeff_four_pow_two hf,
    coeff_zero_eq_constantCoeff, hf]
  ring

lemma coeff_five_pow_four {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : f ∈ zeroConstSeries R) :
    coeff 5 (f ^ 4) = 4 * (coeff 1 f) ^ 3 * coeff 2 f := by
  rw [pow_succ, coeff_mul]
  have hA5 : Finset.antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  rw [hA5]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  dsimp only
  rw [coeff_pow_eq_zero_of_lt hf (by omega : 0 < 3),
    coeff_pow_eq_zero_of_lt hf (by omega : 1 < 3),
    coeff_pow_eq_zero_of_lt hf (by omega : 2 < 3),
    coeff_pow_self hf 3, coeff_four_pow_three hf,
    coeff_zero_eq_constantCoeff, hf]
  ring

/-- Exponent tuples $r = (r_1, \dots, r_k) \in (\mathrm{Fin}\,k \to \mathbb{N})$ (indexed by
$j \in \mathrm{Fin}\,k$ representing degree $j + 1$) satisfying $\sum_{j=1}^k r_j = i$ and
$\sum_{j=1}^k j r_j = k$. -/
def multinomialIndices (i k : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.piAntidiag Finset.univ i).filter fun r ↦ ∑ j : Fin k, (j.1 + 1) * r j = k

lemma mem_multinomialIndices_iff (i k : ℕ) (r : Fin k → ℕ) :
    r ∈ multinomialIndices i k ↔
      (∑ j : Fin k, r j = i) ∧ (∑ j : Fin k, (j.1 + 1) * r j = k) := by
  simp [multinomialIndices, Finset.mem_piAntidiag]

/-- Any tuple in `multinomialIndices i k` vanishes at indices $j$ with $(j + 1) > k - i + 1$
when $i \ge 1$. -/
lemma multinomialIndices_zero_of_gt {i k : ℕ} (_hi : 1 ≤ i) {r : Fin k → ℕ}
    (hr : r ∈ multinomialIndices i k) {j : Fin k} (hj : k - i + 1 ≤ j.1 + 1)
    (hne : j.1 + 1 ≠ k - i + 1) :
    r j = 0 := by
  rw [mem_multinomialIndices_iff] at hr
  rcases hr with ⟨hsum, hwt⟩
  by_contra hr0
  have hrpos : 1 ≤ r j := Nat.pos_of_ne_zero hr0
  have hsplit_sum : ∑ m : Fin k, r m = r j + ∑ m ∈ Finset.univ.erase j, r m :=
    (Finset.add_sum_erase _ r (Finset.mem_univ j)).symm
  have hsplit_wt :
      ∑ m : Fin k, (m.1 + 1) * r m =
        (j.1 + 1) * r j + ∑ m ∈ Finset.univ.erase j, (m.1 + 1) * r m :=
    (Finset.add_sum_erase _ (fun m : Fin k ↦ (m.1 + 1) * r m) (Finset.mem_univ j)).symm
  have hlow : ∑ m ∈ Finset.univ.erase j, r m ≤ ∑ m ∈ Finset.univ.erase j, (m.1 + 1) * r m :=
    Finset.sum_le_sum fun m _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos m.1)
  have hj1 : k - i + 1 ≤ j.1 := by omega
  have hjr : k - i + 1 ≤ j.1 * r j :=
    le_trans hj1 (Nat.le_mul_of_pos_right j.1 hrpos)
  have hmul : (j.1 + 1) * r j = j.1 * r j + r j := by ring
  omega

/-- Part (i) of the Multinomial Theorem (``): for $f \in \mathbb{X}(R)$,
$$[X^k](f^i) = \sum_{r \in \mathrm{multinomialIndices}(i,k)}
  \binom{i}{r_1, \dots, r_k} a_1^{r_1} \cdots a_k^{r_k}.$$ -/
theorem coeff_pow_eq_sum_multinomial {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) (i k : ℕ) :
    coeff k (f ^ i) =
      ∑ r ∈ multinomialIndices i k,
        (Nat.multinomial Finset.univ r : R) * ∏ j : Fin k, (coeff (j.1 + 1) f) ^ r j := by
  classical
  let p : R⟦X⟧ := ∑ j : Fin k, C (coeff (j.1 + 1) f) * X ^ (j.1 + 1)
  have hdiff : X ^ (k + 1) ∣ f - p := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, sub_eq_zero]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp only [coeff_zero_eq_constantCoeff, p, map_sum, map_mul, map_pow,
        constantCoeff_C, constantCoeff_X, zero_pow (Nat.succ_ne_zero _), mul_zero,
        Finset.sum_const_zero]
      exact hf
    · have hdk : d - 1 < k := by omega
      simp only [p, map_sum, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨d - 1, hdk⟩]
      · simp [show (d - 1) + 1 = d by omega]
      · intro j _ hj
        rw [ite_eq_right_iff]
        intro h
        exfalso
        apply hj
        ext
        dsimp
        omega
      · simp
  have hpow_diff : X ^ (k + 1) ∣ f ^ i - p ^ i :=
    dvd_trans hdiff (sub_dvd_pow_sub_pow f p i)
  have hcoeff_eq : coeff k (f ^ i) = coeff k (p ^ i) := by
    have hz : coeff k (f ^ i - p ^ i) = 0 :=
      (X_pow_dvd_iff.mp hpow_diff) k (Nat.lt_succ_self k)
    rwa [map_sub, sub_eq_zero] at hz
  rw [hcoeff_eq]
  change coeff k ((∑ j : Fin k, C (coeff (j.1 + 1) f) * X ^ (j.1 + 1)) ^ i) = _
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ _ i, map_sum]
  simp only [coeff_natCast_mul]
  have hprod :
      ∀ r : Fin k → ℕ,
        (∏ j : Fin k, (C (coeff (j.1 + 1) f) * X ^ (j.1 + 1)) ^ r j) =
          C (∏ j : Fin k, (coeff (j.1 + 1) f) ^ r j) *
            X ^ (∑ j : Fin k, (j.1 + 1) * r j) := by
    intro r
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← map_pow, ← map_prod]
  simp_rw [hprod, coeff_C_mul_X_pow]
  have hite : ∀ r : Fin k → ℕ,
      (↑(Nat.multinomial Finset.univ r) : R) *
        (if k = ∑ j : Fin k, (j.1 + 1) * r j then
          ∏ j : Fin k, (coeff (j.1 + 1) f) ^ r j else 0) =
      if ∑ j : Fin k, (j.1 + 1) * r j = k then
        (↑(Nat.multinomial Finset.univ r) : R) *
          ∏ j : Fin k, (coeff (j.1 + 1) f) ^ r j else 0 := by
    intro r
    by_cases h : ∑ j : Fin k, (j.1 + 1) * r j = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hite, ← Finset.sum_filter]
  rfl

/-- Characteristic-zero field / algebra form of part (i) of the Multinomial Theorem (``):
dividing by $\prod r_j!$. -/
theorem coeff_pow_eq_sum_multinomial_div {K : Type*} [Field K] [CharZero K] {f : K⟦X⟧}
    (hf : f ∈ zeroConstSeries K) (i k : ℕ) :
    coeff k (f ^ i) =
      ∑ r ∈ multinomialIndices i k,
        ((i ! : K) / ∏ j : Fin k, ((r j)! : K)) *
          ∏ j : Fin k, (coeff (j.1 + 1) f) ^ r j := by
  rw [coeff_pow_eq_sum_multinomial hf i k]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  congr 1
  have hrsum : ∑ j : Fin k, r j = i := ((mem_multinomialIndices_iff i k r).mp hr).1
  have hspec : (∏ j : Fin k, (r j)!) * Nat.multinomial Finset.univ r = i ! := by
    simpa [hrsum] using Nat.multinomial_spec Finset.univ r
  have hprod_ne : (∏ j : Fin k, ((r j)! : K)) ≠ 0 := by
    rw [← Nat.cast_prod, Nat.cast_ne_zero]
    exact Nat.pos_iff_ne_zero.mp (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (r j))
  rw [eq_div_iff hprod_ne, mul_comm]
  exact_mod_cast hspec

/-- Universal integer multivariate polynomial in $k - i + 1$ variables expressing $[X^k](f^i)$
for $1 \le i \le k$ (Part (iii) of Theorem ``). -/
noncomputable def multinomialMvPoly (i k : ℕ) : MvPolynomial (Fin (k - i + 1)) ℤ :=
  ∑ r ∈ multinomialIndices i k,
    (Nat.multinomial Finset.univ r : ℤ) •
      ∏ j ∈ Finset.univ.attach,
        if hj : j.1.1 < k - i + 1 then (MvPolynomial.X ⟨j.1.1, hj⟩) ^ r j.1 else 1

/-- Part (iii) of the Multinomial Theorem (``): for $1 \le i \le k$, $[X^k](f^i)$ is
the evaluation of the universal integer polynomial `multinomialMvPoly i k` at the coefficients
$(a_1, \dots, a_{k-i+1})$. -/
theorem coeff_pow_eq_eval_multinomialMvPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {i k : ℕ} (hi : 1 ≤ i) (_hik : i ≤ k) :
    coeff k (f ^ i) =
      MvPolynomial.eval (fun j : Fin (k - i + 1) ↦ coeff (j.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (multinomialMvPoly i k)) := by
  rw [coeff_pow_eq_sum_multinomial hf i k]
  simp only [multinomialMvPoly, map_sum, MvPolynomial.eval_map, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_prod, zsmul_eq_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hc :
      MvPolynomial.eval₂ (Int.castRingHom R) (fun j : Fin (k - i + 1) ↦ coeff (j.1 + 1) f)
          (↑(Nat.multinomial Finset.univ r) : MvPolynomial (Fin (k - i + 1)) ℤ) =
        (Nat.multinomial Finset.univ r : R) := by
    rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin (k - i + 1)) ℤ),
      MvPolynomial.eval₂_C, map_natCast]
  rw [hc]
  congr 1
  rw [← Finset.prod_attach (Finset.univ : Finset (Fin k))
    (fun j : Fin k ↦ (coeff (j.1 + 1) f) ^ r j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp
  · have hr0 : r j.1 = 0 :=
      multinomialIndices_zero_of_gt hi hr (by omega) (by omega)
    simp [hr0]

end MultinomialMultiplication

section NestedSimplexSum

/-- $\alpha$-fold nested range sum with remaining slack $m$:
$\sum_{i_0=0}^{m} \sum_{i_1=0}^{m-i_0} \cdots \sum_{i_{\alpha-1}=0}^{m-i_0-\cdots-i_{\alpha-2}}
  g(i_0, \dots, i_{\alpha-1})$. -/
def nestedRangeSumAux {R : Type*} [AddCommMonoid R] :
    (α : ℕ) → ((Fin α → ℕ) → R) → ℕ → R
  | 0, g, _ => g Fin.elim0
  | α + 1, g, m =>
    ∑ i₀ ∈ Finset.range (m + 1),
      nestedRangeSumAux α (fun tail ↦ g (Fin.cons i₀ tail)) (m - i₀)

/-- $\alpha$-fold nested range sum:
$$\mathrm{nestedRangeSum}\,g\,\alpha\,n =
  \sum_{i_0=0}^{n-\alpha} \sum_{i_1=0}^{n-i_0-\alpha} \cdots
    \sum_{i_{\alpha-1}=0}^{n-i_0-\cdots-i_{\alpha-2}-\alpha} g(i_0, \dots, i_{\alpha-1}),$$
returning $0$ when $n < \alpha$. -/
def nestedRangeSum {R : Type*} [AddCommMonoid R]
    {α : ℕ} (g : (Fin α → ℕ) → R) (n : ℕ) : R :=
  if α ≤ n then nestedRangeSumAux α g (n - α) else 0

lemma nestedRangeSum_of_lt {R : Type*} [AddCommMonoid R]
    {α n : ℕ} (g : (Fin α → ℕ) → R) (h : n < α) :
    nestedRangeSum g n = 0 := by
  simp [nestedRangeSum, not_le.mpr h]

lemma nestedRangeSum_of_le {R : Type*} [AddCommMonoid R]
    {α n : ℕ} (g : (Fin α → ℕ) → R) (h : α ≤ n) :
    nestedRangeSum g n = nestedRangeSumAux α g (n - α) := by
  simp [nestedRangeSum, h]

@[simp]
lemma nestedRangeSumAux_zero {R : Type*} [AddCommMonoid R]
    (g : (Fin 0 → ℕ) → R) (m : ℕ) :
    nestedRangeSumAux 0 g m = g Fin.elim0 := by
  simp [nestedRangeSumAux]

lemma nestedRangeSumAux_succ {R : Type*} [AddCommMonoid R]
    (α : ℕ) (g : (Fin (α + 1) → ℕ) → R) (m : ℕ) :
    nestedRangeSumAux (α + 1) g m =
      ∑ i₀ ∈ Finset.range (m + 1),
        nestedRangeSumAux α (fun tail ↦ g (Fin.cons i₀ tail)) (m - i₀) := by
  simp [nestedRangeSumAux]

lemma nestedRangeSum_succ {R : Type*} [AddCommMonoid R]
    {α : ℕ} (g : (Fin (α + 1) → ℕ) → R) (n : ℕ) :
    nestedRangeSum g n =
      ∑ i₀ ∈ Finset.range (n - α),
        nestedRangeSum (fun tail ↦ g (Fin.cons i₀ tail)) (n - i₀ - 1) := by
  by_cases h : α + 1 ≤ n
  · rw [nestedRangeSum_of_le g h, nestedRangeSumAux_succ]
    have h1 : n - (α + 1) + 1 = n - α := by omega
    rw [h1]
    refine Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
    have hi₀' : i₀ < n - α := Finset.mem_range.mp hi₀
    have hsub : α ≤ n - i₀ - 1 := by omega
    rw [nestedRangeSum_of_le _ hsub]
    congr 1
    omega
  · have h0 : n - α = 0 := by omega
    rw [nestedRangeSum_of_lt g (by omega), h0, Finset.range_zero, Finset.sum_empty]

lemma nestedRangeSum_one {R : Type*} [AddCommMonoid R]
    (g : (Fin 1 → ℕ) → R) (n : ℕ) :
    nestedRangeSum g n = ∑ i₀ ∈ Finset.range n, g (fun _ ↦ i₀) := by
  rw [nestedRangeSum_succ, Nat.sub_zero]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [nestedRangeSum_of_le _ (Nat.zero_le _), nestedRangeSumAux_zero]
  congr 1
  ext j
  fin_cases j
  rfl

lemma nestedRangeSumAux_congr {R : Type*} [AddCommMonoid R]
    {α : ℕ} {g₁ g₂ : (Fin α → ℕ) → R} (h : ∀ i, g₁ i = g₂ i) (m : ℕ) :
    nestedRangeSumAux α g₁ m = nestedRangeSumAux α g₂ m := by
  induction α generalizing m with
  | zero => simp [h]
  | succ α ih =>
    simp only [nestedRangeSumAux_succ]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ih (fun tail ↦ h (Fin.cons i₀ tail)) (m - i₀)

lemma nestedRangeSum_congr {R : Type*} [AddCommMonoid R]
    {α : ℕ} {g₁ g₂ : (Fin α → ℕ) → R} (h : ∀ i, g₁ i = g₂ i) (n : ℕ) :
    nestedRangeSum g₁ n = nestedRangeSum g₂ n := by
  by_cases hα : α ≤ n
  · simp only [nestedRangeSum_of_le _ hα]
    exact nestedRangeSumAux_congr h _
  · simp [nestedRangeSum, hα]

lemma nestedRangeSumAux_mul_left {R : Type*} [Semiring R]
    {α : ℕ} (c : R) (g : (Fin α → ℕ) → R) (m : ℕ) :
    nestedRangeSumAux α (fun i ↦ c * g i) m = c * nestedRangeSumAux α g m := by
  induction α generalizing m with
  | zero => simp
  | succ α ih =>
    simp only [nestedRangeSumAux_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i₀ _ ↦ ih (fun tail ↦ g (Fin.cons i₀ tail)) (m - i₀)

lemma nestedRangeSum_mul_left {R : Type*} [Semiring R]
    {α : ℕ} (c : R) (g : (Fin α → ℕ) → R) (n : ℕ) :
    nestedRangeSum (fun i ↦ c * g i) n = c * nestedRangeSum g n := by
  by_cases hα : α ≤ n
  · simp only [nestedRangeSum_of_le _ hα, nestedRangeSumAux_mul_left]
  · simp [nestedRangeSum, hα]

end NestedSimplexSum

end Papers.arxiv_2103_02427
