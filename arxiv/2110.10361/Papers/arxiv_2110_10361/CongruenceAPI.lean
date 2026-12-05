module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He-Xia Ni, "Some $q$-congruences involving
   central $q$-binomial coefficients", arXiv:2110.10361, https://arxiv.org/abs/2110.10361.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QLucas
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Auxiliary $q$-Lucas Lemmas, Rational-Function Congruences, and $q \to 1$ Reductions

This module provides the shared infrastructure for formalizing He-Xia Ni's paper
*Some $q$-congruences involving central $q$-binomial coefficients* (`arXiv:2110.10361`), including
the paper's two auxiliary $q$-Lucas lemmas (Lemmas 2.1 and 2.2), nonvanishing and algebraic
identities in `RatFunc K`, rational-function congruences modulo $\Phi_n(q)$ (`RatFuncModEq`),
rational-number congruences modulo $p$ (`RatModEq`), and the monic lifting bridge from
`RatFuncModEq` to `LaurentPolynomial ℤ` divisibility and $q = 1$ specialization modulo $p$.

## Main declarations

- `Papers.arxiv_2110_10361.lemma_qLucas_nat`, `Papers.arxiv_2110_10361.lemma_qLucas_int`:
  Lemma 2.1 (``, eq. ``).
- `Papers.arxiv_2110_10361.lemma_qBinom_mul_mod_cyclotomic`,
  `Papers.arxiv_2110_10361.lemma_qBinom_two_mul_add_one_mod_cyclotomic`:
  Lemma 2.2 (``, eqs. ``, ``).
- `Papers.arxiv_2110_10361.RatFuncModEq`: congruence modulo $\Phi_n(q)$ in `RatFunc ℚ` with
  ring-congruence lemmas and exact bridge to `LaurentPolynomial ℤ` divisibility.
- `Papers.arxiv_2110_10361.laurentToRatFunc`, `Papers.arxiv_2110_10361.evalOneLaurent`:
  embedding $\mathbb{Z}[T; T^{-1}] \hookrightarrow \mathbb{Q}(X)$ and evaluation at $T = 1$.
- `Papers.arxiv_2110_10361.RatModEq`: $p$-local rational congruence $x \equiv y \pmod{p}$ in `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2110.10361`):
  - Lemma 2.1 (``, eq. ``, lines 274–279):
    `lemma_qLucas_nat`, `lemma_qLucas_int`.
  - Lemma 2.2 (``, eqs. ``, ``, lines 284–298):
    `lemma_qBinom_mul_mod_cyclotomic`, `lemma_qBinom_two_mul_add_one_mod_cyclotomic`.

## Formalization Notes

None for Lemmas 2.1 and 2.2.
-/

public section

namespace Papers.arxiv_2110_10361

open scoped Polynomial LaurentPolynomial

section AuxiliaryLemmas

/-- Nonnegative-index polynomial $q$-Lucas congruence: for $a, c \in \mathbb{N}$ and
$0 \le b, d < n$, $\binom{a n + b}{c n + d}_X \equiv \binom{a}{c} \binom{b}{d}_X \pmod{\Phi_n(X)}$
in $R[X]$. -/
theorem lemma_qLucas_nat (R : Type*) [CommRing R] {n : ℕ} (a c : ℕ) {b d : ℕ}
    (hb : b < n) (hd : d < n) :
    Polynomial.cyclotomic n R ∣
      QAnalogue.polyQBinom R (a * n + b) (c * n + d) -
        (a.choose c : R[X]) * QAnalogue.polyQBinom R b d :=
  QAnalogue.cyclotomic_dvd_polyQBinom_mul_add_sub R a c hb hd

/-- Signed-integer Laurent $q$-Lucas congruence: for all $a, c \in \mathbb{Z}$ and
$0 \le b, d < n$, $\binom{a n + b}{c n + d}_T \equiv \binom{a}{c} \binom{b}{d}_T \pmod{\Phi_n(T)}$
in $R[T; T^{-1}]$. -/
theorem lemma_qLucas_int (R : Type*) [CommRing R] {n : ℕ} (a c : ℤ) {b d : ℕ}
    (hb : b < n) (hd : d < n) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      QAnalogue.laurentQBinom R (a * (n : ℤ) + (b : ℤ)) (c * (n : ℤ) + (d : ℤ)) -
        ((if 0 ≤ c then Ring.choose a c.toNat else 0 : ℤ) : R[T;T⁻¹]) *
          (QAnalogue.polyQBinom R b d).toLaurent :=
  QAnalogue.cyclotomic_toLaurent_dvd_laurentQBinom_mul_add_sub R a c hb hd

/-- Cyclotomic reduction of $\binom{a n}{k}_X$: for $n > 1$ and $a, k \in \mathbb{N}$, modulo
$\Phi_n(X)$ in $R[X]$, $\binom{a n}{k}_X \equiv \binom{a}{k / n}$ if $n \mid k$ and $0$
otherwise. -/
theorem lemma_qBinom_mul_mod_cyclotomic (R : Type*) [CommRing R] {n : ℕ} (hn : 1 < n)
    (a k : ℕ) :
    Polynomial.cyclotomic n R ∣
      QAnalogue.polyQBinom R (a * n) k -
        if n ∣ k then ((a.choose (k / n) : ℕ) : R[X]) else 0 :=
  QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub_ite R (by omega) a k

/-- Cyclotomic reduction of $\binom{2 n + 1}{k}_X$: for $n > 1$ and $k \in \mathbb{N}$, modulo
$\Phi_n(X)$ in $R[X]$, $\binom{2 n + 1}{k}_X$ is congruent to $1$ for
$k \in \{0, 1, 2 n, 2 n + 1\}$, to $2$ for $k \in \{n, n + 1\}$, and to $0$ otherwise. -/
theorem lemma_qBinom_two_mul_add_one_mod_cyclotomic (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 < n) (k : ℕ) :
    Polynomial.cyclotomic n R ∣
      QAnalogue.polyQBinom R (2 * n + 1) k -
        if k = 0 ∨ k = 1 ∨ k = 2 * n ∨ k = 2 * n + 1 then (1 : R[X])
        else if k = n ∨ k = n + 1 then (2 : R[X])
        else 0 :=
  QAnalogue.cyclotomic_dvd_polyQBinom_two_mul_add_one_sub R hn k

end AuxiliaryLemmas

section RatFuncHelpers

variable {K : Type*} [Field K]

/-- `RatFunc.X` is nonzero over any field `K`. -/
lemma ratFunc_X_ne_zero : (RatFunc.X : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  exact (map_ne_zero_iff (algebraMap K[X] (RatFunc K))
    (IsFractionRing.injective K[X] (RatFunc K))).mpr Polynomial.X_ne_zero

/-- For $m \ge 1$, $1 - X^m \ne 0$ in `RatFunc K` over any field `K`. -/
lemma one_sub_X_pow_ne_zero {m : ℕ} (hm : 0 < m) :
    (1 - (RatFunc.X : RatFunc K) ^ m) ≠ 0 := by
  have hpoly : (1 - (Polynomial.X : K[X]) ^ m) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff m) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_zero] at hc
    split_ifs at hc with h0
    · omega
    · simp at hc
  have hmap : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hpoly
  simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hmap

/-- For $m \ge 1$, $1 + X^m \ne 0$ in `RatFunc K` over any field `K`. -/
lemma one_add_X_pow_ne_zero {m : ℕ} (hm : 0 < m) :
    (1 + (RatFunc.X : RatFunc K) ^ m) ≠ 0 := by
  have hpoly : (1 + (Polynomial.X : K[X]) ^ m) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff m) h
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_zero] at hc
    split_ifs at hc with h0
    · omega
    · simp at hc
  have hmap : algebraMap K[X] (RatFunc K) (1 + Polynomial.X ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hpoly
  simpa only [map_add, map_one, map_pow, RatFunc.algebraMap_X] using hmap

/-- For $m \ge 1$, $[m]_X \ne 0$ in `RatFunc K` over any field `K`. -/
lemma qInt_X_ne_zero {m : ℕ} (hm : 0 < m) :
    QAnalogue.qInt (RatFunc.X : RatFunc K) m ≠ 0 := by
  have hpoly : QAnalogue.polyQInt K m ≠ 0 := (QAnalogue.monic_polyQInt K hm).ne_zero
  have hmap : algebraMap K[X] (RatFunc K) (QAnalogue.polyQInt K m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hpoly
  rw [QAnalogue.polyQInt_def, QAnalogue.map_qInt, RatFunc.algebraMap_X] at hmap
  exact hmap

/-- For every $m \in \mathbb{N}$, $[m]_X! \ne 0$ in `RatFunc K`. -/
lemma qFactorial_X_ne_zero (m : ℕ) :
    QAnalogue.qFactorial (RatFunc.X : RatFunc K) m ≠ 0 := by
  rw [QAnalogue.qFactorial_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ qInt_X_ne_zero (Nat.succ_pos i)

/-- For $a \ge 1$ and $m \in \mathbb{N}$, $(X^a; X)_m \ne 0$ in `RatFunc K`. -/
lemma qPochhammer_X_pow_ne_zero {a : ℕ} (ha : 0 < a) (m : ℕ) :
    QAnalogue.qPochhammer ((RatFunc.X : RatFunc K) ^ a) RatFunc.X m ≠ 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [← pow_add]
  exact one_sub_X_pow_ne_zero (by omega)

/-- For every $m \in \mathbb{N}$, $(X; X)_m \ne 0$ in `RatFunc K`. -/
lemma qPochhammer_X_ne_zero (m : ℕ) :
    QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X m ≠ 0 := by
  simpa using qPochhammer_X_pow_ne_zero (K := K) (a := 1) (by decide) m

/-- For every $m \in \mathbb{N}$, $[m]_X = (1 - X^m) / (1 - X)$ in `RatFunc K`. -/
lemma qInt_X_eq_div (m : ℕ) :
    QAnalogue.qInt (RatFunc.X : RatFunc K) m =
      (1 - (RatFunc.X : RatFunc K) ^ m) / (1 - RatFunc.X) := by
  have h1 : (1 - (RatFunc.X : RatFunc K)) ≠ 0 := by
    simpa using one_sub_X_pow_ne_zero (K := K) (m := 1) (by decide)
  rw [eq_div_iff h1, mul_comm, QAnalogue.one_sub_mul_qInt]

/-- Quotient formula for $\binom{n}{k}_X$ in `RatFunc K` when $k \le n$. -/
lemma qBinom_X_eq_qPochhammer_div {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom (RatFunc.X : RatFunc K) n k =
      QAnalogue.qPochhammer RatFunc.X RatFunc.X n /
        (QAnalogue.qPochhammer RatFunc.X RatFunc.X k *
          QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - k)) := by
  have hden : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X k *
      QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - k) ≠ 0 :=
    mul_ne_zero (qPochhammer_X_ne_zero k) (qPochhammer_X_ne_zero (n - k))
  rw [eq_div_iff hden]
  rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have hpow : (1 - (RatFunc.X : RatFunc K)) ^ k * (1 - RatFunc.X) ^ (n - k) =
      (1 - RatFunc.X) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  calc
    QAnalogue.qBinom (RatFunc.X : RatFunc K) n k *
        ((1 - RatFunc.X) ^ k * QAnalogue.qFactorial RatFunc.X k *
          ((1 - RatFunc.X) ^ (n - k) * QAnalogue.qFactorial RatFunc.X (n - k)))
        = ((1 - RatFunc.X) ^ k * (1 - RatFunc.X) ^ (n - k)) *
            (QAnalogue.qBinom RatFunc.X n k *
              (QAnalogue.qFactorial RatFunc.X k * QAnalogue.qFactorial RatFunc.X (n - k))) := by
          ring
    _ = (1 - RatFunc.X) ^ n * QAnalogue.qFactorial RatFunc.X n := by
          rw [hpow, QAnalogue.qBinom_mul_qFactorial _ hk]

/-- Absorption ratio $\frac{1 - X^k}{1 - X^{n - k + 1}} \binom{n}{k}_X = \binom{n}{k - 1}_X$
in `RatFunc K` for $1 \le k \le n$. -/
lemma one_sub_pow_div_mul_qBinom_X {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1 - (RatFunc.X : RatFunc K) ^ k) / (1 - RatFunc.X ^ (n - k + 1)) *
        QAnalogue.qBinom RatFunc.X n k =
      QAnalogue.qBinom RatFunc.X n (k - 1) := by
  have hden : 1 - (RatFunc.X : RatFunc K) ^ (n - k + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have h1 : (1 - (RatFunc.X : RatFunc K)) ≠ 0 := by
    simpa using one_sub_X_pow_ne_zero (K := K) (m := 1) (by decide)
  rw [div_mul_eq_mul_div, div_eq_iff hden]
  cases n with
  | zero => omega
  | succ n' =>
    cases k with
    | zero => omega
    | succ k' =>
      have hsub : n' + 1 - (k' + 1) + 1 = n' + 1 - k' := by omega
      rw [hsub, Nat.add_sub_cancel]
      have hA := QAnalogue.qBinom_succ_mul_qInt (RatFunc.X : RatFunc K) n' k'
      have hB := QAnalogue.qBinom_mul_qInt_sub (RatFunc.X : RatFunc K) n' k'
      have heq : QAnalogue.qBinom (RatFunc.X : RatFunc K) (n' + 1) (k' + 1) *
            QAnalogue.qInt RatFunc.X (k' + 1) =
          QAnalogue.qBinom RatFunc.X (n' + 1) k' * QAnalogue.qInt RatFunc.X (n' + 1 - k') := by
        rw [hA, hB]
      calc
        (1 - (RatFunc.X : RatFunc K) ^ (k' + 1)) * QAnalogue.qBinom RatFunc.X (n' + 1) (k' + 1)
            = (1 - RatFunc.X) * (QAnalogue.qBinom RatFunc.X (n' + 1) (k' + 1) *
                QAnalogue.qInt RatFunc.X (k' + 1)) := by
              rw [← QAnalogue.one_sub_mul_qInt]; ring
        _ = (1 - RatFunc.X) * (QAnalogue.qBinom RatFunc.X (n' + 1) k' *
                QAnalogue.qInt RatFunc.X (n' + 1 - k')) := by rw [heq]
        _ = QAnalogue.qBinom RatFunc.X (n' + 1) k' * (1 - RatFunc.X ^ (n' + 1 - k')) := by
              rw [← QAnalogue.one_sub_mul_qInt]; ring

/-- Relation between $(-X^a; X)_{m + 1}$ and $(-X^a; X)_m$ in any commutative ring `A`. -/
lemma qPochhammer_neg_pow_succ {A : Type*} [CommRing A] (q : A) (a m : ℕ) :
    QAnalogue.qPochhammer (-(q ^ a)) q (m + 1) =
      QAnalogue.qPochhammer (-(q ^ a)) q m * (1 + q ^ (a + m)) := by
  rw [QAnalogue.qPochhammer_succ_right, neg_mul, sub_neg_eq_add, pow_add]

/-- Relation between $(-X^a; X)_{m + 1}$ and $(-X^{a + 1}; X)_m$ in any commutative ring `A`. -/
lemma qPochhammer_neg_pow_succ_left {A : Type*} [CommRing A] (q : A) (a m : ℕ) :
    QAnalogue.qPochhammer (-(q ^ a)) q (m + 1) =
      (1 + q ^ a) * QAnalogue.qPochhammer (-(q ^ (a + 1))) q m := by
  rw [QAnalogue.qPochhammer_succ_left, sub_neg_eq_add, neg_mul, ← pow_succ]

end RatFuncHelpers

section LaurentRatFuncBridge

/-- Canonical ring homomorphism $\mathbb{Z}[T; T^{-1}] \to \mathbb{Q}(X)$ sending $T \mapsto X$. -/
noncomputable def laurentToRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) ratFunc_X_ne_zero)

/-- Explicit characterization of `laurentToRatFunc` on `T k`. -/
@[simp] lemma laurentToRatFunc_T (k : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T k) = (RatFunc.X : RatFunc ℚ) ^ k := by
  unfold laurentToRatFunc
  simp

/-- `laurentToRatFunc` on `C a` is the integer cast `(a : RatFunc ℚ)`. -/
lemma laurentToRatFunc_C (a : ℤ) :
    laurentToRatFunc (LaurentPolynomial.C a) = (a : RatFunc ℚ) := by
  unfold laurentToRatFunc
  simp

/-- `laurentToRatFunc` on `p.toLaurent` equals
`algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ))`. -/
@[simp] lemma laurentToRatFunc_toLaurent (p : ℤ[X]) :
    laurentToRatFunc p.toLaurent =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    simp

/-- Evaluation ring homomorphism $\mathbb{Z}[T; T^{-1}] \to \mathbb{Z}$ sending $T \mapsto 1$. -/
noncomputable def evalOneLaurent : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

/-- `evalOneLaurent` sends every power `T k` to `1`. -/
@[simp] lemma evalOneLaurent_T (k : ℤ) : evalOneLaurent (LaurentPolynomial.T k) = 1 := by
  unfold evalOneLaurent
  simp

/-- `evalOneLaurent` sends `C a` to `a`. -/
lemma evalOneLaurent_C (a : ℤ) : evalOneLaurent (LaurentPolynomial.C a) = a := by
  unfold evalOneLaurent
  simp

/-- `evalOneLaurent` on `p.toLaurent` equals `p.eval 1`. -/
@[simp] lemma evalOneLaurent_toLaurent (p : ℤ[X]) : evalOneLaurent p.toLaurent = p.eval 1 := by
  unfold evalOneLaurent
  rw [LaurentPolynomial.eval₂_toLaurent]
  rfl

/-- Evaluating the $p^a$-th cyclotomic polynomial ($p$ prime, $a \ge 1$) at $T = 1$ gives $p$. -/
lemma evalOneLaurent_cyclotomic_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    evalOneLaurent (Polynomial.cyclotomic (p ^ a) ℤ).toLaurent = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [evalOneLaurent_toLaurent]
  cases a with
  | zero => omega
  | succ k =>
    exact Polynomial.eval_one_cyclotomic_prime_pow k

/-- If $\Phi_{p^a}(T)$ divides $f - g$ in $\mathbb{Z}[T; T^{-1}]$ for a prime $p$ and $a \ge 1$,
then $p \mid \mathrm{eval}_1(f) - \mathrm{eval}_1(g)$ in $\mathbb{Z}$. -/
lemma dvd_evalOneLaurent_sub_of_cyclotomic_dvd {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {f g : ℤ[T;T⁻¹]} (h : (Polynomial.cyclotomic (p ^ a) ℤ).toLaurent ∣ f - g) :
    (p : ℤ) ∣ evalOneLaurent f - evalOneLaurent g := by
  obtain ⟨q, hq⟩ := h
  refine ⟨evalOneLaurent q, ?_⟩
  have h1 := congrArg evalOneLaurent hq
  rw [map_sub, map_mul, evalOneLaurent_cyclotomic_prime_pow hp ha] at h1
  exact h1

/-- Every Laurent polynomial $f \in \mathbb{Z}[T; T^{-1}]$ becomes an ordinary polynomial after
multiplying by $T^M$ for some sufficiently large $M \in \mathbb{N}$. -/
lemma exists_toLaurent_mul_T (f : ℤ[T;T⁻¹]) :
    ∃ (M : ℕ) (p : ℤ[X]), LaurentPolynomial.T (M : ℤ) * f = p.toLaurent := by
  induction f using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · refine ⟨0, Polynomial.C a * Polynomial.X ^ m, ?_⟩
      simp [Polynomial.toLaurent_X_pow]
    · refine ⟨m, Polynomial.C a, ?_⟩
      rw [Polynomial.toLaurent_C, ← mul_assoc, mul_comm (LaurentPolynomial.T (m : ℤ)), mul_assoc,
        ← LaurentPolynomial.T_add]
      simp
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨M₁, p₁, hp₁⟩ := h₁
    obtain ⟨M₂, p₂, hp₂⟩ := h₂
    refine ⟨M₁ + M₂, Polynomial.X ^ M₂ * p₁ + Polynomial.X ^ M₁ * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow,
      ← hp₁, ← hp₂, mul_add]
    have hT1 : (LaurentPolynomial.T ((M₁ + M₂ : ℕ) : ℤ) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (M₂ : ℤ) * LaurentPolynomial.T (M₁ : ℤ) := by
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    have hT2 : (LaurentPolynomial.T ((M₁ + M₂ : ℕ) : ℤ) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (M₁ : ℤ) * LaurentPolynomial.T (M₂ : ℤ) := by
      rw [← LaurentPolynomial.T_add, Nat.cast_add]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    · rw [hT1]
    · rw [hT2]

end LaurentRatFuncBridge

section RationalFunctionCongruence

/-- Rational-function congruence modulo $\Phi_n(X)$ in `RatFunc ℚ`:
$f \equiv g \pmod{\Phi_n(X)}$ holds iff $(f - g).\mathrm{denom}$ is coprime to $\Phi_n(X)$ and
$\Phi_n(X) \mid (f - g).\mathrm{num}$ in $\mathbb{Q}[X]$. -/
def RatFuncModEq (n : ℕ) (f g : RatFunc ℚ) : Prop :=
  IsCoprime (f - g).denom (Polynomial.cyclotomic n ℚ) ∧
    Polynomial.cyclotomic n ℚ ∣ (f - g).num

/-- Unfolding characterization of `RatFuncModEq`. -/
@[simp] lemma ratFuncModEq_iff (n : ℕ) (f g : RatFunc ℚ) :
    RatFuncModEq n f g ↔
      IsCoprime (f - g).denom (Polynomial.cyclotomic n ℚ) ∧
        Polynomial.cyclotomic n ℚ ∣ (f - g).num :=
  Iff.rfl

/-- Characterization of `RatFuncModEq` via an arbitrary coprime-denominator representation
$f - g = P / Q$ in `ℚ[X]`. -/
theorem ratFuncModEq_iff_exists_div (n : ℕ) (f g : RatFunc ℚ) :
    RatFuncModEq n f g ↔
      ∃ P Q : ℚ[X], Q ≠ 0 ∧ IsCoprime Q (Polynomial.cyclotomic n ℚ) ∧
        Polynomial.cyclotomic n ℚ ∣ P ∧
        f - g = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q := by
  constructor
  · intro ⟨hcop, hdvd⟩
    refine ⟨(f - g).num, (f - g).denom, RatFunc.denom_ne_zero (f - g), hcop, hdvd,
      (RatFunc.num_div_denom (f - g)).symm⟩
  · rintro ⟨P, Q, hQ0, hcopQ, hdvdP, heq⟩
    have hden_dvd : (f - g).denom ∣ Q := (RatFunc.denom_dvd hQ0).mpr ⟨P, heq⟩
    have hcop_den : IsCoprime (f - g).denom (Polynomial.cyclotomic n ℚ) :=
      hcopQ.of_isCoprime_of_dvd_left hden_dvd
    have hcross : (f - g).num * Q = P * (f - g).denom := by
      have h1 : algebraMap ℚ[X] (RatFunc ℚ) (f - g).num /
            algebraMap ℚ[X] (RatFunc ℚ) (f - g).denom =
          algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q :=
        (RatFunc.num_div_denom (f - g)).trans heq
      have hQ_rf : algebraMap ℚ[X] (RatFunc ℚ) Q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hQ0
      have hD_rf : algebraMap ℚ[X] (RatFunc ℚ) (f - g).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
          (RatFunc.denom_ne_zero (f - g))
      have h2 : algebraMap ℚ[X] (RatFunc ℚ) ((f - g).num * Q) =
          algebraMap ℚ[X] (RatFunc ℚ) (P * (f - g).denom) := by
        rw [map_mul, map_mul]
        exact (div_eq_div_iff hD_rf hQ_rf).mp h1
      exact IsFractionRing.injective ℚ[X] (RatFunc ℚ) h2
    have hdvd_mul : Polynomial.cyclotomic n ℚ ∣ (f - g).num * Q := by
      rw [hcross]
      exact dvd_mul_of_dvd_left hdvdP _
    exact ⟨hcop_den, hcopQ.symm.dvd_of_dvd_mul_right hdvd_mul⟩

/-- Reflexivity of `RatFuncModEq`. -/
lemma ratFuncModEq_refl (n : ℕ) (f : RatFunc ℚ) : RatFuncModEq n f f := by
  rw [ratFuncModEq_iff_exists_div]
  refine ⟨0, 1, one_ne_zero, isCoprime_one_left, dvd_zero _, by simp⟩

/-- Symmetry of `RatFuncModEq`. -/
lemma ratFuncModEq_symm {n : ℕ} {f g : RatFunc ℚ} (h : RatFuncModEq n f g) :
    RatFuncModEq n g f := by
  rw [ratFuncModEq_iff_exists_div] at h ⊢
  obtain ⟨P, Q, hQ0, hcop, hdvd, heq⟩ := h
  refine ⟨-P, Q, hQ0, hcop, dvd_neg.mpr hdvd, ?_⟩
  rw [map_neg, neg_div, ← heq, neg_sub]

/-- Transitivity of `RatFuncModEq`. -/
lemma ratFuncModEq_trans {n : ℕ} {f g h : RatFunc ℚ}
    (h1 : RatFuncModEq n f g) (h2 : RatFuncModEq n g h) :
    RatFuncModEq n f h := by
  rw [ratFuncModEq_iff_exists_div] at h1 h2 ⊢
  obtain ⟨P₁, Q₁, hQ₁, hcop₁, hdvd₁, heq₁⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, hcop₂, hdvd₂, heq₂⟩ := h2
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, hcop₁.mul_left hcop₂,
    dvd_add (dvd_mul_of_dvd_left hdvd₁ _) (dvd_mul_of_dvd_left hdvd₂ _), ?_⟩
  have hQ₁' : algebraMap ℚ[X] (RatFunc ℚ) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hQ₁
  have hQ₂' : algebraMap ℚ[X] (RatFunc ℚ) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hQ₂
  calc
    f - h = (f - g) + (g - h) := by ring
    _ = algebraMap ℚ[X] (RatFunc ℚ) P₁ / algebraMap ℚ[X] (RatFunc ℚ) Q₁ +
          algebraMap ℚ[X] (RatFunc ℚ) P₂ / algebraMap ℚ[X] (RatFunc ℚ) Q₂ := by rw [heq₁, heq₂]
    _ = algebraMap ℚ[X] (RatFunc ℚ) (P₁ * Q₂ + P₂ * Q₁) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q₁ * Q₂) := by
          simp only [map_add, map_mul]
          field_simp [hQ₁', hQ₂']

/-- Addition compatibility of `RatFuncModEq`. -/
lemma ratFuncModEq_add {n : ℕ} {f₁ g₁ f₂ g₂ : RatFunc ℚ}
    (h1 : RatFuncModEq n f₁ g₁) (h2 : RatFuncModEq n f₂ g₂) :
    RatFuncModEq n (f₁ + f₂) (g₁ + g₂) := by
  rw [ratFuncModEq_iff_exists_div] at h1 h2 ⊢
  obtain ⟨P₁, Q₁, hQ₁, hcop₁, hdvd₁, heq₁⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, hcop₂, hdvd₂, heq₂⟩ := h2
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, hcop₁.mul_left hcop₂,
    dvd_add (dvd_mul_of_dvd_left hdvd₁ _) (dvd_mul_of_dvd_left hdvd₂ _), ?_⟩
  have hQ₁' : algebraMap ℚ[X] (RatFunc ℚ) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hQ₁
  have hQ₂' : algebraMap ℚ[X] (RatFunc ℚ) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hQ₂
  calc
    (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by ring
    _ = algebraMap ℚ[X] (RatFunc ℚ) P₁ / algebraMap ℚ[X] (RatFunc ℚ) Q₁ +
          algebraMap ℚ[X] (RatFunc ℚ) P₂ / algebraMap ℚ[X] (RatFunc ℚ) Q₂ := by rw [heq₁, heq₂]
    _ = algebraMap ℚ[X] (RatFunc ℚ) (P₁ * Q₂ + P₂ * Q₁) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q₁ * Q₂) := by
          simp only [map_add, map_mul]
          field_simp [hQ₁', hQ₂']

/-- Subtraction compatibility of `RatFuncModEq`. -/
lemma ratFuncModEq_sub {n : ℕ} {f₁ g₁ f₂ g₂ : RatFunc ℚ}
    (h1 : RatFuncModEq n f₁ g₁) (h2 : RatFuncModEq n f₂ g₂) :
    RatFuncModEq n (f₁ - f₂) (g₁ - g₂) := by
  have hneg : RatFuncModEq n (-f₂) (-g₂) := by
    rw [ratFuncModEq_iff_exists_div] at h2 ⊢
    obtain ⟨P, Q, hQ0, hcop, hdvd, heq⟩ := h2
    refine ⟨-P, Q, hQ0, hcop, dvd_neg.mpr hdvd, ?_⟩
    rw [map_neg, neg_div, ← heq]; ring
  simpa only [sub_eq_add_neg] using ratFuncModEq_add h1 hneg

/-- Left multiplication by a rational function whose denominator is coprime to $\Phi_n(X)$
preserves `RatFuncModEq`. -/
lemma ratFuncModEq_mul_left {n : ℕ} {c f g : RatFunc ℚ}
    (hc : IsCoprime c.denom (Polynomial.cyclotomic n ℚ))
    (h : RatFuncModEq n f g) : RatFuncModEq n (c * f) (c * g) := by
  rw [ratFuncModEq_iff_exists_div] at h ⊢
  obtain ⟨P, Q, hQ0, hcopQ, hdvdP, heq⟩ := h
  refine ⟨c.num * P, c.denom * Q, mul_ne_zero (RatFunc.denom_ne_zero c) hQ0,
    hc.mul_left hcopQ, dvd_mul_of_dvd_right hdvdP _, ?_⟩
  calc
    c * f - c * g = c * (f - g) := (mul_sub c f g).symm
    _ = (algebraMap ℚ[X] (RatFunc ℚ) c.num / algebraMap ℚ[X] (RatFunc ℚ) c.denom) *
          (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) := by
        rw [RatFunc.num_div_denom c, heq]
    _ = algebraMap ℚ[X] (RatFunc ℚ) (c.num * P) / algebraMap ℚ[X] (RatFunc ℚ) (c.denom * Q) := by
        rw [map_mul, map_mul, div_mul_div_comm]

/-- Finite-sum compatibility of `RatFuncModEq`. -/
lemma ratFuncModEq_sum {ι : Type*} {s : Finset ι} {n : ℕ} {f g : ι → RatFunc ℚ}
    (h : ∀ i ∈ s, RatFuncModEq n (f i) (g i)) :
    RatFuncModEq n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratFuncModEq_refl n 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ratFuncModEq_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For $n \ge 1$, `X` is coprime to $\Phi_n(X)$ in `ℚ[X]`. -/
lemma isCoprime_X_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsCoprime (Polynomial.X : ℚ[X]) (Polynomial.cyclotomic n ℚ) := by
  have h1 : (Polynomial.X : ℚ[X]) * (Polynomial.X ^ (n - 1)) - (Polynomial.X ^ n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn]; ring
  have hdvd : Polynomial.cyclotomic n ℚ ∣ (Polynomial.X : ℚ[X]) ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨Polynomial.X ^ (n - 1), -q, ?_⟩
  calc
    Polynomial.X ^ (n - 1) * Polynomial.X + (-q) * Polynomial.cyclotomic n ℚ
        = Polynomial.X * Polynomial.X ^ (n - 1) - (Polynomial.cyclotomic n ℚ * q) := by ring
    _ = Polynomial.X * Polynomial.X ^ (n - 1) - (Polynomial.X ^ n - 1) := by rw [← hq]
    _ = 1 := h1

/-- `RatFunc.X ^ k` (for any integer `k : ℤ`) has denominator coprime to $\Phi_n(X)$ for
$n \ge 1$. -/
lemma isCoprime_denom_X_zpow_cyclotomic {n : ℕ} (hn : 0 < n) (k : ℤ) :
    IsCoprime ((RatFunc.X : RatFunc ℚ) ^ k).denom (Polynomial.cyclotomic n ℚ) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.denom_algebraMap]
    exact isCoprime_one_left
  · rw [zpow_neg, zpow_natCast]
    have hX : ((RatFunc.X : RatFunc ℚ) ^ m)⁻¹ =
        algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m) := by
      simp [RatFunc.algebraMap_X]
    have hden : (((RatFunc.X : RatFunc ℚ) ^ m)⁻¹).denom ∣ (Polynomial.X : ℚ[X]) ^ m :=
      (RatFunc.denom_dvd (pow_ne_zero m Polynomial.X_ne_zero)).mpr ⟨1, hX⟩
    exact (isCoprime_X_cyclotomic hn).pow_left.of_isCoprime_of_dvd_left hden

/-- Right multiplication by a rational function whose denominator is coprime to $\Phi_n(X)$
preserves `RatFuncModEq`. -/
lemma ratFuncModEq_mul_right {n : ℕ} {c f g : RatFunc ℚ}
    (hc : IsCoprime c.denom (Polynomial.cyclotomic n ℚ))
    (h : RatFuncModEq n f g) : RatFuncModEq n (f * c) (g * c) := by
  rw [mul_comm f c, mul_comm g c]
  exact ratFuncModEq_mul_left hc h

/-- Two-sided multiplication compatibility for `RatFuncModEq`. -/
lemma ratFuncModEq_mul {n : ℕ} {f₁ g₁ f₂ g₂ : RatFunc ℚ}
    (hf₁ : IsCoprime f₁.denom (Polynomial.cyclotomic n ℚ))
    (hg₂ : IsCoprime g₂.denom (Polynomial.cyclotomic n ℚ))
    (h1 : RatFuncModEq n f₁ g₁) (h2 : RatFuncModEq n f₂ g₂) :
    RatFuncModEq n (f₁ * f₂) (g₁ * g₂) :=
  ratFuncModEq_trans (ratFuncModEq_mul_left hf₁ h2) (ratFuncModEq_mul_right hg₂ h1)

/-- Monic lifting bridge: if `f, g ∈ ℤ[T; T⁻¹]` satisfy `RatFuncModEq n` after embedding into
`RatFunc ℚ`, then $\Phi_n(T) \mid f - g$ in $\mathbb{Z}[T; T^{-1}]$. -/
theorem cyclotomic_toLaurent_dvd_of_ratFuncModEq {n : ℕ} {f g : ℤ[T;T⁻¹]}
    (h : RatFuncModEq n (laurentToRatFunc f) (laurentToRatFunc g)) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣ f - g := by
  obtain ⟨M, P, hP⟩ := exists_toLaurent_mul_T (f - g)
  have hcopX : IsCoprime ((RatFunc.X : RatFunc ℚ) ^ M).denom (Polynomial.cyclotomic n ℚ) := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.denom_algebraMap]
    exact isCoprime_one_left
  have hmul := ratFuncModEq_mul_left hcopX h
  have hsub : (RatFunc.X : RatFunc ℚ) ^ M * laurentToRatFunc f -
      (RatFunc.X : RatFunc ℚ) ^ M * laurentToRatFunc g =
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) := by
    rw [← mul_sub, ← map_sub, ← zpow_natCast, ← laurentToRatFunc_T, ← map_mul, hP,
      laurentToRatFunc_toLaurent]
  have hdvdQ : Polynomial.cyclotomic n ℚ ∣ P.map (Int.castRingHom ℚ) := by
    have hnum := hmul.2
    rw [hsub, RatFunc.num_algebraMap] at hnum
    exact hnum
  have hmonicZ : (Polynomial.cyclotomic n ℤ).Monic := Polynomial.cyclotomic.monic n ℤ
  have hmonicQ : (Polynomial.cyclotomic n ℚ).Monic := Polynomial.cyclotomic.monic n ℚ
  have hdvdZ : Polynomial.cyclotomic n ℤ ∣ P := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonicZ]
    have hmap0 : (P %ₘ Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℚ) = 0 := by
      rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hmonicZ, Polynomial.map_cyclotomic]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hmonicQ).mpr hdvdQ
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap0)
  obtain ⟨Q, hQ⟩ := hdvdZ
  refine ⟨LaurentPolynomial.T (-(M : ℤ)) * Q.toLaurent, ?_⟩
  have hL := congrArg Polynomial.toLaurent hQ
  rw [map_mul, ← hP] at hL
  calc
    f - g = LaurentPolynomial.T (-(M : ℤ)) * (LaurentPolynomial.T (M : ℤ) * (f - g)) := by
          rw [← mul_assoc, ← LaurentPolynomial.T_add]; simp
    _ = LaurentPolynomial.T (-(M : ℤ)) * ((Polynomial.cyclotomic n ℤ).toLaurent * Q.toLaurent) := by
          rw [hL]
    _ = (Polynomial.cyclotomic n ℤ).toLaurent * (LaurentPolynomial.T (-(M : ℤ)) * Q.toLaurent) := by
          ring

/-- Forward bridge: divisibility $\Phi_n(T) \mid f - g$ in $\mathbb{Z}[T; T^{-1}]$ implies
`RatFuncModEq n (laurentToRatFunc f) (laurentToRatFunc g)`. -/
theorem ratFuncModEq_of_cyclotomic_toLaurent_dvd {n : ℕ} (hn : 0 < n) {f g : ℤ[T;T⁻¹]}
    (h : (Polynomial.cyclotomic n ℤ).toLaurent ∣ f - g) :
    RatFuncModEq n (laurentToRatFunc f) (laurentToRatFunc g) := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨M, R, hR⟩ := exists_toLaurent_mul_T Q
  rw [ratFuncModEq_iff_exists_div]
  refine ⟨Polynomial.cyclotomic n ℚ * R.map (Int.castRingHom ℚ), (Polynomial.X : ℚ[X]) ^ M,
    pow_ne_zero M Polynomial.X_ne_zero, (isCoprime_X_cyclotomic hn).pow_left,
    dvd_mul_right _ _, ?_⟩
  have hXm : algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X : ℚ[X]) ^ M) =
      (RatFunc.X : RatFunc ℚ) ^ M := by
    rw [map_pow, RatFunc.algebraMap_X]
  have hXm_ne : (RatFunc.X : RatFunc ℚ) ^ M ≠ 0 := pow_ne_zero M ratFunc_X_ne_zero
  rw [hXm, eq_div_iff hXm_ne, ← map_sub, hQ, map_mul, map_mul, laurentToRatFunc_toLaurent,
    Polynomial.map_cyclotomic, mul_assoc, mul_comm (laurentToRatFunc Q), ← zpow_natCast,
    ← laurentToRatFunc_T, ← map_mul, hR, laurentToRatFunc_toLaurent]

/-- Forward polynomial bridge: $\Phi_n(X) \mid P - Q$ in $\mathbb{Z}[X]$ implies
`RatFuncModEq n` for their images in `RatFunc ℚ`. -/
lemma ratFuncModEq_of_poly_dvd {n : ℕ} {P Q : ℤ[X]}
    (h : Polynomial.cyclotomic n ℤ ∣ P - Q) :
    RatFuncModEq n
      (algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)))
      (algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ))) := by
  rw [ratFuncModEq_iff_exists_div]
  obtain ⟨g, hg⟩ := h
  refine ⟨(P - Q).map (Int.castRingHom ℚ), 1, one_ne_zero, isCoprime_one_left, ?_, ?_⟩
  · refine ⟨g.map (Int.castRingHom ℚ), ?_⟩
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hg
    simpa only [Polynomial.map_mul, Polynomial.map_cyclotomic] using hmap
  · simp [Polynomial.map_sub]

/-- For $n \ge 1$, $X^n \equiv 1 \pmod{\Phi_n(X)}$ in `RatFunc ℚ`. -/
lemma ratFuncModEq_X_pow_one {n : ℕ} (hn : 0 < n) :
    RatFuncModEq n ((RatFunc.X : RatFunc ℚ) ^ n) 1 := by
  rw [ratFuncModEq_iff_exists_div]
  refine ⟨Polynomial.X ^ n - 1, 1, one_ne_zero, isCoprime_one_left, ?_, by
    simp [RatFunc.algebraMap_X]⟩
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')

/-- For $n \ge 1$ and $k \in \mathbb{Z}$, $X^{k n} \equiv 1 \pmod{\Phi_n(X)}$ in `RatFunc ℚ`. -/
lemma ratFuncModEq_X_zpow_mul_one {n : ℕ} (hn : 0 < n) (k : ℤ) :
    RatFuncModEq n ((RatFunc.X : RatFunc ℚ) ^ (k * (n : ℤ))) 1 := by
  have h1 : (Polynomial.cyclotomic n ℤ).toLaurent ∣ LaurentPolynomial.T (n : ℤ) - 1 := by
    have hdvd_poly : Polynomial.cyclotomic n ℤ ∣ (Polynomial.X : ℤ[X]) ^ n - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
    obtain ⟨g, hg⟩ := hdvd_poly
    exact ⟨g.toLaurent, by
      simpa only [map_sub, map_one, map_mul, Polynomial.toLaurent_X_pow] using
        congrArg Polynomial.toLaurent hg⟩
  have hnat : ∀ m : ℕ, (Polynomial.cyclotomic n ℤ).toLaurent ∣
      LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) - 1 := by
    intro m
    have hpow : (LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) : ℤ[T;T⁻¹]) - 1 =
        (LaurentPolynomial.T (n : ℤ) : ℤ[T;T⁻¹]) ^ m - (1 : ℤ[T;T⁻¹]) ^ m := by
      rw [LaurentPolynomial.T_pow, one_pow, mul_comm]
    rw [hpow]
    exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ m)
  have hall : (Polynomial.cyclotomic n ℤ).toLaurent ∣
      LaurentPolynomial.T (k * (n : ℤ)) - 1 := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact hnat m
    · obtain ⟨g, hg⟩ := hnat m
      refine ⟨-LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) * g, ?_⟩
      calc
        (LaurentPolynomial.T (-(m : ℤ) * (n : ℤ)) : ℤ[T;T⁻¹]) - 1
            = -LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) *
                (LaurentPolynomial.T ((m : ℤ) * (n : ℤ)) - 1) := by
              rw [mul_sub, neg_mul, neg_mul, ← LaurentPolynomial.T_add, neg_mul]; simp; ring
        _ = (Polynomial.cyclotomic n ℤ).toLaurent *
              (-LaurentPolynomial.T (-((m : ℤ) * (n : ℤ))) * g) := by rw [hg]; ring
  simpa using ratFuncModEq_of_cyclotomic_toLaurent_dvd hn hall

/-- For $n \ge 1$, $1 + X^n$ is coprime to $\Phi_n(X)$ in `ℚ[X]` (since $1 + X^n \equiv 2$). -/
lemma isCoprime_one_add_X_pow_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsCoprime (1 + (Polynomial.X : ℚ[X]) ^ n) (Polynomial.cyclotomic n ℚ) := by
  have hdvd : Polynomial.cyclotomic n ℚ ∣ (Polynomial.X : ℚ[X]) ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨Polynomial.C (1 / 2 : ℚ), -(Polynomial.C (1 / 2 : ℚ) * q), ?_⟩
  have h2 : Polynomial.C (1 / 2 : ℚ) * ((1 + (Polynomial.X : ℚ[X]) ^ n) - (Polynomial.X ^ n - 1)) =
      1 := by
    have hsub : (1 + (Polynomial.X : ℚ[X]) ^ n) - (Polynomial.X ^ n - 1) =
        Polynomial.C (2 : ℚ) := by
      rw [map_ofNat]
      ring
    rw [hsub, ← map_mul]
    norm_num
  calc
    Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ n) +
        -(Polynomial.C (1 / 2 : ℚ) * q) * Polynomial.cyclotomic n ℚ
        = Polynomial.C (1 / 2 : ℚ) *
            ((1 + Polynomial.X ^ n) - (Polynomial.cyclotomic n ℚ * q)) := by
          ring
    _ = Polynomial.C (1 / 2 : ℚ) * ((1 + Polynomial.X ^ n) - (Polynomial.X ^ n - 1)) := by
          rw [← hq]
    _ = 1 := h2

/-- For $n \ge 1$, $(1 + X^n)^{-1} \equiv 2^{-1} \pmod{\Phi_n(X)}$ in `RatFunc ℚ`. -/
lemma ratFuncModEq_inv_one_add_X_pow {n : ℕ} (hn : 0 < n) :
    RatFuncModEq n ((1 + (RatFunc.X : RatFunc ℚ) ^ n)⁻¹) (2 : RatFunc ℚ)⁻¹ := by
  rw [ratFuncModEq_iff_exists_div]
  have hden_ne : (2 : ℚ[X]) * (1 + Polynomial.X ^ n) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    intro h
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff n) h
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_zero] at hc
    split_ifs at hc with h0
    · omega
    · simp at hc
  have hcop2 : IsCoprime (2 : ℚ[X]) (Polynomial.cyclotomic n ℚ) := by
    refine ⟨Polynomial.C (1 / 2 : ℚ), 0, ?_⟩
    rw [show (2 : ℚ[X]) = Polynomial.C (2 : ℚ) from (map_ofNat Polynomial.C 2).symm, ← map_mul]
    norm_num
  have hdvd : Polynomial.cyclotomic n ℚ ∣ (1 - (Polynomial.X : ℚ[X]) ^ n) := by
    have h1 : Polynomial.cyclotomic n ℚ ∣ (Polynomial.X : ℚ[X]) ^ n - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn.ne')
    simpa [neg_sub] using dvd_neg.mpr h1
  refine ⟨1 - Polynomial.X ^ n, 2 * (1 + Polynomial.X ^ n), hden_ne,
    hcop2.mul_left (isCoprime_one_add_X_pow_cyclotomic hn), hdvd, ?_⟩
  have h1 : (1 + (RatFunc.X : RatFunc ℚ) ^ n) ≠ 0 := one_add_X_pow_ne_zero hn
  simp only [map_sub, map_one, map_pow, map_mul, map_add, map_ofNat, RatFunc.algebraMap_X]
  field_simp [h1]
  ring

end RationalFunctionCongruence

section RationalCongruence

/-- Standard $p$-local rational congruence $x \equiv y \pmod{p}$ in `ℚ`:
$(x - y).\mathrm{den}$ is coprime to $p$ and $p \mid (x - y).\mathrm{num}$. -/
def RatModEq (p : ℕ) (x y : ℚ) : Prop :=
  Nat.Coprime (x - y).den p ∧ (p : ℤ) ∣ (x - y).num

/-- Unfolding characterization of `RatModEq`. -/
@[simp] lemma ratModEq_iff (p : ℕ) (x y : ℚ) :
    RatModEq p x y ↔ Nat.Coprime (x - y).den p ∧ (p : ℤ) ∣ (x - y).num :=
  Iff.rfl

/-- Characterization of `RatModEq` via any coprime-denominator fraction $x - y = a / b$. -/
theorem ratModEq_iff_exists_div (p : ℕ) (x y : ℚ) :
    RatModEq p x y ↔
      ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ Nat.Coprime b p ∧ (p : ℤ) ∣ a ∧
        x - y = (a : ℚ) / (b : ℚ) := by
  constructor
  · intro ⟨hcop, hdvd⟩
    refine ⟨(x - y).num, (x - y).den, (x - y).den_nz, hcop, hdvd, (Rat.num_div_den (x - y)).symm⟩
  · rintro ⟨a, b, hb0, hcopb, hdvda, heq⟩
    have hcross : (x - y).num * (b : ℤ) = a * ((x - y).den : ℤ) := by
      have h1 : ((x - y).num : ℚ) / ((x - y).den : ℚ) = (a : ℚ) / (b : ℚ) := by
        rw [Rat.num_div_den, heq]
      have hden0 : ((x - y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x - y).den_nz
      have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      have h2 : (((x - y).num * (b : ℤ) : ℤ) : ℚ) = ((a * ((x - y).den : ℤ) : ℤ) : ℚ) := by
        push_cast
        exact (div_eq_div_iff hden0 hb0').mp h1
      exact Int.cast_injective h2
    have hden_dvd : (x - y).den ∣ b := by
      have hcop_red : Nat.Coprime (x - y).num.natAbs (x - y).den := (x - y).reduced
      have hdvd_int : ((x - y).den : ℤ) ∣ (x - y).num * (b : ℤ) := by
        rw [hcross]; exact dvd_mul_left _ _
      have hdvd_nat : (x - y).den ∣ (x - y).num.natAbs * b := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_int
        simpa [Int.natAbs_mul] using this
      exact hcop_red.symm.dvd_of_dvd_mul_left hdvd_nat
    have hcop_den : Nat.Coprime (x - y).den p := Nat.Coprime.coprime_dvd_left hden_dvd hcopb
    have hdvd_mul : (p : ℤ) ∣ (x - y).num * (b : ℤ) := by
      rw [hcross]; exact dvd_mul_of_dvd_left hdvda _
    have hcop_int : IsCoprime (p : ℤ) (b : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcopb).symm
    exact ⟨hcop_den, hcop_int.dvd_of_dvd_mul_right hdvd_mul⟩

/-- Integer divisibility implies `RatModEq` on integer casts. -/
lemma ratModEq_of_int_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) :
    RatModEq p (a : ℚ) (b : ℚ) := by
  rw [ratModEq_iff_exists_div]
  refine ⟨a - b, 1, one_ne_zero, Nat.coprime_one_left p, h, by push_cast; ring⟩

/-- Dividing both sides of `RatModEq p` by a natural number coprime to $p$ preserves `RatModEq`. -/
lemma ratModEq_div_nat {p c : ℕ} (hc0 : c ≠ 0) (hcp : Nat.Coprime c p) {x y : ℚ}
    (h : RatModEq p ((c : ℚ) * x) ((c : ℚ) * y)) : RatModEq p x y := by
  rw [ratModEq_iff_exists_div] at h ⊢
  obtain ⟨a, b, hb0, hcopb, hdvda, heq⟩ := h
  refine ⟨a, c * b, mul_ne_zero hc0 hb0, hcp.mul_left hcopb, hdvda, ?_⟩
  have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have h1 : (c : ℚ) * (x - y) = (a : ℚ) / (b : ℚ) := by rw [mul_sub]; exact heq
  calc
    x - y = ((c : ℚ) * (x - y)) / (c : ℚ) := by field_simp [hc']
    _ = ((a : ℚ) / (b : ℚ)) / (c : ℚ) := by rw [h1]
    _ = (a : ℚ) / ((c * b : ℕ) : ℚ) := by
        rw [Nat.cast_mul, div_div, mul_comm (b : ℚ) (c : ℚ)]

/-- Reflexivity of `RatModEq`. -/
lemma ratModEq_refl (p : ℕ) (x : ℚ) : RatModEq p x x := by
  rw [ratModEq_iff_exists_div]
  exact ⟨0, 1, one_ne_zero, Nat.coprime_one_left p, dvd_zero _, by simp⟩

/-- Symmetry of `RatModEq`. -/
lemma ratModEq_symm {p : ℕ} {x y : ℚ} (h : RatModEq p x y) : RatModEq p y x := by
  rw [ratModEq_iff_exists_div] at h ⊢
  obtain ⟨a, b, hb0, hcop, hdvd, heq⟩ := h
  exact ⟨-a, b, hb0, hcop, dvd_neg.mpr hdvd, by rw [Int.cast_neg, neg_div, ← heq, neg_sub]⟩

/-- Transitivity of `RatModEq`. -/
lemma ratModEq_trans {p : ℕ} {x y z : ℚ} (h1 : RatModEq p x y) (h2 : RatModEq p y z) :
    RatModEq p x z := by
  rw [ratModEq_iff_exists_div] at h1 h2 ⊢
  obtain ⟨a₁, b₁, hb₁, hcop₁, hdvd₁, heq₁⟩ := h1
  obtain ⟨a₂, b₂, hb₂, hcop₂, hdvd₂, heq₂⟩ := h2
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂, hcop₁.mul_left hcop₂,
    dvd_add (dvd_mul_of_dvd_left hdvd₁ _) (dvd_mul_of_dvd_left hdvd₂ _), ?_⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  calc
    x - z = (x - y) + (y - z) := by ring
    _ = (a₁ : ℚ) / (b₁ : ℚ) + (a₂ : ℚ) / (b₂ : ℚ) := by rw [heq₁, heq₂]
    _ = ((a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ) : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
          push_cast; field_simp [hb₁', hb₂']

/-- Addition compatibility of `RatModEq`. -/
lemma ratModEq_add {p : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h1 : RatModEq p x₁ y₁) (h2 : RatModEq p x₂ y₂) :
    RatModEq p (x₁ + x₂) (y₁ + y₂) := by
  rw [ratModEq_iff_exists_div] at h1 h2 ⊢
  obtain ⟨a₁, b₁, hb₁, hcop₁, hdvd₁, heq₁⟩ := h1
  obtain ⟨a₂, b₂, hb₂, hcop₂, hdvd₂, heq₂⟩ := h2
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂, hcop₁.mul_left hcop₂,
    dvd_add (dvd_mul_of_dvd_left hdvd₁ _) (dvd_mul_of_dvd_left hdvd₂ _), ?_⟩
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  calc
    (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
    _ = (a₁ : ℚ) / (b₁ : ℚ) + (a₂ : ℚ) / (b₂ : ℚ) := by rw [heq₁, heq₂]
    _ = ((a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ) : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
          push_cast; field_simp [hb₁', hb₂']

/-- Subtraction compatibility of `RatModEq`. -/
lemma ratModEq_sub {p : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h1 : RatModEq p x₁ y₁) (h2 : RatModEq p x₂ y₂) :
    RatModEq p (x₁ - x₂) (y₁ - y₂) := by
  have hneg : RatModEq p (-x₂) (-y₂) := by
    rw [ratModEq_iff_exists_div] at h2 ⊢
    obtain ⟨a, b, hb0, hcop, hdvd, heq⟩ := h2
    exact ⟨-a, b, hb0, hcop, dvd_neg.mpr hdvd, by rw [Int.cast_neg, neg_div, ← heq]; ring⟩
  simpa only [sub_eq_add_neg] using ratModEq_add h1 hneg

end RationalCongruence

end Papers.arxiv_2110_10361
