module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramanujan Srihari,
"Non-Induced Representations of Finite Cyclic Groups", arXiv:2110.07987 (v1),
https://arxiv.org/abs/2110.07987. Original paper copyright (c) 2021 Ramanujan Srihari,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic Polynomial Preliminaries for Non-Induced Cyclic Representations

This module formalizes the cyclotomic polynomial preliminaries from Ramanujan Srihari,
*Non-Induced Representations of Finite Cyclic Groups* (`arXiv:2110.07987v1`), Sections 3–5,
establishing properties of the subgroup-induction polynomials $P_{n,d}(X) = \sum_{k=0}^{d-1}
X^{kn/d}$, Möbius inversion for cyclotomic polynomials over $\mathrm{Frac}(\mathbb{Z}[X])$,
prime-power composition and division identities, and the Euclidean ideal identity
$\langle X^{\gcd(a,b)} - 1 \rangle = \langle X^a - 1, X^b - 1 \rangle$ in $\mathbb{Z}[X]$.

## Main declarations

- **Subgroup-induction polynomials** (`Polynomial.cyclotomicSubpoly`):
  `Polynomial.cyclotomicSubpoly`, `Polynomial.cyclotomicSubpoly_def`,
  `Polynomial.cyclotomicSubpoly_zero_right`, `Polynomial.cyclotomicSubpoly_one_right`,
  `Polynomial.cyclotomicSubpoly_mul_X_pow_sub_one`, `Polynomial.monic_cyclotomicSubpoly`,
  `Polynomial.natDegree_cyclotomicSubpoly`, `Polynomial.cyclotomicSubpoly_comp_X_pow`,
  `Polynomial.cyclotomic_dvd_cyclotomicSubpoly`,
  `Polynomial.algebraMap_X_pow_div_sub_one_ne_zero`,
  `Polynomial.algebraMap_cyclotomicSubpoly_eq_div`.
- **Möbius inversion**: `Polynomial.algebraMap_X_pow_sub_one_ne_zero`,
  `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_moebius`.
- **Prime-power composition and quotients**:
  `Polynomial.cyclotomic_mul_prime_pow_eq_comp_of_pos`,
  `Polynomial.cyclotomic_mul_prime_pow_eq_comp`, `Polynomial.algebraMap_cyclotomic_ne_zero`,
  `Polynomial.cyclotomic_mul_prime_mul_eq_comp`, `Polynomial.cyclotomic_mul_prime_eq_div`,
  `Polynomial.monic_cyclotomic_comp_X_pow`,
  `Polynomial.cyclotomic_comp_padicValNat_sub_one_ne_zero`,
  `Polynomial.algebraMap_cyclotomic_comp_padicValNat_sub_one_ne_zero`,
  `Polynomial.cyclotomic_mul_comp_padicValNat_sub_one`,
  `Polynomial.cyclotomic_eq_div_padicValNat`.
- **Integrality of prime-quotient ratios**:
  `Polynomial.algebraMap_X_pow_div_mul_cyclotomic_ne_zero`,
  `Polynomial.X_pow_sub_one_mul_cyclotomic_dvd`,
  `Polynomial.X_pow_div_prime_mul_cyclotomic_mem_range`.
- **Euclidean ideal identity**: `Polynomial.span_X_pow_gcd_sub_one`.

## Source correspondence

Covers `arXiv:2110.07987v1`, Sections 3–4 (and the divisibility step of Section 5):
- Section 3 (`P_{n,d}`): `Polynomial.cyclotomicSubpoly`, `Polynomial.cyclotomicSubpoly_def`,
  `Polynomial.cyclotomicSubpoly_zero_right`, `Polynomial.cyclotomicSubpoly_one_right`,
  `Polynomial.cyclotomicSubpoly_mul_X_pow_sub_one`, `Polynomial.monic_cyclotomicSubpoly`,
  `Polynomial.natDegree_cyclotomicSubpoly`, `Polynomial.cyclotomicSubpoly_comp_X_pow`,
  `Polynomial.algebraMap_X_pow_div_sub_one_ne_zero`,
  `Polynomial.algebraMap_cyclotomicSubpoly_eq_div`.
- Section 4, Eq. (5) (Möbius formula, lines 240–242): `Polynomial.algebraMap_X_pow_sub_one_ne_zero`,
  `Polynomial.cyclotomic_eq_prod_X_pow_sub_one_moebius`.
- Section 4, Lemma 4.1: `Polynomial.cyclotomic_mul_prime_pow_eq_comp`,
  `Polynomial.cyclotomic_mul_prime_pow_eq_comp_of_pos`, `Polynomial.algebraMap_cyclotomic_ne_zero`,
  `Polynomial.cyclotomic_mul_prime_mul_eq_comp`, `Polynomial.cyclotomic_mul_prime_eq_div`.
- Section 4, Proposition 4.1: `Polynomial.monic_cyclotomic_comp_X_pow`,
  `Polynomial.cyclotomic_comp_padicValNat_sub_one_ne_zero`,
  `Polynomial.algebraMap_cyclotomic_comp_padicValNat_sub_one_ne_zero`,
  `Polynomial.cyclotomic_mul_comp_padicValNat_sub_one`,
  `Polynomial.cyclotomic_eq_div_padicValNat`.
- Section 4, Proposition 4.2:
  `Polynomial.algebraMap_X_pow_div_mul_cyclotomic_ne_zero`,
  `Polynomial.X_pow_sub_one_mul_cyclotomic_dvd`,
  `Polynomial.X_pow_div_prime_mul_cyclotomic_mem_range`.
- Section 4, Lemma 4.2: `Polynomial.span_X_pow_gcd_sub_one`.
- Section 5 (opening inclusion $\Phi_n \mid P_{n,d}$):
  `Polynomial.cyclotomic_dvd_cyclotomicSubpoly`.

## Formalization notes

- Propositions 4.1 and 4.2 implicitly assume that $p$ is prime
  when referring to $\mathrm{ord}_p(n)$ and applying Lemma 4.1; the formalization makes
  `hp : p.Prime` explicit in these statements.
- Part 1 of Lemma 4.1 states $\gcd(r, p) = 1$, although the identity holds without
  coprimality (recorded alongside as `Polynomial.cyclotomic_mul_prime_pow_eq_comp_of_pos`).
- Rational expressions in Lemma 4.1, Proposition 4.1, and Proposition 4.2 are formalized both in
  $\mathrm{Frac}(\mathbb{Z}[X])$ with explicit denominator nonvanishing and directly in
  $\mathbb{Z}[X]$ via products and divisibility.
-/

@[expose] public section

namespace Papers.arxiv_2110_07987

namespace Polynomial

open _root_.Polynomial

section Subpoly

/-- The subgroup-induction polynomial $P_{n,d}(X) = \sum_{k=0}^{d-1} X^{k(n/d)}$ in $\mathbb{Z}[X]$.
For $d \mid n$ with $0 < d, n$, this equals $(X^n - 1) / (X^{n/d} - 1)$ and corresponds to the
character of the permutation representation $\mathrm{Ind}_H^G(\mathbbm{1}_H)$ for the subgroup $H$
of index $d$. -/
noncomputable def cyclotomicSubpoly (n d : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range d, X ^ (k * (n / d))

/-- Definitional unfolding of `Polynomial.cyclotomicSubpoly`. -/
theorem cyclotomicSubpoly_def (n d : ℕ) :
    cyclotomicSubpoly n d = ∑ k ∈ Finset.range d, X ^ (k * (n / d)) := rfl

/-- At $d = 0$, `Polynomial.cyclotomicSubpoly n 0` is `0`. -/
@[simp, grind =]
theorem cyclotomicSubpoly_zero_right (n : ℕ) : cyclotomicSubpoly n 0 = 0 := by
  simp [cyclotomicSubpoly_def]

/-- At $d = 1$, `Polynomial.cyclotomicSubpoly n 1` is `1`. -/
@[simp, grind =]
theorem cyclotomicSubpoly_one_right (n : ℕ) : cyclotomicSubpoly n 1 = 1 := by
  simp [cyclotomicSubpoly_def]

/-- Clearing the denominator of $P_{n,d}(X)$ when $d \mid n$:
$P_{n,d}(X) (X^{n/d} - 1) = X^n - 1$. -/
theorem cyclotomicSubpoly_mul_X_pow_sub_one {n d : ℕ} (hd : d ∣ n) :
    cyclotomicSubpoly n d * (X ^ (n / d) - 1) = X ^ n - 1 := by
  rw [cyclotomicSubpoly_def]
  have hsum : (∑ k ∈ Finset.range d, (X : Polynomial ℤ) ^ (k * (n / d))) =
      ∑ k ∈ Finset.range d, ((X : Polynomial ℤ) ^ (n / d)) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [hsum, geom_sum_mul, ← pow_mul, Nat.div_mul_cancel hd]

/-- For $0 < n$, $0 < d$, and $d \mid n$, `Polynomial.cyclotomicSubpoly n d` is monic. -/
theorem monic_cyclotomicSubpoly {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (cyclotomicSubpoly n d).Monic := by
  have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) hd).ne'
  have hq : (X ^ (n / d) - 1 : Polynomial ℤ).Monic := monic_X_pow_sub_one hnd
  have hpq : (cyclotomicSubpoly n d * (X ^ (n / d) - 1)).Monic := by
    rw [cyclotomicSubpoly_mul_X_pow_sub_one hdn]
    exact monic_X_pow_sub_one hn.ne'
  exact hq.of_mul_monic_right hpq

/-- For $0 < n$, $0 < d$, and $d \mid n$, the degree of `Polynomial.cyclotomicSubpoly n d` is
$(d - 1)(n / d)$. -/
theorem natDegree_cyclotomicSubpoly {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (cyclotomicSubpoly n d).natDegree = (d - 1) * (n / d) := by
  have hP0 : cyclotomicSubpoly n d ≠ 0 := (monic_cyclotomicSubpoly hn hd hdn).ne_zero
  have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) hd).ne'
  have hq0 : (X ^ (n / d) - 1 : Polynomial ℤ) ≠ 0 := (monic_X_pow_sub_one hnd).ne_zero
  have hmul := congrArg natDegree (cyclotomicSubpoly_mul_X_pow_sub_one hdn)
  rw [natDegree_mul hP0 hq0, ← C_1, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C] at hmul
  have hn_eq : n = (d - 1) * (n / d) + n / d := by
    calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      _ = (d - 1 + 1) * (n / d) := by rw [Nat.sub_add_cancel hd]
      _ = (d - 1) * (n / d) + n / d := by rw [add_mul, one_mul]
  omega

/-- Composing $P_{m,p}$ with $X^k$ yields $P_{mk, p}$ whenever $p \mid m$. -/
theorem cyclotomicSubpoly_comp_X_pow {m p k : ℕ} (hpm : p ∣ m) :
    (cyclotomicSubpoly m p).comp (X ^ k) = cyclotomicSubpoly (m * k) p := by
  rw [cyclotomicSubpoly_def, cyclotomicSubpoly_def, sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiv : m / p * k = m * k / p := by
    rw [mul_comm (m / p) k, ← Nat.mul_div_assoc k hpm, mul_comm k m]
  rw [X_pow_comp, ← pow_mul, mul_comm k (i * (m / p)), mul_assoc, hdiv]

/-- For $0 < n$, $1 < d$, and $d \mid n$, the $n$-th cyclotomic polynomial divides
`Polynomial.cyclotomicSubpoly n d` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_cyclotomicSubpoly {n d : ℕ} (hn : 0 < n) (hd : 1 < d) (hdn : d ∣ n) :
    cyclotomic n ℤ ∣ cyclotomicSubpoly n d := by
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (lt_trans zero_lt_one hd)
  have hmem : n / d ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdn, Nat.div_lt_self hn hd⟩
  have hdvd : (X ^ (n / d) - 1) * cyclotomic n ℤ ∣ X ^ n - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  rw [← cyclotomicSubpoly_mul_X_pow_sub_one hdn, mul_comm (cyclotomicSubpoly n d)] at hdvd
  have hne : (X ^ (n / d) - 1 : Polynomial ℤ) ≠ 0 := (monic_X_pow_sub_one hnd_pos.ne').ne_zero
  exact (mul_dvd_mul_iff_left hne).mp hdvd

/-- For $0 < n$, $0 < d$, and $d \mid n$, the image of $X^{n/d} - 1$ in
$\mathrm{Frac}(\mathbb{Z}[X])$ is nonzero. -/
theorem algebraMap_X_pow_div_sub_one_ne_zero {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / d) - 1) ≠ 0 := by
  have hnd : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) hd).ne'
  exact (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial ℤ))).not.mpr
    (monic_X_pow_sub_one hnd).ne_zero

/-- For $0 < n$, $0 < d$, and $d \mid n$, `Polynomial.cyclotomicSubpoly n d` equals
$(X^n - 1) / (X^{n/d} - 1)$ in $\mathrm{Frac}(\mathbb{Z}[X])$. -/
theorem algebraMap_cyclotomicSubpoly_eq_div {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomicSubpoly n d) =
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ n - 1) /
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / d) - 1) := by
  rw [eq_div_iff (algebraMap_X_pow_div_sub_one_ne_zero hn hd hdn), ← map_mul,
    cyclotomicSubpoly_mul_X_pow_sub_one hdn]

end Subpoly

section MoebiusInversion

/-- For $0 < d$, the image of $X^d - 1$ in $\mathrm{Frac}(\mathbb{Z}[X])$ is nonzero. -/
theorem algebraMap_X_pow_sub_one_ne_zero {d : ℕ} (hd : 0 < d) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ d - 1) ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial ℤ))).not.mpr
    (monic_X_pow_sub_one hd.ne').ne_zero

/-- For every $n \in \mathbb{N}$, the image of $\Phi_n(X)$ in $\mathrm{Frac}(\mathbb{Z}[X])$ is
nonzero. -/
theorem algebraMap_cyclotomic_ne_zero (n : ℕ) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic n ℤ) ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial ℤ))).not.mpr
    (cyclotomic_ne_zero n ℤ)

/-- Möbius inversion formula for cyclotomic polynomials in $\mathrm{Frac}(\mathbb{Z}[X])$:
$\Phi_n(X) = \prod_{d \mid n} (X^d - 1)^{\mu(n/d)}$ for $n > 0$. -/
theorem cyclotomic_eq_prod_X_pow_sub_one_moebius {n : ℕ} (hn : 0 < n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic n ℤ) =
      ∏ d ∈ n.divisors,
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ d - 1)) ^
          (ArithmeticFunction.moebius (n / d) : ℤ) := by
  have hprod :
      ∀ m : ℕ, 0 < m →
        (∏ d ∈ m.divisors,
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic d ℤ)) =
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ m - 1) := by
    intro m hm
    rw [← map_prod, prod_cyclotomic_eq_X_pow_sub_one hm ℤ]
  have hinv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (fun d _ ↦ algebraMap_cyclotomic_ne_zero d)
    (fun d hd ↦ algebraMap_X_pow_sub_one_ne_zero hd)).mp hprod n hn
  rw [← hinv, Nat.prod_divisorsAntidiagonal' (fun a b ↦
    (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ b - 1)) ^
      (ArithmeticFunction.moebius a : ℤ))]

end MoebiusInversion

section PrimePowers

private noncomputable def expandFrac (k : ℕ) (hk : 0 < k) :
    FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℤ) :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))).comp (expand ℤ k).toRingHom)
    ((IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))).comp
      (expand_injective hk))

private lemma expandFrac_algebraMap {k : ℕ} (hk : 0 < k) (P : Polynomial ℤ) :
    expandFrac k hk (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) P) =
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (P.comp (X ^ k)) := by
  simp [expandFrac, expand_eq_comp_X_pow]

private lemma prod_divisors_mul_of_coprime {M : Type*} [CommMonoid M] {a b : ℕ}
    (hab : a.Coprime b) (f : ℕ → M) :
    ∏ d ∈ (a * b).divisors, f d = ∏ x ∈ a.divisors, ∏ y ∈ b.divisors, f (x * y) := by
  rw [← Finset.prod_product']
  symm
  refine Finset.prod_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero hxy.1.2 hxy.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    exact hab.mul_injOn_divisors (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) h
  · intro d hd
    have hmem : d ∈ (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
      rw [← Finset.mul_def, ← Nat.divisors_mul]
      exact hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨(x, y), hxy, rfl⟩

/-- Prime-power composition identity without coprimality: for any prime $p$, $r \in \mathbb{N}$,
and $m \ge 1$, $\Phi_{rp^m}(X) = \Phi_{rp}(X^{p^{m-1}})$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_prime_pow_eq_comp_of_pos {p r m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    cyclotomic (r * p ^ m) ℤ = (cyclotomic (r * p) ℤ).comp (X ^ p ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv : p ∣ r * p ^ (k + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero k)) r
    rw [pow_succ (p : ℕ) (k + 1), ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hp hdiv ℤ,
      ih (Nat.le_add_right 1 k), ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow, expand_expand,
      mul_comm p (p ^ k), ← pow_succ]

/-- For a prime $p$, positive $r$ with $\gcd(r, p) = 1$, and $m \ge 1$,
$\Phi_{rp^m}(X) = \Phi_{rp}(X^{p^{m-1}})$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_prime_pow_eq_comp {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hcop : Nat.Coprime r p) {m : ℕ} (hm : 1 ≤ m) :
    cyclotomic (r * p ^ m) ℤ = (cyclotomic (r * p) ℤ).comp (X ^ p ^ (m - 1)) := by
  let ι := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  have ha : 0 < p ^ (m - 1) := pow_pos hp.pos _
  apply IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  change ι (cyclotomic (r * p ^ m) ℤ) = ι ((cyclotomic (r * p) ℤ).comp (X ^ p ^ (m - 1)))
  rw [← expandFrac_algebraMap ha,
    cyclotomic_eq_prod_X_pow_sub_one_moebius (mul_pos hr (pow_pos hp.pos m)),
    cyclotomic_eq_prod_X_pow_sub_one_moebius (mul_pos hr hp.pos),
    map_prod, prod_divisors_mul_of_coprime (hcop.pow_right m),
    prod_divisors_mul_of_coprime hcop]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hx_dvd : x ∣ r := (Nat.mem_divisors.mp hx).1
  have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
  rw [Nat.divisors_prime_pow hp m, Finset.prod_map, hp.divisors,
    Finset.prod_pair hp.ne_one.symm]
  simp only [Function.Embedding.coeFn_mk]
  have hsplit : Finset.range (m + 1) =
      Finset.range (m - 1) ∪ {m - 1, m} := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.range (m - 1)) ({m - 1, m} : Finset ℕ) := by
    simp only [Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range]
    rintro j (rfl | rfl) <;> omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_pair (by omega : m - 1 ≠ m)]
  have hzero : ∏ j ∈ Finset.range (m - 1),
      (ι (X ^ (x * p ^ j) - 1)) ^ (ArithmeticFunction.moebius (r * p ^ m / (x * p ^ j)) : ℤ) =
      1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hdiv_eq : r * p ^ m / (x * p ^ j) = (r / x) * p ^ (m - j) := by
      have hm_eq : m = (m - j) + j := (Nat.sub_add_cancel (by omega)).symm
      calc r * p ^ m / (x * p ^ j)
          = (r / x * x) * (p ^ (m - j) * p ^ j) / (x * p ^ j) := by
            rw [Nat.div_mul_cancel hx_dvd, ← pow_add, ← hm_eq]
        _ = (r / x * p ^ (m - j)) * (x * p ^ j) / (x * p ^ j) := by ring_nf
        _ = r / x * p ^ (m - j) := Nat.mul_div_cancel _ (mul_pos hx_pos (pow_pos hp.pos j))
    have hnsq : ¬Squarefree (r * p ^ m / (x * p ^ j)) := by
      rw [hdiv_eq]
      intro hsq
      have hp2 : p ^ 2 ∣ p ^ (m - j) := Nat.pow_dvd_pow p (by omega)
      have hsq_p : Squarefree (p * p) := by
        have hdvd : p * p ∣ r / x * p ^ (m - j) := by
          rw [← sq]
          exact dvd_mul_of_dvd_right hp2 (r / x)
        exact hsq.squarefree_of_dvd hdvd
      exact hp.not_isUnit (hsq_p p dvd_rfl)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zpow_zero]
  have h1 : r * p ^ m / (x * p ^ (m - 1)) = r * p / (x * 1) := by
    have hm1 : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [hm1, ← mul_assoc, Nat.mul_div_mul_right _ _ (pow_pos hp.pos (m - 1)), mul_one]
  have h2 : r * p ^ m / (x * p ^ m) = r * p / (x * p) := by
    rw [Nat.mul_div_mul_right _ _ (pow_pos hp.pos m), Nat.mul_div_mul_right _ _ hp.pos]
  have hcomp1 : expandFrac (p ^ (m - 1)) ha (ι (X ^ (x * 1) - 1)) =
      ι (X ^ (x * p ^ (m - 1)) - 1) := by
    rw [expandFrac_algebraMap, sub_comp, one_comp, X_pow_comp, ← pow_mul, mul_one,
      mul_comm (p ^ (m - 1)) x]
  have hcomp2 : expandFrac (p ^ (m - 1)) ha (ι (X ^ (x * p) - 1)) =
      ι (X ^ (x * p ^ m) - 1) := by
    have hm1 : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [expandFrac_algebraMap, sub_comp, one_comp, X_pow_comp, ← pow_mul,
      show p ^ (m - 1) * (x * p) = x * (p * p ^ (m - 1)) by ring, ← hm1]
  rw [hzero, one_mul, h1, h2, map_zpow₀, map_zpow₀, hcomp1, hcomp2]

/-- Fraction-field identity for a prime $p$ and positive $r$ with $\gcd(r, p) = 1$:
$\Phi_{rp}(X) = \Phi_r(X^p) / \Phi_r(X)$ in $\mathrm{Frac}(\mathbb{Z}[X])$. -/
theorem cyclotomic_mul_prime_eq_div {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hcop : Nat.Coprime r p) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic (r * p) ℤ) =
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) ((cyclotomic r ℤ).comp (X ^ p)) /
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic r ℤ) := by
  let ι := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  change ι (cyclotomic (r * p) ℤ) = ι ((cyclotomic r ℤ).comp (X ^ p)) / ι (cyclotomic r ℤ)
  rw [← expandFrac_algebraMap hp.pos,
    cyclotomic_eq_prod_X_pow_sub_one_moebius (mul_pos hr hp.pos),
    cyclotomic_eq_prod_X_pow_sub_one_moebius hr,
    prod_divisors_mul_of_coprime hcop, map_prod]
  have hpair : ∀ x ∈ r.divisors,
      (∏ y ∈ p.divisors,
        (ι (X ^ (x * y) - 1)) ^ (ArithmeticFunction.moebius (r * p / (x * y)) : ℤ)) =
      ((ι (X ^ x - 1)) ^ (ArithmeticFunction.moebius (r / x) : ℤ))⁻¹ *
        expandFrac p hp.pos
          ((ι (X ^ x - 1)) ^ (ArithmeticFunction.moebius (r / x) : ℤ)) := by
    intro x hx
    have hx_dvd : x ∣ r := (Nat.mem_divisors.mp hx).1
    have hdiv1 : r * p / x = (r / x) * p := by
      rw [mul_comm r p, Nat.mul_div_assoc p hx_dvd, mul_comm p (r / x)]
    have hdivp : r * p / (x * p) = r / x := by
      rw [Nat.mul_div_mul_right _ _ hp.pos]
    have hcop_rx : (r / x).Coprime p := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hx_dvd)
    have hmu1 : ArithmeticFunction.moebius (r * p / x) =
        -ArithmeticFunction.moebius (r / x) := by
      rw [hdiv1, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rx,
        ArithmeticFunction.moebius_apply_prime hp, mul_neg_one]
    have hcomp : expandFrac p hp.pos (ι (X ^ x - 1)) = ι (X ^ (x * p) - 1) := by
      rw [expandFrac_algebraMap, sub_comp, one_comp, X_pow_comp, ← pow_mul, mul_comm p x]
    rw [hp.divisors, Finset.prod_pair hp.ne_one.symm, mul_one, hdivp, hmu1, zpow_neg, map_zpow₀,
      hcomp]
  rw [Finset.prod_congr rfl hpair, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    ← map_prod, div_eq_inv_mul]

/-- Product identity for a prime $p$ and positive $r$ with $\gcd(r, p) = 1$:
$\Phi_{rp}(X) \Phi_r(X) = \Phi_r(X^p)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_prime_mul_eq_comp {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hcop : Nat.Coprime r p) :
    cyclotomic (r * p) ℤ * cyclotomic r ℤ = (cyclotomic r ℤ).comp (X ^ p) := by
  apply IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  rw [map_mul, cyclotomic_mul_prime_eq_div hp hr hcop,
    div_mul_cancel₀ _ (algebraMap_cyclotomic_ne_zero r)]

/-- For $0 < k$, `(cyclotomic m ℤ).comp (X ^ k)` is monic. -/
theorem monic_cyclotomic_comp_X_pow {m k : ℕ} (hk : 0 < k) :
    ((cyclotomic m ℤ).comp (X ^ k)).Monic := by
  rw [← expand_eq_comp_X_pow]
  exact (cyclotomic.monic m ℤ).expand hk

/-- For any prime $p$ and $n \in \mathbb{N}$,
$\Phi_{n / p^{\mathrm{ord}_p(n)}}(X^{p^{\mathrm{ord}_p(n) - 1}}) \neq 0$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_comp_padicValNat_sub_one_ne_zero {p n : ℕ} (hp : p.Prime) :
    (cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1)) ≠ 0 :=
  (monic_cyclotomic_comp_X_pow (pow_pos hp.pos _)).ne_zero

/-- For any prime $p$ and $n \in \mathbb{N}$, the image of
$\Phi_{n / p^{\mathrm{ord}_p(n)}}(X^{p^{\mathrm{ord}_p(n) - 1}})$ in
$\mathrm{Frac}(\mathbb{Z}[X])$ is nonzero. -/
theorem algebraMap_cyclotomic_comp_padicValNat_sub_one_ne_zero {p n : ℕ} (hp : p.Prime) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
      ((cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1))) ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial ℤ))).not.mpr
    (cyclotomic_comp_padicValNat_sub_one_ne_zero hp)

private lemma padicValNat_split {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    let a := padicValNat p n
    let r := n / p ^ a
    1 ≤ a ∧ 0 < r ∧ Nat.Coprime r p ∧ r * p ^ a = n := by
  have : Fact p.Prime := ⟨hp⟩
  set a := padicValNat p n
  set r := n / p ^ a
  have hmul : n.divMaxPow p * p ^ a = n := Nat.divMaxPow_mul_pow_padicValNat p n
  have hr_eq : r = n.divMaxPow p := by
    dsimp only [r]
    conv_lhs => rw [← hmul]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos a)
  have ha : 1 ≤ a := by
    rw [show a = multiplicity p n from Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hn.ne' hpn
  have hmul' : r * p ^ a = n := by rw [hr_eq, hmul]
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hmul', h0, zero_mul])
  have hndvd : ¬p ∣ r := hr_eq ▸ Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
  have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  exact ⟨ha, hr_pos, hcop, hmul'⟩

/-- Product form of the $p$-adic cyclotomic reduction: for a prime $p$ dividing $n > 0$ with
$a = \mathrm{ord}_p(n)$, $\Phi_n(X) \cdot \Phi_{n/p^a}(X^{p^{a-1}}) = \Phi_{n/p^a}(X^{p^a})$
in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_comp_padicValNat_sub_one {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : p ∣ n) :
    cyclotomic n ℤ *
        (cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1)) =
      (cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ padicValNat p n) := by
  obtain ⟨ha, hr_pos, hcop, hmul⟩ := padicValNat_split hp hn hpn
  set a := padicValNat p n
  set r := n / p ^ a
  calc cyclotomic n ℤ * (cyclotomic r ℤ).comp (X ^ p ^ (a - 1))
      = cyclotomic (r * p ^ a) ℤ * (cyclotomic r ℤ).comp (X ^ p ^ (a - 1)) := by rw [hmul]
    _ = (cyclotomic (r * p) ℤ).comp (X ^ p ^ (a - 1)) *
          (cyclotomic r ℤ).comp (X ^ p ^ (a - 1)) := by
        rw [cyclotomic_mul_prime_pow_eq_comp hp hr_pos hcop ha]
    _ = expand ℤ (p ^ (a - 1)) (cyclotomic (r * p) ℤ * cyclotomic r ℤ) := by
        simp only [← expand_eq_comp_X_pow, map_mul]
    _ = expand ℤ (p ^ (a - 1)) (expand ℤ p (cyclotomic r ℤ)) := by
        rw [cyclotomic_mul_prime_mul_eq_comp hp hr_pos hcop, ← expand_eq_comp_X_pow]
    _ = (cyclotomic r ℤ).comp (X ^ p ^ a) := by
        rw [expand_expand, ← pow_succ, Nat.sub_add_cancel ha, expand_eq_comp_X_pow]

/-- Fraction-field form of the $p$-adic cyclotomic reduction: for a prime $p$ dividing $n > 0$
with $a = \mathrm{ord}_p(n)$, $\Phi_n(X) = \Phi_{n/p^a}(X^{p^a}) / \Phi_{n/p^a}(X^{p^{a-1}})$
in $\mathrm{Frac}(\mathbb{Z}[X])$. -/
theorem cyclotomic_eq_div_padicValNat {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (cyclotomic n ℤ) =
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
          ((cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ padicValNat p n)) /
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
          ((cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1))) := by
  rw [eq_div_iff (algebraMap_cyclotomic_comp_padicValNat_sub_one_ne_zero hp), ← map_mul,
    cyclotomic_mul_comp_padicValNat_sub_one hp hn hpn]

end PrimePowers

section PrimeQuotientIntegrality

/-- Nonvanishing in $\mathrm{Frac}(\mathbb{Z}[X])$ of the denominator
$(X^{n/(pq)} - 1) \cdot \Phi_{n/p^a}(X^{p^{a-1}})$ for distinct primes $p, q \mid n$ with $n > 0$
and $a = \mathrm{ord}_p(n)$. -/
theorem algebraMap_X_pow_div_mul_cyclotomic_ne_zero {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hn : 0 < n) (hpn : p ∣ n) (hqn : q ∣ n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / (p * q)) - 1) *
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
        ((cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1))) ≠ 0 := by
  have hpq_dvd : p * q ∣ n :=
    ((Nat.coprime_primes hp hq).mpr hqp.symm).mul_dvd_of_dvd_of_dvd hpn hqn
  have hdiv_pos : 0 < n / (p * q) := Nat.div_pos (Nat.le_of_dvd hn hpq_dvd) (mul_pos hp.pos hq.pos)
  exact mul_ne_zero (algebraMap_X_pow_sub_one_ne_zero hdiv_pos)
    (algebraMap_cyclotomic_comp_padicValNat_sub_one_ne_zero hp)

/-- Divisibility in $\mathbb{Z}[X]$: for distinct primes $p, q \mid n$ with $n > 0$ and
$a = \mathrm{ord}_p(n)$, $(X^{n/(pq)} - 1) \cdot \Phi_{n/p^a}(X^{p^{a-1}})$ divides
$X^{n/p} - 1$. -/
theorem X_pow_sub_one_mul_cyclotomic_dvd {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (hn : 0 < n) (hpn : p ∣ n) (hqn : q ∣ n) :
    (X ^ (n / (p * q)) - 1) *
        (cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1)) ∣
      X ^ (n / p) - 1 := by
  obtain ⟨ha, hr_pos, _, hmul⟩ := padicValNat_split hp hn hpn
  set a := padicValNat p n
  set r := n / p ^ a
  have hq_cop : Nat.Coprime q (p ^ a) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right a
  have hqr : q ∣ r := hq_cop.dvd_of_dvd_mul_right (hmul.symm ▸ hqn)
  have hmem : r / q ∈ r.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hqr, Nat.div_lt_self hr_pos hq.one_lt⟩
  have hdvd_r : (X ^ (r / q) - 1) * cyclotomic r ℤ ∣ X ^ r - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have hexp := _root_.map_dvd (expand ℤ (p ^ (a - 1))).toRingHom hdvd_r
  have hnp : r * p ^ (a - 1) = n / p := by
    apply Nat.eq_div_of_mul_eq_left hp.ne_zero
    calc r * p ^ (a - 1) * p = r * (p ^ (a - 1) * p) := by ring
      _ = r * p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
      _ = n := hmul
  have hnpq : (r / q) * p ^ (a - 1) = n / (p * q) := by
    apply Nat.eq_div_of_mul_eq_left (mul_ne_zero hp.ne_zero hq.ne_zero)
    calc (r / q) * p ^ (a - 1) * (p * q)
        = (r / q * q) * (p ^ (a - 1) * p) := by ring
      _ = r * p ^ a := by rw [Nat.div_mul_cancel hqr, ← pow_succ, Nat.sub_add_cancel ha]
      _ = n := hmul
  simpa [map_mul, map_sub, map_pow, map_one, expand_X, ← pow_mul, expand_eq_comp_X_pow,
    mul_comm (p ^ (a - 1)), hnp, hnpq] using hexp

/-- Integrality in $\mathrm{Frac}(\mathbb{Z}[X])$: for distinct primes $p, q \mid n$ with $n > 0$
and $a = \mathrm{ord}_p(n)$, the quotient
$\frac{X^{n/p} - 1}{(X^{n/(pq)} - 1) \cdot \Phi_{n/p^a}(X^{p^{a-1}})}$ lies in the image of
$\mathbb{Z}[X]$. -/
theorem X_pow_div_prime_mul_cyclotomic_mem_range {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hn : 0 < n) (hpn : p ∣ n) (hqn : q ∣ n) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / p) - 1) /
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (X ^ (n / (p * q)) - 1) *
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
            ((cyclotomic (n / p ^ padicValNat p n) ℤ).comp (X ^ p ^ (padicValNat p n - 1)))) ∈
      Set.range (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) := by
  obtain ⟨Q, hQ⟩ := X_pow_sub_one_mul_cyclotomic_dvd hp hq hqp hn hpn hqn
  refine ⟨Q, ?_⟩
  have hden := algebraMap_X_pow_div_mul_cyclotomic_ne_zero hp hq hqp hn hpn hqn
  rw [eq_comm, div_eq_iff hden, mul_comm, ← map_mul, ← map_mul, ← hQ]

end PrimeQuotientIntegrality

section EuclideanIdeal

private lemma span_X_pow_sub_one_pair_eq {a b : ℕ} (hab : a ≤ b) :
    Ideal.span ({X ^ a - 1, X ^ b - 1} : Set (Polynomial ℤ)) =
      Ideal.span ({X ^ a - 1, X ^ (b - a) - 1} : Set (Polynomial ℤ)) := by
  have hsplit : (X ^ b - 1 : Polynomial ℤ) =
      X ^ (b - a) * (X ^ a - 1) + (X ^ (b - a) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, pow_add]
    ring
  refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro p (rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · rw [SetLike.mem_coe, hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp))
  · exact Ideal.subset_span (by simp)
  · have hm : (X ^ (b - a) - 1 : Polynomial ℤ) =
        (X ^ b - 1) - X ^ (b - a) * (X ^ a - 1) := by
      rw [hsplit]; ring
    rw [SetLike.mem_coe, hm]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- Euclidean ideal identity in $\mathbb{Z}[X]$: for positive integers $a, b$,
$\langle X^{\gcd(a, b)} - 1 \rangle = \langle X^a - 1, X^b - 1 \rangle$. -/
theorem span_X_pow_gcd_sub_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Ideal.span ({X ^ Nat.gcd a b - 1} : Set (Polynomial ℤ)) =
      Ideal.span ({X ^ a - 1, X ^ b - 1} : Set (Polynomial ℤ)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hb' : 0 < b - a := Nat.sub_pos_of_lt hab
    rw [span_X_pow_sub_one_pair_eq hab.le, ← span_X_pow_gcd_sub_one ha hb',
      Nat.gcd_sub_self_right hab.le]
  · simp
  · have ha' : 0 < a - b := Nat.sub_pos_of_lt hba
    rw [Ideal.span_pair_comm, span_X_pow_sub_one_pair_eq hba.le, Ideal.span_pair_comm,
      ← span_X_pow_gcd_sub_one ha' hb, Nat.gcd_sub_self_left hba.le]
termination_by a + b

end EuclideanIdeal

end Polynomial

end Papers.arxiv_2110_07987
