module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Cai Liu, "On the divisibility of
   $q$-trinomial coefficients", arXiv:2106.13613, https://arxiv.org/abs/2106.13613, DOI:
   https://doi.org/10.1007/s11139-022-00558-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic
public import Papers.arxiv_2106_13613.Trinomial

/-!
# Congruences for Central $q$-Trinomial Coefficients via Pentagonal Identities

Formalization of Sections 2 and 3 of Ji-Cai Liu, *On the divisibility of $q$-trinomial
coefficients* (`main.tex`), inside
`namespace Papers.arxiv_2106_13613`:

1. **Pentagonal residue polynomial $\mathcal{R}_n(q)$**: piecewise definition across the three
   residue classes modulo $3$, universal polynomial lift `polyPentagonalResidue`, evaluation/mapping
   API, branch evaluations, and positive-integer trichotomy.
2. **Finite pentagonal rational identity and the $n = 0$ boundary**: denominator-cleared polynomial
   identity valid for all $n \in \mathbb{N}$, rational identity for $n \ge 1$ in the three
   congruence branches modulo $3$, rewritten quotient form, and explicit $n = 0$ boundary witnesses.
3. **Central $q$-binomial sum congruence and modulo-$p$ specialization**: Tauraso's reflection
   congruence modulo $\Phi_n(q)$, intermediate sum reduction, congruence for
   $\sum_{k = 1}^{\lfloor n / 2 \rfloor} q^{-k(k-1)} \binom{2k}{k}_q / [2k]_q$ modulo
   $\Phi_n(q)$, and $q = 1$ specialization modulo primes $p \ge 5$.
4. **Main divisibility theorem for central $q$-trinomial coefficients**: congruence
   $\binom{n}{0}_q \equiv \mathcal{R}_n(q) \pmod{\Phi_n(q)^2}$ for all $n \ge 1$ in both
   rational-function congruence and integer-polynomial divisibility forms, explicit three-branch
   forms, concrete polynomial factorizations at $n = 3, 4, 5$, and cubic non-divisibility at
   $n = 2$.

## Main declarations

- `Papers.arxiv_2106_13613.pentagonalResidue`,
  `Papers.arxiv_2106_13613.polyPentagonalResidue`,
  `Papers.arxiv_2106_13613.exists_mod_three_cases_of_pos`: pentagonal residue polynomial
  $\mathcal{R}_n(q)$, universal polynomial lift, and positive-integer trichotomy modulo $3$.
- `Papers.arxiv_2106_13613.one_add_sum_Icc_qBinom_add_pow_mul_qBinom_eq_ite`,
  `Papers.arxiv_2106_13613.one_add_one_sub_pow_sum_eq_ite`,
  `Papers.arxiv_2106_13613.one_sub_X_pow_mul_sum_eq_polyPentagonalResidue`,
  `Papers.arxiv_2106_13613.sum_Icc_alternating_div_one_sub_X_pow_eq`: cleared and rational finite
  pentagonal identities.
- `Papers.arxiv_2106_13613.one_sub_X_pow_zero_sub_zero_eq_zero`,
  `Papers.arxiv_2106_13613.cleared_pentagonalSum_zero_ne_polyPentagonalResidue_zero`: $n = 0$
  boundary witnesses.
- `Papers.arxiv_2106_13613.qModEq_tauraso_reflection`,
  `Papers.arxiv_2106_13613.qModEq_sum_central_polyQBinom_div_polyQInt_sub`,
  `Papers.arxiv_2106_13613.qModEq_sum_central_polyQBinom_div_polyQInt`,
  `Papers.arxiv_2106_13613.qModEq_sum_central_choose_div_prime`: central $q$-binomial sum
  congruence modulo $\Phi_n(q)$ and modulo-$p$ specialization at $q = 1$.
- `Papers.arxiv_2106_13613.qModEq_polyQTrinom_zero_cyclotomic_sq`,
  `Papers.arxiv_2106_13613.cyclotomic_sq_dvd_polyQTrinom_zero_sub`,
  `Papers.arxiv_2106_13613.qModEq_polyQTrinom_zero_three_mul`,
  `Papers.arxiv_2106_13613.qModEq_polyQTrinom_zero_three_mul_add_one`,
  `Papers.arxiv_2106_13613.qModEq_polyQTrinom_zero_three_mul_sub_one`,
  `Papers.arxiv_2106_13613.cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul`,
  `Papers.arxiv_2106_13613.cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul_add_one`,
  `Papers.arxiv_2106_13613.cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul_sub_one`: central
  $q$-trinomial divisibility modulo $\Phi_n(q)^2$.

## Source correspondence

Corresponds to `main.tex`:

- Section 2, `\eqref{b-1}` (lines 170--181): `one_add_one_sub_pow_sum_eq_ite`,
  `one_sub_X_pow_mul_sum_eq_polyPentagonalResidue`, `one_sub_X_pow_mul_sum_eq_three_mul`,
  `one_sub_X_pow_mul_sum_eq_three_mul_add_one`, `one_sub_X_pow_mul_sum_eq_three_mul_sub_one`.
- Section 2, `\eqref{b-2}` (lines 183--188): `qModEq_tauraso_reflection`.
- Section 2, Proposition `` / `\eqref{a-1}` (lines 191--198) and `\eqref{new-8}`
  (lines 221--225): `pentagonalResidue`, `polyPentagonalResidue`,
  `qModEq_sum_central_polyQBinom_div_polyQInt`.
- Section 2, Remark / `\eqref{new-6}` modulo $p$ (lines 200--204):
  `qModEq_sum_central_choose_div_prime`.
- Section 2, `\eqref{b-3}` (lines 209--212): `qModEq_sum_central_polyQBinom_div_polyQInt_sub`.
- Section 2, `\eqref{new-7}` (lines 215--219): `sum_Icc_alternating_div_one_sub_X_pow_eq`.
- Section 1 & Section 3, Theorem `` (lines 142--151, 228--248):
  `qModEq_polyQTrinom_zero_cyclotomic_sq`, `cyclotomic_sq_dvd_polyQTrinom_zero_sub`, and the three
  explicit branch theorems.

## Formalization Notes

- In `main.tex`, the finite pentagonal identity `\eqref{b-1}` is
  stated for all non-negative integers $n$, including $n = 0$. At $n = 0$, the $k = 0$ denominator
  $1 - q^{0 - 0}$ vanishes identically (`one_sub_X_pow_zero_sub_zero_eq_zero`), and even after
  cancelling the $k = 0$ factor $(1 - q^n) / (1 - q^n) = 1$, the singularity-cleared left-hand side
  evaluates to $1$ whereas the $n = 3m$ branch ($m = 0$) evaluates to $2$
  (`cleared_pentagonalSum_zero_ne_polyPentagonalResidue_zero`). Thus `\eqref{b-1}` holds for all
  positive integers $n \ge 1$, while the cleared identity `one_add_one_sub_pow_sum_eq_ite` holds
  for all $n \in \mathbb{N}$ with an explicit $n = 0$ guard.
-/

@[expose] public section

namespace Papers.arxiv_2106_13613

open QAnalogue
open PaperLib
open PaperLib.QAnalogue

section PentagonalResidue

open scoped Polynomial

/-- The pentagonal residue expression $\mathcal{R}_n(q)$ over a commutative ring `A`, defined
piecewise according to $n \bmod 3$:
- for $n = 3m$, $(-1)^m (1 + q^m) q^{m(3m - 1)/2}$;
- for $n = 3m + 1$, $(-1)^m q^{m(3m + 1)/2}$;
- for $n = 3m - 1$ ($m = \lfloor n/3 \rfloor + 1$), $(-1)^m q^{m(3m - 1)/2}$. -/
def pentagonalResidue {A : Type*} [CommRing A] (q : A) (n : ℕ) : A :=
  if n % 3 = 0 then
    (-1 : A) ^ (n / 3) * (1 + q ^ (n / 3)) * q ^ ((n / 3) * (3 * (n / 3) - 1) / 2)
  else if n % 3 = 1 then
    (-1 : A) ^ (n / 3) * q ^ ((n / 3) * (3 * (n / 3) + 1) / 2)
  else
    (-1 : A) ^ (n / 3 + 1) * q ^ ((n / 3 + 1) * (3 * (n / 3 + 1) - 1) / 2)

/-- Explicit unfolding of `pentagonalResidue`. -/
lemma pentagonalResidue_def {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    pentagonalResidue q n =
      if n % 3 = 0 then
        (-1 : A) ^ (n / 3) * (1 + q ^ (n / 3)) * q ^ ((n / 3) * (3 * (n / 3) - 1) / 2)
      else if n % 3 = 1 then
        (-1 : A) ^ (n / 3) * q ^ ((n / 3) * (3 * (n / 3) + 1) / 2)
      else
        (-1 : A) ^ (n / 3 + 1) * q ^ ((n / 3 + 1) * (3 * (n / 3 + 1) - 1) / 2) := rfl

/-- Every ring homomorphism between commutative rings preserves `pentagonalResidue`. -/
@[simp, grind =] lemma map_pentagonalResidue {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (q : A) (n : ℕ) :
    f (pentagonalResidue q n) = pentagonalResidue (f q) n := by
  rw [pentagonalResidue_def, pentagonalResidue_def]
  split_ifs <;> simp

/-- The universal polynomial pentagonal residue $\mathcal{R}_n(X) \in R[X]$ over any commutative
ring `R`. -/
noncomputable def polyPentagonalResidue (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  pentagonalResidue (Polynomial.X : Polynomial R) n

/-- Explicit unfolding of `polyPentagonalResidue`. -/
lemma polyPentagonalResidue_def (R : Type*) [CommRing R] (n : ℕ) :
    polyPentagonalResidue R n = pentagonalResidue (Polynomial.X : Polynomial R) n := rfl

/-- Evaluating `polyPentagonalResidue` at $q \in R$ recovers `pentagonalResidue q n`. -/
@[simp, grind =] lemma eval_polyPentagonalResidue {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (polyPentagonalResidue R n).eval q = pentagonalResidue q n := by
  rw [polyPentagonalResidue_def, ← Polynomial.coe_evalRingHom, map_pentagonalResidue,
    Polynomial.coe_evalRingHom, Polynomial.eval_X]

/-- Algebra evaluation of `polyPentagonalResidue` at $q \in A$ recovers
`pentagonalResidue q n`. -/
@[simp, grind =] lemma aeval_polyPentagonalResidue {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (q : A) (n : ℕ) :
    Polynomial.aeval q (polyPentagonalResidue R n) = pentagonalResidue q n := by
  rw [polyPentagonalResidue_def, ← AlgHom.coe_toRingHom, map_pentagonalResidue,
    AlgHom.coe_toRingHom, Polynomial.aeval_X]

/-- Mapping `polyPentagonalResidue` along a ring homomorphism $f : R \to+* S$ gives
`polyPentagonalResidue` over `S`. -/
@[simp, grind =] lemma map_polyPentagonalResidue {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    (polyPentagonalResidue R n).map f = polyPentagonalResidue S n := by
  rw [polyPentagonalResidue_def, polyPentagonalResidue_def, ← Polynomial.coe_mapRingHom,
    map_pentagonalResidue, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Branch evaluation of `pentagonalResidue` at multiples of $3$. -/
@[simp] lemma pentagonalResidue_three_mul {A : Type*} [CommRing A] (q : A) (m : ℕ) :
    pentagonalResidue q (3 * m) = (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2) := by
  rw [pentagonalResidue_def, ite_eq_left (by omega), show 3 * m / 3 = m by omega]

/-- Branch evaluation of `pentagonalResidue` at $3m + 1$. -/
@[simp] lemma pentagonalResidue_three_mul_add_one {A : Type*} [CommRing A] (q : A) (m : ℕ) :
    pentagonalResidue q (3 * m + 1) = (-1 : A) ^ m * q ^ (m * (3 * m + 1) / 2) := by
  rw [pentagonalResidue_def, ite_eq_right (by omega), ite_eq_left (by omega),
    show (3 * m + 1) / 3 = m by omega]

/-- Branch evaluation of `pentagonalResidue` at $3m - 1$ for $m \ge 1$. -/
@[simp] lemma pentagonalResidue_three_mul_sub_one {A : Type*} [CommRing A] (q : A) {m : ℕ}
    (hm : 1 ≤ m) :
    pentagonalResidue q (3 * m - 1) = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) := by
  rw [pentagonalResidue_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (3 * m - 1) / 3 + 1 = m by omega]

/-- Branch evaluation of `polyPentagonalResidue` at multiples of $3$. -/
@[simp] lemma polyPentagonalResidue_three_mul (R : Type*) [CommRing R] (m : ℕ) :
    polyPentagonalResidue R (3 * m) =
      (-1 : R[X]) ^ m * (1 + Polynomial.X ^ m) * Polynomial.X ^ (m * (3 * m - 1) / 2) :=
  pentagonalResidue_three_mul (Polynomial.X : R[X]) m

/-- Branch evaluation of `polyPentagonalResidue` at $3m + 1$. -/
@[simp] lemma polyPentagonalResidue_three_mul_add_one (R : Type*) [CommRing R] (m : ℕ) :
    polyPentagonalResidue R (3 * m + 1) =
      (-1 : R[X]) ^ m * Polynomial.X ^ (m * (3 * m + 1) / 2) :=
  pentagonalResidue_three_mul_add_one (Polynomial.X : R[X]) m

/-- Branch evaluation of `polyPentagonalResidue` at $3m - 1$ for $m \ge 1$. -/
@[simp] lemma polyPentagonalResidue_three_mul_sub_one (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    polyPentagonalResidue R (3 * m - 1) =
      (-1 : R[X]) ^ m * Polynomial.X ^ (m * (3 * m - 1) / 2) :=
  pentagonalResidue_three_mul_sub_one (Polynomial.X : R[X]) hm

/-- Exhaustive trichotomy for positive integers $n \ge 1$ into $3m$ ($m \ge 1$), $3m + 1$, or
$3m - 1$ ($m \ge 1$). -/
lemma exists_mod_three_cases_of_pos {n : ℕ} (hn : 0 < n) :
    (∃ m ≥ 1, n = 3 * m) ∨ (∃ m, n = 3 * m + 1) ∨ (∃ m ≥ 1, n = 3 * m - 1) := by
  rcases Nat.lt_trichotomy (n % 3) 1 with h0 | h1 | h2
  · exact Or.inl ⟨n / 3, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨n / 3, by omega⟩)
  · exact Or.inr (Or.inr ⟨n / 3 + 1, by omega, by omega⟩)

end PentagonalResidue

section PentagonalIdentity

open scoped Polynomial RatFunc

private lemma two_dvd_mul_pred_self (k : ℕ) : k * (k - 1) / 2 * 2 = k * (k - 1) :=
  Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd

private lemma two_dvd_pent_self (r : ℕ) : r * (3 * r - 1) / 2 * 2 = r * (3 * r - 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) - 1), by ring⟩
  · refine Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
    rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring

private lemma two_dvd_pent_plus_self (r : ℕ) : r * (3 * r + 1) / 2 * 2 = r * (3 * r + 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) + 1), by ring⟩
  · exact Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 2), by ring⟩

private lemma two_dvd_tri_self (k : ℕ) : k * (k + 1) / 2 * 2 = k * (k + 1) := by
  have hk : k * (k + 1) = (k + 1) * (k + 1 - 1) := by rw [Nat.add_sub_cancel, mul_comm]
  rw [hk]
  exact two_dvd_mul_pred_self (k + 1)

private lemma sum_range_succ_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 m, f k := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Denominator-cleared finite pentagonal identity in any commutative ring `A`, valid for all
$n \in \mathbb{N}$ with an explicit $n = 0$ guard. -/
theorem one_add_sum_Icc_qBinom_add_pow_mul_qBinom_eq_ite {A : Type*} [CommRing A]
    (q : A) (n : ℕ) :
    1 + ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
          (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
      if n = 0 then 1 else pentagonalResidue q n := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · simp
    · have h1 : pentagonalResidue q 1 = 1 := by
        simpa using pentagonalResidue_three_mul_add_one q 0
      simp [h1]
  · rw [ite_eq_right (by omega)]
    have hsplitSum :
        1 + ∑ k ∈ Finset.Icc 1 (n / 2),
            (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
              (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
          (∑ k ∈ Finset.range (n / 2 + 1),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k) -
            q ^ (n - 1) * ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
              (-1 : A) ^ j * q ^ (j * (j - 1) / 2) * qBinom q (n - 2 - j) j := by
      have htermSplit :
          ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
                (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
            (∑ k ∈ Finset.Icc 1 (n / 2),
                (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k) +
              ∑ k ∈ Finset.Icc 1 (n / 2),
                (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
                  (q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hfirst :
          1 + ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
            ∑ k ∈ Finset.range (n / 2 + 1),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k := by
        rw [sum_range_succ_split _ (n / 2)]; simp
      have hsecond :
          ∑ k ∈ Finset.Icc 1 (n / 2),
              (-1 : A) ^ k * q ^ (k * (k - 1) / 2) *
                (q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) =
            -(q ^ (n - 1) * ∑ j ∈ Finset.range ((n - 2) / 2 + 1),
                (-1 : A) ^ j * q ^ (j * (j - 1) / 2) * qBinom q (n - 2 - j) j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk; omega
        · intro j _; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          set j := k - 1
          have hkEq : k = j + 1 := by omega
          have hd1 := two_dvd_mul_pred_self j
          have hd2 := two_dvd_mul_pred_self (j + 1)
          have htri : (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
            cases j with | zero => simp | succ r => simp; ring
          have hexp : (j + 1) * (j + 1 - 1) / 2 + (n - (j + 1)) =
              (n - 1) + j * (j - 1) / 2 := by omega
          have hsub : n - 2 - j = n - (j + 1) - 1 := by omega
          rw [hsub]
          conv_lhs => rw [hkEq, pow_succ' (-1 : A) j]
          calc (-1 : A) * (-1 : A) ^ j * q ^ ((j + 1) * (j + 1 - 1) / 2) *
                  (q ^ (n - (j + 1)) * qBinom q (n - (j + 1) - 1) j)
              = -((-1 : A) ^ j * (q ^ ((j + 1) * (j + 1 - 1) / 2) * q ^ (n - (j + 1))) *
                  qBinom q (n - (j + 1) - 1) j) := by ring
            _ = -(q ^ (n - 1) * ((-1 : A) ^ j * q ^ (j * (j - 1) / 2) *
                  qBinom q (n - (j + 1) - 1) j)) := by
                rw [← pow_add, hexp, pow_add]; ring
      rw [htermSplit, ← add_assoc, hfirst, hsecond, sub_eq_add_neg]
    rw [hsplitSum, sum_alternating_pow_qBinom_sub q n, sum_alternating_pow_qBinom_sub q (n - 2)]
    rcases exists_mod_three_cases_of_pos (by omega : 0 < n) with
      ⟨m, hm, rfl⟩ | ⟨m, rfl⟩ | ⟨m, hm, rfl⟩
    · have hm0 : m ≠ 0 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        pentagonalResidue_three_mul, show 3 * m / 3 = m by omega,
        show (3 * m - 2) / 3 = m - 1 by omega]
      have hd1 := two_dvd_pent_self m
      have hd2 := two_dvd_pent_plus_self (m - 1)
      have hmul : (m - 1) * (3 * (m - 1) + 1) + 2 * (3 * m - 1) = m * (3 * m - 1) + 2 * m := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hm
        rw [Nat.add_sub_cancel, show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
        ring
      have hexp : (3 * m - 1) + (m - 1) * (3 * (m - 1) + 1) / 2 =
          m * (3 * m - 1) / 2 + m := by omega
      have hsign : -((-1 : A) ^ (m - 1)) = (-1 : A) ^ m := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hm
        rw [Nat.add_sub_cancel, pow_succ']; ring
      calc (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) -
              q ^ (3 * m - 1) * ((-1 : A) ^ (m - 1) * q ^ ((m - 1) * (3 * (m - 1) + 1) / 2))
          = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) +
              (-((-1 : A) ^ (m - 1))) * (q ^ (3 * m - 1) *
                q ^ ((m - 1) * (3 * (m - 1) + 1) / 2)) := by ring
        _ = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) +
              (-1 : A) ^ m * (q ^ (m * (3 * m - 1) / 2) * q ^ m) := by
              rw [hsign, ← pow_add, hexp, pow_add]
        _ = (-1 : A) ^ m * (1 + q ^ m) * q ^ (m * (3 * m - 1) / 2) := by ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), pentagonalResidue_three_mul_add_one,
        show (3 * m + 1) / 3 = m by omega, mul_zero, sub_zero]
    · have hm0 : m ≠ 0 := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        pentagonalResidue_three_mul_sub_one q hm, show (3 * m - 1 - 2) / 3 = m - 1 by omega]
      have hd1 := two_dvd_pent_self m
      have hd2 := two_dvd_pent_self (m - 1)
      have hmul : (m - 1) * (3 * (m - 1) - 1) + 2 * (3 * m - 1 - 1) = m * (3 * m - 1) := by
        rcases m with _ | _ | r
        · omega
        · simp
        · rw [Nat.succ_sub_one, show 3 * (r + 1) - 1 = 3 * r + 2 by omega,
            show 3 * (r + 1 + 1) - 1 - 1 = 3 * r + 4 by omega,
            show 3 * (r + 1 + 1) - 1 = 3 * r + 5 by omega]
          ring
      have hexp : (3 * m - 1 - 1) + (m - 1) * (3 * (m - 1) - 1) / 2 =
          m * (3 * m - 1) / 2 := by omega
      have hsign : -((-1 : A) ^ (m - 1)) = (-1 : A) ^ m := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [Nat.succ_sub_one, pow_succ']; ring
      calc 0 - q ^ (3 * m - 1 - 1) *
              ((-1 : A) ^ (m - 1) * q ^ ((m - 1) * (3 * (m - 1) - 1) / 2))
          = (-((-1 : A) ^ (m - 1))) *
              (q ^ (3 * m - 1 - 1) * q ^ ((m - 1) * (3 * (m - 1) - 1) / 2)) := by ring
        _ = (-1 : A) ^ m * q ^ (m * (3 * m - 1) / 2) := by rw [hsign, ← pow_add, hexp]

private lemma one_sub_pow_mul_qBinom_sub {A : Type*} [CommRing A] (q : A)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (1 - q ^ n) * qBinom q (n - k) k =
      (1 - q ^ (n - k)) * (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
  have habs : qBinom q (n - k) k * (1 - q ^ k) =
      (1 - q ^ (n - k)) * qBinom q (n - k - 1) (k - 1) := by
    have hq := qBinom_succ_mul_qInt q (n - k - 1) (k - 1)
    rw [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at hq
    have hq' := congrArg ((1 - q) * ·) hq
    calc qBinom q (n - k) k * (1 - q ^ k)
        = qBinom q (n - k) k * ((1 - q) * qInt q k) := by rw [one_sub_mul_qInt]
      _ = (1 - q) * (qBinom q (n - k) k * qInt q k) := by ring
      _ = (1 - q) * (qInt q (n - k) * qBinom q (n - k - 1) (k - 1)) := hq'
      _ = ((1 - q) * qInt q (n - k)) * qBinom q (n - k - 1) (k - 1) := by ring
      _ = (1 - q ^ (n - k)) * qBinom q (n - k - 1) (k - 1) := by rw [one_sub_mul_qInt]
  have hsplit : 1 - q ^ n = (1 - q ^ (n - k)) + q ^ (n - k) * (1 - q ^ k) := by
    have hadd : q ^ (n - k) * q ^ k = q ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkn)]
    rw [← hadd]
    ring
  calc (1 - q ^ n) * qBinom q (n - k) k
      = (1 - q ^ (n - k)) * qBinom q (n - k) k +
          q ^ (n - k) * (qBinom q (n - k) k * (1 - q ^ k)) := by rw [hsplit]; ring
    _ = (1 - q ^ (n - k)) * (qBinom q (n - k) k + q ^ (n - k) * qBinom q (n - k - 1) (k - 1)) := by
          rw [habs]; ring

private lemma one_sub_ratFunc_X_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ m) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
  refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : m ≠ 0)] at h1

private lemma algebraMap_polyQBinom_eq (m k : ℕ) :
    algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ m k) = qBinom (RatFunc.X : ℤ⟮X⟯) m k := by
  rw [polyQBinom_def, map_qBinom, RatFunc.algebraMap_X]

private lemma algebraMap_polyPentagonalResidue_eq (n : ℕ) :
    algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) =
      pentagonalResidue (RatFunc.X : ℤ⟮X⟯) n := by
  rw [polyPentagonalResidue_def, map_pentagonalResidue, RatFunc.algebraMap_X]

/-- Singularity-cleared rational finite pentagonal identity in $\mathbb{Z}(X)$, valid for all
$n \in \mathbb{N}$ with an explicit guard at $n = 0$. -/
theorem one_add_one_sub_pow_sum_eq_ite (n : ℕ) :
    1 + (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
      if n = 0 then 1 else algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) := by
  have hclear := one_add_sum_Icc_qBinom_add_pow_mul_qBinom_eq_ite (RatFunc.X : ℤ⟮X⟯) n
  have hsum :
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) *
            (qBinom (RatFunc.X : ℤ⟮X⟯) (n - k) k +
              (RatFunc.X : ℤ⟮X⟯) ^ (n - k) * qBinom (RatFunc.X : ℤ⟮X⟯) (n - k - 1) (k - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hnk : 1 ≤ n - k := by omega
    have hne : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hnk
    have habs := one_sub_pow_mul_qBinom_sub (RatFunc.X : ℤ⟮X⟯) hk.1 (by omega : k < n)
    rw [algebraMap_polyQBinom_eq]
    calc (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) * qBinom (RatFunc.X : ℤ⟮X⟯) (n - k) k)
        = (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) *
            ((1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * qBinom (RatFunc.X : ℤ⟮X⟯) (n - k) k) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) := by ring
      _ = (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) *
            ((1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) * (qBinom (RatFunc.X : ℤ⟮X⟯) (n - k) k +
              (RatFunc.X : ℤ⟮X⟯) ^ (n - k) * qBinom (RatFunc.X : ℤ⟮X⟯) (n - k - 1) (k - 1))) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) := by rw [habs]
      _ = _ := by field_simp [hne]
  rw [hsum, hclear, algebraMap_polyPentagonalResidue_eq]

/-- Finite pentagonal identity in $\mathbb{Z}(X)$ for every positive integer $n \ge 1$. -/
theorem one_sub_X_pow_mul_sum_eq_polyPentagonalResidue {n : ℕ} (hn : 0 < n) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) := by
  have hne : (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hn
  have hsplit : ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)⁻¹ +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) := by
    rw [sum_range_succ_split _ (n / 2)]
    simp [algebraMap_polyQBinom_eq]
  rw [hsplit, mul_add, mul_inv_cancel₀ hne, one_add_one_sub_pow_sum_eq_ite n,
    ite_eq_right hn.ne']

/-- Finite pentagonal identity in $\mathbb{Z}(X)$ for $n = 3m$ with $m \ge 1$. -/
theorem one_sub_X_pow_mul_sum_eq_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m)) * ∑ k ∈ Finset.range ((3 * m) / 2 + 1),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (3 * m - k) k) =
      (-1 : ℤ⟮X⟯) ^ m * (1 + (RatFunc.X : ℤ⟮X⟯) ^ m) *
        (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul, RatFunc.algebraMap_X] using
    one_sub_X_pow_mul_sum_eq_polyPentagonalResidue (by omega : 0 < 3 * m)

/-- Finite pentagonal identity in $\mathbb{Z}(X)$ for $n = 3m + 1$. -/
theorem one_sub_X_pow_mul_sum_eq_three_mul_add_one (m : ℕ) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m + 1)) * ∑ k ∈ Finset.range ((3 * m + 1) / 2 + 1),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m + 1 - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (3 * m + 1 - k) k) =
      (-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m + 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul_add_one, RatFunc.algebraMap_X] using
    one_sub_X_pow_mul_sum_eq_polyPentagonalResidue (by omega : 0 < 3 * m + 1)

/-- Finite pentagonal identity in $\mathbb{Z}(X)$ for $n = 3m - 1$ with $m \ge 1$. -/
theorem one_sub_X_pow_mul_sum_eq_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m - 1)) * ∑ k ∈ Finset.range ((3 * m - 1) / 2 + 1),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m - 1 - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (3 * m - 1 - k) k) =
      (-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul_sub_one ℤ hm, RatFunc.algebraMap_X] using
    one_sub_X_pow_mul_sum_eq_polyPentagonalResidue (by omega : 0 < 3 * m - 1)

/-- Quotient form of the finite pentagonal sum over $1 \le k \le \lfloor n / 2 \rfloor$ in
$\mathbb{Z}(X)$ for $n \ge 1$. -/
theorem sum_Icc_alternating_div_one_sub_X_pow_eq {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) - 1) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
  have hne : (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hn
  have hid := one_add_one_sub_pow_sum_eq_ite n
  rw [ite_eq_right hn.ne'] at hid
  rw [eq_div_iff hne, mul_comm]
  exact eq_sub_of_add_eq' hid

/-- Boundary witness at $n = 0$: the $k = 0$ denominator polynomial $1 - X^{0 - 0}$ vanishes
identically in $\mathbb{Z}[X]$. -/
theorem one_sub_X_pow_zero_sub_zero_eq_zero :
    (1 - (Polynomial.X : ℤ[X]) ^ (0 - 0)) = 0 := by
  simp

/-- Boundary witness at $n = 0$: the singularity-cleared left-hand side evaluates to $1$, whereas
the $n = 3m$ branch ($m = 0$) of `polyPentagonalResidue` evaluates to $2 \ne 1$. -/
theorem cleared_pentagonalSum_zero_ne_polyPentagonalResidue_zero :
    1 + (1 - (RatFunc.X : ℤ⟮X⟯) ^ 0) * ∑ k ∈ Finset.Icc 1 (0 / 2),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (0 - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (0 - k) k) = (1 : ℤ⟮X⟯) ∧
      algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ (3 * 0)) = (2 : ℤ⟮X⟯) ∧
      (1 : ℤ[X]) ≠ polyPentagonalResidue ℤ (3 * 0) := by
  have hres : polyPentagonalResidue ℤ (3 * 0) = 2 := by
    rw [polyPentagonalResidue_three_mul]
    norm_num
  refine ⟨by simp, ?_, ?_⟩
  · rw [hres, map_ofNat]
  · intro h
    rw [hres] at h
    have hev := congrArg (Polynomial.eval (0 : ℤ)) h
    simp at hev

end PentagonalIdentity

section CentralQBinomialCongruence

open scoped Polynomial RatFunc

/-- Tauraso's reflection congruence modulo $\Phi_n(X)$ in $\mathbb{Z}(X)$ for $1 \le k < n$. -/
theorem qModEq_tauraso_reflection {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k))
      ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (3 * k - 1) / 2) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) :=
  qModEq_polyQBinom_two_mul_sub_one_cyclotomic hk hkn

private lemma central_qBinom_div_qInt_eq {k : ℕ} (hk : 1 ≤ k) :
    (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) =
      (1 - (RatFunc.X : ℤ⟮X⟯)) *
        ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by
  have h2k : algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (isRegular_polyQInt ℤ (by omega : 0 < 2 * k)).ne_zero
  have hk0 : algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (isRegular_polyQInt ℤ (by omega : 0 < k)).ne_zero
  have h1k : (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hk
  have h1 : (1 - (RatFunc.X : ℤ⟮X⟯)) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) =
      1 - (RatFunc.X : ℤ⟮X⟯) ^ k := by
    rw [polyQInt_def, map_qInt, RatFunc.algebraMap_X, one_sub_mul_qInt]
  have habs : qBinom (RatFunc.X : ℤ⟮X⟯) (2 * k) k * qInt (RatFunc.X : ℤ⟮X⟯) k =
      qInt (RatFunc.X : ℤ⟮X⟯) (2 * k) * qBinom (RatFunc.X : ℤ⟮X⟯) (2 * k - 1) k := by
    have hq := qBinom_succ_mul_qInt (RatFunc.X : ℤ⟮X⟯) (2 * k - 1) (k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at hq
    rw [hq, ← qBinom_sub_self (RatFunc.X : ℤ⟮X⟯) (by omega : k - 1 ≤ 2 * k - 1),
      show 2 * k - 1 - (k - 1) = k by omega]
  have hrat : algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) := by
    rw [div_eq_div_iff h2k hk0, algebraMap_polyQBinom_eq, algebraMap_polyQBinom_eq,
      polyQInt_def, polyQInt_def, map_qInt, map_qInt, RatFunc.algebraMap_X, habs, mul_comm]
  calc (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k)
      = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) /
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k))) := by ring
    _ = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) /
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k)) := by rw [hrat]
    _ = _ := by
        have hstep : (1 - (RatFunc.X : ℤ⟮X⟯)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) =
            (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k))⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          rw [div_mul_eq_mul_div, h1, div_self h1k]
        calc (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
                (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) /
                  algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k))
            = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
                (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k))⁻¹ *
                algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) := by ring
          _ = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
                ((1 - (RatFunc.X : ℤ⟮X⟯)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) *
                algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) := by rw [hstep]
          _ = _ := by ring

private lemma qModEq_inv_one_sub_X_pow_cyclotomic {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k))
      (-((RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ))) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) := by
  have hn : 0 < n := by omega
  have hnk : 1 ≤ n - k := by omega
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hk0 : (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hk
  have hnk0 : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hnk
  let den : ℤ[X] := Polynomial.X ^ k * (1 - Polynomial.X ^ k) * (1 - Polynomial.X ^ (n - k))
  have hden0 : den ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) ?_) ?_
    · intro h0; apply hk0
      have h' := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h0
      simpa [RatFunc.algebraMap_X] using h'
    · intro h0; apply hnk0
      have h' := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h0
      simpa [RatFunc.algebraMap_X] using h'
  have hrel : IsRelPrime den (Polynomial.cyclotomic n ℤ) :=
    ((Polynomial.isRelPrime_X_pow_cyclotomic hn k).mul_left
      (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hk
        (Nat.not_dvd_of_pos_of_lt hk hkn))).mul_left
      (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hnk
        (Nat.not_dvd_of_pos_of_lt hnk (by omega)))
  rw [RatFunc.qModEq_def]
  refine ⟨1 - Polynomial.X ^ n, den, hden0, ?_,
    (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl, hrel⟩
  have hXk0 : (RatFunc.X : ℤ⟮X⟯) ^ k ≠ 0 := pow_ne_zero k hX0
  have hneg : (RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ)) = ((RatFunc.X : ℤ⟮X⟯) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hpow : (RatFunc.X : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (n - k) = (RatFunc.X : ℤ⟮X⟯) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hkn)]
  simp only [den, map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_X]
  rw [hneg]
  field_simp [hk0, hnk0, hXk0]
  rw [← hpow]
  ring

/-- Intermediate sum reduction modulo $\Phi_n(X)$ for central $q$-binomial sums for $n \ge 1$. -/
theorem qModEq_sum_central_polyQBinom_div_polyQInt_sub {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k))
      (((RatFunc.X : ℤ⟮X⟯) - 1) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  rw [Finset.mul_sum]
  refine RatFunc.QModEq.sum (Finset.Icc 1 (n / 2)) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkn : k < n := by omega
  have hEqL := central_qBinom_div_qInt_eq hk.1
  have hloc1 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      ((1 - (RatFunc.X : ℤ⟮X⟯)) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
    have h1X : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯)) := by
      rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
      exact RatFunc.isQLocalAt_algebraMap _ _
    have hXp : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ))) :=
      RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn _ 1 |>.of_dvd (by simp)
    have hinv : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) :=
      (qModEq_inv_one_sub_X_pow_cyclotomic hk.1 hkn).symm.isQLocalAt_right <| by
        have hnk : 1 ≤ n - k := by omega
        have hnk0 : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hnk
        have hXk : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
            (-((RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ)))) :=
          (RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn _ 1 |>.of_dvd (by simp)).neg
        have hden : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
            (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) := by
          rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
          exact RatFunc.isQLocalAt_div_of_isRelPrime (fun h0 ↦ hnk0 (by
            have h' := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h0
            simpa [RatFunc.algebraMap_X] using h'))
            (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hnk
              (Nat.not_dvd_of_pos_of_lt hnk (by omega)))
        simpa [div_eq_mul_inv] using hXk.mul hden
    have hmul : (1 - (RatFunc.X : ℤ⟮X⟯)) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) =
        ((1 - (RatFunc.X : ℤ⟮X⟯)) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ))) *
          (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by ring
    rw [hmul]
    exact (h1X.mul hXp).mul hinv
  have hstep1 : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k))
      ((1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
        (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) *
        (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k))) := by
    have hcong := (qModEq_tauraso_reflection hk.1 hkn).mul_left hloc1
    have hL : (1 - (RatFunc.X : ℤ⟮X⟯)) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) =
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) := by
      rw [hEqL]; ring
    have hexp1 : -((k * (k - 1) : ℕ) : ℤ) + ((k * (3 * k - 1) / 2 : ℕ) : ℤ) =
        ((k * (k + 1) / 2 : ℕ) : ℤ) := by
      have hd1 := two_dvd_pent_self k
      have hd2 := two_dvd_tri_self k
      have htri : k * (3 * k - 1) = 2 * (k * (k - 1)) + k * (k + 1) := by
        cases k with
        | zero => simp
        | succ r => rw [Nat.add_sub_cancel, show 3 * (r + 1) - 1 = 3 * r + 2 by omega]; ring
      omega
    have hR : (1 - (RatFunc.X : ℤ⟮X⟯)) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) * ((-1 : ℤ⟮X⟯) ^ k *
            (RatFunc.X : ℤ⟮X⟯) ^ (k * (3 * k - 1) / 2) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) =
        (1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
          (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) *
          (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by
      have hx : (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
            (RatFunc.X : ℤ⟮X⟯) ^ (k * (3 * k - 1) / 2) =
          (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) := by
        rw [← zpow_natCast (RatFunc.X : ℤ⟮X⟯), ← zpow_add₀ hX0, hexp1]
      calc _ = (1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
              ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
                (RatFunc.X : ℤ⟮X⟯) ^ (k * (3 * k - 1) / 2)) *
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) *
              (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) := by ring
        _ = _ := by rw [hx]
    exact hcong.congr hL hR
  have hloc2 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      ((1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
        (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
    rw [zpow_natCast]
    have hpoly : (1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
          (RatFunc.X : ℤ⟮X⟯) ^ (k * (k + 1) / 2) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
        algebraMap ℤ[X] ℤ⟮X⟯ ((1 - Polynomial.X) * (-1 : ℤ[X]) ^ k *
          Polynomial.X ^ (k * (k + 1) / 2) * polyQBinom ℤ (n - k) k) := by
      simp [RatFunc.algebraMap_X]
    rw [hpoly]
    exact RatFunc.isQLocalAt_algebraMap _ _
  have hstep2 := (qModEq_inv_one_sub_X_pow_cyclotomic hk.1 hkn).mul_left hloc2
  have hexp2 : ((k * (k + 1) / 2 : ℕ) : ℤ) + -(k : ℤ) = ((k * (k - 1) / 2 : ℕ) : ℤ) := by
    have hd1 := two_dvd_tri_self k
    have hd2 := two_dvd_mul_pred_self k
    have htri : k * (k + 1) = k * (k - 1) + 2 * k := by
      cases k with | zero => simp | succ r => simp; ring
    omega
  have hR2 : (1 - (RatFunc.X : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ k *
        (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) *
        (-((RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ))) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) =
      ((RatFunc.X : ℤ⟮X⟯) - 1) *
        ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
    have hx : (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ)) =
        (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) := by
      rw [← zpow_add₀ hX0, hexp2, zpow_natCast]
    calc _ = (-(1 - (RatFunc.X : ℤ⟮X⟯))) * (-1 : ℤ⟮X⟯) ^ k *
            ((RatFunc.X : ℤ⟮X⟯) ^ ((k * (k + 1) / 2 : ℕ) : ℤ) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-(k : ℤ))) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) := by ring
      _ = _ := by rw [hx, neg_sub]; ring
  exact hstep1.trans (hstep2.congr rfl hR2)

/-- Congruence modulo $\Phi_n(X)$ for the weighted sum of central $q$-binomial coefficients
for every positive integer $n \ge 1$. -/
theorem qModEq_sum_central_polyQBinom_div_polyQInt {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k))
      ((1 - (RatFunc.X : ℤ⟮X⟯)) *
        (1 - algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) /
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
  refine (qModEq_sum_central_polyQBinom_div_polyQInt_sub hn).congr rfl ?_
  rw [sum_Icc_alternating_div_one_sub_X_pow_eq hn]
  ring

private lemma exists_polyPentagonalResidue_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ r : ℕ, polyPentagonalResidue ℤ p = Polynomial.X ^ (r * p) := by
  have hndvd2 : ¬ 2 ∣ p := fun h ↦ by
    have h2 : 2 = p := ((Nat.dvd_prime hp).mp h).resolve_left (by decide)
    omega
  have hndvd3 : ¬ 3 ∣ p := fun h ↦ by
    have h3 : 3 = p := ((Nat.dvd_prime hp).mp h).resolve_left (by decide)
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hp6 with h1 | h5
  · refine ⟨p / 6, ?_⟩
    have hpEq : p = 3 * (2 * (p / 6)) + 1 := by omega
    rw [hpEq, polyPentagonalResidue_three_mul_add_one]
    have hsign : (-1 : ℤ[X]) ^ (2 * (p / 6)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hexp : 2 * (p / 6) * (3 * (2 * (p / 6)) + 1) / 2 =
        (p / 6) * (3 * (2 * (p / 6)) + 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [hsign, one_mul, hexp, ← hpEq]
  · refine ⟨p / 6 + 1, ?_⟩
    have hpEq : p = 3 * (2 * (p / 6 + 1)) - 1 := by omega
    rw [hpEq, polyPentagonalResidue_three_mul_sub_one ℤ (by omega : 1 ≤ 2 * (p / 6 + 1))]
    have hsign : (-1 : ℤ[X]) ^ (2 * (p / 6 + 1)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hexp : 2 * (p / 6 + 1) * (3 * (2 * (p / 6 + 1)) - 1) / 2 =
        (p / 6 + 1) * (3 * (2 * (p / 6 + 1)) - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [hsign, one_mul, hexp, ← hpEq]

/-- Modulo-$p$ specialization at $q = 1$ of the central $q$-binomial sum congruence for primes
$p \ge 5$: $\sum_{k = 1}^{(p - 1)/2} \binom{2k}{k} / k \equiv 0 \pmod{p}$. -/
theorem qModEq_sum_central_choose_div_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Rat.QModEq p (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (Nat.choose (2 * k) k : ℚ) / (k : ℚ)) 0 := by
  have hpOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hpDiv : p / 2 = (p - 1) / 2 := by omega
  let s : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)
  let d : ℕ → ℤ[X] := fun k ↦ Polynomial.X ^ (k * (k - 1)) * polyQInt ℤ (2 * k)
  let F₂ : ℤ[X] := ∏ k ∈ s, d k
  let F₁ : ℤ[X] := ∑ k ∈ s, polyQBinom ℤ (2 * k) k * ∏ j ∈ s.erase k, d j
  have hdEval : ∀ k ∈ s, (d k).eval 1 = ((2 * k : ℕ) : ℤ) := by
    intro k _
    simp [d, eval_polyQInt, qInt_one_left]
  have hdNeQ : ∀ k ∈ s, (((2 * k : ℕ) : ℚ)) ≠ 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdNeRF : ∀ k ∈ s, algebraMap ℤ[X] ℤ⟮X⟯ (d k) ≠ 0 := by
    intro k hk
    refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
    have hev := congrArg (Polynomial.eval (1 : ℤ)) h0
    rw [hdEval k hk, Polynomial.eval_zero] at hev
    rw [Finset.mem_Icc] at hk
    omega
  have hF₂Eval : F₂.eval 1 = ((∏ k ∈ s, (2 * k) : ℕ) : ℤ) := by
    simp only [F₂, Polynomial.eval_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl hdEval
  have hF₂EvalNe : F₂.eval 1 ≠ 0 := by
    rw [hF₂Eval]
    refine Int.natCast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk; omega
  have hCopF₂ : (F₂.eval 1).natAbs.Coprime p := by
    rw [hF₂Eval, Int.natAbs_natCast]
    refine Nat.Coprime.prod_left fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hLHS_RF : algebraMap ℤ[X] ℤ⟮X⟯ F₁ / algebraMap ℤ[X] ℤ⟮X⟯ F₂ =
      ∑ k ∈ Finset.Icc 1 (p / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) := by
    rw [hpDiv]
    simp only [F₁, F₂, map_sum, map_prod, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hprodErase : (∏ j ∈ s, algebraMap ℤ[X] ℤ⟮X⟯ (d j)) =
        algebraMap ℤ[X] ℤ⟮X⟯ (d k) * ∏ j ∈ s.erase k, algebraMap ℤ[X] ℤ⟮X⟯ (d j) :=
      (Finset.mul_prod_erase s (fun j ↦ algebraMap ℤ[X] ℤ⟮X⟯ (d j)) hk).symm
    have hprodNe : (∏ j ∈ s.erase k, algebraMap ℤ[X] ℤ⟮X⟯ (d j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hdNeRF j (Finset.mem_of_mem_erase hj)
    have hqIntNe : algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) ≠ 0 := by
      rw [Finset.mem_Icc] at hk
      exact RatFunc.algebraMap_ne_zero (isRegular_polyQInt ℤ (by omega : 0 < 2 * k)).ne_zero
    have hXNe : (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1)) ≠ 0 :=
      pow_ne_zero _ (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
    rw [hprodErase, map_mul, map_prod, mul_div_mul_right _ _ hprodNe]
    simp only [d, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [zpow_neg, zpow_natCast]
    field_simp [hXNe, hqIntNe]
  obtain ⟨r, hr⟩ := exists_polyPentagonalResidue_prime_ge_five hp hp5
  let G₁ : ℤ[X] := (1 - Polynomial.X) * qInt (Polynomial.X ^ p) r
  have hRHS_RF : algebraMap ℤ[X] ℤ⟮X⟯ G₁ / algebraMap ℤ[X] ℤ⟮X⟯ (1 : ℤ[X]) =
      (1 - (RatFunc.X : ℤ⟮X⟯)) *
        (1 - algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ p)) /
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ p) := by
    have h1p : (1 - (RatFunc.X : ℤ⟮X⟯) ^ p) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hp.pos
    have hqInt : (1 - (RatFunc.X : ℤ⟮X⟯) ^ p) *
          algebraMap ℤ[X] ℤ⟮X⟯ (qInt (Polynomial.X ^ p) r) =
        1 - (RatFunc.X : ℤ⟮X⟯) ^ (r * p) := by
      rw [map_qInt, map_pow, RatFunc.algebraMap_X, one_sub_mul_qInt, ← pow_mul, mul_comm p r]
    rw [map_one, div_one, hr, map_pow, RatFunc.algebraMap_X]
    simp only [G₁, map_mul, map_sub, map_one, RatFunc.algebraMap_X]
    rw [eq_div_iff h1p, mul_assoc, mul_comm (algebraMap ℤ[X] ℤ⟮X⟯ (qInt (Polynomial.X ^ p) r)),
      hqInt]
  have hcongRF : RatFunc.QModEq (Polynomial.cyclotomic p ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ F₁ / algebraMap ℤ[X] ℤ⟮X⟯ F₂)
      (algebraMap ℤ[X] ℤ⟮X⟯ G₁ / algebraMap ℤ[X] ℤ⟮X⟯ (1 : ℤ[X])) := by
    rw [hLHS_RF, hRHS_RF]
    exact qModEq_sum_central_polyQBinom_div_polyQInt hp.pos
  have hMP : (p : ℤ) ∣ (Polynomial.cyclotomic p ℤ).eval 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.cyclotomic_prime]
    simp
  have hrat := RatFunc.qModEq_eval_one_rat hcongRF hF₂EvalNe (by simp) hCopF₂ (by simp) hMP
  have hLHS_Q : (((F₁.eval 1 : ℤ) : ℚ) / ((F₂.eval 1 : ℤ) : ℚ)) =
      ∑ k ∈ s, (Nat.choose (2 * k) k : ℚ) / ((2 * k : ℕ) : ℚ) := by
    have hF₁Eval : F₁.eval 1 =
        ∑ k ∈ s, (Nat.choose (2 * k) k : ℤ) * ∏ j ∈ s.erase k, ((2 * j : ℕ) : ℤ) := by
      change Polynomial.evalRingHom (1 : ℤ) F₁ = _
      simp only [F₁, map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [polyQBinom_eval_one]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ hdEval j (Finset.mem_of_mem_erase hj)
    rw [hF₁Eval, hF₂Eval, Int.cast_sum, Int.cast_natCast, Nat.cast_prod, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hprodErase : (∏ j ∈ s, ((2 * j : ℕ) : ℚ)) =
        ((2 * k : ℕ) : ℚ) * ∏ j ∈ s.erase k, ((2 * j : ℕ) : ℚ) :=
      (Finset.mul_prod_erase s (fun j ↦ ((2 * j : ℕ) : ℚ)) hk).symm
    have hprodNe : (∏ j ∈ s.erase k, ((2 * j : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hdNeQ j (Finset.mem_of_mem_erase hj)
    simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [hprodErase, mul_div_mul_right _ _ hprodNe]
  have hRHS_Q : (((G₁.eval 1 : ℤ) : ℚ) / (((1 : ℤ[X]).eval 1 : ℤ) : ℚ)) = 0 := by
    simp [G₁]
  rw [hLHS_Q, hRHS_Q] at hrat
  have hmul2 := hrat.mul_left (Rat.isModIntegral_natCast p 2)
  have hsum2 : ((2 : ℕ) : ℚ) * ∑ k ∈ s, (Nat.choose (2 * k) k : ℚ) / ((2 * k : ℕ) : ℚ) =
      ∑ k ∈ s, (Nat.choose (2 * k) k : ℚ) / (k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hkQ]
  rw [hsum2, mul_zero] at hmul2
  exact hmul2

end CentralQBinomialCongruence

section CentralQTrinomialCongruence

open scoped Polynomial RatFunc

/-- Congruence modulo $\Phi_n(X)^2$ for central $q$-trinomial coefficients $\binom{n}{0}_X$ in
$\mathbb{Z}(X)$ for all $n \ge 1$. -/
theorem qModEq_polyQTrinom_zero_cyclotomic_sq {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ n 0))
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have htri : algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ n 0) =
      1 + ∑ k ∈ Finset.Icc 1 (n / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n k) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) := by
    have h := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) (polyQTrinom_zero_right_eq_one_add_sum_Icc ℤ n)
    simpa [RatFunc.algebraMap_X] using h
  have hcongSum : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n k) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k))
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ((-1 : ℤ⟮X⟯) ^ k *
          (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k))) := by
    refine RatFunc.QModEq.sum (Finset.Icc 1 (n / 2)) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkn : k < n := by omega
    have hlocL : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 2)
        ((RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2)) := by
      rw [← RatFunc.algebraMap_X, ← map_pow]
      exact RatFunc.isQLocalAt_algebraMap _ _
    have hlocR : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 2)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) :=
      RatFunc.isQLocalAt_algebraMap _ _
    have hterm := ((qModEq_polyQBinom_sub_cyclotomic_sq hk.1 hkn).mul_left hlocL).mul_right hlocR
    have hexp : ((k ^ 2 : ℕ) : ℤ) + -((k * (k + 1) / 2 : ℕ) : ℤ) =
        ((k * (k - 1) / 2 : ℕ) : ℤ) := by
      have hd1 := two_dvd_tri_self k
      have hd2 := two_dvd_mul_pred_self k
      have hsq : 2 * k ^ 2 = k * (k + 1) + k * (k - 1) := by
        cases k with | zero => simp | succ r => simp; ring
      omega
    have hR : (RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2) * ((-1 : ℤ⟮X⟯) ^ k *
            (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ((-1 : ℤ⟮X⟯) ^ k *
          (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
      have hx : (RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2) *
            (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) =
          (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) := by
        rw [← zpow_natCast (RatFunc.X : ℤ⟮X⟯), ← zpow_add₀ hX0, hexp, zpow_natCast]
      calc _ = (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * ((-1 : ℤ⟮X⟯) ^ k *
              ((RatFunc.X : ℤ⟮X⟯) ^ (k ^ 2) *
                (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ))) /
              (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by ring
        _ = _ := by rw [hx]
    exact hterm.congr rfl hR
  have hRHS := one_add_one_sub_pow_sum_eq_ite n
  rw [ite_eq_right hn.ne'] at hRHS
  refine ((RatFunc.qModEq_refl ((Polynomial.cyclotomic n ℤ) ^ 2) 1).add hcongSum).congr
    htri.symm ?_
  rw [← Finset.mul_sum, hRHS]

/-- Polynomial divisibility $\Phi_n(X)^2 \mid \binom{n}{0}_X - \mathcal{R}_n(X)$ in
$\mathbb{Z}[X]$ for all $n \ge 1$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_zero_sub {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ) ^ 2 ∣ polyQTrinom ℤ n 0 - polyPentagonalResidue ℤ n :=
  RatFunc.qModEq_algebraMap_iff.mp (qModEq_polyQTrinom_zero_cyclotomic_sq hn)

/-- Rational congruence modulo $\Phi_{3m}(X)^2$ for $\binom{3m}{0}_X$ ($m \ge 1$). -/
theorem qModEq_polyQTrinom_zero_three_mul {m : ℕ} (hm : 1 ≤ m) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (3 * m) 0))
      ((-1 : ℤ⟮X⟯) ^ m * (1 + (RatFunc.X : ℤ⟮X⟯) ^ m) *
        (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2)) := by
  simpa [polyPentagonalResidue_three_mul, RatFunc.algebraMap_X] using
    qModEq_polyQTrinom_zero_cyclotomic_sq (by omega : 0 < 3 * m)

/-- Rational congruence modulo $\Phi_{3m + 1}(X)^2$ for $\binom{3m + 1}{0}_X$. -/
theorem qModEq_polyQTrinom_zero_three_mul_add_one (m : ℕ) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m + 1) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (3 * m + 1) 0))
      ((-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m + 1) / 2)) := by
  simpa [polyPentagonalResidue_three_mul_add_one, RatFunc.algebraMap_X] using
    qModEq_polyQTrinom_zero_cyclotomic_sq (by omega : 0 < 3 * m + 1)

/-- Rational congruence modulo $\Phi_{3m - 1}(X)^2$ for $\binom{3m - 1}{0}_X$ ($m \ge 1$). -/
theorem qModEq_polyQTrinom_zero_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m - 1) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (3 * m - 1) 0))
      ((-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2)) := by
  simpa [polyPentagonalResidue_three_mul_sub_one ℤ hm, RatFunc.algebraMap_X] using
    qModEq_polyQTrinom_zero_cyclotomic_sq (by omega : 0 < 3 * m - 1)

/-- Polynomial divisibility modulo $\Phi_{3m}(X)^2$ for $\binom{3m}{0}_X$ ($m \ge 1$). -/
theorem cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.cyclotomic (3 * m) ℤ) ^ 2 ∣
      polyQTrinom ℤ (3 * m) 0 -
        (-1 : ℤ[X]) ^ m * (1 + Polynomial.X ^ m) * Polynomial.X ^ (m * (3 * m - 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul] using
    cyclotomic_sq_dvd_polyQTrinom_zero_sub (by omega : 0 < 3 * m)

/-- Polynomial divisibility modulo $\Phi_{3m + 1}(X)^2$ for $\binom{3m + 1}{0}_X$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul_add_one (m : ℕ) :
    (Polynomial.cyclotomic (3 * m + 1) ℤ) ^ 2 ∣
      polyQTrinom ℤ (3 * m + 1) 0 -
        (-1 : ℤ[X]) ^ m * Polynomial.X ^ (m * (3 * m + 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul_add_one] using
    cyclotomic_sq_dvd_polyQTrinom_zero_sub (by omega : 0 < 3 * m + 1)

/-- Polynomial divisibility modulo $\Phi_{3m - 1}(X)^2$ for $\binom{3m - 1}{0}_X$ ($m \ge 1$). -/
theorem cyclotomic_sq_dvd_polyQTrinom_zero_sub_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.cyclotomic (3 * m - 1) ℤ) ^ 2 ∣
      polyQTrinom ℤ (3 * m - 1) 0 -
        (-1 : ℤ[X]) ^ m * Polynomial.X ^ (m * (3 * m - 1) / 2) := by
  simpa [polyPentagonalResidue_three_mul_sub_one ℤ hm] using
    cyclotomic_sq_dvd_polyQTrinom_zero_sub (by omega : 0 < 3 * m - 1)

end CentralQTrinomialCongruence

section Benchmarks

open scoped Polynomial

/-- Concrete intended-domain factorization in the $n = 3m$ branch at $n = 3$:
$\binom{3}{0}_X - \mathcal{R}_3(X) = \Phi_3(X)^2$. -/
theorem polyQTrinom_three_zero_sub_pentagonalResidue :
    polyQTrinom ℤ 3 0 - polyPentagonalResidue ℤ 3 = (Polynomial.cyclotomic 3 ℤ) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hres3 : polyPentagonalResidue ℤ 3 = -Polynomial.X - Polynomial.X ^ 2 := by
    rw [show (3 : ℕ) = 3 * 1 from rfl, polyPentagonalResidue_three_mul]
    ring
  rw [polyQTrinom_three_zero, hres3, Polynomial.cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private lemma polyQBinom_four_one_eq :
    polyQBinom ℤ 4 1 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_zero]
  ring

private lemma polyQBinom_four_two_eq :
    polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [polyQBinom_def, qBinom_succ_succ, qBinom_succ_succ, qBinom_self, qBinom_one_right,
    qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_zero, qInt_succ, qInt_succ,
    qInt_zero]
  ring

/-- Concrete intended-domain factorization in the $n = 3m + 1$ branch at $n = 4$:
$\binom{4}{0}_X - \mathcal{R}_4(X) = \Phi_4(X)^2 (1 + X + X^2 + X^3 + X^4)$. -/
theorem polyQTrinom_four_zero_sub_pentagonalResidue :
    polyQTrinom ℤ 4 0 - polyPentagonalResidue ℤ 4 =
      (Polynomial.cyclotomic 4 ℤ) ^ 2 *
        (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
  have hcyc4 : Polynomial.cyclotomic 4 ℤ = Polynomial.X ^ 2 + 1 := by
    have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 4) ℤ
    rw [show (4 : ℕ).divisors = {1, 2, 4} from by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Polynomial.cyclotomic_one, Polynomial.cyclotomic_two] at hprod
    have hne : (Polynomial.X - 1 : ℤ[X]) * (Polynomial.X + 1) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (0 : ℤ)) h0
      simp at hev
    apply mul_left_cancel₀ hne
    rw [mul_assoc, hprod]
    ring
  have hbin31 : polyQBinom ℤ 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_zero]
    ring
  have hbin22 : polyQBinom ℤ 2 2 = 1 := by
    rw [polyQBinom_def, qBinom_self]
  have htri4 : polyQTrinom ℤ 4 0 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 +
        3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    rw [polyQTrinom_zero_right_eq_one_add_sum_Icc, show (4 : ℕ) / 2 = 2 from rfl,
      show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
      one_pow, pow_one, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      polyQBinom_four_one_eq, hbin31, polyQBinom_four_two_eq, hbin22]
    ring
  have hres4 : polyPentagonalResidue ℤ 4 = -Polynomial.X ^ 2 := by
    rw [show (4 : ℕ) = 3 * 1 + 1 from rfl, polyPentagonalResidue_three_mul_add_one]
    norm_num
  rw [htri4, hres4, hcyc4]
  ring

/-- Concrete intended-domain factorization in the $n = 3m - 1$ branch at $n = 5$:
$\binom{5}{0}_X - \mathcal{R}_5(X) = \Phi_5(X)^2 (1 - X + X^2 + X^4)$. -/
theorem polyQTrinom_five_zero_sub_pentagonalResidue :
    polyQTrinom ℤ 5 0 - polyPentagonalResidue ℤ 5 =
      (Polynomial.cyclotomic 5 ℤ) ^ 2 *
        (1 - Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hbin51 : polyQBinom ℤ 5 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_succ,
      qInt_zero]
    ring
  have hbin52 : polyQBinom ℤ 5 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [polyQBinom_def, qBinom_succ_succ, ← polyQBinom_def, polyQBinom_four_two_eq,
      ← polyQBinom_def, polyQBinom_four_one_eq]
    ring
  have hbin32 : polyQBinom ℤ 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [polyQBinom_def, show (2 : ℕ) = 3 - 1 from rfl,
      qBinom_sub_self (Polynomial.X : ℤ[X]) (by decide : 1 ≤ 3),
      qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_zero]
    ring
  have htri5 : polyQTrinom ℤ 5 0 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 +
        6 * Polynomial.X ^ 5 + 7 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 +
        7 * Polynomial.X ^ 8 + 5 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 10 +
        2 * Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
    rw [polyQTrinom_zero_right_eq_one_add_sum_Icc, show (5 : ℕ) / 2 = 2 from rfl,
      show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
      one_pow, pow_one, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
      hbin51, polyQBinom_four_one_eq, hbin52, hbin32]
    ring
  have hres5 : polyPentagonalResidue ℤ 5 = Polynomial.X ^ 5 := by
    rw [show (5 : ℕ) = 3 * 2 - 1 from rfl,
      polyPentagonalResidue_three_mul_sub_one ℤ (by decide : 1 ≤ 2)]
    norm_num
  rw [htri5, hres5, Polynomial.cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

/-- Sharpness witness at $n = 2$: $\Phi_2(X)^3$ does not divide
$\binom{2}{0}_X - \mathcal{R}_2(X) = (1 + X)^2 = \Phi_2(X)^2$. -/
theorem not_cyclotomic_two_cube_dvd_polyQTrinom_two_zero_sub :
    ¬ ((Polynomial.cyclotomic 2 ℤ) ^ 3 ∣ polyQTrinom ℤ 2 0 - polyPentagonalResidue ℤ 2) := by
  have hdiff : polyQTrinom ℤ 2 0 - polyPentagonalResidue ℤ 2 = (Polynomial.X + 1) ^ 2 := by
    rw [polyQTrinom_two_zero, show (2 : ℕ) = 3 * 1 - 1 from rfl,
      polyPentagonalResidue_three_mul_sub_one ℤ (by decide : 1 ≤ 1)]
    ring
  rw [hdiff, Polynomial.cyclotomic_two]
  intro hdvd
  have hne : ((Polynomial.X + 1 : ℤ[X]) ^ 2) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℤ)) h0
    simp at hev
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  have hmon : (Polynomial.X + 1 : ℤ[X]).Monic := by
    rw [← map_one (Polynomial.C : ℤ →+* ℤ[X])]
    exact Polynomial.monic_X_add_C 1
  rw [hmon.natDegree_pow 3, hmon.natDegree_pow 2, ← map_one (Polynomial.C : ℤ →+* ℤ[X]),
    Polynomial.natDegree_X_add_C] at hdeg
  omega

end Benchmarks

end Papers.arxiv_2106_13613
