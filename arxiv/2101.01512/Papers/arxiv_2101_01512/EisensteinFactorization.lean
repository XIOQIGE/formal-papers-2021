module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2101_01512.EisensteinRing

/-!
# Unique Factorization of Fixed-Norm Eisenstein Integers

Formalizes $\Pi_1$, $\Pi_2$, canonical split primes $x_p$, the exponent box $\mathcal{V}_n$, the
products $x_{\underline{j}}$ and $q_n$, norm solvability, and unique factorization of fixed-norm
elements in $\mathbb{Z}[\omega]$ under standard Lean axioms for Section 4 (,
lines 1058--1137) of Brunat--Nath (arXiv:2101.01512).

## Main declarations

* `primesModThreeOne`, `primesModThreeTwo`, `prime_mem_one_or_two_of_ne_three`, `splitPrime`,
  `prime_splitPrime`, `eisensteinNorm_splitPrime`, `splitPrime_mul_star`,
  `not_associated_splitPrime_star`, `not_associated_splitPrime_of_ne`.
* `exponentBoxOf`, `exponentBox`, `exponentBoxOfEquivPiFin`, `instFiniteExponentBox`,
  `natCard_exponentBoxOf`, `natCard_exponentBox`, `natCard_exponentBox_eq_finprod`.
* `xElemOf`, `xElem`, `qNatOf`, `qNat`, `xElemOf_eq_prod`, `qNatOf_eq_prod`,
  `eisensteinNorm_xElemOf_mul_qNatOf`.
* `exists_eisensteinNorm_eq_iff`, `exists_eisensteinNorm_eq_three_mul_add_one_iff`,
  `eisensteinNorm_eq_iff_existsUnique`, `eisensteinNorm_eq_three_mul_add_one_iff_existsUnique`.
* `erratum_unedited_yElem_two`, `not_forall_exponentBox_two_xElem_mul_qNat`.

## Source correspondence

* `3cores-brunat-nath.tex`, Section 4:
  * Lines 1058--1085 (, , ) and Remark 4.3: `primesModThreeOne`, `primesModThreeTwo`,
    `splitPrime`, `exponentBox`,
    `natCard_exponentBox_eq_finprod`, `xElem`, `qNat`.
  * Lines 1098--1137 (, ):
    `exists_eisensteinNorm_eq_three_mul_add_one_iff`,
    `eisensteinNorm_eq_three_mul_add_one_iff_existsUnique`.

## Formalization Notes

* In Theorem 4.1 (, lines 1086--1090), $y_{\underline{j}} =
  \frac{1}{2}(u_{\underline{j}} + v_{\underline{j}} i\sqrt{3})$ with $u_{\underline{j}} \equiv
  v_{\underline{j}} \equiv 1 \pmod 3$ omits the unit factor $\xi \in \mathbb{Z}[\omega]^\times$
  from the proof (lines 1147--1149); see `erratum_unedited_yElem_two` and
  `not_forall_exponentBox_two_xElem_mul_qNat` at $n = 2$ ($3n + 1 = 7$).
-/

public section

namespace Papers.arxiv_2101_01512

open EisensteinInt Finset Function

/-! ### Prime classes $\Pi_1$, $\Pi_2$ and canonical split primes -/

/-- The set $\Pi_1$ of rational primes congruent to $1$ modulo $3$. -/
def primesModThreeOne : Set ℕ := {p | p.Prime ∧ p % 3 = 1}
theorem primesModThreeOne_def : primesModThreeOne = {p | p.Prime ∧ p % 3 = 1} := (rfl)
@[simp, grind =] theorem mem_primesModThreeOne_iff {p : ℕ} :
    p ∈ primesModThreeOne ↔ p.Prime ∧ p % 3 = 1 := by rfl

/-- The set $\Pi_2$ of rational primes congruent to $2$ modulo $3$. -/
def primesModThreeTwo : Set ℕ := {p | p.Prime ∧ p % 3 = 2}
theorem primesModThreeTwo_def : primesModThreeTwo = {p | p.Prime ∧ p % 3 = 2} := (rfl)
@[simp, grind =] theorem mem_primesModThreeTwo_iff {p : ℕ} :
    p ∈ primesModThreeTwo ↔ p.Prime ∧ p % 3 = 2 := by rfl

/-- The prime sets $\Pi_1$ and $\Pi_2$ are disjoint. -/
theorem disjoint_primesModThreeOne_primesModThreeTwo :
    Disjoint primesModThreeOne primesModThreeTwo :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega

/-- Every rational prime $p \neq 3$ belongs to either $\Pi_1$ or $\Pi_2$. -/
theorem prime_mem_one_or_two_of_ne_three {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    p ∈ primesModThreeOne ∨ p ∈ primesModThreeTwo := by
  have h0 : p % 3 ≠ 0 := fun h ↦ by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | rfl <;> omega
  exact (by omega : p % 3 = 1 ∨ p % 3 = 2).imp (⟨hp, ·⟩) (⟨hp, ·⟩)

/-- Canonical choice of an Eisenstein prime $x_p \in \mathbb{Z}[\omega]$ of norm $p$ for each
$p \in \Pi_1$. -/
noncomputable def splitPrime (p : primesModThreeOne) : EisensteinInt :=
  Classical.choose (exists_prime_eisensteinNorm_eq_of_mod_three_eq_one p.2.1 p.2.2)

/-- For every $p \in \Pi_1$, `splitPrime p` is prime in `EisensteinInt`. -/
theorem prime_splitPrime (p : primesModThreeOne) : Prime (splitPrime p) :=
  (Classical.choose_spec (exists_prime_eisensteinNorm_eq_of_mod_three_eq_one p.2.1 p.2.2)).1

@[scoped simp] theorem eisensteinNorm_splitPrime (p : primesModThreeOne) :
    (splitPrime p).eisensteinNorm = p.1 :=
  (Classical.choose_spec (exists_prime_eisensteinNorm_eq_of_mod_three_eq_one p.2.1 p.2.2)).2.1

/-- For every $p \in \Pi_1$, `splitPrime p` is nonzero. -/
theorem splitPrime_ne_zero (p : primesModThreeOne) : splitPrime p ≠ 0 :=
  (prime_splitPrime p).ne_zero

/-- For every $p \in \Pi_1$, `star (splitPrime p)` is prime in `EisensteinInt`. -/
theorem prime_star_splitPrime (p : primesModThreeOne) : Prime (star (splitPrime p)) :=
  prime_star_iff.mpr (prime_splitPrime p)

/-- Factorization $x_p \overline{x_p} = p$ in `EisensteinInt` for $p \in \Pi_1$. -/
theorem splitPrime_mul_star (p : primesModThreeOne) :
    splitPrime p * star (splitPrime p) = (p.1 : EisensteinInt) := by
  rw [mul_star_eq_eisensteinNorm, eisensteinNorm_splitPrime, Int.cast_natCast]

/-- For $p \in \Pi_1$, `splitPrime p` is not associated to its conjugate `star (splitPrime p)`. -/
theorem not_associated_splitPrime_star (p : primesModThreeOne) :
    ¬ Associated (splitPrime p) (star (splitPrime p)) :=
  (Classical.choose_spec (exists_prime_eisensteinNorm_eq_of_mod_three_eq_one p.2.1 p.2.2)).2.2

/-- `splitPrime p` does not divide its conjugate `star (splitPrime p)`. -/
theorem not_splitPrime_dvd_star (p : primesModThreeOne) : ¬ splitPrime p ∣ star (splitPrime p) := by
  rintro ⟨c, hc⟩; have hn := congrArg eisensteinNorm hc
  rw [eisensteinNorm_star, eisensteinNorm_mul, eisensteinNorm_splitPrime] at hn
  have hp0 : (0 : ℤ) < p.1 := Nat.cast_pos.mpr p.2.1.pos
  obtain ⟨u, rfl⟩ := (isUnit_iff_eisensteinNorm_eq_one c).mpr (by nlinarith)
  exact not_associated_splitPrime_star p ⟨u, hc.symm⟩

/-- `star (splitPrime p)` does not divide `splitPrime p`. -/
theorem not_star_dvd_splitPrime (p : primesModThreeOne) : ¬ star (splitPrime p) ∣ splitPrime p :=
  fun ⟨c, hc⟩ ↦ not_splitPrime_dvd_star p ⟨star c, by simpa [mul_comm] using congrArg star hc⟩

/-- For $p \neq q$ in $\Pi_1$, `splitPrime p` does not divide `splitPrime q`. -/
theorem not_splitPrime_dvd_of_ne {p q : primesModThreeOne} (hpq : p ≠ q) :
    ¬ splitPrime p ∣ splitPrime q := fun hd ↦ by
  have hn := eisensteinNorm_dvd_eisensteinNorm_of_dvd hd
  rw [eisensteinNorm_splitPrime, eisensteinNorm_splitPrime, Int.natCast_dvd_natCast] at hn
  exact ((Nat.dvd_prime q.2.1).mp hn).elim p.2.1.ne_one (hpq ∘ Subtype.ext)

/-- For $p \neq q$ in $\Pi_1$, `splitPrime p` does not divide `star (splitPrime q)`. -/
theorem not_splitPrime_dvd_star_of_ne {p q : primesModThreeOne} (hpq : p ≠ q) :
    ¬ splitPrime p ∣ star (splitPrime q) := fun hd ↦ by
  have hn := eisensteinNorm_dvd_eisensteinNorm_of_dvd hd
  rw [eisensteinNorm_splitPrime, eisensteinNorm_star, eisensteinNorm_splitPrime,
    Int.natCast_dvd_natCast] at hn
  exact ((Nat.dvd_prime q.2.1).mp hn).elim p.2.1.ne_one (hpq ∘ Subtype.ext)

/-- Distinct primes $p \neq q$ in $\Pi_1$ give non-associated `splitPrime`s. -/
theorem not_associated_splitPrime_of_ne {p q : primesModThreeOne} (hpq : p ≠ q) :
    ¬ Associated (splitPrime p) (splitPrime q) := fun h ↦ not_splitPrime_dvd_of_ne hpq h.dvd

/-- Distinct $p \neq q$ in $\Pi_1$ have `splitPrime p` non-associated to `star (splitPrime q)`. -/
theorem not_associated_splitPrime_star_of_ne {p q : primesModThreeOne} (hpq : p ≠ q) :
    ¬ Associated (splitPrime p) (star (splitPrime q)) := fun h ↦
  not_splitPrime_dvd_star_of_ne hpq h.dvd

/-- No `splitPrime p` ($p \in \Pi_1$) is associated to an inert prime $r \in \Pi_2$. -/
theorem not_associated_splitPrime_inert (p : primesModThreeOne) (r : primesModThreeTwo) :
    ¬ Associated (splitPrime p) (r.1 : EisensteinInt) := by
  rintro ⟨u, hu⟩; have hn := congrArg eisensteinNorm hu
  rw [eisensteinNorm_mul, eisensteinNorm_splitPrime, eisensteinNorm_natCast,
    (isUnit_iff_eisensteinNorm_eq_one _).mp u.isUnit, mul_one, ← Nat.cast_pow] at hn
  exact p.2.1.not_isSquare ⟨r.1, by rw [← sq]; exact Int.ofNat.inj hn⟩

/-- If $p \in \Pi_1$ does not divide $k \in \mathbb{N}$, then `splitPrime p` does not divide `k`. -/
theorem not_splitPrime_dvd_natCast_of_not_dvd {p : primesModThreeOne} {k : ℕ} (hk : ¬ p.1 ∣ k) :
    ¬ splitPrime p ∣ (k : EisensteinInt) := fun hdvd ↦ by
  have hn := eisensteinNorm_dvd_eisensteinNorm_of_dvd hdvd
  rw [eisensteinNorm_splitPrime, eisensteinNorm_natCast, ← Nat.cast_pow] at hn
  exact hk (p.2.1.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hn))

/-! ### Prime factor finsets, exponent box $\mathcal{V}_n$, $x_{\underline{j}}$, and $q_n$ -/

private theorem padicValNat_eq_factorization {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m = m.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def m hp]

private theorem padicValNat_eq_zero_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) :
    padicValNat p m = 0 := by
  rw [padicValNat_eq_factorization hp, Nat.factorization_eq_zero_of_not_dvd h]

private theorem padicValNat_prime_mul_self {p m' : ℕ} (hp : p.Prime) (hm' : m' ≠ 0) :
    padicValNat p (p * m') = 1 + padicValNat p m' := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
    Nat.factorization_mul hp.ne_zero hm', Finsupp.coe_add, Pi.add_apply, hp.factorization_self]

private theorem padicValNat_prime_mul_of_ne {p q m' : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hm' : m' ≠ 0) : padicValNat q (p * m') = padicValNat q m' := by
  have hndvd : ¬ q ∣ p := fun hd ↦ ((Nat.dvd_prime hp).mp hd).elim hq.ne_one (hne ·)
  rw [padicValNat_eq_factorization hq, padicValNat_eq_factorization hq,
    Nat.factorization_mul hp.ne_zero hm', Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]

/-- Prime factors of $m$ congruent to $1$ modulo $3$. -/
def primeFactorsModOne (m : ℕ) : Finset ℕ := m.primeFactors.filter (· % 3 = 1)
theorem primeFactorsModOne_def (m : ℕ) :
    primeFactorsModOne m = m.primeFactors.filter (· % 3 = 1) := (rfl)
@[simp, grind =] theorem mem_primeFactorsModOne_iff {m p : ℕ} :
    p ∈ primeFactorsModOne m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ p % 3 = 1 := by
  simp [primeFactorsModOne_def, Nat.mem_primeFactors, and_assoc]

/-- Prime factors of $m$ congruent to $2$ modulo $3$. -/
def primeFactorsModTwo (m : ℕ) : Finset ℕ := m.primeFactors.filter (· % 3 = 2)
theorem primeFactorsModTwo_def (m : ℕ) :
    primeFactorsModTwo m = m.primeFactors.filter (· % 3 = 2) := (rfl)
@[simp, grind =] theorem mem_primeFactorsModTwo_iff {m p : ℕ} :
    p ∈ primeFactorsModTwo m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ p % 3 = 2 := by
  simp [primeFactorsModTwo_def, Nat.mem_primeFactors, and_assoc]

/-- Finset of primes in $\Pi_1$ dividing $m$. -/
def splitFactorFinset (m : ℕ) : Finset primesModThreeOne :=
  Finset.map ⟨fun p : primeFactorsModOne m ↦
    ⟨p.1, (mem_primeFactorsModOne_iff.mp p.2).1, (mem_primeFactorsModOne_iff.mp p.2).2.2.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : primesModThreeOne ↦ z.1) h)⟩
    (primeFactorsModOne m).attach

@[simp, grind =] theorem mem_splitFactorFinset_iff {m : ℕ} {p : primesModThreeOne} :
    p ∈ splitFactorFinset m ↔ p.1 ∈ primeFactorsModOne m := by
  rw [splitFactorFinset, Finset.mem_map]
  exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p.1, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩

private theorem prod_splitFactorFinset {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ p ∈ splitFactorFinset m, g p.1 = ∏ p ∈ primeFactorsModOne m, g p := by
  rw [splitFactorFinset, Finset.prod_map]; exact Finset.prod_attach (primeFactorsModOne m) g

/-- Finset of primes in $\Pi_2$ dividing $m$. -/
def inertFactorFinset (m : ℕ) : Finset primesModThreeTwo :=
  Finset.map ⟨fun p : primeFactorsModTwo m ↦
    ⟨p.1, (mem_primeFactorsModTwo_iff.mp p.2).1, (mem_primeFactorsModTwo_iff.mp p.2).2.2.2⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : primesModThreeTwo ↦ z.1) h)⟩
    (primeFactorsModTwo m).attach

@[simp, grind =] theorem mem_inertFactorFinset_iff {m : ℕ} {p : primesModThreeTwo} :
    p ∈ inertFactorFinset m ↔ p.1 ∈ primeFactorsModTwo m := by
  rw [inertFactorFinset, Finset.mem_map]
  exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p.1, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩

private theorem prod_inertFactorFinset {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ p ∈ inertFactorFinset m, g p.1 = ∏ p ∈ primeFactorsModTwo m, g p := by
  rw [inertFactorFinset, Finset.prod_map]; exact Finset.prod_attach (primeFactorsModTwo m) g

private theorem padicValNat_eq_zero_of_not_mem_modOne {m : ℕ} (hm : m ≠ 0)
    {p : primesModThreeOne} (hp : p.1 ∉ primeFactorsModOne m) : padicValNat p.1 m = 0 :=
  padicValNat_eq_zero_of_not_dvd p.2.1 fun hdvd ↦
    hp (mem_primeFactorsModOne_iff.mpr ⟨p.2.1, hdvd, hm, p.2.2⟩)

private theorem padicValNat_eq_zero_of_not_mem_modTwo {m : ℕ} (hm : m ≠ 0)
    {p : primesModThreeTwo} (hp : p.1 ∉ primeFactorsModTwo m) : padicValNat p.1 m = 0 :=
  padicValNat_eq_zero_of_not_dvd p.2.1 fun hdvd ↦
    hp (mem_primeFactorsModTwo_iff.mpr ⟨p.2.1, hdvd, hm, p.2.2⟩)

/-- The exponent box $\{j : \Pi_1 \to \mathbb{N} \mid \forall p \in \Pi_1,\, j_p \le \nu_p(m)\}$. -/
def exponentBoxOf (m : ℕ) : Set (primesModThreeOne → ℕ) :=
  {j | ∀ p : primesModThreeOne, j p ≤ padicValNat p.1 m}
theorem exponentBoxOf_def (m : ℕ) :
    exponentBoxOf m = {j | ∀ p : primesModThreeOne, j p ≤ padicValNat p.1 m} := (rfl)
@[simp, grind =] theorem mem_exponentBoxOf_iff {m : ℕ} {j : primesModThreeOne → ℕ} :
    j ∈ exponentBoxOf m ↔ ∀ p : primesModThreeOne, j p ≤ padicValNat p.1 m := by rfl

/-- The exponent box $\mathcal{V}_n = \prod_{p \in \Pi_1} \{0 \le j_p \le \nu_p(3n + 1)\}$. -/
abbrev exponentBox (n : ℕ) : Set (primesModThreeOne → ℕ) := exponentBoxOf (3 * n + 1)

/-- Equivalence between `exponentBoxOf m` ($m \neq 0$) and
$\prod_{p \in \mathrm{primeFactorsModOne}(m)} \mathrm{Fin}(\nu_p(m) + 1)$. -/
def exponentBoxOfEquivPiFin {m : ℕ} (hm : m ≠ 0) :
    exponentBoxOf m ≃ ∀ p : primeFactorsModOne m, Fin (padicValNat p.1 m + 1) where
  toFun j p :=
    have hp := mem_primeFactorsModOne_iff.mp p.2
    ⟨j.1 ⟨p.1, hp.1, hp.2.2.2⟩, Nat.lt_succ_of_le (j.2 ⟨p.1, hp.1, hp.2.2.2⟩)⟩
  invFun f := ⟨fun p ↦ if hp : p.1 ∈ primeFactorsModOne m then (f ⟨p.1, hp⟩ : ℕ) else 0, fun p ↦ by
    dsimp only; split_ifs with hp
    · exact Nat.le_of_lt_succ (f ⟨p.1, hp⟩).isLt
    · exact Nat.zero_le _⟩
  left_inv j := Subtype.ext <| funext fun p ↦ by
    dsimp only; split_ifs with hp
    · rfl
    · have h0 := padicValNat_eq_zero_of_not_mem_modOne hm hp; have hj := j.2 p; omega
  right_inv f := funext fun p ↦ Fin.ext (by simp [p.2])

/-- Scoped `Finite` instance on `exponentBoxOf m` for nonzero `m`. -/
scoped instance instFiniteExponentBoxOf (m : ℕ) [NeZero m] : Finite (exponentBoxOf m) :=
  Finite.of_equiv _ (exponentBoxOfEquivPiFin (NeZero.ne m)).symm

/-- Scoped `Finite` instance on $\mathcal{V}_n$. -/
scoped instance instFiniteExponentBox (n : ℕ) : Finite (exponentBox n) :=
  instFiniteExponentBoxOf (3 * n + 1)

/-- Cardinality of `exponentBoxOf m` ($m \neq 0$) over `primeFactorsModOne m`. -/
theorem natCard_exponentBoxOf {m : ℕ} (hm : m ≠ 0) :
    Nat.card (exponentBoxOf m) = ∏ p ∈ primeFactorsModOne m, (padicValNat p m + 1) := by
  rw [Nat.card_congr (exponentBoxOfEquivPiFin hm), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.univ_eq_attach]
  exact Finset.prod_attach (primeFactorsModOne m) (fun p ↦ padicValNat p m + 1)

/-- Cardinality of `exponentBoxOf m` ($m \neq 0$) as a `finprod` over $\Pi_1$. -/
theorem natCard_exponentBoxOf_eq_finprod {m : ℕ} (hm : m ≠ 0) :
    Nat.card (exponentBoxOf m) = ∏ᶠ p : primesModThreeOne, (padicValNat p.1 m + 1) := by
  have hsub : mulSupport (fun p : primesModThreeOne ↦ padicValNat p.1 m + 1) ⊆
      (splitFactorFinset m : Set primesModThreeOne) := fun p hp ↦ by
    rw [mem_coe, mem_splitFactorFinset_iff]; by_contra hnot
    exact hp (by dsimp only; rw [padicValNat_eq_zero_of_not_mem_modOne hm hnot, zero_add])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, natCard_exponentBoxOf hm,
    prod_splitFactorFinset m (fun p ↦ padicValNat p m + 1)]

/-- Cardinality of $\mathcal{V}_n$ over `primeFactorsModOne (3 * n + 1)`. -/
theorem natCard_exponentBox (n : ℕ) : Nat.card (exponentBox n) =
    ∏ p ∈ primeFactorsModOne (3 * n + 1), (padicValNat p (3 * n + 1) + 1) :=
  natCard_exponentBoxOf (by omega)

/-- Cardinality of $\mathcal{V}_n$ as $\prod_{p \in \Pi_1} (\nu_p(3n + 1) + 1)$. -/
theorem natCard_exponentBox_eq_finprod (n : ℕ) :
    Nat.card (exponentBox n) = ∏ᶠ p : primesModThreeOne, (padicValNat p.1 (3 * n + 1) + 1) :=
  natCard_exponentBoxOf_eq_finprod (by omega)

/-- The split-prime product $x_{\underline{j}}(m) = \prod_{p \in \Pi_1} x_p^{j_p}
\overline{x_p}^{\nu_p(m) - j_p}$ for $j \in \mathrm{exponentBoxOf}(m)$. -/
noncomputable def xElemOf (m : ℕ) (j : exponentBoxOf m) : EisensteinInt :=
  ∏ᶠ p : primesModThreeOne, splitPrime p ^ j.1 p * star (splitPrime p) ^ (padicValNat p.1 m - j.1 p)
theorem xElemOf_def (m : ℕ) (j : exponentBoxOf m) : xElemOf m j = ∏ᶠ p : primesModThreeOne,
    splitPrime p ^ j.1 p * star (splitPrime p) ^ (padicValNat p.1 m - j.1 p) := (rfl)

/-- The split-prime product $x_{\underline{j}} \in \mathbb{Z}[\omega]$ for $\underline{j} \in
\mathcal{V}_n$. -/
noncomputable abbrev xElem (n : ℕ) (j : exponentBox n) : EisensteinInt := xElemOf (3 * n + 1) j

private theorem mulSupport_xElemOf_subset {m : ℕ} (hm : m ≠ 0) (j : exponentBoxOf m) :
    mulSupport (fun p : primesModThreeOne ↦
      splitPrime p ^ j.1 p * star (splitPrime p) ^ (padicValNat p.1 m - j.1 p)) ⊆
      (splitFactorFinset m : Set primesModThreeOne) := fun p hp ↦ by
  rw [mem_coe, mem_splitFactorFinset_iff]; by_contra hnot
  have h0 := padicValNat_eq_zero_of_not_mem_modOne hm hnot; have hj := j.2 p
  exact hp (by dsimp only; rw [h0, show j.1 p = 0 by omega]; simp)

/-- Finite-product formula for `xElemOf m j` over `splitFactorFinset m` ($m \neq 0$). -/
theorem xElemOf_eq_prod {m : ℕ} (hm : m ≠ 0) (j : exponentBoxOf m) :
    xElemOf m j = ∏ p ∈ splitFactorFinset m,
      (splitPrime p ^ j.1 p * star (splitPrime p) ^ (padicValNat p.1 m - j.1 p)) := by
  rw [xElemOf_def, finprod_eq_prod_of_mulSupport_subset _ (mulSupport_xElemOf_subset hm j)]

/-- The inert-prime factor $q(m) = \prod_{p \in \Pi_2} p^{\lfloor \nu_p(m) / 2 \rfloor}$. -/
noncomputable def qNatOf (m : ℕ) : ℕ := ∏ᶠ p : primesModThreeTwo, p.1 ^ (padicValNat p.1 m / 2)
theorem qNatOf_def (m : ℕ) : qNatOf m = ∏ᶠ p : primesModThreeTwo, p.1 ^ (padicValNat p.1 m / 2) :=
  (rfl)

/-- The inert-prime factor $q_n = \prod_{p \in \Pi_2} p^{\nu_p(3n + 1) / 2}$. -/
noncomputable abbrev qNat (n : ℕ) : ℕ := qNatOf (3 * n + 1)

private theorem mulSupport_qNatOf_subset {m : ℕ} (hm : m ≠ 0) :
    mulSupport (fun p : primesModThreeTwo ↦ p.1 ^ (padicValNat p.1 m / 2)) ⊆
      (inertFactorFinset m : Set primesModThreeTwo) := fun p hp ↦ by
  rw [mem_coe, mem_inertFactorFinset_iff]; by_contra hnot
  exact hp (by dsimp only; rw [padicValNat_eq_zero_of_not_mem_modTwo hm hnot]; simp)

/-- Finite-product formula for `qNatOf m` over `primeFactorsModTwo m` ($m \neq 0$). -/
theorem qNatOf_eq_prod {m : ℕ} (hm : m ≠ 0) :
    qNatOf m = ∏ p ∈ primeFactorsModTwo m, p ^ (padicValNat p m / 2) := by
  rw [qNatOf_def, finprod_eq_prod_of_mulSupport_subset _ (mulSupport_qNatOf_subset hm),
    prod_inertFactorFinset m (fun p ↦ p ^ (padicValNat p m / 2))]

/-- For $m \neq 0$, `qNatOf m` is strictly positive. -/
theorem qNatOf_pos {m : ℕ} (hm : m ≠ 0) : 0 < qNatOf m := by
  rw [qNatOf_eq_prod hm]
  exact Finset.prod_pos fun p hp ↦ pow_pos (mem_primeFactorsModTwo_iff.mp hp).1.pos _

/-! ### Norm evaluation, existence criterion, and unique factorization -/

private theorem primeFactors_eq_modOne_union_modTwo {m : ℕ} (h3 : ¬ 3 ∣ m) :
    m.primeFactors = primeFactorsModOne m ∪ primeFactorsModTwo m := by
  ext p; simp only [Nat.mem_primeFactors, mem_union, mem_primeFactorsModOne_iff,
    mem_primeFactorsModTwo_iff]
  exact ⟨fun ⟨hp, hd, hm⟩ ↦ (prime_mem_one_or_two_of_ne_three hp fun heq ↦ h3 (heq ▸ hd)).imp
    (⟨hp, hd, hm, ·.2⟩) (⟨hp, hd, hm, ·.2⟩),
    fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)⟩

private theorem prod_primeFactors_pow_padicValNat :
    ∀ m : ℕ, m ≠ 0 → ∏ p ∈ m.primeFactors, p ^ padicValNat p m = m := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hm) with rfl | hm1
    · simp
    · set p := m.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
      set m' := m / p; have hm_eq : p * m' = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hm' : m' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm_eq; exact hm hm_eq.symm
      have hm'_lt : m' < m := hm_eq ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm') hp.one_lt
      rw [show m.primeFactors = insert p m'.primeFactors by
        rw [← hm_eq, Nat.primeFactors_mul hp.ne_zero hm', hp.primeFactors, Finset.singleton_union]]
      have hcongr : ∀ s ⊆ m'.primeFactors, p ∉ s →
          ∏ q ∈ s, q ^ padicValNat q m = ∏ q ∈ s, q ^ padicValNat q m' := fun s hs hps ↦
        Finset.prod_congr rfl fun q hq ↦ by
          have hv := padicValNat_prime_mul_of_ne hp (Nat.prime_of_mem_primeFactors (hs hq))
            (fun heq ↦ hps (heq ▸ hq)) hm'
          rw [hm_eq] at hv; rw [hv]
      by_cases hmem : p ∈ m'.primeFactors
      · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase _ _ hmem]
        have hv0 := padicValNat_prime_mul_self hp hm'; rw [hm_eq] at hv0
        rw [hv0, pow_add, pow_one, mul_assoc,
          hcongr _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _),
          Finset.mul_prod_erase m'.primeFactors (fun q ↦ q ^ padicValNat q m') hmem,
          ih m' hm'_lt hm', hm_eq]
      · have hndvd : ¬ p ∣ m' := fun hd ↦ hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hm'⟩)
        have hv0 := padicValNat_prime_mul_self hp hm'
        rw [hm_eq, padicValNat_eq_zero_of_not_dvd hp hndvd, add_zero] at hv0
        rw [Finset.prod_insert hmem, hv0, pow_one, hcongr _ Subset.rfl hmem,
          ih m' hm'_lt hm', hm_eq]

/-- The Eisenstein norm of `xElemOf m j` equals $\prod_{p \in \Pi_1, p \mid m} p^{\nu_p(m)}$. -/
theorem eisensteinNorm_xElemOf {m : ℕ} (hm : m ≠ 0) (j : exponentBoxOf m) :
    (xElemOf m j).eisensteinNorm = ∏ p ∈ primeFactorsModOne m, (p : ℤ) ^ padicValNat p m := by
  rw [xElemOf_eq_prod hm j, eisensteinNorm_eq_norm, map_prod]
  have hterm : ∀ p ∈ splitFactorFinset m, QuadraticAlgebra.norm
      (splitPrime p ^ j.1 p * star (splitPrime p) ^ (padicValNat p.1 m - j.1 p)) =
      (p.1 : ℤ) ^ padicValNat p.1 m := fun p _ ↦ by
    rw [← eisensteinNorm_eq_norm, eisensteinNorm_mul, eisensteinNorm_pow, eisensteinNorm_pow,
      eisensteinNorm_star, eisensteinNorm_splitPrime, ← pow_add, Nat.add_sub_of_le (j.2 p)]
  rw [Finset.prod_congr rfl hterm, prod_splitFactorFinset m (fun p ↦ (p : ℤ) ^ padicValNat p m)]

/-- When every $p \in \Pi_2$ has even valuation in $m \neq 0$, the Eisenstein norm of `qNatOf m`
equals $\prod_{p \in \Pi_2, p \mid m} p^{\nu_p(m)}$. -/
theorem eisensteinNorm_qNatOf {m : ℕ} (hm : m ≠ 0)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 m)) :
    ((qNatOf m : EisensteinInt)).eisensteinNorm =
      ∏ p ∈ primeFactorsModTwo m, (p : ℤ) ^ padicValNat p m := by
  rw [eisensteinNorm_natCast, qNatOf_eq_prod hm, Nat.cast_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 := mem_primeFactorsModTwo_iff.mp hp
  obtain ⟨k, hk⟩ := hEven ⟨p, hp2.1, hp2.2.2.2⟩; dsimp only at hk
  rw [Nat.cast_pow, ← pow_mul, show padicValNat p m / 2 * 2 = padicValNat p m by omega]

/-- For $m > 0$ not divisible by $3$ with even $\Pi_2$-valuations, `xElemOf m j * qNatOf m` has
Eisenstein norm $m$. -/
theorem eisensteinNorm_xElemOf_mul_qNatOf {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 m)) (j : exponentBoxOf m) :
    (xElemOf m j * (qNatOf m : EisensteinInt)).eisensteinNorm = m := by
  rw [eisensteinNorm_mul, eisensteinNorm_xElemOf hm.ne' j, eisensteinNorm_qNatOf hm.ne' hEven]
  have hdisj : Disjoint (primeFactorsModOne m) (primeFactorsModTwo m) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_primeFactorsModOne_iff.mp h1).2.2.2
      have := (mem_primeFactorsModTwo_iff.mp h2).2.2.2; omega
  rw [← Finset.prod_union hdisj, ← primeFactors_eq_modOne_union_modTwo h3]
  exact_mod_cast prod_primeFactors_pow_padicValNat m hm.ne'

/-- When every $p \in \Pi_2$ has even valuation in $3n + 1$, `xElem n j * qNat n` has norm
$3n + 1$. -/
theorem eisensteinNorm_xElem_mul_qNat (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) (j : exponentBox n) :
    (xElem n j * (qNat n : EisensteinInt)).eisensteinNorm = (3 * n + 1 : ℕ) :=
  eisensteinNorm_xElemOf_mul_qNatOf (by omega) (by omega) hEven j

/-- For $m \neq 0$, `xElemOf m j` is nonzero. -/
theorem xElemOf_ne_zero {m : ℕ} (hm : m ≠ 0) (j : exponentBoxOf m) : xElemOf m j ≠ 0 := by
  intro hz; have hn := eisensteinNorm_xElemOf hm j; rw [hz, eisensteinNorm_zero] at hn
  have hpos : (0 : ℤ) < ∏ p ∈ primeFactorsModOne m, (p : ℤ) ^ padicValNat p m :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.cast_pos.mpr (mem_primeFactorsModOne_iff.mp hp).1.pos) _
  linarith

private theorem prime_dvd_finset_prod {ι R : Type*} [CommSemiring R] {π : R} (hπ : Prime π)
    {s : Finset ι} {f : ι → R} (hd : π ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, π ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (isUnit_of_dvd_one (by simpa using hd)) hπ.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    exact (hπ.dvd_or_dvd hd).elim (⟨a, Finset.mem_insert_self a s, ·⟩) fun hds ↦
      let ⟨i, hi, hdi⟩ := ih hds; ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private theorem prime_pow_dvd_pow_mul_iff {R : Type*} [CommRing R] [IsDomain R] {π w : R}
    (hπ : Prime π) (hw : ¬ π ∣ w) (a k : ℕ) : π ^ k ∣ π ^ a * w ↔ k ≤ a := by
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ (pow_dvd_pow π hle).trans (dvd_mul_right _ _)⟩
  by_contra hlt
  have hmul : π ^ a * π ^ (k - a) ∣ π ^ a * w := by rwa [← pow_add, Nat.add_sub_of_le (by omega)]
  exact hw ((dvd_pow_self π (by omega)).trans
    ((mul_dvd_mul_iff_left (pow_ne_zero a hπ.ne_zero)).mp hmul))

/-- Exact `splitPrime p`-adic divisibility of `u * (xElemOf m j * qNatOf m)`: `splitPrime p ^ k`
divides `u * (xElemOf m j * qNatOf m)` if and only if $k \le j_p$. -/
theorem splitPrime_pow_dvd_unit_mul_xElemOf_mul_qNatOf_iff {m : ℕ} (hm : 0 < m)
    (u : EisensteinIntˣ) (j : exponentBoxOf m) (p : primesModThreeOne) (k : ℕ) :
    splitPrime p ^ k ∣ (u : EisensteinInt) * (xElemOf m j * (qNatOf m : EisensteinInt)) ↔
      k ≤ j.1 p := by
  rw [u.isUnit.dvd_mul_left]
  have hq : ¬ splitPrime p ∣ (qNatOf m : EisensteinInt) :=
    not_splitPrime_dvd_natCast_of_not_dvd fun hdvd ↦ by
      rw [qNatOf_eq_prod hm.ne'] at hdvd
      obtain ⟨r, hr, hrd⟩ := prime_dvd_finset_prod (Nat.Prime.prime p.2.1) hdvd
      rcases (Nat.dvd_prime (mem_primeFactorsModTwo_iff.mp hr).1).mp
          (p.2.1.dvd_of_dvd_pow hrd) with h1 | rfl
      · exact p.2.1.ne_one h1
      · have := p.2.2; have := (mem_primeFactorsModTwo_iff.mp hr).2.2.2; omega
  have hnf : ∀ {q : primesModThreeOne}, p ≠ q → ∀ a b : ℕ,
      ¬ splitPrime p ∣ splitPrime q ^ a * star (splitPrime q) ^ b := fun hpq _ _ hd ↦
    ((prime_splitPrime p).dvd_or_dvd hd).elim
      (not_splitPrime_dvd_of_ne hpq ∘ (prime_splitPrime p).dvd_of_dvd_pow)
      (not_splitPrime_dvd_star_of_ne hpq ∘ (prime_splitPrime p).dvd_of_dvd_pow)
  by_cases hp : p ∈ splitFactorFinset m
  · rw [xElemOf_eq_prod hm.ne' j, ← Finset.mul_prod_erase _ _ hp, mul_assoc, mul_assoc]
    refine prime_pow_dvd_pow_mul_iff (prime_splitPrime p) (fun hd ↦ ?_) (j.1 p) k
    rcases (prime_splitPrime p).dvd_or_dvd hd with hd1 | hd2
    · exact not_splitPrime_dvd_star p ((prime_splitPrime p).dvd_of_dvd_pow hd1)
    · rcases (prime_splitPrime p).dvd_or_dvd hd2 with hd3 | hd4
      · obtain ⟨q, hqm, hqd⟩ := prime_dvd_finset_prod (prime_splitPrime p) hd3
        exact hnf (Finset.ne_of_mem_erase hqm).symm _ _ hqd
      · exact hq hd4
  · have h0 := padicValNat_eq_zero_of_not_mem_modOne hm.ne' (mt mem_splitFactorFinset_iff.mpr hp)
    have hj0 : j.1 p = 0 := by have := j.2 p; omega
    have hnx : ¬ splitPrime p ∣ xElemOf m j := fun hd ↦ by
      rw [xElemOf_eq_prod hm.ne' j] at hd
      obtain ⟨q, hqm, hqd⟩ := prime_dvd_finset_prod (prime_splitPrime p) hd
      exact hnf (fun heq ↦ hp (heq ▸ hqm)) _ _ hqd
    simpa [hj0] using prime_pow_dvd_pow_mul_iff (prime_splitPrime p)
      (fun hd ↦ ((prime_splitPrime p).dvd_or_dvd hd).elim hnx hq) 0 k

/-- Injectivity of $(u, j) \mapsto u \cdot x_{\underline{j}}(m) \cdot q(m)$ for $m > 0$. -/
theorem unit_mul_xElemOf_mul_qNatOf_injective {m : ℕ} (hm : 0 < m)
    {u₁ u₂ : EisensteinIntˣ} {j₁ j₂ : exponentBoxOf m}
    (heq : (u₁ : EisensteinInt) * (xElemOf m j₁ * (qNatOf m : EisensteinInt)) =
      (u₂ : EisensteinInt) * (xElemOf m j₂ * (qNatOf m : EisensteinInt))) :
    u₁ = u₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := Subtype.ext <| funext fun p ↦ le_antisymm
    ((splitPrime_pow_dvd_unit_mul_xElemOf_mul_qNatOf_iff hm u₂ j₂ p (j₁.1 p)).mp
      (heq ▸ (splitPrime_pow_dvd_unit_mul_xElemOf_mul_qNatOf_iff hm u₁ j₁ p (j₁.1 p)).mpr le_rfl))
    ((splitPrime_pow_dvd_unit_mul_xElemOf_mul_qNatOf_iff hm u₁ j₁ p (j₂.1 p)).mp
      (heq.symm ▸ (splitPrime_pow_dvd_unit_mul_xElemOf_mul_qNatOf_iff hm u₂ j₂ p (j₂.1 p)).mpr
        le_rfl))
  subst hj
  have hne : xElemOf m j₁ * (qNatOf m : EisensteinInt) ≠ 0 :=
    mul_ne_zero (xElemOf_ne_zero hm.ne' j₁) (Nat.cast_ne_zero.mpr (qNatOf_pos hm.ne').ne')
  exact ⟨Units.ext (mul_right_cancel₀ hne heq), rfl⟩

private theorem finprod_mul_at {α M : Type*} [CommMonoid M] {f g : α → M} (a : α) (c : M)
    (hf : f.HasFiniteMulSupport) (hg : g.HasFiniteMulSupport)
    (ha : f a = c * g a) (hne : ∀ x ≠ a, f x = g x) : ∏ᶠ x, f x = c * ∏ᶠ x, g x := by
  rw [← mul_finprod_cond_ne a hf, ← mul_finprod_cond_ne a hg, ha, mul_assoc]
  exact congrArg (c * ·) (congrArg (g a * ·) (finprod_congr fun x ↦ finprod_congr (hne x)))

private theorem xElemOf_hasFiniteMulSupport {m : ℕ} (hm : m ≠ 0) (j : exponentBoxOf m) :
    HasFiniteMulSupport (fun q : primesModThreeOne ↦
      splitPrime q ^ j.1 q * star (splitPrime q) ^ (padicValNat q.1 m - j.1 q)) :=
  Set.Finite.subset (Finset.finite_toSet _) (mulSupport_xElemOf_subset hm j)

private theorem exists_xElemOf_eq_splitPrime_mul (p₀ : primesModThreeOne) {m m' : ℕ}
    (hm_eq : p₀.1 * m' = m) (hm' : m' ≠ 0) (j' : exponentBoxOf m') :
    ∃ j : exponentBoxOf m, xElemOf m j = splitPrime p₀ * xElemOf m' j' := by
  subst hm_eq; classical
  have hm : p₀.1 * m' ≠ 0 := mul_ne_zero p₀.2.1.ne_zero hm'
  refine ⟨⟨update j'.1 p₀ (j'.1 p₀ + 1), fun q ↦ ?_⟩, ?_⟩
  · by_cases hqp : q = p₀
    · rw [hqp, update_self, padicValNat_prime_mul_self p₀.2.1 hm']; have := j'.2 p₀; omega
    · simp [hqp, padicValNat_prime_mul_of_ne p₀.2.1 q.2.1 (fun h ↦ hqp (Subtype.ext h)) hm', j'.2 q]
  · rw [xElemOf_def, xElemOf_def]
    refine finprod_mul_at p₀ (splitPrime p₀) (xElemOf_hasFiniteMulSupport hm _)
      (xElemOf_hasFiniteMulSupport hm' j') ?_ fun q hqp ↦ ?_
    · simp only [update_self, padicValNat_prime_mul_self p₀.2.1 hm',
        show 1 + padicValNat p₀.1 m' - (j'.1 p₀ + 1) = padicValNat p₀.1 m' - j'.1 p₀ by omega]; ring
    · simp [hqp, padicValNat_prime_mul_of_ne p₀.2.1 q.2.1 (fun h ↦ hqp (Subtype.ext h)) hm']

private theorem exists_xElemOf_eq_star_splitPrime_mul (p₀ : primesModThreeOne) {m m' : ℕ}
    (hm_eq : p₀.1 * m' = m) (hm' : m' ≠ 0) (j' : exponentBoxOf m') :
    ∃ j : exponentBoxOf m, xElemOf m j = star (splitPrime p₀) * xElemOf m' j' := by
  subst hm_eq; have hm : p₀.1 * m' ≠ 0 := mul_ne_zero p₀.2.1.ne_zero hm'
  refine ⟨⟨j'.1, fun q ↦ ?_⟩, ?_⟩
  · by_cases hqp : q = p₀
    · rw [hqp, padicValNat_prime_mul_self p₀.2.1 hm']; have := j'.2 p₀; omega
    · rw [padicValNat_prime_mul_of_ne p₀.2.1 q.2.1 (fun h ↦ hqp (Subtype.ext h)) hm']; exact j'.2 q
  · rw [xElemOf_def, xElemOf_def]
    refine finprod_mul_at p₀ (star (splitPrime p₀)) (xElemOf_hasFiniteMulSupport hm _)
      (xElemOf_hasFiniteMulSupport hm' j') ?_ fun q hqp ↦ ?_
    · have hj_le := j'.2 p₀
      simp only [padicValNat_prime_mul_self p₀.2.1 hm', show 1 + padicValNat p₀.1 m' - j'.1 p₀ =
        (padicValNat p₀.1 m' - j'.1 p₀) + 1 by omega, pow_succ]; ring
    · simp [padicValNat_prime_mul_of_ne p₀.2.1 q.2.1 (fun h ↦ hqp (Subtype.ext h)) hm']

private theorem exists_factorization_of_eisensteinNorm_eq :
    ∀ m : ℕ, 0 < m → ¬ 3 ∣ m → ∀ z : EisensteinInt, z.eisensteinNorm = m →
      (∀ p : primesModThreeTwo, Even (padicValNat p.1 m)) ∧
        ∃ (u : EisensteinIntˣ) (j : exponentBoxOf m),
          z = (u : EisensteinInt) * (xElemOf m j * (qNatOf m : EisensteinInt)) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm h3 z hz; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
    · refine ⟨fun p ↦ by rw [padicValNat_eq_factorization p.2.1]; simp, ?_⟩
      obtain ⟨u, rfl⟩ := (isUnit_iff_eisensteinNorm_eq_one z).mpr (by simpa using hz)
      let j₀ : exponentBoxOf 1 := ⟨0, fun _ ↦ Nat.zero_le _⟩
      have hx1 : xElemOf 1 j₀ = 1 := by
        rw [xElemOf_eq_prod one_ne_zero j₀]
        exact Finset.prod_eq_one fun p hp ↦ absurd
          (Nat.dvd_one.mp (mem_primeFactorsModOne_iff.mp (mem_splitFactorFinset_iff.mp hp)).2.1)
          p.2.1.ne_one
      have hq1 : qNatOf 1 = 1 := by
        rw [qNatOf_eq_prod one_ne_zero]
        exact Finset.prod_eq_one fun p hp ↦ absurd
          (Nat.dvd_one.mp (mem_primeFactorsModTwo_iff.mp hp).2.1)
          (mem_primeFactorsModTwo_iff.mp hp).1.ne_one
      exact ⟨u, j₀, by simp [hx1, hq1]⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases prime_mem_one_or_two_of_ne_three hp (fun heq ↦ h3 (heq ▸ hpm)) with hp1 | hp2
      · let p₀ : primesModThreeOne := ⟨p, hp1⟩
        set m' := m / p; have hm_eq : p * m' = m := Nat.mul_div_cancel' hpm
        have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_eq; omega
        have hm'_lt : m' < m := hm_eq ▸ lt_mul_of_one_lt_left hm'_pos hp.one_lt
        have hm'_ndvd : ¬ 3 ∣ m' := fun hd ↦ h3 (hm_eq ▸ dvd_mul_of_dvd_right hd p)
        have hπ_dvd : splitPrime p₀ ∣ z * star z := by
          rw [mul_star_eq_eisensteinNorm, hz, ← hm_eq]; push_cast
          have hs := splitPrime_mul_star p₀; push_cast [p₀] at hs; rw [← hs, mul_assoc]
          exact dvd_mul_right _ _
        have hq_eq : qNatOf m = qNatOf m' := by
          rw [qNatOf_def, qNatOf_def, ← hm_eq]; refine finprod_congr fun r ↦ ?_
          have hne : r.1 ≠ p := by have := r.2.2; have := hp1.2; omega
          rw [padicValNat_prime_mul_of_ne hp r.2.1 hne hm'_pos.ne']
        have hEven_p : (∀ r : primesModThreeTwo, Even (padicValNat r.1 m')) →
            ∀ r : primesModThreeTwo, Even (padicValNat r.1 m) := fun hEv r ↦ by
          have hne : r.1 ≠ p := by have := r.2.2; have := hp1.2; omega
          rw [← hm_eq, padicValNat_prime_mul_of_ne hp r.2.1 hne hm'_pos.ne']; exact hEv r
        obtain ⟨w, hw_norm, hw_x, z', hz'⟩ : ∃ w : EisensteinInt, w.eisensteinNorm = p ∧
            (∀ j' : exponentBoxOf m', ∃ j : exponentBoxOf m, xElemOf m j = w * xElemOf m' j') ∧
            ∃ z', z = w * z' := by
          rcases (prime_splitPrime p₀).dvd_or_dvd hπ_dvd with ⟨z', hz'⟩ | ⟨c, hc⟩
          · exact ⟨splitPrime p₀, eisensteinNorm_splitPrime p₀,
              exists_xElemOf_eq_splitPrime_mul p₀ hm_eq hm'_pos.ne', z', hz'⟩
          · exact ⟨star (splitPrime p₀), by rw [eisensteinNorm_star, eisensteinNorm_splitPrime],
              exists_xElemOf_eq_star_splitPrime_mul p₀ hm_eq hm'_pos.ne', star c,
              by simpa [mul_comm] using congrArg star hc⟩
        have hz'_norm : z'.eisensteinNorm = m' := by
          have hn := congrArg eisensteinNorm hz'
          rw [hz, eisensteinNorm_mul, hw_norm, ← hm_eq, Nat.cast_mul] at hn
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hn.symm
        obtain ⟨hEv', u, j', hz'_eq⟩ := ih m' hm'_lt hm'_pos hm'_ndvd z' hz'_norm
        obtain ⟨j, hx_eq⟩ := hw_x j'
        exact ⟨hEven_p hEv', u, j, by rw [hz', hz'_eq, hx_eq, hq_eq]; ring⟩
      · have hp_dvd_prod : (p : EisensteinInt) ∣ z * star z := by
          obtain ⟨k, hk⟩ := hpm; rw [mul_star_eq_eisensteinNorm, hz, hk]; push_cast
          exact dvd_mul_right _ _
        obtain ⟨z', hz'⟩ : (p : EisensteinInt) ∣ z :=
          ((prime_three_mod_two hp hp2.2).dvd_or_dvd hp_dvd_prod).elim id fun ⟨c, hc⟩ ↦
            ⟨star c, by simpa using congrArg star hc⟩
        have hm_eq_int : (m : ℤ) = (p : ℤ) ^ 2 * z'.eisensteinNorm := by
          rw [← hz, hz', eisensteinNorm_mul, eisensteinNorm_natCast]
        set m' := z'.eisensteinNorm.natAbs
        have hz'_norm : z'.eisensteinNorm = m' :=
          (Int.natAbs_of_nonneg (eisensteinNorm_nonneg z')).symm
        have hm_eq : p * (p * m') = m := by zify; rw [← hz'_norm, hm_eq_int]; ring
        have hm'_pos : 0 < m' :=
          Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, mul_zero] at hm_eq; omega
        have hpm' : p * m' ≠ 0 := mul_ne_zero hp.ne_zero hm'_pos.ne'
        have hm'_lt : m' < m := by
          rw [← hm_eq, ← mul_assoc]; exact lt_mul_of_one_lt_left hm'_pos (by nlinarith [hp.one_lt])
        have hm'_ndvd : ¬ 3 ∣ m' := fun hd ↦
          h3 (hm_eq ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd p) p)
        obtain ⟨hEv', u, j', hz'_eq⟩ := ih m' hm'_lt hm'_pos hm'_ndvd z' hz'_norm
        have hEv : ∀ r : primesModThreeTwo, Even (padicValNat r.1 m) := fun r ↦ by
          rw [← hm_eq]; by_cases hrp : r.1 = p
          · rw [hrp, padicValNat_prime_mul_self hp hpm',
              padicValNat_prime_mul_self hp hm'_pos.ne', ← add_assoc, ← hrp]
            exact even_two.add (hEv' r)
          · rw [padicValNat_prime_mul_of_ne hp r.2.1 hrp hpm',
              padicValNat_prime_mul_of_ne hp r.2.1 hrp hm'_pos.ne']; exact hEv' r
        have hv_one : ∀ q : primesModThreeOne, padicValNat q.1 m = padicValNat q.1 m' := fun q ↦ by
          have hne : q.1 ≠ p := by have := q.2.2; have := hp2.2; omega
          rw [← hm_eq, padicValNat_prime_mul_of_ne hp q.2.1 hne hpm',
            padicValNat_prime_mul_of_ne hp q.2.1 hne hm'_pos.ne']
        let j : exponentBoxOf m := ⟨j'.1, fun q ↦ by rw [hv_one q]; exact j'.2 q⟩
        have hx_eq : xElemOf m j = xElemOf m' j' := by
          rw [xElemOf_def, xElemOf_def]; exact finprod_congr fun q ↦ by simp [j, hv_one q]
        have hq_eq : qNatOf m = p * qNatOf m' := by
          let r₀ : primesModThreeTwo := ⟨p, hp2⟩; rw [qNatOf_def, qNatOf_def]
          refine finprod_mul_at r₀ p
            (Set.Finite.subset (Finset.finite_toSet _) (mulSupport_qNatOf_subset hm.ne'))
            (Set.Finite.subset (Finset.finite_toSet _) (mulSupport_qNatOf_subset hm'_pos.ne'))
            ?_ fun r hr ↦ ?_
          · simp only [r₀, ← hm_eq, padicValNat_prime_mul_self hp hpm',
              padicValNat_prime_mul_self hp hm'_pos.ne',
              show (1 + (1 + padicValNat p m')) / 2 = padicValNat p m' / 2 + 1 by omega, pow_succ']
          · simp [← hm_eq, padicValNat_prime_mul_of_ne hp r.2.1 (fun heq ↦ hr (Subtype.ext heq))
              hpm', padicValNat_prime_mul_of_ne hp r.2.1 (fun heq ↦ hr (Subtype.ext heq))
              hm'_pos.ne']
        exact ⟨hEv, u, j, by rw [hz', hz'_eq, hx_eq, hq_eq, Nat.cast_mul]; ring⟩

/-- For $m > 0$ not divisible by $3$, $m$ is an Eisenstein norm if and only if $\nu_p(m)$ is even
for every prime $p \equiv 2 \pmod 3$. -/
theorem exists_eisensteinNorm_eq_iff {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    (∃ z : EisensteinInt, z.eisensteinNorm = m) ↔
      ∀ p : primesModThreeTwo, Even (padicValNat p.1 m) :=
  ⟨fun ⟨z, hz⟩ ↦ (exists_factorization_of_eisensteinNorm_eq m hm h3 z hz).1,
   fun hEven ↦ ⟨xElemOf m ⟨0, fun _ ↦ Nat.zero_le _⟩ * (qNatOf m : EisensteinInt),
     eisensteinNorm_xElemOf_mul_qNatOf hm h3 hEven _⟩⟩

/-- Solvability of $N(z) = 3n + 1$ in `EisensteinInt`: there exists $z \in \mathbb{Z}[\omega]$ of
norm $3n + 1$ if and only if $\nu_p(3n + 1)$ is even for all $p \in \Pi_2$. -/
theorem exists_eisensteinNorm_eq_three_mul_add_one_iff (n : ℕ) :
    (∃ z : EisensteinInt, z.eisensteinNorm = (3 * n + 1 : ℕ)) ↔
      ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)) :=
  exists_eisensteinNorm_eq_iff (by omega) (by omega)

/-- Complete unique factorization of norm-$m$ Eisenstein integers ($m > 0$, $3 \nmid m$):
$N(z) = m$ holds iff all $\Pi_2$-valuations of $m$ are even and $z = u \cdot x_{\underline{j}}(m)
\cdot q(m)$ for a unique $(u, \underline{j}) \in \mathbb{Z}[\omega]^\times \times
\mathrm{exponentBoxOf}(m)$. -/
theorem eisensteinNorm_eq_iff_existsUnique {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m)
    (z : EisensteinInt) : z.eisensteinNorm = m ↔
      (∀ p : primesModThreeTwo, Even (padicValNat p.1 m)) ∧
        ∃! uj : EisensteinIntˣ × exponentBoxOf m,
          z = (uj.1 : EisensteinInt) * (xElemOf m uj.2 * (qNatOf m : EisensteinInt)) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hEven, ⟨⟨u, j⟩, huj, _⟩⟩ ↦ ?_⟩
  · obtain ⟨hEven, u, j, hzj⟩ := exists_factorization_of_eisensteinNorm_eq m hm h3 z hz
    refine ⟨hEven, ⟨u, j⟩, hzj, fun ⟨u', j'⟩ hzj' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := unit_mul_xElemOf_mul_qNatOf_injective hm (hzj'.symm.trans hzj); rfl
  · dsimp only at huj
    rw [huj, eisensteinNorm_mul, (isUnit_iff_eisensteinNorm_eq_one _).mp u.isUnit, one_mul,
      eisensteinNorm_xElemOf_mul_qNatOf hm h3 hEven j]

/-- Specialization of `eisensteinNorm_eq_iff_existsUnique` to $m = 3n + 1$. -/
theorem eisensteinNorm_eq_three_mul_add_one_iff_existsUnique (n : ℕ) (z : EisensteinInt) :
    z.eisensteinNorm = (3 * n + 1 : ℕ) ↔
      (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) ∧
        ∃! uj : EisensteinIntˣ × exponentBox n,
          z = (uj.1 : EisensteinInt) * (xElem n uj.2 * (qNat n : EisensteinInt)) :=
  eisensteinNorm_eq_iff_existsUnique (by omega) (by omega) z

/-! ### Unit-rotation necessity witness at $n = 2$ ($3n + 1 = 7$) -/

/-- No Eisenstein integer $\pi$ of norm $7$ can satisfy both $\overline{\pi} =
\mathrm{halfLattice}(u_0, v_0)$ and $\pi = \mathrm{halfLattice}(u_1, v_1)$ with
$v_0 \equiv 1 \pmod 3$ and $v_1 \equiv 1 \pmod 3$. -/
theorem erratum_unedited_yElem_two :
    ¬ ∃ (π : EisensteinInt) (u₀ v₀ u₁ v₁ : ℤ) (h₀ : Even (u₀ + v₀)) (h₁ : Even (u₁ + v₁)),
      π.eisensteinNorm = 7 ∧ v₀ ≡ 1 [ZMOD 3] ∧ v₁ ≡ 1 [ZMOD 3] ∧
        star π = halfLattice u₀ v₀ h₀ ∧ π = halfLattice u₁ v₁ h₁ := by
  rintro ⟨π, u₀, v₀, u₁, v₁, h₀, h₁, -, hv₀, hv₁, hstar, hself⟩
  have him₀ : -π.im = v₀ := by simpa using congrArg QuadraticAlgebra.im hstar
  have him₁ : π.im = v₁ := by simpa using congrArg QuadraticAlgebra.im hself
  rw [Int.ModEq] at hv₀ hv₁; omega

/-- At $n = 2$ ($3n + 1 = 7$), it is false that for every $\underline{j} \in \mathcal{V}_2$ the
un-rotated element $y_{\underline{j}} = x_{\underline{j}} q_2$ has half-lattice coordinates
congruent to $1$ modulo $3$. -/
theorem not_forall_exponentBox_two_xElem_mul_qNat :
    ¬ ∀ j : exponentBox 2, ∃ (u v : ℤ) (h : Even (u + v)),
      u ≡ 1 [ZMOD 3] ∧ v ≡ 1 [ZMOD 3] ∧
        xElem 2 j * (qNat 2 : EisensteinInt) = halfLattice u v h := by
  intro hall; let p7 : primesModThreeOne := ⟨7, by decide, rfl⟩
  have hp7 : Nat.Prime 7 := by decide
  have hd7 : ∀ {r : ℕ}, r.Prime → r ∣ 7 → r = 7 := fun hr hd ↦
    ((Nat.dvd_prime hp7).mp hd).elim (absurd · hr.ne_one) id
  have hval7 : ∀ q : primesModThreeOne, padicValNat q.1 7 = if q = p7 then 1 else 0 := fun q ↦ by
    by_cases hq : q = p7
    · subst hq; simp only [↓reduceIte]
      exact (padicValNat_eq_factorization hp7 7).trans hp7.factorization_self
    · rw [ite_eq_right_iff.mpr (absurd · hq)]
      exact padicValNat_eq_zero_of_not_dvd q.2.1 fun hd ↦ hq (Subtype.ext (hd7 q.2.1 hd))
  let j₀ : exponentBox 2 := ⟨0, fun _ ↦ Nat.zero_le _⟩
  let j₁ : exponentBox 2 := ⟨fun q ↦ if q = p7 then 1 else 0, fun q ↦ by
    change (if q = p7 then 1 else 0) ≤ padicValNat q.1 7; rw [hval7 q]⟩
  have hq2 : qNat 2 = 1 := by
    rw [qNat, qNatOf_eq_prod (by decide)]; exact Finset.prod_eq_one fun p hp ↦ by
      have hp2 := mem_primeFactorsModTwo_iff.mp hp; have := hd7 hp2.1 hp2.2.1; omega
  have hs7 : splitFactorFinset 7 = {p7} := by
    ext q; simp only [mem_splitFactorFinset_iff, mem_primeFactorsModOne_iff, mem_singleton]
    exact ⟨fun ⟨_, hd, _, _⟩ ↦ Subtype.ext (hd7 q.2.1 hd),
      fun hqp ↦ by rw [hqp]; exact ⟨hp7, dvd_rfl, by decide, by decide⟩⟩
  have hx₀ : xElem 2 j₀ = star (splitPrime p7) := by
    change xElemOf 7 j₀ = _; rw [xElemOf_eq_prod (by decide), hs7, Finset.prod_singleton]
    simp [j₀, hval7 p7]
  have hx₁ : xElem 2 j₁ = splitPrime p7 := by
    change xElemOf 7 j₁ = _; rw [xElemOf_eq_prod (by decide), hs7, Finset.prod_singleton]
    simp [j₁, hval7 p7]
  obtain ⟨u₀, v₀, h₀, -, hv₀, he₀⟩ := hall j₀; obtain ⟨u₁, v₁, h₁, -, hv₁, he₁⟩ := hall j₁
  rw [hx₀, hq2, Nat.cast_one, mul_one] at he₀; rw [hx₁, hq2, Nat.cast_one, mul_one] at he₁
  exact erratum_unedited_yElem_two ⟨splitPrime p7, u₀, v₀, u₁, v₁, h₀, h₁,
    eisensteinNorm_splitPrime p7, hv₀, hv₁, he₀, he₁⟩

end Papers.arxiv_2101_01512

end
