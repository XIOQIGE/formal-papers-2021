module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Generalizing the
   Lehmer's totient problem", arXiv:2110.13318, https://arxiv.org/abs/2110.13318. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.CarmichaelNumber

/-!
# Lehmer Numbers, Automorphism Congruences, and the Generalized Group Totient

This module formalizes under standard Lean axioms the number-theoretic background and the two
group-theoretic totient congruences introduced by Marius Tărnăuceanu in *Generalizing the Lehmer's
totient problem* (`arXiv:2110.13318v1`):

1. **Lehmer numbers and Lehmer's totient problem**: composite integers $n > 1$ satisfying
   $\varphi(n) \mid n - 1$ (`IsLehmerNumber`), their structural properties (oddness,
   squarefreeness, Korselt prime-divisor congruences $p - 1 \mid n - 1$, Carmichael property, at
   least three prime factors, and separation from Carmichael numbers at $n = 561$), the classical
   characterization $\varphi(n) = n - 1 \iff n \text{ is prime}$ for $n \ge 1$
   (`totient_eq_sub_one_iff_prime`), and the statement of Lehmer's totient problem
   (`LehmerTotientProblem`).
2. **Automorphism-order Lehmer congruence**: the divisibility relation
   $|\mathrm{Aut}(G)| \mid |G| - 1$, equivalently $|G| - 1 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$
   (`IsAutLehmerGroup`), isomorphism invariance, and the characterization on finite cyclic groups
   of order $n \ge 2$ as $n$ being prime or a Lehmer number (`isAutLehmerGroup_of_isCyclic_iff`,
   `isAutLehmerGroup_multiplicative_zmod_iff`), together with the trivial-group boundary case and
   explicit non-witnesses.
3. **Generalized group totient and exponent-slice Lehmer congruence**: the invariant
   $\varphi(G) = |\{a \in G \mid o(a) = \exp(G)\}|$ (`groupTotient`), Euler totient divisibility
   $\varphi(\exp(G)) \mid \varphi(G)$, positivity on finite commutative groups contrasted with
   $\varphi(S_3) = 0$, evaluation $\varphi(G) = \varphi(|G|)$ on finite cyclic groups, the
   divisibility relation $\varphi(G) \mid |G| - 1$ (`IsGroupTotientLehmer`), cyclic solutions of
   prime or Lehmer order, and prime-exponent non-cyclic solutions illustrated by
   $\mathbb{Z}_2 \times \mathbb{Z}_2$.

## Main declarations

- **Lehmer numbers and Lehmer's totient problem**:
  - `IsLehmerNumber`, `isLehmerNumber_def`, `isLehmerNumber_iff`.
  - `not_isLehmerNumber_zero`, `not_isLehmerNumber_one`, `not_isLehmerNumber_of_prime`,
    `IsLehmerNumber.one_lt`, `IsLehmerNumber.two_lt`, `IsLehmerNumber.four_le`,
    `IsLehmerNumber.not_prime`, `IsLehmerNumber.totient_dvd_sub_one`, `IsLehmerNumber.neZero`.
  - `IsLehmerNumber.odd`, `IsLehmerNumber.squarefree`,
    `IsLehmerNumber.prime_sub_one_dvd_sub_one`, `IsLehmerNumber.isCarmichael`,
    `IsLehmerNumber.three_le_card_primeFactors`, `isCarmichael_and_not_isLehmerNumber_561`.
  - `totient_eq_sub_one_iff_prime`, `LehmerTotientProblem`, `lehmerTotientProblem_def`,
    `lehmerTotientProblem_iff`, `lehmerTotientProblem_iff_totient_dvd_sub_one_iff_prime`.
- **Automorphism-order Lehmer congruence**:
  - `IsAutLehmerGroup`, `isAutLehmerGroup_def`, `isAutLehmerGroup_iff`,
    `isAutLehmerGroup_iff_modEq`, `MulEquiv.isAutLehmerGroup_iff`.
  - `isAutLehmerGroup_of_subsingleton`, `isAutLehmerGroup_of_isCyclic_iff`,
    `isAutLehmerGroup_of_isCyclic_iff_eq_one_or`,
    `isAutLehmerGroup_of_isCyclic_of_prime_or_lehmer`,
    `isAutLehmerGroup_multiplicative_zmod_iff`,
    `isAutLehmerGroup_multiplicative_zmod_of_prime`,
    `isAutLehmerGroup_multiplicative_zmod`,
    `not_isAutLehmerGroup_multiplicative_zmod_four`,
    `not_isAutLehmerGroup_perm_fin_three`,
    `not_isAutLehmerGroup_zmod_two_prod_zmod_two`.
- **Generalized group totient and exponent-slice Lehmer congruence**:
  - `groupTotient`, `groupTotient_def`, `groupTotient_eq_natCard_orderSlice`,
    `MulEquiv.groupTotient_eq`, `totient_exponent_dvd_groupTotient`,
    `groupTotient_of_subsingleton`.
  - `groupTotient_pos_of_commGroup`, `groupTotient_perm_fin_three`,
    `groupTotient_of_isCyclic`, `groupTotient_multiplicative_zmod`,
    `groupTotient_eq_card_sub_one_of_exponent_prime`,
    `groupTotient_zmod_two_prod_zmod_two`.
  - `IsGroupTotientLehmer`, `isGroupTotientLehmer_def`, `isGroupTotientLehmer_iff`,
    `isGroupTotientLehmer_iff_modEq`, `MulEquiv.isGroupTotientLehmer_iff`,
    `isGroupTotientLehmer_of_subsingleton`.
  - `isGroupTotientLehmer_iff_isAutLehmerGroup_of_isCyclic`,
    `isGroupTotientLehmer_of_isCyclic_iff`,
    `isGroupTotientLehmer_of_isCyclic_of_prime_or_lehmer`,
    `isGroupTotientLehmer_multiplicative_zmod_iff`,
    `isGroupTotientLehmer_multiplicative_zmod`,
    `isGroupTotientLehmer_of_exponent_prime`,
    `not_isCyclic_zmod_two_prod_zmod_two`,
    `isGroupTotientLehmer_zmod_two_prod_zmod_two`,
    `not_isGroupTotientLehmer_perm_fin_three`,
    `not_isGroupTotientLehmer_multiplicative_zmod_four`.

## Source correspondence

- `main.tex` (`arXiv:2110.13318v1`):
  - Abstract (lines 39–40): `IsLehmerNumber`, `IsLehmerNumber.odd`, `IsLehmerNumber.squarefree`,
    `IsLehmerNumber.prime_sub_one_dvd_sub_one`, `IsLehmerNumber.isCarmichael`,
    `IsLehmerNumber.three_le_card_primeFactors`.
  - Section 1, lines 56–57: `totient_eq_sub_one_iff_prime`, `LehmerTotientProblem`,
    `lehmerTotientProblem_iff_totient_dvd_sub_one_iff_prime`.
  - Section 1, relation (1), lines 58–61: `IsAutLehmerGroup`, `isAutLehmerGroup_iff_modEq`,
    `isAutLehmerGroup_of_isCyclic_iff`, `isAutLehmerGroup_multiplicative_zmod_iff`.
  - Section 1, Open Problem & relation (2), lines 69–78: `groupTotient`, `IsGroupTotientLehmer`,
    `isGroupTotientLehmer_iff_modEq`, `groupTotient_of_isCyclic`,
    `groupTotient_multiplicative_zmod`, `isGroupTotientLehmer_of_isCyclic_iff`,
    `isGroupTotientLehmer_of_isCyclic_of_prime_or_lehmer`,
    `isGroupTotientLehmer_multiplicative_zmod`.

## Formalization Notes

In Section 1 (lines 58–61), the equivalence between $|G| - 1 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$ on
a cyclic group $G$ of order $n$ and "$n$ is a prime or a Lehmer number" is explicitly stated for
$n \ge 2$ (`isAutLehmerGroup_of_isCyclic_iff`). Note that the trivial group ($n = 1$) also
satisfies $|G| - 1 = 0 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$ (`isAutLehmerGroup_of_subsingleton`), as
recorded in `isAutLehmerGroup_of_isCyclic_iff_eq_one_or` and discussed in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_13318

/-! ### 1. Lehmer Numbers and Lehmer's Totient Problem -/

/-- A natural number $n$ is a *Lehmer number* if it is composite ($n > 1$ and not prime) and
Euler's totient $\varphi(n)$ divides $n - 1$. -/
def IsLehmerNumber (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ n.totient ∣ n - 1

/-- Definitional expansion of `IsLehmerNumber`. -/
theorem isLehmerNumber_def (n : ℕ) :
    IsLehmerNumber n = (1 < n ∧ ¬ n.Prime ∧ n.totient ∣ n - 1) := by rfl

/-- Characterization of `IsLehmerNumber` as composite $n > 1$ with $\varphi(n) \mid n - 1$. -/
@[simp, grind =]
theorem isLehmerNumber_iff {n : ℕ} :
    IsLehmerNumber n ↔ 1 < n ∧ ¬ n.Prime ∧ n.totient ∣ n - 1 := Iff.rfl

/-- Zero is not a Lehmer number. -/
theorem not_isLehmerNumber_zero : ¬ IsLehmerNumber 0 := by
  rw [isLehmerNumber_iff]
  omega

/-- One is not a Lehmer number. -/
theorem not_isLehmerNumber_one : ¬ IsLehmerNumber 1 := by
  rw [isLehmerNumber_iff]
  omega

/-- No prime number is a Lehmer number. -/
theorem not_isLehmerNumber_of_prime {p : ℕ} (hp : p.Prime) : ¬ IsLehmerNumber p :=
  fun h ↦ h.2.1 hp

/-- Every Lehmer number satisfies $1 < n$. -/
theorem IsLehmerNumber.one_lt {n : ℕ} (h : IsLehmerNumber n) : 1 < n :=
  h.1

/-- Every Lehmer number is composite (not prime). -/
theorem IsLehmerNumber.not_prime {n : ℕ} (h : IsLehmerNumber n) : ¬ n.Prime :=
  h.2.1

/-- Every Lehmer number $n$ satisfies $\varphi(n) \mid n - 1$. -/
theorem IsLehmerNumber.totient_dvd_sub_one {n : ℕ} (h : IsLehmerNumber n) :
    n.totient ∣ n - 1 :=
  h.2.2

/-- Every Lehmer number is nonzero. -/
theorem IsLehmerNumber.neZero {n : ℕ} (h : IsLehmerNumber n) : NeZero n :=
  ⟨Nat.ne_of_gt (Nat.zero_lt_one.trans h.one_lt)⟩

/-- Every Lehmer number satisfies $2 < n$. -/
theorem IsLehmerNumber.two_lt {n : ℕ} (h : IsLehmerNumber n) : 2 < n := by
  have h1 : 1 < n := h.one_lt
  have hne2 : n ≠ 2 := fun h2 ↦ h.not_prime (h2 ▸ Nat.prime_two)
  omega

/-- Every Lehmer number satisfies $4 \le n$. -/
theorem IsLehmerNumber.four_le {n : ℕ} (h : IsLehmerNumber n) : 4 ≤ n := by
  have h2 : 2 < n := h.two_lt
  have hne3 : n ≠ 3 := fun h3 ↦ h.not_prime (h3 ▸ Nat.prime_three)
  omega

/-- Every Lehmer number is odd: for $n > 2$, $2 \mid \varphi(n) \mid n - 1$, so $2 \nmid n$. -/
theorem IsLehmerNumber.odd {n : ℕ} (h : IsLehmerNumber n) : Odd n := by
  by_contra hnot
  have heven : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  have hphi_even : 2 ∣ n.totient := even_iff_two_dvd.mp (Nat.totient_even h.two_lt)
  have hdvd_sub : 2 ∣ n - 1 := dvd_trans hphi_even h.totient_dvd_sub_one
  have hdvd_one : 2 ∣ 1 := (Nat.dvd_sub_iff_right h.one_lt.le heven).mp hdvd_sub
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd_one) (by omega)

/-- Every Lehmer number is squarefree: if $p^2 \mid n$ for a prime $p$, then
$p \mid \varphi(p^2) \mid \varphi(n) \mid n - 1$, contradicting $p \mid n$. -/
theorem IsLehmerNumber.squarefree {n : ℕ} (h : IsLehmerNumber n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 ↦ ?_
  have hp_dvd_phi2 : p ∣ (p ^ 2).totient := by
    rw [Nat.totient_prime_pow_succ hp 1, pow_one]
    exact dvd_mul_right p (p - 1)
  have hphi2_dvd_phi : (p ^ 2).totient ∣ n.totient :=
    Nat.totient_dvd_of_dvd (pow_two p ▸ hp2)
  have hp_dvd_sub : p ∣ n - 1 :=
    dvd_trans hp_dvd_phi2 (dvd_trans hphi2_dvd_phi h.totient_dvd_sub_one)
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_mul_left p p) hp2
  exact hp.not_dvd_one ((Nat.dvd_sub_iff_right h.one_lt.le hp_dvd_n).mp hp_dvd_sub)

/-- Korselt divisibility for Lehmer numbers: for every prime $p \mid n$ of a Lehmer number $n$,
$p - 1 \mid n - 1$. -/
theorem IsLehmerNumber.prime_sub_one_dvd_sub_one {n : ℕ} (h : IsLehmerNumber n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : p - 1 ∣ n - 1 := by
  rw [← Nat.totient_prime hp]
  exact dvd_trans (Nat.totient_dvd_of_dvd hpn) h.totient_dvd_sub_one

/-- Every Lehmer number is a Carmichael number (`Nat.IsCarmichael`). -/
theorem IsLehmerNumber.isCarmichael {n : ℕ} (h : IsLehmerNumber n) : n.IsCarmichael :=
  Nat.isCarmichael_iff_korselt.mpr
    ⟨h.two_lt, h.not_prime, h.squarefree, fun _ hp hpn ↦ h.prime_sub_one_dvd_sub_one hp hpn⟩

/-- Every Lehmer number is divisible by at least three distinct primes. -/
theorem IsLehmerNumber.three_le_card_primeFactors {n : ℕ} (h : IsLehmerNumber n) :
    3 ≤ n.primeFactors.card :=
  h.isCarmichael.three_le_card_primeFactors

/-- The smallest Carmichael number $561 = 3 \cdot 11 \cdot 17$ is not a Lehmer number, since
$\varphi(561) = 320 \nmid 560$. -/
theorem isCarmichael_and_not_isLehmerNumber_561 :
    Nat.IsCarmichael 561 ∧ ¬ IsLehmerNumber 561 := by
  refine ⟨Nat.isCarmichael_561, fun h ↦ ?_⟩
  have h561 : (561 : ℕ).totient = 320 := by
    have h1 : (561 : ℕ) = 3 * (11 * 17) := by decide
    rw [h1, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime (by decide), Nat.totient_prime (by decide),
      Nat.totient_prime (by decide)]
  have hdvd := h.totient_dvd_sub_one
  rw [h561] at hdvd
  omega

/-- Classical prime characterization by Euler's totient: for every integer $n \ge 1$,
$\varphi(n) = n - 1$ if and only if $n$ is prime. -/
theorem totient_eq_sub_one_iff_prime {n : ℕ} (hn : 1 ≤ n) :
    n.totient = n - 1 ↔ n.Prime :=
  Nat.totient_eq_iff_prime (Nat.pos_of_ne_zero (by omega))

/-- *Lehmer's totient problem* (conjectural negative answer): there exists no Lehmer number, i.e.
no composite integer $n > 1$ satisfies $\varphi(n) \mid n - 1$. -/
def LehmerTotientProblem : Prop :=
  ∀ n : ℕ, ¬ IsLehmerNumber n

/-- Definitional expansion of `LehmerTotientProblem`. -/
theorem lehmerTotientProblem_def :
    LehmerTotientProblem = (∀ n : ℕ, ¬ IsLehmerNumber n) := by rfl

/-- Unfolding equivalence for `LehmerTotientProblem`. -/
@[simp, grind =]
theorem lehmerTotientProblem_iff :
    LehmerTotientProblem ↔ ∀ n : ℕ, ¬ IsLehmerNumber n := Iff.rfl

/-- Equivalent prime-characterization formulation of Lehmer's totient problem: no Lehmer number
exists if and only if for every integer $n \ge 2$, $\varphi(n) \mid n - 1 \iff n$ is prime. -/
theorem lehmerTotientProblem_iff_totient_dvd_sub_one_iff_prime :
    LehmerTotientProblem ↔ ∀ n : ℕ, 2 ≤ n → (n.totient ∣ n - 1 ↔ n.Prime) := by
  rw [lehmerTotientProblem_iff]
  refine ⟨fun h n hn ↦ ⟨fun hdvd ↦ ?_, fun hp ↦ ?_⟩, fun h n hl ↦ ?_⟩
  · by_contra hnp
    exact h n ⟨hn, hnp, hdvd⟩
  · rw [Nat.totient_prime hp]
  · exact hl.not_prime ((h n hl.one_lt).mp hl.totient_dvd_sub_one)

/-! ### 2. Automorphism-Order Lehmer Congruence -/

/-- A group $G$ satisfies the automorphism-order Lehmer congruence if
$|\mathrm{Aut}(G)| \mid |G| - 1$, equivalently $|G| - 1 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$. -/
def IsAutLehmerGroup (G : Type*) [Group G] : Prop :=
  Nat.card (MulAut G) ∣ Nat.card G - 1

/-- Definitional expansion of `IsAutLehmerGroup`. -/
theorem isAutLehmerGroup_def (G : Type*) [Group G] :
    IsAutLehmerGroup G = (Nat.card (MulAut G) ∣ Nat.card G - 1) := by rfl

/-- Divisibility characterization of `IsAutLehmerGroup`. -/
@[simp, grind =]
theorem isAutLehmerGroup_iff {G : Type*} [Group G] :
    IsAutLehmerGroup G ↔ Nat.card (MulAut G) ∣ Nat.card G - 1 := Iff.rfl

/-- Modular-congruence formulation of `IsAutLehmerGroup`:
`IsAutLehmerGroup G` holds if and only if $|G| - 1 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$. -/
theorem isAutLehmerGroup_iff_modEq {G : Type*} [Group G] :
    IsAutLehmerGroup G ↔ Nat.card G - 1 ≡ 0 [MOD Nat.card (MulAut G)] := by
  rw [isAutLehmerGroup_iff, Nat.modEq_zero_iff_dvd]

/-- Isomorphism invariance of `IsAutLehmerGroup`: isomorphic groups have the same order and
isomorphic automorphism groups. -/
theorem MulEquiv.isAutLehmerGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsAutLehmerGroup G ↔ IsAutLehmerGroup H := by
  rw [isAutLehmerGroup_def, isAutLehmerGroup_def,
    Nat.card_congr (MulAut.congr e).toEquiv, Nat.card_congr e.toEquiv]

/-- Every trivial (subsingleton) group satisfies `IsAutLehmerGroup`, since $|G| - 1 = 0$. -/
theorem isAutLehmerGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsAutLehmerGroup G := by
  let _ : Unique G := uniqueOfSubsingleton (1 : G)
  simp

/-- A finite cyclic group $G$ of order $|G| \ge 2$ satisfies $|\mathrm{Aut}(G)| \mid |G| - 1$ if
and only if $|G|$ is a prime or a Lehmer number. -/
theorem isAutLehmerGroup_of_isCyclic_iff {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : 2 ≤ Nat.card G) :
    IsAutLehmerGroup G ↔ (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G) := by
  rw [isAutLehmerGroup_iff, IsCyclic.card_mulAut]
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · by_cases hp : (Nat.card G).Prime
    · exact Or.inl hp
    · exact Or.inr ⟨hcard, hp, hdvd⟩
  · rintro (hp | hl)
    · rw [Nat.totient_prime hp]
    · exact hl.totient_dvd_sub_one

/-- Unconditional characterization of `IsAutLehmerGroup` on arbitrary finite cyclic groups
(including the trivial group of order $1$): `IsAutLehmerGroup G` holds if and only if $|G| = 1$,
$|G|$ is prime, or $|G|$ is a Lehmer number. -/
theorem isAutLehmerGroup_of_isCyclic_iff_eq_one_or {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    IsAutLehmerGroup G ↔
      Nat.card G = 1 ∨ (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  rcases eq_or_ne (Nat.card G) 1 with h1 | hne1
  · refine ⟨fun _ ↦ Or.inl h1, fun _ ↦ ?_⟩
    rw [isAutLehmerGroup_iff, h1]
    exact dvd_zero _
  · have h2 : 2 ≤ Nat.card G := by omega
    rw [isAutLehmerGroup_of_isCyclic_iff h2]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hne1⟩

/-- Every finite cyclic group whose order is a prime or a Lehmer number satisfies
`IsAutLehmerGroup`. -/
theorem isAutLehmerGroup_of_isCyclic_of_prime_or_lehmer {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h : (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G)) :
    IsAutLehmerGroup G := by
  have h2 : 2 ≤ Nat.card G := by
    rcases h with hp | hl
    · exact hp.two_le
    · exact hl.one_lt
  exact (isAutLehmerGroup_of_isCyclic_iff h2).mpr h

private lemma isCyclic_multiplicative_zmod (n : ℕ) : IsCyclic (Multiplicative (ZMod n)) :=
  isAddCyclic_additive_iff.mp inferInstance

private lemma natCard_multiplicative_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For an integer $n \ge 2$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$
satisfies `IsAutLehmerGroup` if and only if $n$ is a prime or a Lehmer number. -/
theorem isAutLehmerGroup_multiplicative_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    IsAutLehmerGroup (Multiplicative (ZMod n)) ↔ n.Prime ∨ IsLehmerNumber n := by
  have : NeZero n := ⟨by omega⟩
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using
    isAutLehmerGroup_of_isCyclic_iff (G := Multiplicative (ZMod n))
      (by simpa [natCard_multiplicative_zmod] using hn)

/-- For every prime $p$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ of
order $p$ satisfies `IsAutLehmerGroup`. -/
theorem isAutLehmerGroup_multiplicative_zmod_of_prime {p : ℕ} (hp : p.Prime) :
    IsAutLehmerGroup (Multiplicative (ZMod p)) :=
  (isAutLehmerGroup_multiplicative_zmod_iff hp.two_le).mpr (Or.inl hp)

/-- Whenever $n$ is a prime or a Lehmer number, $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$
satisfies `IsAutLehmerGroup`. -/
theorem isAutLehmerGroup_multiplicative_zmod {n : ℕ} (h : n.Prime ∨ IsLehmerNumber n) :
    IsAutLehmerGroup (Multiplicative (ZMod n)) := by
  have hn : 2 ≤ n := by
    rcases h with hp | hl
    · exact hp.two_le
    · exact hl.one_lt
  exact (isAutLehmerGroup_multiplicative_zmod_iff hn).mpr h

/-- The cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ of composite non-Lehmer
order $4$ does not satisfy `IsAutLehmerGroup` ($\varphi(4) = 2 \nmid 3$). -/
theorem not_isAutLehmerGroup_multiplicative_zmod_four :
    ¬ IsAutLehmerGroup (Multiplicative (ZMod 4)) := by
  rw [isAutLehmerGroup_multiplicative_zmod_iff (by omega)]
  rintro (hp | hl)
  · exact absurd hp (by decide)
  · exact absurd hl.odd (by decide)

/-- The non-abelian symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ of order $6$ does not
satisfy `IsAutLehmerGroup`, since conjugation by $(0\ 1)$ has order $2$ in $\mathrm{Aut}(S_3)$
whereas $|S_3| - 1 = 5$ is odd. -/
theorem not_isAutLehmerGroup_perm_fin_three :
    ¬ IsAutLehmerGroup (Equiv.Perm (Fin 3)) := by
  rw [isAutLehmerGroup_iff]
  intro hdvd
  let τ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj (Equiv.swap (0 : Fin 3) 1)
  have hτ2 : τ ^ 2 = 1 := by
    ext σ x
    dsimp [τ]
    revert σ x
    decide
  have hτ1 : τ ≠ 1 := by
    intro h1
    have happ : τ (Equiv.swap (1 : Fin 3) 2) = Equiv.swap (1 : Fin 3) 2 := by
      rw [h1]; rfl
    revert happ
    decide
  have hord : orderOf τ = 2 := orderOf_eq_prime hτ2 hτ1
  have h2_aut : 2 ∣ Nat.card (MulAut (Equiv.Perm (Fin 3))) := by
    have hd := orderOf_dvd_natCard (x := τ)
    rwa [hord] at hd
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hdvd
  have h2_five : 2 ∣ 5 := dvd_trans h2_aut hdvd
  omega

/-- The Klein four-group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ does not satisfy `IsAutLehmerGroup`, since coordinate swap has order $2$
in its automorphism group whereas $|G| - 1 = 3$. -/
theorem not_isAutLehmerGroup_zmod_two_prod_zmod_two :
    ¬ IsAutLehmerGroup (Multiplicative (ZMod 2 × ZMod 2)) := by
  rw [isAutLehmerGroup_iff]
  intro hdvd
  let τ : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
    (AddEquiv.prodComm : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2).toMultiplicative
  have hτ2 : τ ^ 2 = 1 := by
    apply MulEquiv.ext
    intro x
    rw [sq, MulAut.mul_def, MulAut.one_apply]
    rfl
  have hτ1 : τ ≠ 1 := by
    intro h1
    have happ := MulEquiv.congr_fun h1 (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
    revert happ
    decide
  have hord : orderOf τ = 2 := orderOf_eq_prime hτ2 hτ1
  have h2_aut : 2 ∣ Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) := by
    have hd := orderOf_dvd_natCard (x := τ)
    rwa [hord] at hd
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hdvd
  have h2_three : 2 ∣ 3 := dvd_trans h2_aut hdvd
  omega

/-! ### 3. Generalized Group Totient and Exponent-Slice Lehmer Congruence -/

/-- Tărnăuceanu's generalized group totient $\varphi(G) = |\{a \in G \mid o(a) = \exp(G)\}|$,
counting the elements of $G$ whose order equals the group exponent `Monoid.exponent G`. -/
noncomputable def groupTotient (G : Type*) [Group G] : ℕ :=
  Nat.card {a : G | orderOf a = Monoid.exponent G}

/-- Definitional expansion of `groupTotient`. -/
theorem groupTotient_def (G : Type*) [Group G] :
    groupTotient G = Nat.card {a : G | orderOf a = Monoid.exponent G} := by rfl

/-- Expresses `groupTotient G` as the cardinality of the exact-order slice
`Monoid.orderSlice (Monoid.exponent G) G`. -/
theorem groupTotient_eq_natCard_orderSlice (G : Type*) [Group G] :
    groupTotient G = Nat.card (Monoid.orderSlice (Monoid.exponent G) G) := by
  rw [groupTotient_def, Monoid.orderSlice_def]

/-- Isomorphism invariance of `groupTotient`. -/
theorem MulEquiv.groupTotient_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    groupTotient G = groupTotient H := by
  rw [groupTotient_eq_natCard_orderSlice, groupTotient_eq_natCard_orderSlice,
    Monoid.exponent_eq_of_mulEquiv e]
  exact e.natCard_orderSlice_eq (Monoid.exponent H)

/-- In every finite group $G$, Euler's totient $\varphi(\exp(G))$ divides $\varphi(G)$
(even when $\varphi(G) = 0$). -/
theorem totient_exponent_dvd_groupTotient (G : Type*) [Group G] [Finite G] :
    (Monoid.exponent G).totient ∣ groupTotient G := by
  rw [groupTotient_eq_natCard_orderSlice]
  exact Group.totient_dvd_natCard_orderSlice_of_finite (Monoid.exponent G)

/-- For a subsingleton group $G$, $\varphi(G) = 1$. -/
theorem groupTotient_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    groupTotient G = 1 := by
  let _ : Unique G := uniqueOfSubsingleton (1 : G)
  rw [groupTotient_def, Monoid.exp_eq_one_of_subsingleton]
  have huniv : {a : G | orderOf a = 1} = Set.univ := by
    ext a
    simp [Subsingleton.elim a 1]
  rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_unique]

/-- In every finite commutative group $G$, there exists an element of order $\exp(G)$, so
$\varphi(G) > 0$. -/
theorem groupTotient_pos_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    0 < groupTotient G := by
  rw [groupTotient_def]
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  have : Nonempty {a : G | orderOf a = Monoid.exponent G} := ⟨⟨g, hg⟩⟩
  exact Nat.card_pos

/-- On the non-abelian symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$, the exponent is $6$
while no element has order $6$, so $\varphi(S_3) = 0$. -/
theorem groupTotient_perm_fin_three :
    groupTotient (Equiv.Perm (Fin 3)) = 0 := by
  have h2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    have hord2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have hd := Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1)
    rwa [hord2] at hd
  have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hord3 : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have hd := Monoid.order_dvd_exponent c
    rwa [hord3] at hd
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hexp6 : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
    refine Nat.dvd_antisymm ?_ (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
      h2 h3)
    exact hcard ▸ Group.exponent_dvd_nat_card
  rw [groupTotient_def, hexp6]
  have hemp : IsEmpty {a : Equiv.Perm (Fin 3) | orderOf a = 6} :=
    ⟨fun ⟨a, ha⟩ ↦ Group.natCard_powSolSet_perm_fin_three.2.1
      (isCyclic_of_orderOf_eq_card a (ha.trans hcard.symm))⟩
  exact Nat.card_of_isEmpty

/-- On every finite cyclic group $G$, the generalized group totient agrees with Euler's totient of
the group order: $\varphi(G) = \varphi(|G|)$. -/
theorem groupTotient_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    groupTotient G = (Nat.card G).totient := by
  classical
  let _ := Fintype.ofFinite G
  rw [groupTotient_def, IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hfin : {a : G | orderOf a = Fintype.card G}.toFinset =
      Finset.univ.filter (fun a : G ↦ orderOf a = Fintype.card G) := by
    ext a
    simp
  rw [hfin]
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

/-- For every positive integer $n$, $\varphi(\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})) =
\varphi(n)$. -/
theorem groupTotient_multiplicative_zmod (n : ℕ) [NeZero n] :
    groupTotient (Multiplicative (ZMod n)) = n.totient := by
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  rw [groupTotient_of_isCyclic, natCard_multiplicative_zmod]

/-- In any finite nontrivial group $G$ of prime exponent $p$, every non-identity element has order
$p$, so $\varphi(G) = |G| - 1$. -/
theorem groupTotient_eq_card_sub_one_of_exponent_prime {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G = p) :
    groupTotient G = Nat.card G - 1 := by
  classical
  let _ := Fintype.ofFinite G
  have hord : ∀ g : G, orderOf g = p ↔ g ≠ 1 :=
    fun g ↦ ⟨fun hg h1 ↦ hp.ne_one (by simpa [h1] using hg.symm),
      (Monoid.exponent_eq_prime_iff hp).mp hexp g⟩
  rw [groupTotient_def, hexp, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Set.toFinset_card]
  have hset : {a : G | orderOf a = p}.toFinset = Finset.univ.erase 1 := by
    ext g
    simp [hord g]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]

/-- For the Klein four-group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$, the exponent is $2$ and $\varphi(G) = 3$. -/
theorem groupTotient_zmod_two_prod_zmod_two :
    groupTotient (Multiplicative (ZMod 2 × ZMod 2)) = 3 := by
  have hexp : Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod, ZMod.exponent]
    decide
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  rw [groupTotient_eq_card_sub_one_of_exponent_prime Nat.prime_two hexp, hcard]

/-- A group $G$ satisfies the generalized group-totient Lehmer congruence if
$\varphi(G) \mid |G| - 1$, equivalently $|G| - 1 \equiv 0 \pmod{\varphi(G)}$. -/
def IsGroupTotientLehmer (G : Type*) [Group G] : Prop :=
  groupTotient G ∣ Nat.card G - 1

/-- Definitional expansion of `IsGroupTotientLehmer`. -/
theorem isGroupTotientLehmer_def (G : Type*) [Group G] :
    IsGroupTotientLehmer G = (groupTotient G ∣ Nat.card G - 1) := by rfl

/-- Divisibility characterization of `IsGroupTotientLehmer`. -/
@[simp, grind =]
theorem isGroupTotientLehmer_iff {G : Type*} [Group G] :
    IsGroupTotientLehmer G ↔ groupTotient G ∣ Nat.card G - 1 := Iff.rfl

/-- Modular-congruence formulation of `IsGroupTotientLehmer`:
`IsGroupTotientLehmer G` holds if and only if $|G| - 1 \equiv 0 \pmod{\varphi(G)}$. -/
theorem isGroupTotientLehmer_iff_modEq {G : Type*} [Group G] :
    IsGroupTotientLehmer G ↔ Nat.card G - 1 ≡ 0 [MOD groupTotient G] := by
  rw [isGroupTotientLehmer_iff, Nat.modEq_zero_iff_dvd]

/-- Isomorphism invariance of `IsGroupTotientLehmer`. -/
theorem MulEquiv.isGroupTotientLehmer_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsGroupTotientLehmer G ↔ IsGroupTotientLehmer H := by
  rw [isGroupTotientLehmer_def, isGroupTotientLehmer_def,
    MulEquiv.groupTotient_eq e, Nat.card_congr e.toEquiv]

/-- Every subsingleton group satisfies `IsGroupTotientLehmer`, since $|G| - 1 = 0$. -/
theorem isGroupTotientLehmer_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsGroupTotientLehmer G := by
  let _ : Unique G := uniqueOfSubsingleton (1 : G)
  rw [isGroupTotientLehmer_iff, Nat.card_unique]
  exact dvd_zero _

/-- On a finite cyclic group $G$, $\varphi(G) = |\mathrm{Aut}(G)| = \varphi(|G|)$, so the
group-totient Lehmer congruence and the automorphism Lehmer congruence coincide. -/
theorem isGroupTotientLehmer_iff_isAutLehmerGroup_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    IsGroupTotientLehmer G ↔ IsAutLehmerGroup G := by
  rw [isGroupTotientLehmer_iff, isAutLehmerGroup_iff, groupTotient_of_isCyclic,
    IsCyclic.card_mulAut]

/-- A finite cyclic group $G$ of order $|G| \ge 2$ satisfies $\varphi(G) \mid |G| - 1$ if and only
if $|G|$ is a prime or a Lehmer number. -/
theorem isGroupTotientLehmer_of_isCyclic_iff {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : 2 ≤ Nat.card G) :
    IsGroupTotientLehmer G ↔ (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G) := by
  rw [isGroupTotientLehmer_iff_isAutLehmerGroup_of_isCyclic,
    isAutLehmerGroup_of_isCyclic_iff hcard]

/-- Every finite cyclic group whose order is a prime or a Lehmer number satisfies
`IsGroupTotientLehmer`. -/
theorem isGroupTotientLehmer_of_isCyclic_of_prime_or_lehmer {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (h : (Nat.card G).Prime ∨ IsLehmerNumber (Nat.card G)) :
    IsGroupTotientLehmer G :=
  isGroupTotientLehmer_iff_isAutLehmerGroup_of_isCyclic.mpr
    (isAutLehmerGroup_of_isCyclic_of_prime_or_lehmer h)

/-- For an integer $n \ge 2$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$
satisfies `IsGroupTotientLehmer` if and only if $n$ is a prime or a Lehmer number. -/
theorem isGroupTotientLehmer_multiplicative_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    IsGroupTotientLehmer (Multiplicative (ZMod n)) ↔ n.Prime ∨ IsLehmerNumber n := by
  have : NeZero n := ⟨by omega⟩
  have : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  rw [isGroupTotientLehmer_iff_isAutLehmerGroup_of_isCyclic,
    isAutLehmerGroup_multiplicative_zmod_iff hn]

/-- Whenever $n$ is a prime or a Lehmer number, $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$
is a cyclic solution of $\varphi(G) \mid |G| - 1$. -/
theorem isGroupTotientLehmer_multiplicative_zmod {n : ℕ} (h : n.Prime ∨ IsLehmerNumber n) :
    IsGroupTotientLehmer (Multiplicative (ZMod n)) := by
  have hn : 2 ≤ n := by
    rcases h with hp | hl
    · exact hp.two_le
    · exact hl.one_lt
  exact (isGroupTotientLehmer_multiplicative_zmod_iff hn).mpr h

/-- Every finite nontrivial group $G$ of prime exponent $p$ satisfies `IsGroupTotientLehmer`,
since $\varphi(G) = |G| - 1$. -/
theorem isGroupTotientLehmer_of_exponent_prime {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G = p) :
    IsGroupTotientLehmer G := by
  rw [isGroupTotientLehmer_iff, groupTotient_eq_card_sub_one_of_exponent_prime hp hexp]

/-- The Klein four-group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ is non-cyclic, separating `IsGroupTotientLehmer` from
`IsAutLehmerGroup`. -/
theorem not_isCyclic_zmod_two_prod_zmod_two :
    ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
  intro hcyc
  have hexp : Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod, ZMod.exponent]
    decide
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have heq := hcyc.exponent_eq_card
  omega

/-- The Klein four-group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ is a finite non-cyclic solution of $\varphi(G) \mid |G| - 1$
($\varphi(G) = 3 = |G| - 1$). -/
theorem isGroupTotientLehmer_zmod_two_prod_zmod_two :
    IsGroupTotientLehmer (Multiplicative (ZMod 2 × ZMod 2)) := by
  rw [isGroupTotientLehmer_iff, groupTotient_zmod_two_prod_zmod_two]
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard]

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ does not satisfy
`IsGroupTotientLehmer`, since $\varphi(S_3) = 0 \nmid 5$. -/
theorem not_isGroupTotientLehmer_perm_fin_three :
    ¬ IsGroupTotientLehmer (Equiv.Perm (Fin 3)) := by
  rw [isGroupTotientLehmer_iff, groupTotient_perm_fin_three]
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard]
  omega

/-- The cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ does not satisfy
`IsGroupTotientLehmer`, since $\varphi(4) = 2 \nmid 3$. -/
theorem not_isGroupTotientLehmer_multiplicative_zmod_four :
    ¬ IsGroupTotientLehmer (Multiplicative (ZMod 4)) := by
  rw [isGroupTotientLehmer_multiplicative_zmod_iff (by omega)]
  rintro (hp | hl)
  · exact absurd hp (by decide)
  · exact absurd hl.odd (by decide)

end Papers.arxiv_2110_13318
