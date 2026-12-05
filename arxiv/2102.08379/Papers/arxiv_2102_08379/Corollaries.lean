module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials Consisting of
   Quadratic Factors with Roots Modulo Any Positive Integer", arXiv:2102.08379 (v1),
   https://arxiv.org/abs/2102.08379, DOI: https://doi.org/10.1080/00029890.2022.2005408.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2102_08379.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Coprime.Lemmas
import Papers.arxiv_2102_08379.Lemmas
import Papers.arxiv_2102_08379.MainTheorem

/-!
# Corollaries, Concrete Examples, and Repaired Specializations

Formalization of Section 5 of Bhawesh Mishra's `arXiv:2102.08379v1` (proved under standard Lean
axioms), including:

- Concrete counterexample (`p = 3`, `q = 13`) to the literal statement of Corollary 1, which omits
  the `8 * m + 1` (`m ≠ 0`) hypothesis.
- Repaired Corollary 1 (`corollary1` and `corollary1_iff_mod_eight`) and its `p ≡ q ≡ 1 [MOD 4]`
  specialization (`corollary1_mod_four_eq_one`).
- Concrete counterexample (`c = d = 3`) to the literal statement of Corollary 2, which omits the
  distinctness hypothesis `c ≠ d`.
- Repaired Corollary 2 (`corollary2`), reducing Hyde--Spearman-type three-factor criteria to
  Theorem 1.
- Examples 1, 2, and 3 (`example1_roots_and_no_rational_root`,
  `example2_roots_and_no_rational_root`, `example3_roots_and_no_rational_root`).

## Source correspondence

- `corollary1_counterexample_three_thirteen`, `corollary1_literal_counterexample`, `corollary1`,
  and `corollary1_iff_mod_eight` correspond to Corollary 1 of Section 5 (`Intersective_2.tex`,
  lines 169--175).
- `corollary1_mod_four_eq_one` corresponds to the `p ≡ q ≡ 1 (mod 4)` specialization in Sections 1
  and 5 (`Intersective_2.tex`, lines 47--50 and 177).
- `corollary2_equal_counterexample` and `corollary2` correspond to Corollary 2 of Section 5
  (`Intersective_2.tex`, lines 179--192).
- `example1_roots_and_no_rational_root`, `example2_roots_and_no_rational_root`, and
  `example3_roots_and_no_rational_root` formalize Examples 1, 2, and 3 of Section 5
  (`Intersective_2.tex`, lines 196--214).

## Formalization notes

- Corollary 1 in `Intersective_2.tex` (lines 169--171) omits the condition that at least one of
  `p`, `q`, or `p * q` is of the form `8 * m + 1` (`m ≠ 0`), even though its proof explicitly
  invokes this condition; witnessed by `corollary1_counterexample_three_thirteen` (`p = 3`,
  `q = 13`) and repaired in `corollary1`.
- Corollary 2 in `Intersective_2.tex` (lines 179--186) omits the distinctness assumption `c ≠ d`,
  which is needed so that `c₁ * d₁ ≠ 1`; witnessed by `corollary2_equal_counterexample`
  (`c = d = 3`) and repaired in `corollary2`.
-/

public section

namespace Papers.arxiv_2102_08379

private lemma not_isSquare_of_squarefree_ne_one {a : ℤ} (ha : Squarefree a) (ha1 : a ≠ 1) :
    ¬ IsSquare a := by
  rintro ⟨r, hr⟩
  have hu : IsUnit r := ha r (hr ▸ dvd_rfl)
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> exact ha1 (by simpa using hr)

private lemma legendreSym_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} (hpa : (p : ℤ) ∣ a) :
    legendreSym p a = 0 :=
  (legendreSym.eq_zero_iff p a).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hpa)

private lemma exists_nonzero_mul_eight_add_one_iff_mod_eight {n : ℕ} (hn : 1 < n) :
    (∃ m : ℤ, m ≠ 0 ∧ (n : ℤ) = 8 * m + 1) ↔ n % 8 = 1 := by
  constructor
  · rintro ⟨m, -, hm⟩; omega
  · intro hmod; refine ⟨(n / 8 : ℤ), ?_, ?_⟩ <;> omega

private lemma theorem1ConditionTwo_three_iff (x y z : ℤ) :
    Theorem1ConditionTwo ![x, y, z] ↔
      ∃ m : ℤ, m ≠ 0 ∧ (x = 8 * m + 1 ∨ y = 8 * m + 1 ∨ z = 8 * m + 1) := by
  rw [theorem1ConditionTwo_def]
  constructor
  · rintro ⟨i, m, hm, hai⟩
    refine ⟨m, hm, ?_⟩
    fin_cases i
    · exact Or.inl hai
    · exact Or.inr (Or.inl hai)
    · exact Or.inr (Or.inr hai)
  · rintro ⟨m, hm, h | h | h⟩
    · exact ⟨0, m, hm, h⟩
    · exact ⟨1, m, hm, h⟩
    · exact ⟨2, m, hm, h⟩

private lemma eq_univ_of_odd_isSquare_prod_three {a : Fin 3 → ℤ}
    (hsq : ∀ i, Squarefree (a i)) (hne1 : ∀ i, a i ≠ 1) {T : Finset (Fin 3)}
    (hTodd : Odd T.card) (hTsq : IsSquare (∏ j ∈ T, a j)) : T = Finset.univ := by
  have hcard_le : T.card ≤ 3 := by simpa using Finset.card_le_univ T
  apply Finset.eq_univ_of_card
  rcases hTodd with ⟨k, hk⟩
  have hk_cases : T.card = 1 ∨ T.card = 3 := by omega
  rcases hk_cases with h1 | h3
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton] at hTsq
    exact absurd hTsq (not_isSquare_of_squarefree_ne_one (hsq j) (hne1 j))
  · simpa using h3

private lemma triple_prime_squarefree_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (∀ i : Fin 3, Squarefree (![(p : ℤ), q, p * q] i)) ∧
      (∀ i : Fin 3, ![(p : ℤ), q, p * q] i ≠ 1) := by
  have hsqp : Squarefree (p : ℤ) := Int.squarefree_natCast.mpr hp.squarefree
  have hsqq : Squarefree (q : ℤ) := Int.squarefree_natCast.mpr hq.squarefree
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hsqpq : Squarefree ((p : ℤ) * q) := by
    have hnat : Squarefree (p * q) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩
    simpa [Int.cast_mul] using Int.squarefree_natCast.mpr hnat
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> assumption
  · have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; nlinarith

private lemma zmod32_poly_three_thirteen_ne_zero (x : ZMod 32) :
    (x ^ 2 - 3) * (x ^ 2 - 13) * (x ^ 2 - 39) ≠ 0 := by
  revert x; decide

private lemma zmod13_three : ((3 : ℤ) : ZMod 13) ≠ 0 ∧ ((3 : ℤ) : ZMod 13) = 4 * 4 := by decide

private lemma zmod3_thirteen : ((13 : ℤ) : ZMod 3) ≠ 0 ∧ ((13 : ℤ) : ZMod 3) = 1 * 1 := by decide

/-- Concrete counterexample `p = 3`, `q = 13` showing that the literal statement of Corollary 1
in `Intersective_2.tex` fails without the `8 * m + 1` condition: `legendreSym 13 3 = 1` and
`legendreSym 3 13 = 1`, yet `(x^2 - 3)(x^2 - 13)(x^2 - 39)` has no root modulo `32` and hence
does not have roots modulo every positive integer. -/
theorem corollary1_counterexample_three_thirteen :
    (3 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ (3 : ℕ) ≠ 2 ∧ (13 : ℕ) ≠ 2 ∧ (3 : ℕ) ≠ 13 ∧
      ∀ [Fact (3 : ℕ).Prime] [Fact (13 : ℕ).Prime],
        legendreSym 13 3 = 1 ∧ legendreSym 3 13 = 1 ∧
          (¬ ∃ x : ℤ, (quadFactorPoly ![(3 : ℤ), 13, 3 * 13]).eval x ≡ 0 [ZMOD 32]) ∧
          ¬ HasRootModPos (quadFactorPoly ![(3 : ℤ), 13, 3 * 13]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun {_ _} ↦ ?_⟩
  have h13_3 : legendreSym 13 3 = 1 :=
    (legendreSym.eq_one_iff 13 zmod13_three.1).mpr ⟨4, zmod13_three.2⟩
  have h3_13 : legendreSym 3 13 = 1 :=
    (legendreSym.eq_one_iff 3 zmod3_thirteen.1).mpr ⟨1, zmod3_thirteen.2⟩
  have hno32 : ¬ ∃ x : ℤ, (quadFactorPoly ![(3 : ℤ), 13, 3 * 13]).eval x ≡ 0 [ZMOD 32] := by
    rintro ⟨x, hx⟩
    have hz : (((quadFactorPoly ![(3 : ℤ), 13, 3 * 13]).eval x : ℤ) : ZMod 32) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr (Int.modEq_zero_iff_dvd.mp hx)
    rw [quadFactorPoly_eval, Fin.prod_univ_three] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Int.cast_mul, Int.cast_sub, Int.cast_pow] at hz
    norm_num at hz
    exact zmod32_poly_three_thirteen_ne_zero (x : ZMod 32) hz
  exact ⟨h13_3, h3_13, hno32, fun hroot ↦ hno32 ((HasRootModPos_def _).mp hroot 32 (by decide))⟩

/-- Existential counterexample to the literal statement of Corollary 1 in `Intersective_2.tex`,
witnessed by `p = 3` and `q = 13`. -/
theorem corollary1_literal_counterexample :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      ∀ [Fact p.Prime] [Fact q.Prime],
        legendreSym q p = 1 ∧ legendreSym p q = 1 ∧
          ¬ HasRootModPos (quadFactorPoly ![(p : ℤ), q, p * q]) := by
  obtain ⟨hp, hq, hp2, hq2, hpq, h⟩ := corollary1_counterexample_three_thirteen
  refine ⟨3, 13, hp, hq, hp2, hq2, hpq, fun {_ _} ↦ ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := h
  exact ⟨h1, h2, h4⟩

/-- Repaired Corollary 1: for distinct odd primes `p` and `q`,
`(x^2 - p)(x^2 - q)(x^2 - p * q)` has roots modulo every positive integer if and only if
`legendreSym q p = 1`, `legendreSym p q = 1`, and at least one of `p`, `q`, `p * q` has the form
`8 * m + 1` with `m ≠ 0`. -/
theorem corollary1 {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    HasRootModPos (quadFactorPoly ![(p : ℤ), q, p * q]) ↔
      legendreSym q p = 1 ∧ legendreSym p q = 1 ∧
        (∃ m : ℤ, m ≠ 0 ∧
          ((p : ℤ) = 8 * m + 1 ∨ (q : ℤ) = 8 * m + 1 ∨ (p : ℤ) * q = 8 * m + 1)) := by
  let a : Fin 3 → ℤ := ![(p : ℤ), q, (p : ℤ) * q]
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  obtain ⟨hsq, hne1⟩ := triple_prime_squarefree_ne_one hp_prime hq_prime hpq
  rw [show ![(p : ℤ), q, p * q] = a from rfl, theorem1 (le_refl 3) hsq hne1]
  have hcond1 :
      Theorem1ConditionOne a ↔ legendreSym q p = 1 ∧ legendreSym p q = 1 := by
    constructor
    · intro hcond
      rw [theorem1ConditionOne_def] at hcond
      rcases hcond with ⟨T, hTodd, hTsq, hTcond⟩
      obtain rfl := eq_univ_of_odd_isSquare_prod_three hsq hne1 hTodd hTsq
      have hleg_pq : legendreSym p q = 1 := by
        obtain ⟨i, hi0, hleg⟩ := hTcond 0 (Finset.mem_univ 0) p hp2 (dvd_refl (p : ℤ))
        fin_cases i
        · exact absurd rfl hi0
        · simpa [a] using hleg
        · have hzero : legendreSym p (a 2) = 0 :=
            legendreSym_eq_zero_of_dvd (dvd_mul_right (p : ℤ) (q : ℤ))
          have hleg2 : legendreSym p (a 2) = 1 := hleg
          rw [hzero] at hleg2; omega
      have hleg_qp : legendreSym q p = 1 := by
        obtain ⟨i, hi1, hleg⟩ := hTcond 1 (Finset.mem_univ 1) q hq2 (dvd_refl (q : ℤ))
        fin_cases i
        · simpa [a] using hleg
        · exact absurd rfl hi1
        · have hzero : legendreSym q (a 2) = 0 :=
            legendreSym_eq_zero_of_dvd (dvd_mul_left (q : ℤ) (p : ℤ))
          have hleg2 : legendreSym q (a 2) = 1 := hleg
          rw [hzero] at hleg2; omega
      exact ⟨hleg_qp, hleg_pq⟩
    · rintro ⟨hleg_qp, hleg_pq⟩
      rw [theorem1ConditionOne_def]
      refine ⟨Finset.univ, ⟨1, rfl⟩, ⟨(p : ℤ) * q, ?_⟩, ?_⟩
      · rw [Fin.prod_univ_three]; rfl
      · intro j _ r hr hr2 hrj
        have hr_nat : r.Prime := hr.out
        fin_cases j
        · have hrp : r = p :=
            ((Nat.dvd_prime hp_prime).mp (Int.natCast_dvd.mp hrj)).resolve_left hr_nat.ne_one
          subst hrp; exact ⟨1, by decide, by simpa [a] using hleg_pq⟩
        · have hrq : r = q :=
            ((Nat.dvd_prime hq_prime).mp (Int.natCast_dvd.mp hrj)).resolve_left hr_nat.ne_one
          subst hrq; exact ⟨0, by decide, by simpa [a] using hleg_qp⟩
        · have hrpq_nat : r ∣ p * q :=
            Int.natCast_dvd.mp (by simpa [a] using hrj : (r : ℤ) ∣ ((p * q : ℕ) : ℤ))
          rcases hr_nat.dvd_mul.mp hrpq_nat with hrp_nat | hrq_nat
          · have hrp : r = p :=
              ((Nat.dvd_prime hp_prime).mp hrp_nat).resolve_left hr_nat.ne_one
            subst hrp; exact ⟨1, by decide, by simpa [a] using hleg_pq⟩
          · have hrq : r = q :=
              ((Nat.dvd_prime hq_prime).mp hrq_nat).resolve_left hr_nat.ne_one
            subst hrq; exact ⟨0, by decide, by simpa [a] using hleg_qp⟩
  rw [hcond1, theorem1ConditionTwo_three_iff, and_assoc]

/-- Congruence form of repaired Corollary 1: for distinct odd primes `p` and `q`, the `8 * m + 1`
(`m ≠ 0`) condition is equivalent to `p % 8 = 1 ∨ q % 8 = 1 ∨ (p * q) % 8 = 1`. -/
theorem corollary1_iff_mod_eight {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    HasRootModPos (quadFactorPoly ![(p : ℤ), q, p * q]) ↔
      legendreSym q p = 1 ∧ legendreSym p q = 1 ∧
        (p % 8 = 1 ∨ q % 8 = 1 ∨ (p * q) % 8 = 1) := by
  rw [corollary1 hp2 hq2 hpq]
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hq_gt : 1 < q := (Fact.out : q.Prime).one_lt
  have hp8 := exists_nonzero_mul_eight_add_one_iff_mod_eight hp_gt
  have hq8 := exists_nonzero_mul_eight_add_one_iff_mod_eight hq_gt
  have hpq8 := exists_nonzero_mul_eight_add_one_iff_mod_eight (by nlinarith : 1 < p * q)
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨m, hm, hp | hq | hpq'⟩
    · exact Or.inl (hp8.mp ⟨m, hm, hp⟩)
    · exact Or.inr (Or.inl (hq8.mp ⟨m, hm, hq⟩))
    · exact Or.inr (Or.inr (hpq8.mp ⟨m, hm, by exact_mod_cast hpq'⟩))
  · rintro (hp | hq | hpq')
    · obtain ⟨m, hm, h⟩ := hp8.mpr hp; exact ⟨m, hm, Or.inl h⟩
    · obtain ⟨m, hm, h⟩ := hq8.mpr hq; exact ⟨m, hm, Or.inr (Or.inl h)⟩
    · obtain ⟨m, hm, h⟩ := hpq8.mpr hpq'; exact ⟨m, hm, Or.inr (Or.inr (by exact_mod_cast h))⟩

/-- Specialization of Corollary 1 to distinct primes `p ≡ q ≡ 1 [MOD 4]`:
`(x^2 - p)(x^2 - q)(x^2 - p * q)` has roots modulo every positive integer if and only if
`legendreSym q p = 1`, and it never has a rational root. -/
theorem corollary1_mod_four_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q) :
    (HasRootModPos (quadFactorPoly ![(p : ℤ), q, p * q]) ↔ legendreSym q p = 1) ∧
      ¬ HasRationalRoot (quadFactorPoly ![(p : ℤ), q, p * q]) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hqr : legendreSym q p = legendreSym p q :=
    legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2
  have hmod8 : p % 8 = 1 ∨ q % 8 = 1 ∨ (p * q) % 8 = 1 := by
    have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
    rcases hp8 with hp1 | hp5
    · exact Or.inl hp1
    · rcases hq8 with hq1 | hq5
      · exact Or.inr (Or.inl hq1)
      · right; right; rw [Nat.mul_mod, hp5, hq5]
  obtain ⟨hsq, hne1⟩ := triple_prime_squarefree_ne_one Fact.out Fact.out hpq
  constructor
  · rw [corollary1_iff_mod_eight hp2 hq2 hpq, ← hqr]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h, hmod8⟩⟩
  · exact no_rational_root_of_squarefree_ne_one hsq hne1

/-- Concrete counterexample `c = d = 3` showing that the literal statement of Corollary 2 in
`Intersective_2.tex` requires the omitted distinctness assumption `c ≠ d`: `3` is square-free and
`≠ 1`, `(x^2 - 3)(x^2 - 3)(x^2 - 1)` has rational root `x = 1` (hence roots modulo every positive
integer), yet none of `3`, `3`, or `c₁ * d₁ = 1` has the form `8 * m + 1` with `m ≠ 0`. -/
theorem corollary2_equal_counterexample :
    Squarefree (3 : ℤ) ∧ (3 : ℤ) ≠ 1 ∧
      HasRootModPos (quadFactorPoly ![3, 3, (3 / Int.gcd 3 3) * (3 / Int.gcd 3 3)]) ∧
      ¬ (∃ m : ℤ, m ≠ 0 ∧
        ((3 : ℤ) = 8 * m + 1 ∨ (3 : ℤ) = 8 * m + 1 ∨
          ((3 / Int.gcd 3 3 : ℤ) * (3 / Int.gcd 3 3 : ℤ)) = 8 * m + 1)) := by
  have hsq3 : Squarefree (3 : ℤ) := Int.squarefree_natCast.mpr (by decide : Nat.Prime 3).squarefree
  have hgcd : (3 / (Int.gcd (3 : ℤ) (3 : ℤ) : ℤ)) * (3 / (Int.gcd (3 : ℤ) (3 : ℤ) : ℤ)) = 1 :=
    by decide
  refine ⟨hsq3, by decide, ?_, ?_⟩
  · rw [HasRootModPos_def]
    intro m _
    refine ⟨1, Int.modEq_zero_iff_dvd.mpr ?_⟩
    rw [quadFactorPoly_eval, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_pow]
    have h1 : (1 : ℤ) - ((3 / (Int.gcd 3 3 : ℤ)) * (3 / (Int.gcd 3 3 : ℤ))) = 0 := by
      have : ((3 / (Int.gcd (3 : ℤ) (3 : ℤ) : ℤ)) *
          (3 / (Int.gcd (3 : ℤ) (3 : ℤ) : ℤ))) = 1 := hgcd
      omega
    rw [h1, mul_zero]
    exact dvd_zero _
  · rintro ⟨m, hm, h | h | h⟩
    · omega
    · omega
    · have : (3 / Int.gcd 3 3 : ℤ) * (3 / Int.gcd 3 3 : ℤ) = 1 := by decide
      omega

/-- Repaired Corollary 2: for distinct square-free integers `c ≠ 1` and `d ≠ 1`, setting
`r = Int.gcd c d`, `c₁ = c / r`, and `d₁ = d / r`, the polynomial
`(x^2 - c)(x^2 - d)(x^2 - c₁ * d₁)` has roots modulo every positive integer if and only if
every odd prime `p ∣ c` has `d` or `c₁ * d₁` as a quadratic residue modulo `p`, every odd prime
`p ∣ d` has `c` or `c₁ * d₁` as a quadratic residue modulo `p`, and at least one of `c`, `d`,
`c₁ * d₁` has the form `8 * m + 1` with `m ≠ 0`. -/
theorem corollary2 {c d : ℤ} (hc : Squarefree c) (hd : Squarefree d)
    (hc1 : c ≠ 1) (hd1 : d ≠ 1) (hcd : c ≠ d) :
    let r : ℤ := Int.gcd c d
    let c₁ := c / r
    let d₁ := d / r
    HasRootModPos (quadFactorPoly ![c, d, c₁ * d₁]) ↔
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ c →
        legendreSym p d = 1 ∨ legendreSym p (c₁ * d₁) = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ d →
        legendreSym p c = 1 ∨ legendreSym p (c₁ * d₁) = 1) ∧
      (∃ m : ℤ, m ≠ 0 ∧ (c = 8 * m + 1 ∨ d = 8 * m + 1 ∨ c₁ * d₁ = 8 * m + 1)) := by
  intro r c₁ d₁
  have hc0 : c ≠ 0 := hc.ne_zero
  have hr_ne0 : r ≠ 0 := fun h ↦ hc0 (zero_dvd_iff.mp (h ▸ Int.gcd_dvd_left c d))
  have hr_nat_pos : 0 < c.gcd d := Nat.pos_of_ne_zero fun h ↦ hr_ne0 (by simp [r, h])
  have hc_eq : r * c₁ = c := Int.mul_ediv_cancel' (Int.gcd_dvd_left c d)
  have hd_eq : r * d₁ = d := Int.mul_ediv_cancel' (Int.gcd_dvd_right c d)
  have hc₁_dvd : c₁ ∣ c := ⟨r, by rw [← hc_eq, mul_comm]⟩
  have hd₁_dvd : d₁ ∣ d := ⟨r, by rw [← hd_eq, mul_comm]⟩
  have hgcd1 : Int.gcd c₁ d₁ = 1 := by
    set g : ℕ := Int.gcd c₁ d₁
    have hrg_c : ((c.gcd d * g : ℕ) : ℤ) ∣ c := by
      push_cast
      calc r * (g : ℤ) ∣ r * c₁ := mul_dvd_mul_left r (Int.gcd_dvd_left c₁ d₁)
        _ = c := hc_eq
    have hrg_d : ((c.gcd d * g : ℕ) : ℤ) ∣ d := by
      push_cast
      calc r * (g : ℤ) ∣ r * d₁ := mul_dvd_mul_left r (Int.gcd_dvd_right c₁ d₁)
        _ = d := hd_eq
    have hrg_r : c.gcd d * g ∣ c.gcd d := Int.dvd_gcd hrg_c hrg_d
    rcases hrg_r with ⟨k, hk⟩
    have hk1 : g * k = 1 := by
      apply mul_left_cancel₀ hr_nat_pos.ne'
      calc c.gcd d * (g * k) = c.gcd d * g * k := (mul_assoc _ _ _).symm
        _ = c.gcd d := hk.symm
        _ = c.gcd d * 1 := (mul_one _).symm
    exact Nat.dvd_one.mp ⟨k, hk1.symm⟩
  have hc₁d₁_sq : Squarefree (c₁ * d₁) := squarefree_mul_iff.mpr
    ⟨(Int.isCoprime_iff_gcd_eq_one.mpr hgcd1).isRelPrime,
      hc.squarefree_of_dvd hc₁_dvd, hd.squarefree_of_dvd hd₁_dvd⟩
  have hc₁d₁_ne1 : c₁ * d₁ ≠ 1 := by
    intro hmul
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨d₁, hmul⟩) with hc₁1 | hc₁m1
    · have hd₁1 : d₁ = 1 := by simpa [hc₁1] using hmul
      exact hcd (by rw [← hc_eq, ← hd_eq, hc₁1, hd₁1])
    · have hd₁m1 : d₁ = -1 := by rw [hc₁m1] at hmul; linarith
      exact hcd (by rw [← hc_eq, ← hd_eq, hc₁m1, hd₁m1])
  let a : Fin 3 → ℤ := ![c, d, c₁ * d₁]
  have hsq : ∀ i : Fin 3, Squarefree (a i) := fun i ↦ by fin_cases i <;> assumption
  have hne1 : ∀ i : Fin 3, a i ≠ 1 := fun i ↦ by fin_cases i <;> assumption
  rw [show ![c, d, c₁ * d₁] = a from rfl, theorem1 (le_refl 3) hsq hne1]
  have hcond1 :
      Theorem1ConditionOne a ↔
        (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ c →
          legendreSym p d = 1 ∨ legendreSym p (c₁ * d₁) = 1) ∧
        (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p : ℤ) ∣ d →
          legendreSym p c = 1 ∨ legendreSym p (c₁ * d₁) = 1) := by
    constructor
    · intro hcond
      rw [theorem1ConditionOne_def] at hcond
      rcases hcond with ⟨T, hTodd, hTsq, hTcond⟩
      obtain rfl := eq_univ_of_odd_isSquare_prod_three hsq hne1 hTodd hTsq
      refine ⟨fun p hp hp2 hpc ↦ ?_, fun p hp hp2 hpd ↦ ?_⟩
      · obtain ⟨i, hi0, hleg⟩ := hTcond 0 (Finset.mem_univ 0) p hp2 hpc
        fin_cases i
        · exact absurd rfl hi0
        · exact Or.inl hleg
        · exact Or.inr hleg
      · obtain ⟨i, hi1, hleg⟩ := hTcond 1 (Finset.mem_univ 1) p hp2 hpd
        fin_cases i
        · exact Or.inl hleg
        · exact absurd rfl hi1
        · exact Or.inr hleg
    · rintro ⟨hc_cond, hd_cond⟩
      rw [theorem1ConditionOne_def]
      refine ⟨Finset.univ, ⟨1, rfl⟩, ⟨r * c₁ * d₁, ?_⟩, ?_⟩
      · rw [Fin.prod_univ_three]
        dsimp [a]
        calc c * d * (c₁ * d₁) = (r * c₁) * (r * d₁) * (c₁ * d₁) := by rw [hc_eq, hd_eq]
          _ = (r * c₁ * d₁) * (r * c₁ * d₁) := by ring
      · intro j _ p hp hp2 hpj
        fin_cases j
        · rcases hc_cond p hp2 hpj with hleg | hleg
          · exact ⟨1, by decide, hleg⟩
          · exact ⟨2, by decide, hleg⟩
        · rcases hd_cond p hp2 hpj with hleg | hleg
          · exact ⟨0, by decide, hleg⟩
          · exact ⟨2, by decide, hleg⟩
        · have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
          have hzero : legendreSym p (c₁ * d₁) = 0 := legendreSym_eq_zero_of_dvd hpj
          rcases hp_int.dvd_mul.mp hpj with hpc₁ | hpd₁
          · rcases hc_cond p hp2 (dvd_trans hpc₁ hc₁_dvd) with hleg | hleg
            · exact ⟨1, by decide, hleg⟩
            · rw [hzero] at hleg; omega
          · rcases hd_cond p hp2 (dvd_trans hpd₁ hd₁_dvd) with hleg | hleg
            · exact ⟨0, by decide, hleg⟩
            · rw [hzero] at hleg; omega
  rw [hcond1, theorem1ConditionTwo_three_iff, and_assoc]

/-- Example 1 of Section 5: `(x^2 - 13)(x^2 - 17)(x^2 - 221)` has roots modulo every positive
integer but no rational root. -/
theorem example1_roots_and_no_rational_root :
    HasRootModPos (quadFactorPoly ![13, 17, 221]) ∧
      ¬ HasRationalRoot (quadFactorPoly ![13, 17, 221]) :=
  theorem1_nonvacuous.2.2.2.2.2.2

private lemma zmod11_31 : ((31 : ℤ) : ZMod 11) ≠ 0 ∧ ((31 : ℤ) : ZMod 11) = 3 * 3 := by decide

private lemma zmod19_7 : ((7 : ℤ) : ZMod 19) ≠ 0 ∧ ((7 : ℤ) : ZMod 19) = 8 * 8 := by decide

private lemma zmod7_11 : ((11 : ℤ) : ZMod 7) ≠ 0 ∧ ((11 : ℤ) : ZMod 7) = 2 * 2 := by decide

private lemma zmod31_19 : ((19 : ℤ) : ZMod 31) ≠ 0 ∧ ((19 : ℤ) : ZMod 31) = 9 * 9 := by decide

private lemma dvd_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q) : p = q :=
  ((Nat.dvd_prime hq).mp hdvd).resolve_left hp.ne_one

private lemma example2_3_base_squarefree (a4 : ℤ) (h4 : Squarefree a4) :
    ∀ i : Fin 5, Squarefree (![7, 11, 19, 31, a4] i) := by
  intro i
  fin_cases i
  · exact Int.squarefree_natCast.mpr (by decide : Nat.Prime 7).squarefree
  · exact Int.squarefree_natCast.mpr (by decide : Nat.Prime 11).squarefree
  · exact Int.squarefree_natCast.mpr (by decide : Nat.Prime 19).squarefree
  · exact Int.squarefree_natCast.mpr (by decide : Nat.Prime 31).squarefree
  · exact h4

/-- Example 2 of Section 5: `(x^2 - 7)(x^2 - 11)(x^2 - 19)(x^2 - 31)(x^2 - 209)` has roots
modulo every positive integer but no rational root. -/
theorem example2_roots_and_no_rational_root :
    HasRootModPos (quadFactorPoly ![7, 11, 19, 31, 209]) ∧
      ¬ HasRationalRoot (quadFactorPoly ![7, 11, 19, 31, 209]) := by
  let a : Fin 5 → ℤ := ![7, 11, 19, 31, 209]
  have h11 : Nat.Prime 11 := by decide
  have h19 : Nat.Prime 19 := by decide
  have hsq209 : Squarefree (209 : ℤ) := by
    simpa using Int.squarefree_natCast.mpr
      ((Nat.squarefree_mul (by decide : Nat.Coprime 11 19)).mpr ⟨h11.squarefree, h19.squarefree⟩)
  have hsq : ∀ i : Fin 5, Squarefree (a i) := example2_3_base_squarefree 209 hsq209
  have hne1 : ∀ i : Fin 5, a i ≠ 1 := fun i ↦ by fin_cases i <;> decide
  have h1 : Theorem1ConditionOne a := by
    rw [theorem1ConditionOne_def]
    refine ⟨({1, 2, 4} : Finset (Fin 5)), ⟨1, rfl⟩, ⟨209, by decide⟩, ?_⟩
    intro j hjT p hp _ hpaj
    have hpaj_nat : p ∣ (a j).natAbs := Int.natCast_dvd.mp hpaj
    fin_cases j
    · simp at hjT
    · obtain rfl := dvd_prime_eq hp.out h11 hpaj_nat
      exact ⟨3, by decide, (legendreSym.eq_one_iff 11 zmod11_31.1).mpr ⟨3, zmod11_31.2⟩⟩
    · obtain rfl := dvd_prime_eq hp.out h19 hpaj_nat
      exact ⟨0, by decide, (legendreSym.eq_one_iff 19 zmod19_7.1).mpr ⟨8, zmod19_7.2⟩⟩
    · simp at hjT
    · rcases hp.out.dvd_mul.mp (by simpa [a] using hpaj_nat : p ∣ 11 * 19) with hp11 | hp19
      · obtain rfl := dvd_prime_eq hp.out h11 hp11
        exact ⟨3, by decide, (legendreSym.eq_one_iff 11 zmod11_31.1).mpr ⟨3, zmod11_31.2⟩⟩
      · obtain rfl := dvd_prime_eq hp.out h19 hp19
        exact ⟨0, by decide, (legendreSym.eq_one_iff 19 zmod19_7.1).mpr ⟨8, zmod19_7.2⟩⟩
  have h2 : Theorem1ConditionTwo a := by
    rw [theorem1ConditionTwo_def]; exact ⟨4, 26, by decide, by decide⟩
  exact theorem1_no_rational_root (by decide : 3 ≤ 5) hsq hne1 h1 h2

/-- Example 3 of Section 5: `(x^2 - 7)(x^2 - 11)(x^2 - 19)(x^2 - 31)(x^2 - 45353)` has roots
modulo every positive integer but no rational root. -/
theorem example3_roots_and_no_rational_root :
    HasRootModPos (quadFactorPoly ![7, 11, 19, 31, 45353]) ∧
      ¬ HasRationalRoot (quadFactorPoly ![7, 11, 19, 31, 45353]) := by
  let a : Fin 5 → ℤ := ![7, 11, 19, 31, 45353]
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h31 : Nat.Prime 31 := by decide
  have hsq45353 : Squarefree (45353 : ℤ) := by
    have h77 := (Nat.squarefree_mul (by decide : Nat.Coprime 7 11)).mpr
      ⟨h7.squarefree, h11.squarefree⟩
    have h589 := (Nat.squarefree_mul (by decide : Nat.Coprime 19 31)).mpr
      ⟨h19.squarefree, h31.squarefree⟩
    simpa using Int.squarefree_natCast.mpr
      ((Nat.squarefree_mul (by decide : Nat.Coprime (7 * 11) (19 * 31))).mpr ⟨h77, h589⟩)
  have hsq : ∀ i : Fin 5, Squarefree (a i) := example2_3_base_squarefree 45353 hsq45353
  have hne1 : ∀ i : Fin 5, a i ≠ 1 := fun i ↦ by fin_cases i <;> decide
  have h1 : Theorem1ConditionOne a := by
    rw [theorem1ConditionOne_def]
    refine ⟨Finset.univ, ⟨2, rfl⟩, ⟨45353, by decide⟩, ?_⟩
    intro j _ p hp _ hpaj
    have hpaj_nat : p ∣ (a j).natAbs := Int.natCast_dvd.mp hpaj
    fin_cases j
    · obtain rfl := dvd_prime_eq hp.out h7 hpaj_nat
      exact ⟨1, by decide, (legendreSym.eq_one_iff 7 zmod7_11.1).mpr ⟨2, zmod7_11.2⟩⟩
    · obtain rfl := dvd_prime_eq hp.out h11 hpaj_nat
      exact ⟨3, by decide, (legendreSym.eq_one_iff 11 zmod11_31.1).mpr ⟨3, zmod11_31.2⟩⟩
    · obtain rfl := dvd_prime_eq hp.out h19 hpaj_nat
      exact ⟨0, by decide, (legendreSym.eq_one_iff 19 zmod19_7.1).mpr ⟨8, zmod19_7.2⟩⟩
    · obtain rfl := dvd_prime_eq hp.out h31 hpaj_nat
      exact ⟨2, by decide, (legendreSym.eq_one_iff 31 zmod31_19.1).mpr ⟨9, zmod31_19.2⟩⟩
    · rcases hp.out.dvd_mul.mp (by simpa [a] using hpaj_nat : p ∣ (7 * 11) * (19 * 31))
        with hp77 | hp589
      · rcases hp.out.dvd_mul.mp hp77 with hp7 | hp11
        · obtain rfl := dvd_prime_eq hp.out h7 hp7
          exact ⟨1, by decide, (legendreSym.eq_one_iff 7 zmod7_11.1).mpr ⟨2, zmod7_11.2⟩⟩
        · obtain rfl := dvd_prime_eq hp.out h11 hp11
          exact ⟨3, by decide, (legendreSym.eq_one_iff 11 zmod11_31.1).mpr ⟨3, zmod11_31.2⟩⟩
      · rcases hp.out.dvd_mul.mp hp589 with hp19 | hp31
        · obtain rfl := dvd_prime_eq hp.out h19 hp19
          exact ⟨0, by decide, (legendreSym.eq_one_iff 19 zmod19_7.1).mpr ⟨8, zmod19_7.2⟩⟩
        · obtain rfl := dvd_prime_eq hp.out h31 hp31
          exact ⟨2, by decide, (legendreSym.eq_one_iff 31 zmod31_19.1).mpr ⟨9, zmod31_19.2⟩⟩
  have h2 : Theorem1ConditionTwo a := by
    rw [theorem1ConditionTwo_def]; exact ⟨4, 5669, by decide, by decide⟩
  exact theorem1_no_rational_root (by decide : 3 ≤ 5) hsq hne1 h1 h2

end Papers.arxiv_2102_08379
