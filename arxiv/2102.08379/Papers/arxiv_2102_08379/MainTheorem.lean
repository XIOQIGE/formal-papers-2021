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
public import Papers.arxiv_2102_08379.Defs

import PaperLib.NumberTheory.LegendreSymbol.PrimePowerSquares
import PaperLib.NumberTheory.LegendreSymbol.QuadraticCovering
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Papers.arxiv_2102_08379.Lemmas

/-!
# Main Theorem: Roots Modulo Every Positive Integer Without Rational Roots

Proof of the main characterization theorem (necessity and sufficiency) for polynomials of the form
`∏ i : Fin n, (X ^ 2 - C (a i))` with square-free integer constant terms `a i ≠ 1` to have roots
modulo every positive integer, together with the rational-root obstruction and a concrete
three-factor witness, from Bhawesh Mishra's `arXiv:2102.08379v1` (proved under standard Lean
axioms).

## Main declarations

- `theorem1_necessity`: necessity of `Theorem1ConditionOne a ∧ Theorem1ConditionTwo a` for
  `HasRootModPos (quadFactorPoly a)` when `3 ≤ n`, each `a i` is square-free, and `a i ≠ 1`.
- `theorem1_sufficiency`: sufficiency of `Theorem1ConditionOne a ∧ Theorem1ConditionTwo a` for
  `HasRootModPos (quadFactorPoly a)` when each `a i ≠ 0`.
- `theorem1`: full if-and-only-if characterization of `HasRootModPos (quadFactorPoly a)`.
- `theorem1_no_rational_root`: combined local solvability and absence of rational roots under
  `Theorem1ConditionOne a` and `Theorem1ConditionTwo a`.
- `theorem1_nonvacuous`: concrete intended-domain inhabitation witness `![13, 17, 221]`.

## Source correspondence

- `theorem1`, `theorem1_necessity`, and `theorem1_sufficiency` formalize Theorem 1 and its proof
  in Sections 1 and 4 (`Intersective_2.tex`, lines 64--82 and 146--165).
- `theorem1_no_rational_root` formalizes the rational-root consequence immediately following
  Theorem 1 (`Intersective_2.tex`, line 85).
- `theorem1_nonvacuous` instantiates Example 1 of Section 5 (`Intersective_2.tex`, lines
  197--199).
-/

public section

namespace Papers.arxiv_2102_08379

private lemma exists_eval_modEq_zero_of_isSquare {n : ℕ} (a : Fin n → ℤ) {m : ℕ}
    {i : Fin n} (hsq : IsSquare (a i : ZMod m)) :
    ∃ x : ℤ, (quadFactorPoly a).eval x ≡ 0 [ZMOD m] := by
  obtain ⟨x, hx⟩ := (ZMod.isSquare_intCast_iff_modEq m (a i)).mp hsq
  refine ⟨x, Int.modEq_zero_iff_dvd.mpr ?_⟩
  rw [quadFactorPoly_eval]
  have hdvd : (m : ℤ) ∣ x ^ 2 - a i := Int.modEq_iff_dvd.mp hx.symm
  exact hdvd.trans (Finset.dvd_prod_of_mem (fun j ↦ x ^ 2 - a j) (Finset.mem_univ i))

private lemma not_exists_sub_modEq_zero_of_not_isSquare {a : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare (a : ZMod m)) : ¬ ∃ x : ℤ, x ^ 2 - a ≡ 0 [ZMOD m] := by
  rintro ⟨x, hx⟩
  apply hnsq
  refine (ZMod.isSquare_intCast_iff_modEq m a).mpr ⟨x, ?_⟩
  exact (Int.modEq_iff_dvd.mpr (Int.modEq_zero_iff_dvd.mp hx)).symm

private lemma mod_eq_zero_of_quadFactorPoly_eval_modEq_zero {n : ℕ} (a : Fin n → ℤ)
    {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : (quadFactorPoly a).eval x ≡ 0 [ZMOD p]) :
    ∃ i : Fin n, IsSquare (a i : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ∣ ∏ i : Fin n, (x ^ 2 - a i) := by
    simpa [quadFactorPoly_eval] using Int.modEq_zero_iff_dvd.mp hx
  have hzero : ((∏ i : Fin n, (x ^ 2 - a i) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  simp only [Int.cast_prod, Int.cast_sub, Int.cast_pow, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hzero
  obtain ⟨i, hi⟩ := hzero
  refine ⟨i, (x : ZMod p), ?_⟩
  rw [← sq]
  exact (sub_eq_zero.mp hi).symm

/-- Necessity direction of Theorem 1: if `quadFactorPoly a` has a root modulo every positive
integer, with `3 ≤ n` and each `a i` square-free and different from `1`, then both
`Theorem1ConditionOne a` and `Theorem1ConditionTwo a` hold. -/
theorem theorem1_necessity {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℤ}
    (hsq : ∀ i, Squarefree (a i)) (hne1 : ∀ i, a i ≠ 1)
    (hroot : HasRootModPos (quadFactorPoly a)) :
    Theorem1ConditionOne a ∧ Theorem1ConditionTwo a := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn
  have hne0 : ∀ i, a i ≠ 0 := fun i ↦ (hsq i).ne_zero
  rw [HasRootModPos_def] at hroot
  constructor
  · rw [theorem1ConditionOne_def]
    have hcov :
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ ∏ i : Fin n, a i →
          ∃ i : Fin n, IsSquare (a i : ZMod p) := by
      intro p hp _
      obtain ⟨x, hx⟩ := hroot p hp.pos
      exact mod_eq_zero_of_quadFactorPoly_eval_modEq_zero a hp hx
    obtain ⟨T, hTodd, hTsq⟩ := (lemma1_quadratic_covering a hne0).mp hcov
    refine ⟨T, hTodd, hTsq, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨j, _, p, hp, hp2, hpaj, hnone⟩ := hnot
    have hleg_ne : ∀ i : Fin n, legendreSym p (a i) ≠ 1 := by
      intro i
      by_cases hij : i = j
      · subst hij
        have hzero : (a i : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpaj
        rw [(legendreSym.eq_zero_iff p (a i)).mpr hzero]
        decide
      · exact hnone i hij
    have hno : ∀ i : Fin n, ¬ ∃ x : ℤ, x ^ 2 - a i ≡ 0 [ZMOD (p ^ 2)] := fun i ↦
      not_exists_sub_modEq_zero_of_not_isSquare
        (lemma2_not_isSquare_prime_sq hp2 (hsq i) (hleg_ne i))
    have hfail := lemma3_prod_not_solvable_pow_mul hn0 a hp.out 2 hno
    exact hfail (hroot (p ^ (2 * n)) (pow_pos hp.out.pos _))
  · by_contra h2
    rw [theorem1ConditionTwo_def] at h2
    have hno : ∀ i : Fin n, ¬ ∃ x : ℤ, x ^ 2 - a i ≡ 0 [ZMOD (2 ^ 3)] := by
      intro i
      have hi : ¬ ∃ m : ℤ, m ≠ 0 ∧ a i = 8 * m + 1 := fun ⟨m, hm, hm8⟩ ↦ h2 ⟨i, m, hm, hm8⟩
      have h8 : ¬ IsSquare (a i : ZMod 8) :=
        squarefree_not_isSquare_eight (hsq i) (hne1 i) hi
      exact not_exists_sub_modEq_zero_of_not_isSquare (by simpa using h8)
    have hfail := lemma3_prod_not_solvable_pow_mul hn0 a Nat.prime_two 3 hno
    exact hfail (hroot (2 ^ (3 * n)) (pow_pos (by decide : 0 < 2) _))

/-- Sufficiency direction of Theorem 1: if each `a i` is nonzero and both
`Theorem1ConditionOne a` and `Theorem1ConditionTwo a` hold, then `quadFactorPoly a` has a root
modulo every positive integer. -/
theorem theorem1_sufficiency {n : ℕ} {a : Fin n → ℤ} (hne0 : ∀ i, a i ≠ 0)
    (h1 : Theorem1ConditionOne a) (h2 : Theorem1ConditionTwo a) :
    HasRootModPos (quadFactorPoly a) := by
  rw [hasRootModPos_iff_prime_pow]
  intro p hp e he
  by_cases hp2 : p = 2
  · subst hp2
    rw [theorem1ConditionTwo_def] at h2
    obtain ⟨i, m, -, hai⟩ := h2
    have hodd : Odd (a i) := ⟨4 * m, by rw [hai]; ring⟩
    have hsq := (odd_two_pow_sq_forall_iff hodd).mpr ⟨m, hai⟩ e he
    exact exists_eval_modEq_zero_of_isSquare a hsq
  · have : Fact p.Prime := ⟨hp⟩
    rw [theorem1ConditionOne_def] at h1
    obtain ⟨T, hTodd, hTsq, hTcond⟩ := h1
    by_cases hpdvd : (p : ℤ) ∣ ∏ j ∈ T, a j
    · have h0 : ((∏ j ∈ T, a j : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd
      rw [Int.cast_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨j, hjT, hj0⟩ := h0
      have hpaj : (p : ℤ) ∣ a j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hj0
      obtain ⟨i, -, hleg⟩ := hTcond j hjT p hp2 hpaj
      have hpai : ¬ (p : ℤ) ∣ a i := by
        intro hdvd
        have hzero : (a i : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
        rw [(legendreSym.eq_zero_iff p (a i)).mpr hzero] at hleg
        omega
      exact exists_eval_modEq_zero_of_isSquare a ((odd_prime_pow_sq_iff hp2 he hpai).mpr hleg)
    · have hcov :=
        (ZMod.exists_isSquare_mod_prime_finset_iff_exists_odd_card_isSquare_prod T a
          (fun j _ ↦ hne0 j)).mpr ⟨T, Finset.Subset.rfl, hTodd, hTsq⟩
      obtain ⟨j, hjT, hjsq⟩ := hcov p hp hpdvd
      have hpaj : ¬ (p : ℤ) ∣ a j := fun hdvd ↦
        hpdvd (hdvd.trans (Finset.dvd_prod_of_mem a hjT))
      have haj0 : (a j : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hleg : legendreSym p (a j) = 1 := (legendreSym.eq_one_iff p haj0).mpr hjsq
      exact exists_eval_modEq_zero_of_isSquare a ((odd_prime_pow_sq_iff hp2 he hpaj).mpr hleg)

/-- Main characterization (Theorem 1): for `3 ≤ n` and square-free integers `a i ≠ 1`,
`quadFactorPoly a` has a root modulo every positive integer if and only if both
`Theorem1ConditionOne a` and `Theorem1ConditionTwo a` hold. -/
theorem theorem1 {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℤ} (hsq : ∀ i, Squarefree (a i))
    (hne1 : ∀ i, a i ≠ 1) :
    HasRootModPos (quadFactorPoly a) ↔ Theorem1ConditionOne a ∧ Theorem1ConditionTwo a :=
  ⟨theorem1_necessity hn hsq hne1,
    fun ⟨h1, h2⟩ ↦ theorem1_sufficiency (fun i ↦ (hsq i).ne_zero) h1 h2⟩

/-- Combined local-global obstruction: under the hypotheses of Theorem 1 together with
`Theorem1ConditionOne a` and `Theorem1ConditionTwo a`, `quadFactorPoly a` has a root modulo every
positive integer but has no rational root. -/
theorem theorem1_no_rational_root {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℤ}
    (hsq : ∀ i, Squarefree (a i)) (hne1 : ∀ i, a i ≠ 1)
    (h1 : Theorem1ConditionOne a) (h2 : Theorem1ConditionTwo a) :
    HasRootModPos (quadFactorPoly a) ∧ ¬ HasRationalRoot (quadFactorPoly a) :=
  ⟨(theorem1 hn hsq hne1).mpr ⟨h1, h2⟩, no_rational_root_of_squarefree_ne_one hsq hne1⟩

private lemma zmod13_17_ne_zero : ((17 : ℤ) : ZMod 13) ≠ 0 := by decide

private lemma zmod13_17_eq_sq : ((17 : ℤ) : ZMod 13) = 2 * 2 := by decide

private lemma zmod17_13_ne_zero : ((13 : ℤ) : ZMod 17) ≠ 0 := by decide

private lemma zmod17_13_eq_sq : ((13 : ℤ) : ZMod 17) = 8 * 8 := by decide

/-- Concrete non-degenerate witness `(X^2 - 13)(X^2 - 17)(X^2 - 221)`: all hypotheses of
`theorem1_no_rational_root` hold jointly, yielding roots modulo every positive integer and no
rational root. -/
theorem theorem1_nonvacuous :
    let a : Fin 3 → ℤ := ![13, 17, 221]
    3 ≤ (3 : ℕ) ∧ (∀ i, Squarefree (a i)) ∧ (∀ i, a i ≠ 1) ∧ Function.Injective a ∧
      Theorem1ConditionOne a ∧ Theorem1ConditionTwo a ∧
      HasRootModPos (quadFactorPoly a) ∧ ¬ HasRationalRoot (quadFactorPoly a) := by
  let a : Fin 3 → ℤ := ![13, 17, 221]
  have h3 : 3 ≤ (3 : ℕ) := by decide
  have hsq13 : Squarefree (13 : ℤ) :=
    Int.squarefree_natCast.mpr (by decide : Nat.Prime 13).squarefree
  have hsq17 : Squarefree (17 : ℤ) :=
    Int.squarefree_natCast.mpr (by decide : Nat.Prime 17).squarefree
  have hsq221 : Squarefree (221 : ℤ) := by
    rw [Int.squarefree_iff_prime_sq_not_dvd]
    intro p hp hdvd
    have hp_nat : p ^ 2 ∣ 13 * 17 := Int.natCast_dvd.mp hdvd
    have hp_dvd : p ∣ 13 * 17 := dvd_trans (dvd_pow_self p two_ne_zero) hp_nat
    rcases hp.dvd_mul.mp hp_dvd with hp13 | hp17
    · have hp_eq : p = 13 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hp13).resolve_left hp.ne_one
      subst hp_eq
      exact absurd hp_nat (by decide)
    · have hp_eq : p = 17 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp hp17).resolve_left hp.ne_one
      subst hp_eq
      exact absurd hp_nat (by decide)
  have hsq : ∀ i : Fin 3, Squarefree (a i) := by
    intro i
    fin_cases i <;> assumption
  have hne1 : ∀ i : Fin 3, a i ≠ 1 := by
    intro i
    fin_cases i <;> decide
  have hinj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have h1 : Theorem1ConditionOne a := by
    rw [theorem1ConditionOne_def]
    refine ⟨Finset.univ, ⟨1, rfl⟩, ⟨221, by decide⟩, ?_⟩
    intro j _ p hp _ hpaj
    have hpaj_nat : p ∣ (a j).natAbs := Int.natCast_dvd.mp hpaj
    fin_cases j
    · have hp13 : p = 13 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hpaj_nat).resolve_left hp.out.ne_one
      subst hp13
      exact ⟨1, by decide, (legendreSym.eq_one_iff 13 zmod13_17_ne_zero).mpr ⟨2, zmod13_17_eq_sq⟩⟩
    · have hp17 : p = 17 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp hpaj_nat).resolve_left hp.out.ne_one
      subst hp17
      exact ⟨0, by decide, (legendreSym.eq_one_iff 17 zmod17_13_ne_zero).mpr ⟨8, zmod17_13_eq_sq⟩⟩
    · have hp_dvd : p ∣ 13 * 17 := by simpa [a] using hpaj_nat
      rcases hp.out.dvd_mul.mp hp_dvd with hp13 | hp17
      · have hp_eq : p = 13 :=
          ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hp13).resolve_left hp.out.ne_one
        subst hp_eq
        exact ⟨1, by decide,
          (legendreSym.eq_one_iff 13 zmod13_17_ne_zero).mpr ⟨2, zmod13_17_eq_sq⟩⟩
      · have hp_eq : p = 17 :=
          ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp hp17).resolve_left hp.out.ne_one
        subst hp_eq
        exact ⟨0, by decide,
          (legendreSym.eq_one_iff 17 zmod17_13_ne_zero).mpr ⟨8, zmod17_13_eq_sq⟩⟩
  have h2 : Theorem1ConditionTwo a := by
    rw [theorem1ConditionTwo_def]
    exact ⟨1, 2, by decide, by decide⟩
  have hmain := theorem1_no_rational_root h3 hsq hne1 h1 h2
  exact ⟨h3, hsq, hne1, hinj, h1, h2, hmain.1, hmain.2⟩

end Papers.arxiv_2102_08379
