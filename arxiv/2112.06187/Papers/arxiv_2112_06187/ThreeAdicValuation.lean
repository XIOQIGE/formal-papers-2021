module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russelle Guadalupe, "On the $3$-adic
   valuation of the Narayana numbers", arXiv:2112.06187, https://arxiv.org/abs/2112.06187.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2112_06187.Preliminaries
import Mathlib.Data.Int.ModEq

/-!
# The $3$-adic Valuation of the Narayana Numbers

This module formalizes Section 3 and the main valuation formula of Russelle Guadalupe's paper *On
the $3$-adic valuation of the Narayana numbers* (`arXiv:2112.06187`) under standard Lean axioms.
Using the shift-convolution identities for the Narayana sequence $\{a_n\}_{n \ge 0}$, we establish
the $3$-adic lifting congruences modulo $3^{n + 3}$ at indices $8 s \cdot 3^n + j$ ($j \in \{0, 1,
2\}$), derive each of the seven modular congruence cases modulo $8$ and modulo $24$, and assemble
the complete characterization of $\nu_3(a_n)$ for all integers $n \ge 1$.

## Main declarations

* `Papers.arxiv_2112_06187.narayana_eight_mul_three_pow_modEq`: for all integers $s \ge 1$ and
  $n \ge 1$, the congruences $a_{8 s \cdot 3^n} \equiv 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$,
  $a_{8 s \cdot 3^n + 1} \equiv 1 + s \cdot 3^{n + 1} + 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$, and
  $a_{8 s \cdot 3^n + 2} \equiv 1 + 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_eq_zero`: $\nu_3(a_n) = 0$ when
  $n \equiv k \pmod{8}$ with $k \in \{1, 2, 3, 4, 6\}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_eq_one`: $\nu_3(a_n) = 1$ when
  $n \equiv k \pmod{24}$ with $k \in \{5, 7, 13, 15\}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_eq_two`: $\nu_3(a_n) = 2$ when
  $n \equiv 8 \pmod{24}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_modEq_twentyThree`:
  $\nu_3(a_n) = \nu_3(n + 1) + 1$ when $n \equiv 23 \pmod{24}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_modEq_twentyOne`:
  $\nu_3(a_n) = \nu_3(n + 3) + 1$ when $n \equiv 21 \pmod{24}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_modEq_zero`: $\nu_3(a_n) = \nu_3(n) + 2$
  when $n \ge 1$ and $n \equiv 0 \pmod{24}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_modEq_sixteen`:
  $\nu_3(a_n) = \nu_3(n + 8) + 2$ when $n \equiv 16 \pmod{24}$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana`: the unified formula for $\nu_3(a_n)$ for
  all integers $n \ge 1$.

## Source correspondence

* : `narayana_eight_mul_three_pow_modEq`.
* Section 3, cases (a)–(g): `padicValNat_three_narayana_eq_zero`,
  `padicValNat_three_narayana_eq_one`, `padicValNat_three_narayana_eq_two`,
  `padicValNat_three_narayana_modEq_twentyThree`, `padicValNat_three_narayana_modEq_twentyOne`,
  `padicValNat_three_narayana_modEq_zero`, `padicValNat_three_narayana_modEq_sixteen`.
* : `padicValNat_three_narayana`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06187

/-! ### 1. Fast linear evaluation and modular periodicity -/

private def narayanaStep : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => (b, c, c + a)

private def narayanaFast (n : ℕ) : ℕ :=
  (narayanaStep^[n] (0, 1, 1)).1

private lemma narayanaStep_iterate_eq :
    ∀ n : ℕ, narayanaStep^[n] (0, 1, 1) = (narayana n, narayana (n + 1), narayana (n + 2))
  | 0 => by
    simp [narayana_zero, narayana_one, narayana_two]
  | n + 1 => by
    rw [Function.iterate_succ_apply', narayanaStep_iterate_eq n]
    simp [narayanaStep, narayana_add_three]

private lemma narayana_eq_fast (n : ℕ) : narayana n = narayanaFast n := by
  simp [narayanaFast, narayanaStep_iterate_eq]

private lemma narayana_twentyOne : narayana 21 = 1278 := by
  rw [narayana_eq_fast]; decide

private lemma narayana_twentyTwo : narayana 22 = 1873 := by
  rw [narayana_eq_fast]; decide

private lemma narayana_twentyThree : narayana 23 = 2745 := by
  rw [narayana_eq_fast]; decide

private lemma narayana_twentyFour : narayana 24 = 4023 := by
  rw [narayana_eq_fast]; decide

private lemma narayana_twentyFive : narayana 25 = 5896 := by
  rw [narayana_eq_fast]; decide

private lemma narayana_twentySix : narayana 26 = 8641 := by
  rw [narayana_eq_fast]; decide

private def modStep (m : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => (b, c, (c + a) % m)

private lemma modStep_iterate_eq (m : ℕ) :
    ∀ n : ℕ, (modStep m)^[n] (0, 1 % m, 1 % m) =
      (narayana n % m, narayana (n + 1) % m, narayana (n + 2) % m)
  | 0 => by
    simp [narayana_zero, narayana_one, narayana_two]
  | n + 1 => by
    rw [Function.iterate_succ_apply', modStep_iterate_eq m n]
    simp [modStep, narayana_add_three, Nat.add_mod]

private lemma narayana_mod_period_of_iterate {m p : ℕ}
    (hper : (modStep m)^[p] (0, 1 % m, 1 % m) = (0, 1 % m, 1 % m)) :
    ∀ q r : ℕ, narayana (r + p * q) % m = narayana r % m := by
  intro q r
  have hit : ∀ j : ℕ, (modStep m)^[p * j] (0, 1 % m, 1 % m) = (0, 1 % m, 1 % m) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  have h1 := modStep_iterate_eq m (r + p * q)
  rw [Function.iterate_add_apply, hit q, modStep_iterate_eq m r] at h1
  exact congrArg Prod.fst h1.symm

private lemma narayana_mod_three_period (q r : ℕ) :
    narayana (r + 8 * q) % 3 = narayana r % 3 :=
  narayana_mod_period_of_iterate (by decide) q r

private lemma narayana_mod_nine_period (q r : ℕ) :
    narayana (r + 24 * q) % 9 = narayana r % 9 :=
  narayana_mod_period_of_iterate (by decide) q r

/-! ### 2. Congruence modulo $3^{n + 3}$ at multiples of $8 \cdot 3^n$ -/

private lemma narayana_twentyFour_mul_zmodEq {s : ℕ} (hs : 1 ≤ s) :
    (narayana (24 * s) : ℤ) ≡ 54 * (s : ℤ) [ZMOD 81] ∧
      (narayana (24 * s + 1) : ℤ) ≡ 1 + 63 * (s : ℤ) [ZMOD 81] ∧
      (narayana (24 * s + 2) : ℤ) ≡ 1 + 54 * (s : ℤ) [ZMOD 81] := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [Nat.mul_one, narayana_twentyFour, narayana_twentyFive, narayana_twentySix]
    decide
  | succ s _ ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have ha21 : (narayana 21 : ℤ) ≡ 63 [ZMOD 81] := by rw [narayana_twentyOne]; decide
    have ha22 : (narayana 22 : ℤ) ≡ 10 [ZMOD 81] := by rw [narayana_twentyTwo]; decide
    have ha23 : (narayana 23 : ℤ) ≡ -9 [ZMOD 81] := by rw [narayana_twentyThree]; decide
    have ha24 : (narayana 24 : ℤ) ≡ 54 [ZMOD 81] := by rw [narayana_twentyFour]; decide
    have ha25 : (narayana 25 : ℤ) ≡ 64 [ZMOD 81] := by rw [narayana_twentyFive]; decide
    have heq0 : (narayana (24 * (s + 1)) : ℤ) =
        (narayana 23 : ℤ) * narayana (24 * s + 2) +
          (narayana 21 : ℤ) * narayana (24 * s + 1) +
          (narayana 22 : ℤ) * narayana (24 * s) := by
      rw [show 24 * (s + 1) = 24 + 24 * s by ring]
      exact_mod_cast narayana_add_eq (by decide : 3 ≤ 24) (24 * s)
    have heq1 : (narayana (24 * (s + 1) + 1) : ℤ) =
        (narayana 24 : ℤ) * narayana (24 * s + 2) +
          (narayana 22 : ℤ) * narayana (24 * s + 1) +
          (narayana 23 : ℤ) * narayana (24 * s) := by
      rw [show 24 * (s + 1) + 1 = 25 + 24 * s by ring]
      exact_mod_cast narayana_add_eq (by decide : 3 ≤ 25) (24 * s)
    have heq2 : (narayana (24 * (s + 1) + 2) : ℤ) =
        (narayana 25 : ℤ) * narayana (24 * s + 2) +
          (narayana 23 : ℤ) * narayana (24 * s + 1) +
          (narayana 24 : ℤ) * narayana (24 * s) := by
      rw [show 24 * (s + 1) + 2 = 26 + 24 * s by ring]
      exact_mod_cast narayana_add_eq (by decide : 3 ≤ 26) (24 * s)
    refine ⟨?_, ?_, ?_⟩
    · rw [heq0, Nat.cast_add, Nat.cast_one]
      refine ((ha23.mul ih2).add (ha21.mul ih1) |>.add (ha22.mul ih0)).trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-49 * (s : ℤ), by ring⟩
    · rw [heq1, Nat.cast_add, Nat.cast_one]
      refine ((ha24.mul ih2).add (ha22.mul ih1) |>.add (ha23.mul ih0)).trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-37 * (s : ℤ), by ring⟩
    · rw [heq2, Nat.cast_add, Nat.cast_one]
      refine ((ha25.mul ih2).add (ha23.mul ih1) |>.add (ha24.mul ih0)).trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-71 * (s : ℤ), by ring⟩

private lemma narayana_eight_mul_three_pow_zmodEq {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (narayana (8 * s * 3 ^ n) : ℤ) ≡ 2 * (s : ℤ) * 3 ^ (n + 2) [ZMOD 3 ^ (n + 3)] ∧
      (narayana (8 * s * 3 ^ n + 1) : ℤ) ≡
        1 + (s : ℤ) * 3 ^ (n + 1) + 2 * (s : ℤ) * 3 ^ (n + 2) [ZMOD 3 ^ (n + 3)] ∧
      (narayana (8 * s * 3 ^ n + 2) : ℤ) ≡ 1 + 2 * (s : ℤ) * 3 ^ (n + 2) [ZMOD 3 ^ (n + 3)] := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hbase := narayana_twentyFour_mul_zmodEq hs
    rw [show 8 * s * 3 ^ 1 = 24 * s by ring]
    norm_num
    refine ⟨hbase.1.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩),
      hbase.2.1.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩),
      hbase.2.2.trans (by rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩)⟩
  | succ k hk ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    let K : ℕ := 8 * s * 3 ^ k
    have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hK_ge : 8 ≤ K := by
      calc
        8 = 8 * 1 * 1 := by ring
        _ ≤ 8 * s * 3 ^ k := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hs) h3k
    let Q : ℤ := (3 : ℤ) ^ (k - 1)
    have hpow1 : (3 : ℤ) ^ (k + 1) = 9 * Q := by
      dsimp [Q]
      rw [show k + 1 = k - 1 + 2 by omega, pow_add]
      ring
    have hpow2 : (3 : ℤ) ^ (k + 2) = 27 * Q := by
      dsimp [Q]
      rw [show k + 2 = k - 1 + 3 by omega, pow_add]
      ring
    have hpow3 : (3 : ℤ) ^ (k + 3) = 81 * Q := by
      dsimp [Q]
      rw [show k + 3 = k - 1 + 4 by omega, pow_add]
      ring
    have hpow4 : (3 : ℤ) ^ (k + 1 + 3) = 243 * Q := by
      dsimp [Q]
      rw [show k + 1 + 3 = k - 1 + 5 by omega, pow_add]
      ring
    obtain ⟨c₀, hc₀⟩ := Int.modEq_iff_add_fac.mp ih0.symm
    obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_add_fac.mp ih1.symm
    obtain ⟨c₂, hc₂⟩ := Int.modEq_iff_add_fac.mp ih2.symm
    rw [show 8 * s * 3 ^ k = K from rfl, hpow2, hpow3] at hc₀ hc₂
    rw [show 8 * s * 3 ^ k = K from rfl, hpow1, hpow2, hpow3] at hc₁
    have haK : (narayana K : ℤ) = 54 * (s : ℤ) * Q + 81 * c₀ * Q := by linarith
    have haKp1 : (narayana (K + 1) : ℤ) = 1 + 63 * (s : ℤ) * Q + 81 * c₁ * Q := by linarith
    have haKp2 : (narayana (K + 2) : ℤ) = 1 + 54 * (s : ℤ) * Q + 81 * c₂ * Q := by linarith
    have haKm2 : (narayana (K - 2) : ℤ) = (narayana (K + 1) : ℤ) - narayana K := by
      have hrec : (narayana (K + 1) : ℤ) = (narayana K : ℤ) + narayana (K - 2) := by
        have hr := narayana_rec (n := K + 1) (by omega)
        rw [Nat.add_sub_cancel, show K + 1 - 3 = K - 2 by omega] at hr
        exact_mod_cast hr
      linarith
    have haKm1 : (narayana (K - 1) : ℤ) = (narayana (K + 2) : ℤ) - narayana (K + 1) := by
      have hrec : (narayana (K + 2) : ℤ) = (narayana (K + 1) : ℤ) + narayana (K - 1) := by
        have hr := narayana_rec (n := K + 2) (by omega)
        rw [show K + 2 - 1 = K + 1 by omega, show K + 2 - 3 = K - 1 by omega] at hr
        exact_mod_cast hr
      linarith
    have h2K_eq : (narayana (2 * K) : ℤ) =
        (narayana K : ℤ) * narayana (K + 1) +
          (narayana (K - 2) : ℤ) * narayana K +
          (narayana (K - 1) : ℤ) * narayana (K - 1) := by
      have h := narayana_add_eq (m := K + 1) (by omega) (K - 1)
      rw [show K + 1 + (K - 1) = 2 * K by omega, Nat.add_sub_cancel,
        show K + 1 - 3 = K - 2 by omega, show K + 1 - 2 = K - 1 by omega,
        show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at h
      exact_mod_cast h
    have h2Kp1_eq : (narayana (2 * K + 1) : ℤ) =
        (narayana (K + 1) : ℤ) * narayana (K + 1) +
          (narayana (K - 1) : ℤ) * narayana K +
          (narayana K : ℤ) * narayana (K - 1) := by
      have h := narayana_add_eq (m := K + 2) (by omega) (K - 1)
      rw [show K + 2 + (K - 1) = 2 * K + 1 by omega, show K + 2 - 1 = K + 1 by omega,
        show K + 2 - 3 = K - 1 by omega, show K + 2 - 2 = K by omega,
        show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at h
      exact_mod_cast h
    have h2Kp2_eq : (narayana (2 * K + 2) : ℤ) =
        (narayana (K + 1) : ℤ) * narayana (K + 2) +
          (narayana (K - 1) : ℤ) * narayana (K + 1) +
          (narayana K : ℤ) * narayana K := by
      have h := narayana_add_eq (m := K + 2) (by omega) K
      rw [show K + 2 + K = 2 * K + 2 by omega, show K + 2 - 1 = K + 1 by omega,
        show K + 2 - 3 = K - 1 by omega, show K + 2 - 2 = K by omega] at h
      exact_mod_cast h
    let d₀ : ℤ :=
      27 * Q * c₂ ^ 2 - 54 * Q * c₁ * c₂ + 27 * Q * c₁ ^ 2 + 54 * Q * c₀ * c₁ -
        27 * Q * c₀ ^ 2 - 6 * Q * (s : ℤ) * c₂ + 42 * Q * (s : ℤ) * c₁ +
        6 * Q * (s : ℤ) * c₀ + 16 * Q * (s : ℤ) ^ 2
    let d₁ : ℤ :=
      27 * Q * c₁ ^ 2 + 54 * Q * c₀ * c₂ - 54 * Q * c₀ * c₁ + 36 * Q * (s : ℤ) * c₂ +
        6 * Q * (s : ℤ) * c₁ - 6 * Q * (s : ℤ) * c₀ + 12 * Q * (s : ℤ) ^ 2
    let d₂ : ℤ :=
      54 * Q * c₁ * c₂ - 27 * Q * c₁ ^ 2 + 27 * Q * c₀ ^ 2 + 42 * Q * (s : ℤ) * c₂ -
        6 * Q * (s : ℤ) * c₁ + 36 * Q * (s : ℤ) * c₀ + 23 * Q * (s : ℤ) ^ 2
    have ha2K : (narayana (2 * K) : ℤ) =
        108 * (s : ℤ) * Q + 162 * c₀ * Q + 81 * (s : ℤ) ^ 2 * Q ^ 2 + 243 * Q * d₀ := by
      rw [h2K_eq, haKm2, haKm1, haK, haKp1, haKp2]
      dsimp [d₀]; ring
    have ha2Kp1 : (narayana (2 * K + 1) : ℤ) =
        1 + 126 * (s : ℤ) * Q + 162 * c₁ * Q + 81 * (s : ℤ) ^ 2 * Q ^ 2 + 243 * Q * d₁ := by
      rw [h2Kp1_eq, haKm1, haK, haKp1, haKp2]
      dsimp [d₁]; ring
    have ha2Kp2 : (narayana (2 * K + 2) : ℤ) =
        1 + 108 * (s : ℤ) * Q + 162 * c₂ * Q + 162 * (s : ℤ) ^ 2 * Q ^ 2 + 243 * Q * d₂ := by
      rw [h2Kp2_eq, haKm1, haK, haKp1, haKp2]
      dsimp [d₂]; ring
    have h3K_idx : 8 * s * 3 ^ (k + 1) = 3 * K := by
      dsimp [K]; ring
    have h3K_eq : (narayana (3 * K) : ℤ) =
        (narayana (K - 1) : ℤ) * narayana (2 * K + 2) +
          ((narayana K : ℤ) - narayana (K - 1)) * narayana (2 * K + 1) +
          (narayana (K - 2) : ℤ) * narayana (2 * K) := by
      rw [show 3 * K = K + 2 * K by ring]
      exact narayana_add_eq_sub (by omega) (2 * K)
    have h3Kp1_eq : (narayana (3 * K + 1) : ℤ) =
        (narayana (2 * K + 2) : ℤ) * narayana K +
          (narayana (2 * K) : ℤ) * narayana (K - 1) +
          (narayana (2 * K + 1) : ℤ) * narayana (K - 2) := by
      have h := narayana_add_eq (m := 2 * K + 3) (by omega) (K - 2)
      rw [show 2 * K + 3 + (K - 2) = 3 * K + 1 by omega, show 2 * K + 3 - 1 = 2 * K + 2 by omega,
        show 2 * K + 3 - 3 = 2 * K by omega, show 2 * K + 3 - 2 = 2 * K + 1 by omega,
        show K - 2 + 2 = K by omega, show K - 2 + 1 = K - 1 by omega] at h
      exact_mod_cast h
    have h3Kp2_eq : (narayana (3 * K + 2) : ℤ) =
        (narayana (2 * K + 2) : ℤ) * narayana (K + 1) +
          (narayana (2 * K) : ℤ) * narayana K +
          (narayana (2 * K + 1) : ℤ) * narayana (K - 1) := by
      have h := narayana_add_eq (m := 2 * K + 3) (by omega) (K - 1)
      rw [show 2 * K + 3 + (K - 1) = 3 * K + 2 by omega, show 2 * K + 3 - 1 = 2 * K + 2 by omega,
        show 2 * K + 3 - 3 = 2 * K by omega, show 2 * K + 3 - 2 = 2 * K + 1 by omega,
        show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at h
      exact_mod_cast h
    rw [h3K_idx, show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring,
      hpow2, hpow3, hpow4]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd, Int.dvd_neg.symm, neg_sub, h3K_eq, haKm2, haKm1, haK, haKp1, haKp2,
        ha2K, ha2Kp1, ha2Kp2]
      exact ⟨d₀ + c₀ + 81 * Q * c₂ * d₂ - 81 * Q * c₂ * d₁ + 54 * Q * c₂ ^ 2 -
        81 * Q * c₁ * d₂ + 81 * Q * c₁ * d₁ + 81 * Q * c₁ * d₀ - 108 * Q * c₁ * c₂ +
        54 * Q * c₁ ^ 2 + 81 * Q * c₀ * d₁ - 81 * Q * c₀ * d₀ + 108 * Q * c₀ * c₁ -
        54 * Q * c₀ ^ 2 - 9 * Q * (s : ℤ) * d₂ + 63 * Q * (s : ℤ) * d₁ +
        9 * Q * (s : ℤ) * d₀ - 12 * Q * (s : ℤ) * c₂ + 84 * Q * (s : ℤ) * c₁ +
        12 * Q * (s : ℤ) * c₀ + 33 * Q * (s : ℤ) ^ 2 + 27 * Q ^ 2 * (s : ℤ) ^ 2 * c₂ +
        18 * Q ^ 2 * (s : ℤ) ^ 3, by ring⟩
    · rw [Int.modEq_iff_dvd, Int.dvd_neg.symm, neg_sub, h3Kp1_eq, haKm2, haKm1, haK, haKp1, haKp2,
        ha2K, ha2Kp1, ha2Kp2]
      exact ⟨d₁ + c₁ + 81 * Q * c₂ * d₀ + 81 * Q * c₁ * d₁ - 81 * Q * c₁ * d₀ +
        54 * Q * c₁ ^ 2 + 81 * Q * c₀ * d₂ - 81 * Q * c₀ * d₁ + 108 * Q * c₀ * c₂ -
        108 * Q * c₀ * c₁ + 54 * Q * (s : ℤ) * d₂ + 9 * Q * (s : ℤ) * d₁ -
        9 * Q * (s : ℤ) * d₀ + 72 * Q * (s : ℤ) * c₂ + 12 * Q * (s : ℤ) * c₁ -
        12 * Q * (s : ℤ) * c₀ + 25 * Q * (s : ℤ) ^ 2 + 27 * Q ^ 2 * (s : ℤ) ^ 2 * c₂ +
        27 * Q ^ 2 * (s : ℤ) ^ 2 * c₀ + 36 * Q ^ 2 * (s : ℤ) ^ 3, by ring⟩
    · rw [Int.modEq_iff_dvd, Int.dvd_neg.symm, neg_sub, h3Kp2_eq, haKm1, haK, haKp1, haKp2,
        ha2K, ha2Kp1, ha2Kp2]
      exact ⟨d₂ + c₂ + 81 * Q * c₂ * d₁ + 81 * Q * c₁ * d₂ - 81 * Q * c₁ * d₁ +
        108 * Q * c₁ * c₂ - 54 * Q * c₁ ^ 2 + 81 * Q * c₀ * d₀ + 54 * Q * c₀ ^ 2 +
        63 * Q * (s : ℤ) * d₂ - 9 * Q * (s : ℤ) * d₁ + 54 * Q * (s : ℤ) * d₀ +
        84 * Q * (s : ℤ) * c₂ - 12 * Q * (s : ℤ) * c₁ + 72 * Q * (s : ℤ) * c₀ +
        48 * Q * (s : ℤ) ^ 2 + 27 * Q ^ 2 * (s : ℤ) ^ 2 * c₂ +
        27 * Q ^ 2 * (s : ℤ) ^ 2 * c₁ + 27 * Q ^ 2 * (s : ℤ) ^ 2 * c₀ +
        57 * Q ^ 2 * (s : ℤ) ^ 3, by ring⟩

/-- For all integers $s \ge 1$ and $n \ge 1$, the Narayana numbers satisfy the congruences
$a_{8 s \cdot 3^n} \equiv 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$,
$a_{8 s \cdot 3^n + 1} \equiv 1 + s \cdot 3^{n + 1} + 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$, and
$a_{8 s \cdot 3^n + 2} \equiv 1 + 2 s \cdot 3^{n + 2} \pmod{3^{n + 3}}$. -/
theorem narayana_eight_mul_three_pow_modEq {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    narayana (8 * s * 3 ^ n) ≡ 2 * s * 3 ^ (n + 2) [MOD 3 ^ (n + 3)] ∧
      narayana (8 * s * 3 ^ n + 1) ≡
        1 + s * 3 ^ (n + 1) + 2 * s * 3 ^ (n + 2) [MOD 3 ^ (n + 3)] ∧
      narayana (8 * s * 3 ^ n + 2) ≡ 1 + 2 * s * 3 ^ (n + 2) [MOD 3 ^ (n + 3)] := by
  rcases narayana_eight_mul_three_pow_zmodEq hs hn with ⟨h0, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.natCast_modEq_iff]
    simpa using h0
  · rw [← Int.natCast_modEq_iff]
    simpa using h1
  · rw [← Int.natCast_modEq_iff]
    simpa using h2

/-! ### 3. Linear recurrence shifts and $3$-adic valuation helpers -/

private lemma padicValNat_three_eq_of_dvd_of_not_dvd {a v : ℕ} (ha : a ≠ 0)
    (hdvd : 3 ^ v ∣ a) (hndvd : ¬ 3 ^ (v + 1) ∣ a) :
    padicValNat 3 a = v := by
  rw [Nat.padicValNat_def]
  have hle : v ≤ multiplicity 3 a :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) ha).mp hdvd
  have hlt : ¬ v + 1 ≤ multiplicity 3 a :=
    mt (Nat.pow_dvd_iff_le_multiplicity (by decide) ha).mpr hndvd
  omega

private lemma padicValNat_three_eq_of_zmodEq {a v M : ℕ} {c : ℤ}
    (ha : a ≠ 0) (hv : v + 1 ≤ M) (hc : ¬ (3 : ℤ) ∣ c)
    (hmod : (a : ℤ) ≡ c * (3 : ℤ) ^ v [ZMOD (3 : ℤ) ^ M]) :
    padicValNat 3 a = v := by
  have hdvd_diff : (3 : ℤ) ^ M ∣ c * (3 : ℤ) ^ v - (a : ℤ) := Int.modEq_iff_dvd.mp hmod
  have hdvd_v : 3 ^ v ∣ a := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hpow_le : (3 : ℤ) ^ v ∣ (3 : ℤ) ^ M := pow_dvd_pow 3 (by omega)
    have hsub : (3 : ℤ) ^ v ∣ c * (3 : ℤ) ^ v - (a : ℤ) := hpow_le.trans hdvd_diff
    have hleft : (3 : ℤ) ^ v ∣ c * (3 : ℤ) ^ v := dvd_mul_left _ _
    have hneg : (3 : ℤ) ^ v ∣ (a : ℤ) := by
      simpa using dvd_sub hleft hsub
    exact hneg
  have hndvd_vp1 : ¬ 3 ^ (v + 1) ∣ a := by
    intro hd
    have hdZ : (3 : ℤ) ^ (v + 1) ∣ (a : ℤ) := by
      exact_mod_cast hd
    have hpow_le : (3 : ℤ) ^ (v + 1) ∣ (3 : ℤ) ^ M := pow_dvd_pow 3 hv
    have hsub : (3 : ℤ) ^ (v + 1) ∣ c * (3 : ℤ) ^ v - (a : ℤ) := hpow_le.trans hdvd_diff
    have hprod : (3 : ℤ) ^ (v + 1) ∣ c * (3 : ℤ) ^ v := by
      simpa using dvd_add hsub hdZ
    rw [show (3 : ℤ) ^ (v + 1) = (3 : ℤ) ^ v * 3 by rw [pow_succ],
      show c * (3 : ℤ) ^ v = (3 : ℤ) ^ v * c by ring] at hprod
    have h3pos : ((3 : ℤ) ^ v) ≠ 0 := pow_ne_zero v (by decide)
    exact hc ((mul_dvd_mul_iff_left h3pos).mp hprod)
  exact padicValNat_three_eq_of_dvd_of_not_dvd ha hdvd_v hndvd_vp1

private lemma eight_le_eight_mul_three_pow {s m : ℕ} (hs : 1 ≤ s) :
    8 ≤ 8 * s * 3 ^ m :=
  calc
    8 = 8 * 1 * 1 := by ring
    _ ≤ 8 * s * 3 ^ m := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hs)
      (Nat.one_le_pow m 3 (by decide))

private lemma not_three_dvd_int_mul {a s : ℕ} (hcop : Nat.Coprime 3 a) (hs : ¬ 3 ∣ s) :
    ¬ (3 : ℤ) ∣ (a : ℤ) * (s : ℤ) := by
  intro hd
  have hd_nat : 3 ∣ a * s := by exact_mod_cast hd
  exact hs (hcop.dvd_of_dvd_mul_left hd_nat)

private lemma twentyFour_mul_decomp {t : ℕ} (ht : 1 ≤ t) :
    ∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ ¬ 3 ∣ s ∧
      24 * t = 8 * s * 3 ^ m ∧ padicValNat 3 (24 * t) = m := by
  have ht0 : t ≠ 0 := by omega
  let s : ℕ := Nat.divMaxPow t 3
  let m : ℕ := padicValNat 3 t + 1
  have hmul : s * 3 ^ padicValNat 3 t = t := Nat.divMaxPow_mul_pow_padicValNat 3 t
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · rw [hs0, zero_mul] at hmul
      exact absurd hmul.symm ht0
    · exact hs_pos
  have hs_ndvd : ¬ 3 ∣ s := Nat.not_dvd_divMaxPow (by decide) ht0
  have h24t : 24 * t = 8 * s * 3 ^ m := by
    dsimp [m]
    conv_lhs => rw [← hmul]
    rw [pow_succ]
    ring
  have hval : padicValNat 3 (24 * t) = m := by
    have h24t_ne : 24 * t ≠ 0 := by omega
    refine padicValNat_three_eq_of_dvd_of_not_dvd h24t_ne ⟨8 * s, by rw [h24t]; ring⟩ ?_
    intro hd
    rw [h24t, show 3 ^ (m + 1) = 3 ^ m * 3 by rw [pow_succ],
      show 8 * s * 3 ^ m = 3 ^ m * (8 * s) by ring,
      Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))] at hd
    have hcop : Nat.Coprime 3 8 := by decide
    exact hs_ndvd (hcop.dvd_of_dvd_mul_left hd)
  exact ⟨s, m, hs_pos, Nat.le_add_left 1 _, hs_ndvd, h24t, hval⟩

private lemma narayana_shift_relations {K : ℕ} (hK : 8 ≤ K) :
    (narayana (K + 8) : ℤ) =
        4 * (narayana K : ℤ) + 3 * narayana (K + 1) + 6 * narayana (K + 2) ∧
      (narayana (K - 1) : ℤ) = (narayana (K + 2) : ℤ) - narayana (K + 1) ∧
      (narayana (K - 3) : ℤ) =
        (narayana K : ℤ) + narayana (K + 1) - narayana (K + 2) ∧
      (narayana (K - 8) : ℤ) =
        -2 * (narayana K : ℤ) - 3 * narayana (K + 1) + 3 * narayana (K + 2) := by
  have hstep : ∀ j : ℕ, (narayana (j + 3) : ℤ) = (narayana (j + 2) : ℤ) + narayana j := by
    intro j
    exact_mod_cast narayana_add_three j
  have hp3 := hstep K
  have hp4 := hstep (K + 1)
  have hp5 := hstep (K + 2)
  have hp6 := hstep (K + 3)
  have hp7 := hstep (K + 4)
  have hp8 := hstep (K + 5)
  have hm1 := hstep (K - 1)
  have hm2 := hstep (K - 2)
  have hm3 := hstep (K - 3)
  have hm4 := hstep (K - 4)
  have hm5 := hstep (K - 5)
  have hm6 := hstep (K - 6)
  have hm7 := hstep (K - 7)
  have hm8 := hstep (K - 8)
  rw [show K - 1 + 3 = K + 2 by omega, show K - 1 + 2 = K + 1 by omega] at hm1
  rw [show K - 2 + 3 = K + 1 by omega, show K - 2 + 2 = K by omega] at hm2
  rw [show K - 3 + 3 = K by omega, show K - 3 + 2 = K - 1 by omega] at hm3
  rw [show K - 4 + 3 = K - 1 by omega, show K - 4 + 2 = K - 2 by omega] at hm4
  rw [show K - 5 + 3 = K - 2 by omega, show K - 5 + 2 = K - 3 by omega] at hm5
  rw [show K - 6 + 3 = K - 3 by omega, show K - 6 + 2 = K - 4 by omega] at hm6
  rw [show K - 7 + 3 = K - 4 by omega, show K - 7 + 2 = K - 5 by omega] at hm7
  rw [show K - 8 + 3 = K - 5 by omega, show K - 8 + 2 = K - 6 by omega] at hm8
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. The seven modular congruence cases and main theorem -/

/-- If $n \equiv k \pmod{8}$ with $k \in \{1, 2, 3, 4, 6\}$, then $\nu_3(a_n) = 0$. -/
theorem padicValNat_three_narayana_eq_zero {n k : ℕ}
    (hk : k ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (hnk : n ≡ k [MOD 8]) :
    padicValNat 3 (narayana n) = 0 := by
  have hmod_n : narayana n % 3 = narayana (n % 8) % 3 := by
    conv_lhs => rw [← Nat.mod_add_div n 8]
    exact narayana_mod_three_period (n / 8) (n % 8)
  have hmod_k : narayana k % 3 = narayana (k % 8) % 3 := by
    conv_lhs => rw [← Nat.mod_add_div k 8]
    exact narayana_mod_three_period (k / 8) (k % 8)
  have heq : narayana n % 3 = narayana k % 3 := by
    rw [hmod_n, hnk, ← hmod_k]
  have hknz : narayana k % 3 ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      · rw [narayana_eq_fast]; decide
  have hndvd : ¬ 3 ^ 1 ∣ narayana n := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero, heq]
    exact hknz
  have hne : narayana n ≠ 0 := by
    intro h0
    exact hndvd (h0 ▸ dvd_zero _)
  exact padicValNat_three_eq_of_dvd_of_not_dvd hne (one_dvd _) hndvd

/-- If $n \equiv k \pmod{24}$ with $k \in \{5, 7, 13, 15\}$, then $\nu_3(a_n) = 1$. -/
theorem padicValNat_three_narayana_eq_one {n k : ℕ}
    (hk : k ∈ ({5, 7, 13, 15} : Finset ℕ)) (hnk : n ≡ k [MOD 24]) :
    padicValNat 3 (narayana n) = 1 := by
  have hmod_n : narayana n % 9 = narayana (n % 24) % 9 := by
    conv_lhs => rw [← Nat.mod_add_div n 24]
    exact narayana_mod_nine_period (n / 24) (n % 24)
  have hmod_k : narayana k % 9 = narayana (k % 24) % 9 := by
    conv_lhs => rw [← Nat.mod_add_div k 24]
    exact narayana_mod_nine_period (k / 24) (k % 24)
  have heq : narayana n % 9 = narayana k % 9 := by
    rw [hmod_n, hnk, ← hmod_k]
  have hk_props : narayana k % 9 % 3 = 0 ∧ narayana k % 9 ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      · rw [narayana_eq_fast]; decide
  have hdvd3 : 3 ^ 1 ∣ narayana n := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (narayana n) ⟨3, rfl⟩, heq]
    exact hk_props.1
  have hndvd9 : ¬ 3 ^ 2 ∣ narayana n := by
    rw [show 3 ^ 2 = 9 by ring, Nat.dvd_iff_mod_eq_zero, heq]
    exact hk_props.2
  have hne : narayana n ≠ 0 := by
    intro h0
    exact hndvd9 (h0 ▸ dvd_zero _)
  exact padicValNat_three_eq_of_dvd_of_not_dvd hne hdvd3 hndvd9

/-- If $n \equiv 8 \pmod{24}$, then $\nu_3(a_n) = 2$. -/
theorem padicValNat_three_narayana_eq_two {n : ℕ} (hnk : n ≡ 8 [MOD 24]) :
    padicValNat 3 (narayana n) = 2 := by
  have hn_eq : n = 24 * (n / 24) + 8 := by
    have hdiv := Nat.div_add_mod n 24
    have hmod : n % 24 = 8 := by simpa [Nat.ModEq] using hnk
    omega
  rcases Nat.eq_zero_or_pos (n / 24) with ht0 | ht
  · have hn8 : n = 8 := by omega
    subst hn8
    rw [narayana_eight]
    exact padicValNat_three_eq_of_dvd_of_not_dvd (by decide) (by decide) (by decide)
  · obtain ⟨s, m, hs, hm, _, h24t, _⟩ := twentyFour_mul_decomp ht
    have hK_ge : 8 ≤ 8 * s * 3 ^ m := eight_le_eight_mul_three_pow hs
    have hnK : n = 8 * s * 3 ^ m + 8 := by omega
    rcases narayana_eight_mul_three_pow_zmodEq hs hm with ⟨hc0, hc1, hc2⟩
    have hrel := (narayana_shift_relations hK_ge).1
    have hmod : (narayana n : ℤ) ≡ 1 * (3 : ℤ) ^ 2 [ZMOD (3 : ℤ) ^ (m + 3)] := by
      rw [hnK, hrel]
      refine (((Int.ModEq.refl 4).mul hc0).add ((Int.ModEq.refl 3).mul hc1) |>.add
        ((Int.ModEq.refl 6).mul hc2)).trans ?_
      rw [Int.modEq_iff_dvd, show m + 2 = m + 1 + 1 by ring, show m + 3 = m + 1 + 2 by ring,
        pow_add, pow_add]
      exact ⟨-(9 * (s : ℤ)), by ring⟩
    have ha_ne : narayana n ≠ 0 := (narayana_pos (by omega)).ne'
    exact padicValNat_three_eq_of_zmodEq ha_ne (by omega) (by decide) hmod

/-- If $n \equiv 23 \pmod{24}$, then $\nu_3(a_n) = \nu_3(n + 1) + 1$. -/
theorem padicValNat_three_narayana_modEq_twentyThree {n : ℕ} (hnk : n ≡ 23 [MOD 24]) :
    padicValNat 3 (narayana n) = padicValNat 3 (n + 1) + 1 := by
  have hn1 : n + 1 = 24 * (n / 24 + 1) := by
    have hdiv := Nat.div_add_mod n 24
    have hmod : n % 24 = 23 := by simpa [Nat.ModEq] using hnk
    omega
  obtain ⟨s, m, hs, hm, hs_ndvd, h24t, hval⟩ :=
    twentyFour_mul_decomp (Nat.le_add_left 1 (n / 24))
  have hK_ge : 8 ≤ 8 * s * 3 ^ m := eight_le_eight_mul_three_pow hs
  have hnK : n = 8 * s * 3 ^ m - 1 := by omega
  rcases narayana_eight_mul_three_pow_zmodEq hs hm with ⟨_, hc1, hc2⟩
  have hrel := (narayana_shift_relations hK_ge).2.1
  have hmod : (narayana n : ℤ) ≡ (-(s : ℤ)) * (3 : ℤ) ^ (m + 1) [ZMOD (3 : ℤ) ^ (m + 3)] := by
    rw [hnK, hrel]
    refine (hc2.sub hc1).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by ring⟩
  have hc_ndvd : ¬ (3 : ℤ) ∣ -(s : ℤ) := by
    rw [Int.dvd_neg]
    exact_mod_cast hs_ndvd
  have ha_ne : narayana n ≠ 0 := (narayana_pos (by omega)).ne'
  rw [hn1, hval]
  exact padicValNat_three_eq_of_zmodEq ha_ne (by omega) hc_ndvd hmod

/-- If $n \equiv 21 \pmod{24}$, then $\nu_3(a_n) = \nu_3(n + 3) + 1$. -/
theorem padicValNat_three_narayana_modEq_twentyOne {n : ℕ} (hnk : n ≡ 21 [MOD 24]) :
    padicValNat 3 (narayana n) = padicValNat 3 (n + 3) + 1 := by
  have hn3 : n + 3 = 24 * (n / 24 + 1) := by
    have hdiv := Nat.div_add_mod n 24
    have hmod : n % 24 = 21 := by simpa [Nat.ModEq] using hnk
    omega
  obtain ⟨s, m, hs, hm, hs_ndvd, h24t, hval⟩ :=
    twentyFour_mul_decomp (Nat.le_add_left 1 (n / 24))
  have hK_ge : 8 ≤ 8 * s * 3 ^ m := eight_le_eight_mul_three_pow hs
  have hnK : n = 8 * s * 3 ^ m - 3 := by omega
  rcases narayana_eight_mul_three_pow_zmodEq hs hm with ⟨hc0, hc1, hc2⟩
  have hrel := (narayana_shift_relations hK_ge).2.2.1
  have hmod :
      (narayana n : ℤ) ≡ (7 * (s : ℤ)) * (3 : ℤ) ^ (m + 1) [ZMOD (3 : ℤ) ^ (m + 3)] := by
    rw [hnK, hrel]
    refine ((hc0.add hc1).sub hc2).trans ?_
    rw [Int.modEq_iff_dvd, show m + 2 = m + 1 + 1 by ring, pow_add]
    exact ⟨0, by ring⟩
  have hc_ndvd : ¬ (3 : ℤ) ∣ 7 * (s : ℤ) := not_three_dvd_int_mul (by decide) hs_ndvd
  have ha_ne : narayana n ≠ 0 := (narayana_pos (by omega)).ne'
  rw [hn3, hval]
  exact padicValNat_three_eq_of_zmodEq ha_ne (by omega) hc_ndvd hmod

/-- If $n \ge 1$ and $n \equiv 0 \pmod{24}$, then $\nu_3(a_n) = \nu_3(n) + 2$. -/
theorem padicValNat_three_narayana_modEq_zero {n : ℕ} (hn : 1 ≤ n) (hnk : n ≡ 0 [MOD 24]) :
    padicValNat 3 (narayana n) = padicValNat 3 n + 2 := by
  have hmod0 : n % 24 = 0 := by simpa [Nat.ModEq] using hnk
  have hn_eq : n = 24 * (n / 24) := by
    have hdiv := Nat.div_add_mod n 24
    omega
  have ht : 1 ≤ n / 24 := by omega
  obtain ⟨s, m, hs, hm, hs_ndvd, h24t, hval⟩ := twentyFour_mul_decomp ht
  rcases narayana_eight_mul_three_pow_zmodEq hs hm with ⟨hc0, _, _⟩
  have hmod :
      (narayana n : ℤ) ≡ (2 * (s : ℤ)) * (3 : ℤ) ^ (m + 2) [ZMOD (3 : ℤ) ^ (m + 3)] := by
    rw [hn_eq, h24t]
    exact hc0
  have hc_ndvd : ¬ (3 : ℤ) ∣ 2 * (s : ℤ) := not_three_dvd_int_mul (by decide) hs_ndvd
  have ha_ne : narayana n ≠ 0 := (narayana_pos hn).ne'
  have hval_n : padicValNat 3 n = m := by rw [hn_eq, hval]
  rw [hval_n]
  exact padicValNat_three_eq_of_zmodEq ha_ne (by omega) hc_ndvd hmod

/-- If $n \equiv 16 \pmod{24}$, then $\nu_3(a_n) = \nu_3(n + 8) + 2$. -/
theorem padicValNat_three_narayana_modEq_sixteen {n : ℕ} (hnk : n ≡ 16 [MOD 24]) :
    padicValNat 3 (narayana n) = padicValNat 3 (n + 8) + 2 := by
  have hn8 : n + 8 = 24 * (n / 24 + 1) := by
    have hdiv := Nat.div_add_mod n 24
    have hmod : n % 24 = 16 := by simpa [Nat.ModEq] using hnk
    omega
  obtain ⟨s, m, hs, hm, hs_ndvd, h24t, hval⟩ :=
    twentyFour_mul_decomp (Nat.le_add_left 1 (n / 24))
  have hK_ge : 8 ≤ 8 * s * 3 ^ m := eight_le_eight_mul_three_pow hs
  have hnK : n = 8 * s * 3 ^ m - 8 := by omega
  rcases narayana_eight_mul_three_pow_zmodEq hs hm with ⟨hc0, hc1, hc2⟩
  have hrel := (narayana_shift_relations hK_ge).2.2.2
  have hmod :
      (narayana n : ℤ) ≡ (-(2 * (s : ℤ))) * (3 : ℤ) ^ (m + 2) [ZMOD (3 : ℤ) ^ (m + 3)] := by
    rw [hnK, hrel]
    refine (((Int.ModEq.refl (-2)).mul hc0).sub ((Int.ModEq.refl 3).mul hc1) |>.add
      ((Int.ModEq.refl 3).mul hc2)).trans ?_
    rw [Int.modEq_iff_dvd, show m + 2 = m + 1 + 1 by ring, show m + 3 = m + 1 + 2 by ring,
      pow_add, pow_add]
    exact ⟨(s : ℤ), by ring⟩
  have hc_ndvd : ¬ (3 : ℤ) ∣ -(2 * (s : ℤ)) := by
    rw [Int.dvd_neg]
    exact not_three_dvd_int_mul (by decide) hs_ndvd
  have ha_ne : narayana n ≠ 0 := (narayana_pos (by omega)).ne'
  rw [hn8, hval]
  exact padicValNat_three_eq_of_zmodEq ha_ne (by omega) hc_ndvd hmod

/-- Complete characterization of the $3$-adic valuation $\nu_3(a_n)$ of the Narayana sequence for
all integers $n \ge 1$. -/
theorem padicValNat_three_narayana {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (narayana n) =
      if n % 8 ∈ ({1, 2, 3, 4, 6} : Finset ℕ) then 0
      else if n % 24 ∈ ({5, 7, 13, 15} : Finset ℕ) then 1
      else if n % 24 = 8 then 2
      else if n % 24 = 23 then padicValNat 3 (n + 1) + 1
      else if n % 24 = 21 then padicValNat 3 (n + 3) + 1
      else if n % 24 = 0 then padicValNat 3 n + 2
      else padicValNat 3 (n + 8) + 2 := by
  split_ifs with h8 h24_1 h8_24 h23 h21 h0
  · exact padicValNat_three_narayana_eq_zero h8 (Nat.mod_modEq n 8).symm
  · exact padicValNat_three_narayana_eq_one h24_1 (Nat.mod_modEq n 24).symm
  · exact padicValNat_three_narayana_eq_two h8_24
  · exact padicValNat_three_narayana_modEq_twentyThree h23
  · exact padicValNat_three_narayana_modEq_twentyOne h21
  · exact padicValNat_three_narayana_modEq_zero hn h0
  · have h16 : n ≡ 16 [MOD 24] := by
      change n % 24 = 16 % 24
      have hmod8 : n % 8 = (n % 24) % 8 := (Nat.mod_mod_of_dvd n ⟨3, rfl⟩).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at h8 h24_1
      omega
    exact padicValNat_three_narayana_modEq_sixteen h16

end Papers.arxiv_2112_06187
