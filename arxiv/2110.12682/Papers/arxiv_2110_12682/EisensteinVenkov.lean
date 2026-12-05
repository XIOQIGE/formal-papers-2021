module

/- Source paper attribution (adapted work):
   Title: Congruence modulo 4 for Andrews' integer partition with even parts below odd parts
   Creators: Dandan Chen, Rong Chen
   Source: arXiv:2110.12682 (2021-10-25), https://arxiv.org/abs/2110.12682
   Copyright: Copyright © 2021 Dandan Chen, Rong Chen
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Eisenstein
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

import PaperLib.NumberTheory.QuadraticForm.GaussComposition
import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.PrimeShell
import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Dickson
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2110_12682.QuatModP
import Papers.arxiv_2110_12682.VenkovAction
import Papers.arxiv_2110_12682.VenkovOrbit

open scoped Finset

/-!
# Pure Imaginary Eisenstein Quaternions, Venkov Class-Number Formula, and Cooper–Lam Recurrence

This module develops the arithmetic of pure imaginary shells in the Eisenstein maximal quaternion
order `EisensteinQuaternion` and proves the ternary quadratic form identities for
`r_{1,1,3}(n) = #{(x, y, z) ∈ ℤ³ | x² + y² + 3z² = n}` used in Chen–Chen (`arXiv:2110.12682v1`):

1. A `3`-to-`1` correspondence `(pureImShell (3 * n)).card = 3 * r113Card n` for `n % 4 = 2`.
2. The Cooper–Lam prime-square recurrence for `r113Card (p ^ 2 * n)` at primes `p ≥ 5` and
   `n % 12 = 2`, proved by double-counting prime norm-shell conjugations.
3. Shemanske's class-number formula `r113Card n = 2 * h(-12n)` for squarefree `n` with
   `n % 12 = 2`, proved via Venkov's free and transitive action of `PosDefProperClass (12 * n)` on
   unit-conjugation orbits of `pureImShell (3 * n)`.

## Main declarations

* `Papers.arxiv_2110_12682.pureImShell`: finite shell of pure imaginary Eisenstein quaternions
  of given reduced norm.
* `Papers.arxiv_2110_12682.r113Finset`, `Papers.arxiv_2110_12682.r113Card`: finite set and count
  of integer representations `x ^ 2 + y ^ 2 + 3 * z ^ 2 = n`.
* `Papers.arxiv_2110_12682.card_pureImShell_three_mul`:
  `(pureImShell (3 * n)).card = 3 * r113Card n` whenever `n % 4 = 2`.
* `Papers.arxiv_2110_12682.r113Card_prime_sq_recurrence`: Cooper–Lam prime-square recurrence for
  `r113Card (p ^ 2 * n)` at primes `p ≥ 5` and `n % 12 = 2`.
* `Papers.arxiv_2110_12682.r113Card_eq_two_mul_card_primitiveReducedForms`,
  `Papers.arxiv_2110_12682.r113Card_eq_two_mul_natCard_posDefProperClass`: Shemanske's
  class-number identity `r113Card n = 2 * #(TauCeti.primitiveReducedForms (12 * n))` for squarefree
  `n` with `n % 12 = 2`.

## Source correspondence

* `main.tex` (`arXiv:2110.12682v1`):
  * `\label{r133-h3n-relation}`: Shemanske class-number identity for `r_{1,1,3}(n)` (`n % 12 = 2`
    squarefree).
  * `\label{sec-TQF}` (line 352): Cooper–Lam prime-square recurrence for
    `x ^ 2 + y ^ 2 + 3 * z ^ 2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open EisensteinQuaternion
open scoped Quaternion

/-! ### Section 1: Pure Imaginary Shells and the `3`-to-`1` Ternary Bijection -/

/-- The finite set `{v ∈ normShell m | star v = -v}` of pure imaginary Eisenstein quaternions of
reduced norm `m`. -/
def pureImShell (m : ℕ) : Finset EisensteinQuaternion :=
  (normShell m).filter fun v ↦ star v = -v

/-- Defining formula for `pureImShell`. -/
theorem pureImShell_def (m : ℕ) :
    pureImShell m = (normShell m).filter fun v ↦ star v = -v := rfl

/-- Membership in `pureImShell m` is equivalent to `v.normSq = m` and `star v = -v`. -/
@[simp, grind =] theorem mem_pureImShell_iff {m : ℕ} {v : EisensteinQuaternion} :
    v ∈ pureImShell m ↔ v.normSq = m ∧ star v = -v := by
  rw [pureImShell_def, Finset.mem_filter, mem_normShell_iff]

/-- The finite set of integer triples `(x, y, z) ∈ [-n, n]³` satisfying
`x ^ 2 + y ^ 2 + 3 * z ^ 2 = n`. -/
def r113Finset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (S ×ˢ (S ×ˢ S)).filter fun t ↦ t.1 ^ 2 + t.2.1 ^ 2 + 3 * t.2.2 ^ 2 = (n : ℤ)

/-- Defining formula for `r113Finset`. -/
theorem r113Finset_def (n : ℕ) :
    r113Finset n =
      (let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
      (S ×ˢ (S ×ˢ S)).filter fun t ↦ t.1 ^ 2 + t.2.1 ^ 2 + 3 * t.2.2 ^ 2 = (n : ℤ)) := rfl

/-- Membership in `r113Finset n` is equivalent to `t.1 ^ 2 + t.2.1 ^ 2 + 3 * t.2.2 ^ 2 = n`. -/
@[simp, grind =] theorem mem_r113Finset_iff {n : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ r113Finset n ↔ t.1 ^ 2 + t.2.1 ^ 2 + 3 * t.2.2 ^ 2 = (n : ℤ) := by
  simp only [r113Finset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have hsq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have n1 := sq_nonneg t.1; have n2 := sq_nonneg t.2.1; have n3 := sq_nonneg t.2.2
  exact ⟨abs_le_of_sq_le_sq' (by omega) hn0, abs_le_of_sq_le_sq' (by omega) hn0,
    abs_le_of_sq_le_sq' (by omega) hn0⟩

/-- Number of integer representations of `n` by `x ^ 2 + y ^ 2 + 3 * z ^ 2`. -/
def r113Card (n : ℕ) : ℕ := (r113Finset n).card

/-- Defining formula for `r113Card`. -/
theorem r113Card_def (n : ℕ) : r113Card n = (r113Finset n).card := rfl

private lemma star_eq_neg_iff {v : EisensteinQuaternion} : star v = -v ↔ v.b = 2 * v.a := by
  rw [EisensteinQuaternion.ext_iff]; simp; omega

private lemma normSq_of_star_eq_neg {v : EisensteinQuaternion} (hv : star v = -v) :
    v.normSq = 3 * v.a ^ 2 + v.c ^ 2 - v.c * v.d + v.d ^ 2 := by
  rw [normSq_def, star_eq_neg_iff.mp hv]; ring

private def eisensteinTernaryFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let B := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  (B ×ˢ (B ×ˢ B)).filter fun t ↦ t.1 ^ 2 + t.2.1 ^ 2 - t.2.1 * t.2.2 + t.2.2 ^ 2 = (n : ℤ)

private lemma mem_eisensteinTernaryFinset_iff {n : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ eisensteinTernaryFinset n ↔
      t.1 ^ 2 + t.2.1 ^ 2 - t.2.1 * t.2.2 + t.2.2 ^ 2 = (n : ℤ) := by
  simp only [eisensteinTernaryFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have hsq : 4 * (n : ℤ) ≤ (2 * (n : ℤ)) ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have : (1 : ℤ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith
  have hB : 0 ≤ 2 * (n : ℤ) := by positivity
  have hid1 : 4 * (t.1 ^ 2 + t.2.1 ^ 2 - t.2.1 * t.2.2 + t.2.2 ^ 2) =
      4 * t.1 ^ 2 + (2 * t.2.1 - t.2.2) ^ 2 + 3 * t.2.2 ^ 2 := by ring
  have hid2 : 4 * (t.1 ^ 2 + t.2.1 ^ 2 - t.2.1 * t.2.2 + t.2.2 ^ 2) =
      4 * t.1 ^ 2 + (2 * t.2.2 - t.2.1) ^ 2 + 3 * t.2.1 ^ 2 := by ring
  rw [h] at hid1 hid2
  have n1 := sq_nonneg t.1; have n2 := sq_nonneg t.2.1; have n3 := sq_nonneg t.2.2
  have n4 := sq_nonneg (2 * t.2.1 - t.2.2); have n5 := sq_nonneg (2 * t.2.2 - t.2.1)
  exact ⟨abs_le_of_sq_le_sq' (by omega) hB, abs_le_of_sq_le_sq' (by omega) hB,
    abs_le_of_sq_le_sq' (by omega) hB⟩

private lemma emod_three_eq_zero_of_sq_emod_three {x : ℤ} (h : x ^ 2 % 3 = 0) : x % 3 = 0 := by
  rw [sq, Int.mul_emod] at h
  have := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  interval_cases x % 3 <;> omega

private lemma card_pureImShell_eq_card_eisensteinTernary (n : ℕ) :
    (pureImShell (3 * n)).card = (eisensteinTernaryFinset n).card := by
  refine Finset.card_bij
    (fun v _ ↦ (v.a, (2 * v.d - v.c) / 3, (v.d - 2 * v.c) / 3)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hnorm, hstar⟩ := mem_pureImShell_iff.mp hv
    rw [normSq_of_star_eq_neg hstar] at hnorm
    have hcd3 : (v.c + v.d) % 3 = 0 := emod_three_eq_zero_of_sq_emod_three <| by
      have : (v.c + v.d) ^ 2 = 3 * ((n : ℤ) - v.a ^ 2 + v.c * v.d) := by
        push_cast at hnorm; linarith
      omega
    have hr3 : 3 * ((2 * v.d - v.c) / 3) = 2 * v.d - v.c := by omega
    have hs3 : 3 * ((v.d - 2 * v.c) / 3) = v.d - 2 * v.c := by omega
    rw [mem_eisensteinTernaryFinset_iff]
    set r := (2 * v.d - v.c) / 3; set s := (v.d - 2 * v.c) / 3
    have hc : v.c = r - 2 * s := by omega
    have hd : v.d = 2 * r - s := by omega
    rw [hc, hd] at hnorm; push_cast at hnorm; nlinarith
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨hnorm₁, hstar₁⟩ := mem_pureImShell_iff.mp hv₁
    obtain ⟨hnorm₂, hstar₂⟩ := mem_pureImShell_iff.mp hv₂
    rw [normSq_of_star_eq_neg hstar₁] at hnorm₁
    rw [normSq_of_star_eq_neg hstar₂] at hnorm₂
    have hcd₁ : (v₁.c + v₁.d) % 3 = 0 := emod_three_eq_zero_of_sq_emod_three <| by
      have : (v₁.c + v₁.d) ^ 2 = 3 * ((n : ℤ) - v₁.a ^ 2 + v₁.c * v₁.d) := by
        push_cast at hnorm₁; linarith
      omega
    have hcd₂ : (v₂.c + v₂.d) % 3 = 0 := emod_three_eq_zero_of_sq_emod_three <| by
      have : (v₂.c + v₂.d) ^ 2 = 3 * ((n : ℤ) - v₂.a ^ 2 + v₂.c * v₂.d) := by
        push_cast at hnorm₂; linarith
      omega
    have ha := (Prod.mk.inj heq).1
    have hr := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hs := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hb₁ := star_eq_neg_iff.mp hstar₁; have hb₂ := star_eq_neg_iff.mp hstar₂
    ext <;> omega
  · intro t ht
    rw [mem_eisensteinTernaryFinset_iff] at ht
    refine ⟨⟨t.1, 2 * t.1, t.2.1 - 2 * t.2.2, 2 * t.2.1 - t.2.2⟩, ?_, ?_⟩
    · rw [mem_pureImShell_iff, star_eq_neg_iff]
      refine ⟨?_, by simp⟩
      rw [normSq_def]; dsimp only; push_cast; linear_combination 3 * ht
    · dsimp only
      have h1 : (2 * (2 * t.2.1 - t.2.2) - (t.2.1 - 2 * t.2.2)) / 3 = t.2.1 := by
        have : 2 * (2 * t.2.1 - t.2.2) - (t.2.1 - 2 * t.2.2) = 3 * t.2.1 := by ring
        omega
      have h2 : (2 * t.2.1 - t.2.2 - 2 * (t.2.1 - 2 * t.2.2)) / 3 = t.2.2 := by
        have : 2 * t.2.1 - t.2.2 - 2 * (t.2.1 - 2 * t.2.2) = 3 * t.2.2 := by ring
        omega
      exact Prod.ext rfl (Prod.ext h1 h2)

private lemma not_both_even_of_mem_eisensteinTernary {n : ℕ} (hn : n % 4 = 2)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ eisensteinTernaryFinset n) :
    ¬ (t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0) := by
  rintro ⟨hr, hs⟩
  rw [mem_eisensteinTernaryFinset_iff] at ht
  obtain ⟨r', hr'⟩ := Int.dvd_of_emod_eq_zero hr
  obtain ⟨s', hs'⟩ := Int.dvd_of_emod_eq_zero hs
  have ha4 : t.1 ^ 2 % 4 = 0 ∨ t.1 ^ 2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have := Int.emod_nonneg t.1 (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos t.1 (by decide : (0 : ℤ) < 4)
    interval_cases t.1 % 4 <;> decide
  have h4 : t.1 ^ 2 + 4 * (r' ^ 2 - r' * s' + s' ^ 2) = (n : ℤ) := by
    rw [hr', hs'] at ht; linarith
  have hnZ : (n : ℤ) % 4 = 2 := by exact_mod_cast hn
  omega

/-- For every `n : ℕ` with `n % 4 = 2`, the pure imaginary Eisenstein shell of reduced norm `3 * n`
has cardinality `3 * r113Card n`. -/
theorem card_pureImShell_three_mul {n : ℕ} (hn : n % 4 = 2) :
    (pureImShell (3 * n)).card = 3 * r113Card n := by
  rw [card_pureImShell_eq_card_eisensteinTernary, r113Card_def]
  set S := eisensteinTernaryFinset n
  let A₁ := S.filter fun t ↦ t.2.2 % 2 = 0
  let A₂ := S.filter fun t ↦ t.2.1 % 2 = 0
  let A₃ := S.filter fun t ↦ (t.2.1 - t.2.2) % 2 = 0
  have hunion : S = A₁ ∪ (A₂ ∪ A₃) := by
    ext t; simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ <;> exact ht⟩
    have hnot := not_both_even_of_mem_eisensteinTernary hn ht
    by_cases hs : t.2.2 % 2 = 0
    · exact Or.inl ⟨ht, hs⟩
    · by_cases hr : t.2.1 % 2 = 0
      · exact Or.inr (Or.inl ⟨ht, hr⟩)
      · refine Or.inr (Or.inr ⟨ht, ?_⟩)
        have h1 : t.2.1 % 2 = 1 := by omega
        have h2 : t.2.2 % 2 = 1 := by omega
        omega
  have hdisj23 : Disjoint A₂ A₃ := by
    rw [Finset.disjoint_left]; intro t h2 h3
    obtain ⟨ht, hr⟩ := Finset.mem_filter.mp h2
    have hrs := (Finset.mem_filter.mp h3).2
    exact not_both_even_of_mem_eisensteinTernary hn ht ⟨hr, by omega⟩
  have hdisj1 : Disjoint A₁ (A₂ ∪ A₃) := by
    rw [Finset.disjoint_left]; intro t h1 h23
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp h1
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact not_both_even_of_mem_eisensteinTernary hn ht ⟨(Finset.mem_filter.mp h2).2, hs⟩
    · have hrs := (Finset.mem_filter.mp h3).2
      exact not_both_even_of_mem_eisensteinTernary hn ht ⟨by omega, hs⟩
  have hc1 : A₁.card = (r113Finset n).card := Finset.card_bij
    (fun t _ ↦ (t.1, t.2.1 - t.2.2 / 2, t.2.2 / 2))
    (fun t ht ↦ by
      obtain ⟨htS, hs⟩ := Finset.mem_filter.mp ht
      rw [mem_eisensteinTernaryFinset_iff] at htS; rw [mem_r113Finset_iff]; dsimp only
      have hs2 : 2 * (t.2.2 / 2) = t.2.2 := by omega
      rw [← hs2] at htS; linear_combination htS)
    (fun t₁ h1 t₂ h2 heq ↦ by
      have hs1 := (Finset.mem_filter.mp h1).2; have hs2 := (Finset.mem_filter.mp h2).2
      have e1 := (Prod.mk.inj heq).1
      have e2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have e3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Prod.ext e1 (Prod.ext (by omega) (by omega)))
    (fun u hu ↦ ⟨(u.1, u.2.1 + u.2.2, 2 * u.2.2), Finset.mem_filter.mpr
      ⟨mem_eisensteinTernaryFinset_iff.mpr (by dsimp only; linarith [mem_r113Finset_iff.mp hu]),
       by dsimp only; omega⟩,
      by dsimp only
         simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
         ext <;> ring⟩)
  have hc2 : A₂.card = (r113Finset n).card := Finset.card_bij
    (fun t _ ↦ (t.1, t.2.2 - t.2.1 / 2, t.2.1 / 2))
    (fun t ht ↦ by
      obtain ⟨htS, hr⟩ := Finset.mem_filter.mp ht
      rw [mem_eisensteinTernaryFinset_iff] at htS; rw [mem_r113Finset_iff]; dsimp only
      have hr2 : 2 * (t.2.1 / 2) = t.2.1 := by omega
      rw [← hr2] at htS; linear_combination htS)
    (fun t₁ h1 t₂ h2 heq ↦ by
      have hr1 := (Finset.mem_filter.mp h1).2; have hr2 := (Finset.mem_filter.mp h2).2
      have e1 := (Prod.mk.inj heq).1
      have e2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have e3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Prod.ext e1 (Prod.ext (by omega) (by omega)))
    (fun u hu ↦ ⟨(u.1, 2 * u.2.2, u.2.1 + u.2.2), Finset.mem_filter.mpr
      ⟨mem_eisensteinTernaryFinset_iff.mpr (by dsimp only; linarith [mem_r113Finset_iff.mp hu]),
       by dsimp only; omega⟩,
      by dsimp only
         simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
         ext <;> ring⟩)
  have hc3 : A₃.card = (r113Finset n).card := Finset.card_bij
    (fun t _ ↦ (t.1, (t.2.1 + t.2.2) / 2, (t.2.1 - t.2.2) / 2))
    (fun t ht ↦ by
      obtain ⟨htS, hrs⟩ := Finset.mem_filter.mp ht
      rw [mem_eisensteinTernaryFinset_iff] at htS; rw [mem_r113Finset_iff]; dsimp only
      set x := (t.2.1 + t.2.2) / 2; set y := (t.2.1 - t.2.2) / 2
      have ht1 : t.2.1 = x + y := by omega
      have ht2 : t.2.2 = x - y := by omega
      rw [ht1, ht2] at htS; linear_combination htS)
    (fun t₁ h1 t₂ h2 heq ↦ by
      have hrs1 := (Finset.mem_filter.mp h1).2; have hrs2 := (Finset.mem_filter.mp h2).2
      have e1 := (Prod.mk.inj heq).1
      have e2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have e3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Prod.ext e1 (Prod.ext (by omega) (by omega)))
    (fun u hu ↦ ⟨(u.1, u.2.1 + u.2.2, u.2.1 - u.2.2), Finset.mem_filter.mpr
      ⟨mem_eisensteinTernaryFinset_iff.mpr (by dsimp only; linarith [mem_r113Finset_iff.mp hu]),
       by dsimp only; omega⟩,
      by dsimp only
         have h1 : (u.2.1 + u.2.2 + (u.2.1 - u.2.2)) / 2 = u.2.1 := by
           have : u.2.1 + u.2.2 + (u.2.1 - u.2.2) = 2 * u.2.1 := by ring
           omega
         have h2 : (u.2.1 + u.2.2 - (u.2.1 - u.2.2)) / 2 = u.2.2 := by
           have : u.2.1 + u.2.2 - (u.2.1 - u.2.2) = 2 * u.2.2 := by ring
           omega
         exact Prod.ext rfl (Prod.ext h1 h2)⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23,
    hc1, hc2, hc3]
  ring

/-! ### Section 2: Cooper–Lam Prime-Square Recurrence -/

section CooperLamRecurrence

private def projLinePts (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  insert (1, 0) (Finset.univ.image fun t : ZMod p ↦ (t, 1))

private lemma mem_projLinePts_iff {p : ℕ} [NeZero p] (r : ZMod p × ZMod p) :
    r ∈ projLinePts p ↔ r = (1, 0) ∨ ∃ t : ZMod p, r = (t, 1) := by
  simp only [projLinePts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private lemma projLinePts_ne_zero {p : ℕ} [Fact p.Prime] {r : ZMod p × ZMod p}
    (hr : r ∈ projLinePts p) : r ≠ (0, 0) := by
  rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩ <;> simp

private lemma existsUnique_projLinePt_ann {p : ℕ} [Fact p.Prime] {X : Mat2 p}
    (hX0 : X ≠ ((0, 0), (0, 0))) (hdet : matDet X = 0) :
    ∃! r ∈ projLinePts p, X.1.1 * r.1 + X.1.2 * r.2 = 0 ∧ X.2.1 * r.1 + X.2.2 * r.2 = 0 := by
  have hentry : X.1.1 ≠ 0 ∨ X.1.2 ≠ 0 ∨ X.2.1 ≠ 0 ∨ X.2.2 ≠ 0 := by
    by_contra h; push Not at h
    exact hX0 (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2))
  rw [matDet_def] at hdet
  by_cases hcol2 : X.1.2 = 0 ∧ X.2.2 = 0
  · refine ⟨(0, 1), ⟨(mem_projLinePts_iff _).mpr (Or.inr ⟨0, rfl⟩),
      by simp [hcol2.1], by simp [hcol2.2]⟩, fun r ⟨hr, h1, h2⟩ ↦ ?_⟩
    rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩
    · simp only [mul_one, mul_zero, add_zero] at h1 h2
      exact absurd (⟨h1, h2⟩ : X.1.1 = 0 ∧ X.2.1 = 0)
        (fun h ↦ hX0 (Prod.ext (Prod.ext h.1 hcol2.1) (Prod.ext h.2 hcol2.2)))
    · simp only [hcol2.1, hcol2.2, zero_mul, add_zero, mul_eq_zero] at h1 h2
      rcases hentry with h11 | h12 | h21 | h22
      · rw [h1.resolve_left h11]
      · exact absurd hcol2.1 h12
      · rw [h2.resolve_left h21]
      · exact absurd hcol2.2 h22
  · by_cases hcol1 : X.1.1 = 0 ∧ X.2.1 = 0
    · refine ⟨(1, 0), ⟨(mem_projLinePts_iff _).mpr (Or.inl rfl),
        by simp [hcol1.1], by simp [hcol1.2]⟩, fun r ⟨hr, h1, h2⟩ ↦ ?_⟩
      rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩
      · rfl
      · simp only [hcol1.1, hcol1.2, zero_mul, zero_add, mul_one] at h1 h2
        exact absurd ⟨h1, h2⟩ hcol2
    · by_cases h11 : X.1.1 ≠ 0
      · refine ⟨(-X.1.2 / X.1.1, 1), ⟨(mem_projLinePts_iff _).mpr (Or.inr ⟨_, rfl⟩),
          by field_simp; ring, by field_simp; linear_combination hdet⟩, fun r ⟨hr, h1, h2⟩ ↦ ?_⟩
        rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩
        · simp only [mul_one, mul_zero, add_zero] at h1; exact absurd h1 h11
        · simp only [mul_one] at h1; ext <;> [skip; rfl]
          field_simp; linear_combination h1
      · push Not at h11
        have h21 : X.2.1 ≠ 0 := fun h ↦ hcol1 ⟨h11, h⟩
        refine ⟨(-X.2.2 / X.2.1, 1), ⟨(mem_projLinePts_iff _).mpr (Or.inr ⟨_, rfl⟩),
          by field_simp; linear_combination -hdet, by field_simp; ring⟩, fun r ⟨hr, h1, h2⟩ ↦ ?_⟩
        rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩
        · simp only [mul_one, mul_zero, add_zero] at h2; exact absurd h2 h21
        · simp only [mul_one] at h2; ext <;> [skip; rfl]
          field_simp; linear_combination h2

private def isEigenDir {p : ℕ} (V : Mat2 p) (r : ZMod p × ZMod p) : Prop :=
  V.2.1 * r.1 ^ 2 - 2 * V.1.1 * r.1 * r.2 - V.1.2 * r.2 ^ 2 = 0

private instance instDecidableIsEigenDir {p : ℕ} (V : Mat2 p) :
    DecidablePred (isEigenDir V) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = 0))

private lemma matMul_V_matAdj_eq_zero_iff {p : ℕ} [Fact p.Prime] {X V : Mat2 p}
    (hX0 : X ≠ ((0, 0), (0, 0))) (htr : V.1.1 + V.2.2 = 0) {r : ZMod p × ZMod p}
    (hr : r ∈ projLinePts p)
    (hann : X.1.1 * r.1 + X.1.2 * r.2 = 0 ∧ X.2.1 * r.1 + X.2.2 * r.2 = 0) :
    matMul (matMul X V) (matAdj X) = ((0, 0), (0, 0)) ↔ isEigenDir V r := by
  have hV22 : V.2.2 = -V.1.1 := eq_neg_of_add_eq_zero_right htr
  rcases (mem_projLinePts_iff r).mp hr with rfl | ⟨t, rfl⟩
  · simp only [mul_one, mul_zero, add_zero] at hann
    have hcol2 : X.1.2 ≠ 0 ∨ X.2.2 ≠ 0 := by
      by_contra h; push Not at h
      exact hX0 (Prod.ext (Prod.ext hann.1 h.1) (Prod.ext hann.2 h.2))
    suffices (((X.1.2 = 0 ∨ V.2.1 = 0) ∨ X.2.2 = 0) ∧ ((X.1.2 = 0 ∨ V.2.1 = 0) ∨ X.1.2 = 0)) ∧
        ((X.2.2 = 0 ∨ V.2.1 = 0) ∨ X.2.2 = 0) ∧ ((X.2.2 = 0 ∨ V.2.1 = 0) ∨ X.1.2 = 0) ↔
        V.2.1 = 0 by
      simpa [matMul_def, matAdj_def, hann.1, hann.2, hV22, isEigenDir] using this
    constructor
    · rintro ⟨⟨_, h12⟩, ⟨h21, _⟩⟩
      rcases hcol2 with h2 | h2
      · exact (h12.resolve_right h2).resolve_left h2
      · exact (h21.resolve_right h2).resolve_left h2
    · intro hv; simp [hv]
  · simp only [mul_one] at hann
    have h12 : X.1.2 = -X.1.1 * t := by linear_combination hann.1
    have h22 : X.2.2 = -X.2.1 * t := by linear_combination hann.2
    have hcol1 : X.1.1 ≠ 0 ∨ X.2.1 ≠ 0 := by
      by_contra h; push Not at h
      have h12' : X.1.2 = 0 := by rw [h12, h.1]; ring
      have h22' : X.2.2 = 0 := by rw [h22, h.2]; ring
      exact hX0 (Prod.ext (Prod.ext h.1 h12') (Prod.ext h.2 h22'))
    set P := V.2.1 * t ^ 2 - 2 * V.1.1 * t - V.1.2
    have e11 : (matMul (matMul X V) (matAdj X)).1.1 = X.1.1 * X.2.1 * P := by
      simp only [matMul_def, matAdj_def, P, h12, h22, hV22]; ring
    have e12 : (matMul (matMul X V) (matAdj X)).1.2 = -(X.1.1 ^ 2 * P) := by
      simp only [matMul_def, matAdj_def, P, h12, h22, hV22]; ring
    have e21 : (matMul (matMul X V) (matAdj X)).2.1 = X.2.1 ^ 2 * P := by
      simp only [matMul_def, matAdj_def, P, h12, h22, hV22]; ring
    have e22 : (matMul (matMul X V) (matAdj X)).2.2 = -(X.2.1 * X.1.1 * P) := by
      simp only [matMul_def, matAdj_def, P, h12, h22, hV22]; ring
    have hmat_eq : (matMul (matMul X V) (matAdj X) = ((0, 0), (0, 0))) ↔ P = 0 := by
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, e11, e12, e21, e22]
      simp only [neg_eq_zero, mul_eq_zero, sq_eq_zero_iff]
      constructor
      · rintro ⟨⟨_, h12_0⟩, ⟨h21_0, _⟩⟩
        rcases hcol1 with h1 | h1
        · exact h12_0.resolve_left h1
        · exact h21_0.resolve_left h1
      · intro hP; simp [hP]
    simpa [isEigenDir, P] using hmat_eq

private lemma card_filter_projLinePts_isEigenDir {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Mat2 p} (hV0 : V ≠ ((0, 0), (0, 0))) (htr : V.1.1 + V.2.2 = 0) (D : ℤ)
    (hdet : matDet V = -(D : ZMod p)) :
    (((projLinePts p).filter (isEigenDir V)).card : ℤ) = 1 + legendreSym p D := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hV22 : V.2.2 = -V.1.1 := eq_neg_of_add_eq_zero_right htr
  have hdisc : V.1.1 ^ 2 + V.1.2 * V.2.1 = (D : ZMod p) := by
    rw [matDet_def, hV22] at hdet; linear_combination -hdet
  have hsplit : ((projLinePts p).filter (isEigenDir V)).card =
      (if isEigenDir V (1, 0) then 1 else 0) +
        (Finset.univ.filter fun t : ZMod p ↦ isEigenDir V (t, 1)).card := by
    rw [projLinePts, Finset.filter_insert]
    split_ifs with h10
    · rw [Finset.card_insert_of_notMem (by simp),
        Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      omega
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        zero_add]
  rw [hsplit]; push_cast
  by_cases hc : V.2.1 = 0
  · have h10 : isEigenDir V (1, 0) := by simp [isEigenDir, hc]
    split_ifs
    by_cases ha : V.1.1 = 0
    · have hb : V.1.2 ≠ 0 := fun h ↦
        hV0 (Prod.ext (Prod.ext ha h) (Prod.ext hc (by simp [hV22, ha])))
      have hemp : (Finset.univ.filter fun t : ZMod p ↦ isEigenDir V (t, 1)) = ∅ := by
        ext t; simp [isEigenDir, hc, ha, hb]
      have hD0 : (D : ZMod p) = 0 := by rw [← hdisc, ha, hc]; ring
      have hleg0 : legendreSym p D = 0 := (legendreSym.eq_zero_iff p D).mpr hD0
      rw [hemp, Finset.card_empty, hleg0]; simp
    · have h2a : 2 * V.1.1 ≠ 0 := mul_ne_zero h2ne ha
      have hsing : (Finset.univ.filter fun t : ZMod p ↦ isEigenDir V (t, 1)) =
          {-V.1.2 / (2 * V.1.1)} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          isEigenDir, hc, zero_mul, one_pow, mul_one, zero_sub]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · field_simp; linear_combination -h
        · rw [h]; field_simp; ring
      have hDsq : IsSquare (D : ZMod p) := ⟨V.1.1, by rw [← hdisc, hc]; ring⟩
      have hDne : (D : ZMod p) ≠ 0 := by rw [← hdisc, hc]; simp [ha]
      have hleg1 : legendreSym p D = 1 := (legendreSym.eq_one_iff p hDne).mpr hDsq
      rw [hsing, Finset.card_singleton, hleg1]; norm_num
  · have h10 : ¬ isEigenDir V (1, 0) := by simp [isEigenDir, hc]
    split_ifs
    have hbij : (Finset.univ.filter fun t : ZMod p ↦ isEigenDir V (t, 1)).card =
        (Finset.univ.filter fun u : ZMod p ↦ u ^ 2 = (D : ZMod p)).card := by
      refine Finset.card_bij (fun t _ ↦ V.2.1 * t - V.1.1) ?_ ?_ ?_
      · intro t ht
        have hqt := (Finset.mem_filter.mp ht).2
        simp only [isEigenDir, mul_one] at hqt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        linear_combination V.2.1 * hqt + hdisc
      · intro t₁ _ t₂ _ heq
        exact mul_left_cancel₀ hc (by linear_combination heq)
      · intro u hu
        have hu2 := (Finset.mem_filter.mp hu).2
        refine ⟨(u + V.1.1) / V.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by field_simp; ring⟩
        simp only [isEigenDir, mul_one, one_pow]
        apply mul_left_cancel₀ hc
        have hdiv : V.2.1 * ((u + V.1.1) / V.2.1) = u + V.1.1 := mul_div_cancel₀ _ hc
        calc V.2.1 * (V.2.1 * ((u + V.1.1) / V.2.1) ^ 2 -
              2 * V.1.1 * ((u + V.1.1) / V.2.1) - V.1.2)
            = (V.2.1 * ((u + V.1.1) / V.2.1) - V.1.1) ^ 2 - (V.1.1 ^ 2 + V.1.2 * V.2.1) := by ring
          _ = u ^ 2 - (D : ZMod p) := by rw [hdiv, hdisc]; ring
          _ = V.2.1 * 0 := by rw [sub_eq_zero.mpr hu2, mul_zero]
    have hsqrts : ((Finset.univ.filter fun u : ZMod p ↦ u ^ 2 = (D : ZMod p)).card : ℤ) =
        legendreSym p D + 1 := by
      have hcard := legendreSym.card_sqrts p hp2 D
      have hconv : (Finset.univ.filter fun u : ZMod p ↦ u ^ 2 = (D : ZMod p)) =
          {x : ZMod p | x ^ 2 = (D : ZMod p)}.toFinset := by ext x; simp
      rw [hconv]
      exact hcard
    rw [hbij, hsqrts]; ring

private lemma card_normShell_filter_coordDvd_conj {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {n : ℕ} {v : EisensteinQuaternion} (hv : v ∈ pureImShell (3 * n))
    (hndvd : ¬ CoordDvd p v) :
    (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ) =
      12 * (1 + @legendreSym p ⟨hp⟩ (-3 * (n : ℤ))) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e⟩ := exists_quatMat2Equiv (p := p) hp2 hp3
  let φ := e.equiv
  have hφ0 : ∀ q, q = 0 ↔ φ q = ((0, 0), (0, 0)) := fun q ↦
    ⟨fun h ↦ h ▸ e.map_zero, fun h ↦ φ.injective (h.trans e.map_zero.symm)⟩
  obtain ⟨hv_norm, hv_star⟩ := mem_pureImShell_iff.mp hv
  let V := φ (modPRingHom p v)
  have hV0 : V ≠ ((0, 0), (0, 0)) :=
    (hφ0 _).not.mp ((modPRingHom_eq_zero_iff v).not.mpr hndvd)
  have htr : V.1.1 + V.2.2 = 0 := by
    have hsum0 : matAdd (matAdj V) V = ((0, 0), (0, 0)) := by
      calc matAdd (matAdj V) V
          = matAdd (φ (modPRingHom p (star v))) (φ (modPRingHom p v)) := by
              rw [modPRingHom_star, e.map_star]
        _ = φ (modPRingHom p (star v + v)) := by rw [← e.map_add, ← map_add]
        _ = ((0, 0), (0, 0)) := by rw [hv_star, neg_add_cancel, map_zero, e.map_zero]
    have h1 := congrArg (fun M : Mat2 p ↦ M.1.1) hsum0
    rw [matAdd_def, matAdj_def] at h1; linear_combination h1
  have hdetV : matDet V = -((-3 * (n : ℤ) : ℤ) : ZMod p) := by
    rw [e.det_eq, normSqZMod_modPRingHom, hv_norm]; push_cast; ring
  have hfiber : ∀ r ∈ projLinePts p,
      ((normShell p).filter fun π ↦
        (φ (modPRingHom p π)).1.1 * r.1 + (φ (modPRingHom p π)).1.2 * r.2 = 0 ∧
        (φ (modPRingHom p π)).2.1 * r.1 + (φ (modPRingHom p π)).2.2 * r.2 = 0).card = 12 := by
    intro r hr
    let B : Mat2 p := ((r.2, -r.1), (0, 0))
    have hB0 : B ≠ ((0, 0), (0, 0)) := by
      intro h; apply projLinePts_ne_zero hr
      have h1 := congrArg (fun M : Mat2 p ↦ M.1.2) h
      have h2 := congrArg (fun M : Mat2 p ↦ M.1.1) h
      dsimp [B] at h1 h2; ext <;> [linear_combination -h1; exact h2]
    have hBdet : matDet B = 0 := by rw [matDet_def]; simp [B]
    set vB := zmodLift p (φ.symm B)
    have hvB_mod : modPRingHom p vB = φ.symm B := modPRingHom_zmodLift _
    have hvB_ndvd : ¬ CoordDvd p vB := by
      rw [← modPRingHom_eq_zero_iff, hvB_mod, hφ0, φ.apply_symm_apply]; exact hB0
    have hvB_dvd : (p : ℤ) ∣ vB.normSq := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← normSqZMod_modPRingHom, hvB_mod,
        ← e.det_eq, φ.apply_symm_apply, hBdet]
    have hfilt_eq : ((normShell p).filter fun π ↦
        (φ (modPRingHom p π)).1.1 * r.1 + (φ (modPRingHom p π)).1.2 * r.2 = 0 ∧
        (φ (modPRingHom p π)).2.1 * r.1 + (φ (modPRingHom p π)).2.2 * r.2 = 0) =
        (normShell p).filter (fun π ↦ CoordDvd p (vB * star π)) := by
      ext π; simp only [Finset.mem_filter, ← modPRingHom_eq_zero_iff, map_mul,
        modPRingHom_star, hvB_mod, hφ0]
      refine and_congr Iff.rfl ?_
      rw [e.map_mul, e.map_star, φ.apply_symm_apply, matMul_def, matAdj_def]
      dsimp [B]
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      simp only [zero_mul, add_zero, and_self, and_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linear_combination h2, by linear_combination -h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linear_combination -h2, by linear_combination h1⟩
    rw [hfilt_eq, card_normShell_filter_coordDvd_mul_star hp hvB_dvd hvB_ndvd]
  have hpart : ((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)) =
      ((projLinePts p).filter (isEigenDir V)).biUnion (fun r ↦
        (normShell p).filter fun π ↦
          (φ (modPRingHom p π)).1.1 * r.1 + (φ (modPRingHom p π)).1.2 * r.2 = 0 ∧
          (φ (modPRingHom p π)).2.1 * r.1 + (φ (modPRingHom p π)).2.2 * r.2 = 0) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_biUnion, ← modPRingHom_eq_zero_iff,
      map_mul, modPRingHom_star, hφ0]
    refine ⟨fun ⟨hπ, hconj⟩ ↦ ?_, fun ⟨r, ⟨hrP, heig⟩, hπ, hann⟩ ↦ ?_⟩
    · have hπ_norm := mem_normShell_iff.mp hπ
      have hX0 : φ (modPRingHom p π) ≠ ((0, 0), (0, 0)) := by
        intro hX0'
        obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp
          ((modPRingHom_eq_zero_iff π).mp ((hφ0 _).mpr hX0'))
        rw [normSq_mul, normSq_intCast] at hπ_norm
        have hu_nn := normSq_nonneg u
        by_cases hu0 : u.normSq = 0
        · rw [hu0, mul_zero] at hπ_norm; omega
        · have hu1 : 1 ≤ u.normSq := by omega
          nlinarith
      have hXdet : matDet (φ (modPRingHom p π)) = 0 := by
        rw [e.det_eq, normSqZMod_modPRingHom, hπ_norm]; simp
      rw [e.map_mul, e.map_mul, e.map_star] at hconj
      obtain ⟨r, ⟨hrP, hann⟩, _⟩ := existsUnique_projLinePt_ann hX0 hXdet
      exact ⟨r, ⟨hrP, (matMul_V_matAdj_eq_zero_iff hX0 htr hrP hann).mp hconj⟩, hπ, hann⟩
    · refine ⟨hπ, ?_⟩
      rw [e.map_mul, e.map_mul, e.map_star]
      by_cases hX0 : φ (modPRingHom p π) = ((0, 0), (0, 0))
      · rw [hX0, matMul_def, matAdj_def]; simp
      · exact (matMul_V_matAdj_eq_zero_iff hX0 htr hrP hann).mpr heig
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun r hr ↦ hfiber r (Finset.mem_filter.mp hr).1),
      Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm,
      card_filter_projLinePts_isEigenDir hp2 hV0 htr (-3 * (n : ℤ)) hdetV]
    ring
  · intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro π hπ1 hπ2
    obtain ⟨hπ, hann1⟩ := Finset.mem_filter.mp hπ1
    obtain ⟨_, hann2⟩ := Finset.mem_filter.mp hπ2
    have hπ_norm := mem_normShell_iff.mp hπ
    have hX0 : φ (modPRingHom p π) ≠ ((0, 0), (0, 0)) := by
      intro hX0'
      obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp
        ((modPRingHom_eq_zero_iff π).mp ((hφ0 _).mpr hX0'))
      rw [normSq_mul, normSq_intCast] at hπ_norm
      have hu_nn := normSq_nonneg u
      by_cases hu0 : u.normSq = 0
      · rw [hu0, mul_zero] at hπ_norm; omega
      · have hu1 : 1 ≤ u.normSq := by omega
        nlinarith
    have hXdet : matDet (φ (modPRingHom p π)) = 0 := by
      rw [e.det_eq, normSqZMod_modPRingHom, hπ_norm]; simp
    obtain ⟨r₀, _, huniq⟩ := existsUnique_projLinePt_ann hX0 hXdet
    exact hne ((huniq r₁ ⟨(Finset.mem_filter.mp hr₁).1, hann1⟩).trans
      (huniq r₂ ⟨(Finset.mem_filter.mp hr₂).1, hann2⟩).symm)

private lemma intCast_left_cancel {m : ℤ} (hm : m ≠ 0) {x y : EisensteinQuaternion}
    (h : (m : EisensteinQuaternion) * x = (m : EisensteinQuaternion) * y) : x = y := by
  have ha : m * x.a = m * y.a := by
    have := congrArg a h
    simpa [a_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hb : m * x.b = m * y.b := by
    have := congrArg b h
    simpa [b_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hc : m * x.c = m * y.c := by
    have := congrArg c h
    simpa [c_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hd : m * x.d = m * y.d := by
    have := congrArg d h
    simpa [d_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  ext
  · exact mul_left_cancel₀ hm ha
  · exact mul_left_cancel₀ hm hb
  · exact mul_left_cancel₀ hm hc
  · exact mul_left_cancel₀ hm hd

private lemma intCast_mul_coords (m : ℤ) (x : EisensteinQuaternion) :
    (m : EisensteinQuaternion) * x = ⟨m * x.a, m * x.b, m * x.c, m * x.d⟩ := by
  ext <;> simp [a_mul, b_mul, c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast]

private lemma coordDvd_prime_iff_exists_pureImShell {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {n : ℕ} {v : EisensteinQuaternion} (hv : v ∈ pureImShell (3 * n)) :
    CoordDvd p v ↔ p ^ 2 ∣ n ∧ ∃ v₀ ∈ pureImShell (3 * (n / p ^ 2)), v = (p : ℤ) * v₀ := by
  obtain ⟨hv_norm, hv_star⟩ := mem_pureImShell_iff.mp hv
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  refine ⟨fun hdvd ↦ ?_, fun ⟨_, v₀, _, hv_eq⟩ ↦
    coordDvd_iff_exists_mul.mpr ⟨v₀, hv_eq⟩⟩
  obtain ⟨v₀, rfl⟩ := coordDvd_iff_exists_mul.mp hdvd
  rw [normSq_mul, normSq_intCast] at hv_norm
  have hv₀_nn := normSq_nonneg v₀
  have hp2_dvd_3n : p ^ 2 ∣ 3 * n := by
    refine ⟨v₀.normSq.toNat, ?_⟩; zify
    rw [Int.toNat_of_nonneg hv₀_nn]; exact hv_norm.symm
  have hp2_dvd_n : p ^ 2 ∣ n :=
    (Nat.Prime.coprime_iff_not_dvd hp |>.mpr (fun h ↦ hp3 ((Nat.dvd_prime Nat.prime_three).mp h
      |>.resolve_left hp.ne_one)) |>.pow_left 2).dvd_of_dvd_mul_left hp2_dvd_3n
  refine ⟨hp2_dvd_n, v₀, mem_pureImShell_iff.mpr ⟨?_, ?_⟩, rfl⟩
  · have hmul : (p : ℤ) ^ 2 * (3 * (n / p ^ 2) : ℕ) = (p : ℤ) ^ 2 * v₀.normSq := by
      have := Nat.mul_div_cancel' hp2_dvd_n
      calc (p : ℤ) ^ 2 * (3 * (n / p ^ 2) : ℕ)
          = (3 * (p ^ 2 * (n / p ^ 2)) : ℕ) := by push_cast; ring
        _ = (3 * n : ℕ) := by rw [this]
        _ = (p : ℤ) ^ 2 * v₀.normSq := hv_norm.symm
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) hmul.symm
  · have hst : ((p : ℤ) : EisensteinQuaternion) * star v₀ =
        ((p : ℤ) : EisensteinQuaternion) * (-v₀) := by
      have hp_star : star ((p : ℤ) : EisensteinQuaternion) = (p : ℤ) := by ext <;> simp
      calc ((p : ℤ) : EisensteinQuaternion) * star v₀
          = star v₀ * ((p : ℤ) : EisensteinQuaternion) := intCast_mul_comm _ _
        _ = star (((p : ℤ) : EisensteinQuaternion) * v₀) := by rw [star_mul, hp_star]
        _ = -(((p : ℤ) : EisensteinQuaternion) * v₀) := hv_star
        _ = ((p : ℤ) : EisensteinQuaternion) * (-v₀) := by rw [mul_neg]
    exact intCast_left_cancel hp0 hst

private lemma card_pureImShell_filter_coordDvd {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (n : ℕ) :
    ((pureImShell (3 * n)).filter (CoordDvd p)).card =
      if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  split_ifs with hdvd
  · refine Finset.card_bij (fun v hv ↦
      ⟨v.a / p, v.b / p, v.c / p, v.d / p⟩) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_mem, hcov⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, v₀, hv₀, rfl⟩ := (coordDvd_prime_iff_exists_pureImShell hp hp3 hv_mem).mp hcov
      have heq : (⟨(((p : ℤ) : EisensteinQuaternion) * v₀).a / p,
          (((p : ℤ) : EisensteinQuaternion) * v₀).b / p,
          (((p : ℤ) : EisensteinQuaternion) * v₀).c / p,
          (((p : ℤ) : EisensteinQuaternion) * v₀).d / p⟩ : EisensteinQuaternion) = v₀ := by
        rw [intCast_mul_coords]
        ext <;> simp [Int.mul_ediv_cancel_left _ hp0]
      rwa [heq]
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨_, h1⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hv₂
      obtain ⟨q₁, rfl⟩ := coordDvd_iff_exists_mul.mp h1
      obtain ⟨q₂, rfl⟩ := coordDvd_iff_exists_mul.mp h2
      rw [intCast_mul_coords, intCast_mul_coords] at heq
      have hq : q₁ = q₂ := by
        ext
        · simpa [Int.mul_ediv_cancel_left _ hp0] using congrArg a heq
        · simpa [Int.mul_ediv_cancel_left _ hp0] using congrArg b heq
        · simpa [Int.mul_ediv_cancel_left _ hp0] using congrArg c heq
        · simpa [Int.mul_ediv_cancel_left _ hp0] using congrArg d heq
      rw [hq]
    · intro v₀ hv₀
      have hmem : ((p : ℤ) : EisensteinQuaternion) * v₀ ∈ pureImShell (3 * n) := by
        rw [mem_pureImShell_iff] at hv₀ ⊢
        refine ⟨?_, ?_⟩
        · rw [normSq_mul, normSq_intCast, hv₀.1]
          have := Nat.mul_div_cancel' hdvd
          calc (p : ℤ) ^ 2 * (3 * (n / p ^ 2) : ℕ) = (3 * (p ^ 2 * (n / p ^ 2)) : ℕ) := by
                push_cast; ring
            _ = (3 * n : ℕ) := by rw [this]
        · have hp_star : star ((p : ℤ) : EisensteinQuaternion) = (p : ℤ) := by ext <;> simp
          rw [star_mul, hp_star, hv₀.2, neg_mul, ← intCast_mul_comm ((p : ℤ)) v₀]
      refine ⟨(p : ℤ) * v₀,
        Finset.mem_filter.mpr ⟨hmem, coordDvd_iff_exists_mul.mpr ⟨v₀, rfl⟩⟩, ?_⟩
      rw [intCast_mul_coords]
      ext <;> simp [Int.mul_ediv_cancel_left _ hp0]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hcov
    exact hdvd ((coordDvd_prime_iff_exists_pureImShell hp hp3 hv).mp hcov).1

private lemma matMul_eq_zero_of_det_zero_of_trace_zero {p : ℕ} [Fact p.Prime]
    {A B : Mat2 p} (hdetA : matDet A = 0) (hdetB : matDet B = 0)
    (hBA_ne : matMul B A ≠ ((0, 0), (0, 0)))
    (htr : (matMul B A).1.1 + (matMul B A).2.2 = 0) :
    matMul A B = ((0, 0), (0, 0)) := by
  let C := matMul A B
  have htrC : C.1.1 + C.2.2 = 0 := by
    simp only [C, matMul_def] at htr ⊢; linear_combination htr
  have hdetC : C.1.1 ^ 2 + C.1.2 * C.2.1 = 0 := by
    have hmul_det : C.1.1 * C.2.2 - C.1.2 * C.2.1 = matDet A * matDet B := by
      simp only [C, matMul_def, matDet_def]; ring
    rw [hdetA, zero_mul] at hmul_det
    linear_combination C.1.1 * htrC - hmul_det
  have hBC11 : B.1.1 * C.1.1 + B.1.2 * C.2.1 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetB htr ⊢
    linear_combination B.1.1 * htr - A.2.2 * hdetB
  have hBC12 : B.1.1 * C.1.2 + B.1.2 * C.2.2 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetB htr ⊢
    linear_combination B.1.2 * htr + A.1.2 * hdetB
  have hBC21 : B.2.1 * C.1.1 + B.2.2 * C.2.1 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetB htr ⊢
    linear_combination B.2.1 * htr + A.2.1 * hdetB
  have hCA11 : C.1.1 * A.1.1 + C.1.2 * A.2.1 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetA htr ⊢
    linear_combination A.1.1 * htr - B.2.2 * hdetA
  have hCA12 : C.1.1 * A.1.2 + C.1.2 * A.2.2 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetA htr ⊢
    linear_combination A.1.2 * htr + B.1.2 * hdetA
  have hCA21 : C.2.1 * A.1.1 + C.2.2 * A.2.1 = 0 := by
    simp only [C, matMul_def, matDet_def] at hdetA htr ⊢
    linear_combination A.2.1 * htr + B.2.1 * hdetA
  by_contra hC
  have hZ0 : ∀ c : ZMod p, c ≠ 0 →
      (c ^ 2 * (matMul B A).1.1 = 0 ∧ c ^ 2 * (matMul B A).1.2 = 0 ∧
       c ^ 2 * (matMul B A).2.1 = 0 ∧ c ^ 2 * (matMul B A).2.2 = 0) → False := by
    intro c hc ⟨h11, h12, h21, h22⟩
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    apply hBA_ne
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.mp h11).resolve_left hc2
    · exact (mul_eq_zero.mp h12).resolve_left hc2
    · exact (mul_eq_zero.mp h21).resolve_left hc2
    · exact (mul_eq_zero.mp h22).resolve_left hc2
  by_cases h11 : C.1.1 ≠ 0
  · refine hZ0 C.1.1 h11 ⟨?_, ?_, ?_, ?_⟩
    · simp only [matMul_def]; linear_combination
        (C.1.1 * A.1.1) * hBC11 - (B.1.2 * C.2.1) * hCA11 + (B.1.2 * A.2.1) * hdetC
    · simp only [matMul_def]; linear_combination
        (C.1.1 * A.1.2) * hBC11 - (B.1.2 * C.2.1) * hCA12 + (B.1.2 * A.2.2) * hdetC
    · simp only [matMul_def]; linear_combination
        (C.1.1 * A.1.1) * hBC21 - (B.2.2 * C.2.1) * hCA11 + (B.2.2 * A.2.1) * hdetC
    · simp only [matMul_def]; linear_combination
        (C.1.1 * A.1.2) * hBC21 - (B.2.2 * C.2.1) * hCA12 + (B.2.2 * A.2.2) * hdetC
  · push Not at h11
    have h22 : C.2.2 = 0 := by linear_combination htrC - h11
    by_cases h12 : C.1.2 ≠ 0
    · have hBC22 : B.2.1 * C.1.2 + B.2.2 * C.2.2 = 0 := by
        simp only [C, matMul_def, matDet_def] at hdetB htr ⊢
        linear_combination B.2.2 * htr - A.1.1 * hdetB
      have hB11 : B.1.1 * C.1.2 = 0 := by linear_combination hBC12 - B.1.2 * h22
      have hB21 : B.2.1 * C.1.2 = 0 := by linear_combination hBC22 - B.2.2 * h22
      have hA21 : C.1.2 * A.2.1 = 0 := by linear_combination hCA11 - A.1.1 * h11
      have hA22 : C.1.2 * A.2.2 = 0 := by linear_combination hCA12 - A.1.2 * h11
      refine hZ0 C.1.2 h12 ⟨?_, ?_, ?_, ?_⟩
      · simp only [matMul_def]
        linear_combination (C.1.2 * A.1.1) * hB11 + (C.1.2 * B.1.2) * hA21
      · simp only [matMul_def]
        linear_combination (C.1.2 * A.1.2) * hB11 + (C.1.2 * B.1.2) * hA22
      · simp only [matMul_def]
        linear_combination (C.1.2 * A.1.1) * hB21 + (C.1.2 * B.2.2) * hA21
      · simp only [matMul_def]
        linear_combination (C.1.2 * A.1.2) * hB21 + (C.1.2 * B.2.2) * hA22
    · push Not at h12
      have h21 : C.2.1 ≠ 0 := by
        intro h21; apply hC; exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      have hCA22 : C.2.1 * A.1.2 + C.2.2 * A.2.2 = 0 := by
        simp only [C, matMul_def, matDet_def] at hdetA htr ⊢
        linear_combination A.2.2 * htr - B.1.1 * hdetA
      have hB12 : B.1.2 * C.2.1 = 0 := by linear_combination hBC11 - B.1.1 * h11
      have hB22 : B.2.2 * C.2.1 = 0 := by linear_combination hBC21 - B.2.1 * h11
      have hA11 : C.2.1 * A.1.1 = 0 := by linear_combination hCA21 - A.2.1 * h22
      have hA12 : C.2.1 * A.1.2 = 0 := by linear_combination hCA22 - A.2.2 * h22
      refine hZ0 C.2.1 h21 ⟨?_, ?_, ?_, ?_⟩
      · simp only [matMul_def]
        linear_combination (C.2.1 * B.1.1) * hA11 + (C.2.1 * A.2.1) * hB12
      · simp only [matMul_def]
        linear_combination (C.2.1 * B.1.1) * hA12 + (C.2.1 * A.2.2) * hB12
      · simp only [matMul_def]
        linear_combination (C.2.1 * B.2.1) * hA11 + (C.2.1 * A.2.1) * hB22
      · simp only [matMul_def]
        linear_combination (C.2.1 * B.2.1) * hA12 + (C.2.1 * A.2.2) * hB22

private lemma card_pureImShell_prod_filter_not_coordDvd {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (n : ℕ) :
    (((pureImShell (3 * n) ×ˢ normShell p).filter
      fun x : EisensteinQuaternion × EisensteinQuaternion ↦
        ¬ CoordDvd p (x.2 * x.1 * star x.2)).card : ℤ) =
      12 * (((pureImShell (3 * (p ^ 2 * n))).card : ℤ) - ((pureImShell (3 * n)).card : ℤ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := exists_quatMat2Equiv (p := p) hp2 hp3
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hp_star : star ((p : ℤ) : EisensteinQuaternion) = (p : ℤ) := by ext <;> simp
  let T := (pureImShell (3 * (p ^ 2 * n))).filter fun z ↦ ¬ CoordDvd p z
  have hT_card : (T.card : ℤ) =
      ((pureImShell (3 * (p ^ 2 * n))).card : ℤ) - ((pureImShell (3 * n)).card : ℤ) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := pureImShell (3 * (p ^ 2 * n))) (p := CoordDvd p)
    have hdvd_p2 : p ^ 2 ∣ p ^ 2 * n := dvd_mul_right _ _
    have hfilt := card_pureImShell_filter_coordDvd hp hp3 (p ^ 2 * n)
    split_ifs at hfilt
    rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)] at hfilt
    dsimp [T]; omega
  let U := T.biUnion fun z ↦
    ((normShell p).filter fun π' ↦ CoordDvd p (z * star π')).image fun π' ↦ (z, π')
  have hU_card : (U.card : ℤ) = 12 * (T.card : ℤ) := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ z ∈ T,
          (((normShell p).filter fun π' ↦ CoordDvd p (z * star π')).image
            fun π' ↦ (z, π')).card = 12 := by
        intro z hz
        obtain ⟨hz_mem, hz_ndvd⟩ := Finset.mem_filter.mp hz
        have hz_dvd : (p : ℤ) ∣ z.normSq := by
          rw [(mem_pureImShell_iff.mp hz_mem).1]
          exact ⟨3 * (p : ℤ) * (n : ℤ), by push_cast; ring⟩
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          card_normShell_filter_coordDvd_mul_star hp hz_dvd hz_ndvd]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
      norm_num
    · intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hbij : ((pureImShell (3 * n) ×ˢ normShell p).filter
      fun x : EisensteinQuaternion × EisensteinQuaternion ↦
        ¬ CoordDvd p (x.2 * x.1 * star x.2)).card = U.card := by
    refine Finset.card_bij (fun x _ ↦ (x.2 * x.1 * star x.2, star x.2)) ?_ ?_ ?_
    · intro ⟨v, π⟩ hx
      obtain ⟨hmem, hndvd⟩ := Finset.mem_filter.mp hx
      obtain ⟨hv, hπ⟩ := Finset.mem_product.mp hmem
      obtain ⟨hv_norm, hv_star⟩ := mem_pureImShell_iff.mp hv
      have hπ_norm := mem_normShell_iff.mp hπ
      have hz_mem : π * v * star π ∈ pureImShell (3 * (p ^ 2 * n)) := by
        rw [mem_pureImShell_iff]
        refine ⟨?_, ?_⟩
        · rw [normSq_mul, normSq_mul, normSq_star, hv_norm, hπ_norm]; push_cast; ring
        · simp [mul_assoc, hv_star]
      have hz_T : π * v * star π ∈ T := Finset.mem_filter.mpr ⟨hz_mem, hndvd⟩
      have hπ'_mem : star π ∈ normShell p := by
        rw [mem_normShell_iff, normSq_star, hπ_norm]
      have hcov : CoordDvd p ((π * v * star π) * star (star π)) := by
        rw [star_star, mul_assoc, mul_assoc, star_mul_self, hπ_norm, ← intCast_mul_comm]
        refine coordDvd_iff_exists_mul.mpr ⟨π * v, ?_⟩
        rw [← mul_assoc, ← intCast_mul_comm ((p : ℤ)) π, mul_assoc]
      exact Finset.mem_biUnion.mpr ⟨π * v * star π, hz_T,
        Finset.mem_image.mpr ⟨star π, Finset.mem_filter.mpr ⟨hπ'_mem, hcov⟩, rfl⟩⟩
    · intro ⟨v₁, π₁⟩ hx1 ⟨v₂, π₂⟩ hx2 heq
      have hπ_eq : π₁ = π₂ := star_injective (Prod.mk.inj heq).2
      subst hπ_eq
      obtain ⟨hmem1, _⟩ := Finset.mem_filter.mp hx1
      have hπ_norm := mem_normShell_iff.mp (Finset.mem_product.mp hmem1).2
      have hconj_eq : π₁ * v₁ * star π₁ = π₁ * v₂ * star π₁ := (Prod.mk.inj heq).1
      have hmul : ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v₁) =
          ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v₂) := by
        calc ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v₁)
            = (star π₁ * π₁) * (v₁ * (star π₁ * π₁)) := by
                rw [star_mul_self, hπ_norm, ← intCast_mul_comm ((p : ℤ)) v₁]
          _ = star π₁ * (π₁ * v₁ * star π₁) * π₁ := by simp only [mul_assoc]
          _ = star π₁ * (π₁ * v₂ * star π₁) * π₁ := by rw [hconj_eq]
          _ = (star π₁ * π₁) * (v₂ * (star π₁ * π₁)) := by simp only [mul_assoc]
          _ = ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v₂) := by
                rw [star_mul_self, hπ_norm, ← intCast_mul_comm ((p : ℤ)) v₂]
      exact Prod.ext (intCast_left_cancel hp0 (intCast_left_cancel hp0 hmul)) rfl
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨z, hz_T, hx_im⟩
      rcases Finset.mem_image.mp hx_im with ⟨π', hπ'_filt, rfl⟩
      obtain ⟨hz_mem, hz_ndvd⟩ := Finset.mem_filter.mp hz_T
      obtain ⟨hπ'_mem, hcov_z⟩ := Finset.mem_filter.mp hπ'_filt
      obtain ⟨hz_norm, hz_star⟩ := mem_pureImShell_iff.mp hz_mem
      have hπ'_norm := mem_normShell_iff.mp hπ'_mem
      set π := star π'
      have hπ_mem : π ∈ normShell p := by rw [mem_normShell_iff, normSq_star, hπ'_norm]
      have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ_mem
      have hzπ : CoordDvd p (z * π) := by simpa [π] using hcov_z
      obtain ⟨w, hw_eq⟩ := coordDvd_iff_exists_mul.mp hzπ
      have hz_eq_w : z = w * star π := by
        refine intCast_left_cancel hp0 ?_
        calc ((p : ℤ) : EisensteinQuaternion) * z
            = z * (π * star π) := by rw [mul_star_self, hπ_norm, intCast_mul_comm]
          _ = (z * π) * star π := by rw [mul_assoc]
          _ = (((p : ℤ) : EisensteinQuaternion) * w) * star π := by rw [hw_eq]
          _ = ((p : ℤ) : EisensteinQuaternion) * (w * star π) := by rw [mul_assoc]
      have hw_norm : w.normSq = (3 * p * n : ℕ) := by
        have h := congrArg normSq hw_eq
        rw [normSq_mul, normSq_mul, normSq_intCast, hz_norm, hπ_norm] at h
        have hmul : (p : ℤ) ^ 2 * w.normSq = (p : ℤ) ^ 2 * (3 * p * n : ℕ) := by
          push_cast at h ⊢; linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) hmul
      have hcov_starπw : CoordDvd p (star π * w) := by
        rw [← modPRingHom_eq_zero_iff]
        apply e.equiv.injective
        rw [e.map_zero, map_mul, e.map_mul]
        apply matMul_eq_zero_of_det_zero_of_trace_zero
        · rw [e.det_eq, normSqZMod_modPRingHom, normSq_star, hπ_norm]; simp
        · rw [e.det_eq, normSqZMod_modPRingHom, hw_norm]; simp
        · rw [← e.map_mul, ← map_mul, ← hz_eq_w, ← e.map_zero]
          intro h0
          exact hz_ndvd ((modPRingHom_eq_zero_iff z).mp (e.equiv.injective h0))
        · rw [← e.map_mul, ← map_mul, ← hz_eq_w]
          have htr_z : modPRingHom p z + star (modPRingHom p z) = 0 := by
            rw [← modPRingHom_star, hz_star, map_neg, add_neg_cancel]
          have hmat_tr := congrArg e.equiv htr_z
          rw [e.map_add, e.map_star, e.map_zero] at hmat_tr
          have h11 := congrArg (fun M : Mat2 p ↦ M.1.1) hmat_tr
          simpa [matAdd_def, matAdj_def] using h11
      obtain ⟨v, hv_eq⟩ := coordDvd_iff_exists_mul.mp hcov_starπw
      have hconj_eq_p2v : star π * z * π =
          ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v) := by
        calc star π * z * π
            = star π * (z * π) := by rw [mul_assoc]
          _ = star π * (((p : ℤ) : EisensteinQuaternion) * w) := by rw [hw_eq]
          _ = ((p : ℤ) : EisensteinQuaternion) * (star π * w) := by
                rw [← mul_assoc, ← intCast_mul_comm ((p : ℤ)) (star π), mul_assoc]
          _ = ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v) := by
                rw [hv_eq]
      have hv_norm : v.normSq = (3 * n : ℕ) := by
        have h := congrArg normSq hconj_eq_p2v
        rw [normSq_mul, normSq_mul, normSq_star, normSq_mul, normSq_mul,
          normSq_intCast, hz_norm, hπ_norm] at h
        have hp4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 hp0
        have hmul : (p : ℤ) ^ 4 * v.normSq = (p : ℤ) ^ 4 * (3 * n : ℕ) := by
          push_cast at h ⊢; linarith
        exact mul_left_cancel₀ hp4 hmul
      have hv_star : star v = -v := by
        apply intCast_left_cancel hp0
        apply intCast_left_cancel hp0
        have hst : star (star π * z * π) = -(star π * z * π) := by
          simp [mul_assoc, hz_star]
        rw [hconj_eq_p2v] at hst
        have hst_lhs : star (((p : ℤ) : EisensteinQuaternion) *
            (((p : ℤ) : EisensteinQuaternion) * v)) =
            ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * star v) := by
          rw [star_mul, star_mul, hp_star, ← intCast_mul_comm ((p : ℤ)) (star v),
            ← mul_assoc, ← intCast_mul_comm ((p : ℤ)) (((p : ℤ) : EisensteinQuaternion) * star v),
            mul_assoc]
        rw [hst_lhs, ← mul_neg, ← mul_neg] at hst
        exact hst
      have hv_mem : v ∈ pureImShell (3 * n) := mem_pureImShell_iff.mpr ⟨hv_norm, hv_star⟩
      have hconj_back : π * v * star π = z := by
        apply intCast_left_cancel hp0
        apply intCast_left_cancel hp0
        calc ((p : ℤ) : EisensteinQuaternion) *
              (((p : ℤ) : EisensteinQuaternion) * (π * v * star π))
            = ((p : ℤ) : EisensteinQuaternion) *
                ((((p : ℤ) : EisensteinQuaternion) * π) * (v * star π)) := by simp only [mul_assoc]
          _ = ((p : ℤ) : EisensteinQuaternion) *
                ((π * ((p : ℤ) : EisensteinQuaternion)) * (v * star π)) := by
                rw [intCast_mul_comm ((p : ℤ)) π]
          _ = (((p : ℤ) : EisensteinQuaternion) * π) *
                (((p : ℤ) : EisensteinQuaternion) * (v * star π)) := by simp only [mul_assoc]
          _ = (π * ((p : ℤ) : EisensteinQuaternion)) *
                (((p : ℤ) : EisensteinQuaternion) * (v * star π)) := by
                rw [intCast_mul_comm ((p : ℤ)) π]
          _ = π * (((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * v)) *
                star π := by simp only [mul_assoc]
          _ = π * (star π * z * π) * star π := by rw [← hconj_eq_p2v]
          _ = (π * star π) * z * (π * star π) := by simp only [mul_assoc]
          _ = ((p : ℤ) : EisensteinQuaternion) * (((p : ℤ) : EisensteinQuaternion) * z) := by
                rw [mul_star_self, hπ_norm, mul_assoc ((p : ℤ) : EisensteinQuaternion) z,
                  ← intCast_mul_comm ((p : ℤ)) z, ← mul_assoc]
      refine ⟨(v, π), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_mem, hπ_mem⟩, ?_⟩, ?_⟩
      · rwa [hconj_back]
      · exact Prod.ext hconj_back (by simp [π])
  rw [hbij, hU_card, hT_card]

/-- **Cooper–Lam prime-square recurrence** (`main.tex` line 352): for every prime `p ≥ 5` and
`n : ℕ` with `n % 12 = 2`,
`r113Card (p ^ 2 * n) + legendreSym p (-3 * n) * r113Card n +
p * (if p ^ 2 ∣ n then r113Card (n / p ^ 2) else 0) = (p + 1) * r113Card n`. -/
theorem r113Card_prime_sq_recurrence {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : n % 12 = 2) :
    (r113Card (p ^ 2 * n) : ℤ) + @legendreSym p ⟨hp⟩ (-3 * (n : ℤ)) * (r113Card n : ℤ) +
      (p : ℤ) * (if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) =
    ((p : ℤ) + 1) * (r113Card n : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hodd : p % 2 = 1 := by omega
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [sq, Nat.mul_mod, h]
  have hn4 : n % 4 = 2 := by have := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 12); omega
  have hp2n4 : (p ^ 2 * n) % 4 = 2 := by rw [Nat.mul_mod, hp2_mod4, hn4]
  have hshell_n : ((pureImShell (3 * n)).card : ℤ) = 3 * (r113Card n : ℤ) := by
    exact_mod_cast card_pureImShell_three_mul hn4
  have hshell_p2n : ((pureImShell (3 * (p ^ 2 * n))).card : ℤ) =
      3 * (r113Card (p ^ 2 * n) : ℤ) := by
    exact_mod_cast card_pureImShell_three_mul hp2n4
  have hshell_div : ((if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 : ℕ) : ℤ) =
      3 * (if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) := by
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
      have hm4 : m % 4 = 2 := by
        have h4 : (p ^ 2 * m) % 4 = 2 := hn4
        rw [Nat.mul_mod, hp2_mod4, one_mul, Nat.mod_mod] at h4; exact h4
      exact_mod_cast card_pureImShell_three_mul hm4
    · simp
  let S := pureImShell (3 * n) ×ˢ normShell p
  have hS_total : (S.card : ℤ) = ((pureImShell (3 * n)).card : ℤ) * (12 * ((p : ℤ) + 1)) := by
    rw [Finset.card_product, card_normShell_of_prime_ne_three hp hp3]
    push_cast; ring
  have hS_split : ((S.filter fun x ↦ CoordDvd p (x.2 * x.1 * star x.2)).card : ℤ) +
      ((S.filter fun x ↦ ¬ CoordDvd p (x.2 * x.1 * star x.2)).card : ℤ) = (S.card : ℤ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hS_dvd : ((S.filter fun x ↦ CoordDvd p (x.2 * x.1 * star x.2)).card : ℤ) =
      ∑ v ∈ pureImShell (3 * n),
        (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  have hS_dvd_eval : ((S.filter fun x ↦ CoordDvd p (x.2 * x.1 * star x.2)).card : ℤ) =
      ((if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 : ℕ) : ℤ) *
        (12 * ((p : ℤ) + 1)) +
      (((pureImShell (3 * n)).card : ℤ) -
        ((if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 : ℕ) : ℤ)) *
        (12 * (1 + legendreSym p (-3 * (n : ℤ)))) := by
    rw [hS_dvd, ← Finset.sum_filter_add_sum_filter_not (s := pureImShell (3 * n)) (p := CoordDvd p)]
    have h1 : (∑ v ∈ (pureImShell (3 * n)).filter (CoordDvd p),
        (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ)) =
        ((if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 : ℕ) : ℤ) *
          (12 * ((p : ℤ) + 1)) := by
      have hterm : ∀ v ∈ (pureImShell (3 * n)).filter (CoordDvd p),
          (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ) =
            12 * ((p : ℤ) + 1) := by
        intro v hv
        have hdvd := (Finset.mem_filter.mp hv).2
        have hall : ((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)) = normShell p := by
          ext π; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _; exact (hdvd.mul_left π).mul_right (star π)
        rw [hall, card_normShell_of_prime_ne_three hp hp3]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_pureImShell_filter_coordDvd hp hp3 n]
    have h2 : (∑ v ∈ (pureImShell (3 * n)).filter (fun v ↦ ¬ CoordDvd p v),
        (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ)) =
        (((pureImShell (3 * n)).card : ℤ) -
          ((if p ^ 2 ∣ n then (pureImShell (3 * (n / p ^ 2))).card else 0 : ℕ) : ℤ)) *
          (12 * (1 + legendreSym p (-3 * (n : ℤ)))) := by
      have hterm : ∀ v ∈ (pureImShell (3 * n)).filter (fun v ↦ ¬ CoordDvd p v),
          (((normShell p).filter fun π ↦ CoordDvd p (π * v * star π)).card : ℤ) =
            12 * (1 + legendreSym p (-3 * (n : ℤ))) := by
        intro v hv
        obtain ⟨hv_mem, hv_ndvd⟩ := Finset.mem_filter.mp hv
        exact card_normShell_filter_coordDvd_conj hp hp5 hv_mem hv_ndvd
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hsub := Finset.card_filter_add_card_filter_not
        (s := pureImShell (3 * n)) (p := CoordDvd p)
      rw [card_pureImShell_filter_coordDvd hp hp3 n] at hsub
      omega
    rw [h1, h2]
  have hS_ndvd := card_pureImShell_prod_filter_not_coordDvd hp hp2 hp3 n
  have hleg_mul_div : legendreSym p (-3 * (n : ℤ)) *
      (if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) = 0 := by
    split_ifs with hdvd
    · have hp_dvd_n : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd
      have hzero : ((-3 * (n : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        have : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd_n
        rw [this, mul_zero]
      rw [(legendreSym.eq_zero_iff p (-3 * (n : ℤ))).mpr hzero, zero_mul]
    · simp
  rw [hS_dvd_eval, hS_ndvd, hS_total, hshell_n, hshell_p2n, hshell_div] at hS_split
  have hmain : (3 * if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) * (12 * ((p : ℤ) + 1)) +
      (3 * (r113Card n : ℤ) - 3 * if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) *
        (12 * (1 + legendreSym p (-3 * (n : ℤ)))) +
      12 * (3 * (r113Card (p ^ 2 * n) : ℤ) - 3 * (r113Card n : ℤ)) =
      3 * (r113Card n : ℤ) * (12 * ((p : ℤ) + 1)) := hS_split
  linarith [hmain, hleg_mul_div]

end CooperLamRecurrence

/-! ### Section 3: Shemanske's Class-Number Formula via Venkov's Action -/

section VenkovClassNumber

private lemma pureImShell_three_mul_nonempty {n : ℕ} (hn : n % 12 = 2) :
    (pureImShell (3 * n)).Nonempty := by
  have hrep : Nat.IsDiagTernaryRepr 1 1 3 n := by
    by_contra hnot
    have hmem : n ∈ Nat.diagTernaryExceptionalSet 1 1 3 := hnot
    rw [Nat.diagTernaryExceptionalSet_one_one_three, Set.mem_ofPred_eq] at hmem
    obtain ⟨k, l, hk⟩ := hmem
    rcases k with _ | k
    · omega
    · have : n % 3 = 0 := by
        rw [hk, pow_succ', mul_assoc, show 9 * (9 ^ k * (9 * l + 6)) =
          3 * (3 * (9 ^ k * (9 * l + 6))) by ring, Nat.mul_mod_right]
      omega
  obtain ⟨x, y, z, hxyz⟩ := hrep
  have hpos_r113 : 0 < r113Card n := by
    rw [r113Card_def, Finset.card_pos]
    refine ⟨(x, y, z), mem_r113Finset_iff.mpr ?_⟩
    dsimp only at hxyz ⊢; push_cast at hxyz; linarith
  rw [← Finset.card_pos, card_pureImShell_three_mul (by omega : n % 4 = 2)]
  omega

/-- **Shemanske's class-number formula** (`main.tex` `\label{r133-h3n-relation}`): for squarefree
`n : ℕ` with `n % 12 = 2`, `r113Card n = 2 * Nat.card (PosDefProperClass (12 * n))`. -/
theorem r113Card_eq_two_mul_natCard_posDefProperClass {n : ℕ} (hsf : Squarefree n)
    (hn : n % 12 = 2) :
    r113Card n =
      2 * Nat.card (@TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n) ⟨by omega⟩) := by
  let _ : NeZero (12 * n) := ⟨by omega⟩
  obtain ⟨v₀, hv₀⟩ := pureImShell_three_mul_nonempty hn
  have hv₀_mem := mem_pureImShell_iff.mp hv₀
  have hne_orb : Nonempty (ConjOrbit (3 * n)) :=
    ⟨Quotient.mk _ ⟨v₀, mem_normShell_iff.mpr hv₀_mem.1, hv₀_mem.2⟩⟩
  obtain ⟨e⟩ := exists_posDefProperClass_equiv_conjOrbit hsf hn hne_orb
  have hcard_eq : Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n)) =
      Fintype.card (ConjOrbit (3 * n)) :=
    (Nat.card_eq_of_bijective e e.bijective).trans
      (@Nat.card_eq_fintype_card (ConjOrbit (3 * n)) _)
  have hcard_carrier : Fintype.card (PureImCarrier (3 * n)) = (pureImShell (3 * n)).card := by
    have hsub : (Finset.univ : Finset (PureImCarrier (3 * n))).map
        ⟨Subtype.val, Subtype.val_injective⟩ = pureImShell (3 * n) := by
      ext v; simp [mem_pureImShell_iff, mem_normShell_iff]
    rw [← hsub, Finset.card_map, Finset.card_univ]
  have h6 := card_pureImCarrier_eq_six_mul_card_conjOrbit hn
  rw [hcard_carrier, card_pureImShell_three_mul (by omega : n % 4 = 2)] at h6
  omega

/-- **Shemanske's class-number formula** (`main.tex` `\label{r133-h3n-relation}`): for squarefree
`n : ℕ` with `n % 12 = 2`, `r113Card n = 2 * #(TauCeti.primitiveReducedForms (12 * n))`. -/
theorem r113Card_eq_two_mul_card_primitiveReducedForms {n : ℕ} (hsf : Squarefree n)
    (hn : n % 12 = 2) :
    r113Card n = 2 * #(TauCeti.primitiveReducedForms (12 * n)) := by
  let _ : NeZero (12 * n) := ⟨by omega⟩
  have hn12 : (-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1 := Or.inl (by omega)
  let _ : Fact ((-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1) := ⟨hn12⟩
  rw [r113Card_eq_two_mul_natCard_posDefProperClass hsf hn,
    TauCeti.BinaryQuadraticForm.nat_card_posDefProperClass]

end VenkovClassNumber

end Papers.arxiv_2110_12682
