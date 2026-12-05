module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2102_02739.DivisorLowerBounds

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diophantine Representation of $a_n$ and Proof of Cori's First Conjecture

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
second half of Section 4 of Niccolò Castronuovo, *On the number of fixed points of the map
$\gamma$* (`arXiv:2102.02739`).

## Main declarations

* `divisorsCongOne`, `diophantineSols`, `aSeq_eq_one_add_card_diophantineSols`,
  `aSeq_eq_one_add_sum_divisorsCongOne`: Diophantine and congruence-divisor formulas for `a_n`.
* `prime_of_mersenne_prime`, `no_divisorsCongOne_three_iff`, `gersonides_two_sub_three_pow`,
  `F_rowSum_ge_three`: proof of Conjecture 1 (`F_n ≥ 3` for all `n > 7`).

## Source correspondence

* Section 4:
  * `\label{diop}`, `\label{equa}`: `divisorsCongOne`, `diophantineSols`,
    `aSeq_eq_one_add_card_diophantineSols`, `aSeq_eq_one_add_sum_divisorsCongOne`.
  * `\label{Thmconj1}`, `\label{conj1}`: `F_rowSum_ge_three`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Number of divisors `d > 1` of `N` congruent to `1` modulo `m` (`d % m = 1 % m`). -/
def divisorsCongOne (m N : ℕ) : Finset ℕ :=
  N.divisors.filter (fun d ↦ 1 < d ∧ d % m = 1 % m)

theorem divisorsCongOne_def (m N : ℕ) :
    divisorsCongOne m N = N.divisors.filter (fun d ↦ 1 < d ∧ d % m = 1 % m) := rfl

@[simp] theorem mem_divisorsCongOne_iff {m N d : ℕ} :
    d ∈ divisorsCongOne m N ↔ d ∣ N ∧ N ≠ 0 ∧ 1 < d ∧ d % m = 1 % m := by
  simp only [divisorsCongOne_def, Finset.mem_filter, Nat.mem_divisors]
  tauto

/-- Finset of solutions `(x, y, z) ∈ ℕ³` with `x ≥ 0`, `y, z ≥ 1`, and
`n = 2 * x * y * z + y * z + x + y`. -/
def diophantineSols (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    (fun t ↦ n = 2 * t.1 * t.2.1 * t.2.2 + t.2.1 * t.2.2 + t.1 + t.2.1)

theorem diophantineSols_def (n : ℕ) :
    diophantineSols n = ((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun t ↦ n = 2 * t.1 * t.2.1 * t.2.2 + t.2.1 * t.2.2 + t.1 + t.2.1) := rfl

theorem mem_diophantineSols_iff {n x y z : ℕ} :
    (x, y, z) ∈ diophantineSols n ↔
      1 ≤ y ∧ 1 ≤ z ∧ n = 2 * x * y * z + y * z + x + y := by
  rw [diophantineSols_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, Finset.mem_Icc]
  dsimp
  constructor
  · rintro ⟨⟨_, ⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq⟩; exact ⟨hy1, hz1, heq⟩
  · rintro ⟨hy1, hz1, heq⟩
    have hyz : z ≤ y * z := by simpa using Nat.mul_le_mul_right z hy1
    exact ⟨⟨by omega, ⟨hy1, by omega⟩, ⟨hz1, by omega⟩⟩, heq⟩

/-- Diophantine characterization of `a_n` (Theorem `\label{diop}`, part 1):
`a_n = 1 + (diophantineSols n).card` for every `n ≥ 1`. -/
theorem aSeq_eq_one_add_card_diophantineSols {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = 1 + (diophantineSols n).card := by
  let S₀ := (sdivFilter n).filter (fun u ↦ u ≠ 0)
  have h0_mem : 0 ∈ sdivFilter n := by
    rw [mem_sdivFilter_iff]; exact ⟨hn, 0, dvd_zero 0, by simp⟩
  have hcard_sdiv : (sdivFilter n).card = 1 + S₀.card := by
    have : sdivFilter n = insert 0 S₀ := by
      ext u; simp only [S₀, Finset.mem_insert, Finset.mem_filter]
      by_cases hu : u = 0 <;> simp [hu, h0_mem]
    rw [this, Finset.card_insert_of_notMem (by simp [S₀]), add_comm]
  have hbij : (diophantineSols n).image (fun t ↦ t.2.1 * t.2.2) = S₀ := by
    ext u; rw [Finset.mem_image]; constructor
    · rintro ⟨⟨j', h, k⟩, ht, rfl⟩
      rw [mem_diophantineSols_iff] at ht
      rcases ht with ⟨hh1, hk1, heq⟩
      dsimp
      have hhk : k ≤ h * k := by simpa using Nat.mul_le_mul_right k hh1
      rw [Finset.mem_filter, mem_sdivFilter_iff]
      refine ⟨⟨by omega, h, dvd_mul_right h k, ?_⟩, by omega⟩
      have h1 : 2 * n + 1 = 2 * h + (2 * j' + 1) * (2 * (h * k) + 1) := by
        calc 2 * n + 1 = 2 * (2 * j' * h * k + h * k + j' + h) + 1 := by rw [heq]
          _ = 2 * h + (2 * j' + 1) * (2 * (h * k) + 1) := by ring
      have hlin : 2 * n - 2 * h + 1 = (2 * j' + 1) * (2 * (h * k) + 1) := by omega
      rw [hlin]; exact dvd_mul_left _ _
    · intro hu
      rw [Finset.mem_filter, mem_sdivFilter_iff] at hu
      rcases hu with ⟨⟨hu_lt, h, ⟨k, rfl⟩, hdvd⟩, hu_ne⟩
      have hh1 : 1 ≤ h := by
        by_contra h0; have : h = 0 := by omega
        subst this; simp at hu_ne
      have hk1 : 1 ≤ k := by
        by_contra k0; have : k = 0 := by omega
        subst this; simp at hu_ne
      have hhk : h ≤ h * k := by simpa using Nat.mul_le_mul_left h hk1
      obtain ⟨j, hj⟩ := hdvd
      have hj_odd : Odd j := by
        rw [Nat.odd_iff]; by_contra hne
        have hj_even : j % 2 = 0 := by omega
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hj_even
        ring_nf at hj; omega
      obtain ⟨j', rfl⟩ := hj_odd
      have h1 : 2 * n + 1 = 2 * (2 * j' * h * k + h * k + j' + h) + 1 := by
        calc 2 * n + 1 = (2 * n - 2 * h + 1) + 2 * h := by omega
          _ = (2 * (h * k) + 1) * (2 * j' + 1) + 2 * h := by rw [hj]
          _ = 2 * (2 * j' * h * k + h * k + j' + h) + 1 := by ring
      have hlin : n = 2 * j' * h * k + h * k + j' + h := by omega
      refine ⟨(j', h, k), mem_diophantineSols_iff.mpr ⟨hh1, hk1, hlin⟩, rfl⟩
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ t.2.1 * t.2.2) (diophantineSols n : Set _) := by
    rintro ⟨j₁, h₁, k₁⟩ ht₁ ⟨j₂, h₂, k₂⟩ ht₂ heq
    rw [Finset.mem_coe, mem_diophantineSols_iff] at ht₁ ht₂
    dsimp at heq
    have hh1 : h₁ = h₂ := by
      have hsub1 : n - h₁ * k₁ = (2 * (h₁ * k₁) + 1) * j₁ + h₁ := by
        have : n = (2 * (h₁ * k₁) + 1) * j₁ + h₁ + h₁ * k₁ := by
          calc n = 2 * j₁ * h₁ * k₁ + h₁ * k₁ + j₁ + h₁ := ht₁.2.2
            _ = (2 * (h₁ * k₁) + 1) * j₁ + h₁ + h₁ * k₁ := by ring
        omega
      have hsub2 : n - h₂ * k₂ = (2 * (h₂ * k₂) + 1) * j₂ + h₂ := by
        have : n = (2 * (h₂ * k₂) + 1) * j₂ + h₂ + h₂ * k₂ := by
          calc n = 2 * j₂ * h₂ * k₂ + h₂ * k₂ + j₂ + h₂ := ht₂.2.2
            _ = (2 * (h₂ * k₂) + 1) * j₂ + h₂ + h₂ * k₂ := by ring
        omega
      rw [heq] at hsub1
      have hlt1 : h₁ < 2 * (h₂ * k₂) + 1 := by
        have : h₁ ≤ h₁ * k₁ := by simpa using Nat.mul_le_mul_left h₁ ht₁.2.1
        omega
      have hlt2 : h₂ < 2 * (h₂ * k₂) + 1 := by
        have : h₂ ≤ h₂ * k₂ := by simpa using Nat.mul_le_mul_left h₂ ht₂.2.1
        omega
      have hmod1 : (n - h₂ * k₂) % (2 * (h₂ * k₂) + 1) = h₁ := by
        rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
      have hmod2 : (n - h₂ * k₂) % (2 * (h₂ * k₂) + 1) = h₂ := by
        rw [hsub2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      omega
    subst hh1
    have hk1 : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ht₁.1 heq
    subst hk1
    have hj1 : j₁ = j₂ := by
      have h1 := ht₁.2.2; have h2 := ht₂.2.2
      have : (2 * (h₁ * k₁) + 1) * j₁ = (2 * (h₁ * k₁) + 1) * j₂ := by
        calc (2 * (h₁ * k₁) + 1) * j₁ = (2 * j₁ * h₁ * k₁ + h₁ * k₁ + j₁ + h₁) - h₁ * k₁ - h₁ := by
              ring_nf; omega
          _ = n - h₁ * k₁ - h₁ := by rw [← h1]
          _ = (2 * j₂ * h₁ * k₁ + h₁ * k₁ + j₂ + h₁) - h₁ * k₁ - h₁ := by rw [h2]
          _ = (2 * (h₁ * k₁) + 1) * j₂ := by ring_nf; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hj1; rfl
  rw [aSeq_eq_card_sdivFilter, hcard_sdiv, ← hbij, Finset.card_image_of_injOn hinj]

/-- Congruence-divisor sum formula for `a_n` (Theorem `\label{diop}`, part 2):
`a_n = 1 + ∑ j ∈ Finset.range n, (divisorsCongOne (2 * j + 1) (n - j)).card` for every `n ≥ 1`. -/
theorem aSeq_eq_one_add_sum_divisorsCongOne {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = 1 + ∑ j ∈ Finset.range n, (divisorsCongOne (2 * j + 1) (n - j)).card := by
  rw [aSeq_eq_one_add_card_diophantineSols hn]; congr 1
  have hfiber : (diophantineSols n).card =
      ∑ j ∈ Finset.range n, ((diophantineSols n).filter (fun t ↦ t.1 = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨j, h, k⟩
      rw [Finset.mem_biUnion]
      constructor
      · intro ht
        have ht' := mem_diophantineSols_iff.mp ht
        exact ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
      · rintro ⟨j', _, ht'⟩
        exact (Finset.mem_filter.mp ht').1
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂; exact hne (ht₁.2.symm.trans ht₂.2)
  rw [hfiber]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  let F_j := (diophantineSols n).filter (fun t ↦ t.1 = j)
  have himg : F_j.image (fun t ↦ (2 * j + 1) * t.2.2 + 1) =
      divisorsCongOne (2 * j + 1) (n - j) := by
    ext d; rw [Finset.mem_image, mem_divisorsCongOne_iff]; constructor
    · rintro ⟨⟨j', h, k⟩, ht, rfl⟩
      rw [Finset.mem_filter, mem_diophantineSols_iff] at ht
      rcases ht with ⟨⟨hh1, hk1, heq⟩, rfl⟩
      dsimp
      have hlin : n - j' = ((2 * j' + 1) * k + 1) * h := by
        have : n = ((2 * j' + 1) * k + 1) * h + j' := by
          calc n = 2 * j' * h * k + h * k + j' + h := heq
            _ = ((2 * j' + 1) * k + 1) * h + j' := by ring
        omega
      have hk_pos : 1 ≤ (2 * j' + 1) * k := Nat.mul_pos (by omega) hk1
      have hsub_pos : 1 ≤ ((2 * j' + 1) * k + 1) * h := Nat.mul_pos (by omega) hh1
      refine ⟨⟨h, hlin⟩, by rw [hlin]; omega, by omega, ?_⟩
      rw [Nat.mul_add_mod]
    · rintro ⟨⟨h, hh⟩, _, hd1, hdmod⟩
      have hmodEq : d ≡ 1 [MOD (2 * j + 1)] := hdmod
      have hd_sub : (d - 1) % (2 * j + 1) = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp ((Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mp hmodEq.symm)
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd_sub
      have hk1 : 1 ≤ k := by rcases k with _ | k <;> omega
      have hh1 : 1 ≤ h := by
        rcases h with _ | h
        · simp at hh; omega
        · omega
      have hd_eq : d = (2 * j + 1) * k + 1 := by omega
      rw [hd_eq] at hh
      have hlin : n = 2 * j * h * k + h * k + j + h := by
        calc n = (n - j) + j := by omega
          _ = ((2 * j + 1) * k + 1) * h + j := by rw [hh]
          _ = 2 * j * h * k + h * k + j + h := by ring
      refine ⟨(j, h, k), Finset.mem_filter.mpr
        ⟨mem_diophantineSols_iff.mpr ⟨hh1, hk1, hlin⟩, rfl⟩, hd_eq.symm⟩
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ (2 * j + 1) * t.2.2 + 1) (F_j : Set _) := by
    rintro ⟨j₁, h₁, k₁⟩ ht₁ ⟨j₂, h₂, k₂⟩ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, mem_diophantineSols_iff] at ht₁ ht₂
    dsimp at ht₁ ht₂ heq
    rcases ht₁ with ⟨⟨hh1, _, heq1⟩, hj1⟩
    rcases ht₂ with ⟨⟨_, _, heq2⟩, hj2⟩
    rw [hj1] at heq1; rw [hj2] at heq2
    have hk : k₁ = k₂ := by
      have hmul : (2 * j + 1) * k₁ = (2 * j + 1) * k₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    subst hk
    have hh : h₁ = h₂ := by
      have hprod : h₁ * ((2 * j + 1) * k₁ + 1) = h₂ * ((2 * j + 1) * k₁ + 1) := by
        have e1 : h₁ * ((2 * j + 1) * k₁ + 1) = n - j := by
          have : n = h₁ * ((2 * j + 1) * k₁ + 1) + j := by
            calc n = 2 * j * h₁ * k₁ + h₁ * k₁ + j + h₁ := heq1
              _ = h₁ * ((2 * j + 1) * k₁ + 1) + j := by ring
          omega
        have e2 : h₂ * ((2 * j + 1) * k₁ + 1) = n - j := by
          have : n = h₂ * ((2 * j + 1) * k₁ + 1) + j := by
            calc n = 2 * j * h₂ * k₁ + h₂ * k₁ + j + h₂ := heq2
              _ = h₂ * ((2 * j + 1) * k₁ + 1) + j := by ring
          omega
        exact e1.trans e2.symm
      exact Nat.eq_of_mul_eq_mul_right (by omega) hprod
    subst hh; subst hj1; subst hj2; rfl
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- If `2 ^ q - 1` is prime, then `q` is prime. -/
theorem prime_of_mersenne_prime {q : ℕ} (hp : Nat.Prime (2 ^ q - 1)) : Nat.Prime q := by
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · omega
  rw [Nat.prime_def_lt]; refine ⟨hq2, fun d hd_lt hd_dvd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp at hd_dvd; omega
  · obtain ⟨k, rfl⟩ := hd_dvd
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hd_lt
      · simp at hd_lt
      · omega
    have hpow : 2 ^ d - 1 ∣ 2 ^ (d * k) - 1 := by
      rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ d) k
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have h1 : 2 < 2 ^ d := by
        have h2d : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
        have hne2 : 2 ^ d ≠ 2 := fun h ↦ hd1
          (Nat.pow_right_injective (by omega : 2 ≤ 2) (h.trans (pow_one 2).symm))
        omega
      have hlt2 : 2 ^ d < 2 ^ (d * k) := by
        have hdk : d < d * k := by
          have : d * 1 < d * k := Nat.mul_lt_mul_of_pos_left hk2 hd_pos
          simpa using this
        exact Nat.pow_lt_pow_right (by omega) hdk
      rcases hp.eq_one_or_self_of_dvd (2 ^ d - 1) hpow with h | h
      · omega
      · omega

/-- A positive integer `m` has no divisors `d > 1` with `d ≡ 1 [MOD 3]` if and only if
`m = 3 ^ r` or `m = 3 ^ r * p₁` for some `r ≥ 0` and prime `p₁ ≡ 2 [MOD 3]`. -/
theorem no_divisorsCongOne_three_iff {m : ℕ} (hm : 0 < m) :
    (divisorsCongOne 3 m).card = 0 ↔
      ∃ r : ℕ, m = 3 ^ r ∨ ∃ p₁ : ℕ, Nat.Prime p₁ ∧ p₁ % 3 = 2 ∧ m = 3 ^ r * p₁ := by
  have hp3 : Nat.Prime 3 := by decide
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hnone
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h3 : 3 ∣ m
      · obtain ⟨m', rfl⟩ := h3
        obtain ⟨r, hr | ⟨p₁, hp₁, hmod, heq⟩⟩ := ih m' (by omega) (by omega) (fun d hd ↦ by
          apply hnone d; rw [mem_divisorsCongOne_iff] at hd ⊢
          exact ⟨dvd_mul_of_dvd_right hd.1 3, by omega, hd.2.2.1, hd.2.2.2⟩)
        · exact ⟨r + 1, Or.inl (by rw [hr, pow_succ', mul_comm])⟩
        · exact ⟨r + 1, Or.inr ⟨p₁, hp₁, hmod, by rw [heq, pow_succ']; ring⟩⟩
      · rcases Nat.eq_or_lt_of_le hm with rfl | hm1
        · exact ⟨0, Or.inl rfl⟩
        · obtain ⟨p₁, hp₁, hp₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          have hp₁_ne3 : p₁ ≠ 3 := fun h ↦ h3 (h ▸ hp₁_dvd)
          have hp₁_mod : p₁ % 3 = 2 := by
            have hne1 : p₁ % 3 ≠ 1 := fun h1 ↦ hnone p₁
              (mem_divisorsCongOne_iff.mpr ⟨hp₁_dvd, by omega, hp₁.one_lt, h1⟩)
            have hne0 : p₁ % 3 ≠ 0 := fun h0 ↦ hp₁_ne3
              ((hp₁.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
            omega
          obtain ⟨k, hk_eq⟩ := hp₁_dvd
          have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk_eq ▸ hm)
          rcases Nat.eq_or_lt_of_le hk_pos with rfl | hk1
          · exact ⟨0, Or.inr ⟨p₁, hp₁, hp₁_mod, by simpa using hk_eq⟩⟩
          · obtain ⟨p₂, hp₂, hp₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
            have hp₂_ne3 : p₂ ≠ 3 := fun h ↦ h3 (hk_eq ▸ dvd_mul_of_dvd_right (h ▸ hp₂_dvd) p₁)
            have hp₂_mod : p₂ % 3 = 2 := by
              have hne1 : p₂ % 3 ≠ 1 := fun h1 ↦ hnone p₂ (mem_divisorsCongOne_iff.mpr
                ⟨hk_eq ▸ dvd_mul_of_dvd_right hp₂_dvd p₁, by omega, hp₂.one_lt, h1⟩)
              have hne0 : p₂ % 3 ≠ 0 := fun h0 ↦ hp₂_ne3
                ((hp₂.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
              omega
            exfalso
            apply hnone (p₁ * p₂)
            rw [mem_divisorsCongOne_iff]
            refine ⟨hk_eq ▸ mul_dvd_mul_left p₁ hp₂_dvd, by omega, ?_, ?_⟩
            · have := hp₁.one_lt; have := hp₂.one_lt; nlinarith
            · rw [Nat.mul_mod, hp₁_mod, hp₂_mod]
  · rintro ⟨r, rfl | ⟨p₁, hp₁, hmod, rfl⟩⟩ d hd
    · rw [mem_divisorsCongOne_iff] at hd
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp3).mp hd.1
      rcases k with _ | k
      · simp at hd
      · rw [pow_succ', Nat.mul_mod_right] at hd; omega
    · rw [mem_divisorsCongOne_iff] at hd
      have hp₁_ne3 : p₁ ≠ 3 := fun h ↦ by rw [h] at hmod; omega
      by_cases hp₁d : p₁ ∣ d
      · obtain ⟨d', rfl⟩ := hp₁d
        have hd'_dvd : d' ∣ 3 ^ r :=
          Nat.dvd_of_mul_dvd_mul_left hp₁.pos (mul_comm (3 ^ r) p₁ ▸ hd.1)
        obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp3).mp hd'_dvd
        rcases a with _ | a
        · simp [hmod] at hd
        · rw [pow_succ', ← mul_assoc, mul_comm (p₁ * 3) (3 ^ a), ← mul_assoc,
            Nat.mul_mod_left] at hd; omega
      · have hcop : Nat.Coprime d p₁ := (hp₁.coprime_iff_not_dvd.mpr hp₁d).symm
        obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp3).mp (hcop.dvd_of_dvd_mul_right hd.1)
        rcases a with _ | a
        · simp at hd
        · rw [pow_succ', Nat.mul_mod_right] at hd; omega

/-- Gersonides' theorem (1343): the only solution to `2 ^ (q - 1) - 3 ^ r = 1` in integers
`q ≥ 1, r ≥ 1` is `q = 3, r = 1`. -/
theorem gersonides_two_sub_three_pow {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (heq : 2 ^ (q - 1) - 3 ^ r = 1) : q = 3 ∧ r = 1 := by
  have hpow : 2 ^ (q - 1) = 3 ^ r + 1 := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]; by_contra hne
    obtain ⟨s, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : r % 2 = 0)
    have hq3 : 3 ≤ q := by
      rcases q with _ | _ | _ | q <;> simp at hpow <;> omega
    have h4 : 4 ∣ 2 ^ (q - 1) := by
      rw [show q - 1 = (q - 3) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
    have h3m : ∀ k : ℕ, 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
      intro k; induction k with
      | zero => left; rfl
      | succ k ih =>
        rcases ih with h | h
        · rw [pow_succ, Nat.mul_mod, h]; decide
        · rw [pow_succ, Nat.mul_mod, h]; decide
    have h3s : (3 ^ s) ^ 2 % 4 = 1 := by
      rcases h3m s with h | h
      · rw [sq, Nat.mul_mod, h]
      · rw [sq, Nat.mul_mod, h]
    rw [pow_mul] at hpow
    have hmod4 : (3 ^ 2) ^ s + 1 = 2 ^ (q - 1) := hpow.symm
    have h3s' : (3 ^ 2) ^ s % 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; exact h3s
    obtain ⟨t, ht⟩ := h4
    omega
  obtain ⟨s, rfl⟩ := hr_odd
  have h3_mod8 : 3 ^ (2 * s + 1) % 8 = 3 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rcases q with _ | _ | _ | _ | q
  · simp at hpow
  · simp at hpow
  · simp at hpow
  · refine ⟨rfl, ?_⟩
    have h3s : 3 ^ (2 * s + 1) = 3 := by simp at hpow; omega
    rcases s with _ | s
    · rfl
    · have : 3 ^ 2 ≤ 3 ^ (2 * (s + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · exfalso
    have h8 : 8 ∣ 2 ^ (q + 4 - 1) := by
      have hq41 : q + 4 - 1 = q + 3 := by omega
      rw [hq41, pow_add]; exact dvd_mul_left 8 _
    obtain ⟨t, ht⟩ := h8
    rw [ht] at hpow
    have hmod : (8 * t) % 8 = (3 ^ (2 * s + 1) + 1) % 8 := congrArg (· % 8) hpow
    omega

/-- Proof of Cori's Conjecture 1 (`\label{Thmconj1}`): `F_n ≥ 3` for all `n > 7`. -/
theorem F_rowSum_ge_three {n : ℕ} (hn : 7 < n) : 3 ≤ F_rowSum n := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  by_contra hlt
  have ha_le : aSeq n ≤ 2 := (aSeq_le_F_rowSum n).trans (by omega)
  have htau_n : n.divisors.card ≤ 2 := (tau_le_aSeq (by omega)).trans ha_le
  have htau_2n : (2 * n - 1).divisors.card ≤ 2 :=
    (tau_two_mul_sub_one_le_aSeq (by omega)).trans ha_le
  have hprime_n : Nat.Prime n := by
    rw [Nat.prime_def_lt]; refine ⟨by omega, fun d hd_lt hd_dvd ↦ ?_⟩
    by_contra hd_ne1
    have hsub : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hxd | hxn
      · subst hx1; exact Nat.one_mem_divisors.mpr (by omega)
      · subst hxd; exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
      · subst hxn; exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hcard3 : ({1, d, n} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have := Finset.card_le_card hsub; omega
  have hprime_2n : Nat.Prime (2 * n - 1) := by
    rw [Nat.prime_def_lt]; refine ⟨by omega, fun d hd_lt hd_dvd ↦ ?_⟩
    by_contra hd_ne1
    have hsub : ({1, d, 2 * n - 1} : Finset ℕ) ⊆ (2 * n - 1).divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hxd | hxn
      · subst hx1; exact Nat.one_mem_divisors.mpr (by omega)
      · subst hxd; exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
      · subst hxn; exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hcard3 : ({1, d, 2 * n - 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have := Finset.card_le_card hsub; omega
  have hnot_even : ¬ (2 ∣ n) := fun h2 ↦ by
    have := (hprime_n.dvd_iff_eq (by decide)).mp h2; omega
  have hnot_three : ¬ (3 ∣ n + 1) := fun h3 ↦ by
    have h3_2n : 3 ∣ 2 * n - 1 := by
      have : 2 * n - 1 = 2 * (n + 1) - 3 := by omega
      rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right h3 2) (dvd_refl 3)
    have := (hprime_2n.dvd_iff_eq (by decide)).mp h3_2n; omega
  have hsum := aSeq_ge_sum_tau_sub (by omega : 1 ≤ n)
  simp only [hnot_even, hnot_three, ite_false] at hsum
  have htau_n_eq : n.divisors.card = 2 := by
    rw [hprime_n.divisors, Finset.card_pair hprime_n.ne_one.symm]
  have htau_2n_eq : (2 * n - 1).divisors.card = 2 := by
    rw [hprime_2n.divisors, Finset.card_pair hprime_2n.ne_one.symm]
  have htauOdd_le1 : tauOdd (n + 1) ≤ 1 := by omega
  have hno_odd : ∀ d, d ∣ n + 1 → Odd d → d = 1 := by
    intro d hd_dvd hd_odd
    by_contra hd_ne1
    have hsub : ({1, d} : Finset ℕ) ⊆ oddDivisors (n + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hxd
      · subst hx1; exact mem_oddDivisors_iff.mpr ⟨one_dvd _, odd_one, by omega⟩
      · subst hxd; exact mem_oddDivisors_iff.mpr ⟨hd_dvd, hd_odd, by omega⟩
    have hcard2 : ({1, d} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [Ne.symm hd_ne1]
    have := Finset.card_le_card hsub; rw [tauOdd_def] at htauOdd_le1; omega
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, n + 1 = 2 ^ q := by
    refine ⟨(n + 1).factorization 2, ?_⟩
    have hodd_part : Odd ((n + 1) / 2 ^ ((n + 1).factorization 2)) :=
      Nat.odd_iff.mpr (by
        by_contra hne
        have h2 : 2 ∣ (n + 1) / 2 ^ ((n + 1).factorization 2) := Nat.dvd_of_mod_eq_zero (by omega)
        exact Nat.not_dvd_ordCompl hp2 (by omega : n + 1 ≠ 0) h2)
    have hdiv_part : (n + 1) / 2 ^ ((n + 1).factorization 2) ∣ n + 1 :=
      Nat.div_dvd_of_dvd (Nat.ordProj_dvd (n + 1) 2)
    have h1 := hno_odd _ hdiv_part hodd_part
    have hdiv_eq := (Nat.div_eq_iff_eq_mul_left (Nat.two_pow_pos _)
      (Nat.ordProj_dvd (n + 1) 2)).mp h1
    exact hdiv_eq.trans (one_mul _)
  have hq4 : 4 ≤ q := by
    rcases q with _ | _ | _ | _ | q
    · norm_num at hq_eq; omega
    · norm_num at hq_eq; omega
    · norm_num at hq_eq; omega
    · norm_num at hq_eq; omega
    · omega
  have hdiop := aSeq_eq_one_add_sum_divisorsCongOne (by omega : 1 ≤ n)
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have hsum_ge : (divisorsCongOne 1 n).card + (divisorsCongOne 3 (n - 1)).card ≤
      ∑ j ∈ Finset.range n, (divisorsCongOne (2 * j + 1) (n - j)).card := by
    have h2 := Finset.sum_le_sum_of_subset (f := fun j ↦ (divisorsCongOne (2 * j + 1) (n - j)).card)
      h01
    rw [Finset.sum_pair (by decide)] at h2
    exact h2
  have hD1 : 1 ≤ (divisorsCongOne 1 n).card := by
    refine Finset.card_pos.mpr ⟨n, mem_divisorsCongOne_iff.mpr ⟨dvd_refl n, by omega, by omega, ?_⟩⟩
    exact Nat.mod_one n
  have hD3 : (divisorsCongOne 3 (n - 1)).card = 0 := by omega
  have h2q_split : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have h2dvd_sub : 2 ∣ n - 1 := by
    have : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
    exact ⟨2 ^ (q - 1) - 1, by omega⟩
  obtain ⟨r, hr | ⟨p₁, hp₁, hmod, heq⟩⟩ :=
    (no_divisorsCongOne_three_iff (by omega : 0 < n - 1)).mp hD3
  · rw [hr] at h2dvd_sub
    have := (hp3.dvd_iff_eq (by decide)).mp (hp2.dvd_of_dvd_pow h2dvd_sub)
    omega
  · rw [heq] at h2dvd_sub
    have hp₁_eq2 : p₁ = 2 := by
      rcases hp2.dvd_mul.mp h2dvd_sub with h3r | hp₁d
      · have := (hp3.dvd_iff_eq (by decide)).mp (hp2.dvd_of_dvd_pow h3r)
        omega
      · exact (hp₁.dvd_iff_eq (by decide)).mp hp₁d
    subst hp₁_eq2
    have hpow_eq : 2 * (2 ^ (q - 1) - 1) = 3 ^ r * 2 := by
      have : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hr1 : 1 ≤ r := by
      rcases r with _ | r
      · simp at hpow_eq; omega
      · omega
    have ⟨hq3, _⟩ := gersonides_two_sub_three_pow (by omega : 1 ≤ q) hr1 (by omega)
    omega

end Papers.arxiv_2102_02739
