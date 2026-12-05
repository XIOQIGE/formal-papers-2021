module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06084.SymmetricPElements

import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Cycle Types, Element Replacement, and Binomial Expansion of $h_n$

This module formalizes Section 3 (`\section{The Artin-Hasse Coefficients}`, lines 269–349) of
Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients*,
`arXiv:2106.06084v1`, proved under standard Lean axioms.

For a prime $p$, we characterize the $p$-element cycle-type sets $I_n$ (`pCycleTypesIn p n`) and
$I^k$ (`pCycleTypesOfMul p k`), evaluate them at $p = 3$, $n = 10$ (Example 3.2), develop the
element-replacement map $r_n : S_{n-1} \times \{0, \dots, n-2\} \to S_n$ (`replaceElem`), and
prove the cycle-type recursion $(n - |t|)\, C_t^n = n\, C_t^{n-1}$ (Lemma 3.4), the closed form
$C_t^n = \binom{n}{|t|} C_t^{|t|}$ (Corollary 3.5), and the binomial expansion
$h_n = \sum_{k=0}^{\lfloor n/p \rfloor} \binom{n}{k p} C_k$ (Lemma 3.6).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06084

open scoped Finset

/-! ### Cycle-type sets $I_n$ and $I^k$ -/

/-- Membership in `pCycleTypesIn p n` means realizing `t` as the cycle type of a `p`-element in
`Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem mem_pCycleTypesIn_iff {p n : ℕ} {t : Multiset ℕ} :
    t ∈ pCycleTypesIn p n ↔ ∃ σ : Equiv.Perm (Fin n), IsPElement p σ ∧ σ.cycleType = t := by
  simp [pCycleTypesIn_def]

/-- The empty cycle type `0` (representing the identity permutation) always lies in
`pCycleTypesIn p n`. -/
theorem zero_mem_pCycleTypesIn (p n : ℕ) : (0 : Multiset ℕ) ∈ pCycleTypesIn p n :=
  mem_pCycleTypesIn_iff.mpr ⟨1, isPElement_one p, Equiv.Perm.cycleType_one⟩

private lemma lcm_pow_self (p a b : ℕ) : Nat.lcm (p ^ a) (p ^ b) = p ^ max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact Nat.lcm_eq_right (Nat.pow_dvd_pow p hab)
  · rw [max_eq_left hba]; exact Nat.lcm_eq_left (Nat.pow_dvd_pow p hba)

private lemma exists_lcm_eq_pow_of_forall_mem {p : ℕ} {t : Multiset ℕ}
    (ht : ∀ m ∈ t, ∃ e : ℕ, m = p ^ e) : ∃ k : ℕ, t.lcm = p ^ k := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons m s ih =>
    obtain ⟨e, rfl⟩ := ht m (Multiset.mem_cons_self m s)
    obtain ⟨k, hk⟩ := ih (fun x hx ↦ ht x (Multiset.mem_cons_of_mem hx))
    exact ⟨max e k, by rw [Multiset.lcm_cons, hk, lcm_eq_nat_lcm, lcm_pow_self]⟩

/-- Explicit characterization of `pCycleTypesIn p n` for prime `p`: a multiset `t` is the cycle
type of a `p`-element in $S_n$ if and only if `t.sum ≤ n` and every member of `t` is of the form
`p ^ e` with `e ≥ 1`. -/
theorem mem_pCycleTypesIn_iff_prime_pow {p : ℕ} (hp : p.Prime) {n : ℕ} {t : Multiset ℕ} :
    t ∈ pCycleTypesIn p n ↔ t.sum ≤ n ∧ ∀ m ∈ t, ∃ e ≥ 1, m = p ^ e := by
  rw [mem_pCycleTypesIn_iff]
  refine ⟨fun ⟨σ, hσp, hct⟩ ↦ ?_, fun ⟨hsum, hmem⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (isPElement_def p σ).mp hσp
    refine ⟨by rw [← hct]; simpa using σ.sum_cycleType_le, fun m hm ↦ ?_⟩
    rw [← hct] at hm
    have h2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
    obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Equiv.Perm.dvd_of_mem_cycleType hm)
    rcases e with _ | e
    · simp at h2
    · exact ⟨e + 1, by omega, rfl⟩
  · have h2 : ∀ m ∈ t, 2 ≤ m := fun m hm ↦ by
      obtain ⟨e, he, rfl⟩ := hmem m hm
      exact le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos he)
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨by simpa using hsum, h2⟩
    obtain ⟨k, hk⟩ := exists_lcm_eq_pow_of_forall_mem (p := p) (t := t)
      (fun m hm ↦ let ⟨e, _, he⟩ := hmem m hm; ⟨e, he⟩)
    exact ⟨σ, (isPElement_def p σ).mpr ⟨k, by rw [← Equiv.Perm.lcm_cycleType, hσ, hk]⟩, hσ⟩

/-- Membership in `pCycleTypesOfMul p k`. -/
@[simp, grind =]
theorem mem_pCycleTypesOfMul_iff {p k : ℕ} {t : Multiset ℕ} :
    t ∈ pCycleTypesOfMul p k ↔ t ∈ pCycleTypesIn p (p * k) ∧ t.sum = p * k := by
  simp [pCycleTypesOfMul_def]

/-- Explicit characterization of `pCycleTypesOfMul p k` for prime `p`. -/
theorem mem_pCycleTypesOfMul_iff_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} {t : Multiset ℕ} :
    t ∈ pCycleTypesOfMul p k ↔ t.sum = p * k ∧ ∀ m ∈ t, ∃ e ≥ 1, m = p ^ e := by
  rw [mem_pCycleTypesOfMul_iff, mem_pCycleTypesIn_iff_prime_pow hp]
  exact ⟨fun ⟨⟨_, h⟩, hs⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨⟨hs.le, h⟩, hs⟩⟩

/-- At `k = 0`, `pCycleTypesOfMul p 0` consists solely of the empty cycle type `0`. -/
@[simp]
theorem pCycleTypesOfMul_zero (p : ℕ) : pCycleTypesOfMul p 0 = {0} := by
  ext t
  simp only [mem_pCycleTypesOfMul_iff, mul_zero, Finset.mem_singleton]
  refine ⟨fun ⟨ht, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨zero_mem_pCycleTypesIn p 0, rfl⟩⟩
  obtain ⟨σ, _, rfl⟩ := mem_pCycleTypesIn_iff.mp ht
  rw [Subsingleton.elim σ 1, Equiv.Perm.cycleType_one]

/-! ### Concrete evaluation at $p = 3$ and $n = 10$ -/

/-- Concrete evaluation at `p = 3` and `n = 10`: the cycle types of $3$-elements in $S_{10}$ are
`0`, `{3}`, `{3, 3}`, `{3, 3, 3}`, and `{9}`. -/
theorem pCycleTypesIn_three_ten :
    pCycleTypesIn 3 10 = {0, {3}, {3, 3}, {3, 3, 3}, {9}} := by
  ext t
  rw [mem_pCycleTypesIn_iff_prime_pow Nat.prime_three]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsum, hpow⟩
    have hmem39 : ∀ m ∈ t, m = 3 ∨ m = 9 := by
      intro m hm
      obtain ⟨e, he, rfl⟩ := hpow m hm
      have hm_le : 3 ^ e ≤ 10 := le_trans (Multiset.le_sum_of_mem hm) hsum
      rcases e with _ | _ | _ | e
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h27 : 27 ≤ 3 ^ (e + 3) :=
          le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
        linarith
    clear hpow
    induction t using Multiset.induction_on with
    | empty => exact Or.inl rfl
    | cons a s ih =>
      rw [Multiset.sum_cons] at hsum
      have ha := hmem39 a (Multiset.mem_cons_self a s)
      have hs := ih (by omega) (fun m hm ↦ hmem39 m (Multiset.mem_cons_of_mem hm))
      rcases ha with rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, fun m hm ↦ ⟨1, le_rfl, by simpa using hm⟩⟩
    · exact ⟨by simp, fun m hm ↦ by
        rcases (by simpa using hm : m = 3 ∨ m = 3) with rfl | rfl <;> exact ⟨1, le_rfl, rfl⟩⟩
    · exact ⟨by simp, fun m hm ↦ by
        rcases (by simpa using hm : m = 3 ∨ m = 3 ∨ m = 3) with rfl | rfl | rfl <;>
          exact ⟨1, le_rfl, rfl⟩⟩
    · exact ⟨by simp, fun m hm ↦ ⟨2, by omega, by simpa using hm⟩⟩

/-- Concrete evaluation of the non-identity $3$-element cycle types in $S_{10}$. -/
theorem pCycleTypesIn_three_ten_erase_zero :
    (pCycleTypesIn 3 10).erase 0 = {{3}, {3, 3}, {3, 3, 3}, {9}} := by
  rw [pCycleTypesIn_three_ten]; decide

private lemma mem_pCycleTypesOfMul_three_iff {k : ℕ} (hk : 3 * k ≤ 10) {t : Multiset ℕ} :
    t ∈ pCycleTypesOfMul 3 k ↔ t ∈ pCycleTypesIn 3 10 ∧ t.sum = 3 * k := by
  rw [mem_pCycleTypesOfMul_iff_prime_pow Nat.prime_three,
    mem_pCycleTypesIn_iff_prime_pow Nat.prime_three]
  exact ⟨fun ⟨hs, hp⟩ ↦ ⟨⟨by omega, hp⟩, hs⟩, fun ⟨⟨_, hp⟩, hs⟩ ↦ ⟨hs, hp⟩⟩

/-- Concrete evaluation of $I^1$ at $p = 3$: `pCycleTypesOfMul 3 1 = {{3}}`. -/
theorem pCycleTypesOfMul_three_one : pCycleTypesOfMul 3 1 = {{3}} := by
  ext t
  rw [mem_pCycleTypesOfMul_three_iff (by omega), pCycleTypesIn_three_ten]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by subst h; simp⟩
  rintro ⟨rfl | rfl | rfl | rfl | rfl, hsum⟩ <;> simp at hsum ⊢

/-- Concrete evaluation of $I^2$ at $p = 3$: `pCycleTypesOfMul 3 2 = {{3, 3}}`. -/
theorem pCycleTypesOfMul_three_two : pCycleTypesOfMul 3 2 = {{3, 3}} := by
  ext t
  rw [mem_pCycleTypesOfMul_three_iff (by omega), pCycleTypesIn_three_ten]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by subst h; simp⟩
  rintro ⟨rfl | rfl | rfl | rfl | rfl, hsum⟩ <;> simp at hsum ⊢

/-- Concrete evaluation of $I^3$ at $p = 3$: `pCycleTypesOfMul 3 3 = {{3, 3, 3}, {9}}`. -/
theorem pCycleTypesOfMul_three_three : pCycleTypesOfMul 3 3 = {{3, 3, 3}, {9}} := by
  ext t
  rw [mem_pCycleTypesOfMul_three_iff (by omega), pCycleTypesIn_three_ten]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rintro ⟨rfl | rfl | rfl | rfl | rfl, hsum⟩ <;> simp at hsum ⊢

/-! ### Cycle-type counts $C_t^n$ and partition of $h_n$ -/

/-- Only the identity permutation has cycle type `0`, so `cycleTypeCount p n 0 = 1`. -/
@[simp]
theorem cycleTypeCount_zero_right (p n : ℕ) : cycleTypeCount p n 0 = 1 := by
  rw [cycleTypeCount_def]
  have hset : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ IsPElement p σ ∧ σ.cycleType = 0)) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.cycleType_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isPElement_one p, h⟩⟩
  rw [hset, Finset.card_singleton]

/-- If `n < t.sum`, no permutation in $S_n$ can have cycle type `t`, so `cycleTypeCount p n t = 0`.
-/
theorem cycleTypeCount_eq_zero_of_lt_sum (p n : ℕ) {t : Multiset ℕ} (h : n < t.sum) :
    cycleTypeCount p n t = 0 := by
  rw [cycleTypeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro σ _ ⟨_, rfl⟩
  have hle := σ.sum_cycleType_le
  rw [Fintype.card_fin] at hle; omega

/-- Partition of `pElementCount p n` across all cycle types in `pCycleTypesIn p n`. -/
theorem pElementCount_eq_sum_cycleTypeCount (p n : ℕ) :
    pElementCount p n = ∑ t ∈ pCycleTypesIn p n, cycleTypeCount p n t := by
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsPElement p)
  have hmaps : ∀ σ ∈ S, σ.cycleType ∈ pCycleTypesIn p n := fun σ hσ ↦ by
    rw [pCycleTypesIn_def]; exact Finset.mem_image_of_mem _ hσ
  rw [pElementCount_def]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [cycleTypeCount_def, Finset.filter_filter]

/-- Expansion $h_n = 1 + \sum_{t \in I_n,\, t \neq 0} C_t^n$ separating the identity permutation
from nontrivial cycle types. -/
theorem pElementCount_eq_one_add_sum_cycleTypeCount (p n : ℕ) :
    pElementCount p n = 1 + ∑ t ∈ (pCycleTypesIn p n).erase 0, cycleTypeCount p n t := by
  rw [pElementCount_eq_sum_cycleTypeCount,
    ← Finset.add_sum_erase _ _ (zero_mem_pCycleTypesIn p n), cycleTypeCount_zero_right]

/-! ### Element replacement $r_n$ -/

/-- Canonical equivalence between `Fin (n - 1)` and the initial segment `{x : Fin n // x.1 < n - 1}`
inside `Fin n`. -/
def finSubOneEquiv (n : ℕ) : Fin (n - 1) ≃ {x : Fin n // x.1 < n - 1} where
  toFun i := ⟨⟨i.1, by have := i.2; omega⟩, i.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `finSubOneEquiv`. -/
@[simp]
theorem finSubOneEquiv_apply (n : ℕ) (i : Fin (n - 1)) :
    (finSubOneEquiv n i : Fin n) = ⟨i.1, by have := i.2; omega⟩ := by
  rw [finSubOneEquiv]; rfl

/-- Inverse evaluation of `finSubOneEquiv`. -/
@[simp]
theorem finSubOneEquiv_symm_apply (n : ℕ) (x : {x : Fin n // x.1 < n - 1}) :
    (finSubOneEquiv n).symm x = ⟨x.1.1, x.2⟩ := by
  rw [finSubOneEquiv]; rfl

/-- The element-replacement map $r_n : S_{n-1} \times \{0, \dots, n-2\} \to S_n$, lifting
$\sigma \in \mathrm{Perm}(\mathrm{Fin}(n - 1))$ to $\mathrm{Perm}(\mathrm{Fin}\;n)$ by fixing
$n - 1$ and conjugating by the transposition swapping $j$ with $n - 1$. -/
def replaceElem {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    Equiv.Perm (Fin n) :=
  let s : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨j.1, by have := j.2; omega⟩ ⟨n - 1, by have := j.2; omega⟩
  s * σ.extendDomain (finSubOneEquiv n) * s⁻¹

/-- Unfolding lemma for `replaceElem`. -/
theorem replaceElem_def {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    replaceElem σ j =
      (Equiv.swap ⟨j.1, by have := j.2; omega⟩ ⟨n - 1, by have := j.2; omega⟩ :
        Equiv.Perm (Fin n)) *
        σ.extendDomain (finSubOneEquiv n) *
        (Equiv.swap ⟨j.1, by have := j.2; omega⟩ ⟨n - 1, by have := j.2; omega⟩)⁻¹ := by
  rw [replaceElem]

/-- `replaceElem σ j` always fixes `j`. -/
@[simp]
theorem replaceElem_apply_self {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    replaceElem σ j ⟨j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := by
  simp only [replaceElem, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [Equiv.Perm.extendDomain_apply_not_subtype (p := fun x : Fin n ↦ x.1 < n - 1) σ
    (finSubOneEquiv n) (b := ⟨n - 1, by have := j.2; omega⟩) (by simp)]
  exact Equiv.swap_apply_right _ _

/-- When `σ j ≠ j`, `replaceElem σ j` sends `n - 1` to `σ j` (embedded in `Fin n`). -/
theorem replaceElem_apply_last {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1))
    (h : σ j ≠ j) :
    replaceElem σ j ⟨n - 1, by have := j.2; omega⟩ =
      (σ j).castSucc.cast (Nat.sub_add_cancel (by have := j.2; omega)) := by
  let j' : Fin n := ⟨j.1, by have := j.2; omega⟩
  let last' : Fin n := ⟨n - 1, by have := j.2; omega⟩
  let y : Fin n := ⟨(σ j).1, by have := (σ j).2; omega⟩
  have hy_ne_j : y ≠ j' := fun hyj ↦ h (Fin.ext (congrArg (Fin.val (n := n)) hyj))
  have hy_ne_last : y ≠ last' := fun hyl ↦ by
    have hval : (σ j).1 = n - 1 := congrArg Fin.val hyl
    have := (σ j).2
    omega
  change (Equiv.swap j' last' * σ.extendDomain (finSubOneEquiv n) *
    (Equiv.swap j' last')⁻¹) last' = y
  simp only [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [show j' = finSubOneEquiv n j from rfl, Equiv.Perm.extendDomain_apply_image]
  exact Equiv.swap_apply_of_ne_of_ne hy_ne_j hy_ne_last

/-- When `σ j = j`, `replaceElem σ j` coincides with extending `σ` by fixing `n - 1`. -/
theorem replaceElem_eq_extendDomain_of_apply_eq {n : ℕ} (σ : Equiv.Perm (Fin (n - 1)))
    (j : Fin (n - 1)) (h : σ j = j) :
    replaceElem σ j = σ.extendDomain (finSubOneEquiv n) := by
  let j' : Fin n := ⟨j.1, by have := j.2; omega⟩
  let last' : Fin n := ⟨n - 1, by have := j.2; omega⟩
  let π : Equiv.Perm (Fin n) := σ.extendDomain (finSubOneEquiv n)
  have hfix_j : π j' = j' := by
    rw [show j' = finSubOneEquiv n j from rfl, Equiv.Perm.extendDomain_apply_image, h]
  have hfix_last : π last' = last' :=
    Equiv.Perm.extendDomain_apply_not_subtype (p := fun x : Fin n ↦ x.1 < n - 1) σ
      (finSubOneEquiv n) (b := last') (by simp [last'])
  apply Equiv.Perm.ext; intro x
  by_cases hxj : x = j'
  · subst hxj; rw [hfix_j]; exact replaceElem_apply_self σ j
  · by_cases hxl : x = last'
    · subst hxl; rw [hfix_last]
      change (Equiv.swap j' last' * π * (Equiv.swap j' last')⁻¹) last' = last'
      simp only [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hfix_j,
        Equiv.swap_apply_left]
    · have hπxj : π x ≠ j' := fun h' ↦ hxj (π.injective (h'.trans hfix_j.symm))
      have hπxl : π x ≠ last' := fun h' ↦ hxl (π.injective (h'.trans hfix_last.symm))
      change (Equiv.swap j' last' * π * (Equiv.swap j' last')⁻¹) x = π x
      simp only [Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hxj hxl, Equiv.swap_apply_of_ne_of_ne hπxj hπxl]

/-- `replaceElem` preserves cycle type. -/
@[simp]
theorem cycleType_replaceElem {n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    (replaceElem σ j).cycleType = σ.cycleType := by
  rw [replaceElem, Equiv.Perm.cycleType_conj, Equiv.Perm.cycleType_extendDomain]

/-- `replaceElem` preserves `IsPElement`. -/
theorem isPElement_replaceElem_iff {p n : ℕ} (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    IsPElement p (replaceElem σ j) ↔ IsPElement p σ := by
  simp only [isPElement_def, ← Equiv.Perm.lcm_cycleType, cycleType_replaceElem]

/-! ### Cycle-type recursion and binomial expansion of $h_n$ -/

section CycleTypeRecursion

private lemma extendDomain_finSubOneEquiv_last {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) :
    σ.extendDomain (finSubOneEquiv n) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
  Equiv.Perm.extendDomain_apply_not_subtype (p := fun x : Fin n ↦ x.1 < n - 1) σ
    (finSubOneEquiv n) (b := ⟨n - 1, by omega⟩) (by simp)

private lemma exists_extendDomain_of_fix_last {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hfix : π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    ∃ σ : Equiv.Perm (Fin (n - 1)), σ.extendDomain (finSubOneEquiv n) = π := by
  set last' : Fin n := ⟨n - 1, by omega⟩
  have hlast_val : last'.1 = n - 1 := rfl
  have hmem : ∀ x : Fin n, (π x).1 < n - 1 ↔ x.1 < n - 1 := fun x ↦
    ⟨fun hlt ↦ by_contra fun hge ↦ by
      have hx : x = last' := Fin.ext (by have := x.2; rw [hlast_val]; omega)
      rw [hx, hfix, hlast_val] at hlt; exact lt_irrefl _ hlt,
     fun hlt ↦ by_contra fun hge ↦ by
      have hπx : π x = last' := Fin.ext (by have := (π x).2; rw [hlast_val]; omega)
      have hv : x.1 = n - 1 := by
        simpa [hlast_val] using congrArg Fin.val (π.injective (hπx.trans hfix.symm))
      omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := (finSubOneEquiv n).permCongr.symm (π.subtypePerm hmem)
  refine ⟨σ, Equiv.Perm.ext fun x ↦ ?_⟩
  by_cases hx : x.1 < n - 1
  · rw [show x = finSubOneEquiv n ⟨x.1, hx⟩ from rfl, Equiv.Perm.extendDomain_apply_image]
    simp [σ]
  · rw [Equiv.Perm.extendDomain_apply_not_subtype (p := fun y : Fin n ↦ y.1 < n - 1)
      σ (finSubOneEquiv n) hx]
    have hx_eq : x = last' := Fin.ext (by have := x.2; rw [hlast_val]; omega)
    rw [hx_eq, hfix]

private def replaceOrKeep {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) (k : Fin n) :
    Equiv.Perm (Fin n) :=
  let s : Equiv.Perm (Fin n) := Equiv.swap k ⟨n - 1, by omega⟩
  s * σ.extendDomain (finSubOneEquiv n) * s⁻¹

private lemma replaceOrKeep_apply_self {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    (k : Fin n) : replaceOrKeep hn σ k k = k := by
  simp only [replaceOrKeep, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    extendDomain_finSubOneEquiv_last hn, Equiv.swap_apply_right]

end CycleTypeRecursion

/-- Multiplicative form of the cycle-type recursion: for any `p, n : ℕ` and any cycle type `t` with
`t.sum < n`, $(n - |t|)\, C_t^n = n\, C_t^{n-1}$. -/
theorem cycleTypeCount_rec_mul {p n : ℕ} {t : Multiset ℕ} (hn : t.sum < n) :
    (n - t.sum) * cycleTypeCount p n t = n * cycleTypeCount p (n - 1) t := by
  have hn1 : 1 ≤ n := by omega
  let S_prev : Finset (Equiv.Perm (Fin (n - 1))) :=
    (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).filter
      (fun σ ↦ IsPElement p σ ∧ σ.cycleType = t)
  let S_curr : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π ↦ IsPElement p π ∧ π.cycleType = t)
  let lhsSet : Finset (Equiv.Perm (Fin n) × Fin n) :=
    (S_curr ×ˢ (Finset.univ : Finset (Fin n))).filter (fun pk ↦ pk.1 pk.2 = pk.2)
  let rhsSet : Finset (Equiv.Perm (Fin (n - 1)) × Fin n) :=
    S_prev ×ˢ (Finset.univ : Finset (Fin n))
  have hlhs_card : lhsSet.card = cycleTypeCount p n t * (n - t.sum) := by
    have hproj : ∀ pk ∈ lhsSet, pk.1 ∈ S_curr := fun pk hpk ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp hpk).1).1
    rw [Finset.card_eq_sum_card_fiberwise hproj]
    have hconst : ∀ π ∈ S_curr, (lhsSet.filter (fun pk ↦ pk.1 = π)).card = n - t.sum := by
      intro π hπ
      have hfib_bij : (lhsSet.filter (fun pk ↦ pk.1 = π)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun k ↦ π k = k)).card := by
        refine Finset.card_bij (fun pk _ ↦ pk.2) ?_ ?_ ?_
        · rintro ⟨π', k⟩ hmem
          simp only [lhsSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            true_and] at hmem ⊢
          rw [← hmem.2]; exact hmem.1.2
        · rintro ⟨π₁, k₁⟩ h₁ ⟨π₂, k₂⟩ h₂ hk
          simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) hk
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(π, k), by simp [lhsSet, hπ, hk], rfl⟩
      have hcompl : (Finset.univ : Finset (Fin n)).filter (fun k ↦ π k = k) = π.supportᶜ := by
        ext k; simp [Equiv.Perm.mem_support]
      simp only [S_curr, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rw [hfib_bij, hcompl, Finset.card_compl, Fintype.card_fin, ← π.sum_cycleType, hπ.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← cycleTypeCount_def]
  have hrhs_card : rhsSet.card = cycleTypeCount p (n - 1) t * n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← cycleTypeCount_def]
  have hcard_eq : rhsSet.card = lhsSet.card := by
    refine Finset.card_bij (fun pair _ ↦ (replaceOrKeep hn1 pair.1 pair.2, pair.2)) ?_ ?_ ?_
    · rintro ⟨σ, k⟩ hmem
      simp only [rhsSet, S_prev, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
        and_true, true_and] at hmem
      simp only [lhsSet, S_curr, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, true_and]
      refine ⟨⟨?_, ?_⟩, replaceOrKeep_apply_self hn1 σ k⟩
      · dsimp only [replaceOrKeep]
        exact IsPElement.conj ((isPElement_extendDomain_iff _).mpr hmem.1)
      · dsimp only [replaceOrKeep]
        rw [Equiv.Perm.cycleType_conj, Equiv.Perm.cycleType_extendDomain, hmem.2]
    · rintro ⟨σ₁, k₁⟩ _ ⟨σ₂, k₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hπ, rfl⟩
      dsimp only [replaceOrKeep] at hπ
      set s := Equiv.swap k₁ ⟨n - 1, by omega⟩
      have hlift : σ₁.extendDomain (finSubOneEquiv n) = σ₂.extendDomain (finSubOneEquiv n) := by
        simpa [mul_assoc] using congr_arg (fun g ↦ s⁻¹ * g * s) hπ
      exact Prod.ext (Equiv.Perm.extendDomainHom_injective (finSubOneEquiv n) hlift) rfl
    · rintro ⟨π, k⟩ hmem
      simp only [lhsSet, S_curr, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, true_and] at hmem
      rcases hmem with ⟨⟨hπ_p, hπ_ct⟩, hfix_k⟩
      set last' : Fin n := ⟨n - 1, by omega⟩
      set s : Equiv.Perm (Fin n) := Equiv.swap k last'
      have hconj_last : (s⁻¹ * π * s) last' = last' := by
        simp only [s, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hfix_k,
          Equiv.swap_apply_left]
      obtain ⟨σ, hσ⟩ := exists_extendDomain_of_fix_last hn1 hconj_last
      refine ⟨(σ, k), ?_, ?_⟩
      · simp only [rhsSet, S_prev, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
          and_true, true_and]
        have hs_inv : s⁻¹ * π * s = s⁻¹ * π * (s⁻¹)⁻¹ := by simp
        exact ⟨by
            rw [← isPElement_extendDomain_iff (finSubOneEquiv n), hσ, hs_inv]
            exact IsPElement.conj hπ_p,
          by
            rw [← Equiv.Perm.cycleType_extendDomain (finSubOneEquiv n), hσ, hs_inv,
              Equiv.Perm.cycleType_conj, hπ_ct]⟩
      · refine Prod.ext ?_ rfl
        change s * σ.extendDomain (finSubOneEquiv n) * s⁻¹ = π
        rw [hσ]; group
  linarith

/-- Rational division form of the cycle-type recursion: for `t.sum < n`,
$C_t^n = \frac{n}{n - |t|} C_t^{n-1}$. -/
theorem cycleTypeCount_rec {p n : ℕ} {t : Multiset ℕ} (hn : t.sum < n) :
    (cycleTypeCount p n t : ℚ) =
      ((n : ℚ) / ((n - t.sum : ℕ) : ℚ)) * (cycleTypeCount p (n - 1) t : ℚ) := by
  have hmul : (((n - t.sum : ℕ) : ℚ) * (cycleTypeCount p n t : ℚ)) =
      (n : ℚ) * (cycleTypeCount p (n - 1) t : ℚ) := by
    exact_mod_cast cycleTypeCount_rec_mul (p := p) hn
  have hne : ((n - t.sum : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < n - t.sum := by omega
    positivity
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, hmul]

/-- Closed-form binomial relation $C_t^n = \binom{n}{|t|} C_t^{|t|}$ for every `p, n : ℕ` and
every cycle type `t : Multiset ℕ`. -/
theorem cycleTypeCount_eq_choose_mul (p n : ℕ) (t : Multiset ℕ) :
    cycleTypeCount p n t = n.choose t.sum * cycleTypeCount p t.sum t := by
  by_cases hlt : n < t.sum
  · rw [cycleTypeCount_eq_zero_of_lt_sum p n hlt, Nat.choose_eq_zero_of_lt hlt, zero_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
    clear hlt
    induction d with
    | zero => rw [Nat.add_zero, Nat.choose_self, one_mul]
    | succ d ih =>
      have hrec := cycleTypeCount_rec_mul (p := p) (n := t.sum + (d + 1)) (t := t) (by omega)
      have hsub1 : t.sum + (d + 1) - t.sum = d + 1 := by omega
      have hsub2 : t.sum + (d + 1) - 1 = t.sum + d := by omega
      rw [hsub1, hsub2, ih] at hrec
      have hch : (d + 1) * (t.sum + (d + 1)).choose t.sum =
          (t.sum + (d + 1)) * (t.sum + d).choose t.sum := by
        have h1 : (t.sum + (d + 1)).choose t.sum = (t.sum + d + 1).choose (d + 1) := by
          simpa only [Nat.add_assoc] using (Nat.choose_symm_add (a := t.sum) (b := d + 1))
        have h2 : (t.sum + d).choose t.sum = (t.sum + d).choose d := Nat.choose_symm_add
        rw [h1, h2, mul_comm (d + 1), ← Nat.add_one_mul_choose_eq (t.sum + d) d, Nat.add_assoc]
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
      calc
        (d + 1) * cycleTypeCount p (t.sum + (d + 1)) t
          = ((t.sum + (d + 1)) * (t.sum + d).choose t.sum) * cycleTypeCount p t.sum t := by
            rw [hrec]; ring
        _ = (d + 1) * ((t.sum + (d + 1)).choose t.sum * cycleTypeCount p t.sum t) := by
            rw [← hch]; ring

/-- At `k = 0`, `derangedPElementCount p 0 = 1`. -/
@[simp]
theorem derangedPElementCount_zero (p : ℕ) : derangedPElementCount p 0 = 1 := by
  rw [derangedPElementCount_def, pCycleTypesOfMul_zero, Finset.sum_singleton, zero_mul,
    cycleTypeCount_zero_right]

/-- **Binomial expansion of $h_n$**: for every prime $p$ and $n \in \mathbb{N}$,
$$h_n = \sum_{k=0}^{\lfloor n/p \rfloor} \binom{n}{k p} C_k.$$ -/
theorem pElementCount_eq_sum_choose_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pElementCount p n =
      ∑ k ∈ Finset.range (n / p + 1), n.choose (k * p) * derangedPElementCount p k := by
  have hbiUnion : pCycleTypesIn p n =
      (Finset.range (n / p + 1)).biUnion (pCycleTypesOfMul p) := by
    ext t
    rw [mem_pCycleTypesIn_iff_prime_pow hp, Finset.mem_biUnion]
    constructor
    · rintro ⟨hsum, hpow⟩
      have hdvd : p ∣ t.sum := Multiset.dvd_sum fun m hm ↦ by
        obtain ⟨e, he, rfl⟩ := hpow m hm; exact dvd_pow_self p (by omega)
      obtain ⟨k, hk⟩ := hdvd
      have hkle : k ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkle),
        (mem_pCycleTypesOfMul_iff_prime_pow hp).mpr ⟨hk, hpow⟩⟩
    · rintro ⟨k, hk, hmem⟩
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp.pos] at hk
      rw [mem_pCycleTypesOfMul_iff_prime_pow hp] at hmem
      exact ⟨by linarith [hmem.1], hmem.2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n / p + 1))) (pCycleTypesOfMul p) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [mem_pCycleTypesOfMul_iff] at ht₁ ht₂
    exact hne (Nat.eq_of_mul_eq_mul_left hp.pos (ht₁.2.symm.trans ht₂.2))
  rw [pElementCount_eq_sum_cycleTypeCount, hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derangedPElementCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htsum : t.sum = k * p := by rw [mul_comm, (mem_pCycleTypesOfMul_iff.mp ht).2]
  rw [cycleTypeCount_eq_choose_mul p n t, htsum]

end Papers.arxiv_2106_06084

end
