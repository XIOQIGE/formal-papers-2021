module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.ToeplitzPermanent

/-!
# Specializations and Linear Recurrences for Restricted Permutation Counts

This module derives specialized closed forms, linear recurrences, and small-board non-vacuity and
sharpness witnesses for `restrictedPermCount W n` used in Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`).

## Main declarations

* `restrictedPermCount_neg_two_neg_one_zero`: `P_n^{\{-2, -1, 0\}} = 1` for all `n : ℕ`.
* `restrictedPermCount_neg_two_neg_one_one_recurrence`: Padovan recurrence for
  `W = {-2, -1, 1}`.
* `restrictedPermCount_neg_two_zero_one_recurrence`: Narayana's cows recurrence for
  `W = {-2, 0, 1}`.
* `restrictedPermCount_neg_two_neg_one_two_recurrence`: OEIS A080013 linear recurrence for
  `W = {-2, -1, 2}`.
* `restrictedPermCount_neg_two_neg_one_two_three`,
  `restrictedPermCount_neg_two_zero_one_three`: `Fin 3` non-vacuity and sharpness witnesses.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`):
* Section 3 (`m = 0` specialization `P_n^{\{-2, -1, 0\}} = 1`):
  `restrictedPermCount_neg_two_neg_one_zero`.
* Section 4 (OEIS A080013 recurrence for `P_n^{\{-2, -1, 2\}}`):
  `restrictedPermCount_neg_two_neg_one_two_recurrence`.
* Section 5 (Padovan and Narayana's cows recurrences):
  `restrictedPermCount_neg_two_neg_one_one_recurrence`,
  `restrictedPermCount_neg_two_zero_one_recurrence`.
* Non-vacuity and sharpness witnesses on `Fin 3`:
  `restrictedPermCount_neg_two_neg_one_two_three`,
  `restrictedPermCount_neg_two_zero_one_three`.

## Formalization Notes

* In Section 4 (`GenFibSqr_04.tex:688`), the displayed note
  `\mu^{(1,4)}_{n+1} = \mu^{(3,4)}_{n+7} = P_n^{\{-2,-1,2\}}` omits the factor of `2` on the
  right-hand side (`2 P_n^{\{-2,-1,2\}}`, holding for `n ≥ 1` on `\mu^{(1,4)}_{n+1}` and for all
  `n ≥ 0` on `\mu^{(3,4)}_{n+7}`), while the stated OEIS A080013 linear recurrence for
  `P_n^{\{-2,-1,2\}}` itself is exact (`restrictedPermCount_neg_two_neg_one_two_recurrence`).
-/

public section

namespace Papers.arxiv_2107_02589

open Finset
open Equiv

/-! ### Specializations: `{-2, -1, 0}`, Padovan, Narayana's cows, and OEIS A080013 -/

/-- For `W = {-2, -1, 0}`, every strongly restricted permutation satisfies `σ i ≤ i`, forcing
`σ = 1` and `restrictedPermCount {-2, -1, 0} n = 1` for all `n : ℕ`. -/
theorem restrictedPermCount_neg_two_neg_one_zero (n : ℕ) :
    restrictedPermCount ({-2, -1, 0} : Set ℤ) n = 1 := by
  rw [restrictedPermCount_ofNat]
  have hset : restrictedPerms ({-2, -1, 0} : Set ℤ) n = {1} := by
    ext σ
    simp only [mem_restrictedPerms, isRestrictedBy_iff, Finset.mem_singleton]
    refine ⟨fun hσ ↦ ?_, fun h i ↦ by subst h; simp⟩
    have hle : ∀ i : Fin n, (σ i : ℕ) ≤ (i : ℕ) := fun i ↦ by
      have hi := hσ i; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h1 | h2 | h3 <;> omega
    have hsum : (∑ i : Fin n, (σ i : ℕ)) = ∑ i : Fin n, (i : ℕ) :=
      Equiv.sum_comp σ fun i : Fin n ↦ (i : ℕ)
    have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (σ i : ℕ) = (i : ℕ) := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨i₀, hi₀, hne⟩
      have hlt : (∑ i : Fin n, (σ i : ℕ)) < ∑ i : Fin n, (i : ℕ) :=
        Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, hi₀, lt_of_le_of_ne (hle i₀) hne⟩
      omega
    ext i; exact heq i (Finset.mem_univ i)
  rw [hset, Finset.card_singleton]

/-- Padovan recurrence `P_n^{\{-2, -1, 1\}} = P_{n-2} + P_{n-3} + \delta_{n, 0}`. -/
theorem restrictedPermCount_neg_two_neg_one_one_recurrence (n : ℕ) :
    restrictedPermCount ({-2, -1, 1} : Set ℤ) n =
      restrictedPermCount ({-2, -1, 1} : Set ℤ) ((n : ℤ) - 2) +
        restrictedPermCount ({-2, -1, 1} : Set ℤ) ((n : ℤ) - 3) +
        if n = 0 then 1 else 0 := by
  have hneg : ({x : ℤ | -x ∈ ({-1, 1, 2} : Set ℤ)} : Set ℤ) = {-2, -1, 1} := by
    ext x; simp; omega
  have hsym : ∀ m : ℤ,
      restrictedPermCount ({-2, -1, 1} : Set ℤ) m =
        restrictedPermCount ({-1, 1, 2} : Set ℤ) m := fun m ↦ by
    rw [← hneg, restrictedPermCount_neg_eq]
  simp only [hsym]
  have hd : StrictMono (![1, 2] : Fin 2 → ℕ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hW : ({-1, 1, 2} : Set ℤ) =
      insert (-1 : ℤ) (Set.range fun j : Fin 2 ↦ ((![1, 2] : Fin 2 → ℕ) j : ℤ)) := by
    ext x; simp [Fin.exists_fin_two]; omega
  have hrec := restrictedPermCount_recurrence_neg_one_of_strictMono hd hW n
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
    Nat.cast_ofNat] at hrec
  rwa [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring,
    show (n : ℤ) - 2 - 1 = (n : ℤ) - 3 by ring] at hrec

/-- Narayana's cows recurrence `P_n^{\{-2, 0, 1\}} = P_{n-1} + P_{n-3} + \delta_{n, 0}`. -/
theorem restrictedPermCount_neg_two_zero_one_recurrence (n : ℕ) :
    restrictedPermCount ({-2, 0, 1} : Set ℤ) n =
      restrictedPermCount ({-2, 0, 1} : Set ℤ) ((n : ℤ) - 1) +
        restrictedPermCount ({-2, 0, 1} : Set ℤ) ((n : ℤ) - 3) +
        if n = 0 then 1 else 0 := by
  have hneg : ({x : ℤ | -x ∈ ({-1, 0, 2} : Set ℤ)} : Set ℤ) = {-2, 0, 1} := by
    ext x; simp; omega
  have hsym : ∀ m : ℤ,
      restrictedPermCount ({-2, 0, 1} : Set ℤ) m =
        restrictedPermCount ({-1, 0, 2} : Set ℤ) m := fun m ↦ by
    rw [← hneg, restrictedPermCount_neg_eq]
  simp only [hsym]
  have hd : StrictMono (![0, 2] : Fin 2 → ℕ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have hW : ({-1, 0, 2} : Set ℤ) =
      insert (-1 : ℤ) (Set.range fun j : Fin 2 ↦ ((![0, 2] : Fin 2 → ℕ) j : ℤ)) := by
    ext x; simp [Fin.exists_fin_two]; omega
  have hrec := restrictedPermCount_recurrence_neg_one_of_strictMono hd hW n
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, sub_zero,
    Nat.cast_ofNat] at hrec
  rwa [show (n : ℤ) - 2 - 1 = (n : ℤ) - 3 by ring] at hrec

private def tailRestrictPerm {n k : ℕ} (σ : Perm (Fin n))
    (hge : ∀ i : Fin n, k ≤ (i : ℕ) → k ≤ (σ i : ℕ))
    (hge_symm : ∀ y : Fin n, k ≤ (y : ℕ) → k ≤ (σ.symm y : ℕ)) : Perm (Fin (n - k)) where
  toFun u := ⟨(σ ⟨k + u, by omega⟩ : ℕ) - k, by
    have hu := u.isLt; have hlt := (σ ⟨k + u, by omega⟩).isLt
    have h1 := hge ⟨k + u, by omega⟩ (by simp); omega⟩
  invFun v := ⟨(σ.symm ⟨k + v, by omega⟩ : ℕ) - k, by
    have hv := v.isLt; have hlt := (σ.symm ⟨k + v, by omega⟩).isLt
    have h1 := hge_symm ⟨k + v, by omega⟩ (by simp); omega⟩
  left_inv u := by
    ext; have h1 := hge ⟨k + u, by omega⟩ (by simp)
    have heq : (⟨k + ((σ ⟨k + u, by omega⟩ : ℕ) - k), by
        have hlt := (σ ⟨k + u, by omega⟩).isLt; omega⟩ : Fin n) = σ ⟨k + u, by omega⟩ :=
      Fin.ext (by simp; omega)
    simp [heq]
  right_inv v := by
    ext; have h1 := hge_symm ⟨k + v, by omega⟩ (by simp)
    have heq : (⟨k + ((σ.symm ⟨k + v, by omega⟩ : ℕ) - k), by
        have hlt := (σ.symm ⟨k + v, by omega⟩).isLt; omega⟩ : Fin n) =
        σ.symm ⟨k + v, by omega⟩ := Fin.ext (by simp; omega)
    simp [heq]

private def tailExtendPerm {n k : ℕ} (hk : k ≤ n) (p : Perm (Fin k)) (τ : Perm (Fin (n - k))) :
    Perm (Fin n) where
  toFun i :=
    if hi : (i : ℕ) < k then ⟨(p ⟨i, hi⟩ : ℕ), by omega⟩
    else ⟨k + (τ ⟨(i : ℕ) - k, by omega⟩ : ℕ), by
      have hlt := (τ ⟨(i : ℕ) - k, by omega⟩).isLt; omega⟩
  invFun y :=
    if hy : (y : ℕ) < k then ⟨(p.symm ⟨y, hy⟩ : ℕ), by omega⟩
    else ⟨k + (τ.symm ⟨(y : ℕ) - k, by omega⟩ : ℕ), by
      have hlt := (τ.symm ⟨(y : ℕ) - k, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases hi : (i : ℕ) < k
    · have hp : (p ⟨i, hi⟩ : ℕ) < k := (p ⟨i, hi⟩).isLt
      simp only [hi, ↓reduceDIte, Fin.val_mk, hp]
      have heq : (⟨(p ⟨i, hi⟩ : ℕ), hp⟩ : Fin k) = p ⟨i, hi⟩ := rfl
      rw [heq, p.symm_apply_apply]
    · have hlt := (τ ⟨(i : ℕ) - k, by omega⟩).isLt
      have hτ : ¬ k + (τ ⟨(i : ℕ) - k, by omega⟩ : ℕ) < k := by omega
      simp only [hi, ↓reduceDIte, Fin.val_mk, hτ]
      have heq : (⟨k + (τ ⟨(i : ℕ) - k, by omega⟩ : ℕ) - k, by omega⟩ : Fin (n - k)) =
          τ ⟨(i : ℕ) - k, by omega⟩ := Fin.ext (by simp)
      rw [heq, τ.symm_apply_apply]; simp; omega
  right_inv y := by
    ext; dsimp only
    by_cases hy : (y : ℕ) < k
    · have hp : (p.symm ⟨y, hy⟩ : ℕ) < k := (p.symm ⟨y, hy⟩).isLt
      simp only [hy, ↓reduceDIte, Fin.val_mk, hp]
      have heq : (⟨(p.symm ⟨y, hy⟩ : ℕ), hp⟩ : Fin k) = p.symm ⟨y, hy⟩ := rfl
      rw [heq, p.apply_symm_apply]
    · have hlt := (τ.symm ⟨(y : ℕ) - k, by omega⟩).isLt
      have hτ : ¬ k + (τ.symm ⟨(y : ℕ) - k, by omega⟩ : ℕ) < k := by omega
      simp only [hy, ↓reduceDIte, Fin.val_mk, hτ]
      have heq : (⟨k + (τ.symm ⟨(y : ℕ) - k, by omega⟩ : ℕ) - k, by omega⟩ : Fin (n - k)) =
          τ.symm ⟨(y : ℕ) - k, by omega⟩ := Fin.ext (by simp)
      rw [heq, τ.apply_symm_apply]; simp; omega

private lemma tailRestrictPerm_card_eq {V : Set ℤ} {n k : ℕ} (hk : k ≤ n)
    (p : Perm (Fin k)) (hp : IsRestrictedBy V p) (P : Perm (Fin n) → Prop) [DecidablePred P]
    (hP_pref : ∀ {σ : Perm (Fin n)}, IsRestrictedBy V σ → P σ →
      ∀ j : Fin k, (σ ⟨j, by omega⟩ : ℕ) = (p j : ℕ))
    (hP_ext : ∀ τ : Perm (Fin (n - k)), IsRestrictedBy V τ → P (tailExtendPerm hk p τ)) :
    #((restrictedPerms V n).filter P) = #(restrictedPerms V (n - k)) := by
  classical
  have hge_of : ∀ σ ∈ (restrictedPerms V n).filter P,
      (∀ i : Fin n, k ≤ (i : ℕ) → k ≤ (σ i : ℕ)) ∧
        (∀ y : Fin n, k ≤ (y : ℕ) → k ≤ (σ.symm y : ℕ)) := by
    intro σ hσ; simp only [Finset.mem_filter, mem_restrictedPerms] at hσ
    have hpr := hP_pref hσ.1 hσ.2
    refine ⟨fun i hi ↦ ?_, fun y hy ↦ ?_⟩
    · by_contra hlt
      let q : Fin k := p.symm ⟨(σ i : ℕ), by omega⟩
      have hqp : (p q : ℕ) = (σ i : ℕ) := congrArg Fin.val (p.apply_symm_apply ⟨σ i, by omega⟩)
      have hv := congrArg Fin.val (σ.injective (Fin.ext (by
        have hq := hpr q; omega) : σ i = σ ⟨q, by omega⟩))
      simp at hv; omega
    · by_contra hlt
      have h1 : σ ⟨(σ.symm y : ℕ), by omega⟩ = y := by convert σ.apply_symm_apply y
      have hv := congrArg Fin.val h1
      have hq := hpr ⟨(σ.symm y : ℕ), by omega⟩
      have heq : (⟨(⟨(σ.symm y : ℕ), by omega⟩ : Fin k), by omega⟩ : Fin n) =
          ⟨(σ.symm y : ℕ), by omega⟩ := rfl
      rw [heq] at hq
      have hlt' := (p ⟨(σ.symm y : ℕ), by omega⟩).isLt; omega
  refine Finset.card_bij (fun σ hσ ↦ tailRestrictPerm σ (hge_of σ hσ).1 (hge_of σ hσ).2) ?_ ?_ ?_
  · intro σ hσ; simp only [Finset.mem_filter, mem_restrictedPerms] at hσ ⊢
    intro u; have hu := hσ.1 ⟨k + u, by omega⟩
    have h4 := (hge_of σ (Finset.mem_filter.mpr ⟨mem_restrictedPerms.mpr hσ.1, hσ.2⟩)).1
      ⟨k + u, by omega⟩ (by simp)
    rwa [show (tailRestrictPerm σ _ _ u : ℤ) - (u : ℤ) =
        (σ ⟨k + u, by omega⟩ : ℤ) - (⟨k + u, by omega⟩ : Fin n) by
      simp [tailRestrictPerm]; omega]
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hσ₁' := Finset.mem_filter.mp hσ₁; have hσ₂' := Finset.mem_filter.mp hσ₂
    have hp₁ := hP_pref (mem_restrictedPerms.mp hσ₁'.1) hσ₁'.2
    have hp₂ := hP_pref (mem_restrictedPerms.mp hσ₂'.1) hσ₂'.2
    ext i; by_cases hi : (i : ℕ) < k
    · have ha := hp₁ ⟨i, hi⟩; have hb := hp₂ ⟨i, hi⟩
      have hi1 : (⟨(⟨(i : ℕ), hi⟩ : Fin k), by omega⟩ : Fin n) = i := rfl
      rw [hi1] at ha hb; omega
    · have hu := congrArg Fin.val (DFunLike.congr_fun heq ⟨(i : ℕ) - k, by omega⟩)
      simp only [tailRestrictPerm, Equiv.coe_fn_mk, Fin.val_mk] at hu
      have hi' : (⟨k + ((i : ℕ) - k), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [hi'] at hu
      have h1 := (hge_of σ₁ hσ₁).1 i (by omega); have h2 := (hge_of σ₂ hσ₂).1 i (by omega); omega
  · intro τ hτ; rw [mem_restrictedPerms] at hτ
    refine ⟨tailExtendPerm hk p τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_restrictedPerms]
      refine ⟨fun i ↦ ?_, hP_ext τ hτ⟩
      dsimp only [tailExtendPerm, Equiv.coe_fn_mk]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceDIte]; have hpi := hp ⟨i, hi⟩
        rwa [show ((⟨(p ⟨i, hi⟩ : ℕ), by omega⟩ : Fin n) : ℤ) - (i : ℤ) =
            (p ⟨i, hi⟩ : ℤ) - (⟨i, hi⟩ : Fin k) by simp]
      · simp only [hi, ↓reduceDIte]; have hτi := hτ ⟨(i : ℕ) - k, by omega⟩
        rwa [show ((⟨k + (τ ⟨(i : ℕ) - k, by omega⟩ : ℕ), by
              have := (τ ⟨(i : ℕ) - k, by omega⟩).isLt; omega⟩ : Fin n) : ℤ) - (i : ℤ) =
            (τ ⟨(i : ℕ) - k, by omega⟩ : ℤ) - (⟨(i : ℕ) - k, by omega⟩ : Fin (n - k)) by
          simp; omega]
    · ext u; dsimp only [tailRestrictPerm, tailExtendPerm, Equiv.coe_fn_mk]
      have hnlt : ¬ k + (u : ℕ) < k := by omega
      simp only [hnlt, ↓reduceDIte]
      have hu' : (⟨k + (u : ℕ) - k, by omega⟩ : Fin (n - k)) = u := Fin.ext (by simp)
      rw [hu']; exact Nat.add_sub_cancel_left k _

private lemma neg_two_one_two_at_two {n : ℕ} (hn : 3 ≤ n) {σ : Perm (Fin n)}
    (hσ : IsRestrictedBy ({-2, 1, 2} : Set ℤ) σ) : (σ ⟨2, by omega⟩ : ℕ) = 0 := by
  set i : Fin n := σ.symm ⟨0, by omega⟩
  have hi := hσ i; have hσi : (σ i : ℕ) = 0 := by simp [i]
  have hσiZ : (σ i : ℤ) = 0 := by exact_mod_cast hσi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with h1 | h2 | h3
  · rw [show (⟨2, by omega⟩ : Fin n) = i from Fin.ext (by simp; omega), hσi]
  · omega
  · omega

private lemma neg_two_one_two_at_zero {n : ℕ} (hn : 1 ≤ n) {σ : Perm (Fin n)}
    (hσ : IsRestrictedBy ({-2, 1, 2} : Set ℤ) σ) :
    (σ ⟨0, by omega⟩ : ℕ) = 1 ∨ (σ ⟨0, by omega⟩ : ℕ) = 2 := by
  have h0 := hσ ⟨0, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
  rcases h0 with h1 | h2 | h3 <;> [omega; exact Or.inl (by omega); exact Or.inr (by omega)]

private lemma neg_two_one_two_zero_eq_two_card (n : ℕ) (hn : 4 ≤ n) :
    #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 2) =
      #(restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 4)) := by
  let p4 : Perm (Fin 4) :=
    { toFun := fun i ↦ ⟨if i.1 = 0 then 2 else if i.1 = 1 then 3 else if i.1 = 2 then 0 else 1,
        by split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨if i.1 = 0 then 2 else if i.1 = 1 then 3 else if i.1 = 2 then 0 else 1,
        by split_ifs <;> omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine tailRestrictPerm_card_eq hn p4 (fun i ↦ by fin_cases i <;> simp [p4])
    (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 2) ?_ (fun τ _ ↦ by simp [tailExtendPerm, p4])
  intro σ hσ h0 j
  have h2 := neg_two_one_two_at_two (by omega) hσ
  have h3 : (σ ⟨3, by omega⟩ : ℕ) = 1 := by
    set x : Fin n := σ.symm ⟨1, by omega⟩
    have hσx : (σ x : ℕ) = 1 := by simp [x]
    have hσxZ : (σ x : ℤ) = 1 := by exact_mod_cast hσx
    have hx0 : (x : ℕ) ≠ 0 := fun hx0' ↦ by
      have hv := congrArg Fin.val (congrArg σ (Fin.ext hx0' : x = ⟨0, by omega⟩))
      simp [hσx, h0] at hv
    have hx := hσ x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h
    · rw [show (⟨3, by omega⟩ : Fin n) = x from Fin.ext (by simp; omega), hσx]
    · omega
    · omega
  have h1 : (σ ⟨1, by omega⟩ : ℕ) = 3 := by
    have h1' := hσ ⟨1, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1'
    rcases h1' with h | h | h
    · omega
    · have hv := congrArg Fin.val (σ.injective (Fin.ext (by simp [h0]; omega) :
          σ ⟨1, by omega⟩ = σ ⟨0, by omega⟩)); simp at hv
    · omega
  fin_cases j <;> simp [p4, h0, h1, h2, h3]

private lemma neg_two_one_two_one_two_card (n : ℕ) (hn : 3 ≤ n) :
    #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
        fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 2) =
      #(restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 3)) := by
  let p3 : Perm (Fin 3) :=
    { toFun := fun i ↦ ⟨if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0, by split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨if i.1 = 0 then 2 else if i.1 = 1 then 0 else 1, by split_ifs <;> omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine tailRestrictPerm_card_eq hn p3 (fun i ↦ by fin_cases i <;> simp [p3])
    (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 2) ?_
    (fun τ _ ↦ by simp [tailExtendPerm, p3])
  intro σ hσ ⟨h0, h1⟩ j; have h2 := neg_two_one_two_at_two hn hσ
  fin_cases j <;> simp [p3, h0, h1, h2]

private lemma neg_two_one_two_one_three_card (n : ℕ) (hn : 5 ≤ n) :
    #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
        fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 3) =
      #((restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2)).filter
        fun τ ↦ (τ ⟨0, by omega⟩ : ℕ) = 1) := by
  have hge_of : ∀ σ ∈ (restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
      (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 3),
      (∀ i : Fin n, 3 ≤ (i : ℕ) → 2 ≤ (σ i : ℕ) ∧ (σ i : ℕ) ≠ 3) ∧
        (∀ y : Fin n, 2 ≤ (y : ℕ) → (y : ℕ) ≠ 3 → 3 ≤ (σ.symm y : ℕ)) := by
    intro σ hσ; simp only [Finset.mem_filter, mem_restrictedPerms] at hσ
    rcases hσ with ⟨hσ, h0, h1⟩; have h2 := neg_two_one_two_at_two (by omega) hσ
    refine ⟨fun i hi ↦ ?_, fun y hy hy3 ↦ ?_⟩
    · have ha : (σ i : ℕ) ≠ (σ ⟨2, by omega⟩ : ℕ) :=
        Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp; omega)))
      have hb : (σ i : ℕ) ≠ (σ ⟨0, by omega⟩ : ℕ) :=
        Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp; omega)))
      have hc : (σ i : ℕ) ≠ (σ ⟨1, by omega⟩ : ℕ) :=
        Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp; omega)))
      omega
    · by_contra hlt
      rcases (show (σ.symm y : ℕ) = 0 ∨ (σ.symm y : ℕ) = 1 ∨ (σ.symm y : ℕ) = 2 by omega) with
          hc | hc | hc
      · have hv := congrArg Fin.val (congrArg σ (Fin.ext hc : σ.symm y = ⟨0, by omega⟩))
        simp [h0] at hv; omega
      · have hv := congrArg Fin.val (congrArg σ (Fin.ext hc : σ.symm y = ⟨1, by omega⟩))
        simp [h1] at hv; omega
      · have hv := congrArg Fin.val (congrArg σ (Fin.ext hc : σ.symm y = ⟨2, by omega⟩))
        simp [h2] at hv; omega
  let toTau : ∀ σ ∈ (restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
      (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 3), Perm (Fin (n - 2)) :=
    fun σ hσ ↦
      { toFun := fun u ↦ if hu : (u : ℕ) = 0 then ⟨1, by omega⟩
          else ⟨(σ ⟨u + 2, by omega⟩ : ℕ) - 2, by
            have := (σ ⟨u + 2, by omega⟩).isLt
            have := ((hge_of σ hσ).1 ⟨u + 2, by omega⟩ (by simp; omega)).1; omega⟩
        invFun := fun v ↦ if hv : (v : ℕ) = 1 then ⟨0, by omega⟩
          else ⟨(σ.symm ⟨v + 2, by omega⟩ : ℕ) - 2, by
            have := (σ.symm ⟨v + 2, by omega⟩).isLt
            have := (hge_of σ hσ).2 ⟨v + 2, by omega⟩ (by simp) (by simp; omega); omega⟩
        left_inv := fun u ↦ by
          ext; dsimp only; by_cases hu : (u : ℕ) = 0
          · simp [hu]
          · have h3 := (hge_of σ hσ).1 ⟨u + 2, by omega⟩ (by simp; omega)
            have hne1 : (σ ⟨u + 2, by omega⟩ : ℕ) - 2 ≠ 1 := by omega
            simp only [hu, ↓reduceDIte, Fin.val_mk, hne1]
            have heq : (⟨(σ ⟨u + 2, by omega⟩ : ℕ) - 2 + 2, by
                have := (σ ⟨u + 2, by omega⟩).isLt; omega⟩ : Fin n) = σ ⟨u + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, σ.symm_apply_apply]; simp
        right_inv := fun v ↦ by
          ext; dsimp only; by_cases hv : (v : ℕ) = 1
          · simp [hv]
          · have h3 := (hge_of σ hσ).2 ⟨v + 2, by omega⟩ (by simp) (by simp; omega)
            have hne0 : (σ.symm ⟨v + 2, by omega⟩ : ℕ) - 2 ≠ 0 := by omega
            simp only [hv, ↓reduceDIte, Fin.val_mk, hne0]
            have heq : (⟨(σ.symm ⟨v + 2, by omega⟩ : ℕ) - 2 + 2, by
                have := (σ.symm ⟨v + 2, by omega⟩).isLt; omega⟩ : Fin n) =
                σ.symm ⟨v + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [heq, σ.apply_symm_apply]; simp }
  let ofTau : ∀ τ : Perm (Fin (n - 2)), (τ ⟨0, by omega⟩ : ℕ) = 1 → Perm (Fin n) :=
    fun τ hτ0 ↦
      { toFun := fun i ↦ if c0 : (i : ℕ) = 0 then ⟨1, by omega⟩
          else if c1 : (i : ℕ) = 1 then ⟨3, by omega⟩
          else if c2 : (i : ℕ) = 2 then ⟨0, by omega⟩
          else ⟨(τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 2, by
            have := (τ ⟨(i : ℕ) - 2, by omega⟩).isLt; omega⟩
        invFun := fun y ↦ if c0 : (y : ℕ) = 0 then ⟨2, by omega⟩
          else if c1 : (y : ℕ) = 1 then ⟨0, by omega⟩
          else if c3 : (y : ℕ) = 3 then ⟨1, by omega⟩
          else ⟨(τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) + 2, by
            have := (τ.symm ⟨(y : ℕ) - 2, by omega⟩).isLt; omega⟩
        left_inv := fun i ↦ by
          ext; dsimp only; by_cases c0 : (i : ℕ) = 0
          · simp [c0]
          · by_cases c1 : (i : ℕ) = 1
            · simp [c1]
            · by_cases c2 : (i : ℕ) = 2
              · simp [c2]
              · have hne1 : (τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) ≠ 1 := fun h ↦ by
                  have hv := congrArg Fin.val (τ.injective (Fin.ext (h.trans hτ0.symm) :
                    τ ⟨(i : ℕ) - 2, by omega⟩ = τ ⟨0, by omega⟩))
                  simp at hv; omega
                have hlt := (τ ⟨(i : ℕ) - 2, by omega⟩).isLt
                have hc : (τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 0 ∧
                    (τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 1 ∧
                    (τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 3 := by omega
                simp only [c0, ↓reduceDIte, c1, c2, Fin.val_mk, hc.1, hc.2.1, hc.2.2]
                have heq : (⟨(τ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 2 - 2, by omega⟩ : Fin (n - 2)) =
                    τ ⟨(i : ℕ) - 2, by omega⟩ := Fin.ext (by simp)
                rw [heq, τ.symm_apply_apply]; simp; omega
        right_inv := fun y ↦ by
          ext; dsimp only; by_cases c0 : (y : ℕ) = 0
          · simp [c0]
          · by_cases c1 : (y : ℕ) = 1
            · simp [c1]
            · by_cases c3 : (y : ℕ) = 3
              · simp [c3]
              · have hne0 : (τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) ≠ 0 := fun h ↦ by
                  have hv := congrArg Fin.val (congrArg τ (Fin.ext h :
                    τ.symm ⟨(y : ℕ) - 2, by omega⟩ = ⟨0, by omega⟩))
                  simp [hτ0] at hv; omega
                have hlt := (τ.symm ⟨(y : ℕ) - 2, by omega⟩).isLt
                have hc : (τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 0 ∧
                    (τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 1 ∧
                    (τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) + 2 ≠ 2 := by omega
                simp only [c0, ↓reduceDIte, c1, c3, Fin.val_mk, hc.1, hc.2.1, hc.2.2]
                have heq :
                    (⟨(τ.symm ⟨(y : ℕ) - 2, by omega⟩ : ℕ) + 2 - 2, by omega⟩ : Fin (n - 2)) =
                      τ.symm ⟨(y : ℕ) - 2, by omega⟩ := Fin.ext (by simp)
                rw [heq, τ.apply_symm_apply]; simp; omega }
  refine Finset.card_bij toTau ?_ ?_ ?_
  · intro σ hσ; have hσ' := Finset.mem_filter.mp hσ
    simp only [Finset.mem_filter, mem_restrictedPerms]; refine ⟨fun u ↦ ?_, by simp [toTau]⟩
    dsimp only [toTau, Equiv.coe_fn_mk]; by_cases hu : (u : ℕ) = 0
    · simp [hu]
    · simp only [hu, ↓reduceDIte, Fin.val_mk]
      have h2 := ((hge_of σ hσ).1 ⟨u + 2, by omega⟩ (by simp; omega)).1
      have hσu := (mem_restrictedPerms.mp hσ'.1) ⟨u + 2, by omega⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσu ⊢
      rcases hσu with h | h | h <;> [left; right; right] <;> [skip; left; right] <;> omega
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hσ₁' := Finset.mem_filter.mp hσ₁; have hσ₂' := Finset.mem_filter.mp hσ₂
    have h2₁ := neg_two_one_two_at_two (by omega) (mem_restrictedPerms.mp hσ₁'.1)
    have h2₂ := neg_two_one_two_at_two (by omega) (mem_restrictedPerms.mp hσ₂'.1)
    ext i; rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ 3 ≤ (i : ℕ) by omega) with
        hc | hc | hc | hc
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hc, hσ₁'.2.1, hσ₂'.2.1]
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hc, hσ₁'.2.2, hσ₂'.2.2]
    · rw [show i = ⟨2, by omega⟩ from Fin.ext hc, h2₁, h2₂]
    · have hu := congrArg Fin.val (DFunLike.congr_fun heq ⟨(i : ℕ) - 2, by omega⟩)
      have hne0 : (i : ℕ) - 2 ≠ 0 := by omega
      simp only [toTau, Equiv.coe_fn_mk, hne0, ↓reduceDIte, Fin.val_mk] at hu
      rw [show (⟨(i : ℕ) - 2 + 2, by omega⟩ : Fin n) = i from Fin.ext (by simp; omega)] at hu
      have h21 := ((hge_of σ₁ hσ₁).1 i hc).1; have h22 := ((hge_of σ₂ hσ₂).1 i hc).1; omega
  · intro τ hτ; simp only [Finset.mem_filter, mem_restrictedPerms] at hτ
    have hmem : ofTau τ hτ.2 ∈ (restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
        (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 3) := by
      simp only [Finset.mem_filter, mem_restrictedPerms]
      refine ⟨fun i ↦ ?_, by simp [ofTau], by simp [ofTau]⟩
      dsimp only [ofTau, Equiv.coe_fn_mk]
      by_cases c0 : (i : ℕ) = 0
      · simp [c0]
      · by_cases c1 : (i : ℕ) = 1
        · simp [c1]
        · by_cases c2 : (i : ℕ) = 2
          · simp [c2]
          · simp only [c0, ↓reduceDIte, c1, c2, Fin.val_mk]
            have hτi := hτ.1 ⟨(i : ℕ) - 2, by omega⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτi ⊢
            rcases hτi with h | h | h <;> [left; right; right] <;> [skip; left; right] <;> omega
    refine ⟨ofTau τ hτ.2, hmem, ?_⟩
    ext u; dsimp only [toTau, ofTau, Equiv.coe_fn_mk]
    by_cases hu : (u : ℕ) = 0
    · simp only [hu, ↓reduceDIte, Fin.val_mk]; rw [show u = ⟨0, by omega⟩ from Fin.ext hu, hτ.2]
    · have hc : (u : ℕ) + 2 ≠ 0 ∧ (u : ℕ) + 2 ≠ 1 ∧ (u : ℕ) + 2 ≠ 2 := by omega
      simp only [hu, ↓reduceDIte, Fin.val_mk, hc.1, hc.2.1, hc.2.2]
      rw [show (⟨(u : ℕ) + 2 - 2, by omega⟩ : Fin (n - 2)) = u from Fin.ext (by simp)]; omega

private lemma neg_two_one_two_small (n : ℕ) (hn : n ≤ 4) :
    restrictedPermCount ({-2, 1, 2} : Set ℤ) n =
      if n = 0 then 1 else if n = 1 then 0 else if n = 2 then 0 else 1 := by
  rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
  · rcases Nat.eq_zero_or_pos n with rfl | _
    · simp
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.reduceEqDiff, ↓reduceIte, restrictedPermCount_ofNat, Finset.card_eq_zero]
      ext σ; simp only [mem_restrictedPerms, isRestrictedBy_one_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, notMem_empty, iff_false]; omega
  · simp only [Nat.reduceEqDiff, ↓reduceIte, restrictedPermCount_ofNat, Finset.card_eq_zero]
    ext σ; simp only [mem_restrictedPerms, isRestrictedBy_iff, notMem_empty, iff_false]
    intro hσ; rcases neg_two_one_two_at_zero (by omega) hσ with h01 | h02
    · have h1ne : (σ ⟨1, by omega⟩ : ℕ) ≠ (σ ⟨0, by omega⟩ : ℕ) :=
        Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp)))
      have h1 := hσ ⟨1, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      omega
    · omega
  · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · have h3_eq : restrictedPerms ({-2, 1, 2} : Set ℤ) 3 =
          {⟨fun i ↦ ⟨if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0, by split_ifs <;> omega⟩,
            fun i ↦ ⟨if i.1 = 0 then 2 else if i.1 = 1 then 0 else 1, by split_ifs <;> omega⟩,
            fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩} := by
        ext σ; simp only [mem_restrictedPerms, isRestrictedBy_iff, Finset.mem_singleton]
        refine ⟨fun hσ ↦ ?_, fun heq i ↦ by subst heq; fin_cases i <;> simp⟩
        have h2 := neg_two_one_two_at_two (le_refl 3) hσ
        have ha : (σ ⟨1, by omega⟩ : ℕ) ≠ (σ ⟨2, by omega⟩ : ℕ) :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp)))
        have hb : (σ ⟨1, by omega⟩ : ℕ) ≠ (σ ⟨0, by omega⟩ : ℕ) :=
          Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne (by simp)))
        have h01 : (σ ⟨0, by omega⟩ : ℕ) = 1 := by
          rcases neg_two_one_two_at_zero (by omega) hσ with h | h
          · exact h
          · have h1 := hσ ⟨1, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            omega
        have h12 : (σ ⟨1, by omega⟩ : ℕ) = 2 := by omega
        ext i; fin_cases i
        · exact h01
        · exact h12
        · simpa using h2
      rw [restrictedPermCount_ofNat, h3_eq, Finset.card_singleton]; rfl
    · have h4_filt : restrictedPerms ({-2, 1, 2} : Set ℤ) 4 =
          (restrictedPerms ({-2, 1, 2} : Set ℤ) 4).filter fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 2 := by
        ext σ; simp only [Finset.mem_filter, mem_restrictedPerms]
        refine ⟨fun hσ ↦ ⟨hσ, ?_⟩, fun h ↦ h.1⟩
        rcases neg_two_one_two_at_zero (by omega) hσ with h01 | h02
        · have h3 := hσ ⟨3, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
          have h31 : (σ ⟨3, by omega⟩ : ℕ) = 1 := by omega
          have hv := congrArg Fin.val (σ.injective (Fin.ext (h31.trans h01.symm))); simp at hv
        · exact h02
      rw [restrictedPermCount_ofNat, h4_filt, neg_two_one_two_zero_eq_two_card 4 (le_refl 4)]; simp

/-- OEIS A080013 linear recurrence for `W = {-2, -1, 2}`: for all `n : ℕ`,
`(P_n^W : ℤ) = P_{n-2}^W + P_{n-3}^W + P_{n-4}^W - P_{n-6}^W + \delta_{n,0} - \delta_{n,2}`. -/
theorem restrictedPermCount_neg_two_neg_one_two_recurrence (n : ℕ) :
    (restrictedPermCount ({-2, -1, 2} : Set ℤ) n : ℤ) =
      (restrictedPermCount ({-2, -1, 2} : Set ℤ) ((n : ℤ) - 2) : ℤ) +
        (restrictedPermCount ({-2, -1, 2} : Set ℤ) ((n : ℤ) - 3) : ℤ) +
        (restrictedPermCount ({-2, -1, 2} : Set ℤ) ((n : ℤ) - 4) : ℤ) -
        (restrictedPermCount ({-2, -1, 2} : Set ℤ) ((n : ℤ) - 6) : ℤ) +
        (if n = 0 then 1 else 0) - (if n = 2 then 1 else 0) := by
  have hneg : ({x : ℤ | -x ∈ ({-2, 1, 2} : Set ℤ)} : Set ℤ) = {-2, -1, 2} := by
    ext x; simp; omega
  have hsym : ∀ m : ℤ,
      restrictedPermCount ({-2, -1, 2} : Set ℤ) m =
        restrictedPermCount ({-2, 1, 2} : Set ℤ) m := fun m ↦ by
    rw [← hneg, restrictedPermCount_neg_eq]
  simp only [hsym]
  by_cases hn : n ≤ 4
  · have h1 := neg_two_one_two_small 1 (by omega)
    have h2 := neg_two_one_two_small 2 (by omega)
    have h3 := neg_two_one_two_small 3 (by omega)
    have h4 := neg_two_one_two_small 4 (by omega)
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [show (if (1 : ℕ) = 0 then (1 : ℤ) else 0) = 0 by decide,
        show (if (1 : ℕ) = 2 then (1 : ℤ) else 0) = 0 by decide,
        show ((1 : ℕ) : ℤ) - 2 = -1 by decide, show ((1 : ℕ) : ℤ) - 3 = -2 by decide,
        show ((1 : ℕ) : ℤ) - 4 = -3 by decide, show ((1 : ℕ) : ℤ) - 6 = -5 by decide, h1]; simp
    · rw [show (if (2 : ℕ) = 0 then (1 : ℤ) else 0) = 0 by decide,
        show (if (2 : ℕ) = 2 then (1 : ℤ) else 0) = 1 by decide,
        show ((2 : ℕ) : ℤ) - 2 = 0 by decide, show ((2 : ℕ) : ℤ) - 3 = -1 by decide,
        show ((2 : ℕ) : ℤ) - 4 = -2 by decide, show ((2 : ℕ) : ℤ) - 6 = -4 by decide, h2]; simp
    · rw [show (if (3 : ℕ) = 0 then (1 : ℤ) else 0) = 0 by decide,
        show (if (3 : ℕ) = 2 then (1 : ℤ) else 0) = 0 by decide,
        show ((3 : ℕ) : ℤ) - 2 = ((1 : ℕ) : ℤ) by decide, show ((3 : ℕ) : ℤ) - 3 = 0 by decide,
        show ((3 : ℕ) : ℤ) - 4 = -1 by decide, show ((3 : ℕ) : ℤ) - 6 = -3 by decide, h3, h1]; simp
    · rw [show (if (4 : ℕ) = 0 then (1 : ℤ) else 0) = 0 by decide,
        show (if (4 : ℕ) = 2 then (1 : ℤ) else 0) = 0 by decide,
        show ((4 : ℕ) : ℤ) - 2 = ((2 : ℕ) : ℤ) by decide,
        show ((4 : ℕ) : ℤ) - 3 = ((1 : ℕ) : ℤ) by decide, show ((4 : ℕ) : ℤ) - 4 = 0 by decide,
        show ((4 : ℕ) : ℤ) - 6 = -2 by decide, h4, h2, h1]; simp
  · have hn5 : 5 ≤ n := by omega
    have hsplit0 : #(restrictedPerms ({-2, 1, 2} : Set ℤ) n) =
        #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1) +
          #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
            fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 2) := by
      rw [← Finset.card_filter_add_card_filter_not (s := restrictedPerms ({-2, 1, 2} : Set ℤ) n)
        (fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1)]
      congr 2; ext σ; simp only [Finset.mem_filter, mem_restrictedPerms]
      exact ⟨fun ⟨hσ, hne⟩ ↦ ⟨hσ, (neg_two_one_two_at_zero (by omega) hσ).resolve_left hne⟩,
        fun ⟨hσ, h2⟩ ↦ ⟨hσ, by omega⟩⟩
    have hsplit1 : #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
          fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1) =
        #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
          fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 2) +
          #((restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter
            fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1 ∧ (σ ⟨1, by omega⟩ : ℕ) = 3) := by
      have hsp := Finset.card_filter_add_card_filter_not
        (s := (restrictedPerms ({-2, 1, 2} : Set ℤ) n).filter fun σ ↦ (σ ⟨0, by omega⟩ : ℕ) = 1)
        (fun σ ↦ (σ ⟨1, by omega⟩ : ℕ) = 2)
      simp only [Finset.filter_filter] at hsp; rw [← hsp]
      congr 1; refine congrArg Finset.card (Finset.ext fun σ ↦ ?_)
      simp only [Finset.mem_filter, mem_restrictedPerms]
      refine ⟨fun ⟨hσ, h0, hne⟩ ↦ ⟨hσ, h0, ?_⟩, fun ⟨hσ, h0, h3⟩ ↦ ⟨hσ, h0, by omega⟩⟩
      have h2 := neg_two_one_two_at_two (by omega) hσ
      have h1ne0 : (σ ⟨1, by omega⟩ : ℕ) ≠ 0 := fun hc ↦ by
        have hv := congrArg Fin.val (σ.injective (Fin.ext (hc.trans h2.symm))); simp at hv
      have h1 := hσ ⟨1, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      omega
    have hm_split : #(restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2)) =
        #((restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2)).filter
          fun τ ↦ (τ ⟨0, by omega⟩ : ℕ) = 1) +
          restrictedPermCount ({-2, 1, 2} : Set ℤ) ((n : ℤ) - 6) := by
      rw [← Finset.card_filter_add_card_filter_not
        (s := restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2))
        (fun τ ↦ (τ ⟨0, by omega⟩ : ℕ) = 1)]
      congr 1
      have hfilt2 : (restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2)).filter
            (fun τ ↦ ¬ (τ ⟨0, by omega⟩ : ℕ) = 1) =
            (restrictedPerms ({-2, 1, 2} : Set ℤ) (n - 2)).filter
              (fun τ ↦ (τ ⟨0, by omega⟩ : ℕ) = 2) := by
        ext τ; simp only [Finset.mem_filter, mem_restrictedPerms]
        exact ⟨fun ⟨hτ, hne⟩ ↦ ⟨hτ, (neg_two_one_two_at_zero (by omega) hτ).resolve_left hne⟩,
          fun ⟨hτ, h2⟩ ↦ ⟨hτ, by omega⟩⟩
      rw [hfilt2]
      by_cases hn5eq : n = 5
      · subst hn5eq
        have hnone : ((restrictedPerms ({-2, 1, 2} : Set ℤ) 3).filter
            fun τ ↦ (τ ⟨0, by omega⟩ : ℕ) = 2) = ∅ := by
          ext τ; simp only [Finset.mem_filter, mem_restrictedPerms, notMem_empty, iff_false]
          rintro ⟨hτ, h0⟩; have h2 := neg_two_one_two_at_two (le_refl 3) hτ
          have ha : (τ ⟨1, by omega⟩ : ℕ) ≠ (τ ⟨2, by omega⟩ : ℕ) :=
            Fin.val_ne_of_ne (τ.injective.ne (Fin.ne_of_val_ne (by simp)))
          have hb : (τ ⟨1, by omega⟩ : ℕ) ≠ (τ ⟨0, by omega⟩ : ℕ) :=
            Fin.val_ne_of_ne (τ.injective.ne (Fin.ne_of_val_ne (by simp)))
          have h1 := hτ ⟨1, by omega⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          omega
        rw [hnone, Finset.card_empty, show ((5 : ℕ) : ℤ) - 6 = -1 by decide,
          restrictedPermCount_of_neg _ (by decide)]
      · have hn6 : 6 ≤ n := by omega
        rw [neg_two_one_two_zero_eq_two_card (n - 2) (by omega),
          show ((n : ℤ) - 6) = (((n - 6 : ℕ) : ℤ)) by omega,
          restrictedPermCount_ofNat, show n - 2 - 4 = n - 6 by omega]
    have h4 := neg_two_one_two_zero_eq_two_card n (by omega)
    have h3 := neg_two_one_two_one_two_card n (by omega)
    have h13 := neg_two_one_two_one_three_card n hn5
    rw [restrictedPermCount_ofNat, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega,
      show (n : ℤ) - 4 = ((n - 4 : ℕ) : ℤ) by omega]
    simp only [restrictedPermCount_ofNat, show n ≠ 0 by omega, ↓reduceIte,
      show n ≠ 2 by omega, add_zero, sub_zero]
    omega

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

/-- Non-vacuity and sharpness witness on `Fin 3` for `W = {-2, -1, 2}`:
`P_3^{\{-2, -1, 2\}} = 1`, witnessed by the 3-cycle `0 ↦ 2 ↦ 1 ↦ 0` (which is restricted by
`{-2, -1, 2}` while `1` is not), matching the Toeplitz permanent and fence-tiling count, and
dropping `2` collapses the count to `0`. -/
theorem restrictedPermCount_neg_two_neg_one_two_three :
    restrictedPermCount ({-2, -1, 2} : Set ℤ) 3 = 1 ∧
      (toeplitzIndicator ℕ ({-2, -1, 2} : Set ℤ) 3).permanent = 1 ∧
      #(wFenceTilings ({-2, -1, 2} : Set ℤ) 3) = 1 ∧
      (∃ σ : Perm (Fin 3), IsRestrictedBy ({-2, -1, 2} : Set ℤ) σ) ∧
      ¬ IsRestrictedBy ({-2, -1, 2} : Set ℤ) (1 : Perm (Fin 3)) ∧
      restrictedPermCount ({-2, -1} : Set ℤ) 3 = 0 := by
  have hneg : ({x : ℤ | -x ∈ ({-2, 1, 2} : Set ℤ)} : Set ℤ) = {-2, -1, 2} := by
    ext x; simp; omega
  have hcnt : restrictedPermCount ({-2, -1, 2} : Set ℤ) ((3 : ℕ) : ℤ) = 1 := by
    rw [← hneg, restrictedPermCount_neg_eq, neg_two_one_two_small 3 (by omega)]; decide
  have hperm : (toeplitzIndicator ℕ ({-2, -1, 2} : Set ℤ) 3).permanent = 1 := by
    rw [permanent_toeplitzIndicator_eq_restrictedPermCount, hcnt, Nat.cast_one]
  have hfence : #(wFenceTilings ({-2, -1, 2} : Set ℤ) 3) = 1 := by
    rw [card_wFenceTilings_eq_restrictedPermCount, hcnt]
  let σ : Perm (Fin 3) :=
    { toFun := fun i ↦ ⟨if i.1 = 0 then 2 else if i.1 = 1 then 0 else 1, by split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0, by split_ifs <;> omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hσ : IsRestrictedBy ({-2, -1, 2} : Set ℤ) σ := fun i ↦ by fin_cases i <;> simp [σ]
  have hnot1 : ¬ IsRestrictedBy ({-2, -1, 2} : Set ℤ) (1 : Perm (Fin 3)) := fun h ↦ by
    have h0 := h 0; simp at h0
  have hsharp : restrictedPermCount ({-2, -1} : Set ℤ) 3 = 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, restrictedPermCount_ofNat, Finset.card_eq_zero]
    ext τ; simp only [mem_restrictedPerms, isRestrictedBy_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, notMem_empty, iff_false]
    intro hτ; have h0 := hτ 0; omega
  exact ⟨hcnt, hperm, hfence, ⟨σ, hσ⟩, hnot1, hsharp⟩

/-- Non-vacuity and sharpness witness on `Fin 3` for `W = {-2, 0, 1}` (Narayana's cows `c_3 = 2`):
`P_3^{\{-2, 0, 1\}} = 2`, matching the Toeplitz permanent and fence-tiling count, while dropping `1`
reduces the count to `1`. -/
theorem restrictedPermCount_neg_two_zero_one_three :
    restrictedPermCount ({-2, 0, 1} : Set ℤ) 3 = 2 ∧
      (toeplitzIndicator ℕ ({-2, 0, 1} : Set ℤ) 3).permanent = 2 ∧
      #(wFenceTilings ({-2, 0, 1} : Set ℤ) 3) = 2 ∧
      restrictedPermCount ({-2, 0} : Set ℤ) 3 = 1 := by
  have h1 : restrictedPermCount ({-2, 0, 1} : Set ℤ) 1 = 1 := by
    have r1 := restrictedPermCount_neg_two_zero_one_recurrence 1
    rw [show ((1 : ℕ) : ℤ) - 1 = 0 by decide, show ((1 : ℕ) : ℤ) - 3 = -2 by decide] at r1
    simpa [restrictedPermCount_zero, restrictedPermCount_of_neg _ (by decide : (-2 : ℤ) < 0)]
      using r1
  have h2 : restrictedPermCount ({-2, 0, 1} : Set ℤ) 2 = 1 := by
    have r2 := restrictedPermCount_neg_two_zero_one_recurrence 2
    rw [show ((2 : ℕ) : ℤ) - 1 = 1 by decide, show ((2 : ℕ) : ℤ) - 3 = -1 by decide] at r2
    simpa [h1, restrictedPermCount_of_neg _ (by decide : (-1 : ℤ) < 0)] using r2
  have h3 : restrictedPermCount ({-2, 0, 1} : Set ℤ) ((3 : ℕ) : ℤ) = 2 := by
    have r3 := restrictedPermCount_neg_two_zero_one_recurrence 3
    rw [show ((3 : ℕ) : ℤ) - 1 = 2 by decide, show ((3 : ℕ) : ℤ) - 3 = 0 by decide] at r3
    simpa [h2, restrictedPermCount_zero] using r3
  have hperm : (toeplitzIndicator ℕ ({-2, 0, 1} : Set ℤ) 3).permanent = 2 := by
    rw [permanent_toeplitzIndicator_eq_restrictedPermCount, h3]; rfl
  have hfence : #(wFenceTilings ({-2, 0, 1} : Set ℤ) 3) = 2 := by
    rw [card_wFenceTilings_eq_restrictedPermCount, h3]
  have hsharp : restrictedPermCount ({-2, 0} : Set ℤ) 3 = 1 := by
    have hnat : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl; rw [hnat]
    have hle : restrictedPermCount ({-2, 0} : Set ℤ) ((3 : ℕ) : ℤ) ≤
        restrictedPermCount ({-2, -1, 0} : Set ℤ) ((3 : ℕ) : ℤ) :=
      restrictedPermCount_mono (by rintro x (rfl | rfl) <;> simp) ((3 : ℕ) : ℤ)
    rw [restrictedPermCount_neg_two_neg_one_zero] at hle
    have hge : 1 ≤ restrictedPermCount ({-2, 0} : Set ℤ) ((3 : ℕ) : ℤ) := by
      rw [restrictedPermCount_ofNat, Finset.one_le_card]
      exact ⟨1, mem_restrictedPerms.mpr (by simp)⟩
    omega
  exact ⟨h3, hperm, hfence, hsharp⟩

end Papers.arxiv_2107_02589
