module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.PfaffianMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Partition Pfaffian Product Identity and 3D Newton Binomial Interpolation

This module proves the characteristic-free block-partition Pfaffian product identity
`pfaffian_block_partition_prod` and 3D Newton binomial interpolation `exists_binom_expansion_3d`.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-! ### 3. Pair-canonicalization and block-partition Pfaffian product identity -/

/-- Lift a permutation `ρ : Equiv.Perm (Fin n)` of the `n` pairs to `Fin (2 * n)`. -/
private def pairPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  { toFun := fun x => ⟨2 * (ρ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2, by omega⟩
    invFun := fun y => ⟨2 * (ρ.symm ⟨y.1 / 2, by omega⟩).1 + y.1 % 2, by omega⟩
    left_inv := fun x => by
      apply Fin.ext; dsimp only
      have hdiv : (⟨(2 * (ρ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) / 2, by omega⟩ : Fin n) =
          ρ ⟨x.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hdiv, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun y => by
      apply Fin.ext; dsimp only
      have hdiv : (⟨(2 * (ρ.symm ⟨y.1 / 2, by omega⟩).1 + y.1 % 2) / 2, by omega⟩ : Fin n) =
          ρ.symm ⟨y.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hdiv, Equiv.apply_symm_apply]; dsimp; omega }

private theorem pairPerm_mul {n : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin n)) :
    pairPerm (ρ₁ * ρ₂) = pairPerm ρ₁ * pairPerm ρ₂ := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, pairPerm, Equiv.coe_fn_mk]
  have hdiv : (⟨(2 * (ρ₂ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) / 2, by omega⟩ : Fin n) =
      ρ₂ ⟨x.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hmod : (2 * (ρ₂ ⟨x.1 / 2, by omega⟩).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
  rw [hdiv, hmod]

private theorem sign_pairPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (pairPerm ρ) = 1 := by
  induction ρ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : pairPerm (1 : Equiv.Perm (Fin n)) = 1 := by
      ext x; simp [pairPerm]; omega
    simp [h1]
  | swap_mul ρ a b hab ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one]
    have hsw : pairPerm (Equiv.swap a b) =
        Equiv.swap (⟨2 * a.1, by omega⟩ : Fin (2 * n)) ⟨2 * b.1, by omega⟩ *
        Equiv.swap (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * n)) ⟨2 * b.1 + 1, by omega⟩ := by
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, pairPerm, Equiv.coe_fn_mk]
      let t : Fin n := ⟨x.1 / 2, by omega⟩
      have hae_ne_ao : (⟨2 * a.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hae_ne_bo : (⟨2 * a.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hbe_ne_ao : (⟨2 * b.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hbe_ne_bo : (⟨2 * b.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      change (2 * (Equiv.swap a b t).1 + x.1 % 2) =
        ((Equiv.swap (⟨2 * a.1, by omega⟩ : Fin (2 * n)) ⟨2 * b.1, by omega⟩)
          ((Equiv.swap (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * n)) ⟨2 * b.1 + 1, by omega⟩) x)).1
      by_cases hmod : x.1 % 2 = 0
      · have h1 : x ≠ ⟨2 * a.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : x ≠ ⟨2 * b.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        by_cases hta : t = a
        · have hx : x = ⟨2 * a.1, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hta; dsimp [t] at this ⊢; omega)
          rw [hta, Equiv.swap_apply_left, hx, Equiv.swap_apply_left]; dsimp; omega
        · by_cases htb : t = b
          · have hx : x = ⟨2 * b.1, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val htb; dsimp [t] at this ⊢; omega)
            rw [htb, Equiv.swap_apply_right, hx, Equiv.swap_apply_right]; dsimp; omega
          · have h1' : x ≠ ⟨2 * a.1, by omega⟩ := by
              intro h; apply hta; apply Fin.ext
              have := congrArg Fin.val h; dsimp [t] at this ⊢; omega
            have h2' : x ≠ ⟨2 * b.1, by omega⟩ := by
              intro h; apply htb; apply Fin.ext
              have := congrArg Fin.val h; dsimp [t] at this ⊢; omega
            rw [Equiv.swap_apply_of_ne_of_ne hta htb, Equiv.swap_apply_of_ne_of_ne h1' h2']
            dsimp [t]; omega
      · have hmod1 : x.1 % 2 = 1 := by omega
        by_cases hta : t = a
        · have hx : x = ⟨2 * a.1 + 1, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val hta; dsimp [t] at this ⊢; omega)
          rw [hta, Equiv.swap_apply_left, hx, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hae_ne_bo.symm hbe_ne_bo.symm]; dsimp; omega
        · by_cases htb : t = b
          · have hx : x = ⟨2 * b.1 + 1, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val htb; dsimp [t] at this ⊢; omega)
            rw [htb, Equiv.swap_apply_right, hx, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hae_ne_ao.symm hbe_ne_ao.symm]; dsimp; omega
          · have h1 : x ≠ ⟨2 * a.1 + 1, by omega⟩ := by
              intro h; apply hta; apply Fin.ext
              have := congrArg Fin.val h; dsimp [t] at this ⊢; omega
            have h2 : x ≠ ⟨2 * b.1 + 1, by omega⟩ := by
              intro h; apply htb; apply Fin.ext
              have := congrArg Fin.val h; dsimp [t] at this ⊢; omega
            have h1' : x ≠ ⟨2 * a.1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h2' : x ≠ ⟨2 * b.1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hta htb, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne h1' h2']
            dsimp [t]; omega
    have hne1 : (⟨2 * a.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * b.1, by omega⟩ := by
      intro h; apply hab; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
      intro h; apply hab; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    rw [hsw, map_mul, Equiv.Perm.sign_swap hne1, Equiv.Perm.sign_swap hne2]
    decide

/-- Flip pairs `t` where `φ (2t) > φ (2t + 1)` so every pair becomes oriented `a < b`. -/
private def orientPairs {n : ℕ} (φ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) :=
  let f : Fin (2 * n) → Fin (2 * n) := fun x =>
    if φ ⟨2 * (x.1 / 2), by omega⟩ < φ ⟨2 * (x.1 / 2) + 1, by omega⟩ then x
    else if x.1 % 2 = 0 then ⟨2 * (x.1 / 2) + 1, by omega⟩
    else ⟨2 * (x.1 / 2), by omega⟩
  have hinv : ∀ x : Fin (2 * n), f (f x) = x := fun x => by
    dsimp only [f]
    by_cases hlt : φ ⟨2 * (x.1 / 2), by omega⟩ < φ ⟨2 * (x.1 / 2) + 1, by omega⟩
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      by_cases hm : x.1 % 2 = 0
      · simp only [hm, ↓reduceIte]
        have h1 : (⟨2 * ((2 * (x.1 / 2) + 1) / 2), by omega⟩ : Fin (2 * n)) =
            ⟨2 * (x.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * ((2 * (x.1 / 2) + 1) / 2) + 1, by omega⟩ : Fin (2 * n)) =
            ⟨2 * (x.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt' : ¬(φ ⟨2 * ((2 * (x.1 / 2) + 1) / 2), by omega⟩ <
            φ ⟨2 * ((2 * (x.1 / 2) + 1) / 2) + 1, by omega⟩) := by rw [h1, h2]; exact hlt
        have hm' : ¬(2 * (x.1 / 2) + 1) % 2 = 0 := by omega
        simp only [hlt', hm', ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
      · simp only [hm, ↓reduceIte]
        have h1 : (⟨2 * ((2 * (x.1 / 2)) / 2), by omega⟩ : Fin (2 * n)) =
            ⟨2 * (x.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * ((2 * (x.1 / 2)) / 2) + 1, by omega⟩ : Fin (2 * n)) =
            ⟨2 * (x.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt' : ¬(φ ⟨2 * ((2 * (x.1 / 2)) / 2), by omega⟩ <
            φ ⟨2 * ((2 * (x.1 / 2)) / 2) + 1, by omega⟩) := by rw [h1, h2]; exact hlt
        have hm' : (2 * (x.1 / 2)) % 2 = 0 := by omega
        simp only [hlt', hm', ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }

private theorem orientPairs_even {n : ℕ} (φ : Equiv.Perm (Fin (2 * n))) (t : Fin n) :
    orientPairs φ ⟨2 * t.1, by omega⟩ =
      if φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩ then ⟨2 * t.1, by omega⟩
      else ⟨2 * t.1 + 1, by omega⟩ := by
  simp only [orientPairs, Equiv.coe_fn_mk]
  have h1 : (⟨2 * ((2 * t.1) / 2), by omega⟩ : Fin (2 * n)) = ⟨2 * t.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨2 * ((2 * t.1) / 2) + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * t.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hm : (2 * t.1) % 2 = 0 := by omega
  simp only [h1, h2, hm, ↓reduceIte]

private theorem orientPairs_odd {n : ℕ} (φ : Equiv.Perm (Fin (2 * n))) (t : Fin n) :
    orientPairs φ ⟨2 * t.1 + 1, by omega⟩ =
      if φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩ then ⟨2 * t.1 + 1, by omega⟩
      else ⟨2 * t.1, by omega⟩ := by
  simp only [orientPairs, Equiv.coe_fn_mk]
  have h1 : (⟨2 * ((2 * t.1 + 1) / 2), by omega⟩ : Fin (2 * n)) = ⟨2 * t.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨2 * ((2 * t.1 + 1) / 2) + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * t.1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hm : ¬(2 * t.1 + 1) % 2 = 0 := by omega
  simp only [h1, h2, hm, ↓reduceIte]

/-- The unordered edge set (as a `Finset` of oriented pairs `(a, b)` with `a < b`) of a
permutation `φ` viewed as a pairing of `Fin (2 * n)`. -/
@[expose] def matchingEdges {n : ℕ} (φ : Equiv.Perm (Fin (2 * n))) :
    Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.image fun t : Fin n =>
    let a := φ ⟨2 * t.1, by omega⟩
    let b := φ ⟨2 * t.1 + 1, by omega⟩
    if a < b then (a, b) else (b, a)

/-- Canonicalize any permutation `φ : Equiv.Perm (Fin (2 * n))` into the unique canonical matching
with the same paired edges, preserving `sign φ * matchingProd A φ` for any alternating `A`. -/
private theorem exists_canonMatch {R : Type*} [CommRing R] {n : ℕ} (φ : Equiv.Perm (Fin (2 * n))) :
    ∃ σ : Equiv.Perm (Fin (2 * n)),
      IsCanonicalMatching σ ∧
      matchingEdges σ = matchingEdges φ ∧
      ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
        IsAlternating A →
        ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd A σ =
          ((Equiv.Perm.sign φ : ℤ) : R) * matchingProd A φ := by
  -- Step 1: orient every pair via `ψ := φ * orientPairs φ`.
  let ψ := φ * orientPairs φ
  have hψ_lt : ∀ t : Fin n, ψ ⟨2 * t.1, by omega⟩ < ψ ⟨2 * t.1 + 1, by omega⟩ := by
    intro t
    simp only [ψ, Equiv.Perm.coe_mul, Function.comp_apply, orientPairs_even, orientPairs_odd]
    by_cases hlt : φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩
    · simp only [hlt, ↓reduceIte]
    · have hne : φ ⟨2 * t.1, by omega⟩ ≠ φ ⟨2 * t.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (φ.injective h); dsimp at this; omega
      have hgt : φ ⟨2 * t.1 + 1, by omega⟩ < φ ⟨2 * t.1, by omega⟩ :=
        lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      simp only [hlt, ↓reduceIte, hgt]
  have hψ_edges : matchingEdges ψ = matchingEdges φ := by
    ext e; simp only [matchingEdges, Finset.mem_image, Finset.mem_univ, true_and]
    refine exists_congr fun t => ?_
    simp only [ψ, Equiv.Perm.coe_mul, Function.comp_apply, orientPairs_even, orientPairs_odd]
    by_cases hlt : φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩
    · simp only [hlt, ↓reduceIte]
    · have hne : φ ⟨2 * t.1, by omega⟩ ≠ φ ⟨2 * t.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (φ.injective h); dsimp at this; omega
      have hgt : φ ⟨2 * t.1 + 1, by omega⟩ < φ ⟨2 * t.1, by omega⟩ :=
        lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      simp only [hlt, hgt, ↓reduceIte]
  -- Prove `orientPairs φ` is the product of disjoint swaps on the flipped pairs `S_flip`,
  -- so `sign ψ * matchingProd A ψ = sign φ * matchingProd A φ`.
  let Sflip : Finset (Fin n) := Finset.univ.filter fun t =>
    ¬(φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩)
  have horient_sign : Equiv.Perm.sign (orientPairs φ) = (-1 : ℤˣ) ^ Sflip.card := by
    let sw : Fin n → Equiv.Perm (Fin (2 * n)) := fun t =>
      Equiv.swap ⟨2 * t.1, by omega⟩ ⟨2 * t.1 + 1, by omega⟩
    have hcomm : ∀ t₁ t₂ : Fin n, sw t₁ * sw t₂ = sw t₂ * sw t₁ := by
      intro t₁ t₂
      by_cases h : t₁ = t₂
      · subst h; rfl
      · refine Equiv.Perm.Disjoint.commute ?_
        intro x
        by_cases hx1 : x = ⟨2 * t₁.1, by omega⟩ ∨ x = ⟨2 * t₁.1 + 1, by omega⟩
        · right
          have h1 : x ≠ ⟨2 * t₂.1, by omega⟩ := by
            intro heq; rcases hx1 with rfl | rfl <;>
              (have := congrArg Fin.val heq; dsimp at this; apply h; apply Fin.ext; omega)
          have h2 : x ≠ ⟨2 * t₂.1 + 1, by omega⟩ := by
            intro heq; rcases hx1 with rfl | rfl <;>
              (have := congrArg Fin.val heq; dsimp at this; apply h; apply Fin.ext; omega)
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        · left
          push Not at hx1
          exact Equiv.swap_apply_of_ne_of_ne hx1.1 hx1.2
    have hsw_val : ∀ (x : Fin (2 * n)),
        sw ⟨x.1 / 2, by omega⟩ x =
          if x.1 % 2 = 0 then ⟨2 * (x.1 / 2) + 1, by omega⟩ else ⟨2 * (x.1 / 2), by omega⟩ := by
      intro x
      let a : Fin (2 * n) := ⟨2 * (x.1 / 2), by omega⟩
      let b : Fin (2 * n) := ⟨2 * (x.1 / 2) + 1, by omega⟩
      change Equiv.swap a b x = if x.1 % 2 = 0 then b else a
      by_cases hm : x.1 % 2 = 0
      · have hx : x = a := Fin.ext (by dsimp [a]; omega)
        simp only [hm, ↓reduceIte]; rw [hx, Equiv.swap_apply_left]
      · have hx : x = b := Fin.ext (by dsimp [b]; omega)
        simp only [hm, ↓reduceIte]; rw [hx, Equiv.swap_apply_right]
    let swapList : List (Fin n) → Equiv.Perm (Fin (2 * n)) :=
      fun L => (L.map sw).prod
    have hprod_apply : ∀ (L : List (Fin n)), L.Nodup → ∀ (x : Fin (2 * n)),
        swapList L x =
          if (⟨x.1 / 2, by omega⟩ : Fin n) ∈ L then sw ⟨x.1 / 2, by omega⟩ x else x := by
      intro L hnd
      induction L with
      | nil => intro x; simp [swapList]
      | cons a s ih =>
        rw [List.nodup_cons] at hnd
        intro x
        simp only [swapList, List.map_cons, List.prod_cons, Equiv.Perm.coe_mul,
          Function.comp_apply, List.mem_cons]
        rw [ih hnd.2 x]
        let t : Fin n := ⟨x.1 / 2, by omega⟩
        change sw a (if t ∈ s then sw t x else x) = if t = a ∨ t ∈ s then sw t x else x
        by_cases hta : t = a
        · simp [hta, hnd.1]
        · by_cases hts : t ∈ s
          · have hdiv : (sw t x).1 / 2 = t.1 := by
              rw [show t = ⟨x.1 / 2, by omega⟩ from rfl, hsw_val]
              split_ifs <;> dsimp <;> omega
            have h1 : sw t x ≠ ⟨2 * a.1, by omega⟩ := by
              intro h; have h2 := congrArg Fin.val h; dsimp at h2
              exact hta (Fin.ext (by omega))
            have h2 : sw t x ≠ ⟨2 * a.1 + 1, by omega⟩ := by
              intro h; have h2' := congrArg Fin.val h; dsimp at h2'
              exact hta (Fin.ext (by omega))
            simp only [hta, hts, false_or, ↓reduceIte]
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · have h1 : x ≠ ⟨2 * a.1, by omega⟩ := by
              intro h; exact hta (Fin.ext (by
                have := congrArg Fin.val h; dsimp [t] at this ⊢; omega))
            have h2 : x ≠ ⟨2 * a.1 + 1, by omega⟩ := by
              intro h; exact hta (Fin.ext (by
                have := congrArg Fin.val h; dsimp [t] at this ⊢; omega))
            simp only [hta, hts, or_self, ↓reduceIte]
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hEq : orientPairs φ = swapList Sflip.toList := by
      apply Equiv.ext; intro x
      rw [hprod_apply Sflip.toList (Finset.nodup_toList Sflip) x]
      simp only [orientPairs, Equiv.coe_fn_mk, Finset.mem_toList, Sflip, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hlt : φ ⟨2 * (x.1 / 2), by omega⟩ < φ ⟨2 * (x.1 / 2) + 1, by omega⟩
      · simp [hlt]
      · simp only [hlt, not_false_eq_true, ↓reduceIte]
        exact (hsw_val x).symm
    have hsign_list : ∀ L : List (Fin n),
        Equiv.Perm.sign (swapList L) = (-1 : ℤˣ) ^ L.length := by
      intro L
      induction L with
      | nil => simp [swapList]
      | cons a s ih =>
        simp only [swapList, List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ']
        rw [show Equiv.Perm.sign (List.map sw s).prod = (-1 : ℤˣ) ^ s.length from ih]
        congr 1
        exact Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    rw [hEq, hsign_list, Finset.length_toList]
  have hψ_val : ∀ (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      IsAlternating A →
      ((Equiv.Perm.sign ψ : ℤ) : R) * matchingProd A ψ =
        ((Equiv.Perm.sign φ : ℤ) : R) * matchingProd A φ := by
    intro A hA
    have hmp : matchingProd A ψ = (-1 : R) ^ Sflip.card * matchingProd A φ := by
      simp only [matchingProd_def]
      have hterm : ∀ t : Fin n,
          A (ψ ⟨2 * t.1, by omega⟩) (ψ ⟨2 * t.1 + 1, by omega⟩) =
            (if t ∈ Sflip then (-1 : R) else 1) *
              A (φ ⟨2 * t.1, by omega⟩) (φ ⟨2 * t.1 + 1, by omega⟩) := by
        intro t
        simp only [ψ, Equiv.Perm.coe_mul, Function.comp_apply, orientPairs_even, orientPairs_odd,
          Sflip, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : φ ⟨2 * t.1, by omega⟩ < φ ⟨2 * t.1 + 1, by omega⟩
        · simp only [hlt, ↓reduceIte, not_true_eq_false, one_mul]
        · simp only [hlt, not_false_eq_true, ↓reduceIte]
          rw [hA.2]; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hmp, show Equiv.Perm.sign ψ = Equiv.Perm.sign φ * (-1 : ℤˣ) ^ Sflip.card by
      simp [ψ, map_mul, horient_sign]]
    push_cast
    have hsq : ((-1 : R) ^ Sflip.card) * ((-1 : R) ^ Sflip.card) = 1 := by
      rw [← mul_pow]; simp
    calc
      ((Equiv.Perm.sign φ : ℤ) : R) * (-1 : R) ^ Sflip.card *
          ((-1 : R) ^ Sflip.card * matchingProd A φ)
        = ((Equiv.Perm.sign φ : ℤ) : R) *
            ((-1 : R) ^ Sflip.card * (-1 : R) ^ Sflip.card) * matchingProd A φ := by ring
      _ = ((Equiv.Perm.sign φ : ℤ) : R) * matchingProd A φ := by rw [hsq, mul_one]
  -- Step 2: sort the `n` pairs of `ψ` by increasing left endpoint via `ρ : Equiv.Perm (Fin n)`.
  let lefts : Finset (Fin (2 * n)) := Finset.univ.image fun t : Fin n => ψ ⟨2 * t.1, by omega⟩
  have hleft_inj : Function.Injective (fun t : Fin n => ψ ⟨2 * t.1, by omega⟩) := by
    intro t₁ t₂ h
    have := congrArg Fin.val (ψ.injective h); dsimp at this; exact Fin.ext (by omega)
  have hcard : lefts.card = n := by
    rw [Finset.card_image_of_injective _ hleft_inj, Finset.card_fin]
  let ordEmb : Fin n ≃o lefts := lefts.orderIsoOfFin hcard
  let ρ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun t : Fin n =>
      Classical.choose (Finset.mem_image.1 (ordEmb t).2))
      (Finite.injective_iff_bijective.1 fun t₁ t₂ h => by
        have h1 := (Classical.choose_spec (Finset.mem_image.1 (ordEmb t₁).2)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.1 (ordEmb t₂).2)).2
        rw [h] at h1
        exact ordEmb.injective (Subtype.ext (h1.symm.trans h2)))
  have hρ_left : ∀ t : Fin n, ψ ⟨2 * (ρ t).1, by omega⟩ = (ordEmb t).1 := fun t =>
    (Classical.choose_spec (Finset.mem_image.1 (ordEmb t).2)).2
  let σ := ψ * pairPerm ρ
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    have h0 : pairPerm ρ ⟨2 * t.1, by omega⟩ = ⟨2 * (ρ t).1, by omega⟩ := by
      apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
      have hd : (⟨(2 * t.1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      rw [hd]; omega
    have h1 : pairPerm ρ ⟨2 * t.1 + 1, by omega⟩ = ⟨2 * (ρ t).1 + 1, by omega⟩ := by
      apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
      have hd : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      rw [hd]; omega
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]
    exact hψ_lt (ρ t)
  · intro t₁ t₂ hlt
    have h0 : ∀ t : Fin n, pairPerm ρ ⟨2 * t.1, by omega⟩ = ⟨2 * (ρ t).1, by omega⟩ := fun t => by
      apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
      have hd : (⟨(2 * t.1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      rw [hd]; omega
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h0, hρ_left]
    exact ordEmb.strictMono hlt
  · rw [← hψ_edges]
    ext e
    simp only [matchingEdges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      have h0 : pairPerm ρ ⟨2 * t.1, by omega⟩ = ⟨2 * (ρ t).1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * t.1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [hd]; omega
      have h1 : pairPerm ρ ⟨2 * t.1 + 1, by omega⟩ = ⟨2 * (ρ t).1 + 1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [hd]; omega
      exact ⟨ρ t, by simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨ρ.symm t, ?_⟩
      have h0 : pairPerm ρ ⟨2 * (ρ.symm t).1, by omega⟩ = ⟨2 * t.1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * (ρ.symm t).1) / 2, by omega⟩ : Fin n) = ρ.symm t :=
          Fin.ext (by dsimp; omega)
        rw [hd, Equiv.apply_symm_apply]; omega
      have h1 : pairPerm ρ ⟨2 * (ρ.symm t).1 + 1, by omega⟩ = ⟨2 * t.1 + 1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * (ρ.symm t).1 + 1) / 2, by omega⟩ : Fin n) = ρ.symm t :=
          Fin.ext (by dsimp; omega)
        rw [hd, Equiv.apply_symm_apply]; omega
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]
  · intro A hA
    rw [← hψ_val A hA]
    have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign ψ := by
      simp [σ, map_mul, sign_pairPerm]
    rw [hsign]
    congr 1
    simp only [matchingProd_def]
    have hstep : ∀ t : Fin n,
        A (σ ⟨2 * t.1, by omega⟩) (σ ⟨2 * t.1 + 1, by omega⟩) =
          A (ψ ⟨2 * (ρ t).1, by omega⟩) (ψ ⟨2 * (ρ t).1 + 1, by omega⟩) := by
      intro t
      have h0 : pairPerm ρ ⟨2 * t.1, by omega⟩ = ⟨2 * (ρ t).1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * t.1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [hd]; omega
      have h1 : pairPerm ρ ⟨2 * t.1 + 1, by omega⟩ = ⟨2 * (ρ t).1 + 1, by omega⟩ := by
        apply Fin.ext; simp only [pairPerm, Equiv.coe_fn_mk]
        have hd : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [hd]; omega
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h0, h1]
    simp_rw [hstep]
    exact Equiv.prod_comp ρ (fun t : Fin n =>
      A (ψ ⟨2 * t.1, by omega⟩) (ψ ⟨2 * t.1 + 1, by omega⟩))

/-- Two canonical matchings with the same `matchingEdges` are equal. -/
theorem eq_of_matchingEdges_eq {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (2 * n))}
    (h₁ : IsCanonicalMatching σ₁) (h₂ : IsCanonicalMatching σ₂)
    (heq : matchingEdges σ₁ = matchingEdges σ₂) : σ₁ = σ₂ := by
  have he : ∀ t : Fin n,
      (σ₁ ⟨2 * t.1, by omega⟩, σ₁ ⟨2 * t.1 + 1, by omega⟩) ∈ matchingEdges σ₂ := by
    intro t
    rw [← heq]
    refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩
    simp [h₁.1 t]
  -- Left endpoints of `σ₁` and `σ₂` form the same `Finset`, and both are strictly increasing!
  have hlefts : (fun t : Fin n => σ₁ ⟨2 * t.1, by omega⟩) =
      (fun t : Fin n => σ₂ ⟨2 * t.1, by omega⟩) := by
    have hsm1 : StrictMono (fun t : Fin n => σ₁ ⟨2 * t.1, by omega⟩) := h₁.2
    have hsm2 : StrictMono (fun t : Fin n => σ₂ ⟨2 * t.1, by omega⟩) := h₂.2
    refine (hsm1.range_inj_of_wellFoundedLT hsm2).1 ?_
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨s, _, hs⟩ := Finset.mem_image.1 (he t)
      simp only [h₂.1 s, ↓reduceIte, Prod.mk.injEq] at hs
      exact ⟨s, hs.1⟩
    · rintro ⟨s, rfl⟩
      have hs : (σ₂ ⟨2 * s.1, by omega⟩, σ₂ ⟨2 * s.1 + 1, by omega⟩) ∈ matchingEdges σ₁ := by
        rw [heq]; refine Finset.mem_image.2 ⟨s, Finset.mem_univ _, ?_⟩; simp [h₂.1 s]
      obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hs
      simp only [h₁.1 t, ↓reduceIte, Prod.mk.injEq] at ht
      exact ⟨t, ht.1⟩
  have hpair : ∀ t : Fin n,
      σ₁ ⟨2 * t.1, by omega⟩ = σ₂ ⟨2 * t.1, by omega⟩ ∧
      σ₁ ⟨2 * t.1 + 1, by omega⟩ = σ₂ ⟨2 * t.1 + 1, by omega⟩ := by
    intro t
    have hl : σ₁ ⟨2 * t.1, by omega⟩ = σ₂ ⟨2 * t.1, by omega⟩ := congrFun hlefts t
    obtain ⟨s, _, hs⟩ := Finset.mem_image.1 (he t)
    simp only [h₂.1 s, ↓reduceIte, Prod.mk.injEq] at hs
    have hst : s = t := StrictMono.injective h₂.2 (hs.1.trans hl)
    subst hst
    exact ⟨hl, hs.2.symm⟩
  ext x
  let t : Fin n := ⟨x.1 / 2, by omega⟩
  by_cases hm : x.1 % 2 = 0
  · have hx : x = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hx]; exact congrArg Fin.val (hpair t).1
  · have hx : x = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hx]; exact congrArg Fin.val (hpair t).2

private theorem perm_symm_one {α : Type*} : (1 : Equiv.Perm α).symm = 1 := rfl

/-- The block index of `x : ℕ` under contiguous even-sized blocks of half-sizes `hs : List ℕ`. -/
@[expose] def blockIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: rest, x => if x < 2 * h then 0 else 1 + blockIndex rest (x - 2 * h)

theorem blockIndex_nil (x : ℕ) : blockIndex [] x = 0 := rfl

theorem blockIndex_cons (h : ℕ) (rest : List ℕ) (x : ℕ) :
    blockIndex (h :: rest) x = if x < 2 * h then 0 else 1 + blockIndex rest (x - 2 * h) := rfl

/-- Product of the block Pfaffians along the slices of a permutation `π : Equiv.Perm (Fin (2 * N))`
of half-sizes `hs : List ℕ` (with `hs.sum = N`). -/
@[expose] def pfaffBlockProd {R : Type*} [CommRing R] :
    (hs : List ℕ) → {N : ℕ} → (hs.sum = N) →
      (π : Equiv.Perm (Fin (2 * N))) → Matrix (Fin (2 * N)) (Fin (2 * N)) R → R
  | [], N, hsum, _, _ => by simp at hsum; exact 1
  | h :: rest, N, hsum, π, A =>
      pfaffian h (A.submatrix (fun i : Fin (2 * h) => π ⟨i.1, by simp at hsum; omega⟩)
        (fun i : Fin (2 * h) => π ⟨i.1, by simp at hsum; omega⟩)) *
      pfaffBlockProd rest (N := rest.sum) rfl (1 : Equiv.Perm (Fin (2 * rest.sum)))
        (A.submatrix (fun i : Fin (2 * rest.sum) => π ⟨2 * h + i.1, by simp at hsum; omega⟩)
          (fun i : Fin (2 * rest.sum) => π ⟨2 * h + i.1, by simp at hsum; omega⟩))

/-- A matching `σ` respects `(π, hs)` if every matched pair `(a, b) ∈ matchingEdges σ` lies in
a single block of `(π, hs)`. -/
@[expose] def RespectsBlocks {N : ℕ} (hs : List ℕ) (π : Equiv.Perm (Fin (2 * N)))
    (σ : Equiv.Perm (Fin (2 * N))) : Prop :=
  ∀ t : Fin N,
    blockIndex hs (π.symm (σ ⟨2 * t.1, by omega⟩)).1 =
    blockIndex hs (π.symm (σ ⟨2 * t.1 + 1, by omega⟩)).1

theorem RespectsBlocks_def {N : ℕ} (hs : List ℕ) (π : Equiv.Perm (Fin (2 * N)))
    (σ : Equiv.Perm (Fin (2 * N))) :
    RespectsBlocks hs π σ ↔
      ∀ t : Fin N,
        blockIndex hs (π.symm (σ ⟨2 * t.1, by omega⟩)).1 =
        blockIndex hs (π.symm (σ ⟨2 * t.1 + 1, by omega⟩)).1 := Iff.rfl

instance instDecidablePredRespectsBlocks {N : ℕ} (hs : List ℕ) (π : Equiv.Perm (Fin (2 * N))) :
    DecidablePred (RespectsBlocks hs π) := fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- Direct sum of two permutations `σ₁` on `Fin (2 * h)` and `σ₂` on `Fin (2 * M)` into
`Fin (2 * (h + M))`. -/
private def sumPerm {h M : ℕ} (σ₁ : Equiv.Perm (Fin (2 * h))) (σ₂ : Equiv.Perm (Fin (2 * M))) :
    Equiv.Perm (Fin (2 * (h + M))) :=
  { toFun := fun x =>
      if hx : x.1 < 2 * h then ⟨(σ₁ ⟨x.1, hx⟩).1, by omega⟩
      else ⟨2 * h + (σ₂ ⟨x.1 - 2 * h, by omega⟩).1, by omega⟩
    invFun := fun y =>
      if hy : y.1 < 2 * h then ⟨(σ₁.symm ⟨y.1, hy⟩).1, by omega⟩
      else ⟨2 * h + (σ₂.symm ⟨y.1 - 2 * h, by omega⟩).1, by omega⟩
    left_inv := fun x => by
      by_cases hx : x.1 < 2 * h
      · have hlt : (σ₁ ⟨x.1, hx⟩).1 < 2 * h := (σ₁ ⟨x.1, hx⟩).2
        simp only [hx, ↓reduceDIte, hlt]
        apply Fin.ext; dsimp only
        have heq : (⟨(σ₁ ⟨x.1, hx⟩).1, hlt⟩ : Fin (2 * h)) = σ₁ ⟨x.1, hx⟩ := rfl
        rw [heq, Equiv.symm_apply_apply]
      · have hge : ¬(2 * h + (σ₂ ⟨x.1 - 2 * h, by omega⟩).1 < 2 * h) := by omega
        simp only [hx, ↓reduceDIte, hge]
        apply Fin.ext; dsimp only
        have heq : (⟨2 * h + (σ₂ ⟨x.1 - 2 * h, by omega⟩).1 - 2 * h, by omega⟩ : Fin (2 * M)) =
            σ₂ ⟨x.1 - 2 * h, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun y => by
      by_cases hy : y.1 < 2 * h
      · have hlt : (σ₁.symm ⟨y.1, hy⟩).1 < 2 * h := (σ₁.symm ⟨y.1, hy⟩).2
        simp only [hy, ↓reduceDIte, hlt]
        apply Fin.ext; dsimp only
        have heq : (⟨(σ₁.symm ⟨y.1, hy⟩).1, hlt⟩ : Fin (2 * h)) = σ₁.symm ⟨y.1, hy⟩ := rfl
        rw [heq, Equiv.apply_symm_apply]
      · have hge : ¬(2 * h + (σ₂.symm ⟨y.1 - 2 * h, by omega⟩).1 < 2 * h) := by omega
        simp only [hy, ↓reduceDIte, hge]
        apply Fin.ext; dsimp only
        have heq : (⟨2 * h + (σ₂.symm ⟨y.1 - 2 * h, by omega⟩).1 - 2 * h, by omega⟩ : Fin (2 * M)) =
            σ₂.symm ⟨y.1 - 2 * h, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, Equiv.apply_symm_apply]; dsimp; omega }

private theorem sumPerm_mul {h M : ℕ}
    (σ₁ τ₁ : Equiv.Perm (Fin (2 * h))) (σ₂ τ₂ : Equiv.Perm (Fin (2 * M))) :
    sumPerm (σ₁ * τ₁) (σ₂ * τ₂) = sumPerm σ₁ σ₂ * sumPerm τ₁ τ₂ := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sumPerm, Equiv.coe_fn_mk]
  by_cases hx : x.1 < 2 * h
  · have hlt : (τ₁ ⟨x.1, hx⟩).1 < 2 * h := (τ₁ ⟨x.1, hx⟩).2
    simp only [hx, hlt, ↓reduceDIte]
  · have hge : ¬(2 * h + (τ₂ ⟨x.1 - 2 * h, by omega⟩).1 < 2 * h) := by omega
    simp only [hx, hge, ↓reduceDIte]
    have heq : (⟨2 * h + (τ₂ ⟨x.1 - 2 * h, by omega⟩).1 - 2 * h, by omega⟩ : Fin (2 * M)) =
        τ₂ ⟨x.1 - 2 * h, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]

private theorem sign_sumPerm {h M : ℕ}
    (σ₁ : Equiv.Perm (Fin (2 * h))) (σ₂ : Equiv.Perm (Fin (2 * M))) :
    Equiv.Perm.sign (sumPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  have h1 : ∀ σ₁ : Equiv.Perm (Fin (2 * h)),
      Equiv.Perm.sign (sumPerm σ₁ (1 : Equiv.Perm (Fin (2 * M)))) = Equiv.Perm.sign σ₁ := by
    intro σ₁
    induction σ₁ using Equiv.Perm.swap_induction_on with
    | one =>
      have : sumPerm (1 : Equiv.Perm (Fin (2 * h))) (1 : Equiv.Perm (Fin (2 * M))) = 1 := by
        ext x; simp only [sumPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        split_ifs <;> dsimp; omega
      simp [this]
    | swap_mul σ a b hab ih =>
      rw [show sumPerm (Equiv.swap a b * σ) (1 : Equiv.Perm (Fin (2 * M))) =
        sumPerm (Equiv.swap a b) 1 * sumPerm σ 1 by rw [← sumPerm_mul, mul_one],
        map_mul, map_mul, ih]
      congr 1
      have hsw : sumPerm (Equiv.swap a b) (1 : Equiv.Perm (Fin (2 * M))) =
          Equiv.swap (⟨a.1, by omega⟩ : Fin (2 * (h + M))) ⟨b.1, by omega⟩ := by
        apply Equiv.ext; intro x; apply Fin.ext
        simp only [sumPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        by_cases hx : x.1 < 2 * h
        · simp only [hx, ↓reduceDIte]
          by_cases hxa : (⟨x.1, hx⟩ : Fin (2 * h)) = a
          · have hx' : x = ⟨a.1, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hxa; simpa using this)
            rw [hxa, hx', Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hxb : (⟨x.1, hx⟩ : Fin (2 * h)) = b
            · have hx' : x = ⟨b.1, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hxb; simpa using this)
              rw [hxb, hx', Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have h1 : x ≠ ⟨a.1, by omega⟩ :=
                fun h => hxa (Fin.ext (by simpa using congrArg Fin.val h))
              have h2 : x ≠ ⟨b.1, by omega⟩ :=
                fun h => hxb (Fin.ext (by simpa using congrArg Fin.val h))
              rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · have h1 : x ≠ ⟨a.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : x ≠ ⟨b.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hx, ↓reduceDIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
      have hab' : (⟨a.1, by omega⟩ : Fin (2 * (h + M))) ≠ ⟨b.1, by omega⟩ :=
        fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']
  have h2 : ∀ σ₂ : Equiv.Perm (Fin (2 * M)),
      Equiv.Perm.sign (sumPerm (1 : Equiv.Perm (Fin (2 * h))) σ₂) = Equiv.Perm.sign σ₂ := by
    intro σ₂
    induction σ₂ using Equiv.Perm.swap_induction_on with
    | one =>
      have : sumPerm (1 : Equiv.Perm (Fin (2 * h))) (1 : Equiv.Perm (Fin (2 * M))) = 1 := by
        ext x; simp only [sumPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        split_ifs <;> dsimp; omega
      simp [this]
    | swap_mul σ a b hab ih =>
      rw [show sumPerm (1 : Equiv.Perm (Fin (2 * h))) (Equiv.swap a b * σ) =
        sumPerm 1 (Equiv.swap a b) * sumPerm 1 σ by rw [← sumPerm_mul, mul_one],
        map_mul, map_mul, ih]
      congr 1
      have hsw : sumPerm (1 : Equiv.Perm (Fin (2 * h))) (Equiv.swap a b) =
          Equiv.swap (⟨2 * h + a.1, by omega⟩ : Fin (2 * (h + M))) ⟨2 * h + b.1, by omega⟩ := by
        apply Equiv.ext; intro x; apply Fin.ext
        simp only [sumPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        by_cases hx : x.1 < 2 * h
        · have h1 : x ≠ ⟨2 * h + a.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : x ≠ ⟨2 * h + b.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hx, Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp only [hx, ↓reduceDIte]
          by_cases hxa : (⟨x.1 - 2 * h, by omega⟩ : Fin (2 * M)) = a
          · have hx' : x = ⟨2 * h + a.1, by omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hxa; dsimp at this ⊢; omega)
            rw [hxa, hx', Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hxb : (⟨x.1 - 2 * h, by omega⟩ : Fin (2 * M)) = b
            · have hx' : x = ⟨2 * h + b.1, by omega⟩ :=
                Fin.ext (by have := congrArg Fin.val hxb; dsimp at this ⊢; omega)
              rw [hxb, hx', Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have h1 : x ≠ ⟨2 * h + a.1, by omega⟩ := by
                intro h; apply hxa; apply Fin.ext
                have := congrArg Fin.val h; dsimp at this ⊢; omega
              have h2 : x ≠ ⟨2 * h + b.1, by omega⟩ := by
                intro h; apply hxb; apply Fin.ext
                have := congrArg Fin.val h; dsimp at this ⊢; omega
              rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne h1 h2]
              dsimp; omega
      have hab' : (⟨2 * h + a.1, by omega⟩ : Fin (2 * (h + M))) ≠ ⟨2 * h + b.1, by omega⟩ := by
        intro h; apply hab; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']
  have hsplit : sumPerm σ₁ σ₂ = sumPerm σ₁ (1 : Equiv.Perm (Fin (2 * M))) *
      sumPerm (1 : Equiv.Perm (Fin (2 * h))) σ₂ := by
    rw [← sumPerm_mul, mul_one, one_mul]
  rw [hsplit, map_mul, h1, h2]

/-- Identity-permutation case of `pfaffian_block_partition_prod`. -/
private theorem pfaffian_block_partition_prod_one {R : Type*} [CommRing R] :
    ∀ (hs : List ℕ) {N : ℕ} (hsum : hs.sum = N) (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R),
      pfaffBlockProd hs hsum 1 A =
        ∑ σ ∈ Finset.univ.filter (fun σ => IsCanonicalMatching σ ∧ RespectsBlocks hs 1 σ),
          ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd A σ
  | [], N, hsum, A => by
    simp only [List.sum_nil] at hsum; subst hsum
    have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * 0)) =>
        IsCanonicalMatching σ ∧ RespectsBlocks [] 1 σ) = {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact Fin.elim0 x
      · rintro rfl; exact ⟨⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩, fun t => Fin.elim0 t⟩
    rw [h1]
    simp [pfaffBlockProd, matchingProd_def]
  | h :: rest, N, hsum, A => by
    simp only [List.sum_cons] at hsum
    subst hsum
    simp only [pfaffBlockProd]
    rw [pfaffian_eq_sum_matchings h _, pfaffian_block_partition_prod_one rest rfl _]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => sumPerm p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨σ₁, σ₂⟩ hp
      have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
      · intro t
        by_cases ht : t.1 < h
        · simp only [sumPerm, Equiv.coe_fn_mk, show 2 * t.1 < 2 * h by omega,
            show 2 * t.1 + 1 < 2 * h by omega, ↓reduceDIte]
          exact Fin.mk_lt_mk.2 (h1.1 ⟨t.1, ht⟩)
        · simp only [sumPerm, Equiv.coe_fn_mk, show ¬(2 * t.1 < 2 * h) by omega,
            show ¬(2 * t.1 + 1 < 2 * h) by omega, ↓reduceDIte]
          have hlt := Fin.lt_def.1 (h2.1.1 ⟨t.1 - h, by omega⟩); dsimp at hlt
          have he : (⟨2 * t.1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t.1 - h), by omega⟩ := Fin.ext (by dsimp; omega)
          have ho : (⟨2 * t.1 + 1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t.1 - h) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact Fin.mk_lt_mk.2 (by rw [he, ho]; omega)
      · intro t₁ t₂ hlt
        by_cases h1lt : t₁.1 < h <;> by_cases h2lt : t₂.1 < h
        · simp only [sumPerm, Equiv.coe_fn_mk, show 2 * t₁.1 < 2 * h by omega,
            show 2 * t₂.1 < 2 * h by omega, ↓reduceDIte]
          exact Fin.mk_lt_mk.2 (h1.2 ⟨t₁.1, h1lt⟩ ⟨t₂.1, h2lt⟩ (Fin.mk_lt_mk.2 hlt))
        · simp only [sumPerm, Equiv.coe_fn_mk, show 2 * t₁.1 < 2 * h by omega,
            show ¬(2 * t₂.1 < 2 * h) by omega, ↓reduceDIte]
          exact Fin.mk_lt_mk.2 (by have := (σ₁ ⟨2 * t₁.1, by omega⟩).2; omega)
        · exfalso; have := Fin.lt_def.1 hlt; omega
        · simp only [sumPerm, Equiv.coe_fn_mk, show ¬(2 * t₁.1 < 2 * h) by omega,
            show ¬(2 * t₂.1 < 2 * h) by omega, ↓reduceDIte]
          have he₁ : (⟨2 * t₁.1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t₁.1 - h), by omega⟩ := Fin.ext (by dsimp; omega)
          have he₂ : (⟨2 * t₂.1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t₂.1 - h), by omega⟩ := Fin.ext (by dsimp; omega)
          have hlt' : (⟨t₁.1 - h, by omega⟩ : Fin rest.sum) < ⟨t₂.1 - h, by omega⟩ :=
            Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hlt; omega)
          have hltv := Fin.lt_def.1 (h2.1.2 _ _ hlt'); dsimp at hltv
          exact Fin.mk_lt_mk.2 (by rw [he₁, he₂]; omega)
      · intro t
        simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq, blockIndex]
        by_cases ht : t.1 < h
        · simp only [sumPerm, Equiv.coe_fn_mk, show 2 * t.1 < 2 * h by omega,
            show 2 * t.1 + 1 < 2 * h by omega, ↓reduceDIte,
            (σ₁ ⟨2 * t.1, by omega⟩).2, (σ₁ ⟨2 * t.1 + 1, by omega⟩).2, ↓reduceIte]
        · simp only [sumPerm, Equiv.coe_fn_mk, show ¬(2 * t.1 < 2 * h) by omega,
            show ¬(2 * t.1 + 1 < 2 * h) by omega, ↓reduceDIte,
            show ¬(2 * h + (σ₂ ⟨2 * t.1 - 2 * h, by omega⟩).1 < 2 * h) by omega,
            show ¬(2 * h + (σ₂ ⟨2 * t.1 + 1 - 2 * h, by omega⟩).1 < 2 * h) by omega, ↓reduceIte]
          congr 1
          have he : (⟨2 * t.1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t.1 - h), by omega⟩ := Fin.ext (by dsimp; omega)
          have ho : (⟨2 * t.1 + 1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * (t.1 - h) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hr := h2.2 ⟨t.1 - h, by omega⟩
          simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq] at hr
          rw [he, ho, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
          exact hr
    · rintro ⟨σ₁, σ₂⟩ _ ⟨τ₁, τ₂⟩ _ heq
      have h1 : σ₁ = τ₁ := by
        ext i
        have := congrArg (fun φ : Equiv.Perm (Fin (2 * (h +
          rest.sum))) => (φ ⟨i.1, by omega⟩).1) heq
        simpa [sumPerm, i.2] using this
      have h2 : σ₂ = τ₂ := by
        ext j
        have := congrArg (fun φ : Equiv.Perm (Fin (2 * (h + rest.sum))) =>
          (φ ⟨2 * h + j.1, by omega⟩).1) heq
        simp only [sumPerm, Equiv.coe_fn_mk, show ¬(2 * h +
          j.1 < 2 * h) by omega, ↓reduceDIte] at this
        have hj : (⟨2 * h + j.1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hj] at this; omega
      exact Prod.ext h1 h2
    · intro σ hσ
      obtain ⟨hcan, hresp⟩ := (Finset.mem_filter.1 hσ).2
      -- Every pair `t` either has BOTH endpoints `< 2 * h` or BOTH `≥ 2 * h`.
      have hpair_side : ∀ t : Fin (h + rest.sum),
          (σ ⟨2 * t.1, by omega⟩).1 < 2 * h ↔ (σ ⟨2 * t.1 + 1, by omega⟩).1 < 2 * h := by
        intro t
        have hr := hresp t
        simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq, blockIndex] at hr
        by_cases h1 : (σ ⟨2 * t.1, by omega⟩).1 < 2 * h <;>
          by_cases h2 : (σ ⟨2 * t.1 + 1, by omega⟩).1 < 2 * h <;> simp [h1, h2] at hr ⊢
        omega
      -- Since left endpoints are strictly increasing and exactly `h` pairs have both endpoints `< 2
      -- * h`,
      -- the pairs with both endpoints `< 2 * h` are precisely `t.1 < h`!
      have hlow_cnt : (Finset.univ.filter fun t : Fin (h + rest.sum) =>
          (σ ⟨2 * t.1, by omega⟩).1 < 2 * h).card = h := by
        -- Count total indices `< 2 * h`: each low pair contributes 2, each high pair contributes 0.
        have htot : (Finset.univ.filter fun x : Fin (2 * (h + rest.sum)) => (σ x).1 < 2 * h).card =
            2 * h := by
          have hbij : (Finset.univ.filter fun x : Fin (2 * (h +
            rest.sum)) => (σ x).1 < 2 * h).card =
              (Finset.univ.filter fun y : Fin (2 * (h + rest.sum)) => y.1 < 2 * h).card :=
            Finset.card_bij (fun x _ => σ x)
              (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
              (fun _ _ _ _ heq => σ.injective heq)
              (fun y hy => ⟨σ.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.1 hy).2⟩, Equiv.apply_symm_apply _ _⟩)
          rw [hbij]
          have hfin : (Finset.univ.filter fun y : Fin (2 * (h + rest.sum)) => y.1 < 2 * h).card =
              (Finset.univ : Finset (Fin (2 * h))).card :=
            Finset.card_bij (fun y hy => ⟨y.1, (Finset.mem_filter.1 hy).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun z _ => ⟨⟨z.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
          rw [hfin, Finset.card_fin]
        have hdouble : (Finset.univ.filter fun x : Fin (2 * (h +
          rest.sum)) => (σ x).1 < 2 * h).card =
            2 * (Finset.univ.filter fun t : Fin (h + rest.sum) =>
              (σ ⟨2 * t.1, by omega⟩).1 < 2 * h).card := by
          have hsum := Finset.card_bij
            (i := fun (p : Fin (h + rest.sum) × Fin 2) _ =>
              (⟨2 * p.1.1 + p.2.1, by omega⟩ : Fin (2 * (h + rest.sum))))
            (s := (Finset.univ.filter fun t : Fin (h + rest.sum) =>
              (σ ⟨2 * t.1, by omega⟩).1 < 2 * h) ×ˢ (Finset.univ : Finset (Fin 2)))
            (t := Finset.univ.filter fun x : Fin (2 * (h + rest.sum)) => (σ x).1 < 2 * h)
            (fun p hp => by
              have ht := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rcases p with ⟨t, r⟩
              cases r using Fin.cases with
              | zero => simpa using ht
              | succ r' =>
                have hr0 : r' = 0 := Subsingleton.elim _ _
                subst hr0
                simpa using (hpair_side t).1 ht)
            (fun p₁ _ p₂ _ heq => by
              have hv := congrArg Fin.val heq; dsimp at hv
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            (fun x hx => by
              have hx' := (Finset.mem_filter.1 hx).2
              let t : Fin (h + rest.sum) := ⟨x.1 / 2, by omega⟩
              let r : Fin 2 := ⟨x.1 % 2, by omega⟩
              refine ⟨(t, r), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                Finset.mem_univ _⟩, Fin.ext (by dsimp [t, r]; omega)⟩
              by_cases hm : x.1 % 2 = 0
              · have hxe : x = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
                rwa [← hxe]
              · have hxo : x = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
                rw [hxo] at hx'
                exact (hpair_side t).2 hx')
          rw [← hsum, Finset.card_product, Finset.card_fin, mul_comm]
        omega
      have hbelow : ∀ t : Fin (h + rest.sum), (σ ⟨2 * t.1, by omega⟩).1 < 2 * h ↔ t.1 < h := by
        let L := Finset.univ.filter fun t : Fin (h + rest.sum) => (σ ⟨2 * t.1, by omega⟩).1 < 2 * h
        have hL_card : L.card = h := hlow_cnt
        have hdown : ∀ t₁ t₂ : Fin (h + rest.sum), t₁ < t₂ → t₂ ∈ L → t₁ ∈ L := by
          intro t₁ t₂ hlt ht₂
          have h2 := (Finset.mem_filter.1 ht₂).2
          have h1 := Fin.lt_def.1 (hcan.2 t₁ t₂ hlt)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
        have hEq : L = Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 < h := by
          by_contra hne
          have hnot_sub : ¬(L ⊆ Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 < h) := by
            intro hsub
            have hcard_r : (Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 < h).card = h := by
              have := Finset.card_bij (fun (t : Fin (h + rest.sum)) ht =>
                (⟨t.1, (Finset.mem_filter.1 ht).2⟩ : Fin h))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                (fun z _ => ⟨⟨z.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
              rw [this, Finset.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨t₀, ht₀L, ht₀not⟩ := hnot_sub
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht₀not
          have hsub : (Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 ≤ t₀.1) ⊆ L := by
            intro t ht
            have hle := (Finset.mem_filter.1 ht).2
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hdown t t₀ hlt ht₀L
            · have : t = t₀ := Fin.ext heq; exact this ▸ ht₀L
          have hcard_ge :
              h + 1 ≤ (Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 ≤ t₀.1).card := by
            have hinj : Set.InjOn (fun z : Fin (h + 1) => (⟨z.1, by omega⟩ : Fin (h + rest.sum)))
                (Finset.univ : Finset (Fin (h + 1))) :=
              fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)
            have hsub2 : (Finset.univ.image fun z : Fin (h + 1) =>
                  (⟨z.1, by omega⟩ : Fin (h + rest.sum))) ⊆
                Finset.univ.filter fun t : Fin (h + rest.sum) => t.1 ≤ t₀.1 := by
              intro x hx
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hx
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
            have h1 := Finset.card_le_card hsub2
            rw [Finset.card_image_of_injOn hinj, Finset.card_fin] at h1
            exact h1
          have hle := Finset.card_le_card hsub
          omega
        intro t
        have := Finset.ext_iff.1 hEq t
        simpa [L] using this
      have hσ_side : ∀ x : Fin (2 * (h + rest.sum)), (σ x).1 < 2 * h ↔ x.1 < 2 * h := by
        intro x
        let t : Fin (h + rest.sum) := ⟨x.1 / 2, by omega⟩
        by_cases hm : x.1 % 2 = 0
        · have hx : x = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [hx, hbelow t]; dsimp [t]; omega
        · have hx : x = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [hx, ← hpair_side t, hbelow t]; dsimp [t]; omega
      let σ₁ : Equiv.Perm (Fin (2 * h)) :=
        Equiv.ofBijective (fun i : Fin (2 * h) =>
          ⟨(σ ⟨i.1, by omega⟩).1, (hσ_side ⟨i.1, by omega⟩).2 i.2⟩)
          (Finite.injective_iff_bijective.1 fun i₁ i₂ heq => by
            have h1 := σ.injective (Fin.ext (by simpa using congrArg Fin.val heq))
            exact Fin.ext (by simpa using congrArg Fin.val h1))
      let σ₂ : Equiv.Perm (Fin (2 * rest.sum)) :=
        Equiv.ofBijective (fun j : Fin (2 * rest.sum) =>
          ⟨(σ ⟨2 * h + j.1, by omega⟩).1 - 2 * h, by
            have := j.2; have hlt2 := (σ ⟨2 * h + j.1, by omega⟩).2; omega⟩)
          (Finite.injective_iff_bijective.1 fun j₁ j₂ heq => by
            have hge1 : ¬(σ ⟨2 * h + j₁.1, by omega⟩).1 < 2 * h :=
              mt (hσ_side ⟨2 * h + j₁.1, by omega⟩).1 (by dsimp; omega)
            have hge2 : ¬(σ ⟨2 * h + j₂.1, by omega⟩).1 < 2 * h :=
              mt (hσ_side ⟨2 * h + j₂.1, by omega⟩).1 (by dsimp; omega)
            have hv := congrArg Fin.val heq; dsimp at hv
            have h1 := σ.injective (Fin.ext (by omega : (σ ⟨2 * h + j₁.1, by omega⟩).1 =
              (σ ⟨2 * h + j₂.1, by omega⟩).1))
            have hv1 := congrArg Fin.val h1; dsimp at hv1
            exact Fin.ext (by omega))
      have hsum_eq : sumPerm σ₁ σ₂ = σ := by
        ext x
        simp only [sumPerm, Equiv.coe_fn_mk]
        by_cases hx : x.1 < 2 * h
        · simp [hx, σ₁]
        · have hge : ¬(σ ⟨2 * h + (x.1 - 2 * h), by omega⟩).1 < 2 * h :=
            mt (hσ_side ⟨2 * h + (x.1 - 2 * h), by omega⟩).1 (by dsimp; omega)
          have hxeq : (⟨2 * h + (x.1 - 2 * h), by omega⟩ : Fin (2 * (h + rest.sum))) = x :=
            Fin.ext (by dsimp; omega)
          simp only [hx, ↓reduceDIte, σ₂, Equiv.ofBijective_apply]
          rw [hxeq] at hge ⊢; omega
      have hσ₁_can : IsCanonicalMatching σ₁ := by
        constructor
        · intro t; exact Fin.mk_lt_mk.2 (hcan.1 ⟨t.1, by omega⟩)
        · intro t₁ t₂ hlt; exact Fin.mk_lt_mk.2 (hcan.2 ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ hlt)
      have hσ₂_can : IsCanonicalMatching σ₂ := by
        constructor
        · intro t
          have h1 := Fin.lt_def.1 (hcan.1 ⟨h + t.1, by omega⟩); dsimp at h1
          have hge1 : ¬(σ ⟨2 * (h + t.1), by omega⟩).1 < 2 * h :=
            mt (hσ_side ⟨2 * (h + t.1), by omega⟩).1 (by dsimp; omega)
          have he : (⟨2 * h + 2 * t.1, by omega⟩ : Fin (2 * (h + rest.sum))) =
              ⟨2 * (h + t.1), by omega⟩ := Fin.ext (by dsimp; omega)
          have ho : (⟨2 * h + (2 * t.1 + 1), by omega⟩ : Fin (2 * (h + rest.sum))) =
              ⟨2 * (h + t.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [σ₂, Equiv.ofBijective_apply, Fin.lt_def, he, ho]; omega
        · intro t₁ t₂ hlt
          have h1 := Fin.lt_def.1 (hcan.2 ⟨h + t₁.1, by omega⟩ ⟨h + t₂.1, by omega⟩
            (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hlt; omega))); dsimp at h1
          have hge1 : ¬(σ ⟨2 * (h + t₁.1), by omega⟩).1 < 2 * h :=
            mt (hσ_side ⟨2 * (h + t₁.1), by omega⟩).1 (by dsimp; omega)
          have he₁ : (⟨2 * h + 2 * t₁.1, by omega⟩ : Fin (2 * (h + rest.sum))) =
              ⟨2 * (h + t₁.1), by omega⟩ := Fin.ext (by dsimp; omega)
          have he₂ : (⟨2 * h + 2 * t₂.1, by omega⟩ : Fin (2 * (h + rest.sum))) =
              ⟨2 * (h + t₂.1), by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [σ₂, Equiv.ofBijective_apply, Fin.lt_def, he₁, he₂]; omega
      have hσ₂_resp : RespectsBlocks rest 1 σ₂ := by
        intro t
        have hr := hresp ⟨h + t.1, by omega⟩
        simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq, blockIndex] at hr ⊢
        have hge1 : ¬(σ ⟨2 * (h + t.1), by omega⟩).1 < 2 * h :=
          mt (hσ_side ⟨2 * (h + t.1), by omega⟩).1 (by dsimp; omega)
        have hge2 : ¬(σ ⟨2 * (h + t.1) + 1, by omega⟩).1 < 2 * h :=
          mt (hσ_side ⟨2 * (h + t.1) + 1, by omega⟩).1 (by dsimp; omega)
        simp only [hge1, hge2, ↓reduceIte] at hr
        have he : (⟨2 * h + 2 * t.1, by omega⟩ : Fin (2 * (h + rest.sum))) =
            ⟨2 * (h + t.1), by omega⟩ := Fin.ext (by dsimp; omega)
        have ho : (⟨2 * h + (2 * t.1 + 1), by omega⟩ : Fin (2 * (h + rest.sum))) =
            ⟨2 * (h + t.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [σ₂, Equiv.ofBijective_apply, he, ho]
        omega
      refine ⟨(σ₁, σ₂), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ₁_can⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ₂_can, hσ₂_resp⟩⟩, hsum_eq⟩
    · rintro ⟨σ₁, σ₂⟩ _
      rw [sign_sumPerm]
      have hmp : matchingProd A (sumPerm σ₁ σ₂) =
          matchingProd (A.submatrix (fun i : Fin (2 * h) => ⟨i.1, by omega⟩)
            (fun i : Fin (2 * h) => ⟨i.1, by omega⟩)) σ₁ *
          matchingProd (A.submatrix (fun i : Fin (2 * rest.sum) => ⟨2 * h + i.1, by omega⟩)
            (fun i : Fin (2 * rest.sum) => ⟨2 * h + i.1, by omega⟩)) σ₂ := by
        simp only [matchingProd_def]
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          simp only [Fin.val_castAdd, sumPerm, Equiv.coe_fn_mk, Matrix.submatrix_apply,
            show 2 * t.1 < 2 * h by omega, show 2 * t.1 + 1 < 2 * h by omega, ↓reduceDIte]
        · refine Finset.prod_congr rfl fun t _ => ?_
          have he : (⟨2 * (h + t.1) - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp; omega)
          have ho : (⟨2 * (h + t.1) + 1 - 2 * h, by omega⟩ : Fin (2 * rest.sum)) =
              ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [Fin.val_natAdd, sumPerm, Equiv.coe_fn_mk, Matrix.submatrix_apply,
            show ¬(2 * (h + t.1) < 2 * h) by omega,
            show ¬(2 * (h + t.1) + 1 < 2 * h) by omega, ↓reduceDIte, he, ho]
      rw [hmp]
      simp only [Equiv.Perm.coe_one, id_eq]
      push_cast
      ring

private theorem pfaffBlockProd_submatrix {R : Type*} [CommRing R] :
    ∀ (hs : List ℕ) {N : ℕ} (hsum : hs.sum = N)
      (π : Equiv.Perm (Fin (2 * N))) (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R),
      pfaffBlockProd hs hsum π A = pfaffBlockProd hs hsum 1 (A.submatrix π π)
  | [], N, hsum, π, A => by simp only [List.sum_nil] at hsum; subst hsum; rfl
  | h :: rest, N, hsum, π, A => by
    simp only [List.sum_cons] at hsum; subst hsum
    simp only [pfaffBlockProd]
    rfl

/-- **Universal block-partition Pfaffian product identity**: for any alternating `2N × 2N` matrix
`A`, any half-size partition `hs` with `hs.sum = N`, and any permutation `π`, the signed product
of the block Pfaffians equals the signed sum over canonical matchings respecting `(π, hs)`. -/
theorem pfaffian_block_partition_prod {R : Type*} [CommRing R] {N : ℕ}
    (hs : List ℕ) (hsum : hs.sum = N) (π : Equiv.Perm (Fin (2 * N)))
    {A : Matrix (Fin (2 * N)) (Fin (2 * N)) R} (hA : IsAlternating A) :
    ((Equiv.Perm.sign π : ℤ) : R) * pfaffBlockProd hs hsum π A =
      ∑ τ ∈ Finset.univ.filter (fun τ => IsCanonicalMatching τ ∧ RespectsBlocks hs π τ),
        ((Equiv.Perm.sign τ : ℤ) : R) * matchingProd A τ := by
  rw [pfaffBlockProd_submatrix hs hsum π A,
    pfaffian_block_partition_prod_one hs hsum (A.submatrix π π),
    Finset.mul_sum]
  -- Map each `σ` respecting `(1, hs)` to `canonMatch (π * σ)`.
  let toCanon : Equiv.Perm (Fin (2 * N)) → Equiv.Perm (Fin (2 * N)) := fun σ =>
    Classical.choose (exists_canonMatch (R := R) (π * σ))
  have htoCanon : ∀ σ,
      IsCanonicalMatching (toCanon σ) ∧
      matchingEdges (toCanon σ) = matchingEdges (π * σ) ∧
      ((Equiv.Perm.sign (toCanon σ) : ℤ) : R) * matchingProd A (toCanon σ) =
        ((Equiv.Perm.sign (π * σ) : ℤ) : R) * matchingProd A (π * σ) := fun σ => by
    have hs := Classical.choose_spec (exists_canonMatch (R := R) (π * σ))
    exact ⟨hs.1, hs.2.1, hs.2.2 A hA⟩
  refine Finset.sum_bij (fun σ _ => toCanon σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨_, hresp⟩ := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (htoCanon σ).1, ?_⟩
    intro t
    have hmem : (toCanon σ ⟨2 * t.1, by omega⟩, toCanon σ ⟨2 * t.1 + 1, by omega⟩) ∈
        matchingEdges (π * σ) := by
      rw [← (htoCanon σ).2.1]
      refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩
      simp [(htoCanon σ).1.1 t]
    obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.1 hmem
    have hrs := hresp s
    simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq] at hrs
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hs_eq
    by_cases hlt : π (σ ⟨2 * s.1, by omega⟩) < π (σ ⟨2 * s.1 + 1, by omega⟩)
    · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
      rw [← hs_eq.1, ← hs_eq.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hrs
    · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
      rw [← hs_eq.1, ← hs_eq.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hrs.symm
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hcan1 := (Finset.mem_filter.1 hσ₁).2.1
    have hcan2 := (Finset.mem_filter.1 hσ₂).2.1
    have hedge : matchingEdges (π * σ₁) = matchingEdges (π * σ₂) := by
      rw [← (htoCanon σ₁).2.1, ← (htoCanon σ₂).2.1, heq]
    have hedge' : matchingEdges σ₁ = matchingEdges σ₂ := by
      ext e
      simp only [matchingEdges, Finset.mem_image, Finset.mem_univ, true_and]
      have hiff : ∀ (σ : Equiv.Perm (Fin (2 * N))), IsCanonicalMatching σ → e.1 < e.2 →
          ((∃ t : Fin N, (if σ ⟨2 * t.1, by omega⟩ < σ ⟨2 * t.1 + 1, by omega⟩ then
              (σ ⟨2 * t.1, by omega⟩, σ ⟨2 * t.1 + 1, by omega⟩)
            else (σ ⟨2 * t.1 + 1, by omega⟩, σ ⟨2 * t.1, by omega⟩)) = e) ↔
          (if π e.1 < π e.2 then (π e.1, π e.2) else (π e.2, π e.1)) ∈ matchingEdges (π * σ)) := by
        intro σ hcan hab
        constructor
        · rintro ⟨t, rfl⟩
          simp only [hcan.1 t, ↓reduceIte]
          exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩
        · intro hmem
          obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hmem
          refine ⟨t, ?_⟩
          simp only [hcan.1 t, ↓reduceIte]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply] at ht
          by_cases hlt1 : π (σ ⟨2 * t.1, by omega⟩) < π (σ ⟨2 * t.1 + 1, by omega⟩) <;>
            by_cases hlt2 : π e.1 < π e.2 <;> simp only [hlt1, hlt2, ↓reduceIte,
              Prod.mk.injEq] at ht
          · exact Prod.ext (π.injective ht.1) (π.injective ht.2)
          · exfalso
            have h1 := π.injective ht.1; have h2 := π.injective ht.2
            exact not_lt_of_gt hab (by rw [← h1, ← h2]; exact hcan.1 t)
          · exfalso
            have h1 := π.injective ht.1; have h2 := π.injective ht.2
            exact not_lt_of_gt hab (by rw [← h1, ← h2]; exact hcan.1 t)
          · exact Prod.ext (π.injective ht.2) (π.injective ht.1)
      by_cases hab : e.1 < e.2
      · rw [hiff σ₁ hcan1 hab, hiff σ₂ hcan2 hab, hedge]
      · constructor
        · rintro ⟨t, rfl⟩; exfalso; exact hab (by simp [hcan1.1 t])
        · rintro ⟨t, rfl⟩; exfalso; exact hab (by simp [hcan2.1 t])
    exact eq_of_matchingEdges_eq hcan1 hcan2 hedge'
  · intro τ hτ
    obtain ⟨hcan, hresp⟩ := (Finset.mem_filter.1 hτ).2
    obtain ⟨σ, hσ_can, hσ_edges, _⟩ := exists_canonMatch (R := R) (π.symm * τ)
    have hσ_resp : RespectsBlocks hs 1 σ := by
      intro t
      have hmem : (σ ⟨2 * t.1, by omega⟩, σ ⟨2 * t.1 +
        1, by omega⟩) ∈ matchingEdges (π.symm * τ) := by
        rw [← hσ_edges]; refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩; simp [hσ_can.1 t]
      obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.1 hmem
      have hrs := hresp s
      simp only [perm_symm_one, Equiv.Perm.coe_one, id_eq]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hs_eq
      by_cases hlt : π.symm (τ ⟨2 * s.1, by omega⟩) < π.symm (τ ⟨2 * s.1 + 1, by omega⟩)
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
        rw [← hs_eq.1, ← hs_eq.2]; exact hrs
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
        rw [← hs_eq.1, ← hs_eq.2]; exact hrs.symm
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ_can, hσ_resp⟩, ?_⟩
    refine eq_of_matchingEdges_eq (htoCanon σ).1 hcan ?_
    rw [(htoCanon σ).2.1]
    ext e
    simp only [matchingEdges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : (σ ⟨2 * t.1, by omega⟩, σ ⟨2 * t.1 +
        1, by omega⟩) ∈ matchingEdges (π.symm * τ) := by
        rw [← hσ_edges]; refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩; simp [hσ_can.1 t]
      obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.1 hmem
      refine ⟨s, ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hs_eq ⊢
      by_cases hlt : π.symm (τ ⟨2 * s.1, by omega⟩) < π.symm (τ ⟨2 * s.1 + 1, by omega⟩)
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
        simp only [← hs_eq.1, ← hs_eq.2, Equiv.apply_symm_apply]
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hs_eq
        simp only [← hs_eq.1, ← hs_eq.2, Equiv.apply_symm_apply]
        have hlt' := hcan.1 s
        have hnot : ¬(τ ⟨2 * s.1 + 1, by omega⟩ < τ ⟨2 * s.1, by omega⟩) := not_lt_of_gt hlt'
        simp [hlt', hnot]
    · rintro ⟨s, rfl⟩
      have hmem : (if π.symm (τ ⟨2 * s.1, by omega⟩) < π.symm (τ ⟨2 * s.1 + 1, by omega⟩) then
            (π.symm (τ ⟨2 * s.1, by omega⟩), π.symm (τ ⟨2 * s.1 + 1, by omega⟩))
          else (π.symm (τ ⟨2 * s.1 + 1, by omega⟩), π.symm (τ ⟨2 * s.1, by omega⟩))) ∈
          matchingEdges σ := by
        rw [hσ_edges]; exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hmem
      refine ⟨t, ?_⟩
      simp only [hσ_can.1 t, ↓reduceIte] at ht
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hlt : π.symm (τ ⟨2 * s.1, by omega⟩) < π.symm (τ ⟨2 * s.1 + 1, by omega⟩)
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at ht
        simp only [ht.1, ht.2, Equiv.apply_symm_apply]
      · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at ht
        simp only [ht.1, ht.2, Equiv.apply_symm_apply]
        have hlt' := hcan.1 s
        have hnot : ¬(τ ⟨2 * s.1 + 1, by omega⟩ < τ ⟨2 * s.1, by omega⟩) := not_lt_of_gt hlt'
        simp [hlt', hnot]
  · intro σ _
    have hval := (htoCanon σ).2.2
    rw [hval, map_mul]
    have hmp : matchingProd (A.submatrix π π) σ = matchingProd A (π * σ) := rfl
    rw [hmp]
    push_cast
    ring

/-! ### 4. Newton binomial interpolation on `ℕ × ℕ × ℕ` -/

/-- 1D Newton binomial interpolation: every function `g : ℕ → ℤ` agrees on `{0, ..., N}` with an
integer linear combination of `x ↦ x.choose i` (`i ≤ N`). -/
theorem exists_binom_expansion_1d (g : ℕ → ℤ) (N : ℕ) :
    ∃ c : Fin (N + 1) → ℤ, ∀ x ≤ N, g x = ∑ i : Fin (N + 1), c i * (x.choose i.1 : ℤ) := by
  induction N with
  | zero =>
    refine ⟨fun _ => g 0, fun x hx => ?_⟩
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ N ih =>
    obtain ⟨c, hc⟩ := ih
    let last : ℤ := g (N + 1) - ∑ i : Fin (N + 1), c i * ((N + 1).choose i.1 : ℤ)
    let c' : Fin (N + 2) → ℤ := fun i =>
      if hi : i.1 ≤ N then c ⟨i.1, by omega⟩ else last
    refine ⟨c', fun x hx => ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hinit : ∀ i : Fin (N + 1), c' i.castSucc = c i := fun i => by
      simp [c', show i.1 ≤ N by omega]
    have hlast : c' (Fin.last (N + 1)) = last := by
      simp [c', show ¬(N + 1 ≤ N) by omega]
    simp_rw [hinit, hlast, Fin.val_castSucc, Fin.val_last]
    by_cases hle : x ≤ N
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, add_zero]
      exact hc x hle
    · have hxeq : x = N + 1 := by omega
      subst hxeq
      rw [Nat.choose_self, Nat.cast_one, mul_one]
      dsimp only [last]; ring

/-- 3D Newton binomial interpolation on `[0..X] × [0..Y] × [0..Z]`. -/
theorem exists_binom_expansion_3d (g : ℕ → ℕ → ℕ → ℤ) (X Y Z : ℕ) :
    ∃ c : Fin (X + 1) → Fin (Y + 1) → Fin (Z + 1) → ℤ,
      ∀ x ≤ X, ∀ y ≤ Y, ∀ z ≤ Z,
        g x y z = ∑ i : Fin (X + 1), ∑ j : Fin (Y + 1), ∑ k : Fin (Z + 1),
          c i j k * ((x.choose i.1 : ℤ) * (y.choose j.1 : ℤ) * (z.choose k.1 : ℤ)) := by
  -- Interpolate in `z`, then in `y`, then in `x`.
  have hz : ∀ x y, ∃ cz : Fin (Z + 1) → ℤ, ∀ z ≤ Z,
      g x y z = ∑ k : Fin (Z + 1), cz k * (z.choose k.1 : ℤ) :=
    fun x y => exists_binom_expansion_1d (fun z => g x y z) Z
  let cz : ℕ → ℕ → Fin (Z + 1) → ℤ := fun x y => Classical.choose (hz x y)
  have hcz : ∀ x y z, z ≤ Z → g x y z = ∑ k : Fin (Z + 1), cz x y k * (z.choose k.1 : ℤ) :=
    fun x y z h => Classical.choose_spec (hz x y) z h
  have hy : ∀ x k, ∃ cy : Fin (Y + 1) → ℤ, ∀ y ≤ Y,
      cz x y k = ∑ j : Fin (Y + 1), cy j * (y.choose j.1 : ℤ) :=
    fun x k => exists_binom_expansion_1d (fun y => cz x y k) Y
  let cy : ℕ → Fin (Z + 1) → Fin (Y + 1) → ℤ := fun x k => Classical.choose (hy x k)
  have hcy : ∀ x k y, y ≤ Y → cz x y k = ∑ j : Fin (Y + 1), cy x k j * (y.choose j.1 : ℤ) :=
    fun x k y h => Classical.choose_spec (hy x k) y h
  have hx : ∀ j k, ∃ cx : Fin (X + 1) → ℤ, ∀ x ≤ X,
      cy x k j = ∑ i : Fin (X + 1), cx i * (x.choose i.1 : ℤ) :=
    fun j k => exists_binom_expansion_1d (fun x => cy x k j) X
  let cx : Fin (Y + 1) → Fin (Z + 1) → Fin (X + 1) → ℤ := fun j k => Classical.choose (hx j k)
  have hcx : ∀ j k x, x ≤ X → cy x k j = ∑ i : Fin (X + 1), cx j k i * (x.choose i.1 : ℤ) :=
    fun j k x h => Classical.choose_spec (hx j k) x h
  refine ⟨fun i j k => cx j k i, fun x hx' y hy' z hz' => ?_⟩
  rw [hcz x y z hz']
  simp_rw [hcy x _ y hy', hcx _ _ x hx', Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### 5. Universal two-row Pfaffian straightening relation (De Concini–Procesi Lemma 6.1) -/

/-- Build the permutation `Equiv.Perm (Fin M)` corresponding to a nodup list `L : List (Fin M)`
of length `M`. -/
@[expose] noncomputable def permOfList {M : ℕ} (L : List (Fin M)) (hL : L.length = M)
    (hnd : L.Nodup) : Equiv.Perm (Fin M) :=
  Equiv.ofBijective (fun i : Fin M => L[i.1]'(by omega))
    (Finite.injective_iff_bijective.1 fun i₁ i₂ h => by
      have hinj := List.nodup_iff_injective_getElem.1 hnd
      have := hinj (a₁ := ⟨i₁.1, by omega⟩) (a₂ := ⟨i₂.1, by omega⟩) h
      exact Fin.ext (by simpa using congrArg Fin.val this))

theorem permOfList_apply {M : ℕ} (L : List (Fin M)) (hL : L.length = M)
    (hnd : L.Nodup) (i : Fin M) :
    permOfList L hL hnd i = L[i.1]'(by omega) := rfl

/-- Helper: `pfaffBlockProd` for a 2-block list `[p, q]`. -/
theorem pfaffBlockProd_two {R : Type*} [CommRing R] {p q : ℕ}
    (π : Equiv.Perm (Fin (2 * (p + q))))
    (A : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R) :
    pfaffBlockProd [p, q] (by simp) π A =
      pfaffian p (A.submatrix (fun i : Fin (2 * p) => π ⟨i.1, by omega⟩)
        (fun i : Fin (2 * p) => π ⟨i.1, by omega⟩)) *
      pfaffian q (A.submatrix (fun i : Fin (2 * q) => π ⟨2 * p + i.1, by omega⟩)
        (fun i : Fin (2 * q) => π ⟨2 * p + i.1, by omega⟩)) := by
  simp only [pfaffBlockProd, mul_one]
  congr 1

/-- Helper: `pfaffBlockProd` equals the product of `pfaffList` on the corresponding slices of
`π`. -/
theorem pfaffBlockProd_eq_prod_pfaffList {R : Type*} [CommRing R] :
    ∀ (hs : List ℕ) {N : ℕ} (hsum : hs.sum = N)
      (π : Equiv.Perm (Fin (2 * N))) (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R),
      ∃ rows : List (List (Fin (2 * N))),
        rows.map List.length = hs.map (2 * ·) ∧
        pfaffBlockProd hs hsum π A = (rows.map (pfaffList A)).prod
  | [], N, hsum, _, _ => by
    simp only [List.sum_nil] at hsum; subst hsum
    exact ⟨[], rfl, by simp [pfaffBlockProd]⟩
  | h :: rest, N, hsum, π, A => by
    simp only [List.sum_cons] at hsum; subst hsum
    let Arest : Matrix (Fin (2 * rest.sum)) (Fin (2 * rest.sum)) R :=
      A.submatrix (fun i : Fin (2 * rest.sum) => π ⟨2 * h + i.1, by omega⟩)
        (fun i : Fin (2 * rest.sum) => π ⟨2 * h + i.1, by omega⟩)
    obtain ⟨rows', hlen', hprod'⟩ := pfaffBlockProd_eq_prod_pfaffList rest rfl 1 Arest
    let liftIdx : Fin (2 * rest.sum) → Fin (2 * (h + rest.sum)) :=
      fun i => π ⟨2 * h + i.1, by omega⟩
    let row0 : List (Fin (2 * (h + rest.sum))) :=
      (List.finRange (2 * h)).map fun i => π ⟨i.1, by omega⟩
    let rows : List (List (Fin (2 * (h + rest.sum)))) := row0 :: rows'.map (List.map liftIdx)
    refine ⟨rows, ?_, ?_⟩
    · simp only [rows, List.map_cons, List.map_map]
      congr 1
      · simp [row0]
      · simpa [Function.comp_def] using hlen'
    · simp only [pfaffBlockProd, rows, List.map_cons, List.prod_cons, List.map_map]
      congr 1
      · rw [pfaffList_of_even (k := h) A row0 (by simp [row0])]
        congr 1; ext i j; simp [row0, Matrix.submatrix_apply]
      · rw [hprod']
        congr 1
        refine List.map_congr_left fun r _ => ?_
        simp only [Function.comp_apply]
        by_cases hev : r.length % 2 = 0
        · obtain ⟨t, ht⟩ : ∃ t, r.length = 2 * t := ⟨r.length / 2, by omega⟩
          rw [pfaffList_of_even (k := t) Arest r ht,
            pfaffList_of_even (k := t) A (r.map liftIdx) (by simp [ht])]
          congr 1; ext i j; simp [Arest, liftIdx, Matrix.submatrix_apply]
        · simp [pfaffList_def, hev]


end Papers.arxiv_2112_00792
