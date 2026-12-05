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

public import Papers.arxiv_2112_00792.Pfaffian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# List-Indexed Pfaffians and Canonical Perfect Matchings

This module develops list-indexed Pfaffians, vanishing on repeated indices, and the expansion of
`pfaffian n A` as the signed sum over canonical perfect matchings of `Fin (2 * n)` over every
commutative ring `R` (including characteristic `2`).
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-! ### 1. Vanishing on repeated indices and list-indexed Pfaffians -/

/-- Over EVERY commutative ring `R` (including characteristic `2`), if `f : Fin (2 * n) → Fin m`
is not injective, then `pfaffian n (A.submatrix f f) = 0` for any alternating matrix `A`. -/
theorem pfaffian_eq_zero_of_dup {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : IsAlternating A)
    {f : Fin (2 * n) → Fin m} {a b : Fin (2 * n)} (hab : a ≠ b) (hfab : f a = f b) :
    pfaffian n (A.submatrix f f) = 0 := by
  let Rpoly := MvPolynomial (StrictUpper m) ℤ
  let A_u := genericSkewMatrix ℤ m
  have hAu : IsAlternating (A_u.submatrix f f) :=
    isAlternating_submatrix (genericSkewMatrix_isAlternating ℤ m) f
  have hswap_eq : (A_u.submatrix f f).submatrix (Equiv.swap a b) (Equiv.swap a b) =
      A_u.submatrix f f := by
    ext u v
    have hfsw : ∀ x : Fin (2 * n), f (Equiv.swap a b x) = f x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hfab]
      · by_cases hxb : x = b
        · subst hxb; simp [hfab]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    simp [Matrix.submatrix_apply, hfsw]
  have hpoly0 : pfaffian n (A_u.submatrix f f) = 0 := by
    have hneg := pfaffian_swap hAu hab
    rw [hswap_eq] at hneg
    have h2 : (2 : Rpoly) * pfaffian n (A_u.submatrix f f) = 0 := by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 hneg
    have h2ne : (2 : Rpoly) ≠ 0 := by
      intro h
      have hC : MvPolynomial.C (2 : ℤ) = (0 : Rpoly) := by simpa using h
      have : (2 : ℤ) = 0 := MvPolynomial.C_injective (StrictUpper m) ℤ (by simpa using hC)
      omega
    exact (mul_eq_zero.1 h2).resolve_left h2ne
  let ev : Rpoly →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : StrictUpper m => A p.1.1 p.1.2)
  have hres := congrArg ev hpoly0
  rw [map_zero, ← pfaffian_mapMatrix ev] at hres
  have hsub : ev.mapMatrix (A_u.submatrix f f) = A.submatrix f f := by
    ext u v
    have hmat := congrFun (congrFun (mapMatrix_eval_genericSkewMatrix hA) (f u)) (f v)
    simp only [RingHom.mapMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply, ev, A_u]
    exact hmat
  rw [hsub] at hres
  exact hres

/-- List-indexed Pfaffian: for a list `r : List (Fin m)` of even length `2 * h`,
`pfaffList A r = pfaffian (r.length / 2) (A.submatrix idx idx)` (and `0` if length is odd). -/
@[expose] def pfaffList {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (r : List (Fin m)) : R :=
  if h : r.length % 2 = 0 then
    pfaffian (r.length / 2)
      (A.submatrix (fun i : Fin (2 * (r.length / 2)) => r[i.1]'(by omega))
        (fun i : Fin (2 * (r.length / 2)) => r[i.1]'(by omega)))
  else 0

theorem pfaffList_def {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (r : List (Fin m)) :
    pfaffList A r =
      if h : r.length % 2 = 0 then
        pfaffian (r.length / 2)
          (A.submatrix (fun i : Fin (2 * (r.length / 2)) => r[i.1]'(by omega))
            (fun i : Fin (2 * (r.length / 2)) => r[i.1]'(by omega)))
      else 0 := rfl

theorem pfaffList_nil {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    pfaffList A [] = 1 := by
  simp [pfaffList, pfaffian_zero_size]

theorem pfaffList_pair {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (a b : Fin m) : pfaffList A [a, b] = A a b := by
  simp [pfaffList, pfaffian_zero_size, pfaffian_succ]

theorem pfaffList_of_even {R : Type*} [CommRing R] {m k : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (r : List (Fin m)) (hr : r.length = 2 * k) :
    pfaffList A r =
      pfaffian k (A.submatrix (fun i : Fin (2 * k) => r[i.1]'(by omega))
        (fun i : Fin (2 * k) => r[i.1]'(by omega))) := by
  have hev : r.length % 2 = 0 := by omega
  have hdiv : r.length / 2 = k := by omega
  simp only [pfaffList, hev, ↓reduceDIte]
  suffices h : ∀ (k' : ℕ) (hk' : k' = k) (hr' : r.length = 2 * k'),
      pfaffian k' (A.submatrix (fun i : Fin (2 * k') => r[i.1]'(by omega))
        (fun i : Fin (2 * k') => r[i.1]'(by omega))) =
      pfaffian k (A.submatrix (fun i : Fin (2 * k) => r[i.1]'(by omega))
        (fun i : Fin (2 * k) => r[i.1]'(by omega))) from h (r.length / 2) hdiv (by omega)
  rintro _ rfl _
  rfl

theorem pfaffList_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (φ : R →+* S)
    (A : Matrix (Fin m) (Fin m) R) (r : List (Fin m)) :
    pfaffList (A.map φ) r = φ (pfaffList A r) := by
  unfold pfaffList
  split_ifs with h
  · rw [← pfaffian_map φ]; rfl
  · simp

theorem pfaffList_eq_zero_of_not_nodup {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : IsAlternating A) {r : List (Fin m)} (hnd : ¬r.Nodup) :
    pfaffList A r = 0 := by
  unfold pfaffList
  split_ifs with hev
  · rw [List.nodup_iff_injective_getElem] at hnd
    simp only [Function.Injective, not_forall] at hnd
    obtain ⟨i, j, hget, hne⟩ := hnd
    exact pfaffian_eq_zero_of_dup hA
      (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩)
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hget
  · rfl

/-- Helper: any `List.Perm l₁ l₂` between lists of length `L` is realized by a permutation
`σ : Equiv.Perm (Fin L)` with `l₁[i] = l₂[σ i]`. -/
theorem exists_perm_of_list_perm {α : Type*} {L : ℕ} {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.length = L) (h₂ : l₂.length = L) :
    ∃ σ : Equiv.Perm (Fin L), ∀ i : Fin L, l₁[i.1]'(by omega) = l₂[(σ i).1]'(by omega) := by
  induction hp generalizing L with
  | nil => subst h₁; exact ⟨1, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    cases L with
    | zero => simp at h₁
    | succ L' =>
      obtain ⟨τ, hτ⟩ := ih (by simpa using h₁) (by simpa using h₂)
      let σ : Equiv.Perm (Fin (L' + 1)) :=
        { toFun := Fin.cases 0 (fun j => (τ j).succ)
          invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
          left_inv := fun i => by
            cases i using Fin.cases with
            | zero => simp
            | succ j => simp
          right_inv := fun i => by
            cases i using Fin.cases with
            | zero => simp
            | succ j => simp }
      refine ⟨σ, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simp [σ]
      | succ j => simpa [σ] using hτ j
  | swap x y l =>
    cases L with
    | zero => simp at h₁
    | succ L₁ =>
      cases L₁ with
      | zero => simp at h₁
      | succ L₂ =>
        refine ⟨Equiv.swap 0 1, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          cases j using Fin.cases with
          | zero => simp
          | succ k =>
            have hk0 : k.succ.succ ≠ (0 : Fin (L₂ + 2)) := Fin.succ_ne_zero _
            have hk1 : k.succ.succ ≠ (1 : Fin (L₂ + 2)) := fun h =>
              Fin.succ_ne_zero _ (Fin.succ_inj.1 h)
            simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have hmid : _ = L := hp₁.length_eq.symm.trans h₁
    obtain ⟨σ₁, hσ₁⟩ := ih₁ h₁ hmid
    obtain ⟨σ₂, hσ₂⟩ := ih₂ hmid h₂
    refine ⟨σ₂ * σ₁, fun i => ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (hσ₁ i).trans (hσ₂ (σ₁ i))

/-- Permuting a list multiplies `pfaffList A` by a sign `s : ℤˣ`. -/
theorem pfaffList_perm {R : Type*} [CommRing R] {m : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : IsAlternating A) {r₁ r₂ : List (Fin m)} (hp : r₁.Perm r₂) :
    ∃ s : ℤˣ, pfaffList A r₁ = ((s : ℤ) : R) * pfaffList A r₂ := by
  by_cases hev : r₁.length % 2 = 0
  · have hlen : r₁.length = r₂.length := hp.length_eq
    obtain ⟨k, hk⟩ : ∃ k, r₁.length = 2 * k := ⟨r₁.length / 2, by omega⟩
    have hk₂ : r₂.length = 2 * k := by omega
    rw [pfaffList_of_even A r₁ hk, pfaffList_of_even A r₂ hk₂]
    obtain ⟨σ, hσ⟩ := exists_perm_of_list_perm hp hk hk₂
    refine ⟨Equiv.Perm.sign σ, ?_⟩
    have hmat : A.submatrix (fun i : Fin (2 * k) => r₁[i.1]'(by omega))
        (fun i : Fin (2 * k) => r₁[i.1]'(by omega)) =
        (A.submatrix (fun i : Fin (2 * k) => r₂[i.1]'(by omega))
          (fun i : Fin (2 * k) => r₂[i.1]'(by omega))).submatrix σ σ := by
      ext u v; simp [Matrix.submatrix_apply, hσ]
    rw [hmat, pfaffian_submatrix_perm (isAlternating_submatrix hA _) σ]
  · have hlen : r₁.length = r₂.length := hp.length_eq
    have hev₂ : ¬r₂.length % 2 = 0 := by omega
    refine ⟨1, ?_⟩
    simp [pfaffList, hev, hev₂]

/-! ### 2. Canonical perfect matchings and `pfaffian_eq_sum_matchings` -/

/-- A permutation `σ : Equiv.Perm (Fin (2 * n))` represents a *canonical perfect matching* if each
pair is oriented `σ(2t) < σ(2t + 1)` and left endpoints increase `σ(0) < σ(2) < ... < σ(2n - 2)`. -/
@[expose] def IsCanonicalMatching {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ t : Fin n, σ ⟨2 * t.1, by omega⟩ < σ ⟨2 * t.1 + 1, by omega⟩) ∧
  (∀ t₁ t₂ : Fin n, t₁ < t₂ → σ ⟨2 * t₁.1, by omega⟩ < σ ⟨2 * t₂.1, by omega⟩)

instance instDecidablePredIsCanonicalMatching (n : ℕ) :
    DecidablePred (@IsCanonicalMatching n) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- Weight `∏ t : Fin n, A (σ (2t)) (σ (2t + 1))` of a permutation viewed as paired entries. -/
@[expose] def matchingProd {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (σ : Equiv.Perm (Fin (2 * n))) : R :=
  ∏ t : Fin n, A (σ ⟨2 * t.1, by omega⟩) (σ ⟨2 * t.1 + 1, by omega⟩)

theorem matchingProd_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (σ : Equiv.Perm (Fin (2 * n))) :
    matchingProd A σ =
      ∏ t : Fin n, A (σ ⟨2 * t.1, by omega⟩) (σ ⟨2 * t.1 + 1, by omega⟩) := rfl

/-- Helper: cyclic shift fixing `0`, sending `1 ↦ k.succ`, and sending `deleteZeroAnd 0 i`
to `deleteZeroAnd k i`. Its sign is `(-1)^k`. -/
private def moveToOne {n : ℕ} (k : Fin (2 * n + 1)) : Equiv.Perm (Fin (2 * (n + 1))) :=
  { toFun := fun x =>
      if x = 0 then 0
      else if x.1 = 1 then k.succ
      else if h : x.1 ≤ k.1 + 1 then ⟨x.1 - 1, by omega⟩
      else x
    invFun := fun y =>
      if y = 0 then 0
      else if y = k.succ then 1
      else if h : y.1 ≤ k.1 then ⟨y.1 + 1, by omega⟩
      else y
    left_inv := fun x => by
      have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxpos : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h => hx0 (Fin.ext h); omega
        by_cases hx1 : x.1 = 1
        · have hx1' : x = 1 := Fin.ext (by omega)
          subst hx1'
          have h10 : (1 : Fin (2 * (n + 1))) ≠ 0 := by
            intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1v] at this; omega
          simp only [h10, h1v, ↓reduceIte, Fin.succ_ne_zero]
        · by_cases hxk : x.1 ≤ k.1 + 1
          · have hne0 : (⟨x.1 - 1, by omega⟩ : Fin (2 * (n + 1))) ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hnek : (⟨x.1 - 1, by omega⟩ : Fin (2 * (n + 1))) ≠ k.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hle : (⟨x.1 - 1, by omega⟩ : Fin (2 * (n + 1))).1 ≤ k.1 := by dsimp; omega
            simp only [hx0, hx1, hxk, ↓reduceIte, ↓reduceDIte, hne0, hnek, hle]
            apply Fin.ext; dsimp; omega
          · have hnek : x ≠ k.succ := by intro h; subst h; simp at hxk
            have hnotle : ¬x.1 ≤ k.1 := by omega
            simp [hx0, hx1, hxk, hnek, hnotle]
    right_inv := fun y => by
      have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hypos : 1 ≤ y.1 := by have : y.1 ≠ 0 := fun h => hy0 (Fin.ext h); omega
        by_cases hyk : y = k.succ
        · subst hyk
          have h01 : (1 : Fin (2 * (n + 1))) ≠ 0 := by
            intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1v] at this; omega
          simp only [Fin.succ_ne_zero, ↓reduceIte, h01, h1v]
        · by_cases hyle : y.1 ≤ k.1
          · have hne0 : (⟨y.1 + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp at this
            have hne1 : ¬(⟨y.1 + 1, by omega⟩ : Fin (2 * (n + 1))).1 = 1 := by dsimp; omega
            have hle1 : (⟨y.1 + 1, by omega⟩ : Fin (2 * (n + 1))).1 ≤ k.1 + 1 := by dsimp; omega
            simp only [hy0, hyk, hyle, ↓reduceIte, ↓reduceDIte, hne0, hne1, hle1]
            apply Fin.ext; rfl
          · have hygt : k.1 + 1 < y.1 := by
              have hne : y.1 ≠ k.1 + 1 := fun h => hyk (Fin.ext (by simp [h]))
              omega
            have hne1 : ¬y.1 = 1 := by omega
            have hnotle : ¬y.1 ≤ k.1 + 1 := by omega
            simp [hy0, hyk, hyle, hne1, hnotle] }

private theorem moveToOne_zero {n : ℕ} (k : Fin (2 * n + 1)) : moveToOne k 0 = 0 := by
  simp [moveToOne]

private theorem moveToOne_one {n : ℕ} (k : Fin (2 * n + 1)) : moveToOne k 1 = k.succ := by
  have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Fin (2 * (n + 1))) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1v] at this; omega
  simp only [moveToOne, Equiv.coe_fn_mk, h10, h1v, ↓reduceIte]

private theorem moveToOne_deleteZeroAnd {n : ℕ} (k : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    moveToOne k (deleteZeroAnd 0 i) = deleteZeroAnd k i := by
  let x := deleteZeroAnd (0 : Fin (2 * n + 1)) i
  have hv : x.1 = i.1 + 2 := by simp [x, deleteZeroAnd_def, Fin.succAbove]
  have hne0 : x ≠ 0 := deleteZeroAnd_ne_zero _ _
  have hne1 : ¬x.1 = 1 := by omega
  change moveToOne k x = deleteZeroAnd k i
  apply Fin.ext
  simp only [moveToOne, Equiv.coe_fn_mk, hne0, hne1, ↓reduceIte]
  by_cases hik : i.castSucc < k
  · have hle : x.1 ≤ k.1 + 1 := by simp only [Fin.lt_def, Fin.val_castSucc] at hik; omega
    simp only [hle, ↓reduceDIte]
    simp only [deleteZeroAnd_def, Fin.succAbove, hik, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
    omega
  · have hle : ¬x.1 ≤ k.1 + 1 := by simp only [Fin.lt_def, Fin.val_castSucc] at hik; omega
    simp only [hle, ↓reduceDIte]
    simp only [deleteZeroAnd_def, Fin.succAbove, hik, ↓reduceIte, Fin.val_succ]
    omega

private theorem sign_moveToOne {n : ℕ} (k : Fin (2 * n + 1)) :
    Equiv.Perm.sign (moveToOne k) = (-1 : ℤˣ) ^ k.1 := by
  suffices h : ∀ (r : ℕ) (hr : r < 2 * n + 1),
      Equiv.Perm.sign (moveToOne (n := n) ⟨r, hr⟩) = (-1 : ℤˣ) ^ r from h k.1 k.2
  intro r
  induction r with
  | zero =>
    intro hr
    have hid : moveToOne (n := n) ⟨0, hr⟩ = 1 := by
      apply Equiv.ext; intro x
      by_cases hx0 : x = 0
      · subst hx0; simp [moveToOne]
      · by_cases hx1 : x.1 = 1
        · have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          have hx1' : x = 1 := Fin.ext (by omega)
          subst hx1'; rw [moveToOne_one]; apply Fin.ext
          rw [Equiv.Perm.coe_one, id_eq, Fin.val_succ, h1v]
        · have hnot : ¬x.1 ≤ 0 + 1 := by
            have : x.1 ≠ 0 := fun h => hx0 (Fin.ext h); omega
          simp [moveToOne, hx0, hx1, hnot]
    rw [hid, map_one, pow_zero]
  | succ r ih =>
    intro hr
    have hcomp : moveToOne (n := n) ⟨r + 1, hr⟩ =
        Equiv.swap ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩ * moveToOne (n := n) ⟨r, by omega⟩ := by
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hx0 : x = 0
      · subst hx0
        have h1 : (0 : Fin (2 * (n + 1))) ≠ ⟨r + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have h2 : (0 : Fin (2 * (n + 1))) ≠ ⟨r + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [moveToOne_zero, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · by_cases hx1 : x.1 = 1
        · have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          have hx1' : x = 1 := Fin.ext (by omega)
          subst hx1'
          rw [moveToOne_one, moveToOne_one]
          exact (Equiv.swap_apply_left (⟨r + 1, by omega⟩ : Fin (2 * (n + 1)))
            ⟨r + 2, by omega⟩).symm
        · have hx2 : 2 ≤ x.1 := by have : x.1 ≠ 0 := fun h => hx0 (Fin.ext h); omega
          by_cases hxr : x.1 ≤ r + 1
          · have hxr' : x.1 ≤ r + 1 + 1 := by omega
            have hne1 : (⟨x.1 - 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨r + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨x.1 - 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨r + 2, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [moveToOne, Equiv.coe_fn_mk, hx0, hx1, hxr, hxr', ↓reduceIte, ↓reduceDIte]
            exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
          · by_cases hxeq : x.1 = r + 2
            · have hxr' : x.1 ≤ r + 1 + 1 := by omega
              have hx_eq : x = ⟨r + 2, by omega⟩ := Fin.ext hxeq
              simp only [moveToOne, Equiv.coe_fn_mk, hx0, hx1, hxr, hxr', ↓reduceIte, ↓reduceDIte]
              rw [hx_eq, Equiv.swap_apply_right]
              apply Fin.ext; rfl
            · have hxr' : ¬x.1 ≤ r + 1 + 1 := by omega
              have hne1 : x ≠ ⟨r + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : x ≠ ⟨r + 2, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [moveToOne, Equiv.coe_fn_mk, hx0, hx1, hxr, hxr', ↓reduceIte, ↓reduceDIte]
              exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
    have hne : (⟨r + 1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨r + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [hcomp, map_mul, Equiv.Perm.sign_swap hne, ih (by omega), pow_succ']

/-- Helper: lift `τ : Equiv.Perm (Fin (2 * n))` to `Fin (2 * (n + 1))` fixing `0, 1` and
acting on `deleteZeroAnd 0 i`. Its sign equals `Equiv.Perm.sign τ`. -/
private def liftPerm2 {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * (n + 1))) :=
  { toFun := fun x =>
      if h : x.1 < 2 then x else deleteZeroAnd 0 (τ ⟨x.1 - 2, by omega⟩)
    invFun := fun y =>
      if h : y.1 < 2 then y else deleteZeroAnd 0 (τ.symm ⟨y.1 - 2, by omega⟩)
    left_inv := fun x => by
      by_cases hx : x.1 < 2
      · simp [hx]
      · have hge : ¬(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ ⟨x.1 - 2, by omega⟩)).1 < 2 := by
          simp [deleteZeroAnd_def, Fin.succAbove]
        have hsub : (⟨(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ ⟨x.1 - 2, by omega⟩)).1 - 2,
            by omega⟩ : Fin (2 * n)) = τ ⟨x.1 - 2, by omega⟩ := by
          apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]
        simp only [hx, ↓reduceDIte, hge, hsub, Equiv.symm_apply_apply]
        apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]; omega
    right_inv := fun y => by
      by_cases hy : y.1 < 2
      · simp [hy]
      · have hge : ¬(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ.symm ⟨y.1 - 2, by omega⟩)).1 < 2 := by
          simp [deleteZeroAnd_def, Fin.succAbove]
        have hsub : (⟨(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ.symm ⟨y.1 - 2, by omega⟩)).1 - 2,
            by omega⟩ : Fin (2 * n)) = τ.symm ⟨y.1 - 2, by omega⟩ := by
          apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]
        simp only [hy, ↓reduceDIte, hge, hsub, Equiv.apply_symm_apply]
        apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]; omega }

private theorem liftPerm2_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin (2 * n))) :
    liftPerm2 (τ₁ * τ₂) = liftPerm2 τ₁ * liftPerm2 τ₂ := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftPerm2, Equiv.coe_fn_mk]
  by_cases hx : x.1 < 2
  · simp [hx]
  · have hge : ¬(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ₂ ⟨x.1 - 2, by omega⟩)).1 < 2 := by
      simp [deleteZeroAnd_def, Fin.succAbove]
    have hsub : (⟨(deleteZeroAnd (0 : Fin (2 * n + 1)) (τ₂ ⟨x.1 - 2, by omega⟩)).1 - 2,
        by omega⟩ : Fin (2 * n)) = τ₂ ⟨x.1 - 2, by omega⟩ := by
      apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]
    simp [hx, hge, hsub]

private theorem sign_liftPerm2 {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (liftPerm2 τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftPerm2 (1 : Equiv.Perm (Fin (2 * n))) = 1 := by
      ext x; simp only [liftPerm2, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
      split_ifs with h
      · rfl
      · simp [deleteZeroAnd_def, Fin.succAbove]; omega
    simp [h1]
  | swap_mul τ a b hab ih =>
    rw [liftPerm2_mul, map_mul, map_mul, ih]
    congr 1
    have hsw : liftPerm2 (Equiv.swap a b) =
        Equiv.swap (deleteZeroAnd 0 a) (deleteZeroAnd 0 b) := by
      ext x
      by_cases hx : x.1 < 2
      · have hne1 : x ≠ deleteZeroAnd 0 a := by
          intro h; subst h; simp [deleteZeroAnd_def, Fin.succAbove] at hx
        have hne2 : x ≠ deleteZeroAnd 0 b := by
          intro h; subst h; simp [deleteZeroAnd_def, Fin.succAbove] at hx
        simp only [liftPerm2, Equiv.coe_fn_mk, hx, ↓reduceDIte,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · let y : Fin (2 * n) := ⟨x.1 - 2, by omega⟩
        have hxy : x = deleteZeroAnd 0 y := by
          apply Fin.ext; simp [y, deleteZeroAnd_def, Fin.succAbove]; omega
        rw [hxy]
        simp only [liftPerm2, Equiv.coe_fn_mk,
          show ¬(deleteZeroAnd (0 : Fin (2 * n + 1)) y).1 < 2 by
            simp [deleteZeroAnd_def, Fin.succAbove],
          ↓reduceDIte]
        have hy_eq : (⟨(deleteZeroAnd (0 : Fin (2 * n + 1)) y).1 - 2, by omega⟩ :
            Fin (2 * n)) = y := by
          apply Fin.ext; simp [deleteZeroAnd_def, Fin.succAbove]
        rw [hy_eq]
        by_cases hya : y = a
        · subst hya; simp
        · by_cases hyb : y = b
          · subst hyb; simp
          · have h1 : deleteZeroAnd 0 y ≠ deleteZeroAnd 0 a :=
              fun h => hya ((deleteZeroAnd_strictMono 0).injective h)
            have h2 : deleteZeroAnd 0 y ≠ deleteZeroAnd 0 b :=
              fun h => hyb ((deleteZeroAnd_strictMono 0).injective h)
            rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hab' : deleteZeroAnd (0 : Fin (2 * n + 1)) a ≠ deleteZeroAnd 0 b :=
      fun h => hab ((deleteZeroAnd_strictMono 0).injective h)
    rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']

/-- Combine `(k, τ)` into `moveToOne k * liftPerm2 τ` sending `0 ↦ 0`, `1 ↦ k.succ`,
`i + 2 ↦ deleteZeroAnd k (τ i)`. -/
private def embMatch {n : ℕ} (k : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) :=
  moveToOne k * liftPerm2 τ

private theorem embMatch_zero {n : ℕ} (k : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    embMatch k τ 0 = 0 := by
  simp [embMatch, liftPerm2, moveToOne_zero]

private theorem embMatch_one {n : ℕ} (k : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    embMatch k τ 1 = k.succ := by
  have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hlt : (1 : Fin (2 * (n + 1))).1 < 2 := by omega
  simp only [embMatch, Equiv.Perm.coe_mul, Function.comp_apply, liftPerm2, Equiv.coe_fn_mk, hlt,
    ↓reduceDIte, moveToOne_one]

private theorem embMatch_add2 {n : ℕ} (k : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n)))
    (i : Fin (2 * n)) :
    embMatch k τ ⟨i.1 + 2, by omega⟩ = deleteZeroAnd k (τ i) := by
  simp only [embMatch, Equiv.Perm.coe_mul, Function.comp_apply, liftPerm2, Equiv.coe_fn_mk,
    show ¬(i.1 + 2 < 2) by omega, ↓reduceDIte]
  have hi : (⟨i.1 + 2 - 2, by omega⟩ : Fin (2 * n)) = i := by apply Fin.ext; dsimp; omega
  rw [hi, moveToOne_deleteZeroAnd]

private theorem sign_embMatch {n : ℕ} (k : Fin (2 * n + 1)) (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (embMatch k τ) = (-1 : ℤˣ) ^ k.1 * Equiv.Perm.sign τ := by
  rw [embMatch, map_mul, sign_moveToOne, sign_liftPerm2]

/-- **Matching expansion of the Pfaffian**: over every commutative ring `R`, `pfaffian n A` equals
the signed sum of `matchingProd A σ` over all canonical perfect matchings `σ` of `Fin (2 * n)`. -/
theorem pfaffian_eq_sum_matchings {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      pfaffian n A =
        ∑ σ ∈ Finset.univ.filter IsCanonicalMatching,
          ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd A σ
  | 0, A => by
    have h1 : (Finset.univ.filter (@IsCanonicalMatching 0)) = {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact Fin.elim0 x
      · rintro rfl; exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    rw [h1]
    simp [pfaffian_zero_size, matchingProd]
  | n + 1, A => by
    rw [pfaffian_succ]
    have hstep : ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ k.1 * A 0 k.succ *
          pfaffian n (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k)) =
        ∑ k : Fin (2 * n + 1), ∑ τ ∈ Finset.univ.filter IsCanonicalMatching,
          ((Equiv.Perm.sign (embMatch k τ) : ℤ) : R) * matchingProd A (embMatch k τ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pfaffian_eq_sum_matchings n _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [sign_embMatch]
      have hprod : matchingProd A (embMatch k τ) =
          A 0 k.succ * matchingProd (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k)) τ := by
        unfold matchingProd
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · have h0 : (⟨2 * (0 : Fin (n + 1)).1, by omega⟩ : Fin (2 * (n + 1))) = 0 :=
            Fin.ext rfl
          have h1 : (⟨2 * (0 : Fin (n + 1)).1 + 1, by omega⟩ : Fin (2 * (n + 1))) = 1 :=
            Fin.ext (by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; simp)
          rw [h0, h1, embMatch_zero, embMatch_one]
        · refine Finset.prod_congr rfl fun t _ => ?_
          have he : (⟨2 * t.succ.1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * t.1 + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have ho : (⟨2 * t.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨(2 * t.1 + 1) + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [he, ho, embMatch_add2 k τ ⟨2 * t.1, by omega⟩,
            embMatch_add2 k τ ⟨2 * t.1 + 1, by omega⟩]
          rfl
      rw [hprod]
      push_cast
      ring
    rw [hstep, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => embMatch p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, τ⟩ hp
      have hτ : IsCanonicalMatching τ := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro t
        cases t using Fin.cases with
        | zero =>
          have h0 : (⟨2 * (0 : Fin (n + 1)).1, by omega⟩ : Fin (2 * (n + 1))) = 0 := Fin.ext rfl
          have h1 : (⟨2 * (0 : Fin (n + 1)).1 + 1, by omega⟩ : Fin (2 * (n + 1))) = 1 :=
            Fin.ext (by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; simp)
          rw [h0, h1, embMatch_zero, embMatch_one]
          exact Fin.succ_pos k
        | succ t =>
          have he : (⟨2 * t.succ.1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * t.1 + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have ho : (⟨2 * t.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨(2 * t.1 + 1) + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [he, ho, embMatch_add2 k τ ⟨2 * t.1, by omega⟩,
            embMatch_add2 k τ ⟨2 * t.1 + 1, by omega⟩]
          exact deleteZeroAnd_strictMono k (hτ.1 t)
      · intro t₁ t₂ hlt
        cases t₁ using Fin.cases with
        | zero =>
          cases t₂ using Fin.cases with
          | zero => exact absurd hlt (lt_irrefl _)
          | succ t₂ =>
            have h0 : (⟨2 * (0 : Fin (n + 1)).1, by omega⟩ : Fin (2 * (n + 1))) = 0 := Fin.ext rfl
            have he : (⟨2 * t₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
                ⟨2 * t₂.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [h0, he, embMatch_zero, embMatch_add2 k τ ⟨2 * t₂.1, by omega⟩]
            exact Fin.pos_of_ne_zero (deleteZeroAnd_ne_zero _ _)
        | succ t₁ =>
          cases t₂ using Fin.cases with
          | zero => exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
          | succ t₂ =>
            have he₁ : (⟨2 * t₁.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
                ⟨2 * t₁.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
            have he₂ : (⟨2 * t₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
                ⟨2 * t₂.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [he₁, he₂, embMatch_add2 k τ ⟨2 * t₁.1, by omega⟩,
              embMatch_add2 k τ ⟨2 * t₂.1, by omega⟩]
            exact deleteZeroAnd_strictMono k (hτ.2 t₁ t₂ (Fin.succ_lt_succ_iff.1 hlt))
    · rintro ⟨k₁, τ₁⟩ _ ⟨k₂, τ₂⟩ _ h
      have hk : k₁ = k₂ := by
        have := congrArg (fun σ : Equiv.Perm (Fin (2 * (n + 1))) => σ 1) h
        rw [embMatch_one, embMatch_one] at this
        exact Fin.succ_inj.1 this
      subst hk
      have hτ : τ₁ = τ₂ := by
        ext i
        have := congrArg (fun σ : Equiv.Perm (Fin (2 * (n + 1))) => σ ⟨i.1 + 2, by omega⟩) h
        rw [embMatch_add2, embMatch_add2] at this
        exact congrArg Fin.val ((deleteZeroAnd_strictMono k₁).injective this)
      exact Prod.ext rfl hτ
    · intro σ hσ
      have hcan : IsCanonicalMatching σ := (Finset.mem_filter.1 hσ).2
      -- Prove `σ 0 = 0` because `σ 0` is strictly less than every other `σ j`.
      have hσ0 : σ 0 = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := σ.surjective 0
        have hj0 : j ≠ 0 := fun h => hne (h ▸ hj)
        have hlt : σ 0 < σ j := by
          let t : Fin (n + 1) := ⟨j.1 / 2, by omega⟩
          have h0 : (⟨2 * (0 : Fin (n + 1)).1, by omega⟩ : Fin (2 * (n + 1))) = 0 := Fin.ext rfl
          by_cases hev : j.1 % 2 = 0
          · have hje : j = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hj0v : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            have ht0 : (0 : Fin (n + 1)) < t := by
              have : t.1 ≠ 0 := by dsimp [t]; omega
              exact Fin.pos_of_ne_zero (fun h => this (congrArg Fin.val h))
            rw [← h0, hje]; exact hcan.2 0 t ht0
          · have hjo : j = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            rw [hjo]
            by_cases ht0 : t = 0
            · have h1eq : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
                  ⟨2 * (0 : Fin (n + 1)).1 + 1, by omega⟩ := Fin.ext (by dsimp; rw [ht0]; rfl)
              rw [h1eq, ← h0]; exact hcan.1 0
            · have hpos : (0 : Fin (n + 1)) < t := Fin.pos_of_ne_zero ht0
              exact lt_trans (by rw [← h0]; exact hcan.2 0 t hpos) (hcan.1 t)
        rw [hj] at hlt
        exact not_lt_of_ge (Fin.zero_le _) hlt
      have hσ1_ne : σ 1 ≠ 0 := by
        intro h; have := σ.injective (h.trans hσ0.symm)
        have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have := congrArg Fin.val this; rw [h1v, Fin.val_zero] at this; omega
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hσ1_ne
      -- Every `i : Fin (2 * n)` maps via `σ ⟨i + 2, _⟩` to `deleteZeroAnd k (f i)`.
      have hne0k : ∀ i : Fin (2 * n),
          σ ⟨i.1 + 2, by omega⟩ ≠ 0 ∧ σ ⟨i.1 + 2, by omega⟩ ≠ k.succ := by
        intro i
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrArg Fin.val (σ.injective (h.trans hσ0.symm)); simp at this
        · have := congrArg Fin.val (σ.injective (h.trans hk))
          have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          rw [h1v] at this; simp at this
      have hrange : ∀ x : Fin (2 * (n + 1)), x ≠ 0 → x ≠ k.succ →
          ∃ y : Fin (2 * n), deleteZeroAnd k y = x := by
        intro x hx0 hxk
        obtain ⟨u, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx0
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (fun h => hxk (congrArg Fin.succ h))
        exact ⟨y, rfl⟩
      -- Construct `τ : Equiv.Perm (Fin (2 * n))` as `Equiv.ofBijective`!
      let f : Fin (2 * n) → Fin (2 * n) := fun i =>
        Classical.choose (hrange (σ ⟨i.1 + 2, by omega⟩) (hne0k i).1 (hne0k i).2)
      have hf : ∀ i : Fin (2 * n), deleteZeroAnd k (f i) = σ ⟨i.1 + 2, by omega⟩ := fun i =>
        Classical.choose_spec (hrange (σ ⟨i.1 + 2, by omega⟩) (hne0k i).1 (hne0k i).2)
      have hfinj : Function.Injective f := by
        intro i₁ i₂ h
        have h1 : σ ⟨i₁.1 + 2, by omega⟩ = σ ⟨i₂.1 + 2, by omega⟩ := by
          rw [← hf i₁, ← hf i₂, h]
        have h2 := congrArg Fin.val (σ.injective h1)
        exact Fin.ext (by dsimp at h2; omega)
      let τ : Equiv.Perm (Fin (2 * n)) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
      have hτ_can : IsCanonicalMatching τ := by
        constructor
        · intro t
          have h1 := hcan.1 t.succ
          have he : (⟨2 * t.succ.1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * t.1 + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have ho : (⟨2 * t.succ.1 + 1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨(2 * t.1 + 1) + 2, by omega⟩ := Fin.ext (by simp; omega)
          rw [he, ho, ← hf ⟨2 * t.1, by omega⟩, ← hf ⟨2 * t.1 + 1, by omega⟩] at h1
          exact (deleteZeroAnd_strictMono k).lt_iff_lt.1 h1
        · intro t₁ t₂ hlt
          have h1 := hcan.2 t₁.succ t₂.succ (Fin.succ_lt_succ_iff.2 hlt)
          have he₁ : (⟨2 * t₁.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨2 * t₁.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
          have he₂ : (⟨2 * t₂.succ.1, by omega⟩ : Fin (2 * (n + 1))) =
              ⟨2 * t₂.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
          rw [he₁, he₂, ← hf ⟨2 * t₁.1, by omega⟩, ← hf ⟨2 * t₂.1, by omega⟩] at h1
          exact (deleteZeroAnd_strictMono k).lt_iff_lt.1 h1
      refine ⟨(k, τ), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ_can⟩⟩, ?_⟩
      ext x
      by_cases hx0 : x = 0
      · subst hx0; rw [embMatch_zero, hσ0]
      · by_cases hx1 : x = 1
        · subst hx1; rw [embMatch_one, hk]
        · have hx2 : 2 ≤ x.1 := by
            have h1v : (1 : Fin (2 * (n + 1))).1 = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            have : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
            have : x.1 ≠ 1 := fun h => hx1 (Fin.ext (by omega))
            omega
          have hxeq : x = ⟨(⟨x.1 - 2, by omega⟩ : Fin (2 * n)).1 + 2, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hxeq, embMatch_add2]
          change (deleteZeroAnd k (f ⟨x.1 - 2, by omega⟩)).1 = _
          rw [hf]
    · intro _ _; rfl


end Papers.arxiv_2112_00792
