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

public import Papers.arxiv_2112_00792.LayeredABP
public import Papers.arxiv_2112_00792.PfaffianABP
public import Papers.arxiv_2112_00792.PfaffianIdeal

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projecting Pfaffian Ideal Elements to ABPs and Pfaffians

This module formalizes Section 4.2 of Andrews and Forbes (arXiv:2112.00792):

* `subpfaff_to_subdet` (**Lemma `lem:subpfaff to subdet`**): for any `n × n` matrix `A`, the
  interleaved `2n × 2n` alternating matrix `interleavedBlockSkew A` satisfies
  `Pf(M_{[2k], [2k]}) = det(A_{[k], [k]})` for all `k ≤ n` (with exact sign `+1`!).
* `pfaff_to_small_abp_exact` and `pfaff_to_small_abp` (**Theorem `thm:pfaff to small abp`**):
  for any nonzero `f ∈ pfaffianIdeal F m r` and approximate oracle `h(X, δ) = f(X) + O(δ)`, any
  polynomial `g` in the border of `r`-vertex layered ABPs admits a depth-three single-`h`-oracle
  border circuit computing `g` (in characteristic `0`) or `g ^ (p^k)` (in characteristic `p > 0`).
* `proj_to_pfaff` (**Corollary `cor:proj to pfaff`**): combining `pfaff_to_small_abp` with the
  `O(t^3)`-vertex MSV04 layered ABP for the Pfaffian (`pfaffian_layeredABP`), if `2 * t^3 + 2 ≤ r`
  then `Pf_t` (or `Pf_t ^ (p^k)`) reduces to a depth-three single-`h`-oracle border circuit.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix Cslib.Circuits.Arithmetic
open scoped BigOperators Matrix LaurentSeries LaurentPolynomial

section SubPfaffToSubDet

/-! ### Lemma `lem:subpfaff to subdet`: Interleaved Block Skew Matrix -/

/-- Interleaving permutation on `Fin (2 * n)` sending `2i ↦ i` and `2i + 1 ↦ n + i`. -/
@[expose] def interleavePerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun i :=
    if h : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩
    else ⟨n + i.1 / 2, by omega⟩
  invFun j :=
    if h : j.1 < n then ⟨2 * j.1, by omega⟩
    else ⟨2 * (j.1 - n) + 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte]
      have hlt : i.1 / 2 < n := by omega
      simp only [hlt, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
      have hge : ¬(n + i.1 / 2 < n) := by omega
      simp only [hge, ↓reduceDIte]; omega
  right_inv j := by
    ext; dsimp only
    by_cases h : j.1 < n
    · simp only [h, ↓reduceDIte]
      have hev : (2 * j.1) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]
      have hodd : ¬((2 * (j.1 - n) + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceDIte]; omega

/-- Embed a permutation of `Fin (2 * n)` into `Fin (2 * (n + 1))` fixing the last two indices. -/
private def liftPermTwo {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * (n + 1))) where
  toFun i := if h : i.1 < 2 * n then ⟨(σ ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 2 * n then ⟨(σ.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    ext; dsimp only
    by_cases h : i.1 < 2 * n
    · have hlt : (σ ⟨i.1, h⟩).1 < 2 * n := (σ ⟨i.1, h⟩).2
      simp only [h, hlt, ↓reduceDIte]
      have := σ.symm_apply_apply ⟨i.1, h⟩
      exact congrArg Fin.val this
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    ext; dsimp only
    by_cases h : i.1 < 2 * n
    · have hlt : (σ.symm ⟨i.1, h⟩).1 < 2 * n := (σ.symm ⟨i.1, h⟩).2
      simp only [h, hlt, ↓reduceDIte]
      have := σ.apply_symm_apply ⟨i.1, h⟩
      exact congrArg Fin.val this
    · simp only [h, ↓reduceDIte]

private theorem sign_liftPermTwo {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign (liftPermTwo σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftPermTwo (1 : Equiv.Perm (Fin (2 * n))) = 1 := by
      ext i; simp only [liftPermTwo, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      split_ifs <;> rfl
    rw [h1, map_one, map_one]
  | swap_mul σ a b hab ih =>
    let a' : Fin (2 * (n + 1)) := ⟨a.1, by omega⟩
    let b' : Fin (2 * (n + 1)) := ⟨b.1, by omega⟩
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))
    have hmul : liftPermTwo (Equiv.swap a b * σ) = Equiv.swap a' b' * liftPermTwo σ := by
      ext i
      simp only [liftPermTwo, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
      by_cases hi : i.1 < 2 * n
      · simp only [hi, ↓reduceDIte]
        set y : Fin (2 * n) := σ ⟨i.1, hi⟩
        set y' : Fin (2 * (n + 1)) := ⟨y.1, by omega⟩
        change (Equiv.swap a b y).1 = (Equiv.swap a' b' y').1
        by_cases h1 : y = a
        · have h1' : y' = a' := Fin.ext (by simp [y', a', h1])
          rw [h1, h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : y = b
          · have h2' : y' = b' := Fin.ext (by simp [y', b', h2])
            rw [h2, h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1' : y' ≠ a' := fun h => h1 (Fin.ext (by simpa [y', a'] using congrArg Fin.val h))
            have h2' : y' ≠ b' := fun h => h2 (Fin.ext (by simpa [y', b'] using congrArg Fin.val h))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      · simp only [hi, ↓reduceDIte]
        have h1' : i ≠ a' := fun h => hi (by rw [h]; exact a.2)
        have h2' : i ≠ b' := fun h => hi (by rw [h]; exact b.2)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hmul, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab', ih]

/-- Product of `k` adjacent swaps shifting `[a, a + k)` up by `1` and sending `a + k ↦ a`. -/
private def cycleDown {M : ℕ} : (a k : ℕ) → a + k < M → Equiv.Perm (Fin M)
  | _, 0, _ => 1
  | a, k + 1, h =>
    Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ * cycleDown (a + 1) k (by omega)

private theorem sign_cycleDown {M : ℕ} : ∀ (a k : ℕ) (h : a + k < M),
    Equiv.Perm.sign (cycleDown a k h) = (-1 : ℤˣ) ^ k
  | _, 0, _ => by simp [cycleDown]
  | a, k + 1, h => by
    rw [cycleDown, map_mul, sign_cycleDown (a + 1) k (by omega)]
    have hne : (⟨a, by omega⟩ : Fin M) ≠ ⟨a + 1, by omega⟩ := fun hc => by
      have := congrArg Fin.val hc; dsimp only at this; omega
    rw [Equiv.Perm.sign_swap hne, pow_succ']

private theorem cycleDown_apply {M : ℕ} : ∀ (a k : ℕ) (h : a + k < M) (x : Fin M),
    (cycleDown a k h x).1 =
      if x.1 = a + k then a
      else if a ≤ x.1 ∧ x.1 < a + k then x.1 + 1
      else x.1
  | a, 0, _, x => by
    simp only [cycleDown, Equiv.Perm.one_apply, add_zero]
    split_ifs <;> omega
  | a, k + 1, h, x => by
    rw [cycleDown, Equiv.Perm.mul_apply]
    have ih := cycleDown_apply (a + 1) k (by omega) x
    by_cases hx1 : x.1 = a + (k + 1)
    · have hrec : cycleDown (a + 1) k (by omega) x = ⟨a + 1, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [ih]; split_ifs <;> omega
      rw [hrec, Equiv.swap_apply_right]
      simp [hx1]
    · by_cases hx2 : x.1 = a
      · have hrec : cycleDown (a + 1) k (by omega) x = ⟨a, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [ih]; split_ifs <;> omega
        rw [hrec, Equiv.swap_apply_left]
        simp [hx2]
      · have hne1 : cycleDown (a + 1) k (by omega) x ≠ ⟨a, by omega⟩ := by
          intro hc; have hv := congrArg Fin.val hc
          dsimp only at hv; rw [ih] at hv; split_ifs at hv <;> omega
        have hne2 : cycleDown (a + 1) k (by omega) x ≠ ⟨a + 1, by omega⟩ := by
          intro hc; have hv := congrArg Fin.val hc
          dsimp only at hv; rw [ih] at hv; split_ifs at hv <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih]
        split_ifs <;> omega

/-- Exact sign of the interleaving permutation: `sign (interleavePerm n) = (-1)^(n.choose 2)`. -/
theorem sign_interleavePerm (n : ℕ) :
    Equiv.Perm.sign (interleavePerm n) = (-1 : ℤˣ) ^ (n.choose 2) := by
  induction n with
  | zero =>
    have h1 : interleavePerm 0 = 1 := by
      ext i; exact Fin.elim0 (finCongr (by omega) i)
    rw [h1]; simp
  | succ n ih =>
    have hfact : interleavePerm (n + 1) =
        cycleDown n n (by omega) * liftPermTwo (interleavePerm n) := by
      ext i
      rw [Equiv.Perm.mul_apply, cycleDown_apply]
      simp only [interleavePerm, liftPermTwo, Equiv.coe_fn_mk]
      by_cases hi : i.1 < 2 * n
      · simp only [hi, ↓reduceDIte]
        by_cases hev : i.1 % 2 = 0
        · simp only [hev, ↓reduceDIte]; split_ifs <;> omega
        · simp only [hev, ↓reduceDIte]; split_ifs <;> omega
      · simp only [hi, ↓reduceDIte]
        by_cases hev : i.1 % 2 = 0
        · simp only [hev, ↓reduceDIte]; split_ifs <;> omega
        · simp only [hev, ↓reduceDIte]; split_ifs <;> omega
    rw [hfact, map_mul, sign_cycleDown, sign_liftPermTwo, ih, ← pow_add]
    congr 1
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Interleaved `2n × 2n` skew-symmetric matrix associated to an `n × n` matrix `A`:
its `(2i, 2j + 1)` entry is `A i j`, its `(2j + 1, 2i)` entry is `-A i j`, and all even-even and
odd-odd entries are `0`. -/
@[expose] def interleavedBlockSkew {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j =>
    if i.1 % 2 = 0 then
      if j.1 % 2 = 0 then 0 else A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
    else
      if j.1 % 2 = 0 then -A ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ else 0

theorem interleavedBlockSkew_isAlternating {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : IsAlternating (interleavedBlockSkew A) := by
  constructor
  · intro i; simp only [interleavedBlockSkew, Matrix.of_apply]; split_ifs <;> rfl
  · intro i j
    simp only [interleavedBlockSkew, Matrix.of_apply]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> simp [hi, hj]

theorem interleavedBlockSkew_eq_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    interleavedBlockSkew A = (blockSkew A).submatrix (interleavePerm n) (interleavePerm n) := by
  ext i j
  simp only [interleavedBlockSkew, Matrix.submatrix_apply, blockSkew_def, Matrix.of_apply,
    interleavePerm, Equiv.coe_fn_mk]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : i.1 / 2 < n := by omega
    have h2 : j.1 / 2 < n := by omega
    simp [h1, h2]
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : i.1 / 2 < n := by omega
    have h2 : ¬(n + j.1 / 2 < n) := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp only; omega
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : ¬(n + i.1 / 2 < n) := by omega
    have h2 : j.1 / 2 < n := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    congr 2; apply Fin.ext; dsimp only; omega
  · simp only [hi, hj, ↓reduceDIte]
    have h1 : ¬(n + i.1 / 2 < n) := by omega
    have h2 : ¬(n + j.1 / 2 < n) := by omega
    simp [h1, h2]

/-- Exact Pfaffian of `interleavedBlockSkew A`: `Pf(interleavedBlockSkew A) = det(A)` (with
sign `+1`) over every commutative ring `R`. -/
theorem pfaffian_interleavedBlockSkew {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    pfaffian n (interleavedBlockSkew A) = A.det := by
  rw [interleavedBlockSkew_eq_submatrix,
    pfaffian_submatrix_perm (blockSkew_isAlternating A) (interleavePerm n),
    sign_interleavePerm, pfaffian_blockSkew]
  have hcast : ((((-1 : ℤˣ) ^ (n.choose 2) : ℤˣ) : ℤ) : R) = (-1 : R) ^ (n.choose 2) := by
    simp
  rw [hcast, ← mul_assoc, ← mul_pow]
  simp

/-- **Lemma `lem:subpfaff to subdet`**: For any `n × n` matrix `A` and every `k ≤ n`, the leading
`2k × 2k` principal sub-Pfaffian of `interleavedBlockSkew A` equals `det(A_{[k], [k]})` (with exact
sign `+1`). -/
theorem subpfaff_to_subdet {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) :
    pfaffian k ((interleavedBlockSkew A).submatrix
        (Fin.castLE (by omega)) (Fin.castLE (by omega))) =
      (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have hsub : (interleavedBlockSkew A).submatrix
        (Fin.castLE (by omega)) (Fin.castLE (by omega)) =
      interleavedBlockSkew (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
    ext i j
    simp only [Matrix.submatrix_apply, interleavedBlockSkew, Matrix.of_apply, Fin.val_castLE]
    split_ifs <;> rfl
  rw [hsub, pfaffian_interleavedBlockSkew]

/-! ### Extending an `r × r` Matrix to an `m × m` Alternating Matrix -/

/-- Embed `interleavedBlockSkew A` (`2r × 2r`) into an `m × m` alternating matrix by placing
unit `2 × 2` symplectic blocks `[[0, 1], [-1, 0]]` along `(2s, 2s + 1)` for `s ≥ r`. -/
@[expose] def extendSkewMat {r m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if hi : i.1 < 2 * r then
      if hj : j.1 < 2 * r then interleavedBlockSkew A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 < 2 * r then 0
    else if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then 1
    else if j.1 % 2 = 0 ∧ i.1 = j.1 + 1 then -1
    else 0

theorem extendSkewMat_isAlternating {r m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) : IsAlternating (extendSkewMat (m := m) A) := by
  constructor
  · intro i
    simp only [extendSkewMat, Matrix.of_apply]
    by_cases hi : i.1 < 2 * r
    · simp only [hi, ↓reduceDIte]
      exact (interleavedBlockSkew_isAlternating A).1 ⟨i.1, hi⟩
    · simp only [hi, ↓reduceDIte]
      split_ifs <;> first | rfl | omega
  · intro i j
    simp only [extendSkewMat, Matrix.of_apply]
    by_cases hi : i.1 < 2 * r <;> by_cases hj : j.1 < 2 * r
    · simp only [hi, hj, ↓reduceDIte]
      exact (interleavedBlockSkew_isAlternating A).2 ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      split_ifs <;> first | omega | simp

theorem extendSkewMat_leading_pfaffian_le {r m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) (hkr : k ≤ r) (hkm : 2 * k ≤ m) :
    pfaffian k ((extendSkewMat (m := m) A).submatrix
        (Fin.castLE hkm) (Fin.castLE hkm)) =
      (A.submatrix (Fin.castLE hkr) (Fin.castLE hkr)).det := by
  have hsub : (extendSkewMat (m := m) A).submatrix (Fin.castLE hkm) (Fin.castLE hkm) =
      (interleavedBlockSkew A).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
    ext i j
    have hi : i.1 < 2 * r := by omega
    have hj : j.1 < 2 * r := by omega
    simp only [Matrix.submatrix_apply, extendSkewMat, Matrix.of_apply, Fin.val_castLE, hi, hj,
      ↓reduceDIte]
    rfl
  rw [hsub, subpfaff_to_subdet A hkr]

theorem extendSkewMat_leading_pfaffian_ge {r m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) (hrk : r ≤ k) (hkm : 2 * k ≤ m) :
    pfaffian k ((extendSkewMat (m := m) A).submatrix
        (Fin.castLE hkm) (Fin.castLE hkm)) = A.det := by
  have hsub : (extendSkewMat (m := m) A).submatrix (Fin.castLE hkm) (Fin.castLE hkm) =
      interleavedBlockSkew (extendMat (n := k) (m := k) A) := by
    ext i j
    simp only [Matrix.submatrix_apply, extendSkewMat, interleavedBlockSkew, extendMat_def,
      Matrix.of_apply, Fin.val_castLE]
    by_cases hi : i.1 < 2 * r <;> by_cases hj : j.1 < 2 * r
    · simp only [hi, hj, ↓reduceDIte]
      have hi2 : i.1 / 2 < r := by omega
      have hj2 : j.1 / 2 < r := by omega
      by_cases hev : i.1 % 2 = 0 <;> by_cases hjev : j.1 % 2 = 0 <;>
        simp [hev, hjev, hi2, hj2]
    · simp only [hi, hj, ↓reduceDIte]
      have hi2 : i.1 / 2 < r := by omega
      have hj2 : ¬(j.1 / 2 < r) := by omega
      have hne : j.1 / 2 ≠ i.1 / 2 := by omega
      by_cases hev : i.1 % 2 = 0 <;> by_cases hjev : j.1 % 2 = 0 <;>
        simp [hev, hjev, hi2, hj2, hne]
    · simp only [hi, hj, ↓reduceDIte]
      have hi2 : ¬(i.1 / 2 < r) := by omega
      have hj2 : j.1 / 2 < r := by omega
      have hne : i.1 / 2 ≠ j.1 / 2 := by omega
      by_cases hev : i.1 % 2 = 0 <;> by_cases hjev : j.1 % 2 = 0 <;>
        simp [hev, hjev, hi2, hj2, hne]
    · simp only [hi, hj, ↓reduceDIte]
      have hi2 : ¬(i.1 / 2 < r) := by omega
      have hj2 : ¬(j.1 / 2 < r) := by omega
      by_cases hev : i.1 % 2 = 0 <;> by_cases hjev : j.1 % 2 = 0
      · have h1 : j.1 ≠ i.1 + 1 := by omega
        have h2 : i.1 ≠ j.1 + 1 := by omega
        simp [hev, hjev, h1, h2]
      · by_cases heq : j.1 = i.1 + 1
        · have hdiv : i.1 / 2 = j.1 / 2 := by omega
          simp only [hev, hjev, hj2, hdiv, ↓reduceIte, ↓reduceDIte]
          simp only [heq, and_self, ↓reduceIte]
        · have hdiv : i.1 / 2 ≠ j.1 / 2 := by omega
          simp [hev, hjev, hi2, heq, hdiv]
      · by_cases heq : i.1 = j.1 + 1
        · have hdiv : j.1 / 2 = i.1 / 2 := by omega
          simp only [hev, hjev, hi2, hdiv, ↓reduceIte, ↓reduceDIte, false_and]
          simp only [heq, and_self, ↓reduceIte]
        · have hdiv : j.1 / 2 ≠ i.1 / 2 := by omega
          simp [hev, hjev, hj2, heq, hdiv]
      · simp [hev, hjev]
  rw [hsub, pfaffian_interleavedBlockSkew]
  have hdet := extendMat_leading_det_ge (n := k) (m := k) A hrk le_rfl le_rfl
  simpa using hdet

/-- Evaluating a canonical Pfaffian monomial `[K_σ](X)` at `extendSkewMat (m := m) A` (when all
strict leading principal minors of `A` equal `1`) yields `A.det ^ t`, where `t` is the number of
parts of `σ` of size at least `2 * r`. -/
theorem aeval_extendSkewMat_canonPfaffMonomial {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {r m : ℕ} (A : Matrix (Fin r) (Fin r) S)
    (hA_lt : ∀ (j : ℕ) (hj : j < r),
      (A.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le)).det = 1)
    {σ : List ℕ} (hσm : ∀ x ∈ σ, x ≤ m) (hσev : ∀ x ∈ σ, x % 2 = 0) :
    MvPolynomial.aeval (fun p : StrictUpper m => extendSkewMat (m := m) A p.1.1 p.1.2)
      (pfaffMonomial R (canonTab m σ)) =
    A.det ^ (σ.filter fun x => decide (2 * r ≤ x)).length := by
  let ev : MvPolynomial (StrictUpper m) R →+* S :=
    (MvPolynomial.aeval (fun p : StrictUpper m => extendSkewMat (m := m) A p.1.1 p.1.2)).toRingHom
  have hmap : (genericSkewMatrix R m).map ev = extendSkewMat (m := m) A := by
    have halt := extendSkewMat_isAlternating (m := m) A
    ext a b
    simp only [Matrix.map_apply, genericSkewMatrix_def, Matrix.of_apply]
    split_ifs with h1 h2
    · simp [ev]
    · simp only [map_neg, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      exact (halt.2 a b).symm
    · have hab : a = b := Fin.ext (by omega)
      subst hab
      rw [map_zero]
      exact (halt.1 a).symm
  induction σ with
  | nil => simp [canonTab_def, pfaffMonomial_def]
  | cons len σ' ih =>
    have hlen_m : len ≤ m := hσm len (List.mem_cons_self ..)
    have hlen_ev : len % 2 = 0 := hσev len (List.mem_cons_self ..)
    have hσ'm : ∀ x ∈ σ', x ≤ m := fun x hx => hσm x (List.mem_cons_of_mem _ hx)
    have hσ'ev : ∀ x ∈ σ', x % 2 = 0 := fun x hx => hσev x (List.mem_cons_of_mem _ hx)
    obtain ⟨k, rfl⟩ : ∃ k, len = 2 * k := ⟨len / 2, by omega⟩
    let rCan : List (Fin m) := (List.finRange (min (2 * k) m)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right (2 * k) m)⟩
    have hcons : canonTab m (2 * k :: σ') = rCan :: canonTab m σ' := rfl
    rw [hcons, pfaffMonomial_cons, map_mul, ih hσ'm hσ'ev]
    have hmin : min (2 * k) m = 2 * k := min_eq_left hlen_m
    have hlen : rCan.length = 2 * k := by simp [rCan, hmin]
    have hpf : ev (pfaffList (genericSkewMatrix R m) rCan) =
        pfaffian k ((extendSkewMat (m := m) A).submatrix
          (Fin.castLE hlen_m) (Fin.castLE hlen_m)) := by
      rw [← pfaffList_map ev, pfaffList_of_even _ rCan hlen, hmap]
      congr 1
      ext a b
      simp only [Matrix.submatrix_apply]
      have ha : rCan[a.1]'(by omega) = Fin.castLE hlen_m a := by
        apply Fin.ext; simp [rCan]
      have hb : rCan[b.1]'(by omega) = Fin.castLE hlen_m b := by
        apply Fin.ext; simp [rCan]
      rw [ha, hb]
    change ev (pfaffList (genericSkewMatrix R m) rCan) * _ = _
    rw [hpf, List.filter_cons]
    by_cases hrk : r ≤ k
    · have h2 : 2 * r ≤ 2 * k := by omega
      simp only [decide_eq_true h2, ↓reduceIte, List.length_cons, pow_succ']
      rw [extendSkewMat_leading_pfaffian_ge A hrk hlen_m]
    · have h2 : ¬(2 * r ≤ 2 * k) := by omega
      have hkr : k < r := by omega
      simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
      rw [extendSkewMat_leading_pfaffian_le A hkr.le hlen_m, hA_lt k hkr, one_mul]

end SubPfaffToSubDet

section PfaffToSmallABP

/-- Helper: scaling all variables of a homogeneous degree-`d` polynomial by `c` multiplies it by
`c^d`. -/
private theorem aeval_C_mul_X_of_isHomogeneous_pfaff {A : Type*} [CommRing A] {τ : Type*}
    {p : MvPolynomial τ A} {d : ℕ} (hp : p.IsHomogeneous d) (c : A) :
    MvPolynomial.aeval (fun i : τ => MvPolynomial.C c * MvPolynomial.X i) p =
      MvPolynomial.C (c ^ d) * p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : e.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
      hp (MvPolynomial.mem_support_iff.1 he)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  have hprod : (e.prod fun i k => (MvPolynomial.aeval
      (fun j : τ => MvPolynomial.C c * MvPolynomial.X j))
        (MvPolynomial.X i : MvPolynomial τ A) ^ k) =
      MvPolynomial.C (c ^ d) * (e.prod fun i k => (MvPolynomial.X i : MvPolynomial τ A) ^ k) := by
    simp only [MvPolynomial.aeval_X, mul_pow, ← map_pow]
    rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod]
    have hpow : (∏ i ∈ e.support, c ^ e i) = c ^ d := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (c ^ ·) hw
    rw [hpow]; rfl
  have hprod' : (e.prod fun i k => (MvPolynomial.aeval
      (fun j : τ => MvPolynomial.C c * MvPolynomial.X j))
        ((MvPolynomial.X i : MvPolynomial τ A) ^ k)) =
      MvPolynomial.C (c ^ d) * (e.prod fun i k => (MvPolynomial.X i : MvPolynomial τ A) ^ k) := by
    simpa only [map_pow] using hprod
  rw [hprod']
  ring

/-- Exact-oracle core of `thm:pfaff to small abp` over any field `F` and arbitrary matrix size `m`
(including `m = 2 * n`): returns `k : ℕ` (with `k = 0` when `CharZero F`) and a depth-three
`f`-oracle circuit computing `g` (in char `0`) or `g ^ (p^k)` (in char `p > 0`) in the border. -/
theorem pfaff_to_small_abp_exact {F : Type*} [Field F] {σ : Type*} {m r : ℕ}
    {f : MvPolynomial (StrictUpper m) F}
    (hf_mem : f ∈ pfaffianIdeal F m r) (hf_ne : f ≠ 0)
    {g : MvPolynomial σ F} (hg : InBorderLayeredABP F σ r g) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (StrictUpper m) σ),
      (CharZero F → k = 0) ∧
      Approximates (Φ.eval (MvPolynomial.map HahnSeries.C f))
        (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) := by
  classical
  rcases hg with ⟨m₀, hm₀r, P₀, hP₀⟩
  have hr_pos : 1 ≤ r := le_trans P₀.hm hm₀r
  let P : LayeredABP F⸨X⸩ σ r := P₀.pad hm₀r
  have hP_approx : Approximates P.eval g := by
    simpa [P, P₀.pad_eval hm₀r] using hP₀
  let d : ℕ := P.layer ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩
  by_cases hd0 : d = 0
  · have hhom0 : P.hom.eval.IsHomogeneous 0 := by
      have := (P.abp_to_hom_abp).1
      simpa [d, hd0] using this
    have hP_const : P.eval = MvPolynomial.C (P.eval.coeff 0) := by
      have h1 : P.hom.eval = MvPolynomial.C (P.hom.eval.coeff 0) := by
        apply MvPolynomial.ext
        intro e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C]
          simp only [Ne.symm he, ↓reduceIte]
          by_contra hne
          have hw : e.sum (fun _ k => k) = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom0 hne
          apply he
          ext i
          rw [Finsupp.zero_apply]
          by_contra hi
          have hmem : i ∈ e.support := Finsupp.mem_support_iff.2 hi
          have hle : e i ≤ e.sum (fun _ k => k) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          omega
      have h2 := (P.abp_to_hom_abp).2
      rw [h1, MvPolynomial.eval₂_C] at h2
      rw [← h2, MvPolynomial.coeff_C]
      simp
    have hg_const : g = MvPolynomial.C (g.coeff 0) := by
      ext e
      by_cases he : e = 0
      · subst he; simp
      · have h0 := hP_approx e 0 le_rfl
        simp only [↓reduceIte] at h0
        rw [hP_const, MvPolynomial.coeff_C] at h0
        simp only [Ne.symm he, ↓reduceIte] at h0
        rw [MvPolynomial.coeff_C]
        simp only [Ne.symm he, ↓reduceIte]
        simpa using h0.symm
    refine ⟨0, ⟨fun _ => 0, fun _ => by simp, 0, HahnSeries.C (g.coeff 0)⟩, fun _ => rfl, ?_⟩
    have heval : (DepthThreeOracleCircuit.mk (fun _ : StrictUpper m => (0 : MvPolynomial σ F⸨X⸩))
        (fun _ => by simp) 0 (HahnSeries.C (g.coeff 0))).eval
        (MvPolynomial.map HahnSeries.C f) = MvPolynomial.map HahnSeries.C g := by
      simp only [DepthThreeOracleCircuit.eval_def, map_zero, zero_mul, add_zero]
      conv_rhs => rw [hg_const, MvPolynomial.map_C]
    rw [heval]
    split_ifs
    · exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
    · rw [pow_zero, pow_one]
      exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
  -- Main case: `1 ≤ d`.
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  obtain ⟨Mmat, q, α, σp, _, hα_ne, _, hσ_le, hσ_ev, hσ_head, hf_red⟩ :=
    sparsify_pfaffian hr_pos hf_mem hf_ne
  let t : ℕ := (σp.filter (fun x => decide (2 * r ≤ x))).length
  have ht_pos : 1 ≤ t := by
    cases σp with
    | nil => simp at hσ_head; omega
    | cons s σ' =>
      have hrs : 2 * r ≤ s := by simpa using hσ_head
      simp [t, hrs]
  let p : ℕ := ringChar F
  let k : ℕ := if p = 0 then 0 else t.factorization p
  let qpow : ℕ := if p = 0 then 1 else p ^ k
  let b : ℕ := t / qpow
  have hchar0_k : CharZero F → k = 0 := fun h0 => by
    have hp0 : p = 0 := ringChar.eq_zero
    simp [k, hp0]
  have hqpow_pos : 1 ≤ qpow := by
    dsimp only [qpow]
    split_ifs with hp0
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp0)
  have ht_eq : qpow * b = t := by
    dsimp only [b, qpow, k]
    split_ifs with hp0
    · simp
    · exact Nat.mul_div_cancel' (Nat.ordProj_dvd t p)
  have hb_ne : (b : F) ≠ 0 := by
    by_cases hp0 : p = 0
    · have : CharP F 0 := hp0 ▸ ringChar.charP F
      have hcz : CharZero F := CharP.charP_to_charZero F
      have hb_pos : 0 < b := by
        have hq1 : qpow = 1 := by simp [qpow, hp0]
        rw [hq1, one_mul] at ht_eq
        omega
      exact Nat.cast_ne_zero.2 (Nat.ne_of_gt hb_pos)
    · have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      have hndvd : ¬ p ∣ b := by
        simpa [b, qpow, k, hp0] using Nat.not_dvd_ordCompl hp_prime (Nat.ne_of_gt ht_pos)
      intro hb0
      exact hndvd ((ringChar.spec F b).1 hb0)
  -- Step 1: Scaled `r × r` determinant matrix `A` for `P.hom`.
  let M : ℕ := d * qpow + 1
  have hM : 1 ≤ M := by omega
  let A₀ : Matrix (Fin r) (Fin r) (MvPolynomial (Option σ) F⸨X⸩) := P.hom.toDetMat
  let φ_scale : MvPolynomial (Option σ) F⸨X⸩ →+* MvPolynomial σ F⸨X⸩ :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (scaleLaurentSeries F M hM))
      (fun o => match o with
        | none => MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F))
        | some v => MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F)) * MvPolynomial.X v)
  let A : Matrix (Fin r) (Fin r) (MvPolynomial σ F⸨X⸩) := φ_scale.mapMatrix A₀
  have hA_deg : ∀ i j, (A i j).totalDegree ≤ 1 := fun i j => by
    have hdeg₀ : (A₀ i j).totalDegree ≤ 1 := P.hom.toDetMat_deg i j
    change (φ_scale (A₀ i j)).totalDegree ≤ 1
    rw [(A₀ i j).as_sum, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hCdeg : (φ_scale (MvPolynomial.C ((A₀ i j).coeff e))).totalDegree = 0 := by
      simp [φ_scale]
    rw [hCdeg, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp only [map_pow]
    calc ∑ o ∈ e.support, (φ_scale (MvPolynomial.X o) ^ e o).totalDegree
        ≤ ∑ o ∈ e.support, e o * 1 := by
          refine Finset.sum_le_sum fun o _ => ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
          cases o with
          | none => simp [φ_scale]
          | some v =>
            simp only [φ_scale, MvPolynomial.eval₂Hom_X']
            exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      _ = e.sum (fun _ c => c) := by simp [Finsupp.sum]
      _ ≤ (A₀ i j).totalDegree := MvPolynomial.le_totalDegree he
      _ ≤ 1 := hdeg₀
  let U : MvPolynomial σ F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) *
      MvPolynomial.map (scaleLaurentSeries F M hM) P.eval
  have hφ_eval : φ_scale P.hom.eval = U := by
    have hfact : φ_scale =
        (MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim · 1 MvPolynomial.X)).comp
          ((MvPolynomial.aeval (fun o : Option σ =>
            MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F)) * MvPolynomial.X o)).toRingHom.comp
            (MvPolynomial.map (scaleLaurentSeries F M hM))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ_scale]
      · intro o; cases o <;> simp [φ_scale]
    rw [hfact, RingHom.comp_apply, RingHom.comp_apply]
    have hhom_map : (MvPolynomial.map (scaleLaurentSeries F M hM) P.hom.eval).IsHomogeneous d :=
      (P.abp_to_hom_abp).1.map (scaleLaurentSeries F M hM)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_C_mul_X_of_isHomogeneous_pfaff hhom_map (HahnSeries.single (1 : ℤ) (1 : F)),
      map_mul, MvPolynomial.eval₂Hom_C]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : F)) ^ d = HahnSeries.single (d : ℤ) (1 : F) := by
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [hpow]
    congr 1
    have hcomm_hom :
        (MvPolynomial.eval₂Hom (MvPolynomial.C : F⸨X⸩ →+* MvPolynomial σ F⸨X⸩)
            (Option.elim · 1 MvPolynomial.X)).comp
          (MvPolynomial.map (scaleLaurentSeries F M hM)) =
        (MvPolynomial.map (scaleLaurentSeries F M hM)).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C : F⸨X⸩ →+* MvPolynomial σ F⸨X⸩)
            (Option.elim · 1 MvPolynomial.X)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro o; cases o <;> simp
    have hcomm := congrArg (fun φ => φ P.hom.eval) hcomm_hom
    change MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim · 1 MvPolynomial.X)
        (MvPolynomial.map (scaleLaurentSeries F M hM) P.hom.eval) =
      MvPolynomial.map (scaleLaurentSeries F M hM)
        (MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) P.hom.eval) at hcomm
    rw [hcomm, (P.abp_to_hom_abp).2]
  have hA_det : A.det = 1 + U := by
    rw [← RingHom.map_det φ_scale, P.hom.toDetMat_det, map_add, map_one, hφ_eval]
  have hA_lt : ∀ (j : ℕ) (hj : j < r),
      (A.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le)).det = 1 := fun j hj => by
    have hsub : A.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le) =
        φ_scale.mapMatrix (A₀.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le)) := rfl
    rw [hsub, ← RingHom.map_det φ_scale, P.hom.toDetMat_leadingPrincipal_det hj, map_one]
  -- Step 2: Evaluate `[K_σp]` at `extendSkewMat A` and expand `(1 + U)^t`.
  let Xmat : Matrix (Fin m) (Fin m) (MvPolynomial σ F⸨X⸩) := extendSkewMat (m := m) A
  have hpf_eval :
      MvPolynomial.aeval (fun idx : StrictUpper m => Xmat idx.1.1 idx.1.2)
        (pfaffMonomial F (canonTab m σp)) = (1 + U) ^ t := by
    rw [aeval_extendSkewMat_canonPfaffMonomial A hA_lt hσ_le hσ_ev, hA_det]
  let gC : MvPolynomial σ F⸨X⸩ := MvPolynomial.map HahnSeries.C g
  let V : MvPolynomial σ F⸨X⸩ := MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) * gC
  have hU_sub_V : OrderGe ((d : ℤ) + M) (U - V) := by
    have h1 : U - V = MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) *
        (MvPolynomial.map (scaleLaurentSeries F M hM) P.eval - gC) := by
      dsimp only [U, V]; ring
    rw [h1]
    exact orderGe_mul (orderGe_C_single (d : ℤ) 1) (orderGe_scale_sub_of_approximates hP_approx hM)
  have hV_ord : OrderGe (d : ℤ) V := by
    simpa [add_zero] using orderGe_mul (orderGe_C_single (d : ℤ) 1) (orderGe_map_C g)
  have hU_ord : OrderGe (d : ℤ) U := by
    have hUV : U = V + (U - V) := by ring
    rw [hUV]
    exact orderGe_add hV_ord (orderGe_mono (by omega) hU_sub_V)
  have hUpow_sub : OrderGe ((d * qpow : ℕ) + (1 : ℤ)) (U ^ qpow - V ^ qpow) := by
    have h1 : U = V + (U - V) := by ring
    rw [h1]
    have h2 := orderGe_pow_sub_pow hV_ord hU_sub_V (by omega) qpow
    refine orderGe_mono ?_ h2
    have hcast : ((d * qpow : ℕ) : ℤ) = (qpow : ℤ) * (d : ℤ) := by push_cast; ring
    omega
  have hUpow_ord : OrderGe ((d * qpow : ℕ) : ℤ) (U ^ qpow) := by
    have hcast : ((d * qpow : ℕ) : ℤ) = (qpow : ℤ) * (d : ℤ) := by push_cast; ring
    rw [hcast]
    exact orderGe_pow hU_ord qpow
  have hpow_frob : (1 + U) ^ t = (1 + U ^ qpow) ^ b := by
    rw [← ht_eq, pow_mul]
    congr 1
    dsimp only [qpow, k]
    split_ifs with hp0
    · simp
    · have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      have : Fact p.Prime := ⟨hp_prime⟩
      have : CharP (MvPolynomial σ F⸨X⸩) p := by
        have : CharP F p := ringChar.charP F
        have : CharP F⸨X⸩ p :=
          charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := F)) p
        exact charP_of_injective_ringHom (MvPolynomial.C_injective σ F⸨X⸩) p
      rw [add_pow_char_pow, one_pow]
  have hVpow_eq : V ^ qpow =
      MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (1 : F)) * gC ^ qpow := by
    dsimp only [V]
    rw [mul_pow, ← map_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hexp : (qpow : ℤ) * (d : ℤ) = ((d * qpow : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
  have hbin_err : OrderGe (((d * qpow : ℕ) : ℤ) + 1)
      ((1 + U) ^ t - (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) *
        gC ^ qpow)) := by
    rw [hpow_frob, add_pow]
    have hb_ge1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun hb0 => hb_ne (by simp [hb0])
    have hsplit : (∑ i ∈ Finset.range (b + 1), (1 : MvPolynomial σ F⸨X⸩) ^ i *
        (U ^ qpow) ^ (b - i) * (b.choose i : MvPolynomial σ F⸨X⸩)) =
        1 + (b : MvPolynomial σ F⸨X⸩) * U ^ qpow +
          ∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
            (b.choose i : MvPolynomial σ F⸨X⸩) := by
      have hb_eq : b + 1 = (b - 1) + 2 := by omega
      rw [hb_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2 : b - (b - 1) = 1 := by omega
      have h3 : b - 1 + 1 = b := by omega
      have hch1 : b.choose (b - 1) = b := by
        rw [← Nat.choose_symm (Nat.sub_le b 1), h2, Nat.choose_one_right]
      simp only [one_pow, one_mul, h2, h3, Nat.sub_self, pow_zero, pow_one, Nat.choose_self,
        Nat.cast_one, mul_one, hch1]
      ring
    rw [hsplit]
    have hdecomp : 1 + (b : MvPolynomial σ F⸨X⸩) * U ^ qpow +
        (∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
          (b.choose i : MvPolynomial σ F⸨X⸩)) -
        (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) * gC ^ qpow) =
        (b : MvPolynomial σ F⸨X⸩) * (U ^ qpow - V ^ qpow) +
        ∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
          (b.choose i : MvPolynomial σ F⸨X⸩) := by
      rw [hVpow_eq]
      have hcb : (b : MvPolynomial σ F⸨X⸩) *
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (1 : F)) =
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) := by
        rw [show (b : MvPolynomial σ F⸨X⸩) = MvPolynomial.C (HahnSeries.C (b : F)) by simp,
          ← map_mul, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      linear_combination (gC ^ qpow) * hcb
    rw [hdecomp]
    refine orderGe_add ?_ ?_
    · simpa [zero_add] using orderGe_mul (orderGe_C_of_natCast b) hUpow_sub
    · refine orderGe_sum fun i hi => ?_
      have hi_lt : i < b - 1 := Finset.mem_range.1 hi
      have hbi_ge2 : (2 : ℤ) ≤ ((b - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ b - i)
      have hpow_ord := orderGe_pow hUpow_ord (b - i)
      have hmul_ord := orderGe_mul hpow_ord (orderGe_C_of_natCast (b.choose i))
      refine orderGe_mono ?_ hmul_ord
      have hdp_pos : (1 : ℤ) ≤ ((d * qpow : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos hd_pos hqpow_pos
      nlinarith
  -- Step 3: Specialize `T ↦ ε^N` in `evalCongrLaurent Mmat f` for sufficiently large `N`.
  let s : (MvPolynomial (StrictUpper m) F)[T;T⁻¹] := evalCongrLaurent Mmat f
  let evX : MvPolynomial (StrictUpper m) F →+* MvPolynomial σ F⸨X⸩ :=
    (MvPolynomial.aeval (fun idx : StrictUpper m => Xmat idx.1.1 idx.1.2)).toRingHom
  have hevX_entry : ∀ k l : Fin m, evX (genericSkewMatrix F m k l) = Xmat k l := fun k l => by
    have halt := extendSkewMat_isAlternating (m := m) A
    simp only [genericSkewMatrix_def, Matrix.of_apply]
    split_ifs with h1 h2
    · simp [evX]
    · simp only [map_neg, evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      exact (halt.2 k l).symm
    · have hkl : k = l := Fin.ext (by omega)
      subst hkl
      rw [map_zero]
      exact (halt.1 k).symm
  let tailTerms : Finset ℤ := s.coeff.support.filter (fun j => q < j)
  choose tailB htailB using fun j : ℤ => exists_orderGe (evX (s.coeff j))
  let Bmin : ℤ := if hne : tailTerms.Nonempty then tailTerms.inf' hne tailB else 0
  let N : ℕ := Int.toNat (max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin))
  have hN_pos : 1 ≤ N := by
    have : (1 : ℤ) ≤ max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin) := le_max_left _ _
    omega
  have hN_ge : ((d * qpow : ℕ) : ℤ) + 1 ≤ (N : ℤ) + Bmin := by
    have : ((d * qpow : ℕ) : ℤ) + 1 - Bmin ≤ max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin) :=
      le_max_right _ _
    omega
  let specT : F[T;T⁻¹] →+* F⸨X⸩ :=
    (scaleLaurentSeries F N hN_pos).comp LaurentPolynomial.toLaurentSeries
  have hspecT_T : ∀ z : ℤ, specT (LaurentPolynomial.T z) = HahnSeries.single ((N : ℤ) * z) 1 := by
    intro z
    ext u
    simp only [specT, RingHom.comp_apply, scaleLaurentSeries_coeff,
      LaurentPolynomial.coeff_toLaurentSeries]
    by_cases hu : u = (N : ℤ) * z
    · subst hu
      have hN0 : (N : ℤ) ≠ 0 := by positivity
      have hdvd : (N : ℤ) ∣ (N : ℤ) * z := ⟨z, rfl⟩
      simp only [hdvd, ↓reduceIte, Int.mul_ediv_cancel_left z hN0, HahnSeries.coeff_single_same]
      change (Finsupp.single z (1 : F)) z = 1
      exact Finsupp.single_eq_same
    · rw [HahnSeries.coeff_single_of_ne hu]
      split_ifs with hd
      · rcases hd with ⟨c, rfl⟩
        have hN0 : (N : ℤ) ≠ 0 := by positivity
        rw [Int.mul_ediv_cancel_left c hN0]
        have hne : z ≠ c := fun h => hu (by rw [h])
        change (Finsupp.single z (1 : F)) c = 0
        exact Finsupp.single_eq_of_ne hne.symm
      · rfl
  let M_ev : Matrix (Fin m) (Fin m) F⸨X⸩ := specT.mapMatrix Mmat
  let bottom : StrictUpper m → MvPolynomial σ F⸨X⸩ := fun idx =>
    ∑ k : Fin m, ∑ l : Fin m,
      MvPolynomial.C (M_ev idx.1.1 k * M_ev idx.1.2 l) * Xmat k l
  have hbottom_deg : ∀ idx, (bottom idx).totalDegree ≤ 1 := fun idx => by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    simp only [Xmat, extendSkewMat, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5
    · simp only [interleavedBlockSkew, Matrix.of_apply]
      split_ifs
      · simp
      · exact hA_deg _ _
      · rw [MvPolynomial.totalDegree_neg]; exact hA_deg _ _
      · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  -- Identity: evaluating `f` on `bottom` equals specializing `T ↦ ε^N` in `evX` applied to `s`.
  have heval_bottom :
      MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) =
        ∑ j ∈ s.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
    let ψ : (MvPolynomial (StrictUpper m) F)[T;T⁻¹] →+* MvPolynomial σ F⸨X⸩ :=
      AddMonoidAlgebra.liftNCRingHom evX
        { toFun := fun z : Multiplicative ℤ =>
            MvPolynomial.C (HahnSeries.single ((N : ℤ) * Multiplicative.toAdd z) (1 : F))
          map_one' := by
            rw [toAdd_one, mul_zero, ← HahnSeries.C_apply, map_one, map_one]
          map_mul' := fun a b => by
            simp only [toAdd_mul, mul_add, ← map_mul, HahnSeries.single_mul_single, one_mul] }
        (fun _ _ => Commute.all _ _)
    have hψ_eval : ∀ w : (MvPolynomial (StrictUpper m) F)[T;T⁻¹],
        ψ w = ∑ j ∈ w.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (w.coeff j) := fun w => by
      change (w.coeff.sum fun j a => evX a *
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F))) = _
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hψ_C : ∀ p : MvPolynomial (StrictUpper m) F, ψ (LaurentPolynomial.C p) = evX p :=
      fun p => by
        dsimp only [ψ]
        change AddMonoidAlgebra.liftNCRingHom evX _ _ (AddMonoidAlgebra.single (0 : ℤ) p) = evX p
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        simp
    have halg_C : ∀ x : F, algebraMap F F⸨X⸩ x = HahnSeries.C x := fun x =>
      HahnSeries.ofPowerSeries_C x
    have hψ_mapC : ∀ u : F[T;T⁻¹],
        ψ (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := StrictUpper m)) u) =
          MvPolynomial.C (specT u) := fun u => by
      induction u using LaurentPolynomial.induction_on' with
      | C_mul_T z c =>
        have hCT : LaurentPolynomial.C c * LaurentPolynomial.T z =
            AddMonoidAlgebra.single z c := by
          change AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single z 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        have hs1 : AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := StrictUpper m))
            (LaurentPolynomial.C c * LaurentPolynomial.T z) =
            AddMonoidAlgebra.single z (MvPolynomial.C c) := by
          rw [hCT, AddMonoidAlgebra.mapRingHom_single]
        rw [hs1]
        dsimp only [ψ]
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, evX,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
          map_mul, hspecT_T]
        have htoC : LaurentPolynomial.toLaurentSeries (LaurentPolynomial.C c) = HahnSeries.C c := by
          ext u
          rw [LaurentPolynomial.coeff_toLaurentSeries, HahnSeries.C_apply, HahnSeries.coeff_single]
          change (Finsupp.single (0 : ℤ) c) u = _
          by_cases hu : u = 0
          · subst hu; simp
          · rw [Finsupp.single_eq_of_ne hu]; simp [hu]
        have hspecC : specT (LaurentPolynomial.C c) = HahnSeries.C c := by
          change (scaleLaurentSeries F N hN_pos)
            (LaurentPolynomial.toLaurentSeries (LaurentPolynomial.C c)) = HahnSeries.C c
          rw [htoC, scaleLaurentSeries_C]
        rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩),
          MvPolynomial.algebraMap_eq, hspecC, halg_C]
        rfl
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
    rw [← hψ_eval s]
    have hhom_eq : (MvPolynomial.aeval bottom).toRingHom.comp
        (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)) =
        ψ.comp (evalCongrLaurent Mmat) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C, evalCongrLaurent_def, MvPolynomial.eval₂Hom_C,
          hψ_C, evX]
        rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩),
          MvPolynomial.algebraMap_eq, halg_C]
      · intro idx
        simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, evalCongrLaurent_def, MvPolynomial.eval₂Hom_X',
          map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hψ_C, hψ_mapC, hψ_mapC, hevX_entry]
        simp only [M_ev, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul]
    exact congrArg (fun φ => φ f) hhom_eq
  -- Split the sum over `s.coeff.support` into `j = q` and `j > q`.
  have hsum_split :
      (∑ j ∈ s.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
        evX (s.coeff j)) =
      MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) * (1 + U) ^ t +
        ∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
    have hq_mem : q ∈ s.coeff.support := by
      rw [Finsupp.mem_support_iff, hf_red q le_rfl]
      simp only [↓reduceIte]
      intro h0
      have hd := congrArg (sympDiagEval F m) h0
      rw [map_zero, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, sympDiagEval_canonPfaffMonomial hσ_le hσ_ev,
        MvPolynomial.C_mul_monomial, mul_one] at hd
      have hcoeff := congrArg
        (fun w : MvPolynomial (Fin (m / 2)) F =>
          w.coeff (conjVec (m / 2) (σp.map (· / 2)))) hd
      exact hα_ne (by simpa using hcoeff)
    have hsupp_eq : s.coeff.support = insert q tailTerms := by
      ext j
      simp only [Finset.mem_insert, tailTerms, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_trichotomy j q with hlt | rfl | hgt
        · exfalso
          have h0 := hf_red j (le_of_lt hlt)
          simp only [ne_of_lt hlt, ↓reduceIte] at h0
          exact (Finsupp.mem_support_iff.1 hj) h0
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hgt⟩
      · rintro (rfl | ⟨hj, _⟩)
        · exact hq_mem
        · exact hj
    have hq_not : q ∉ tailTerms := by simp [tailTerms]
    rw [hsupp_eq, Finset.sum_insert hq_not]
    congr 1
    rw [hf_red q le_rfl]
    simp only [↓reduceIte, map_mul]
    have hev_C : evX (MvPolynomial.C α) = MvPolynomial.C (HahnSeries.C α) := by
      simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩), MvPolynomial.algebraMap_eq]
      exact congrArg MvPolynomial.C (HahnSeries.ofPowerSeries_C α)
    have hev_p : evX (pfaffMonomial F (canonTab m σp)) = (1 + U) ^ t := hpf_eval
    rw [hev_C, hev_p, ← mul_assoc, ← map_mul, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul]
  let cTop : F⸨X⸩ := HahnSeries.single (-((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))) ((α * (b : F))⁻¹)
  let cConst : F⸨X⸩ := HahnSeries.single (-((d * qpow : ℕ) : ℤ)) (-((b : F)⁻¹))
  let Φ : DepthThreeOracleCircuit F⸨X⸩ (StrictUpper m) σ :=
    { bottomForms := bottom
      bottomForms_deg := hbottom_deg
      topCoeff := cTop
      topConst := cConst }
  refine ⟨k, Φ, hchar0_k, ?_⟩
  have htarget : (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) = g ^ qpow := by
    split_ifs with hp0
    · simp [qpow, p, hp0]
    · simp [qpow, p, hp0]
  rw [htarget]
  apply approximates_of_orderGe_sub
  have htotal : OrderGe ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ) + 1)
      (MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
        (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
            (α * (b : F))) * gC ^ qpow)) := by
    rw [heval_bottom, hsum_split]
    have hrew :
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) * (1 + U) ^ t +
          (∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
            evX (s.coeff j)) -
        (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
            (α * (b : F))) * gC ^ qpow) =
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) *
          ((1 + U) ^ t -
            (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) * gC ^ qpow)) +
        ∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
      have hmul_s :
          (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) : MvPolynomial σ F⸨X⸩) *
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) =
          MvPolynomial.C
            (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)) (α * (b : F))) := by
        rw [← map_mul, HahnSeries.single_mul_single]
      linear_combination (gC ^ qpow) * hmul_s
    rw [hrew]
    refine orderGe_add ?_ ?_
    · have := orderGe_mul (orderGe_C_single ((N : ℤ) * q) α) hbin_err
      refine orderGe_mono ?_ this
      omega
    · refine orderGe_sum fun j hj => ?_
      have hj_gt : q < j := (Finset.mem_filter.1 hj).2
      have hne : tailTerms.Nonempty := ⟨j, hj⟩
      have hB_le : Bmin ≤ tailB j := by
        simp only [Bmin, hne, ↓reduceDIte]
        exact Finset.inf'_le tailB hj
      have hord := orderGe_mul (orderGe_C_single ((N : ℤ) * j) (1 : F)) (htailB j)
      refine orderGe_mono ?_ hord
      have hq1 : q + 1 ≤ j := by omega
      have : (N : ℤ) * (q + 1) ≤ (N : ℤ) * j :=
        mul_le_mul_of_nonneg_left hq1 (by positivity)
      linarith
  have hΦ_sub :
      Φ.eval (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (g ^ qpow) =
      MvPolynomial.C cTop *
        (MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
          (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
            MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
              (α * (b : F))) * gC ^ qpow)) := by
    simp only [Φ, DepthThreeOracleCircuit.eval_def, map_pow, gC]
    have h1 : (MvPolynomial.C cTop : MvPolynomial σ F⸨X⸩) *
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) =
        -MvPolynomial.C cConst := by
      rw [← map_mul, ← map_neg]
      congr 1
      dsimp only [cTop, cConst]
      rw [HahnSeries.single_mul_single, ← HahnSeries.single_neg, neg_neg]
      refine congrArg₂ (fun a x => HahnSeries.single a x) ?_ ?_
      · ring
      · field_simp [hα_ne, hb_ne]
    have h2 : (MvPolynomial.C cTop : MvPolynomial σ F⸨X⸩) *
        MvPolynomial.C
          (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)) (α * (b : F))) = 1 := by
      rw [← map_mul]
      dsimp only [cTop]
      rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ (mul_ne_zero hα_ne hb_ne)]
      simp
    linear_combination h1 + (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) g ^ qpow) * h2
  rw [hΦ_sub]
  have hres := orderGe_mul (orderGe_C_single (-((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)))
    ((α * (b : F))⁻¹)) htotal
  refine orderGe_mono ?_ hres
  omega

/-- **Theorem `thm:pfaff to small abp`**: Given a nonzero `f ∈ pfaffianIdeal F m r` (for any `m`,
including `m = 2 * n`) and an approximate oracle `h(X, δ) = f(X) + O(δ)`, any polynomial `g` in the
border of `r`-vertex layered ABPs admits a depth-three single-`h`-oracle border circuit computing
`g` (in characteristic `0`) or `g ^ (p^k)` (in characteristic `p > 0`). -/
theorem pfaff_to_small_abp {F : Type*} [Field F] {σ : Type*} {m r : ℕ}
    {f : MvPolynomial (StrictUpper m) F}
    (hf_mem : f ∈ pfaffianIdeal F m r) (hf_ne : f ≠ 0)
    {h : MvPolynomial (StrictUpper m) (PowerSeries F)}
    (hh : PowerSeriesApproximates h f)
    {g : MvPolynomial σ F} (hg : InBorderLayeredABP F σ r g) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (StrictUpper m) σ)
      (N : ℕ) (hN : 1 ≤ N),
      (CharZero F → k = 0) ∧
      Approximates
        (Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
        (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) := by
  obtain ⟨k, Φ, hk, hΦ⟩ := pfaff_to_small_abp_exact hf_mem hf_ne hg
  obtain ⟨N, hN, happrox⟩ := DepthThreeOracleCircuit.exact_to_approx hh Φ hΦ
  exact ⟨k, Φ, N, hN, hk, happrox⟩

/-- **Corollary `cor:proj to pfaff`**: For any nonzero `f ∈ pfaffianIdeal F m r` and approximate
oracle `h(X, δ) = f(X) + O(δ)`, if `2 * t^3 + 2 ≤ r` then there is a depth-three single-`h`-oracle
border circuit computing `Pf_t(Y)` (in characteristic `0`) or `Pf_t(Y)^(p^k)` (in characteristic
`p > 0`). -/
theorem proj_to_pfaff {F : Type*} [Field F] {m r t : ℕ}
    {f : MvPolynomial (StrictUpper m) F}
    (hf_mem : f ∈ pfaffianIdeal F m r) (hf_ne : f ≠ 0)
    {h : MvPolynomial (StrictUpper m) (PowerSeries F)}
    (hh : PowerSeriesApproximates h f)
    (htr : 2 * t ^ 3 + 2 ≤ r) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (StrictUpper m) (StrictUpper (2 * t)))
      (N : ℕ) (hN : 1 ≤ N),
      (CharZero F → k = 0) ∧
      Approximates
        (Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
        (if ringChar F = 0 then pfaffian t (genericSkewMatrix F (2 * t))
          else pfaffian t (genericSkewMatrix F (2 * t)) ^ ((ringChar F) ^ k)) := by
  obtain ⟨m₀, P, hm₀, hP_eval⟩ := pfaffian_layeredABP F⸨X⸩ t
  refine pfaff_to_small_abp hf_mem hf_ne hh ⟨m₀, le_trans hm₀ htr, P, ?_⟩
  rw [hP_eval]
  have hmap : pfaffian t (genericSkewMatrix F⸨X⸩ (2 * t)) =
      MvPolynomial.map HahnSeries.C (pfaffian t (genericSkewMatrix F (2 * t))) := by
    rw [← pfaffian_map (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))]
    congr 1
    ext a b
    simp only [Matrix.map_apply, genericSkewMatrix_def, Matrix.of_apply]
    split_ifs <;> simp
  rw [hmap]
  exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)

end PfaffToSmallABP

end Papers.arxiv_2112_00792
