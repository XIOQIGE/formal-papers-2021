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

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2102_02739.FreeMonoidAction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Powers and Divisor Entries of $F$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
second half of Section 2 of Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$*
(`arXiv:2102.02739`).

## Main declarations

* `matG_zpow`, `matS_zpow`, `matS_zpow_mul_matG`, `aRec`, `bRec`, `cRec`, `dRec`,
  `matS_mul_matG_pow`: closed-form powers of $G$, $S$, $S^i G$, and $(S G)^i$.
* `evalWord_of_true_pow`, `evalWord_of_false_pow`, `F_diag_eq_one`, `F_eq_one_of_dvd`,
  `card_divisors_le_F_rowSum`: diagonal and divisor entries equal `1`, yielding $\tau(n) \le F_n$.

## Source correspondence

* Section 2:
  * `\label{matrices}`: `matG_zpow`, `matS_zpow`, `matS_zpow_mul_matG`, `aRec`, `bRec`, `cRec`,
    `dRec`, `matS_mul_matG_pow`.
  * `\label{divisorn}`: `F_diag_eq_one`, `F_eq_one_of_dvd`, `card_divisors_le_F_rowSum`.

## Formalization notes

* Section 2, `\label{matrices}`: the recurrence for `c(n)` contains a typographical reference
  `5 b(n - 2)` in place of `5 c(n - 2)`; `cRec` uses `5 * cRec (n + 2) - 5 * cRec (n + 1) + cRec n`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

private lemma zpow_eq_of_add {G : Type*} [Group G] (g : G) (f : ℤ → G)
    (h0 : f 0 = 1) (h1 : f 1 = g) (hadd : ∀ a b, f (a + b) = f a * f b) (k : ℤ) :
    g ^ k = f k := by
  induction k using Int.induction_on with
  | zero => simp [h0]
  | succ k ih => rw [zpow_add, zpow_one, ih, ← h1, ← hadd]
  | pred k ih =>
    have heq : f (-↑k - 1) * f 1 = f (-↑k) := by rw [← hadd]; congr 1; ring
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih]; symm
    rw [eq_mul_inv_iff_mul_eq, ← h1, ← heq, sub_eq_add_neg]

private def matGZpowAux (i : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, i, 0; 0, 1, 0; 0, 0, 1], by rw [Matrix.det_fin_three]; simp⟩

private def matSZpowAux (i : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![2 * i + 1, -2 * i, i; 2 * i, -(2 * i - 1), i; 0, 0, 1], by
    rw [Matrix.det_fin_three]; simp; ring⟩

/-- Explicit formula for `matG ^ i` for all `i : ℤ`. -/
theorem matG_zpow (i : ℤ) :
    ((matG ^ i : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![1, i, 0; 0, 1, 0; 0, 0, 1] := by
  have h := zpow_eq_of_add matG matGZpowAux
    (Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [matGZpowAux]))
    (Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [matGZpowAux]))
    (fun a b ↦ Subtype.ext (by
      ext r c; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> simp [matGZpowAux, add_comm])) i
  rw [h]; rfl

/-- Explicit formula for `matS ^ i` for all `i : ℤ`. -/
theorem matS_zpow (i : ℤ) :
    ((matS ^ i : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![2 * i + 1, -2 * i, i; 2 * i, -(2 * i - 1), i; 0, 0, 1] := by
  have h := zpow_eq_of_add matS matSZpowAux
    (Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [matSZpowAux]))
    (Subtype.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [matSZpowAux]))
    (fun a b ↦ Subtype.ext (by
      ext r c; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases r <;> fin_cases c <;> simp [matSZpowAux] <;> ring)) i
  rw [h]; rfl

/-- Explicit formula for `matS ^ i * matG` for all `i : ℤ`. -/
theorem matS_zpow_mul_matG (i : ℤ) :
    ((matS ^ i * matG : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![2 * i + 1, 1, i; 2 * i, 1, i; 0, 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, matS_zpow i, coe_matG]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Shifted sequence for `aRec` indexed on `ℕ`. -/
def aRecNat : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 4 * aRecNat (n + 1) - aRecNat n
@[simp] theorem aRecNat_zero : aRecNat 0 = 1 := rfl
@[simp] theorem aRecNat_one : aRecNat 1 = 1 := rfl
theorem aRecNat_succ_succ (n : ℕ) : aRecNat (n + 2) = 4 * aRecNat (n + 1) - aRecNat n := rfl

/-- Sequence `a(n)` (for `n : ℤ`), with `a(-1) = 1`, `a(0) = 1`, `a(1) = 3`, and
`a(n + 2) = 4 * a(n + 1) - a(n)`. -/
def aRec (n : ℤ) : ℤ :=
  if 0 ≤ n + 1 then aRecNat (n + 1).toNat else aRecNat (-n - 2).toNat
theorem aRec_def (n : ℤ) :
    aRec n = if 0 ≤ n + 1 then aRecNat (n + 1).toNat else aRecNat (-n - 2).toNat := rfl
@[simp] theorem aRec_neg_one : aRec (-1) = 1 := by simp [aRec_def]
@[simp] theorem aRec_zero : aRec 0 = 1 := by simp [aRec_def]
@[simp] theorem aRec_one : aRec 1 = 3 := by simp [aRec_def]; rfl

theorem aRec_add_two {n : ℤ} (hn : -1 ≤ n) :
    aRec (n + 2) = 4 * aRec (n + 1) - aRec n := by
  let m : ℕ := (n + 1).toNat
  have hm : (m : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  have hn0 : 0 ≤ n + 1 := by omega
  have hn1 : 0 ≤ (n + 1) + 1 := by omega
  have hn2 : 0 ≤ (n + 2) + 1 := by omega
  simp only [aRec_def, hn0, hn1, hn2, ite_true]
  rw [show ((n + 2) + 1).toNat = m + 2 by omega, show ((n + 1) + 1).toNat = m + 1 by omega,
    show (n + 1).toNat = m from rfl, aRecNat_succ_succ]

/-- Sequence `b(n)` satisfying `b(0) = 0`, `b(1) = 1`, and `b(n + 2) = 4 * b(n + 1) - b(n)`. -/
def bRec : ℕ → ℤ | 0 => 0 | 1 => 1 | n + 2 => 4 * bRec (n + 1) - bRec n
@[simp] theorem bRec_zero : bRec 0 = 0 := rfl
@[simp] theorem bRec_one : bRec 1 = 1 := rfl
theorem bRec_succ_succ (n : ℕ) : bRec (n + 2) = 4 * bRec (n + 1) - bRec n := rfl

/-- Sequence `c(n)` satisfying `c(0) = 0`, `c(1) = 1`, `c(2) = 5`, and
`c(n + 3) = 5 * c(n + 2) - 5 * c(n + 1) + c(n)`. -/
def cRec : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 5 | n + 3 => 5 * cRec (n + 2) - 5 * cRec (n + 1) + cRec n
@[simp] theorem cRec_zero : cRec 0 = 0 := rfl
@[simp] theorem cRec_one : cRec 1 = 1 := rfl
@[simp] theorem cRec_two : cRec 2 = 5 := rfl
theorem cRec_succ_succ_succ (n : ℕ) :
    cRec (n + 3) = 5 * cRec (n + 2) - 5 * cRec (n + 1) + cRec n := rfl

/-- Sequence `d(n)` satisfying `d(0) = 0`, `d(1) = 2`, and `d(n + 2) = 4 * d(n + 1) - d(n)`. -/
def dRec : ℕ → ℤ | 0 => 0 | 1 => 2 | n + 2 => 4 * dRec (n + 1) - dRec n
@[simp] theorem dRec_zero : dRec 0 = 0 := rfl
@[simp] theorem dRec_one : dRec 1 = 2 := rfl
theorem dRec_succ_succ (n : ℕ) : dRec (n + 2) = 4 * dRec (n + 1) - dRec n := rfl

private lemma aRec_mul_three_add_two_mul_bRec (n : ℕ) :
    3 * aRec n + 2 * bRec n = aRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · have ha2 : aRec 2 = 11 := by
        rw [show (2 : ℤ) = 0 + 2 by norm_num, aRec_add_two (by norm_num)]; simp
      simp [ha2]
    · have h1 : 3 * aRec ((n : ℤ) + 1) + 2 * bRec (n + 1) = aRec ((n : ℤ) + 2) := by
        simpa [Nat.cast_add, add_assoc] using ih (n + 1) (by omega)
      have h0 : 3 * aRec (n : ℤ) + 2 * bRec n = aRec ((n : ℤ) + 1) := by simpa using ih n (by omega)
      have ha1 := aRec_add_two (n := (n : ℤ)) (by omega)
      have ha2 : aRec ((n : ℤ) + 3) = 4 * aRec ((n : ℤ) + 2) - aRec ((n : ℤ) + 1) := by
        simpa [add_assoc] using aRec_add_two (n := (n : ℤ) + 1) (by omega)
      rw [bRec_succ_succ]; push_cast
      rw [show (n : ℤ) + 1 + 1 + 1 = (n : ℤ) + 3 by ring,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, ha2]; linarith

private lemma aRec_add_bRec (n : ℕ) : aRec n + bRec n = bRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [bRec_succ_succ]
    · have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      have ha1 := aRec_add_two (n := (n : ℤ)) (by omega)
      rw [bRec_succ_succ, bRec_succ_succ]; push_cast at h1 h0 ⊢
      rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, ha1]; linarith

private lemma cRec_succ_sub (n : ℕ) : cRec (n + 1) - cRec n = bRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [bRec_succ_succ]
    · have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      rw [cRec_succ_succ_succ, bRec_succ_succ]; linarith

private lemma dRec_mul_three_add_two_mul_aRec_sub (n : ℕ) :
    3 * dRec n + 2 * aRec ((n : ℤ) - 1) = dRec (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [dRec_succ_succ]
    · have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      have ha1 := aRec_add_two (n := (n : ℤ) - 1) (by omega)
      rw [dRec_succ_succ, dRec_succ_succ]; push_cast at h1 h0 ⊢
      rw [show (n : ℤ) + 1 + 1 - 1 = (n : ℤ) - 1 + 2 by ring, ha1,
        show (n : ℤ) - 1 + 1 = (n : ℤ) + 1 - 1 by ring]; linarith

private lemma dRec_add_aRec_sub (n : ℕ) : dRec n + aRec ((n : ℤ) - 1) = aRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      have ha1 := aRec_add_two (n := (n : ℤ) - 1) (by omega)
      have ha2 := aRec_add_two (n := (n : ℤ)) (by omega)
      rw [dRec_succ_succ]; push_cast at h1 h0 ⊢
      rw [show (n : ℤ) + 1 + 1 - 1 = (n : ℤ) - 1 + 2 by ring, ha1,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, ha2,
        show (n : ℤ) - 1 + 1 = (n : ℤ) + 1 - 1 by ring]; linarith

/-- Explicit formula for `(matS * matG) ^ i` for all `i : ℕ`. -/
theorem matS_mul_matG_pow (i : ℕ) :
    (((matS * matG) ^ i : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![aRec i, bRec i, cRec i; dRec i, aRec ((i : ℤ) - 1), bRec i; 0, 0, 1] := by
  induction i with
  | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
  | succ i ih =>
    let sg : Matrix (Fin 3) (Fin 3) ℤ := !![3, 1, 1; 2, 1, 1; 0, 0, 1]
    have hsg : (matS : Matrix (Fin 3) (Fin 3) ℤ) * (matG : Matrix (Fin 3) (Fin 3) ℤ) = sg := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [sg, Matrix.mul_apply, Fin.sum_univ_three]
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, Matrix.SpecialLinearGroup.coe_mul, hsg]
    ext a b; fin_cases a <;> fin_cases b <;> simp [sg, Matrix.mul_apply, Fin.sum_univ_three]
    · have h := aRec_mul_three_add_two_mul_bRec i; linarith
    · have h := aRec_add_bRec i; linarith
    · have h1 := aRec_add_bRec i; have h2 := cRec_succ_sub i; linarith
    · have h := dRec_mul_three_add_two_mul_aRec_sub i; linarith
    · have h := dRec_add_aRec_sub i; linarith
    · have h1 := dRec_add_aRec_sub i; have h2 := aRec_add_bRec i; linarith

theorem evalWord_of_true_pow (i : ℕ) :
    evalWord (FreeMonoid.of true ^ i) (1, 1) = ((i : ℤ) + 1, (i : ℤ) + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', evalWord_mul, ih, evalWord_of_true, affS_mk]; ext <;> dsimp <;> omega

theorem evalWord_of_false_pow (j : ℕ) (p : ℤ × ℤ) :
    evalWord (FreeMonoid.of false ^ j) p = (p.1 + (j : ℤ) * p.2, p.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', evalWord_mul, ih, evalWord_of_false, affG_mk]; ext <;> dsimp; ring

/-- Every diagonal entry of `F` equals `1`. -/
theorem F_diag_eq_one (k : ℕ) : F k k = 1 := by
  cases k with
  | zero => exact F_zero_zero
  | succ i =>
    exact F_eq_one_of_evalWord (FreeMonoid.of true ^ i) (by rw [evalWord_of_true_pow]; simp)

/-- If `n ≥ 1` and `k ∣ n`, then `F n k = 1`. -/
theorem F_eq_one_of_dvd {n k : ℕ} (hn : 1 ≤ n) (hk : k ∣ n) : F n k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hn
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at hn
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine F_eq_one_of_evalWord (FreeMonoid.of false ^ j * FreeMonoid.of true ^ i) ?_
  rw [evalWord_mul, evalWord_of_true_pow, evalWord_of_false_pow]
  ext <;> dsimp
  · push_cast [hi, hj]; ring
  · push_cast [hi]; ring

/-- Number-of-divisors lower bound: `n.divisors.card ≤ F_rowSum n` for all `n ≥ 1`. -/
theorem card_divisors_le_F_rowSum {n : ℕ} (hn : 1 ≤ n) : n.divisors.card ≤ F_rowSum n := by
  have hsub : n.divisors ⊆ Finset.range (n + 1) := fun k hk ↦ by
    rw [Nat.mem_divisors] at hk; rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_of_dvd (by omega) hk.1
  calc n.divisors.card
    _ = ∑ _k ∈ n.divisors, 1 := by simp
    _ = ∑ k ∈ n.divisors, F n k :=
        Finset.sum_congr rfl fun k hk ↦ (F_eq_one_of_dvd hn (Nat.dvd_of_mem_divisors hk)).symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), F n k := Finset.sum_le_sum_of_subset hsub
    _ = F_rowSum n := (F_rowSum_def n).symm

/-- `ArithmeticFunction.sigma 0 n ≤ F_rowSum n` for all `n ≥ 1`. -/
theorem sigma_zero_le_F_rowSum {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.sigma 0 n ≤ F_rowSum n := by
  simpa [ArithmeticFunction.sigma_apply] using card_divisors_le_F_rowSum hn

/-- Integer-indexed extension of `c(n)` with `c(k) = 0` for `k ≤ 0`. -/
def cRecInt (n : ℤ) : ℤ := if 0 ≤ n then cRec n.toNat else 0

theorem cRecInt_nonpos {k : ℤ} (hk : k ≤ 0) : cRecInt k = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [cRecInt]
  · simp [cRecInt, show ¬ (0 ≤ k) by omega]

theorem cRecInt_add_three {n : ℤ} (hn : 0 ≤ n) :
    cRecInt (n + 3) = 5 * cRecInt (n + 2) - 5 * cRecInt (n + 1) + cRecInt n := by
  let m : ℕ := n.toNat
  have hm : (m : ℤ) = n := Int.toNat_of_nonneg hn
  have hn0 : 0 ≤ n := hn
  have hn1 : 0 ≤ n + 1 := by omega
  have hn2 : 0 ≤ n + 2 := by omega
  have hn3 : 0 ≤ n + 3 := by omega
  simp only [cRecInt, hn0, hn1, hn2, hn3, ite_true]
  rw [show (n + 3).toNat = m + 3 by omega, show (n + 2).toNat = m + 2 by omega,
    show (n + 1).toNat = m + 1 by omega, show n.toNat = m from rfl, cRec_succ_succ_succ]

/-- Recurrence for OEIS A001571 (`b(j) + c(j)`): `u(j + 3) = 5 u(j + 2) - 5 u(j + 1) + u(j)`. -/
theorem bRec_add_cRec_succ_succ_succ (j : ℕ) :
    bRec (j + 3) + cRec (j + 3) =
      5 * (bRec (j + 2) + cRec (j + 2)) - 5 * (bRec (j + 1) + cRec (j + 1)) +
        (bRec j + cRec j) := by
  have hb1 := bRec_succ_succ j
  have hb2 := bRec_succ_succ (j + 1)
  have hc := cRec_succ_succ_succ j
  linarith

end Papers.arxiv_2102_02739
