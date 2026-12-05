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

public import Papers.arxiv_2102_02739.MatrixPowers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Recursion and Periodic / Polynomial Entry Families of $F$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Sections 3 and 5 of Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$*
(`arXiv:2102.02739`).

## Main declarations

* `evalWord_of_true_pow_mul_of_false`: action of $S^i G$ on $\mathbb{Z}^2$.
* `F_eq_F_sub_mod`: modular recursion $F_{n,k} = F_{n-k, k \bmod (2n-2k+1)}$ for $k \le n$.
* `F_eq_of_modular_rec`: uniqueness characterization of $F$ by the modular recursion and initial
  conditions.
* `F_subdiag_periodic`, `F_subdiag_periodic_add`: periodicity of subdiagonals (period $2a+1$ for
  $a \le n$, or indexed by $a + k$).
* `F_col_periodic`, `F_col_periodic_of_le_two_mul`: periodicity of columns (period $a$ for
  $a \le n$, and more generally $a \le 2n$).
* `F_kdj_eq_one`: four-parameter family of `1`-entries
  $F_{kd + id + j(i+1)(2(k-1)d + 1),\, d + j(2(k-1)d + 1)} = 1$ for $k > 0$.
* `F_three_mul_add_two_eq_one`, `F_five_mul_add_four_eq_one`: linear families
  $F_{3t+2, 2t+2} = 1$ and $F_{5t+4, 2t+2} = 1$.

## Source correspondence

* Section 3:
  * `\label{lemma}`, `\label{ric}`: `F_eq_F_sub_mod`, `F_eq_of_modular_rec`.
* Section 5:
  * Theorem 5.1: `F_subdiag_periodic`, `F_subdiag_periodic_add`, `F_col_periodic`,
    `F_col_periodic_of_le_two_mul`.
  * `\label{kdj}`: `F_kdj_eq_one`.
  * `\label{tredue}`: `F_three_mul_add_two_eq_one`, `F_five_mul_add_four_eq_one`.

## Formalization notes

* Section 3, `\label{lemma}`: the prose describes $h$ as "the remainder of $2n-2k+1$ in the
  division by $k$" while immediately giving the intended symbolic condition
  $h \equiv k \pmod{2n-2k+1}$ with $0 \le h \le 2n-2k$; `F_eq_F_sub_mod` uses
  `k % (2 * n - 2 * k + 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Action of `S ^ i * G` on `ℤ × ℤ`: `(x, y) ↦ ((2i + 1)x + y + i, 2ix + y + i)`. -/
theorem evalWord_of_true_pow_mul_of_false (i : ℕ) (p : ℤ × ℤ) :
    evalWord (FreeMonoid.of true ^ i * FreeMonoid.of false) p =
      ((2 * (i : ℤ) + 1) * p.1 + p.2 + (i : ℤ), 2 * (i : ℤ) * p.1 + p.2 + (i : ℤ)) := by
  induction i with
  | zero =>
    rw [pow_zero, one_mul, evalWord_of_false, affG_def]
    ext <;> dsimp <;> ring
  | succ i ih =>
    rw [pow_succ', mul_assoc, evalWord_mul, ih, evalWord_of_true, affS_mk]
    ext <;> dsimp <;> ring

private lemma freeMonoid_eq_pow_or_pow_mul_false (w : FreeMonoid Bool) :
    (∃ r : ℕ, w = FreeMonoid.of true ^ r) ∨
      ∃ (i : ℕ) (u : FreeMonoid Bool), w = FreeMonoid.of true ^ i * FreeMonoid.of false * u := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact Or.inl ⟨0, rfl⟩
  | of_mul b v ih =>
    cases b
    · exact Or.inr ⟨0, v, by simp⟩
    · rcases ih with ⟨r, rfl⟩ | ⟨i, u, rfl⟩
      · exact Or.inl ⟨r + 1, by rw [pow_succ']⟩
      · exact Or.inr ⟨i + 1, u, by rw [pow_succ', ← mul_assoc, ← mul_assoc]⟩

/-- Modular recursion for `F`: for every `k ≤ n`,
`F n k = F (n - k) (k % (2 * n - 2 * k + 1))`. -/
theorem F_eq_F_sub_mod {n k : ℕ} (hkn : k ≤ n) :
    F n k = F (n - k) (k % (2 * n - 2 * k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rcases Nat.eq_or_lt_of_le hkn with rfl | hkn_lt
    · simp [F_diag_eq_one, Nat.mod_one]
    · set x := n - k
      set m := 2 * x + 1
      set h := k % m
      set i := k / m
      have hx_pos : 0 < x := by omega
      have hm_pos : 0 < m := by omega
      have hdiv : m * i + h = k := Nat.div_add_mod k m
      have hh_lt : h < m := Nat.mod_lt k hm_pos
      have h_step : evalWord (FreeMonoid.of true ^ i * FreeMonoid.of false) ((x : ℤ), (h : ℤ)) =
          ((n : ℤ), (k : ℤ)) := by
        rw [evalWord_of_true_pow_mul_of_false]
        have hk_eq : (k : ℤ) = (2 * (x : ℤ) + 1) * (i : ℤ) + (h : ℤ) := by exact_mod_cast hdiv.symm
        have hn_eq : (n : ℤ) = (x : ℤ) + (k : ℤ) := by
          have : n = x + k := by omega
          exact_mod_cast this
        ext <;> dsimp <;> linarith
      have hpos_iff : 0 < F n k ↔ 0 < F x h := by
        constructor
        · intro hFnk
          obtain ⟨w, hw⟩ := (F_pos_iff_mem_orbit (by omega) hk_pos).mp hFnk
          rcases freeMonoid_eq_pow_or_pow_mul_false w with ⟨r, rfl⟩ | ⟨i', u, rfl⟩
          · rw [evalWord_of_true_pow] at hw
            have h1 := congrArg Prod.fst hw; have h2 := congrArg Prod.snd hw; dsimp at h1 h2
            omega
          · obtain ⟨hy1, hyx⟩ := evalWord_one_one_bounds u
            let x' : ℕ := (evalWord u (1, 1)).1.toNat
            let y' : ℕ := (evalWord u (1, 1)).2.toNat
            have hx' : (x' : ℤ) = (evalWord u (1, 1)).1 := by dsimp [x']; omega
            have hy' : (y' : ℤ) = (evalWord u (1, 1)).2 := by dsimp [y']; omega
            have hu : evalWord u (1, 1) = ((x' : ℤ), (y' : ℤ)) := Prod.ext hx'.symm hy'.symm
            rw [evalWord_mul, hu, evalWord_of_true_pow_mul_of_false] at hw
            have h1 := congrArg Prod.fst hw; have h2 := congrArg Prod.snd hw; dsimp at h1 h2
            have hxx' : x = x' := by
              have hxn : (x : ℤ) = (n : ℤ) - (k : ℤ) := by dsimp [x]; omega
              have : (x : ℤ) = (x' : ℤ) := by
                calc (x : ℤ) = (n : ℤ) - (k : ℤ) := hxn
                  _ = ((2 * (i' : ℤ) + 1) * (x' : ℤ) + (y' : ℤ) + (i' : ℤ)) -
                        (2 * (i' : ℤ) * (x' : ℤ) + (y' : ℤ) + (i' : ℤ)) := by rw [← h1, ← h2]
                  _ = (x' : ℤ) := by ring
              exact_mod_cast this
            have hy_lt : y' < m := by dsimp [m]; omega
            have hk_eq' : k = m * i' + y' := by
              have : (k : ℤ) = ((m * i' + y' : ℕ) : ℤ) := by
                dsimp [m]
                calc (k : ℤ) = 2 * (i' : ℤ) * (x' : ℤ) + (y' : ℤ) + (i' : ℤ) := h2.symm
                  _ = (2 * (x : ℤ) + 1) * (i' : ℤ) + (y' : ℤ) := by rw [hxx']; ring
              exact_mod_cast this
            have hh_eq : y' = h := by
              have := congrArg (· % m) hk_eq'
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt] at this
              exact this.symm
            rw [hxx', ← hh_eq]
            exact (F_pos_iff_mem_orbit (by omega) (by omega)).mpr ⟨u, hu⟩
        · intro hFxh
          have hh_pos : 0 < h := by
            rcases pos_of_F_pos hFxh with ⟨hx0, _⟩ | ⟨hh1, _⟩
            · omega
            · omega
          obtain ⟨u, hu⟩ := (F_pos_iff_mem_orbit hx_pos hh_pos).mp hFxh
          have hw : evalWord (FreeMonoid.of true ^ i * FreeMonoid.of false * u) (1, 1) =
              ((n : ℤ), (k : ℤ)) := by
            rw [evalWord_mul, hu, h_step]
          exact F_pos_iff_eq_one.mpr (F_eq_one_of_evalWord _ hw)
      have hm_eq : 2 * n - 2 * k + 1 = m := by dsimp [m, x]; omega
      rw [hm_eq]; change F n k = F x h
      rcases F_zero_or_one n k with hl | hl <;> rcases F_zero_or_one x h with hr | hr <;>
        simp_all

/-- Uniqueness characterization of `F`: any matrix `M : ℕ → ℕ → ℕ` equal to `1` at `(0, 0)`,
`0` off `1 ≤ k ≤ n` (except `(0, 0)`), and satisfying the modular recursion agrees with `F`. -/
theorem F_eq_of_modular_rec (M : ℕ → ℕ → ℕ)
    (h00 : M 0 0 = 1)
    (hzero : ∀ n, 0 < n → M n 0 = 0)
    (hlt : ∀ n k, n < k → M n k = 0)
    (hrec : ∀ n k, k ≤ n → M n k = M (n - k) (k % (2 * n - 2 * k + 1)))
    (n k : ℕ) : M n k = F n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hkn : k ≤ n
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · rw [h00, F_zero_zero]
        · rw [hzero n hn_pos, F_pos_zero hn_pos]
      · rw [hrec n k hkn, F_eq_F_sub_mod hkn]
        exact ih (n - k) (by omega) _
    · rw [hlt n k (by omega), F_eq_zero_of_lt (by omega)]

/-- Periodicity of subdiagonals of `F`: for every `a : ℕ` and every `n ≥ a`, the `a`-th
subdiagonal satisfies `F (n + (2 * a + 1)) ((n + (2 * a + 1)) - a) = F n (n - a)`. -/
theorem F_subdiag_periodic (a n : ℕ) (hn : a ≤ n) :
    F (n + (2 * a + 1)) ((n + (2 * a + 1)) - a) = F n (n - a) := by
  have h1 : (n + (2 * a + 1)) - a ≤ n + (2 * a + 1) := by omega
  have h2 : n - a ≤ n := by omega
  rw [F_eq_F_sub_mod h1, F_eq_F_sub_mod h2]
  have hsub1 : n + (2 * a + 1) - (n + (2 * a + 1) - a) = a := by omega
  have hsub2 : n - (n - a) = a := by omega
  have hd1 : 2 * (n + (2 * a + 1)) - 2 * (n + (2 * a + 1) - a) + 1 = 2 * a + 1 := by omega
  have hd2 : 2 * n - 2 * (n - a) + 1 = 2 * a + 1 := by omega
  have hmod : (n + (2 * a + 1) - a) % (2 * a + 1) = (n - a) % (2 * a + 1) := by
    rw [show n + (2 * a + 1) - a = (n - a) + (2 * a + 1) by omega, Nat.add_mod_right]
  rw [hsub1, hsub2, hd1, hd2, hmod]

/-- Additive-index periodicity of subdiagonals of `F`: for all `a k : ℕ`,
`F (a + (k + (2 * a + 1))) (k + (2 * a + 1)) = F (a + k) k`. -/
theorem F_subdiag_periodic_add (a k : ℕ) :
    F (a + (k + (2 * a + 1))) (k + (2 * a + 1)) = F (a + k) k := by
  have h := F_subdiag_periodic a (a + k) (Nat.le_add_right a k)
  rwa [Nat.add_assoc a k (2 * a + 1), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h

/-- Periodicity of columns of `F`: for all `a n : ℕ` with `a ≤ 2 * n`,
column `a` satisfies `F (n + a) a = F n a`. -/
theorem F_col_periodic_of_le_two_mul {a n : ℕ} (hn : a ≤ 2 * n) :
    F (n + a) a = F n a := by
  rw [F_eq_F_sub_mod (Nat.le_add_left a n)]
  have hsub : n + a - a = n := Nat.add_sub_cancel n a
  have hden : 2 * (n + a) - 2 * a + 1 = 2 * n + 1 := by omega
  have hmod : a % (2 * n + 1) = a := Nat.mod_eq_of_lt (by omega)
  rw [hsub, hden, hmod]

/-- Periodicity of columns of `F`: for all `a n : ℕ` with `a ≤ n`,
column `a` satisfies `F (n + a) a = F n a`. -/
theorem F_col_periodic (a n : ℕ) (hn : a ≤ n) :
    F (n + a) a = F n a :=
  F_col_periodic_of_le_two_mul (by omega)

private lemma evalWord_of_true_pow_on_pair (j : ℕ) (p : ℤ × ℤ) :
    evalWord (FreeMonoid.of true ^ j) p =
      ((2 * (j : ℤ) + 1) * p.1 - 2 * (j : ℤ) * p.2 + (j : ℤ),
       2 * (j : ℤ) * p.1 - (2 * (j : ℤ) - 1) * p.2 + (j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', evalWord_mul, ih, evalWord_of_true, affS_mk]
    ext <;> dsimp <;> ring

/-- Four-parameter family of `1`-entries in `F`: for all `k, d, i, j : ℕ` with `0 < k`,
`F (k * d + i * d + j * (i + 1) * (2 * (k - 1) * d + 1)) (d + j * (2 * (k - 1) * d + 1)) = 1`. -/
theorem F_kdj_eq_one {k d i j : ℕ} (hk : 0 < k) :
    F (k * d + i * d + j * (i + 1) * (2 * (k - 1) * d + 1))
      (d + j * (2 * (k - 1) * d + 1)) = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [mul_zero, zero_add, mul_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact @F_eq_one_of_dvd (j * (i + 1)) j (Nat.mul_pos hj (Nat.succ_pos i)) ⟨i + 1, by ring⟩
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    let w : FreeMonoid Bool :=
      FreeMonoid.of false ^ i * FreeMonoid.of true ^ j * FreeMonoid.of false ^ k' *
        FreeMonoid.of true ^ d'
    refine F_eq_one_of_evalWord w ?_
    dsimp [w]
    rw [evalWord_mul, evalWord_mul, evalWord_mul, evalWord_of_true_pow,
      evalWord_of_false_pow, evalWord_of_true_pow_on_pair, evalWord_of_false_pow]
    ext <;> dsimp
    · push_cast [hk', hd']; ring
    · push_cast [hk', hd']; ring

/-- Linear family `F (3 * t + 2) (2 * t + 2) = 1` for all `t : ℕ`. -/
theorem F_three_mul_add_two_eq_one (t : ℕ) : F (3 * t + 2) (2 * t + 2) = 1 := by
  have h := F_kdj_eq_one (k := t + 1) (d := 1) (i := 0) (j := 1) (by omega)
  convert h using 2 <;> omega

/-- Linear family `F (5 * t + 4) (2 * t + 2) = 1` for all `t : ℕ`. -/
theorem F_five_mul_add_four_eq_one (t : ℕ) : F (5 * t + 4) (2 * t + 2) = 1 := by
  have h1 : 2 * t + 2 ≤ 5 * t + 4 := by omega
  rw [F_eq_F_sub_mod h1]
  have hsub : 5 * t + 4 - (2 * t + 2) = 3 * t + 2 := by omega
  have hmod : (2 * t + 2) % (2 * (5 * t + 4) - 2 * (2 * t + 2) + 1) = 2 * t + 2 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hsub, hmod]
  exact F_three_mul_add_two_eq_one t

/-- Fast computable evaluator for `F n k` via bounded modular reduction. -/
def FRecFuel : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => if n = 0 ∧ k = 0 then 1 else 0
  | fuel + 1, n, k =>
      if k = 0 then (if n = 0 then 1 else 0)
      else if k ≤ n then FRecFuel fuel (n - k) (k % (2 * n - 2 * k + 1))
      else 0

private lemma FRecFuel_eq_F (fuel n k : ℕ) (hfn : n ≤ fuel) : FRecFuel fuel n k = F n k := by
  induction fuel generalizing n k with
  | zero =>
    have hn0 : n = 0 := Nat.le_zero.mp hfn
    subst hn0
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [FRecFuel]
    · simp [FRecFuel, hk_pos.ne', F_eq_zero_of_lt hk_pos]
  | succ fuel ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [FRecFuel]
      · simp [FRecFuel, hn_pos.ne', F_pos_zero hn_pos]
    · by_cases hkn : k ≤ n
      · rw [FRecFuel, ite_eq_right hk_pos.ne', ite_eq_left hkn, ih _ _ (by omega),
          ← F_eq_F_sub_mod hkn]
      · rw [FRecFuel, ite_eq_right hk_pos.ne', ite_eq_right hkn, F_eq_zero_of_lt (by omega)]

/-- Fast computable evaluator for `F n k` via the modular recursion. -/
def FRec (n k : ℕ) : ℕ := FRecFuel n n k

theorem FRec_eq_F (n k : ℕ) : FRec n k = F n k :=
  FRecFuel_eq_F n n k le_rfl

private def FRecRowSum (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), FRec n k

private lemma FRecRowSum_eq_F_rowSum (n : ℕ) : FRecRowSum n = F_rowSum n := by
  rw [FRecRowSum, F_rowSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ FRec_eq_F n k

/-- Initial values of `{F_n}_{n ≥ 0}` for `0 ≤ n ≤ 17` (Section 1, line 149). -/
theorem F_rowSum_first_values :
    (List.range 18).map F_rowSum = [1, 1, 2, 2, 3, 3, 4, 2, 6, 5, 4, 4, 6, 5, 8, 6, 6, 6] := by
  have hmap : (List.range 18).map F_rowSum = (List.range 18).map FRecRowSum :=
    List.map_congr_left fun n _ ↦ (FRecRowSum_eq_F_rowSum n).symm
  rw [hmap]
  decide

end Papers.arxiv_2102_02739
