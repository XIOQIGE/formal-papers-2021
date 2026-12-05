module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2111_13745.FixedPoints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Digit Permutations and Explicit Finite-Field Bijections

This module formalizes the recursive permutations $\pi_{p^n, I}$ and $\pi_{p^n}$ on
$\{0, \dots, p^n - 1\}$, their big-endian base-$p$ and base-$2$ digit characterizations, the
least-significant-digit step formula for $\pi_{p^n, I}(p b + d)$, the explicit bijections
$B_{\alpha, I} : \mathrm{FP}(g_{p,I}^n) \simeq \mathbb{F}_{p^n}$ and
$B_\alpha : \mathrm{FP}(g_p^n) \simeq \mathbb{F}_{p^n}$ intertwining $g_{p,I}$ and $g_p$ with the
Frobenius $p$-th power map $z \mapsto z^p$, the multiplicative index formula under $B_\alpha$, and
the concrete permutation and finite-field table benchmarks (`arXiv:2111.13745v3`, `ff2023.tex`,
§1, §4, §6). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.13745».permGenNat`, `Papers.«arxiv-2111.13745».permNat`,
  `Papers.«arxiv-2111.13745».permGen`, `Papers.«arxiv-2111.13745».perm`: recursive permutations
  $\pi_{p^n, I}$ and $\pi_{p^n}$ on `ℕ` and as `Equiv.Perm (Fin (p ^ n))`.
* `Papers.«arxiv-2111.13745».digitBig_perm_zero`, `Papers.«arxiv-2111.13745».digitBig_perm`,
  `Papers.«arxiv-2111.13745».digitBig_perm_two`: base-$p$ and base-$2$ digit characterizations of
  $\pi_{p^n}$.
* `Papers.«arxiv-2111.13745».permGenNat_mul_add`: recursive step formula for
  $\pi_{p^n, I}(p b + d)$ in terms of $I_{p^{n-1}}$.
* `Papers.«arxiv-2111.13745».isPrimitiveRoot_iff_generates_units`: equivalence between
  `IsPrimitiveRoot α (p ^ n - 1)` and generating the multiplicative group $F^\times$.
* `Papers.«arxiv-2111.13745».bijAlphaGen`, `Papers.«arxiv-2111.13745».bijAlpha`,
  `Papers.«arxiv-2111.13745».bijAlphaGen_pow_eq`, `Papers.«arxiv-2111.13745».bijAlpha_pow_eq`:
  explicit bijections intertwining $g_{p,I}$ and $g_p$ with the $p$-th power map on $F$.
* `Papers.«arxiv-2111.13745».posMod`, `Papers.«arxiv-2111.13745».bijAlpha_mul_fixedPt`:
  multiplicative law $B_\alpha(x_i) B_\alpha(x_j) = B_\alpha(x_r)$.

## Source correspondence

* `ff2023.tex`, §1, Definition 1.4: `permNat`, `perm`, `permNat_succ_of_bounds`.
* `ff2023.tex`, §1, Example 1.5: `perm_two_one_vals` .. `perm_three_three_vals`.
* `ff2023.tex`, §1, Definition 1.6 ($B_\alpha$) and Theorem 1.7: `bijAlpha`,
  `bijAlpha_fixedPt_zero`, `bijAlpha_fixedPt_pos`, `bijAlpha_pow_eq`.
* `ff2023.tex`, §4, Proposition 4.1: `digitBig_perm_zero`, `digitBig_perm`.
* `ff2023.tex`, §4, Proposition 4.2: `digitBig_perm_two`.
* `ff2023.tex`, §4, Example 4.3: `perm_two_four_vals`, `bijAlpha_two_four_conway_rows`,
  `bijAlpha_two_four_conway_table`.
* `ff2023.tex`, §4, Proposition 4.4: `posMod`, `bijAlpha_mul_fixedPt`.
* `ff2023.tex`, §6, Definition 6.5: `permGenNat`, `permGen`, `permGenNat_succ_of_bounds`.
* `ff2023.tex`, §6, Example 6.6: `permGen_two_empty_one_vals` ..
  `permGen_three_empty_three_vals`.
* `ff2023.tex`, §6, Proposition 6.8: `permGenNat_succ_mul_add`, `permGenNat_mul_add`.
* `ff2023.tex`, §6, Definition 6.9 ($B_{\alpha, I}$) and Theorem 6.10: `bijAlphaGen`,
  `bijAlphaGen_pow_eq`.
* `ff2023.tex`, §6, Example 6.11 (permutations): `permGen_three_singleton_two_two_vals`,
  `permGen_three_singleton_two_three_vals`.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped BigOperators

/-! ### 1. Recursive Permutations $\pi_{p^n, I}$ and $\pi_{p^n}$ -/

/-- Recursive natural-number map underlying the generalized permutation $\pi_{p^n, I}$ on
$\{0, \dots, p^n - 1\}$. -/
def permGenNat (p : ℕ) (I : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    let a := k / p ^ n
    let r := k % p ^ n
    a * p ^ n + if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r)

/-- At level `0`, `permGenNat` returns `0`. -/
@[simp]
theorem permGenNat_zero (p : ℕ) (I : Finset ℕ) (k : ℕ) :
    permGenNat p I 0 k = 0 := by
  rfl

/-- Unfolding equation for `permGenNat p I (n + 1) k` in terms of quotient and remainder modulo
`p ^ n`. -/
theorem permGenNat_succ (p : ℕ) (I : Finset ℕ) (n k : ℕ) :
    permGenNat p I (n + 1) k =
      let a := k / p ^ n
      let r := k % p ^ n
      a * p ^ n + if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r) := by
  rfl

/-- At level `1`, `permGenNat p I 1` is the identity map. -/
@[simp]
theorem permGenNat_one (p : ℕ) (I : Finset ℕ) (k : ℕ) :
    permGenNat p I 1 k = k := by
  simp [permGenNat_succ]

/-- Recursive formula for `permGenNat p I (n + 1) k` on the subinterval
`a * p ^ n ≤ k < (a + 1) * p ^ n`. -/
theorem permGenNat_succ_of_bounds {p : ℕ} (I : Finset ℕ) {n a k : ℕ}
    (hlo : a * p ^ n ≤ k) (hhi : k < (a + 1) * p ^ n) :
    permGenNat p I (n + 1) k =
      a * p ^ n + if a ∈ I then permGenNat p I n (k - a * p ^ n)
        else permGenNat p I n (p ^ n - (k - a * p ^ n) - 1) := by
  have hhi' : k < a * p ^ n + p ^ n := by
    have heq : (a + 1) * p ^ n = a * p ^ n + p ^ n := by ring
    rwa [heq] at hhi
  have hpn_pos : 0 < p ^ n := by omega
  set r := k - a * p ^ n
  have hk_eq : k = r + a * p ^ n := (Nat.sub_add_cancel hlo).symm
  have hr_lt : r < p ^ n := by omega
  have hdiv : k / p ^ n = a := by
    rw [hk_eq, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hr_lt, zero_add]
  have hmod : k % p ^ n = r := by
    rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  rw [permGenNat_succ, hdiv, hmod, Nat.sub_right_comm]

/-- Recursive natural-number map underlying the continuous-case permutation $\pi_{p^n}$, obtained
from `permGenNat` by taking `I = evenRange p`. -/
def permNat (p n k : ℕ) : ℕ :=
  permGenNat p (evenRange p) n k

/-- Unfolding lemma expressing `permNat` via `permGenNat` with `evenRange p`. -/
theorem permNat_def (p n k : ℕ) :
    permNat p n k = permGenNat p (evenRange p) n k := by
  rfl

/-- At level `0`, `permNat` returns `0`. -/
@[simp]
theorem permNat_zero_level (p k : ℕ) :
    permNat p 0 k = 0 := by
  rfl

/-- At level `1`, `permNat p 1` is the identity map. -/
@[simp]
theorem permNat_one (p k : ℕ) :
    permNat p 1 k = k := by
  simp [permNat_def]

/-- Recursive formula for `permNat p (n + 1) k` on `a * p ^ n ≤ k < (a + 1) * p ^ n` with `a < p`
in terms of the parity of `a`. -/
theorem permNat_succ_of_bounds {p n a k : ℕ} (ha : a < p)
    (hlo : a * p ^ n ≤ k) (hhi : k < (a + 1) * p ^ n) :
    permNat p (n + 1) k =
      if Even a then permNat p n (k - a * p ^ n) + a * p ^ n
      else permNat p n (p ^ n - (k - a * p ^ n) - 1) + a * p ^ n := by
  rw [permNat_def, permGenNat_succ_of_bounds (evenRange p) hlo hhi]
  by_cases hev : Even a <;> simp [permNat_def, mem_evenRange, ha, hev, add_comm]

/-- `permNat p n` fixes `0` for every base `p` and level `n`. -/
@[simp]
theorem permNat_zero (p n : ℕ) :
    permNat p n 0 = 0 := by
  rw [permNat_def]
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · cases n with
      | zero => simp
      | succ m =>
        rw [permGenNat_succ]
        simp [ih]
    · rw [permGenNat_succ]
      have h0 : 0 ∈ evenRange p := mem_evenRange.mpr ⟨hp, Even.zero⟩
      simp [h0, ih]

/-- `permGenNat p I n` maps `{0, ..., p^n - 1}` into `{0, ..., p^n - 1}`. -/
theorem permGenNat_lt {p : ℕ} (I : Finset ℕ) {n k : ℕ} (hk : k < p ^ n) :
    permGenNat p I n k < p ^ n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hk
      · exact hp
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    set a := k / p ^ n
    set r := k % p ^ n
    have ha_lt : a < p := by
      rw [Nat.div_lt_iff_lt_mul hpn_pos]
      simpa [pow_succ'] using hk
    have hr_lt : r < p ^ n := Nat.mod_lt k hpn_pos
    have hr'_lt : p ^ n - 1 - r < p ^ n :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpn_pos zero_lt_one)
    rw [permGenNat_succ]
    change a * p ^ n + (if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r)) <
      p ^ (n + 1)
    have hrec_lt :
        (if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r)) < p ^ n := by
      split_ifs
      · exact ih hr_lt
      · exact ih hr'_lt
    rw [pow_succ']
    calc
      a * p ^ n + (if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r))
        < a * p ^ n + p ^ n := Nat.add_lt_add_left hrec_lt _
      _ = (a + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ ha_lt

/-- `permNat p n` maps `{0, ..., p^n - 1}` into `{0, ..., p^n - 1}`. -/
theorem permNat_lt {p n k : ℕ} (hk : k < p ^ n) :
    permNat p n k < p ^ n := by
  rw [permNat_def]
  exact permGenNat_lt (evenRange p) hk

private def permGenInvNat (p : ℕ) (I : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m =>
    let a := m / p ^ n
    let t := m % p ^ n
    let u := permGenInvNat p I n t
    a * p ^ n + if a ∈ I then u else p ^ n - 1 - u

private lemma permGenInvNat_lt {p : ℕ} (I : Finset ℕ) {n m : ℕ} (hm : m < p ^ n) :
    permGenInvNat p I n m < p ^ n := by
  induction n generalizing m with
  | zero => simp [permGenInvNat]
  | succ n ih =>
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hm
      · exact hp
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    have ha_lt : m / p ^ n < p := by
      rw [Nat.div_lt_iff_lt_mul hpn_pos]
      simpa [pow_succ'] using hm
    have hu_lt : permGenInvNat p I n (m % p ^ n) < p ^ n := ih (Nat.mod_lt m hpn_pos)
    dsimp [permGenInvNat]
    have hrec_lt : (if m / p ^ n ∈ I then permGenInvNat p I n (m % p ^ n)
        else p ^ n - 1 - permGenInvNat p I n (m % p ^ n)) < p ^ n := by
      split_ifs
      · exact hu_lt
      · omega
    rw [pow_succ']
    calc
      m / p ^ n * p ^ n + (if m / p ^ n ∈ I then permGenInvNat p I n (m % p ^ n)
          else p ^ n - 1 - permGenInvNat p I n (m % p ^ n))
        < m / p ^ n * p ^ n + p ^ n := Nat.add_lt_add_left hrec_lt _
      _ = (m / p ^ n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ ha_lt

private lemma permGenInvNat_permGenNat {p : ℕ} (I : Finset ℕ) {n k : ℕ} (hk : k < p ^ n) :
    permGenInvNat p I n (permGenNat p I n k) = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    simp [permGenInvNat, hk0]
  | succ n ih =>
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hk
      · exact hp
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    set a := k / p ^ n
    set r := k % p ^ n
    have hr_lt : r < p ^ n := Nat.mod_lt k hpn_pos
    have hr'_lt : p ^ n - 1 - r < p ^ n :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpn_pos zero_lt_one)
    set s := if a ∈ I then permGenNat p I n r else permGenNat p I n (p ^ n - 1 - r)
    have hs_lt : s < p ^ n := by
      dsimp [s]
      split_ifs
      · exact permGenNat_lt I hr_lt
      · exact permGenNat_lt I hr'_lt
    have hm_eq : permGenNat p I (n + 1) k = s + a * p ^ n := by
      rw [permGenNat_succ]
      exact add_comm _ _
    have hdiv : permGenNat p I (n + 1) k / p ^ n = a := by
      rw [hm_eq, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hs_lt, zero_add]
    have hmod : permGenNat p I (n + 1) k % p ^ n = s := by
      rw [hm_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
    dsimp [permGenInvNat]
    rw [hdiv, hmod]
    by_cases haI : a ∈ I
    · simp only [s, haI, ↓reduceIte, ih hr_lt]
      rw [mul_comm]
      exact Nat.div_add_mod k (p ^ n)
    · simp only [s, haI, ↓reduceIte, ih hr'_lt]
      have hsub : p ^ n - 1 - (p ^ n - 1 - r) = r :=
        Nat.sub_sub_self (Nat.le_pred_of_lt hr_lt)
      rw [hsub, mul_comm]
      exact Nat.div_add_mod k (p ^ n)

private lemma permGenNat_permGenInvNat {p : ℕ} (I : Finset ℕ) {n m : ℕ} (hm : m < p ^ n) :
    permGenNat p I n (permGenInvNat p I n m) = m := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    simp [permGenInvNat, hm0]
  | succ n ih =>
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hm
      · exact hp
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    set a := m / p ^ n
    set t := m % p ^ n
    have ht_lt : t < p ^ n := Nat.mod_lt m hpn_pos
    set u := permGenInvNat p I n t
    have hu_lt : u < p ^ n := permGenInvNat_lt I ht_lt
    set r' := if a ∈ I then u else p ^ n - 1 - u
    have hr'_lt : r' < p ^ n := by
      dsimp [r']
      split_ifs
      · exact hu_lt
      · omega
    have hk_eq : permGenInvNat p I (n + 1) m = r' + a * p ^ n := by
      dsimp [permGenInvNat]
      exact add_comm _ _
    have hdiv : permGenInvNat p I (n + 1) m / p ^ n = a := by
      rw [hk_eq, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hr'_lt, zero_add]
    have hmod : permGenInvNat p I (n + 1) m % p ^ n = r' := by
      rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
    rw [permGenNat_succ, hdiv, hmod]
    by_cases haI : a ∈ I
    · simp only [r', haI, ↓reduceIte]
      rw [ih ht_lt, mul_comm]
      exact Nat.div_add_mod m (p ^ n)
    · simp only [r', haI, ↓reduceIte]
      have hsub : p ^ n - 1 - (p ^ n - 1 - u) = u := by omega
      rw [hsub, ih ht_lt, mul_comm]
      exact Nat.div_add_mod m (p ^ n)

/-- The recursive permutation $\pi_{p^n, I}$ bundled as a permutation of `Fin (p ^ n)`. -/
def permGen (p : ℕ) (I : Finset ℕ) (n : ℕ) : Equiv.Perm (Fin (p ^ n)) where
  toFun k := ⟨permGenNat p I n k.1, permGenNat_lt I k.2⟩
  invFun m := ⟨permGenInvNat p I n m.1, permGenInvNat_lt I m.2⟩
  left_inv k := Fin.ext (permGenInvNat_permGenNat I k.2)
  right_inv m := Fin.ext (permGenNat_permGenInvNat I m.2)

/-- Coercing `permGen p I n k` to `ℕ` yields `permGenNat p I n k.1`. -/
@[simp]
theorem coe_permGen_apply (p : ℕ) (I : Finset ℕ) (n : ℕ) (k : Fin (p ^ n)) :
    (permGen p I n k : ℕ) = permGenNat p I n k.1 := by
  rfl

/-- The continuous-case recursive permutation $\pi_{p^n}$ bundled as a permutation of
`Fin (p ^ n)`. -/
def perm (p n : ℕ) : Equiv.Perm (Fin (p ^ n)) :=
  permGen p (evenRange p) n

/-- Unfolding lemma expressing `perm` as `permGen` with `evenRange p`. -/
theorem perm_def (p n : ℕ) :
    perm p n = permGen p (evenRange p) n := by
  rfl

/-- Coercing `perm p n k` to `ℕ` yields `permNat p n k.1`. -/
@[simp]
theorem coe_perm_apply (p n : ℕ) (k : Fin (p ^ n)) :
    (perm p n k : ℕ) = permNat p n k.1 := by
  rfl

/-- `perm p n` fixes index `0`. -/
theorem perm_zero_mk {p n : ℕ} (h0 : 0 < p ^ n) :
    perm p n ⟨0, h0⟩ = ⟨0, h0⟩ := by
  ext
  simp

/-- The natural-number value of `perm p n` at index `0` is `0`. -/
theorem coe_perm_zero {p n : ℕ} (h0 : 0 < p ^ n) :
    (perm p n ⟨0, h0⟩ : ℕ) = 0 := by
  simp

/-! ### 2. Base-$p$ and Base-$2$ Characterizations of $\pi_{p^n}$ -/

private lemma digitBig_complement_val {p n r : ℕ} (hp : 1 ≤ p) (hr : r < p ^ n) (j : Fin n) :
    digitBig p n (p ^ n - 1 - r) j = p - 1 - digitBig p n r j := by
  have hd : ∀ s : Fin n, digitBig p n r s < p := digitBig_lt hp
  have hd_comp : ∀ s : Fin n, p - 1 - digitBig p n r s < p := fun s ↦ by
    have := hd s
    omega
  have hr_eq : p ^ n - 1 - r = ofDigitsBig p (fun s ↦ p - 1 - digitBig p n r s) := by
    rw [ofDigitsBig_complement hp hd, ofDigitsBig_digitBig hp hr]
  rw [hr_eq, digitBig_ofDigitsBig hp hd_comp]

private lemma sum_filter_lt_succ {n : ℕ} (f : Fin (n + 1) → ℕ) (j : Fin n) :
    ∑ t ∈ Finset.univ.filter (· < j.succ), f t =
      f 0 + ∑ s ∈ Finset.univ.filter (· < j), f s.succ := by
  trans (∑ t : Fin (n + 1), if t < j.succ then f t else 0)
  · simp [Finset.sum_filter]
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos, Fin.succ_lt_succ_iff, Finset.sum_filter]

private lemma digitBig_permNat_aux {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∀ {k : ℕ}, k < p ^ n → ∀ i : Fin n,
      digitBig p n (permNat p n k) i =
        if Even (∑ j ∈ Finset.univ.filter (· < i), digitBig p n (permNat p n k) j) then
          digitBig p n k i
        else
          p - 1 - digitBig p n k i := by
  induction n with
  | zero =>
    intro _ _ i
    exact Fin.elim0 i
  | succ n ih =>
    intro k hk i
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    have hperm_lt : permNat p (n + 1) k < p ^ (n + 1) := permNat_lt hk
    set a₀ := k / p ^ n
    set r := k % p ^ n
    have ha₀_lt : a₀ < p := by
      rw [Nat.div_lt_iff_lt_mul hpn_pos]
      simpa [pow_succ'] using hk
    have hr_lt : r < p ^ n := Nat.mod_lt k hpn_pos
    have hr'_lt : p ^ n - 1 - r < p ^ n :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpn_pos zero_lt_one)
    set m := if Even a₀ then permNat p n r else permNat p n (p ^ n - 1 - r)
    have hm_lt : m < p ^ n := by
      dsimp [m]
      split_ifs
      · exact permNat_lt hr_lt
      · exact permNat_lt hr'_lt
    have hperm_eq : permNat p (n + 1) k = m + a₀ * p ^ n := by
      rw [permNat_def, permGenNat_succ]
      change a₀ * p ^ n + (if a₀ ∈ evenRange p then permNat p n r
        else permNat p n (p ^ n - 1 - r)) = m + a₀ * p ^ n
      by_cases hev : Even a₀ <;> simp [m, mem_evenRange, ha₀_lt, hev, add_comm]
    have hdiv : permNat p (n + 1) k / p ^ n = a₀ := by
      rw [hperm_eq, Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hm_lt, zero_add]
    have hmod : permNat p (n + 1) k % p ^ n = m := by
      rw [hperm_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
    have hb0 : digitBig p (n + 1) (permNat p (n + 1) k) 0 = a₀ := by
      rw [digitBig_succ_zero hp hperm_lt, hdiv]
    refine Fin.cases ?_ ?_ i
    · have hfilt : Finset.univ.filter (· < (0 : Fin (n + 1))) = ∅ := by
        ext t
        simp
      rw [hb0, digitBig_succ_zero hp hk, hfilt]
      simp [Even.zero, a₀]
    · intro j
      rw [sum_filter_lt_succ, hb0]
      have hbsucc : ∀ s : Fin n,
          digitBig p (n + 1) (permNat p (n + 1) k) s.succ = digitBig p n m s := by
        intro s
        rw [digitBig_succ_succ, hmod]
      simp only [hbsucc]
      rw [digitBig_succ_succ]
      set S := ∑ s ∈ Finset.univ.filter (· < j), digitBig p n m s
      by_cases ha₀_ev : Even a₀
      · have hm_val : m = permNat p n r := by simp [m, ha₀_ev]
        have hev_iff : Even (a₀ + S) ↔ Even S := by
          rw [Nat.even_add]
          exact ⟨fun h ↦ h.mp ha₀_ev, fun h ↦ iff_of_true ha₀_ev h⟩
        have hih := ih hr_lt j
        rw [← hm_val] at hih
        change digitBig p n m j =
          if Even (a₀ + S) then digitBig p n r j else p - 1 - digitBig p n r j
        rw [hih]
        by_cases hS : Even S
        · have haS : Even (a₀ + S) := hev_iff.mpr hS
          simp [S, hS, haS]
        · have haS : ¬ Even (a₀ + S) := mt hev_iff.mp hS
          simp [S, hS, haS]
      · have hm_val : m = permNat p n (p ^ n - 1 - r) := by simp [m, ha₀_ev]
        have hev_iff : Even (a₀ + S) ↔ ¬ Even S := by
          rw [Nat.even_add]
          exact ⟨fun h hS ↦ ha₀_ev (h.mpr hS), fun hnS ↦ iff_of_false ha₀_ev hnS⟩
        have hih := ih hr'_lt j
        rw [← hm_val, digitBig_complement_val hp hr_lt j] at hih
        have hcomp2 : p - 1 - (p - 1 - digitBig p n r j) = digitBig p n r j := by
          have := digitBig_lt hp (n := n) (k := r) j
          omega
        rw [hcomp2] at hih
        change digitBig p n m j =
          if Even (a₀ + S) then digitBig p n r j else p - 1 - digitBig p n r j
        rw [hih]
        by_cases hS : Even S
        · have haS : ¬ Even (a₀ + S) := fun h ↦ (hev_iff.mp h) hS
          simp [S, hS, haS]
        · have haS : Even (a₀ + S) := hev_iff.mpr hS
          simp [S, hS, haS]

/-- In the big-endian base-`p` expansion of `perm p n k`, every digit `b i` equals `a i` when the
prefix sum `∑ j < i, b j` is even and `p - 1 - a i` when that prefix sum is odd. -/
theorem digitBig_perm {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (k : Fin (p ^ n)) (i : Fin n) :
    digitBig p n (perm p n k : ℕ) i =
      if Even (∑ j ∈ Finset.univ.filter (· < i), digitBig p n (perm p n k : ℕ) j) then
        digitBig p n k.1 i
      else
        p - 1 - digitBig p n k.1 i := by
  simp only [coe_perm_apply]
  exact digitBig_permNat_aux (by omega) n k.2 i

/-- The most significant base-`p` digit of `perm p n k` equals that of `k`. -/
theorem digitBig_perm_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    digitBig p n (perm p n k : ℕ) ⟨0, hn⟩ = digitBig p n k.1 ⟨0, hn⟩ := by
  rw [digitBig_perm hp k ⟨0, hn⟩]
  have hfilt : Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)) = ∅ := by
    ext j
    simp [Fin.lt_def]
  simp [hfilt, Even.zero]

private lemma even_prefix_perm_two_iff {n : ℕ} (k : Fin (2 ^ n)) :
    ∀ m : ℕ, (hm : m < n) →
      (Even (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m),
          digitBig 2 n (perm 2 n k : ℕ) j) ↔
        digitBig 2 n k.1 ⟨m, hm⟩ = 0) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ 0) = {⟨0, hm⟩} := by
      ext j
      simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton, digitBig_perm_zero (by decide) (by omega) k]
    have hlt : digitBig 2 n k.1 ⟨0, hm⟩ < 2 := digitBig_lt (by decide) ⟨0, hm⟩
    rw [Nat.even_iff]
    omega
  | succ m ih =>
    intro hm1
    have hm : m < n := by omega
    set b : Fin n → ℕ := digitBig 2 n (perm 2 n k : ℕ)
    set a : Fin n → ℕ := digitBig 2 n k.1
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m + 1) =
        insert (⟨m + 1, hm1⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m + 1, hm1⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m) =
        Finset.univ.filter (· < (⟨m + 1, hm1⟩ : Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    set P := ∑ j ∈ Finset.univ.filter (· < (⟨m + 1, hm1⟩ : Fin n)), b j
    have hih : Even P ↔ a ⟨m, hm⟩ = 0 := by
      simpa [hfilt_eq, P, a, b] using ih hm
    have hb_step : b ⟨m + 1, hm1⟩ = if Even P then a ⟨m + 1, hm1⟩ else 1 - a ⟨m + 1, hm1⟩ :=
      digitBig_perm (by decide) k ⟨m + 1, hm1⟩
    have ha_lt : a ⟨m + 1, hm1⟩ < 2 := digitBig_lt (by decide) ⟨m + 1, hm1⟩
    rw [hfilt_eq, hb_step]
    by_cases hP : Even P
    · simp only [hP, ↓reduceIte]
      have hev_add : Even (a ⟨m + 1, hm1⟩ + P) ↔ Even (a ⟨m + 1, hm1⟩) := by
        rw [Nat.even_add]
        exact ⟨fun h ↦ h.mpr hP, fun h ↦ iff_of_true h hP⟩
      rw [hev_add, Nat.even_iff]
      omega
    · simp only [hP, ↓reduceIte]
      rw [Nat.even_add]
      have hodd : ¬ Even (1 - a ⟨m + 1, hm1⟩) ↔ a ⟨m + 1, hm1⟩ = 0 := by
        rw [Nat.even_iff]
        omega
      constructor
      · intro hiff
        have hnot : ¬ Even (1 - a ⟨m + 1, hm1⟩) := fun hev ↦ hP (hiff.mp hev)
        exact hodd.mp hnot
      · intro ha0
        have hnot : ¬ Even (1 - a ⟨m + 1, hm1⟩) := hodd.mpr ha0
        exact iff_of_false hnot hP

/-- In base `2`, the most significant digit of `perm 2 n k` equals that of `k`, and for `i ≥ 1`
the `i`-th binary digit is `0` when `a_{i-1} = a_i` and `1` otherwise. -/
theorem digitBig_perm_two {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) (hi : 1 ≤ i.1) :
    digitBig 2 n (perm 2 n k : ℕ) i =
      if digitBig 2 n k.1 ⟨i.1 - 1, by omega⟩ = digitBig 2 n k.1 i then 0 else 1 := by
  rw [digitBig_perm (by decide) k i]
  have hfilt_eq : Finset.univ.filter (· < i) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hfilt_eq]
  have hev := even_prefix_perm_two_iff k (i.1 - 1) (by omega)
  have ha_prev : digitBig 2 n k.1 ⟨i.1 - 1, by omega⟩ < 2 :=
    digitBig_lt (by decide) ⟨i.1 - 1, by omega⟩
  have ha_cur : digitBig 2 n k.1 i < 2 := digitBig_lt (by decide) i
  by_cases hsum : Even (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1 - 1),
      digitBig 2 n (perm 2 n k : ℕ) j)
  · have h0 : digitBig 2 n k.1 ⟨i.1 - 1, by omega⟩ = 0 := hev.mp hsum
    simp only [hsum, ↓reduceIte]
    split_ifs <;> omega
  · have hne0 : digitBig 2 n k.1 ⟨i.1 - 1, by omega⟩ ≠ 0 := mt hev.mpr hsum
    simp only [hsum, ↓reduceIte]
    split_ifs <;> omega

/-! ### 3. Least-Significant-Digit Step Formula for $\pi_{p^n, I}(p b + d)$ -/

/-- For every `n ≥ 0`, `b < p ^ n`, and `d < p` (with `1 ≤ p`),
`permGenNat p I (n + 1) (p * b + d)` shifts `permGenNat p I n b` by `p` and appends `d` when
`b ∈ increasingIndices p I n` or `p - d - 1` otherwise. -/
theorem permGenNat_succ_mul_add {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (n : ℕ)
    {b d : ℕ} (hb : b < p ^ n) (hd : d < p) :
    permGenNat p I (n + 1) (p * b + d) =
      p * permGenNat p I n b +
        if b ∈ increasingIndices p I n then d else p - d - 1 := by
  induction n generalizing b d with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp
  | succ m ih =>
    have hpm_pos : 0 < p ^ m := pow_pos hp m
    set a₁ := b / p ^ m
    set b' := b % p ^ m
    have hb_eq : a₁ * p ^ m + b' = b := by
      rw [mul_comm]
      exact Nat.div_add_mod b (p ^ m)
    have ha₁_lt : a₁ < p := by
      rw [Nat.div_lt_iff_lt_mul hpm_pos]
      simpa [pow_succ'] using hb
    have hb'_lt : b' < p ^ m := Nat.mod_lt b hpm_pos
    have hrem_lt : p * b' + d < p ^ (m + 1) := by
      rw [pow_succ']
      calc
        p * b' + d < p * b' + p := Nat.add_lt_add_left hd _
        _ = p * (b' + 1) := by ring
        _ ≤ p * p ^ m := Nat.mul_le_mul_left p hb'_lt
    have hk_eq : p * b + d = (p * b' + d) + a₁ * p ^ (m + 1) := by
      rw [← hb_eq, pow_succ']
      ring
    have hpm1_pos : 0 < p ^ (m + 1) := pow_pos hp (m + 1)
    have hdiv : (p * b + d) / p ^ (m + 1) = a₁ := by
      rw [hk_eq, Nat.add_mul_div_right _ _ hpm1_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
    have hmod : (p * b + d) % p ^ (m + 1) = p * b' + d := by
      rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    rw [permGenNat_succ p I (m + 1) (p * b + d), hdiv, hmod]
    rw [permGenNat_succ p I m b]
    change a₁ * p ^ (m + 1) +
        (if a₁ ∈ I then permGenNat p I (m + 1) (p * b' + d)
          else permGenNat p I (m + 1) (p ^ (m + 1) - 1 - (p * b' + d))) =
      p * (a₁ * p ^ m +
        if a₁ ∈ I then permGenNat p I m b' else permGenNat p I m (p ^ m - 1 - b')) +
        if b ∈ increasingIndices p I (m + 1) then d else p - d - 1
    by_cases ha₁ : a₁ ∈ I
    · simp only [ha₁, ↓reduceIte]
      rw [ih hb'_lt hd]
      have hpropI : b ∈ increasingIndices p I (m + 1) ↔ b' ∈ increasingIndices p I m := by
        rw [← hb_eq]
        exact propI_mem hp I m ha₁_lt hb'_lt ha₁
      by_cases hb'_mem : b' ∈ increasingIndices p I m
      · have hb_mem : b ∈ increasingIndices p I (m + 1) := hpropI.mpr hb'_mem
        simp only [hb'_mem, hb_mem, ↓reduceIte, pow_succ']
        ring
      · have hb_nmem : b ∉ increasingIndices p I (m + 1) := mt hpropI.mp hb'_mem
        simp only [hb'_mem, hb_nmem, ↓reduceIte, pow_succ']
        ring
    · simp only [ha₁, ↓reduceIte]
      set b'' := p ^ m - 1 - b'
      set d' := p - 1 - d
      have hb''_lt : b'' < p ^ m :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpm_pos zero_lt_one)
      have hd'_lt : d' < p :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp zero_lt_one)
      have hcomp_eq : p ^ (m + 1) - 1 - (p * b' + d) = p * b'' + d' := by
        have hsum : (p * b'' + d') + (p * b' + d) = p ^ (m + 1) - 1 := by
          have hb'_sum : b'' + b' = p ^ m - 1 := Nat.sub_add_cancel (Nat.le_pred_of_lt hb'_lt)
          have hd_sum : d' + d = p - 1 := Nat.sub_add_cancel (Nat.le_pred_of_lt hd)
          calc
            (p * b'' + d') + (p * b' + d)
              = p * (b'' + b') + (d' + d) := by ring
            _ = p * (p ^ m - 1) + (p - 1) := by rw [hb'_sum, hd_sum]
            _ = p * p ^ m - p + (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
            _ = p ^ (m + 1) - 1 := by
              rw [pow_succ']
              have : p ≤ p * p ^ m := le_mul_of_one_le_right (Nat.zero_le _) hpm_pos
              omega
        omega
      rw [hcomp_eq, ih hb''_lt hd'_lt]
      have hpropI : b ∈ increasingIndices p I (m + 1) ↔ b'' ∉ increasingIndices p I m := by
        rw [← hb_eq]
        exact propI_notMem hp I m ha₁_lt hb'_lt ha₁
      have hd'_val : d' = p - d - 1 := Nat.sub_right_comm p 1 d
      have hd''_val : p - d' - 1 = d := by
        rw [Nat.sub_right_comm]
        exact Nat.sub_sub_self (Nat.le_pred_of_lt hd)
      by_cases hb''_mem : b'' ∈ increasingIndices p I m
      · have hb_nmem : b ∉ increasingIndices p I (m + 1) := fun h ↦ (hpropI.mp h) hb''_mem
        simp only [hb''_mem, hb_nmem, ↓reduceIte, hd'_val, pow_succ']
        ring
      · have hb_mem : b ∈ increasingIndices p I (m + 1) := hpropI.mpr hb''_mem
        simp only [hb''_mem, hb_mem, ↓reduceIte, hd''_val, pow_succ']
        ring

/-- For `n ≥ 2`, `b < p ^ (n - 1)`, and `d < p` (with `1 ≤ p`), `permGenNat p I n (p * b + d)`
equals `p * permGenNat p I (n - 1) b` plus `d` if `b ∈ increasingIndices p I (n - 1)` and
`p - d - 1` otherwise. -/
theorem permGenNat_mul_add {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) {n b d : ℕ}
    (hn : 2 ≤ n) (hb : b < p ^ (n - 1)) (hd : d < p) :
    permGenNat p I n (p * b + d) =
      p * permGenNat p I (n - 1) b +
        if b ∈ increasingIndices p I (n - 1) then d else p - d - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using permGenNat_succ_mul_add hp I m hb hd

/-! ### 4. Finite-Field Bijections $B_{\alpha, I}$ and $B_\alpha$ and Frobenius Equivariance -/

/-- In a finite field `F` of cardinality `p ^ n` (`p` prime, `n ≥ 1`), an element `α : F` is a
primitive `(p ^ n - 1)`-th root of unity if and only if it lifts to a generator of the
multiplicative group `Fˣ`. -/
theorem isPrimitiveRoot_iff_generates_units {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) {α : F} :
    IsPrimitiveRoot α (p ^ n - 1) ↔
      ∃ u : Fˣ, (u : F) = α ∧ ∀ v : Fˣ, v ∈ Subgroup.zpowers u := by
  classical
  have hpn_ge : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hM_pos : 0 < p ^ n - 1 := by omega
  have hcard_units : Fintype.card Fˣ = p ^ n - 1 := by
    rw [Fintype.card_units, hcard]
  constructor
  · intro hα
    have hα_ne : α ≠ 0 := hα.ne_zero hM_pos.ne'
    let u : Fˣ := Units.mk0 α hα_ne
    have hu_prim : IsPrimitiveRoot u (p ^ n - 1) :=
      IsPrimitiveRoot.coe_units_iff.mp (by simpa [u] using hα)
    have hord : orderOf u = p ^ n - 1 := hu_prim.eq_orderOf.symm
    have hcard_zp : Nat.card (Subgroup.zpowers u) = Nat.card Fˣ := by
      rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcard_units]
    have htop : Subgroup.zpowers u = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
    refine ⟨u, rfl, fun v ↦ ?_⟩
    rw [htop]
    trivial
  · rintro ⟨u, rfl, hgen⟩
    have htop : Subgroup.zpowers u = ⊤ := by
      ext v
      simp [hgen v]
    have hord : orderOf u = p ^ n - 1 := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card, hcard_units]
    have hu_prim : IsPrimitiveRoot u (p ^ n - 1) := hord ▸ IsPrimitiveRoot.orderOf u
    exact IsPrimitiveRoot.coe_units_iff.mpr hu_prim

private lemma pow_prim_fin_bijective {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n)
    {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    Function.Bijective (fun m : Fin (p ^ n) ↦ if m.1 = 0 then (0 : F) else α ^ m.1) := by
  have hpn_ge : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hM_pos : 0 < p ^ n - 1 := by omega
  have hα_ne : α ≠ 0 := hα.ne_zero hM_pos.ne'
  have hinj :
      Function.Injective (fun m : Fin (p ^ n) ↦ if m.1 = 0 then (0 : F) else α ^ m.1) := by
    intro m₁ m₂ heq
    ext
    dsimp only at heq
    by_cases hm₁ : m₁.1 = 0
    · by_cases hm₂ : m₂.1 = 0
      · omega
      · simp only [hm₁, hm₂, ↓reduceIte] at heq
        exact absurd heq.symm (pow_ne_zero m₂.1 hα_ne)
    · by_cases hm₂ : m₂.1 = 0
      · simp only [hm₁, hm₂, ↓reduceIte] at heq
        exact absurd heq (pow_ne_zero m₁.1 hα_ne)
      · simp only [hm₁, hm₂, ↓reduceIte] at heq
        have hcancel : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b < p ^ n → α ^ a = α ^ b → a = b := by
          intro a b ha hab hb hpow
          have hmul : α ^ a * 1 = α ^ a * α ^ (b - a) := by
            rw [mul_one, ← pow_add, Nat.add_sub_of_le hab, hpow]
          have hsub_one : α ^ (b - a) = 1 :=
            (mul_left_cancel₀ (pow_ne_zero a hα_ne) hmul).symm
          have hdvd : (p ^ n - 1) ∣ (b - a) := hα.dvd_of_pow_eq_one (b - a) hsub_one
          have hlt : b - a < p ^ n - 1 := by omega
          have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          omega
        rcases le_total m₁.1 m₂.1 with hle | hle
        · exact hcancel (by omega) hle m₂.2 heq
        · exact (hcancel (by omega) hle m₁.2 heq.symm).symm
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by rw [Fintype.card_fin, hcard]⟩

/-- Explicit bijection $B_{\alpha, I} : \mathrm{FP}(g_{p,I}^n) \simeq F$ sending the fixed point
$x_k$ with $\pi_{p^n, I}(k) = 0$ to $0 \in F$ and every fixed point $x_k$ with
$\pi_{p^n, I}(k) \neq 0$ to $\alpha^{\pi_{p^n, I}(k)}$. -/
noncomputable def bijAlphaGen {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    Function.fixedPoints (sawtoothGen p I)^[n] ≃ F :=
  ((fixedPtGenOrderIso hp.two_le I hn).toEquiv.symm.trans (permGen p I n)).trans
    (Equiv.ofBijective _ (pow_prim_fin_bijective hp hn hcard hα))

/-- Pointwise evaluation formula for `bijAlphaGen`. -/
theorem bijAlphaGen_apply {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (x : Function.fixedPoints (sawtoothGen p I)^[n]) :
    bijAlphaGen hp I hn hcard hα x =
      let k := (fixedPtGenOrderIso hp.two_le I hn).symm x
      if (permGen p I n k : ℕ) = 0 then (0 : F) else α ^ (permGen p I n k : ℕ) := by
  simp [bijAlphaGen]

/-- Evaluation of `bijAlphaGen` on the `k`-th fixed point
`fixedPtGenOrderIso hp.two_le I hn k`. -/
@[simp]
theorem bijAlphaGen_fixedPtGenOrderIso {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (k : Fin (p ^ n)) :
    bijAlphaGen hp I hn hcard hα (fixedPtGenOrderIso hp.two_le I hn k) =
      if (permGen p I n k : ℕ) = 0 then (0 : F) else α ^ (permGen p I n k : ℕ) := by
  simp [bijAlphaGen]

/-- `bijAlphaGen` sends the fixed point indexed by `(permGen p I n).symm 0` to `0`. -/
theorem bijAlphaGen_fixedPtGen_symm_zero {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    bijAlphaGen hp I hn hcard hα
      (fixedPtGenOrderIso hp.two_le I hn ((permGen p I n).symm ⟨0, pow_pos hp.pos n⟩)) = 0 := by
  rw [bijAlphaGen_fixedPtGenOrderIso, Equiv.apply_symm_apply]
  simp

/-- `bijAlphaGen` sends every fixed point with `k ≠ (permGen p I n).symm 0` to
`α ^ (permGen p I n k : ℕ)`. -/
theorem bijAlphaGen_fixedPtGen_ne {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {k : Fin (p ^ n)} (hk : k ≠ (permGen p I n).symm ⟨0, pow_pos hp.pos n⟩) :
    bijAlphaGen hp I hn hcard hα (fixedPtGenOrderIso hp.two_le I hn k) =
      α ^ (permGen p I n k : ℕ) := by
  rw [bijAlphaGen_fixedPtGenOrderIso]
  have hne : permGenNat p I n k.1 ≠ 0 := by
    intro h0
    apply hk
    apply (permGen p I n).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext h0
  simp [hne]

private noncomputable def sawtoothFixedPtsEquiv (p n : ℕ) :
    Function.fixedPoints (sawtooth p)^[n] ≃
      Function.fixedPoints (sawtoothGen p (evenRange p))^[n] :=
  (Set.orderIsoOfEq (Function.fixedPoints (sawtooth p)^[n])
    (Function.fixedPoints (sawtoothGen p (evenRange p))^[n])
    (by rw [funext (sawtooth_def p)])).toEquiv

/-- Explicit bijection $B_\alpha : \mathrm{FP}(g_p^n) \simeq F$ in the continuous case
$I = \mathrm{evenRange}(p)$. -/
noncomputable def bijAlpha {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    Function.fixedPoints (sawtooth p)^[n] ≃ F :=
  (sawtoothFixedPtsEquiv p n).trans (bijAlphaGen hp (evenRange p) hn hcard hα)

private lemma sawtoothFixedPtsEquiv_fixedPtOrderIso {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    sawtoothFixedPtsEquiv p n (fixedPtOrderIso hp hn k) =
      fixedPtGenOrderIso hp (evenRange p) hn k := by
  apply Subtype.ext
  change ((fixedPtOrderIso hp hn k : Function.fixedPoints (sawtooth p)^[n]) : unitInterval) =
    ((fixedPtGenOrderIso hp (evenRange p) hn k :
      Function.fixedPoints (sawtoothGen p (evenRange p))^[n]) : unitInterval)
  rw [fixedPtOrderIso_apply_coe, fixedPtGenOrderIso_apply_coe, fixedPt_def]

/-- Evaluation of `bijAlpha` on the `k`-th fixed point `fixedPtOrderIso hp.two_le hn k`. -/
@[simp]
theorem bijAlpha_fixedPtOrderIso {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (k : Fin (p ^ n)) :
    bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn k) =
      if k.1 = 0 then (0 : F) else α ^ (perm p n k : ℕ) := by
  change bijAlphaGen hp (evenRange p) hn hcard hα
      (sawtoothFixedPtsEquiv p n (fixedPtOrderIso hp.two_le hn k)) = _
  rw [sawtoothFixedPtsEquiv_fixedPtOrderIso hp.two_le hn k, bijAlphaGen_fixedPtGenOrderIso]
  have hzero_iff : permGenNat p (evenRange p) n k.1 = 0 ↔ k.1 = 0 := by
    constructor
    · intro h0
      have hk_eq : perm p n k = perm p n ⟨0, pow_pos hp.pos n⟩ := by
        ext
        rw [coe_perm_apply, coe_perm_apply, permNat_zero, permNat_def]
        exact h0
      exact congrArg Fin.val ((perm p n).injective hk_eq)
    · intro hk0
      rw [hk0, ← permNat_def, permNat_zero]
  simp [hzero_iff, permNat_def]

/-- `bijAlpha` sends the initial fixed point $x_0 = 0$ to $0 \in F$. -/
theorem bijAlpha_fixedPt_zero {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn ⟨0, pow_pos hp.pos n⟩) = 0 := by
  simp

/-- For `k > 0`, `bijAlpha` sends the `k`-th fixed point $x_k$ to $\alpha^{\pi_{p^n}(k)}$. -/
theorem bijAlpha_fixedPt_pos {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {k : Fin (p ^ n)} (hk : 0 < k.1) :
    bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn k) = α ^ (perm p n k : ℕ) := by
  rw [bijAlpha_fixedPtOrderIso]
  simp [hk.ne']

/-- Index relation connecting `permGenNat p I n k` with `permGenNat p I n (nextFixedPtIndex ...)`:
multiplying $\pi_{p^n, I}(k)$ by $p$ shifts its digits cyclically to
$\pi_{p^n, I}(k') + a_1 (p^n - 1)$, and both indices vanish simultaneously. -/
theorem permGenNat_nextFixedPtIndex {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    let k' := nextFixedPtIndex p I n k.1
    let a₁ := k.1 / p ^ (n - 1)
    p * permGenNat p I n k.1 = permGenNat p I n k' + a₁ * (p ^ n - 1) ∧
      (permGenNat p I n k.1 = 0 ↔ permGenNat p I n k' = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp1 : 1 ≤ p := by omega
  have hpm_pos : 0 < p ^ m := pow_pos hp1 m
  have hpm1_pos : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p hp1
  simp only [Nat.add_sub_cancel]
  set a₁ := k.1 / p ^ m
  set r := k.1 % p ^ m
  have hk_eq : a₁ * p ^ m + r = k.1 := by
    rw [mul_comm]
    exact Nat.div_add_mod k.1 (p ^ m)
  have ha₁_lt : a₁ < p := by
    rw [Nat.div_lt_iff_lt_mul hpm_pos]
    simpa [pow_succ'] using k.2
  have hr_lt : r < p ^ m := Nat.mod_lt k.1 hpm_pos
  set t := if a₁ ∈ I then permGenNat p I m r else permGenNat p I m (p ^ m - 1 - r)
  have hperm_k : permGenNat p I (m + 1) k.1 = a₁ * p ^ m + t := rfl
  have hcomp_a₁ : p - 1 - (p - 1 - a₁) = a₁ := Nat.sub_sub_self (Nat.le_pred_of_lt ha₁_lt)
  have hperm_k' : permGenNat p I (m + 1) (nextFixedPtIndex p I (m + 1) k.1) = p * t + a₁ := by
    rw [nextFixedPtIndex_def]
    simp only [Nat.add_sub_cancel]
    change permGenNat p I (m + 1)
        (let a' := if k.1 ∈ increasingIndices p I (m + 1) then a₁ else p - 1 - a₁
          if a₁ ∈ I then p * r + a' else p * (p ^ m - 1 - r) + (p - 1 - a')) = p * t + a₁
    set a' := if k.1 ∈ increasingIndices p I (m + 1) then a₁ else p - 1 - a₁
    have ha'_lt : a' < p := by
      dsimp [a']
      split_ifs
      · exact ha₁_lt
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp1 zero_lt_one)
    by_cases ha₁I : a₁ ∈ I
    · simp only [ha₁I, ↓reduceIte, t]
      rw [permGenNat_succ_mul_add hp1 I m hr_lt ha'_lt]
      have hpropI : k.1 ∈ increasingIndices p I (m + 1) ↔ r ∈ increasingIndices p I m := by
        rw [← hk_eq]
        exact propI_mem hp1 I m ha₁_lt hr_lt ha₁I
      dsimp [a']
      by_cases hr_mem : r ∈ increasingIndices p I m
      · have hk_mem : k.1 ∈ increasingIndices p I (m + 1) := hpropI.mpr hr_mem
        simp [hr_mem, hk_mem]
      · have hk_nmem : k.1 ∉ increasingIndices p I (m + 1) := mt hpropI.mp hr_mem
        simp only [hr_mem, hk_nmem, ↓reduceIte, Nat.sub_right_comm p _ 1, hcomp_a₁]
    · simp only [ha₁I, ↓reduceIte, t]
      set r' := p ^ m - 1 - r
      have hr'_lt : r' < p ^ m :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpm_pos zero_lt_one)
      have hd_lt : p - 1 - a' < p :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp1 zero_lt_one)
      rw [permGenNat_succ_mul_add hp1 I m hr'_lt hd_lt]
      have hpropI : k.1 ∈ increasingIndices p I (m + 1) ↔ r' ∉ increasingIndices p I m := by
        rw [← hk_eq]
        exact propI_notMem hp1 I m ha₁_lt hr_lt ha₁I
      dsimp [a']
      by_cases hr'_mem : r' ∈ increasingIndices p I m
      · have hk_nmem : k.1 ∉ increasingIndices p I (m + 1) := fun hk_m ↦ (hpropI.mp hk_m) hr'_mem
        simp only [hr'_mem, hk_nmem, ↓reduceIte, hcomp_a₁]
      · have hk_mem : k.1 ∈ increasingIndices p I (m + 1) := hpropI.mpr hr'_mem
        simp only [hr'_mem, hk_mem, ↓reduceIte, Nat.sub_right_comm p _ 1, hcomp_a₁]
  rw [hperm_k, hperm_k']
  refine ⟨?_, ?_⟩
  · calc
      p * (a₁ * p ^ m + t) = p * t + a₁ * (p * p ^ m) := by ring
      _ = p * t + a₁ * p ^ (m + 1) := by rw [pow_succ']
      _ = p * t + a₁ * (1 + (p ^ (m + 1) - 1)) := by rw [Nat.add_sub_of_le hpm1_pos]
      _ = (p * t + a₁) + a₁ * (p ^ (m + 1) - 1) := by ring
  · rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, mul_eq_zero, mul_eq_zero]
    have hp_ne : p ≠ 0 := by omega
    simp [hp_ne, and_comm]

/-- For every fixed point $x \in \mathrm{FP}(g_{p,I}^n)$, the bijection $B_{\alpha, I}$ satisfies
$(B_{\alpha, I}(x))^p = B_{\alpha, I}(g_{p,I}(x))$. -/
theorem bijAlphaGen_pow_eq {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (x : Function.fixedPoints (sawtoothGen p I)^[n]) :
    (bijAlphaGen hp I hn hcard hα x) ^ p =
      bijAlphaGen hp I hn hcard hα ⟨sawtoothGen p I x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ := by
  set k := (fixedPtGenOrderIso hp.two_le I hn).symm x
  have hx_eq : x = fixedPtGenOrderIso hp.two_le I hn k :=
    ((fixedPtGenOrderIso hp.two_le I hn).apply_symm_apply x).symm
  set k' : Fin (p ^ n) := ⟨nextFixedPtIndex p I n k.1, nextFixedPtIndex_lt hp.two_le I hn k.2⟩
  have hgx_eq :
      (⟨sawtoothGen p I x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ :
        Function.fixedPoints (sawtoothGen p I)^[n]) =
        fixedPtGenOrderIso hp.two_le I hn k' := by
    apply Subtype.ext
    change sawtoothGen p I x.1 =
      ((fixedPtGenOrderIso hp.two_le I hn k' :
        Function.fixedPoints (sawtoothGen p I)^[n]) : unitInterval)
    rw [hx_eq, fixedPtGenOrderIso_apply_coe, fixedPtGenOrderIso_apply_coe,
      sawtoothGen_fixedPtGen hp.two_le I hn k]
  rw [hgx_eq, hx_eq, bijAlphaGen_fixedPtGenOrderIso, bijAlphaGen_fixedPtGenOrderIso]
  simp only [coe_permGen_apply]
  obtain ⟨hshift, hzero_iff⟩ := permGenNat_nextFixedPtIndex hp.two_le I hn k
  by_cases hm0 : permGenNat p I n k.1 = 0
  · have hm0' : permGenNat p I n k'.1 = 0 := hzero_iff.mp hm0
    simp [hm0, hm0', zero_pow hp.ne_zero]
  · have hm0' : permGenNat p I n k'.1 ≠ 0 := mt hzero_iff.mpr hm0
    simp only [hm0, hm0', ↓reduceIte]
    rw [← pow_mul, mul_comm _ p, hshift, pow_add, mul_comm _ (p ^ n - 1), pow_mul, hα.pow_eq_one,
      one_pow, mul_one]

/-- For every fixed point $x \in \mathrm{FP}(g_p^n)$, the bijection $B_\alpha$ satisfies
$(B_\alpha(x))^p = B_\alpha(g_p(x))$. -/
theorem bijAlpha_pow_eq {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (x : Function.fixedPoints (sawtooth p)^[n]) :
    (bijAlpha hp hn hcard hα x) ^ p =
      bijAlpha hp hn hcard hα ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ := by
  set e := sawtoothFixedPtsEquiv p n
  change (bijAlphaGen hp (evenRange p) hn hcard hα (e x)) ^ p =
    bijAlphaGen hp (evenRange p) hn hcard hα
      (e ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩)
  have he_step :
      e ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ =
        ⟨sawtoothGen p (evenRange p) (e x).1, mapsTo_fixedPoints_iterate _ _ (e x).2⟩ := by
    apply Subtype.ext
    exact sawtooth_def p x.1
  rw [he_step]
  exact bijAlphaGen_pow_eq hp (evenRange p) hn hcard hα (e x)

/-! ### 5. Multiplicative Structure Under $B_\alpha$ -/

/-- Shifted modulo representative in `{1, ..., M}`: `posMod m M = (m + M - 1) % M + 1`. -/
def posMod (m M : ℕ) : ℕ :=
  (m + M - 1) % M + 1

/-- Unfolding equation for `posMod`. -/
theorem posMod_def (m M : ℕ) :
    posMod m M = (m + M - 1) % M + 1 := by
  rfl

/-- `posMod m M` is always at least `1`. -/
theorem one_le_posMod (m M : ℕ) :
    1 ≤ posMod m M := by
  rw [posMod_def]
  omega

/-- For `1 ≤ M`, `posMod m M ≤ M`. -/
theorem posMod_le {m M : ℕ} (hM : 1 ≤ M) :
    posMod m M ≤ M := by
  rw [posMod_def]
  have := Nat.mod_lt (m + M - 1) hM
  omega

/-- For `p ≥ 2` and `n ≥ 1`, `posMod m (p ^ n - 1) < p ^ n`. -/
theorem posMod_lt_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (m : ℕ) :
    posMod m (p ^ n - 1) < p ^ n := by
  have hpn : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hle := posMod_le (m := m) (M := p ^ n - 1) (by omega)
  omega

/-- For `1 ≤ M`, `posMod m M` is congruent to `m` modulo `M`. -/
theorem posMod_modEq {m M : ℕ} (hM : 1 ≤ M) :
    posMod m M ≡ m [MOD M] := by
  change posMod m M % M = m % M
  rw [posMod_def, Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]

/-- When `M ∣ m` and `1 ≤ M`, `posMod m M = M`. -/
theorem posMod_eq_of_dvd {m M : ℕ} (hM : 1 ≤ M) (hdvd : M ∣ m) :
    posMod m M = M := by
  have hmod : posMod m M % M = 0 := by
    rw [posMod_modEq hM, Nat.dvd_iff_mod_eq_zero.mp hdvd]
  have hdvd' : M ∣ posMod m M := Nat.dvd_iff_mod_eq_zero.mpr hmod
  have hpos : 0 < posMod m M := one_le_posMod m M
  exact le_antisymm (posMod_le hM) (Nat.le_of_dvd hpos hdvd')

/-- When `¬ M ∣ m` and `1 ≤ M`, `posMod m M = m % M`. -/
theorem posMod_eq_mod_of_not_dvd {m M : ℕ} (hM : 1 ≤ M) (hndvd : ¬ M ∣ m) :
    posMod m M = m % M := by
  have hmod : posMod m M % M = m % M := posMod_modEq hM
  have hle : posMod m M ≤ M := posMod_le hM
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    rw [heq, Nat.mod_self] at hmod
    exact hndvd (Nat.dvd_iff_mod_eq_zero.mpr hmod.symm)
  · rw [← hmod, Nat.mod_eq_of_lt hlt]

/-- For nonzero fixed points $x_i, x_j$ (`0 < i, j < p^n`), the product
$B_\alpha(x_i) B_\alpha(x_j)$ equals $B_\alpha(x_r)$ where
$r = \pi_{p^n}^{-1}(\mathrm{posMod}(\pi_{p^n}(i) + \pi_{p^n}(j), p^n - 1)) > 0$. -/
theorem bijAlpha_mul_fixedPt {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {i j : Fin (p ^ n)} (hi : 0 < i.1) (hj : 0 < j.1) :
    let m := (perm p n i : ℕ) + (perm p n j : ℕ)
    let r := (perm p n).symm ⟨posMod m (p ^ n - 1), posMod_lt_pow hp.two_le hn m⟩
    0 < r.1 ∧
      bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn i) *
        bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn j) =
      bijAlpha hp hn hcard hα (fixedPtOrderIso hp.two_le hn r) := by
  have hpn_ge : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  set M := p ^ n - 1
  have hM : 1 ≤ M := by omega
  set m := (perm p n i : ℕ) + (perm p n j : ℕ)
  set u : Fin (p ^ n) := ⟨posMod m M, posMod_lt_pow hp.two_le hn m⟩
  set r : Fin (p ^ n) := (perm p n).symm u
  have hperm_r : perm p n r = u := (perm p n).apply_symm_apply u
  have hr_pos : 0 < r.1 := by
    by_contra hr0
    have hr_eq : r = ⟨0, pow_pos hp.pos n⟩ := Fin.ext (Nat.eq_zero_of_not_pos hr0)
    rw [hr_eq, perm_zero_mk] at hperm_r
    have hu0 : posMod m M = 0 := congrArg Fin.val hperm_r.symm
    have := one_le_posMod m M
    omega
  refine ⟨hr_pos, ?_⟩
  rw [bijAlpha_fixedPt_pos hp hn hcard hα hi, bijAlpha_fixedPt_pos hp hn hcard hα hj,
    bijAlpha_fixedPt_pos hp hn hcard hα hr_pos, hperm_r, ← pow_add]
  change α ^ m = α ^ posMod m M
  have hpow_mod : ∀ a : ℕ, α ^ a = α ^ (a % M) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a M]
    rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
  rw [hpow_mod m, hpow_mod (posMod m M), posMod_modEq hM]

/-! ### 6. Concrete Permutation and Finite-Field Table Benchmarks -/

/-- Values of $\pi_{2^1}$ on `0 .. 1`. -/
theorem perm_two_one_vals :
    List.ofFn (fun k : Fin (2 ^ 1) ↦ (perm 2 1 k : ℕ)) = [0, 1] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{2^2}$ on `0 .. 3`. -/
theorem perm_two_two_vals :
    List.ofFn (fun k : Fin (2 ^ 2) ↦ (perm 2 2 k : ℕ)) = [0, 1, 3, 2] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{2^3}$ on `0 .. 7`. -/
theorem perm_two_three_vals :
    List.ofFn (fun k : Fin (2 ^ 3) ↦ (perm 2 3 k : ℕ)) = [0, 1, 3, 2, 6, 7, 5, 4] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{2^4}$ on `0 .. 15`. -/
theorem perm_two_four_vals :
    List.ofFn (fun k : Fin (2 ^ 4) ↦ (perm 2 4 k : ℕ)) =
      [0, 1, 3, 2, 6, 7, 5, 4, 12, 13, 15, 14, 10, 11, 9, 8] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{3^1}$ on `0 .. 2`. -/
theorem perm_three_one_vals :
    List.ofFn (fun k : Fin (3 ^ 1) ↦ (perm 3 1 k : ℕ)) = [0, 1, 2] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{3^2}$ on `0 .. 8`. -/
theorem perm_three_two_vals :
    List.ofFn (fun k : Fin (3 ^ 2) ↦ (perm 3 2 k : ℕ)) = [0, 1, 2, 5, 4, 3, 6, 7, 8] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{3^3}$ on `0 .. 26`. -/
theorem perm_three_three_vals :
    List.ofFn (fun k : Fin (3 ^ 3) ↦ (perm 3 3 k : ℕ)) =
      [0, 1, 2, 5, 4, 3, 6, 7, 8, 17, 16, 15, 12, 13, 14, 11, 10, 9,
       18, 19, 20, 23, 22, 21, 24, 25, 26] := by
  simp only [coe_perm_apply, permNat_def, evenRange_def]
  decide

/-- Values of $\pi_{2^1, \varnothing}$ on `0 .. 1`. -/
theorem permGen_two_empty_one_vals :
    List.ofFn (fun k : Fin (2 ^ 1) ↦ (permGen 2 ∅ 1 k : ℕ)) = [0, 1] := by
  decide

/-- Values of $\pi_{2^2, \varnothing}$ on `0 .. 3`. -/
theorem permGen_two_empty_two_vals :
    List.ofFn (fun k : Fin (2 ^ 2) ↦ (permGen 2 ∅ 2 k : ℕ)) = [1, 0, 3, 2] := by
  decide

/-- Values of $\pi_{2^3, \varnothing}$ on `0 .. 7`. -/
theorem permGen_two_empty_three_vals :
    List.ofFn (fun k : Fin (2 ^ 3) ↦ (permGen 2 ∅ 3 k : ℕ)) = [2, 3, 0, 1, 6, 7, 4, 5] := by
  decide

/-- Values of $\pi_{2^4, \varnothing}$ on `0 .. 15`. -/
theorem permGen_two_empty_four_vals :
    List.ofFn (fun k : Fin (2 ^ 4) ↦ (permGen 2 ∅ 4 k : ℕ)) =
      [5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10] := by
  decide

/-- Values of $\pi_{3^1, \varnothing}$ on `0 .. 2`. -/
theorem permGen_three_empty_one_vals :
    List.ofFn (fun k : Fin (3 ^ 1) ↦ (permGen 3 ∅ 1 k : ℕ)) = [0, 1, 2] := by
  decide

/-- Values of $\pi_{3^2, \varnothing}$ on `0 .. 8`. -/
theorem permGen_three_empty_two_vals :
    List.ofFn (fun k : Fin (3 ^ 2) ↦ (permGen 3 ∅ 2 k : ℕ)) = [2, 1, 0, 5, 4, 3, 8, 7, 6] := by
  decide

/-- Values of $\pi_{3^3, \varnothing}$ on `0 .. 26`. -/
theorem permGen_three_empty_three_vals :
    List.ofFn (fun k : Fin (3 ^ 3) ↦ (permGen 3 ∅ 3 k : ℕ)) =
      [6, 7, 8, 3, 4, 5, 0, 1, 2, 15, 16, 17, 12, 13, 14, 9, 10, 11,
       24, 25, 26, 21, 22, 23, 18, 19, 20] := by
  decide

/-- Values of $\pi_{3^2, \{2\}}$ on `0 .. 8`. -/
theorem permGen_three_singleton_two_two_vals :
    List.ofFn (fun k : Fin (3 ^ 2) ↦ (permGen 3 {2} 2 k : ℕ)) = [2, 1, 0, 5, 4, 3, 6, 7, 8] := by
  decide

/-- Values of $\pi_{3^3, \{2\}}$ on `0 .. 26`. -/
theorem permGen_three_singleton_two_three_vals :
    List.ofFn (fun k : Fin (3 ^ 3) ↦ (permGen 3 {2} 3 k : ℕ)) =
      [8, 7, 6, 3, 4, 5, 0, 1, 2, 17, 16, 15, 12, 13, 14, 9, 10, 11,
       20, 19, 18, 23, 22, 21, 24, 25, 26] := by
  decide

private lemma char_two_conway_pows {R : Type*} [CommRing R] [CharP R 2] {α : R}
    (hα : α ^ 4 + α + 1 = 0) :
    α ^ 4 = α + 1 ∧ α ^ 5 = α ^ 2 + α ∧ α ^ 6 = α ^ 3 + α ^ 2 ∧
      α ^ 7 = α ^ 3 + α + 1 ∧ α ^ 8 = α ^ 2 + 1 ∧ α ^ 9 = α ^ 3 + α ∧
      α ^ 10 = α ^ 2 + α + 1 ∧ α ^ 11 = α ^ 3 + α ^ 2 + α ∧
      α ^ 12 = α ^ 3 + α ^ 2 + α + 1 ∧ α ^ 13 = α ^ 3 + α ^ 2 + 1 ∧
      α ^ 14 = α ^ 3 + 1 ∧ α ^ 15 = 1 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hp4 : α ^ 4 = α + 1 := sub_eq_zero.mp (by
    calc
      α ^ 4 - (α + 1) = (α ^ 4 + α + 1) - (α + 1) * (2 : R) := by ring
      _ = 0 := by rw [hα, h2]; ring)
  have hp5 : α ^ 5 = α ^ 2 + α := by
    calc
      α ^ 5 = α * α ^ 4 := by ring
      _ = α ^ 2 + α := by rw [hp4]; ring
  have hp6 : α ^ 6 = α ^ 3 + α ^ 2 := by
    calc
      α ^ 6 = α * α ^ 5 := by ring
      _ = α ^ 3 + α ^ 2 := by rw [hp5]; ring
  have hp7 : α ^ 7 = α ^ 3 + α + 1 := by
    calc
      α ^ 7 = α * α ^ 6 := by ring
      _ = α ^ 4 + α ^ 3 := by rw [hp6]; ring
      _ = α ^ 3 + α + 1 := by rw [hp4]; ring
  have hp8 : α ^ 8 = α ^ 2 + 1 := by
    calc
      α ^ 8 = (α ^ 4) ^ 2 := by ring
      _ = (α + 1) ^ 2 := by rw [hp4]
      _ = (α ^ 2 + 1) + α * (2 : R) := by ring
      _ = α ^ 2 + 1 := by rw [h2]; ring
  have hp9 : α ^ 9 = α ^ 3 + α := by
    calc
      α ^ 9 = α * α ^ 8 := by ring
      _ = α ^ 3 + α := by rw [hp8]; ring
  have hp10 : α ^ 10 = α ^ 2 + α + 1 := by
    calc
      α ^ 10 = α * α ^ 9 := by ring
      _ = α ^ 4 + α ^ 2 := by rw [hp9]; ring
      _ = α ^ 2 + α + 1 := by rw [hp4]; ring
  have hp11 : α ^ 11 = α ^ 3 + α ^ 2 + α := by
    calc
      α ^ 11 = α * α ^ 10 := by ring
      _ = α ^ 3 + α ^ 2 + α := by rw [hp10]; ring
  have hp12 : α ^ 12 = α ^ 3 + α ^ 2 + α + 1 := by
    calc
      α ^ 12 = α * α ^ 11 := by ring
      _ = α ^ 4 + α ^ 3 + α ^ 2 := by rw [hp11]; ring
      _ = α ^ 3 + α ^ 2 + α + 1 := by rw [hp4]; ring
  have hp13 : α ^ 13 = α ^ 3 + α ^ 2 + 1 := by
    calc
      α ^ 13 = α * α ^ 12 := by ring
      _ = α ^ 4 + α ^ 3 + α ^ 2 + α := by rw [hp12]; ring
      _ = (α ^ 3 + α ^ 2 + 1) + α * (2 : R) := by rw [hp4]; ring
      _ = α ^ 3 + α ^ 2 + 1 := by rw [h2]; ring
  have hp14 : α ^ 14 = α ^ 3 + 1 := by
    calc
      α ^ 14 = α * α ^ 13 := by ring
      _ = α ^ 4 + α ^ 3 + α := by rw [hp13]; ring
      _ = (α ^ 3 + 1) + α * (2 : R) := by rw [hp4]; ring
      _ = α ^ 3 + 1 := by rw [h2]; ring
  have hp15 : α ^ 15 = 1 := by
    calc
      α ^ 15 = α * α ^ 14 := by ring
      _ = α ^ 4 + α := by rw [hp14]; ring
      _ = 1 + α * (2 : R) := by rw [hp4]; ring
      _ = 1 := by rw [h2]; ring
  exact ⟨hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15⟩

private lemma permNat_two_four_eq (k : ℕ) :
    permNat 2 4 k = permGenNat 2 ((Finset.range 2).filter Even) 4 k := by
  rw [permNat_def, evenRange_def]

/-- Complete 16-row table of images $B_\alpha(x_i)$ for $p = 2, n = 4$ in characteristic `2`
when $\alpha^4 + \alpha + 1 = 0$. -/
theorem bijAlpha_two_four_conway_table {R : Type*} [CommRing R] [CharP R 2] {α : R}
    (hα : α ^ 4 + α + 1 = 0) :
    List.ofFn (fun i : Fin 16 ↦ if i.1 = 0 then (0 : R) else α ^ permNat 2 4 i.1) =
      [0, α, α ^ 3, α ^ 2, α ^ 3 + α ^ 2, α ^ 3 + α + 1, α ^ 2 + α, α + 1,
       α ^ 3 + α ^ 2 + α + 1, α ^ 3 + α ^ 2 + 1, 1, α ^ 3 + 1, α ^ 2 + α + 1,
       α ^ 3 + α ^ 2 + α, α ^ 3 + α, α ^ 2 + 1] := by
  obtain ⟨hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15⟩ :=
    char_two_conway_pows hα
  simp only [permNat_two_four_eq]
  have hv1 : permGenNat 2 ((Finset.range 2).filter Even) 4 1 = 1 := by decide
  have hv2 : permGenNat 2 ((Finset.range 2).filter Even) 4 2 = 3 := by decide
  have hv3 : permGenNat 2 ((Finset.range 2).filter Even) 4 3 = 2 := by decide
  have hv4 : permGenNat 2 ((Finset.range 2).filter Even) 4 4 = 6 := by decide
  have hv5 : permGenNat 2 ((Finset.range 2).filter Even) 4 5 = 7 := by decide
  have hv6 : permGenNat 2 ((Finset.range 2).filter Even) 4 6 = 5 := by decide
  have hv7 : permGenNat 2 ((Finset.range 2).filter Even) 4 7 = 4 := by decide
  have hv8 : permGenNat 2 ((Finset.range 2).filter Even) 4 8 = 12 := by decide
  have hv9 : permGenNat 2 ((Finset.range 2).filter Even) 4 9 = 13 := by decide
  have hv10 : permGenNat 2 ((Finset.range 2).filter Even) 4 10 = 15 := by decide
  have hv11 : permGenNat 2 ((Finset.range 2).filter Even) 4 11 = 14 := by decide
  have hv12 : permGenNat 2 ((Finset.range 2).filter Even) 4 12 = 10 := by decide
  have hv13 : permGenNat 2 ((Finset.range 2).filter Even) 4 13 = 11 := by decide
  have hv14 : permGenNat 2 ((Finset.range 2).filter Even) 4 14 = 9 := by decide
  have hv15 : permGenNat 2 ((Finset.range 2).filter Even) 4 15 = 8 := by decide
  simp [List.ofFn_succ, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13,
    hv14, hv15, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15]

/-- Representative rows ($i = 4, 5, 8, 10, 15$) of $B_\alpha(x_i) = \alpha^{\pi_{2^4}(i)}$ in
characteristic `2` when $\alpha^4 + \alpha + 1 = 0$. -/
theorem bijAlpha_two_four_conway_rows {R : Type*} [CommRing R] [CharP R 2] {α : R}
    (hα : α ^ 4 + α + 1 = 0) :
    α ^ permNat 2 4 4 = α ^ 3 + α ^ 2 ∧
      α ^ permNat 2 4 5 = α ^ 3 + α + 1 ∧
      α ^ permNat 2 4 8 = α ^ 3 + α ^ 2 + α + 1 ∧
      α ^ permNat 2 4 10 = 1 ∧
      α ^ permNat 2 4 15 = α ^ 2 + 1 := by
  obtain ⟨_, _, hp6, hp7, hp8, _, _, _, hp12, _, _, hp15⟩ := char_two_conway_pows hα
  simp only [permNat_two_four_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [show permGenNat 2 ((Finset.range 2).filter Even) 4 4 = 6 by decide] using hp6
  · simpa [show permGenNat 2 ((Finset.range 2).filter Even) 4 5 = 7 by decide] using hp7
  · simpa [show permGenNat 2 ((Finset.range 2).filter Even) 4 8 = 12 by decide] using hp12
  · simpa [show permGenNat 2 ((Finset.range 2).filter Even) 4 10 = 15 by decide] using hp15
  · simpa [show permGenNat 2 ((Finset.range 2).filter Even) 4 15 = 8 by decide] using hp8

end Papers.arxiv_2111_13745
