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

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2111_13745.IncreasingIndices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fixed Points of Iterated Sawtooth Maps and Big-Endian Base-$p$ Digits

This module formalizes, under standard Lean axioms, the big-endian $n$-digit base-$p$
representation notation $k = (a_1 \dots a_n)_p$ (`arXiv:2111.13745v3`, `ff2023.tex`, §3), the
explicit enumeration and strict ordering of the $p^n$ fixed points of $g_{p,I}^n$ (Proposition 6.3)
and $g_p^n$ (Proposition 3.1), the index transition map describing how $g_{p,I}$ maps
$\mathrm{FP}(g_{p,I}^n)$ into itself, and Examples 3.4 and 3.6 for $g_2^3$.

## Main declarations

* `Papers.«arxiv-2111.13745».digitBig`, `Papers.«arxiv-2111.13745».ofDigitsBig`: big-endian
  $n$-digit base-$p$ extraction and evaluation, with `ofDigitsBig_digitBig`, `digitBig_ofDigitsBig`,
  `ofDigitsBig_cons`, `ofDigitsBig_snoc`, and `ofDigitsBig_complement`.
* `Papers.«arxiv-2111.13745».fixedPtGen`, `Papers.«arxiv-2111.13745».fixedPtGenOrderIso`: the
  strictly increasing enumeration $x_0 < \dots < x_{p^n - 1}$ of $\mathrm{FP}(g_{p,I}^n)$
  (Proposition 6.3).
* `Papers.«arxiv-2111.13745».fixedPt`, `Papers.«arxiv-2111.13745».fixedPtOrderIso`: specialization
  to $\mathrm{FP}(g_p^n)$ (Proposition 3.1).
* `Papers.«arxiv-2111.13745».nextFixedPtIndex`, `Papers.«arxiv-2111.13745».sawtoothGen_fixedPtGen`:
  exact index formula for $g_{p,I}(x_k)$.

## Source correspondence

* `ff2023.tex`, §3, Proposition 3.1: `fixedPt`, `fixedPt_val`, `fixedPtOrderIso`,
  `fixedPoints_sawtooth_iterate_eq_range`, `ncard_fixedPoints_sawtooth_iterate`.
* `ff2023.tex`, §3, Notation 3.2 (base-$p$ notation $(a_1 \dots a_n)_p$): `digitBig`,
  `ofDigitsBig`.
* `ff2023.tex`, §3, Examples 3.4 and 3.6 ($p = 2, n = 3$):
  `fixedPt_two_three_vals`, `sawtooth_two_three_orbits`.
* `ff2023.tex`, §6, Proposition 6.3: `fixedPtGen`, `fixedPtGenOrderIso`,
  `fixedPoints_sawtoothGen_iterate_eq_range`, `ncard_fixedPoints_sawtoothGen_iterate`.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped BigOperators

/-! ### 1. Big-Endian $n$-Digit Base-$p$ Representation $(a_1 \dots a_n)_p$ -/

/-- The `i`-th big-endian base-`p` digit of `k` among `n` digits (`0`-indexed from most significant
`i = 0` to least significant `i = n - 1`). -/
def digitBig (p n k : ℕ) (i : Fin n) : ℕ :=
  (k / p ^ (n - 1 - i.1)) % p

theorem digitBig_def (p n k : ℕ) (i : Fin n) :
    digitBig p n k i = (k / p ^ (n - 1 - i.1)) % p := by
  rfl

theorem digitBig_lt {p n k : ℕ} (hp : 1 ≤ p) (i : Fin n) : digitBig p n k i < p :=
  Nat.mod_lt _ hp

/-- Big-endian base-`p` evaluation $\sum_{i=0}^{n-1} d_i p^{n - 1 - i}$. -/
def ofDigitsBig (p : ℕ) {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, d i * p ^ (n - 1 - i.1)

theorem ofDigitsBig_def (p : ℕ) {n : ℕ} (d : Fin n → ℕ) :
    ofDigitsBig p d = ∑ i : Fin n, d i * p ^ (n - 1 - i.1) := by
  rfl

@[simp]
theorem ofDigitsBig_zero (p : ℕ) (d : Fin 0 → ℕ) : ofDigitsBig p d = 0 := by
  simp [ofDigitsBig_def]

/-- Head-tail decomposition of an `(n + 1)`-digit big-endian base-`p` number. -/
theorem ofDigitsBig_cons (p : ℕ) {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ofDigitsBig p d = d 0 * p ^ n + ofDigitsBig p (fun i : Fin n ↦ d i.succ) := by
  rw [ofDigitsBig_def, Fin.sum_univ_succ, ofDigitsBig_def]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n - (i.1 + 1) = n - 1 - i.1 := by omega
  rw [hsub]

/-- Init-last decomposition of an `(n + 1)`-digit big-endian base-`p` number. -/
theorem ofDigitsBig_snoc (p : ℕ) {n : ℕ} (d : Fin (n + 1) → ℕ) :
    ofDigitsBig p d = p * ofDigitsBig p (fun i : Fin n ↦ d i.castSucc) + d (Fin.last n) := by
  rw [ofDigitsBig_def, Fin.sum_univ_castSucc, ofDigitsBig_def, Finset.mul_sum]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : n - i.1 = (n - 1 - i.1) + 1 := by omega
  rw [hsub, pow_succ']
  ring

theorem ofDigitsBig_lt {p n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, d i < p) :
    ofDigitsBig p d < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofDigitsBig_cons, pow_succ']
    have htail : ofDigitsBig p (fun i : Fin n ↦ d i.succ) < p ^ n := ih (fun i ↦ hd i.succ)
    have hhead : d 0 + 1 ≤ p := hd 0
    calc
      d 0 * p ^ n + ofDigitsBig p (fun i : Fin n ↦ d i.succ)
        < d 0 * p ^ n + p ^ n := Nat.add_lt_add_left htail _
      _ = (d 0 + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hhead

/-- Complementing every digit $d_i \mapsto p - 1 - d_i$ sends `k` to `p^n - 1 - k`. -/
theorem ofDigitsBig_complement {p n : ℕ} (hp : 1 ≤ p) {d : Fin n → ℕ} (hd : ∀ i, d i < p) :
    ofDigitsBig p (fun i ↦ p - 1 - d i) = p ^ n - 1 - ofDigitsBig p d := by
  have hsum : ofDigitsBig p (fun i ↦ p - 1 - d i) + ofDigitsBig p d = p ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ofDigitsBig_cons, ofDigitsBig_cons]
      have h0 : p - 1 - d 0 + d 0 = p - 1 := Nat.sub_add_cancel (Nat.le_pred_of_lt (hd 0))
      have hih : ofDigitsBig p (fun i : Fin n ↦ p - 1 - d i.succ) +
          ofDigitsBig p (fun i : Fin n ↦ d i.succ) = p ^ n - 1 := ih (fun i ↦ hd i.succ)
      have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp
      calc
        ((p - 1 - d 0) * p ^ n + ofDigitsBig p (fun i : Fin n ↦ p - 1 - d i.succ)) +
            (d 0 * p ^ n + ofDigitsBig p (fun i : Fin n ↦ d i.succ))
          = (p - 1 - d 0 + d 0) * p ^ n +
              (ofDigitsBig p (fun i : Fin n ↦ p - 1 - d i.succ) +
                ofDigitsBig p (fun i : Fin n ↦ d i.succ)) := by ring
        _ = (p - 1) * p ^ n + (p ^ n - 1) := by rw [h0, hih]
        _ = (p - 1) * p ^ n + p ^ n - 1 := (Nat.add_sub_assoc hpn_pos _).symm
        _ = (p - 1 + 1) * p ^ n - 1 := by rw [add_mul, one_mul]
        _ = p ^ (n + 1) - 1 := by rw [Nat.sub_add_cancel hp, pow_succ']
  omega

theorem digitBig_succ_zero {p n k : ℕ} (hp : 1 ≤ p) (hk : k < p ^ (n + 1)) :
    digitBig p (n + 1) k 0 = k / p ^ n := by
  rw [digitBig_def, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
  have hlt : k / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n)]
    simpa [pow_succ'] using hk
  exact Nat.mod_eq_of_lt hlt

theorem digitBig_succ_succ (p n k : ℕ) (i : Fin n) :
    digitBig p (n + 1) k i.succ = digitBig p n (k % p ^ n) i := by
  rw [digitBig_def, digitBig_def, Fin.val_succ]
  have hsub : n + 1 - 1 - (i.1 + 1) = n - 1 - i.1 := by omega
  rw [hsub]
  set e := n - 1 - i.1
  have hpow : p ^ n = p ^ e * p ^ (n - e) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hge : 1 ≤ n - e := by omega
  have hpow2 : p ^ (n - e) = p * p ^ (n - e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ']
  have hdiv_mod : (k % p ^ n) / p ^ e = (k / p ^ e) % p ^ (n - e) := by
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [hdiv_mod, hpow2, Nat.mod_mul_right_mod]

theorem ofDigitsBig_digitBig {p n : ℕ} (hp : 1 ≤ p) :
    ∀ {k : ℕ}, k < p ^ n → ofDigitsBig p (digitBig p n k) = k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    simp [hk0]
  | succ n ih =>
    intro k hk
    rw [ofDigitsBig_cons, digitBig_succ_zero hp hk]
    have htail : (fun i : Fin n ↦ digitBig p (n + 1) k i.succ) = digitBig p n (k % p ^ n) := by
      ext i; exact digitBig_succ_succ p n k i
    rw [htail, ih (Nat.mod_lt k (pow_pos hp n)), mul_comm]
    exact Nat.div_add_mod k (p ^ n)

theorem digitBig_ofDigitsBig {p n : ℕ} (hp : 1 ≤ p) :
    ∀ {d : Fin n → ℕ}, (∀ i, d i < p) → ∀ i : Fin n, digitBig p n (ofDigitsBig p d) i = d i := by
  induction n with
  | zero => intro _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro d hd i
    have hlt := ofDigitsBig_lt hd
    have hpn_pos : 0 < p ^ n := pow_pos hp n
    have htail_lt : ofDigitsBig p (fun j : Fin n ↦ d j.succ) < p ^ n :=
      ofDigitsBig_lt (fun j ↦ hd j.succ)
    refine Fin.cases ?_ ?_ i
    · rw [digitBig_succ_zero hp hlt, ofDigitsBig_cons, mul_comm (d 0),
        Nat.add_comm, Nat.add_mul_div_left _ _ hpn_pos, Nat.div_eq_of_lt htail_lt, zero_add]
    · intro j
      rw [digitBig_succ_succ, ofDigitsBig_cons, mul_comm (d 0),
        Nat.mul_add_mod, Nat.mod_eq_of_lt htail_lt]
      exact ih (fun m ↦ hd m.succ) j

/-! ### 2. Fixed Points of $g_{p,I}^n$ and $g_p^n$ (Propositions 6.3 and 3.1) -/

private lemma fixedPtGen_mem_Icc {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < p ^ n) :
    (if k ∈ increasingIndices p I n then (k : ℝ) / ((p : ℝ) ^ n - 1)
      else ((k : ℝ) + 1) / ((p : ℝ) ^ n + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn_real : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  have hk_le : (k : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast hk
  split_ifs
  · constructor
    · exact div_nonneg (Nat.cast_nonneg k) (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  · constructor
    · positivity
    · rw [div_le_one (by linarith)]
      linarith

/-- The `k`-th fixed point $x_k \in [0, 1]$ of $g_{p,I}^n$, equal to $k / (p^n - 1)$ if
$k \in I_{p^n}$ and $(k + 1) / (p^n + 1)$ otherwise (Proposition 6.3). -/
noncomputable def fixedPtGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) : unitInterval :=
  ⟨if k.1 ∈ increasingIndices p I n then (k.1 : ℝ) / ((p : ℝ) ^ n - 1)
    else ((k.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1),
    fixedPtGen_mem_Icc hp I hn k.2⟩

theorem fixedPtGen_val {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    (fixedPtGen hp I hn k : ℝ) =
      if k.1 ∈ increasingIndices p I n then (k.1 : ℝ) / ((p : ℝ) ^ n - 1)
      else ((k.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1) := by
  rfl

/-- The `k`-th fixed point $x_k \in [0, 1]$ of $g_p^n$ (Proposition 3.1). -/
noncomputable def fixedPt {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) : unitInterval :=
  fixedPtGen hp (evenRange p) hn k

theorem fixedPt_def {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    fixedPt hp hn k = fixedPtGen hp (evenRange p) hn k := by
  rfl

/-- Explicit formula for `fixedPt`: $x_k = k / (p^n - 1)$ if `k` is even, and
$(k + 1) / (p^n + 1)$ if `k` is odd (Proposition 3.1). -/
theorem fixedPt_val {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    (fixedPt hp hn k : ℝ) =
      if Even k.1 then (k.1 : ℝ) / ((p : ℝ) ^ n - 1)
      else ((k.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1) := by
  rw [fixedPt_def, fixedPtGen_val, increasingIndices_evenRange (by omega)]
  by_cases hev : Even k.1 <;> simp [mem_evenRange, hev, k.2]

theorem fixedPtGen_bounds {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    (k.1 : ℝ) / (p : ℝ) ^ n ≤ (fixedPtGen hp I hn k : ℝ) ∧
      (fixedPtGen hp I hn k : ℝ) ≤ ((k.1 : ℝ) + 1) / (p : ℝ) ^ n ∧
      (0 < k.1 → (k.1 : ℝ) / (p : ℝ) ^ n < (fixedPtGen hp I hn k : ℝ)) ∧
      (k.1 + 1 < p ^ n → (fixedPtGen hp I hn k : ℝ) < ((k.1 : ℝ) + 1) / (p : ℝ) ^ n) := by
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  have hk_lt : (k.1 : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast k.2
  rw [fixedPtGen_val]
  split_ifs
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · intro hk0
      have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast hk0
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · intro hk1
      have hk1' : (k.1 : ℝ) + 1 < (p : ℝ) ^ n := by exact_mod_cast hk1
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · intro _
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · intro _
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The fixed points $x_0 < x_1 < \dots < x_{p^n - 1}$ of $g_{p,I}^n$ are strictly increasing. -/
theorem fixedPtGen_strictMono {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (fixedPtGen hp I hn) := by
  intro i j hij
  have hij_nat : i.1 + 1 ≤ j.1 := hij
  have hi_bound := fixedPtGen_bounds hp I hn i
  have hj_bound := fixedPtGen_bounds hp I hn j
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hmid : ((i.1 : ℝ) + 1) / (p : ℝ) ^ n ≤ (j.1 : ℝ) / (p : ℝ) ^ n := by
    rw [div_le_div_iff_of_pos_right hpn_pos]
    exact_mod_cast hij_nat
  have hj_pos : 0 < j.1 := by omega
  change (fixedPtGen hp I hn i : ℝ) < (fixedPtGen hp I hn j : ℝ)
  exact lt_of_le_of_lt (hi_bound.2.1.trans hmid) (hj_bound.2.2.1 hj_pos)

theorem fixedPt_strictMono {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (fixedPt hp hn) :=
  fixedPtGen_strictMono hp (evenRange p) hn

/-- Every `fixedPtGen hp I hn k` is a fixed point of `(sawtoothGen p I)^[n]`. -/
theorem isFixedPt_sawtoothGen_iterate_fixedPtGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    Function.IsFixedPt (sawtoothGen p I)^[n] (fixedPtGen hp I hn k) := by
  have hp1 : 1 ≤ p := by omega
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  have hb := fixedPtGen_bounds hp I hn k
  ext
  by_cases hk0 : k.1 = 0 ∧ 0 ∈ increasingIndices p I n
  · have hx0 : fixedPtGen hp I hn k = 0 := Subtype.ext (by
      rw [fixedPtGen_val, hk0.1]
      simp [hk0.2])
    rw [hx0, sawtoothGen_iterate_zero hp1]
    simp [hk0.2]
  · by_cases hk1 : k.1 = p ^ n - 1 ∧ p ^ n - 1 ∈ increasingIndices p I n
    · have hx1 : fixedPtGen hp I hn k = 1 := Subtype.ext (by
        rw [fixedPtGen_val, hk1.1]
        simp only [hk1.2, ↓reduceIte]
        have hcast : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hcast, div_self (by linarith)]
        rfl)
      rw [hx1, sawtoothGen_iterate_one hp1]
      simp [hk1.2]
    · have hxL : (k.1 : ℝ) / (p : ℝ) ^ n < (fixedPtGen hp I hn k : ℝ) := by
        by_cases hpos : 0 < k.1
        · exact hb.2.2.1 hpos
        · have hk_zero : k.1 = 0 := by omega
          have hnot : 0 ∉ increasingIndices p I n := fun h ↦ hk0 ⟨hk_zero, h⟩
          rw [fixedPtGen_val, hk_zero]
          simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_div, zero_add]
          positivity
      have hxR : (fixedPtGen hp I hn k : ℝ) < ((k.1 : ℝ) + 1) / (p : ℝ) ^ n := by
        by_cases hlt : k.1 + 1 < p ^ n
        · exact hb.2.2.2 hlt
        · have hk_last : k.1 = p ^ n - 1 := by omega
          have hnot : p ^ n - 1 ∉ increasingIndices p I n := fun h ↦ hk1 ⟨hk_last, h⟩
          rw [fixedPtGen_val, hk_last]
          simp only [hnot, ↓reduceIte]
          have hcast : ((p ^ n - 1 : ℕ) : ℝ) + 1 = (p : ℝ) ^ n := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast, div_self (by linarith), div_lt_one (by linarith)]
          linarith
      rw [sawtoothGen_iterate_apply_Ioo hp1 I n k.2 hxL hxR, fixedPtGen_val]
      split_ifs
      · field_simp [show (p : ℝ) ^ n - 1 ≠ 0 by linarith]; ring
      · field_simp [show (p : ℝ) ^ n + 1 ≠ 0 by linarith]; ring

theorem isFixedPt_sawtooth_iterate_fixedPt {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Function.IsFixedPt (sawtooth p)^[n] (fixedPt hp hn k) := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn, fixedPt_def]
  exact isFixedPt_sawtoothGen_iterate_fixedPtGen hp (evenRange p) hn k

/-- **Proposition 6.3**: the fixed-point set of `(sawtoothGen p I)^[n]` is precisely the range of
`fixedPtGen hp I hn`. -/
theorem fixedPoints_sawtoothGen_iterate_eq_range {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.fixedPoints (sawtoothGen p I)^[n] = Set.range (fixedPtGen hp I hn) := by
  have hp1 : 1 ≤ p := by omega
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hpn_two : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  ext x
  constructor
  · intro hx
    have hfx : ((sawtoothGen p I)^[n] x : ℝ) = x.1 := congrArg Subtype.val hx
    by_cases hx1 : x = 1
    · subst hx1
      rw [sawtoothGen_iterate_one hp1] at hfx
      have hmem : p ^ n - 1 ∈ increasingIndices p I n := by
        by_contra hnot
        simp [hnot] at hfx
      refine ⟨⟨p ^ n - 1, Nat.sub_lt (by omega) zero_lt_one⟩, Subtype.ext ?_⟩
      rw [fixedPtGen_val]
      simp only [hmem, ↓reduceIte]
      have hcast : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_self (by linarith)]
      rfl
    · have hx_lt : x.1 < 1 := lt_of_le_of_ne x.2.2 (fun h ↦ hx1 (Subtype.ext (by simp [h])))
      set k := ⌊(p : ℝ) ^ n * x.1⌋₊
      have hk_lt : k < p ^ n := by
        rw [Nat.floor_lt (mul_nonneg hpn_pos.le x.2.1), Nat.cast_pow]
        exact mul_lt_of_lt_one_right hpn_pos hx_lt
      have hkL : (k : ℝ) / (p : ℝ) ^ n ≤ x.1 := by
        rw [div_le_iff₀ hpn_pos, mul_comm]
        exact Nat.floor_le (mul_nonneg hpn_pos.le x.2.1)
      have hkR : x.1 < ((k : ℝ) + 1) / (p : ℝ) ^ n := by
        rw [lt_div_iff₀ hpn_pos, mul_comm]
        exact Nat.lt_floor_add_one ((p : ℝ) ^ n * x.1)
      rcases lt_or_eq_of_le hkL with hlt | heq
      · have hval := sawtoothGen_iterate_apply_Ioo hp1 I n hk_lt hlt hkR
        rw [hfx] at hval
        refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
        rw [fixedPtGen_val]
        by_cases hmem : k ∈ increasingIndices p I n
        · simp only [hmem, ↓reduceIte] at hval ⊢
          rw [div_eq_iff (by linarith)]
          linarith
        · simp only [hmem, ↓reduceIte] at hval ⊢
          rw [div_eq_iff (by linarith)]
          linarith
      · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · have hx0 : x = 0 := Subtype.ext (by simp [← heq, hk0])
          subst hx0
          rw [sawtoothGen_iterate_zero hp1] at hfx
          have hmem : 0 ∈ increasingIndices p I n := by
            by_contra hnot
            simp [hnot] at hfx
          refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
          rw [fixedPtGen_val]
          simp [hmem]
        · exfalso
          have h01 := sawtoothGen_iterate_div_pow_eq_zero_or_one hp1 I n hk_lt.le x heq.symm
          rw [hfx, ← heq] at h01
          have hgt0 : (0 : ℝ) < (k : ℝ) / (p : ℝ) ^ n := by
            have : (0 : ℝ) < k := by exact_mod_cast hk_pos
            positivity
          have hlt1 : (k : ℝ) / (p : ℝ) ^ n < 1 := by
            rw [div_lt_one hpn_pos]
            exact_mod_cast hk_lt
          rcases h01 with h0 | h1 <;> linarith
  · rintro ⟨k, rfl⟩
    exact isFixedPt_sawtoothGen_iterate_fixedPtGen hp I hn k

/-- **Proposition 3.1**: the fixed-point set of `(sawtooth p)^[n]` is precisely the range of
`fixedPt hp hn`. -/
theorem fixedPoints_sawtooth_iterate_eq_range {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Function.fixedPoints (sawtooth p)^[n] = Set.range (fixedPt hp hn) := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn, fixedPoints_sawtoothGen_iterate_eq_range hp (evenRange p) hn]
  rfl

/-- Order isomorphism `Fin (p ^ n) ≃o Function.fixedPoints (sawtoothGen p I)^[n]` enumerating the
$p^n$ fixed points $x_0 < \dots < x_{p^n - 1}$ (Proposition 6.3). -/
noncomputable def fixedPtGenOrderIso {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Fin (p ^ n) ≃o Function.fixedPoints (sawtoothGen p I)^[n] :=
  ((fixedPtGen_strictMono hp I hn).orderIso (fixedPtGen hp I hn)).trans
    (Set.orderIsoOfEq _ _ (fixedPoints_sawtoothGen_iterate_eq_range hp I hn).symm)

@[simp]
theorem fixedPtGenOrderIso_apply_coe {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    ((fixedPtGenOrderIso hp I hn k : Function.fixedPoints (sawtoothGen p I)^[n]) : unitInterval) =
      fixedPtGen hp I hn k := by
  simp [fixedPtGenOrderIso]

/-- Order isomorphism `Fin (p ^ n) ≃o Function.fixedPoints (sawtooth p)^[n]` enumerating the
$p^n$ fixed points $x_0 < \dots < x_{p^n - 1}$ (Proposition 3.1). -/
noncomputable def fixedPtOrderIso {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Fin (p ^ n) ≃o Function.fixedPoints (sawtooth p)^[n] :=
  (fixedPtGenOrderIso hp (evenRange p) hn).trans
    (Set.orderIsoOfEq _ _ (by rw [funext (sawtooth_def p)]))

@[simp]
theorem fixedPtOrderIso_apply_coe {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    ((fixedPtOrderIso hp hn k : Function.fixedPoints (sawtooth p)^[n]) : unitInterval) =
      fixedPt hp hn k := by
  simp [fixedPtOrderIso, fixedPt_def]

/-- `(sawtoothGen p I)^[n]` has `Finite` fixed-point set of cardinality `p ^ n`
(Proposition 6.3). -/
theorem finite_fixedPoints_sawtoothGen_iterate {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (sawtoothGen p I)^[n]).Finite := by
  rw [fixedPoints_sawtoothGen_iterate_eq_range hp I hn]
  exact Set.finite_range _

theorem ncard_fixedPoints_sawtoothGen_iterate {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (sawtoothGen p I)^[n]).ncard = p ^ n := by
  rw [fixedPoints_sawtoothGen_iterate_eq_range hp I hn,
    Set.ncard_range_of_injective (fixedPtGen_strictMono hp I hn).injective, Nat.card_fin]

theorem finite_fixedPoints_sawtooth_iterate {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (sawtooth p)^[n]).Finite := by
  rw [fixedPoints_sawtooth_iterate_eq_range hp hn]
  exact Set.finite_range _

theorem ncard_fixedPoints_sawtooth_iterate {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints (sawtooth p)^[n]).ncard = p ^ n := by
  rw [fixedPoints_sawtooth_iterate_eq_range hp hn,
    Set.ncard_range_of_injective (fixedPt_strictMono hp hn).injective, Nat.card_fin]

/-! ### 3. Action of $g_{p,I}$ on $\mathrm{FP}(g_{p,I}^n)$ -/

/-- Any self-map `f` maps `Function.fixedPoints f^[n]` into itself. -/
theorem mapsTo_fixedPoints_iterate {α : Type*} (f : α → α) (n : ℕ)
    {x : α} (hx : x ∈ Function.fixedPoints f^[n]) :
    f x ∈ Function.fixedPoints f^[n] := by
  change f^[n] (f x) = f x
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]

/-- Index transition map sending `k < p^n` to `k' < p^n` such that `g_{p,I}(x_k) = x_{k'}`. -/
noncomputable def nextFixedPtIndex (p : ℕ) (I : Finset ℕ) (n k : ℕ) : ℕ :=
  let a := k / p ^ (n - 1)
  let r := k % p ^ (n - 1)
  let a' := if k ∈ increasingIndices p I n then a else p - 1 - a
  if a ∈ I then p * r + a' else p * (p ^ (n - 1) - 1 - r) + (p - 1 - a')

theorem nextFixedPtIndex_def (p : ℕ) (I : Finset ℕ) (n k : ℕ) :
    nextFixedPtIndex p I n k =
      let a := k / p ^ (n - 1)
      let r := k % p ^ (n - 1)
      let a' := if k ∈ increasingIndices p I n then a else p - 1 - a
      if a ∈ I then p * r + a' else p * (p ^ (n - 1) - 1 - r) + (p - 1 - a') := by
  rfl

theorem nextFixedPtIndex_lt {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k < p ^ n) :
    nextFixedPtIndex p I n k < p ^ n := by
  have hp1 : 1 ≤ p := by omega
  have hpow : p ^ n = p * p ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpm1_pos : 0 < p ^ (n - 1) := pow_pos hp1 (n - 1)
  set a := k / p ^ (n - 1)
  set r := k % p ^ (n - 1)
  have ha_lt : a < p := by
    rw [Nat.div_lt_iff_lt_mul hpm1_pos]
    simpa [mul_comm, ← hpow] using hk
  have hr_lt : r < p ^ (n - 1) := Nat.mod_lt k hpm1_pos
  rw [nextFixedPtIndex_def, hpow]
  change (let a' := if k ∈ increasingIndices p I n then a else p - 1 - a
    if a ∈ I then p * r + a' else p * (p ^ (n - 1) - 1 - r) + (p - 1 - a')) < p * p ^ (n - 1)
  set a' := if k ∈ increasingIndices p I n then a else p - 1 - a
  have ha'_lt : a' < p := by
    dsimp [a']
    split_ifs
    · exact ha_lt
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp1 zero_lt_one)
  by_cases haI : a ∈ I
  · simp only [haI, ↓reduceIte]
    calc
      p * r + a' < p * r + p := Nat.add_lt_add_left ha'_lt _
      _ = p * (r + 1) := by ring
      _ ≤ p * p ^ (n - 1) := Nat.mul_le_mul_left p hr_lt
  · simp only [haI, ↓reduceIte]
    have hcomp_lt : p - 1 - a' < p :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp1 zero_lt_one)
    have hr'_lt : p ^ (n - 1) - 1 - r < p ^ (n - 1) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpm1_pos zero_lt_one)
    calc
      p * (p ^ (n - 1) - 1 - r) + (p - 1 - a')
        < p * (p ^ (n - 1) - 1 - r) + p := Nat.add_lt_add_left hcomp_lt _
      _ = p * (p ^ (n - 1) - 1 - r + 1) := by ring
      _ ≤ p * p ^ (n - 1) := Nat.mul_le_mul_left p hr'_lt

/-- Applying `sawtoothGen p I` to `fixedPtGen hp I hn k` yields
`fixedPtGen hp I hn ⟨nextFixedPtIndex p I n k.1, ...⟩`. -/
theorem sawtoothGen_fixedPtGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    sawtoothGen p I (fixedPtGen hp I hn k) =
      fixedPtGen hp I hn ⟨nextFixedPtIndex p I n k.1, nextFixedPtIndex_lt hp I hn k.2⟩ := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn_two : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by linarith
  have hpow : p ^ n = p * p ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpow_real : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hpm1_pos : 0 < p ^ (n - 1) := pow_pos hp1 (n - 1)
  set a := k.1 / p ^ (n - 1)
  set r := k.1 % p ^ (n - 1)
  have hk_eq : a * p ^ (n - 1) + r = k.1 := by rw [mul_comm]; exact Nat.div_add_mod k.1 _
  have hk_real : (k.1 : ℝ) = (a : ℝ) * (p : ℝ) ^ (n - 1) + r := by exact_mod_cast hk_eq.symm
  have ha_lt : a < p := by
    rw [Nat.div_lt_iff_lt_mul hpm1_pos, ← hpow]
    exact k.2
  have hr_lt : r < p ^ (n - 1) := Nat.mod_lt k.1 hpm1_pos
  set k' : Fin (p ^ n) := ⟨nextFixedPtIndex p I n k.1, nextFixedPtIndex_lt hp I hn k.2⟩
  have hfp_img : sawtoothGen p I (fixedPtGen hp I hn k) ∈
      Function.fixedPoints (sawtoothGen p I)^[n] :=
    mapsTo_fixedPoints_iterate (sawtoothGen p I) n
      (isFixedPt_sawtoothGen_iterate_fixedPtGen hp I hn k)
  obtain ⟨m, hm_eq⟩ := (fixedPoints_sawtoothGen_iterate_eq_range hp I hn ▸ hfp_img :
    sawtoothGen p I (fixedPtGen hp I hn k) ∈ Set.range (fixedPtGen hp I hn))
  suffices hval : (sawtoothGen p I (fixedPtGen hp I hn k) : ℝ) =
      if k.1 ∈ increasingIndices p I n then (k'.1 : ℝ) / ((p : ℝ) ^ n - 1)
      else ((k'.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1) by
    have hm_bounds := fixedPtGen_bounds hp I hn m
    have hk'_bounds : (k'.1 : ℝ) / (p : ℝ) ^ n ≤ (fixedPtGen hp I hn m : ℝ) ∧
        (fixedPtGen hp I hn m : ℝ) ≤ ((k'.1 : ℝ) + 1) / (p : ℝ) ^ n ∧
        (0 < k'.1 → (k'.1 : ℝ) / (p : ℝ) ^ n < (fixedPtGen hp I hn m : ℝ)) ∧
        (k'.1 + 1 < p ^ n → (fixedPtGen hp I hn m : ℝ) < ((k'.1 : ℝ) + 1) / (p : ℝ) ^ n) := by
      have hk'_lt : (k'.1 : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast k'.2
      rw [hm_eq, hval]
      split_ifs
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [div_le_div_iff₀ hpn_pos (by linarith)]; nlinarith
        · rw [div_le_div_iff₀ (by linarith) hpn_pos]; nlinarith
        · intro hpos
          have : (0 : ℝ) < k'.1 := by exact_mod_cast hpos
          rw [div_lt_div_iff₀ hpn_pos (by linarith)]; nlinarith
        · intro hlt1
          have : (k'.1 : ℝ) + 1 < (p : ℝ) ^ n := by exact_mod_cast hlt1
          rw [div_lt_div_iff₀ (by linarith) hpn_pos]; nlinarith
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [div_le_div_iff₀ hpn_pos (by linarith)]; nlinarith
        · rw [div_le_div_iff₀ (by linarith) hpn_pos]; nlinarith
        · intro _; rw [div_lt_div_iff₀ hpn_pos (by linarith)]; nlinarith
        · intro _; rw [div_lt_div_iff₀ (by linarith) hpn_pos]; nlinarith
    have hmk' : m = k' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m.1 : ℝ) + 1) / (p : ℝ) ^ n ≤ (k'.1 : ℝ) / (p : ℝ) ^ n := by
          rw [div_le_div_iff_of_pos_right hpn_pos]
          exact_mod_cast (hlt : m.1 + 1 ≤ k'.1)
        have hk'_pos : 0 < k'.1 := by omega
        linarith [hm_bounds.2.1, hk'_bounds.2.2.1 hk'_pos]
      · have hle : ((k'.1 : ℝ) + 1) / (p : ℝ) ^ n ≤ (m.1 : ℝ) / (p : ℝ) ^ n := by
          rw [div_le_div_iff_of_pos_right hpn_pos]
          exact_mod_cast (hgt : k'.1 + 1 ≤ m.1)
        have hm_pos : 0 < m.1 := by omega
        linarith [hk'_bounds.2.1, hm_bounds.2.2.1 hm_pos]
    rw [← hm_eq, hmk']
  by_cases hlast : k.1 = p ^ n - 1 ∧ k.1 ∈ increasingIndices p I n
  · have hx1 : fixedPtGen hp I hn k = 1 := Subtype.ext (by
      rw [fixedPtGen_val]
      simp only [hlast.2, ↓reduceIte]
      rw [hlast.1]
      have hcast : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_self (by linarith)]
      rfl)
    have hk_decomp : p ^ n - 1 = (p - 1) * p ^ (n - 1) + (p ^ (n - 1) - 1) := by
      calc
        p ^ n - 1 = p * p ^ (n - 1) - 1 := by rw [hpow]
        _ = (p - 1 + 1) * p ^ (n - 1) - 1 := by rw [Nat.sub_add_cancel hp1]
        _ = (p - 1) * p ^ (n - 1) + p ^ (n - 1) - 1 := by rw [add_mul, one_mul]
        _ = (p - 1) * p ^ (n - 1) + (p ^ (n - 1) - 1) := Nat.add_sub_assoc hpm1_pos _
    have ha_eq : a = p - 1 := by
      dsimp [a]
      rw [hlast.1, hk_decomp, mul_comm (p - 1), Nat.mul_add_div hpm1_pos,
        Nat.div_eq_of_lt (Nat.sub_lt hpm1_pos zero_lt_one), add_zero]
    have hr_eq : r = p ^ (n - 1) - 1 := by
      dsimp [r]
      rw [hlast.1, hk_decomp, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (Nat.sub_lt hpm1_pos zero_lt_one)]
    rw [hx1, sawtoothGen_one hp1]
    simp only [hlast.2, ↓reduceIte]
    have hk'_def : k'.1 = if p - 1 ∈ I then p * (p ^ (n - 1) - 1) + (p - 1) else 0 := by
      dsimp [k']
      rw [nextFixedPtIndex_def]
      simp only [show k.1 / p ^ (n - 1) = a from rfl, show k.1 % p ^ (n - 1) = r from rfl,
        hlast.2, ↓reduceIte, ha_eq, hr_eq, Nat.sub_self, mul_zero, add_zero]
    rw [hk'_def]
    split_ifs with hpI
    · have hnum : p * (p ^ (n - 1) - 1) + (p - 1) = p ^ n - 1 := by
        have hpow_int : (p : ℤ) ^ n = (p : ℤ) * (p : ℤ) ^ (n - 1) := by
          exact_mod_cast hpow
        zify [hpm1_pos, hp1, show 1 ≤ p ^ n by omega]
        linarith
      rw [hnum]
      have hcast : ((p ^ n - 1 : ℕ) : ℝ) = (p : ℝ) ^ n - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_self (by linarith)]
    · simp
  · have hb := fixedPtGen_bounds hp I hn k
    have hx_aL : (a : ℝ) / p ≤ (fixedPtGen hp I hn k : ℝ) := by
      have hle : (a : ℝ) / p ≤ (k.1 : ℝ) / (p : ℝ) ^ n := by
        rw [div_le_div_iff₀ hp_pos hpn_pos, hpow_real]
        have : (a : ℝ) * (p : ℝ) ^ (n - 1) ≤ k.1 := by
          linarith [hk_real, Nat.cast_nonneg (α := ℝ) r]
        nlinarith
      exact hle.trans hb.1
    have hx_aR : (fixedPtGen hp I hn k : ℝ) < ((a : ℝ) + 1) / p := by
      have hk1_le : (k.1 : ℝ) + 1 ≤ ((a : ℝ) + 1) * (p : ℝ) ^ (n - 1) := by
        have hr1 : (r : ℝ) + 1 ≤ (p : ℝ) ^ (n - 1) := by exact_mod_cast hr_lt
        linarith [hk_real]
      have hle : ((k.1 : ℝ) + 1) / (p : ℝ) ^ n ≤ ((a : ℝ) + 1) / p := by
        rw [div_le_div_iff₀ hpn_pos hp_pos, hpow_real]
        nlinarith
      by_cases hk_lt_last : k.1 + 1 < p ^ n
      · exact (hb.2.2.2 hk_lt_last).trans_le hle
      · have hk_last : k.1 = p ^ n - 1 := by omega
        have hnot : k.1 ∉ increasingIndices p I n := fun h ↦ hlast ⟨hk_last, h⟩
        have hlt1 : (fixedPtGen hp I hn k : ℝ) < ((k.1 : ℝ) + 1) / (p : ℝ) ^ n := by
          rw [fixedPtGen_val]
          simp only [hnot, ↓reduceIte]
          rw [hk_last]
          have hcast : ((p ^ n - 1 : ℕ) : ℝ) + 1 = (p : ℝ) ^ n := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast, div_self hpn_pos.ne', div_lt_one (by linarith)]
          linarith
        exact hlt1.trans_le hle
    rw [sawtoothGen_apply_of_Ico hp1 I ha_lt hx_aL hx_aR, fixedPtGen_val]
    have ha_le : a ≤ p - 1 := Nat.le_pred_of_lt ha_lt
    have hr_le : r ≤ p ^ (n - 1) - 1 := Nat.le_pred_of_lt hr_lt
    have hsub_a : ((p - 1 - a : ℕ) : ℝ) = (p : ℝ) - 1 - a := by
      rw [Nat.cast_sub ha_le, Nat.cast_sub hp1]; push_cast; rfl
    have hsub_r : ((p ^ (n - 1) - 1 - r : ℕ) : ℝ) = (p : ℝ) ^ (n - 1) - 1 - r := by
      rw [Nat.cast_sub hr_le, Nat.cast_sub hpm1_pos]; push_cast; rfl
    dsimp [k']
    rw [nextFixedPtIndex_def]
    simp only [show k.1 / p ^ (n - 1) = a from rfl, show k.1 % p ^ (n - 1) = r from rfl]
    by_cases hmem : k.1 ∈ increasingIndices p I n <;> by_cases haI : a ∈ I
    · simp only [hmem, haI, ↓reduceIte]
      push_cast
      field_simp [show (p : ℝ) ^ n - 1 ≠ 0 by linarith]
      rw [hk_real, hpow_real]; ring
    · simp only [hmem, haI, ↓reduceIte]
      push_cast
      rw [hsub_r, hsub_a]
      field_simp [show (p : ℝ) ^ n - 1 ≠ 0 by linarith]
      rw [hk_real, hpow_real]; ring
    · simp only [hmem, haI, ↓reduceIte]
      push_cast
      rw [hsub_a]
      field_simp [show (p : ℝ) ^ n + 1 ≠ 0 by linarith]
      rw [hk_real, hpow_real]; ring
    · simp only [hmem, haI, ↓reduceIte]
      have hcomp_a : p - 1 - (p - 1 - a) = a := Nat.sub_sub_self ha_le
      rw [hcomp_a]
      push_cast
      rw [hsub_r]
      field_simp [show (p : ℝ) ^ n + 1 ≠ 0 by linarith]
      rw [hk_real, hpow_real]; ring

/-! ### 4. Concrete Benchmarks: Examples 3.4 and 3.6 ($p = 2, n = 3$) -/

/-- **Example 3.4**: the eight fixed points of $g_2^3$ are
$0, 2/9, 2/7, 4/9, 4/7, 6/9, 6/7, 8/9$. -/
theorem fixedPt_two_three_vals :
    let fp := fixedPt (p := 2) (by decide) (n := 3) (by decide)
    (fp 0 : ℝ) = 0 ∧ (fp 1 : ℝ) = 2 / 9 ∧ (fp 2 : ℝ) = 2 / 7 ∧ (fp 3 : ℝ) = 4 / 9 ∧
    (fp 4 : ℝ) = 4 / 7 ∧ (fp 5 : ℝ) = 6 / 9 ∧ (fp 6 : ℝ) = 6 / 7 ∧ (fp 7 : ℝ) = 8 / 9 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [fixedPt_val, Nat.even_iff]

/-- **Example 3.6**: action of $g_2$ on the eight fixed points of $g_2^3$. -/
theorem sawtooth_two_three_orbits :
    let fp := fixedPt (p := 2) (by decide) (n := 3) (by decide)
    sawtooth 2 (fp 0) = fp 0 ∧
    sawtooth 2 (fp 1) = fp 3 ∧ sawtooth 2 (fp 3) = fp 7 ∧ sawtooth 2 (fp 7) = fp 1 ∧
    sawtooth 2 (fp 2) = fp 4 ∧ sawtooth 2 (fp 4) = fp 6 ∧ sawtooth 2 (fp 6) = fp 2 ∧
    sawtooth 2 (fp 5) = fp 5 := by
  dsimp only
  have hfn : sawtooth 2 = sawtoothGen 2 (evenRange 2) := funext (sawtooth_def 2)
  rw [hfn]
  have hstep := fun k : Fin 8 ↦
    sawtoothGen_fixedPtGen (p := 2) (by decide) (evenRange 2) (n := 3) (by decide) k
  have hidx : ∀ k : Fin 8,
      nextFixedPtIndex 2 (evenRange 2) 3 k.1 =
        let a := k.1 / 4
        let r := k.1 % 4
        let a' := if Even k.1 then a else 1 - a
        if Even a then 2 * r + a' else 2 * (3 - r) + (1 - a') := by
    intro k
    rw [nextFixedPtIndex_def, increasingIndices_evenRange (by decide)]
    simp [mem_evenRange, k.2, show k.1 / 4 < 2 by omega]
  have horb : ∀ (k m : Fin 8),
      (let a := k.1 / 4; let r := k.1 % 4; let a' := if Even k.1 then a else 1 - a
        if Even a then 2 * r + a' else 2 * (3 - r) + (1 - a')) = m.1 →
      sawtoothGen 2 (evenRange 2) (fixedPtGen (p := 2) (by decide) (evenRange 2) (n := 3)
        (by decide) k) =
        fixedPtGen (p := 2) (by decide) (evenRange 2) (n := 3) (by decide) m := by
    intro k m hm
    rw [hstep k]
    congr 1
    ext
    dsimp only
    rw [hidx k, hm]
  exact ⟨horb 0 0 (by decide), horb 1 3 (by decide), horb 3 7 (by decide), horb 7 1 (by decide),
    horb 2 4 (by decide), horb 4 6 (by decide), horb 6 2 (by decide), horb 5 5 (by decide)⟩

end Papers.arxiv_2111_13745
