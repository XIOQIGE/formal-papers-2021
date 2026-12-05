module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.TernaryCosetWords

/-!
# Third Largest Absolute Coset Leader ($m \equiv 2 \pmod 4$)

This module formalizes Theorem 3.3(2) (``) of Huang, Yue, Wu, and Shi, *Ternary
primitive LCD BCH codes* (`arXiv:2104.04193v1`), determining the third largest absolute coset
leader $\delta_3 = (3^{m - 6} - 1)/5 + 3^{m - 6} + 2 \cdot 3^{m - 5} + 2 \cdot 3^{m - 3} +
3^{m - 2}$ of $3$-cyclotomic cosets modulo $n = 3^m - 1$ for $m \equiv 2 \pmod 4$ ($m \ge 6$)
under standard Lean axioms. (The $m \equiv 0 \pmod 4$ case of Theorem 3.3(1) is formalized in
`Papers.arxiv_2104_04193.ThirdCosetLeader`.)

## Main declarations

- `Papers.arxiv_2104_04193.five_mul_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.delta3ModFourTwo_pos`,
  `Papers.arxiv_2104_04193.delta3ModFourTwo_lt_delta2Even`:
  arithmetic identity $5\delta_3 + 18 \cdot 3^{m - 6} = 3^m - 1$, positivity, and $\delta_3 <
  \delta_2$.
- `Papers.arxiv_2104_04193.delta3ModFourTwoWord`,
  `Papers.arxiv_2104_04193.evalWord_delta3ModFourTwoWord`,
  `Papers.arxiv_2104_04193.delta3ModFourTwo_lt_evalWord_shiftWord`,
  `Papers.arxiv_2104_04193.delta3ModFourTwo_lt_evalWord_comp_shiftWord`:
  the MSB-first cyclic ternary word for $\delta_3$ and strict minimality over nontrivial cyclic
  shifts and all complemented shifts.
- `Papers.arxiv_2104_04193.neg_delta3ModFourTwo_notMem`,
  `Papers.arxiv_2104_04193.disjoint_cyclotomicCoset_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.cyclotomicCoset_delta3ModFourTwo_ne_neg`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_neg_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.absCosetLeader_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.absCosetLeader_neg_delta3ModFourTwo`:
  disjointness $C_{\delta_3} \neq C_{n - \delta_3}$, cardinalities $|C_{\delta_3}| =
  |C_{n - \delta_3}| = m$, and coset leader identity $\mathrm{absCosetLeader} = \delta_3$.
- `Papers.arxiv_2104_04193.absCosetLeader_lt_delta3ModFourTwo`,
  `Papers.arxiv_2104_04193.theorem_3_3_2`:
  the third largest absolute coset leader theorem for $m \equiv 2 \pmod 4$ ($m \ge 6$).

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 3, Theorem 3.3(2) (``, lines 374–375, 410–474):
    `cyclotomicCoset_delta3ModFourTwo_ne_neg`, `card_cyclotomicCoset_delta3ModFourTwo`,
    `card_cyclotomicCoset_neg_delta3ModFourTwo`, `absCosetLeader_delta3ModFourTwo`,
    `absCosetLeader_neg_delta3ModFourTwo`, `absCosetLeader_lt_delta3ModFourTwo`, `theorem_3_3_2`.

## Formalization Notes

- None for Theorem 3.3(2).
-/

public section

open scoped Finset

namespace Papers.arxiv_2104_04193

section Theorem33Mod2

private lemma three_pow_mod_five_of_dvd_four {k : ℕ} (hk : 4 ∣ k) : 3 ^ k % 5 = 1 := by
  obtain ⟨t, rfl⟩ := hk
  rw [pow_mul]
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $5\delta_3 + 18 \cdot 3^{m - 6} = 3^m - 1$. -/
theorem five_mul_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    5 * delta3ModFourTwo m + 18 * 3 ^ (m - 6) = ternaryLen m := by
  rw [delta3ModFourTwo_def, ternaryLen_def]
  have hdvd : 4 ∣ m - 6 := by omega
  have hmod5 : 3 ^ (m - 6) % 5 = 1 := three_pow_mod_five_of_dvd_four hdvd
  have hpos : 1 ≤ 3 ^ (m - 6) := Nat.one_le_pow (m - 6) 3 (by decide)
  have hm5 : 3 ^ (m - 5) = 3 * 3 ^ (m - 6) := by
    rw [show m - 5 = (m - 6) + 1 by omega, pow_succ']
  have hm3 : 3 ^ (m - 3) = 27 * 3 ^ (m - 6) := by
    rw [show m - 3 = (m - 6) + 3 by omega, pow_add]; ring
  have hm2 : 3 ^ (m - 2) = 81 * 3 ^ (m - 6) := by
    rw [show m - 2 = (m - 6) + 4 by omega, pow_add]; ring
  have hmm : 3 ^ m = 729 * 3 ^ (m - 6) := by
    (conv_lhs => rw [show m = (m - 6) + 6 by omega, pow_add]); ring
  omega

/-- For $m \ge 6$, $0 < \delta_3$. -/
theorem delta3ModFourTwo_pos {m : ℕ} (hm6 : 6 ≤ m) :
    0 < delta3ModFourTwo m := by
  have hpow : 3 ^ 4 ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle : 3 ^ (m - 2) ≤ delta3ModFourTwo m := by
    rw [delta3ModFourTwo_def]; exact Nat.le_add_left _ _
  omega

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $\delta_3 < \delta_2$. -/
theorem delta3ModFourTwo_lt_delta2Even {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    delta3ModFourTwo m < delta2Even m := by
  have h5 := five_mul_delta3ModFourTwo hm6 hmod
  have hpos := delta3ModFourTwo_pos hm6
  have h4 := four_mul_delta2Even (Nat.even_iff.mpr (by omega : m % 2 = 0))
  have hpow : 1 ≤ 3 ^ (m - 6) := Nat.one_le_pow (m - 6) 3 (by decide)
  omega

private lemma delta3ModFourTwo_lt_ternaryLen {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    delta3ModFourTwo m < ternaryLen m := by
  have h5 := five_mul_delta3ModFourTwo hm6 hmod
  have hpos := delta3ModFourTwo_pos hm6
  omega

/-- MSB-first length-$m$ cyclic ternary digit representation of $\delta_3$ for
$m \equiv 2 \pmod 4$ ($m \ge 6$). -/
def delta3ModFourTwoWord (m : ℕ) : ZMod m → Fin 3 :=
  fun i ↦
    if i.val < 6 then
      if i.val = 0 ∨ i.val = 3 then 0 else if i.val = 2 ∨ i.val = 4 then 2 else 1
    else
      if i.val % 4 = 2 then 0 else if i.val % 4 = 0 then 2 else 1

/-- Definitional unfolding of `delta3ModFourTwoWord`. -/
lemma delta3ModFourTwoWord_def (m : ℕ) :
    delta3ModFourTwoWord m = fun i : ZMod m ↦
      if i.val < 6 then
        if i.val = 0 ∨ i.val = 3 then 0 else if i.val = 2 ∨ i.val = 4 then 2 else 1
      else
        if i.val % 4 = 2 then 0 else if i.val % 4 = 0 then 2 else 1 := by rfl

/-- Pointwise evaluation of `delta3ModFourTwoWord`. -/
@[simp] lemma delta3ModFourTwoWord_apply (m : ℕ) (i : ZMod m) :
    delta3ModFourTwoWord m i =
      if i.val < 6 then
        if i.val = 0 ∨ i.val = 3 then 0 else if i.val = 2 ∨ i.val = 4 then 2 else 1
      else
        if i.val % 4 = 2 then 0 else if i.val % 4 = 0 then 2 else 1 := by rfl

private lemma delta3ModFourTwoWord_nat {m : ℕ} {j : ℕ} (hj : j < m) :
    delta3ModFourTwoWord m (j : ZMod m) =
      if j < 6 then
        if j = 0 ∨ j = 3 then 0 else if j = 2 ∨ j = 4 then 2 else 1
      else
        if j % 4 = 2 then 0 else if j % 4 = 0 then 2 else 1 := by
  have _ : NeZero m := ⟨(by omega : 0 < m).ne'⟩
  rw [delta3ModFourTwoWord_apply, ZMod.val_natCast_of_lt hj]

private lemma evalWord_shift_six_eq {m : ℕ} (hm : 0 < m) {u : ZMod m → Fin 3}
    (h0 : u 0 = 0) (h1 : u 1 = 1) (h2 : u 2 = 2) (h3 : u 3 = 0) (h4 : u 4 = 2) (h5 : u 5 = 1) :
    729 * evalWord u = evalWord (shiftWord 6 u) + 142 * ternaryLen m := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have e0 := three_mul_evalWord hm u
  have e1 := three_mul_evalWord hm (shiftWord 1 u)
  have e2 := three_mul_evalWord hm (shiftWord 2 u)
  have e3 := three_mul_evalWord hm (shiftWord 3 u)
  have e4 := three_mul_evalWord hm (shiftWord 4 u)
  have e5 := three_mul_evalWord hm (shiftWord 5 u)
  simp only [shiftWord_apply, zero_add, shiftWord_add] at e0 e1 e2 e3 e4 e5
  rw [h0] at e0
  rw [show (1 : ZMod m) + 1 = 2 by ring, h1] at e1
  rw [show (1 : ZMod m) + 2 = 3 by ring, h2] at e2
  rw [show (1 : ZMod m) + 3 = 4 by ring, h3] at e3
  rw [show (1 : ZMod m) + 4 = 5 by ring, h4] at e4
  rw [show (1 : ZMod m) + 5 = 6 by ring, h5] at e5
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2 e3 e4 e5
  omega

private lemma evalWord_shift_four_eq {m : ℕ} (hm : 0 < m) {u : ZMod m → Fin 3}
    (h0 : u 0 = 0) (h1 : u 1 = 1) (h2 : u 2 = 2) (h3 : u 3 = 1) :
    81 * evalWord u = evalWord (shiftWord 4 u) + 16 * ternaryLen m := by
  have _ : NeZero m := ⟨hm.ne'⟩
  have e0 := three_mul_evalWord hm u
  have e1 := three_mul_evalWord hm (shiftWord 1 u)
  have e2 := three_mul_evalWord hm (shiftWord 2 u)
  have e3 := three_mul_evalWord hm (shiftWord 3 u)
  simp only [shiftWord_apply, zero_add, shiftWord_add] at e0 e1 e2 e3
  rw [h0] at e0
  rw [show (1 : ZMod m) + 1 = 2 by ring, h1] at e1
  rw [show (1 : ZMod m) + 2 = 3 by ring, h2] at e2
  rw [show (1 : ZMod m) + 3 = 4 by ring, h3] at e3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2 e3
  omega

/-- Evaluating `delta3ModFourTwoWord m` yields `delta3ModFourTwo m`. -/
theorem evalWord_delta3ModFourTwoWord {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    evalWord (delta3ModFourTwoWord m) = delta3ModFourTwo m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 6 + 4 * k := ⟨(m - 6) / 4, by omega⟩
  have hm : 0 < 6 + 4 * k := by omega
  have _ : NeZero (6 + 4 * k) := ⟨hm.ne'⟩
  set w := delta3ModFourTwoWord (6 + 4 * k)
  have hw_nat : ∀ {j : ℕ}, j < 6 + 4 * k → w (j : ZMod (6 + 4 * k)) =
      if j < 6 then
        if j = 0 ∨ j = 3 then 0 else if j = 2 ∨ j = 4 then 2 else 1
      else
        if j % 4 = 2 then 0 else if j % 4 = 0 then 2 else 1 :=
    delta3ModFourTwoWord_nat
  have hs6 : 729 * evalWord w = evalWord (shiftWord 6 w) + 142 * ternaryLen (6 + 4 * k) :=
    evalWord_shift_six_eq hm
      (by rw [← Nat.cast_zero, hw_nat (by omega)]; decide)
      (by rw [← Nat.cast_one, hw_nat (by omega)]; decide)
      (by rw [show (2 : ZMod (6 + 4 * k)) = ((2 : ℕ) : ZMod (6 + 4 * k)) by norm_num,
        hw_nat (by omega)]; decide)
      (by rw [show (3 : ZMod (6 + 4 * k)) = ((3 : ℕ) : ZMod (6 + 4 * k)) by norm_num,
        hw_nat (by omega)]; decide)
      (by rw [show (4 : ZMod (6 + 4 * k)) = ((4 : ℕ) : ZMod (6 + 4 * k)) by norm_num,
        hw_nat (by omega)]; decide)
      (by rw [show (5 : ZMod (6 + 4 * k)) = ((5 : ℕ) : ZMod (6 + 4 * k)) by norm_num,
        hw_nat (by omega)]; decide)
  have hiter : ∀ r ≤ k,
      5 * 3 ^ (4 * r) * evalWord (shiftWord 6 w) =
        5 * evalWord (shiftWord (6 + 4 * r : ZMod (6 + 4 * k)) w) +
          (3 ^ (4 * r) - 1) * ternaryLen (6 + 4 * k) := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : 81 * evalWord (shiftWord (6 + 4 * r : ZMod (6 + 4 * k)) w) =
          evalWord (shiftWord (6 + 4 * (r + 1) : ZMod (6 + 4 * k)) w) +
            16 * ternaryLen (6 + 4 * k) := by
        have h4 : shiftWord 4 (shiftWord (6 + 4 * r : ZMod (6 + 4 * k)) w) =
            shiftWord (6 + 4 * (r + 1) : ZMod (6 + 4 * k)) w := by
          rw [shiftWord_add]; congr 1; ring
        have hd : ∀ j : ℕ, j < 4 →
            shiftWord (6 + 4 * r : ZMod (6 + 4 * k)) w (j : ZMod (6 + 4 * k)) =
              if j = 0 then 0 else if j = 2 then 2 else 1 := fun j hj ↦ by
          rw [shiftWord_apply, show (j : ZMod (6 + 4 * k)) + (6 + 4 * r : ZMod (6 + 4 * k)) =
            ((6 + 4 * r + j : ℕ) : ZMod (6 + 4 * k)) by push_cast; ring,
            hw_nat (by omega)]
          have hge6 : ¬ (6 + 4 * r + j < 6) := by omega
          simp only [hge6, ↓reduceIte]
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · simp
          · simp [show (6 + 4 * r + 1) % 4 = 3 by omega]
          · simp [show (6 + 4 * r + 2) % 4 = 0 by omega]
          · simp [show (6 + 4 * r + 3) % 4 = 1 by omega]
        rw [← h4]
        exact evalWord_shift_four_eq hm
          (by simpa using hd 0 (by decide)) (by simpa using hd 1 (by decide))
          (by simpa using hd 2 (by decide)) (by simpa using hd 3 (by decide))
      have ih' := ih (by omega)
      have hpow1 : 1 ≤ 3 ^ (4 * r) := Nat.one_le_pow _ 3 (by decide)
      have hpow_s : 3 ^ (4 * (r + 1)) = 81 * 3 ^ (4 * r) := by
        rw [show 4 * (r + 1) = 4 * r + 4 by ring, pow_add]; ring
      rw [hpow_s]
      zify [hpow1, show 1 ≤ 81 * 3 ^ (4 * r) by omega] at ih' hstep ⊢
      linarith [ih', hstep]
  have hfin := hiter k le_rfl
  have hwrap : ((6 + 4 * k : ℕ) : ZMod (6 + 4 * k)) = 0 := ZMod.natCast_self (6 + 4 * k)
  have hw_back : shiftWord (6 + 4 * k : ZMod (6 + 4 * k)) w = w := by
    rw [show (6 + 4 * k : ZMod (6 + 4 * k)) = 0 by exact_mod_cast hwrap]
    ext i; simp [shiftWord_apply]
  rw [hw_back] at hfin
  have h5d := five_mul_delta3ModFourTwo hm6 hmod
  have hpow6 : 3 ^ (6 + 4 * k) = 729 * 3 ^ (4 * k) := by rw [pow_add]; ring
  have hlen := ternaryLen_add_one (6 + 4 * k)
  rw [show (6 + 4 * k) - 6 = 4 * k by omega] at h5d
  have hpow1 : 1 ≤ 3 ^ (4 * k) := Nat.one_le_pow (4 * k) 3 (by decide)
  have hprod : 5 * ternaryLen (6 + 4 * k) * evalWord w =
      5 * ternaryLen (6 + 4 * k) * delta3ModFourTwo (6 + 4 * k) := by
    zify [hpow1] at hfin hs6 h5d hlen ⊢
    nlinarith [hfin, hs6, h5d, hlen, hpow6]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (ternaryLen_pos hm)) hprod

/-- Every nontrivial cyclic shift of `delta3ModFourTwoWord m` evaluates strictly above
$\delta_3$. -/
theorem delta3ModFourTwo_lt_evalWord_shiftWord {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {k : ZMod m} (hk : k ≠ 0) :
    delta3ModFourTwo m < evalWord (shiftWord k (delta3ModFourTwoWord m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  rw [← evalWord_delta3ModFourTwoWord hm6 hmod]
  set w := delta3ModFourTwoWord m
  have hw_nat : ∀ {j : ℕ}, j < m → w (j : ZMod m) =
      if j < 6 then
        if j = 0 ∨ j = 3 then 0 else if j = 2 ∨ j = 4 then 2 else 1
      else
        if j % 4 = 2 then 0 else if j % 4 = 0 then 2 else 1 := delta3ModFourTwoWord_nat
  have hw0 : w 0 = 0 := by
    rw [← Nat.cast_zero, hw_nat hm]; decide
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun hz ↦ hk ((ZMod.val_eq_zero k).mp hz)
  have hklt : k.val < m := k.val_lt
  have hshift_nat : ∀ j : ℕ, shiftWord k w (j : ZMod m) = w ((k.val + j : ℕ) : ZMod m) :=
    fun j ↦ by simp [shiftWord_apply, Nat.cast_add, add_comm]
  have hlt0 : ∀ c : Fin 3, 0 < c.val → w (k.val : ZMod m) = c →
      evalWord w < evalWord (shiftWord k w) := fun c hc hwc ↦ by
    refine evalWord_lt_of_prefix w (shiftWord k w) hm (fun j hj ↦ (Nat.not_lt_zero j hj).elim) ?_
    rw [hshift_nat 0, Nat.cast_zero, hw0, add_zero, hwc]; exact hc
  by_cases hk6 : k.val < 6
  · rcases (by omega : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5) with
      h1 | h2 | h3 | h4 | h5
    · exact hlt0 1 (by decide) (by rw [h1, hw_nat (by omega)]; decide)
    · exact hlt0 2 (by decide) (by rw [h2, hw_nat (by omega)]; decide)
    · refine evalWord_lt_of_prefix w (shiftWord k w) (by omega : 1 < m) ?_ ?_
      · intro j hj; obtain rfl : j = 0 := by omega
        rw [hshift_nat 0, Nat.cast_zero, hw0, add_zero, h3, hw_nat (by omega)]; decide
      · rw [hshift_nat 1, hw_nat (by omega), h3, hw_nat (by omega)]; decide
    · exact hlt0 2 (by decide) (by rw [h4, hw_nat (by omega)]; decide)
    · exact hlt0 1 (by decide) (by rw [h5, hw_nat (by omega)]; decide)
  · by_cases hkmod : k.val % 4 = 2
    · refine evalWord_lt_of_prefix w (shiftWord k w) (by omega : 3 < m) ?_ ?_
      · intro j hj
        rw [hw_nat (by omega), hshift_nat j, hw_nat (by omega)]
        have hnot6 : ¬ (k.val + j < 6) := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [hnot6, hk6, Nat.add_mod, hkmod]
      · rw [hw_nat (by omega), hshift_nat 3, hw_nat (by omega)]
        have hnot6 : ¬ (k.val + 3 < 6) := by omega
        simp [hnot6, Nat.add_mod, hkmod]
    · have hne0 : w (k.val : ZMod m) ≠ 0 := by
        rw [hw_nat hklt]
        simp only [show ¬ (k.val < 6) by omega, ↓reduceIte, hkmod]
        split_ifs <;> decide
      match hval : w (k.val : ZMod m) with
      | 0 => exact absurd hval hne0
      | 1 => exact hlt0 1 (by decide) hval
      | 2 => exact hlt0 2 (by decide) hval

/-- Every complemented cyclic shift of `delta3ModFourTwoWord m` evaluates strictly above
$\delta_3$. -/
theorem delta3ModFourTwo_lt_evalWord_comp_shiftWord {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    (k : ZMod m) :
    delta3ModFourTwo m < evalWord (compWord (shiftWord k (delta3ModFourTwoWord m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  rw [← evalWord_delta3ModFourTwoWord hm6 hmod]
  set w := delta3ModFourTwoWord m
  set u := compWord (shiftWord k w)
  have hw_nat : ∀ {j : ℕ}, j < m → w (j : ZMod m) =
      if j < 6 then
        if j = 0 ∨ j = 3 then 0 else if j = 2 ∨ j = 4 then 2 else 1
      else
        if j % 4 = 2 then 0 else if j % 4 = 0 then 2 else 1 := delta3ModFourTwoWord_nat
  have hw0 : w 0 = 0 := by
    rw [← Nat.cast_zero, hw_nat hm]; decide
  have hklt : k.val < m := k.val_lt
  have hu_nat : ∀ j : ℕ, u (j : ZMod m) = compWord w ((k.val + j : ℕ) : ZMod m) := fun j ↦ by
    dsimp only [u]; rw [Fin.ext_iff, compWord_apply_val, compWord_apply_val, shiftWord_apply]
    congr 2; simp [Nat.cast_add, add_comm]
  have hlt0 : ∀ c : Fin 3, 0 < c.val → compWord w (k.val : ZMod m) = c →
      evalWord w < evalWord u := fun c hc hwc ↦ by
    refine evalWord_lt_of_prefix w u hm (fun j hj ↦ (Nat.not_lt_zero j hj).elim) ?_
    rw [hu_nat 0, Nat.cast_zero, hw0, add_zero, hwc]; exact hc
  by_cases hk6 : k.val < 6
  · rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5) with
      h0 | h1 | h2 | h3 | h4 | h5
    · exact hlt0 2 (by decide) (by rw [compWord_eq_two_iff, h0, hw_nat hm]; decide)
    · exact hlt0 1 (by decide) (by rw [compWord_eq_one_iff, h1, hw_nat (by omega)]; decide)
    · refine evalWord_lt_of_prefix w u (by omega : 1 < m) ?_ ?_
      · intro j hj; obtain rfl : j = 0 := by omega
        rw [hu_nat 0, Nat.cast_zero, hw0, add_zero, h2,
          compWord_apply_eq_zero (by rw [hw_nat (by omega)]; decide)]
      · rw [hu_nat 1, hw_nat (by omega), h2,
          compWord_apply_eq_two (by rw [hw_nat (by omega)]; decide)]; decide
    · exact hlt0 2 (by decide) (by rw [compWord_eq_two_iff, h3, hw_nat (by omega)]; decide)
    · have hw6 : w ((k.val + 2 : ℕ) : ZMod m) = 0 := by
        rw [h4]
        by_cases hm6eq : m = 6
        · subst hm6eq
          dsimp only [w]
          rw [show ((4 + 2 : ℕ) : ZMod 6) = ((0 : ℕ) : ZMod 6) by decide,
            delta3ModFourTwoWord_nat (m := 6) (by decide)]; decide
        · rw [hw_nat (by omega : 4 + 2 < m)]; decide
      have hw7 : w ((k.val + 3 : ℕ) : ZMod m) = 1 := by
        rw [h4]
        by_cases hm6eq : m = 6
        · subst hm6eq
          dsimp only [w]
          rw [show ((4 + 3 : ℕ) : ZMod 6) = ((1 : ℕ) : ZMod 6) by decide,
            delta3ModFourTwoWord_nat (m := 6) (by decide)]; decide
        · rw [hw_nat (by omega : 4 + 3 < m)]; decide
      refine evalWord_lt_of_prefix w u (by omega : 3 < m) ?_ ?_
      · intro j hj
        rw [hw_nat (by omega), hu_nat j]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, h4, compWord_apply_eq_zero (by rw [hw_nat (by omega)]; decide)]; rfl
        · rw [h4, compWord_apply_eq_one (by rw [hw_nat (by omega)]; decide)]; rfl
        · rw [compWord_apply_eq_two hw6]; rfl
      · rw [hw_nat (by omega), hu_nat 3, compWord_apply_eq_one hw7]; decide
    · exact hlt0 1 (by decide) (by rw [compWord_eq_one_iff, h5, hw_nat (by omega)]; decide)
  · by_cases hkmod : k.val % 4 = 0
    · have hw0' : w (k.val : ZMod m) = 2 := by
        rw [hw_nat hklt]; simp [show ¬ (k.val < 6) by omega, hkmod]
      have hw1' : w ((k.val + 1 : ℕ) : ZMod m) = 1 := by
        rw [hw_nat (by omega)]; simp [show ¬ (k.val + 1 < 6) by omega, Nat.add_mod, hkmod]
      have hw2' : w ((k.val + 2 : ℕ) : ZMod m) = 0 := by
        by_cases hlast : k.val + 2 = m
        · rw [show ((k.val + 2 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) by
            rw [hlast, Nat.cast_zero, ZMod.natCast_self], hw_nat hm]; decide
        · rw [hw_nat (by omega)]; simp [show ¬ (k.val + 2 < 6) by omega, Nat.add_mod, hkmod]
      have hw3' : w ((k.val + 3 : ℕ) : ZMod m) = 1 := by
        by_cases hlast : k.val + 2 = m
        · rw [show ((k.val + 3 : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) by
            rw [show k.val + 3 = m + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add],
            hw_nat (by omega)]; decide
        · rw [hw_nat (by omega)]; simp [show ¬ (k.val + 3 < 6) by omega, Nat.add_mod, hkmod]
      refine evalWord_lt_of_prefix w u (by omega : 3 < m) ?_ ?_
      · intro j hj
        rw [hw_nat (by omega), hu_nat j]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, compWord_apply_eq_zero hw0']; rfl
        · rw [compWord_apply_eq_one hw1']; rfl
        · rw [compWord_apply_eq_two hw2']; rfl
      · rw [hw_nat (by omega), hu_nat 3, compWord_apply_eq_one hw3']; decide
    · have hne0 : compWord w (k.val : ZMod m) ≠ 0 := by
        rw [ne_eq, compWord_eq_zero_iff]
        intro h2
        rw [hw_nat hklt] at h2
        simp only [show ¬ (k.val < 6) by omega, ↓reduceIte, hkmod] at h2
        split_ifs at h2 <;> exact absurd h2 (by decide)
      match hval : compWord w (k.val : ZMod m) with
      | 0 => exact absurd hval hne0
      | 1 => exact hlt0 1 (by decide) hval
      | 2 => exact hlt0 2 (by decide) hval

private lemma evalWord_zero_word {m : ℕ} (hm : 0 < m) :
    evalWord (fun _ : ZMod m ↦ (0 : Fin 3)) = 0 := by
  have h := three_mul_evalWord hm (fun _ : ZMod m ↦ (0 : Fin 3))
  have hs : shiftWord 1 (fun _ : ZMod m ↦ (0 : Fin 3)) = fun _ ↦ 0 := by
    ext i; simp [shiftWord_apply]
  rw [hs] at h; simp only [Fin.val_zero, zero_mul, add_zero] at h; omega

private lemma evalWord_lt_ternaryLen_of_ne_two {m : ℕ} (hm : 0 < m) {u : ZMod m → Fin 3}
    {i₀ : ZMod m} (hi₀ : u i₀ ≠ 2) : evalWord u < ternaryLen m := by
  have hne : compWord u ≠ fun _ ↦ (0 : Fin 3) := fun heq ↦ by
    have h0 := congrFun heq i₀
    rw [compWord_eq_zero_iff] at h0
    exact hi₀ h0
  have hpos : 0 < evalWord (compWord u) := by
    by_contra hz
    have h0 : evalWord (compWord u) = evalWord (fun _ : ZMod m ↦ (0 : Fin 3)) := by
      rw [evalWord_zero_word hm]; omega
    exact hne (evalWord_injective hm h0)
  have hsum := evalWord_add_compWord u
  omega

private lemma evalWord_shift_delta3ModFourTwoWord_lt {m : ℕ} (hm6 : 6 ≤ m) (k : ZMod m) :
    evalWord (shiftWord k (delta3ModFourTwoWord m)) < ternaryLen m :=
  evalWord_lt_ternaryLen_of_ne_two (by omega) (i₀ := 0 - k)
    (by simp [shiftWord_apply, delta3ModFourTwoWord])

private lemma evalWord_comp_shift_delta3ModFourTwoWord_lt {m : ℕ} (hm6 : 6 ≤ m) (k : ZMod m) :
    evalWord (compWord (shiftWord k (delta3ModFourTwoWord m))) < ternaryLen m :=
  evalWord_lt_ternaryLen_of_ne_two (by omega) (i₀ := 2 - k) (by
    rw [ne_eq, compWord_eq_two_iff, shiftWord_apply, sub_add_cancel]
    have _ : NeZero m := ⟨(by omega : 0 < m).ne'⟩
    rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num,
      delta3ModFourTwoWord_nat (by omega)]
    decide)

private lemma cyclotomicCoset_delta3ModFourTwo_eq_image {m : ℕ} (hm6 : 6 ≤ m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) =
      (Finset.range m).image (fun t ↦
        (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ t) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t % m, Finset.mem_range.mpr (Nat.mod_lt t hm), ?_⟩
    conv_rhs =>
      rw [← Nat.mod_add_div t m, pow_add, pow_mul, Nat.cast_ofNat,
        three_pow_eq_one_zmod_ternaryLen, one_pow, mul_one]
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $-\delta_3 \notin C_{\delta_3}$. -/
theorem neg_delta3ModFourTwo_notMem {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    -(delta3ModFourTwo m : ZMod (ternaryLen m)) ∉
      ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [cyclotomicCoset_delta3ModFourTwo_eq_image hm6, Finset.mem_image]
  rintro ⟨t, _, ht⟩
  have hcast :
      (delta3ModFourTwo m : ZMod (ternaryLen m)) =
        (evalWord (compWord (shiftWord (t : ZMod m) (delta3ModFourTwoWord m))) :
          ZMod (ternaryLen m)) := by
    rw [natCast_evalWord_compWord, natCast_evalWord_shiftWord hm,
      evalWord_delta3ModFourTwoWord hm6 hmod, ht, neg_neg]
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (delta3ModFourTwo_lt_ternaryLen hm6 hmod),
    ZMod.val_natCast_of_lt (evalWord_comp_shift_delta3ModFourTwoWord_lt hm6 _)] at hv
  exact (delta3ModFourTwo_lt_evalWord_comp_shiftWord hm6 hmod (t : ZMod m)).ne hv

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $C_{\delta_3}$ and $C_{-\delta_3}$ are disjoint. -/
theorem disjoint_cyclotomicCoset_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    Disjoint
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  exact (disjoint_cyclotomicCoset_neg_of_neg_notMem (coprime_three_ternaryLen hm)
    (neg_delta3ModFourTwo_notMem hm6 hmod)).symm

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $C_{\delta_3} \neq C_{-\delta_3}$. -/
theorem cyclotomicCoset_delta3ModFourTwo_ne_neg {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) ≠
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  exact (cyclotomicCoset_neg_ne_of_neg_notMem (coprime_three_ternaryLen hm)
    (neg_delta3ModFourTwo_notMem hm6 hmod)).symm

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $|C_{\delta_3}| = m$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))) = m := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [cyclotomicCoset_delta3ModFourTwo_eq_image hm6, Finset.card_image_of_injOn ?_,
    Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have h1 : (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ t₁ =
      (evalWord (shiftWord (t₁ : ZMod m) (delta3ModFourTwoWord m)) : ZMod (ternaryLen m)) := by
    rw [natCast_evalWord_shiftWord hm, evalWord_delta3ModFourTwoWord hm6 hmod]
  have h2 : (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ t₂ =
      (evalWord (shiftWord (t₂ : ZMod m) (delta3ModFourTwoWord m)) : ZMod (ternaryLen m)) := by
    rw [natCast_evalWord_shiftWord hm, evalWord_delta3ModFourTwoWord hm6 hmod]
  rw [h1, h2] at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (evalWord_shift_delta3ModFourTwoWord_lt hm6 _),
    ZMod.val_natCast_of_lt (evalWord_shift_delta3ModFourTwoWord_lt hm6 _)] at hv
  have hweq := evalWord_injective hm hv
  have hshift0 : shiftWord ((t₁ : ZMod m) - (t₂ : ZMod m)) (delta3ModFourTwoWord m) =
      delta3ModFourTwoWord m := by
    have hadd := congrArg (shiftWord (-(t₂ : ZMod m))) hweq
    rwa [shiftWord_add, shiftWord_add, neg_add_cancel, add_comm (-_) _, ← sub_eq_add_neg,
      show shiftWord 0 (delta3ModFourTwoWord m) = delta3ModFourTwoWord m by
        ext i; simp [shiftWord_apply]] at hadd
  have hk0 : (t₁ : ZMod m) - (t₂ : ZMod m) = 0 := by
    by_contra hne
    have hlt := delta3ModFourTwo_lt_evalWord_shiftWord hm6 hmod hne
    rw [hshift0, evalWord_delta3ModFourTwoWord hm6 hmod] at hlt
    exact lt_irrefl _ hlt
  have hv' := congrArg ZMod.val (sub_eq_zero.mp hk0)
  rwa [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at hv'

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $|C_{-\delta_3}| = m$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_neg_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3
      (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) = m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [ZMod.card_cyclotomicCoset_neg, card_cyclotomicCoset_delta3ModFourTwo hm6 hmod]

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$, $\mathrm{absCosetLeader}(n, 3, \delta_3) = \delta_3$.
-/
@[simp, grind =]
theorem absCosetLeader_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    absCosetLeader (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) =
      delta3ModFourTwo m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  refine le_antisymm ?_ ?_
  · exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans
      (le_of_eq (ZMod.val_natCast_of_lt (delta3ModFourTwo_lt_ternaryLen hm6 hmod)))
  · rw [le_absCosetLeader_iff]
    intro x hx
    rw [cyclotomicCoset_delta3ModFourTwo_eq_image hm6, Finset.mem_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have hcast :
        (delta3ModFourTwo m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ t =
          (evalWord (shiftWord (t : ZMod m) (delta3ModFourTwoWord m)) : ZMod (ternaryLen m)) := by
      rw [natCast_evalWord_shiftWord hm, evalWord_delta3ModFourTwoWord hm6 hmod]
    rw [hcast, ZMod.val_natCast_of_lt (evalWord_shift_delta3ModFourTwoWord_lt hm6 _)]
    have hle1 : delta3ModFourTwo m ≤
        evalWord (shiftWord (t : ZMod m) (delta3ModFourTwoWord m)) := by
      by_cases ht0 : (t : ZMod m) = 0
      · rw [ht0, show shiftWord 0 (delta3ModFourTwoWord m) = delta3ModFourTwoWord m by
          ext i; simp [shiftWord_apply], evalWord_delta3ModFourTwoWord hm6 hmod]
      · exact (delta3ModFourTwo_lt_evalWord_shiftWord hm6 hmod ht0).le
    have hsum := evalWord_add_compWord (shiftWord (t : ZMod m) (delta3ModFourTwoWord m))
    have hle2 := (delta3ModFourTwo_lt_evalWord_comp_shiftWord hm6 hmod (t : ZMod m)).le
    exact ⟨hle1, by omega⟩

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$,
$\mathrm{absCosetLeader}(n, 3, -\delta_3) = \delta_3$. -/
@[simp, grind =]
theorem absCosetLeader_neg_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    absCosetLeader (ternaryLen m) 3 (-(delta3ModFourTwo m : ZMod (ternaryLen m))) =
      delta3ModFourTwo m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [absCosetLeader_neg, absCosetLeader_delta3ModFourTwo hm6 hmod]

private lemma nextStep_eq_of {m : ℕ} [NeZero m] {P : ZMod m → Prop} [DecidablePred P]
    {i : ZMod m} (hi : P i) {k : ℕ} (hk0 : 0 < k) (hpk : P (i + (k : ZMod m)))
    (hnot : ∀ r : ℕ, 0 < r → r < k → ¬ P (i + (r : ZMod m))) :
    nextStep P i hi = k := by
  apply le_antisymm
  · by_contra! hlt; exact not_of_lt_nextStep P hi hk0 hlt hpk
  · by_contra! hlt; exact hnot (nextStep P i hi) (nextStep_pos P hi) hlt (nextStep_spec P hi)

private lemma prefix_of_ge_delta3ModFourTwo {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {u : ZMod m → Fin 3} (hu : ForbiddenWordProps u) (hge : AbsLeaderGe u (delta3ModFourTwo m))
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    u 2 = 2 ∧ (u 3 = 1 ∨ (u 3 = 0 ∧ u 4 = 2 ∧ u 5 = 1)) := by
  have hu2 : u 2 = 2 := by
    rcases hu.one_neighbors hu1 with ⟨_, h2⟩ | ⟨h2, _⟩
    · simpa [show (1 : ZMod m) + 1 = 2 by ring] using h2
    · exfalso; rw [sub_self, hu0] at h2; exact absurd h2 (by decide)
  refine ⟨hu2, ?_⟩
  by_cases hu3_1 : u 3 = 1
  · exact Or.inl hu3_1
  · right
    have hu3_ne2 : u 3 ≠ 2 := fun h3 ↦
      hu.no_two_two 2 ⟨hu2, by simpa [show (2 : ZMod m) + 1 = 3 by ring] using h3⟩
    have hu3 : u 3 = 0 := by
      match h3 : u 3 with | 0 => rfl | 1 => exact (hu3_1 h3).elim | 2 => exact (hu3_ne2 h3).elim
    have hu4_ne0 : u 4 ≠ 0 := fun h4 ↦
      hu.no_zero_zero 3 ⟨hu3, by simpa [show (3 : ZMod m) + 1 = 4 by ring] using h4⟩
    have hu4_ne1 : u 4 ≠ 1 := fun h4 ↦ by
      have hlt : evalWord u < evalWord (delta3ModFourTwoWord m) := by
        refine evalWord_lt_of_prefix u (delta3ModFourTwoWord m) (by omega : 4 < m) ?_ ?_
        · intro j hj; rw [delta3ModFourTwoWord_nat (by omega)]
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
            [simpa using hu0; simpa using hu1; simpa using hu2; simpa using hu3]
        · rw [delta3ModFourTwoWord_nat (by omega)]; change u 4 < (2 : Fin 3); rw [h4]; decide
      rw [evalWord_delta3ModFourTwoWord hm6 hmod] at hlt
      have h0 : delta3ModFourTwo m ≤ evalWord u := by
        have := hge.1 0
        rwa [show shiftWord 0 u = u by ext i; simp [shiftWord_apply]] at this
      omega
    have hu4 : u 4 = 2 := by
      match h4 : u 4 with | 0 => exact (hu4_ne0 h4).elim | 1 => exact (hu4_ne1 h4).elim | 2 => rfl
    have hu5_ne2 : u 5 ≠ 2 := fun h5 ↦
      hu.no_two_two 4 ⟨hu4, by simpa [show (4 : ZMod m) + 1 = 5 by ring] using h5⟩
    have hu5_ne0 : u 5 ≠ 0 := fun h5 ↦ by
      have hlt : evalWord u < evalWord (delta3ModFourTwoWord m) := by
        refine evalWord_lt_of_prefix u (delta3ModFourTwoWord m) (by omega : 5 < m) ?_ ?_
        · intro j hj; rw [delta3ModFourTwoWord_nat (by omega)]
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
            rfl | rfl | rfl | rfl | rfl <;>
            [simpa using hu0; simpa using hu1; simpa using hu2; simpa using hu3; simpa using hu4]
        · rw [delta3ModFourTwoWord_nat (by omega)]; change u 5 < (1 : Fin 3); rw [h5]; decide
      rw [evalWord_delta3ModFourTwoWord hm6 hmod] at hlt
      have h0 : delta3ModFourTwo m ≤ evalWord u := by
        have := hge.1 0
        rwa [show shiftWord 0 u = u by ext i; simp [shiftWord_apply]] at this
      omega
    have hu5 : u 5 = 1 := by
      match h5 : u 5 with | 0 => exact (hu5_ne0 h5).elim | 1 => rfl | 2 => exact (hu5_ne2 h5).elim
    exact ⟨hu3, hu4, hu5⟩

private lemma step_two_or_four {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {w : ZMod m → Fin 3} (hw : ForbiddenWordProps w) (hge : AbsLeaderGe w (delta3ModFourTwo m))
    {x : ZMod m} (hx : w x = 1) :
    let P : ZMod m → Prop := fun j ↦ w j = 1
    (nextStep P x hx = 2 ∨ nextStep P x hx = 4) ∧
      w (x + (nextStep P x hx : ZMod m) - 1) ≠ w (x - 1) := by
  dsimp only
  let P : ZMod m → Prop := fun j ↦ w j = 1
  let u : ZMod m → Fin 3 :=
    if w (x - 1) = 0 then shiftWord (x - 1) w else compWord (shiftWord (x - 1) w)
  have hu : ForbiddenWordProps u := by
    dsimp [u]; split_ifs <;> [exact hw.shift _; exact (hw.shift _).compWord]
  have hgeu : AbsLeaderGe u (delta3ModFourTwo m) := by
    dsimp [u]; split_ifs <;> [exact hge.shift _; exact (hge.shift _).comp]
  have hw02 : w (x - 1) = 0 ∨ w (x - 1) = 2 := by
    rcases hw.one_neighbors hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hu0 : u 0 = 0 := by
    dsimp [u]; split_ifs with h
    · simpa [shiftWord_apply] using h
    · exact compWord_apply_eq_zero (by
        rcases hw02 with h0 | h2
        · exact (h h0).elim
        · simpa [shiftWord_apply] using h2)
  have hu1 : u 1 = 1 := by
    dsimp [u]; split_ifs
    · simpa [shiftWord_apply, sub_add_cancel] using hx
    · exact compWord_apply_eq_one (by simpa [shiftWord_apply, sub_add_cancel] using hx)
  have hiff : ∀ r : ℕ, u ((r + 1 : ℕ) : ZMod m) = 1 ↔ P (x + (r : ZMod m)) := fun r ↦ by
    have hidx : ((r + 1 : ℕ) : ZMod m) + (x - 1) = x + (r : ZMod m) := by push_cast; ring
    dsimp [u, P]; split_ifs
    · simp only [shiftWord_apply]; rw [hidx]
    · simp only [compWord_eq_one_iff, shiftWord_apply]; rw [hidx]
  have hneq_step : ∀ k : ℕ, u (k : ZMod m) ≠ u 0 →
      w (x + (k : ZMod m) - 1) ≠ w (x - 1) := fun k hneq heq ↦ by
    apply hneq
    have hidx : (k : ZMod m) + (x - 1) = x + (k : ZMod m) - 1 := by ring
    dsimp [u]; split_ifs
    · simp only [shiftWord_apply, zero_add]; rw [hidx, heq]
    · rw [Fin.ext_iff, compWord_apply_val, compWord_apply_val, shiftWord_apply, shiftWord_apply,
        zero_add, hidx, heq]
  rcases prefix_of_ge_delta3ModFourTwo hm6 hmod hu hgeu hu0 hu1 with ⟨hu2, hu3 | ⟨hu3, hu4, hu5⟩⟩
  · have hns : nextStep P x hx = 2 := by
      refine nextStep_eq_of hx (by decide) ((hiff 2).mp (by simpa using hu3)) fun r _ hr ↦ ?_
      obtain rfl : r = 1 := by omega
      intro hp; have h1 := (hiff 1).mpr hp
      rw [show ((2 : ℕ) : ZMod m) = 2 by norm_num, hu2] at h1; exact absurd h1 (by decide)
    have hneq := hneq_step 2 (by rw [show ((2 : ℕ) : ZMod m) = 2 by norm_num, hu2, hu0]; decide)
    rw [← hns] at hneq
    exact ⟨Or.inl hns, hneq⟩
  · have hns : nextStep P x hx = 4 := by
      refine nextStep_eq_of hx (by decide) ((hiff 4).mp (by simpa using hu5)) fun r _ hr ↦ ?_
      intro hp; have h1 := (hiff r).mpr hp
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
      · rw [show ((2 : ℕ) : ZMod m) = 2 by norm_num, hu2] at h1; exact absurd h1 (by decide)
      · rw [show ((3 : ℕ) : ZMod m) = 3 by norm_num, hu3] at h1; exact absurd h1 (by decide)
      · rw [show ((4 : ℕ) : ZMod m) = 4 by norm_num, hu4] at h1; exact absurd h1 (by decide)
    have hneq := hneq_step 4 (by rw [show ((4 : ℕ) : ZMod m) = 4 by norm_num, hu4, hu0]; decide)
    rw [← hns] at hneq
    exact ⟨Or.inr hns, hneq⟩

private noncomputable def stepOcc {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (x : {i : ZMod m // P i}) : {i : ZMod m // P i} :=
  ⟨x.1 + (nextStep P x.1 x.2 : ZMod m), nextStep_spec P x.2⟩

private lemma stepOcc_injective {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P] :
    Function.Injective (stepOcc P) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
  have heq' : a + (nextStep P a ha : ZMod m) = b + (nextStep P b hb : ZMod m) :=
    congrArg Subtype.val heq
  rcases lt_trichotomy (nextStep P a ha) (nextStep P b hb) with hlt | heqt | hgt
  · have hadd : b + ((nextStep P b hb - nextStep P a ha : ℕ) : ZMod m) = a := by
      rw [Nat.cast_sub (le_of_lt hlt)]; linear_combination heq'.symm
    have hpos := nextStep_pos P ha
    exact False.elim (not_of_lt_nextStep P hb (r := nextStep P b hb - nextStep P a ha)
      (by omega) (by omega) (by rwa [hadd]))
  · have hcast : (nextStep P a ha : ZMod m) = (nextStep P b hb : ZMod m) := by rw [heqt]
    exact Subtype.ext (by linear_combination heq' - hcast)
  · have hadd : a + ((nextStep P a ha - nextStep P b hb : ℕ) : ZMod m) = b := by
      rw [Nat.cast_sub (le_of_lt hgt)]; linear_combination heq'
    have hpos := nextStep_pos P hb
    exact False.elim (not_of_lt_nextStep P ha (r := nextStep P a ha - nextStep P b hb)
      (by omega) (by omega) (by rwa [hadd]))

private lemma stepOcc_orbit_sum_eq {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (x₀ : {i : ZMod m // P i}) :
    ∃ n : ℕ, 0 < n ∧ (stepOcc P)^[n] x₀ = x₀ ∧
      (∀ a b, a < b → b < n → (stepOcc P)^[a] x₀ ≠ (stepOcc P)^[b] x₀) ∧
      (∀ y : {i : ZMod m // P i}, ∃ j < n, (stepOcc P)^[j] x₀ = y) ∧
      ∑ j ∈ Finset.range n, nextStep P ((stepOcc P)^[j] x₀).1 ((stepOcc P)^[j] x₀).2 = m := by
  let Occ := {i : ZMod m // P i}
  have hex_ret : ∃ k : ℕ, 0 < k ∧ (stepOcc P)^[k] x₀ = x₀ := by
    have hnot : ¬ Function.Injective
        (fun j : Fin (Fintype.card Occ + 1) ↦ (stepOcc P)^[j.val] x₀) :=
      fun hinj ↦ by
        have hle := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin] at hle; change Fintype.card Occ + 1 ≤ Fintype.card Occ at hle; omega
    rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨a, b, heq, hne⟩
    wlog hab : a.val < b.val
    · exact this P x₀ b a heq.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
    refine ⟨b.val - a.val, by omega, ?_⟩
    have hcomp : (stepOcc P)^[a.val] ((stepOcc P)^[b.val - a.val] x₀) = (stepOcc P)^[a.val] x₀ := by
      rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
      exact heq.symm
    exact (stepOcc_injective P).iterate a.val hcomp
  let n := Nat.find hex_ret
  have hn_pos : 0 < n := (Nat.find_spec hex_ret).1
  have hn_eq : (stepOcc P)^[n] x₀ = x₀ := (Nat.find_spec hex_ret).2
  let pos : ℕ → ℕ := fun k ↦
    ∑ j ∈ Finset.range k, nextStep P ((stepOcc P)^[j] x₀).1 ((stepOcc P)^[j] x₀).2
  have hpos_val : ∀ k : ℕ, ((stepOcc P)^[k] x₀).1 = x₀.1 + (pos k : ZMod m) := fun k ↦ by
    induction k with
    | zero => simp [pos]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hsucc : pos (k + 1) = pos k +
          nextStep P ((stepOcc P)^[k] x₀).1 ((stepOcc P)^[k] x₀).2 := Finset.sum_range_succ _ k
      rw [hsucc, Nat.cast_add, ← add_assoc, ← ih]; rfl
  have hpos_strict : ∀ a b, a < b → pos a < pos b := fun a b hab ↦ by
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep_pos := nextStep_pos P ((stepOcc P)^[b] x₀).2
      dsimp [pos] at ih ⊢; rw [Finset.sum_range_succ]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · omega
      · have := ih hlt; omega
  have hpos_n_ge : m ≤ pos n := by
    have h0 : (pos n : ZMod m) = 0 := by
      have h1 := congrArg Subtype.val hn_eq; rw [hpos_val] at h1; linear_combination h1
    exact Nat.le_of_dvd (hpos_strict 0 n hn_pos) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hpos_n : pos n = m := by
    by_contra hne
    have hlt_m : m < pos n := by omega
    let j := Nat.find (⟨n, hpos_n_ge⟩ : ∃ k : ℕ, m ≤ pos k)
    have hj_ge : m ≤ pos j := Nat.find_spec (⟨n, hpos_n_ge⟩ : ∃ k : ℕ, m ≤ pos k)
    have hj_le : j ≤ n := Nat.find_min' _ hpos_n_ge
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz] at hj_ge; simp only [pos, Finset.range_zero, Finset.sum_empty] at hj_ge
      have := NeZero.pos m; omega
    have hj1_lt : pos (j - 1) < m := by
      by_contra! hge; exact Nat.find_min (⟨n, hpos_n_ge⟩ : ∃ k : ℕ, m ≤ pos k) (by omega) hge
    have hj_step : pos j = pos (j - 1) + nextStep P ((stepOcc P)^[j - 1] x₀).1
        ((stepOcc P)^[j - 1] x₀).2 := by
      dsimp [pos]; conv_lhs => rw [show j = (j - 1) + 1 by omega, Finset.sum_range_succ]
    have hp_at : P (((stepOcc P)^[j - 1] x₀).1 + ((m - pos (j - 1) : ℕ) : ZMod m)) := by
      rw [hpos_val, add_assoc, ← Nat.cast_add, show pos (j - 1) + (m - pos (j - 1)) = m by omega,
        ZMod.natCast_self, add_zero]; exact x₀.2
    have hnot_lt : ¬ (m - pos (j - 1) < nextStep P ((stepOcc P)^[j - 1] x₀).1
        ((stepOcc P)^[j - 1] x₀).2) :=
      fun hlt ↦ not_of_lt_nextStep P ((stepOcc P)^[j - 1] x₀).2 (by omega) hlt hp_at
    have hpos_j_eq : pos j = m := by omega
    have hj_ret : (stepOcc P)^[j] x₀ = x₀ := by
      apply Subtype.ext; rw [hpos_val, hpos_j_eq, ZMod.natCast_self, add_zero]
    rw [le_antisymm hj_le (Nat.find_min' _ ⟨hj_pos, hj_ret⟩)] at hpos_j_eq
    exact hne hpos_j_eq
  have hinj_orb : ∀ a b, a < b → b < n → (stepOcc P)^[a] x₀ ≠ (stepOcc P)^[b] x₀ :=
    fun a b hab hbn heq ↦ by
      have hcomp : (stepOcc P)^[a] ((stepOcc P)^[b - a] x₀) = (stepOcc P)^[a] x₀ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact heq.symm
      exact Nat.find_min hex_ret (by omega : b - a < n)
        ⟨by omega, (stepOcc_injective P).iterate a hcomp⟩
  have hsurj : ∀ y : Occ, ∃ j < n, (stepOcc P)^[j] x₀ = y := by
    let S := (Finset.range n).image (fun j ↦ (stepOcc P)^[j] x₀)
    have hS_sum : ∑ y ∈ S, nextStep P y.1 y.2 = m := by
      rw [Finset.sum_image]
      · exact hpos_n
      · intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact (hinj_orb a b hlt hb heq).elim
        · rfl
        · exact (hinj_orb b a hgt ha heq.symm).elim
    have htot := sum_nextStep_eq P ⟨x₀.1, x₀.2⟩
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
      (f := fun y : Occ ↦ nextStep P y.1 y.2) (Finset.subset_univ S)
    have hdiff : ∑ y ∈ Finset.univ \ S, nextStep P y.1 y.2 = 0 := by omega
    intro y; by_contra hnot
    have hy_not : y ∉ S := by simp only [S, Finset.mem_image, Finset.mem_range]; exact hnot
    have hle := Finset.single_le_sum (f := fun z : Occ ↦ nextStep P z.1 z.2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not⟩)
    have hpos_y := nextStep_pos P y.2
    have hle0 : nextStep P y.1 y.2 ≤ 0 := hdiff ▸ hle; omega
  exact ⟨n, hn_pos, hn_eq, hinj_orb, hsurj, hpos_n⟩

private lemma sum_range_four_two {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k) (h0 : f 0 = 4)
    (hmid : ∀ j, 0 < j → j < k → f j = 2) :
    ∑ j ∈ Finset.range k, f j = 4 + 2 * (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Finset.sum_range_succ']
  have hsum : ∑ j ∈ Finset.range r, f (j + 1) = ∑ _j ∈ Finset.range r, 2 :=
    Finset.sum_congr rfl fun j hj ↦
      hmid (j + 1) (Nat.succ_pos j) (by rw [Finset.mem_range] at hj; omega)
  rw [h0, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

private lemma word_chain_of_two_steps {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {w u : ZMod m → Fin 3} (hw : ForbiddenWordProps w) (hge : AbsLeaderGe w (delta3ModFourTwo m))
    {x : ZMod m} (hx : w x = 1) (hfour : nextStep (fun j ↦ w j = 1) x hx = 4)
    (hu_eq : u = if w (x - 1) = 0 then shiftWord (x - 1) w else compWord (shiftWord (x - 1) w)) :
    u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 2 ∧ u 3 = 0 ∧ u 4 = 2 ∧ u 5 = 1 ∧
      ∀ k : ℕ, (∀ j, 0 < j → j < k →
        nextStep (fun j ↦ w j = 1)
          ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).1
          ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).2 = 2) →
        ∀ a : ℕ, a ≤ k - 1 → 0 < k →
          ((stepOcc (fun j ↦ w j = 1))^[a + 1] ⟨x, hx⟩).1 = x + ((4 + 2 * a : ℕ) : ZMod m) ∧
          u ((4 + 2 * a : ℕ) : ZMod m) = (if a % 2 = 0 then 2 else 0) ∧
          u ((5 + 2 * a : ℕ) : ZMod m) = 1 := by
  subst hu_eq
  let P : ZMod m → Prop := fun j ↦ w j = 1
  let u : ZMod m → Fin 3 :=
    if w (x - 1) = 0 then shiftWord (x - 1) w else compWord (shiftWord (x - 1) w)
  change u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 2 ∧ u 3 = 0 ∧ u 4 = 2 ∧ u 5 = 1 ∧ _
  have hu : ForbiddenWordProps u := by
    dsimp [u]; split_ifs <;> [exact hw.shift _; exact (hw.shift _).compWord]
  have hgeu : AbsLeaderGe u (delta3ModFourTwo m) := by
    dsimp [u]; split_ifs <;> [exact hge.shift _; exact (hge.shift _).comp]
  have hw02 : w (x - 1) = 0 ∨ w (x - 1) = 2 := by
    rcases hw.one_neighbors hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hu0 : u 0 = 0 := by
    dsimp [u]; split_ifs with h
    · simpa [shiftWord_apply] using h
    · exact compWord_apply_eq_zero (by
        rcases hw02 with h0 | h2
        · exact (h h0).elim
        · simpa [shiftWord_apply] using h2)
  have hu1 : u 1 = 1 := by
    dsimp [u]; split_ifs
    · simpa [shiftWord_apply, sub_add_cancel] using hx
    · exact compWord_apply_eq_one (by simpa [shiftWord_apply, sub_add_cancel] using hx)
  have hiff : ∀ r : ℕ, u ((r + 1 : ℕ) : ZMod m) = 1 ↔ P (x + (r : ZMod m)) := fun r ↦ by
    have hidx : ((r + 1 : ℕ) : ZMod m) + (x - 1) = x + (r : ZMod m) := by push_cast; ring
    dsimp [u, P]; split_ifs
    · simp only [shiftWord_apply]; rw [hidx]
    · simp only [compWord_eq_one_iff, shiftWord_apply]; rw [hidx]
  rcases prefix_of_ge_delta3ModFourTwo hm6 hmod hu hgeu hu0 hu1 with ⟨hu2, hu3_1 | ⟨hu3, hu4, hu5⟩⟩
  · exfalso
    have hp2 : P (x + (2 : ℕ)) := (hiff 2).mp (by simpa using hu3_1)
    exact not_of_lt_nextStep P hx (r := 2) (by decide) (by rw [hfour]; decide) hp2
  refine ⟨hu0, hu1, hu2, hu3, hu4, hu5, ?_⟩
  intro k hmid a ha hk0
  induction a with
  | zero =>
    have hpos : ((stepOcc P)^[1] ⟨x, hx⟩).1 = x + ((4 : ℕ) : ZMod m) := by
      change (stepOcc P ⟨x, hx⟩).1 = _; dsimp [stepOcc]; rw [hfour, Nat.cast_ofNat]
    exact ⟨hpos, by simpa [show ((4 : ℕ) : ZMod m) = 4 by norm_num] using hu4,
      by simpa [show ((5 : ℕ) : ZMod m) = 5 by norm_num] using hu5⟩
  | succ a ih =>
    rcases ih (by omega) with ⟨ih_pos, ih0, ih1⟩
    have hst := hmid (a + 1) (Nat.succ_pos a) (by omega)
    have hpos : ((stepOcc P)^[a + 2] ⟨x, hx⟩).1 = x + ((4 + 2 * (a + 1) : ℕ) : ZMod m) := by
      rw [show a + 2 = (a + 1) + 1 from rfl, Function.iterate_succ_apply']
      change ((stepOcc P)^[a + 1] ⟨x, hx⟩).1 + _ = _; rw [hst, ih_pos]; push_cast; ring
    have h1 : u ((5 + 2 * (a + 1) : ℕ) : ZMod m) = 1 := by
      have hp : P (x + ((4 + 2 * (a + 1) : ℕ) : ZMod m)) := by
        rw [← hpos]; exact ((stepOcc P)^[a + 2] ⟨x, hx⟩).2
      rw [show 5 + 2 * (a + 1) = 4 + 2 * (a + 1) + 1 by omega]
      exact (hiff (4 + 2 * (a + 1))).mpr hp
    have hneigh := hu.one_neighbors (i := ((5 + 2 * a : ℕ) : ZMod m)) ih1
    rw [show ((5 + 2 * a : ℕ) : ZMod m) - 1 = ((4 + 2 * a : ℕ) : ZMod m) by push_cast; ring,
      show ((5 + 2 * a : ℕ) : ZMod m) + 1 = ((4 + 2 * (a + 1) : ℕ) : ZMod m) by push_cast; ring]
      at hneigh
    have h0 : u ((4 + 2 * (a + 1) : ℕ) : ZMod m) = if (a + 1) % 2 = 0 then 2 else 0 := by
      by_cases hae : a % 2 = 0
      · have ha1 : (a + 1) % 2 ≠ 0 := by omega
        simp only [hae, ↓reduceIte] at ih0; simp only [ha1, ↓reduceIte]
        rcases hneigh with ⟨h0', _⟩ | ⟨_, h0'⟩
        · exact absurd (ih0.symm.trans h0') (by decide)
        · exact h0'
      · have ha1 : (a + 1) % 2 = 0 := by omega
        simp only [hae, ↓reduceIte] at ih0; simp only [ha1, ↓reduceIte]
        rcases hneigh with ⟨_, h2'⟩ | ⟨h2', _⟩
        · exact h2'
        · exact absurd (ih0.symm.trans h2') (by decide)
    exact ⟨hpos, h0, h1⟩

private lemma prefix_eq_delta3ModFourTwoWord {m : ℕ} {u : ZMod m → Fin 3}
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) (hu2 : u 2 = 2)
    (hu3 : u 3 = 0) (hu4 : u 4 = 2) (hu5 : u 5 = 1)
    {s : ℕ} (hs : 6 + 2 * s ≤ m)
    (hchain : ∀ a ≤ s,
      u ((4 + 2 * a : ℕ) : ZMod m) = (if a % 2 = 0 then 2 else 0) ∧
      u ((5 + 2 * a : ℕ) : ZMod m) = 1) :
    ∀ j : ℕ, j < 6 + 2 * s → u (j : ZMod m) = delta3ModFourTwoWord m (j : ZMod m) := by
  intro j hj
  rw [delta3ModFourTwoWord_nat (by omega)]
  by_cases hj6 : j < 6
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      [simpa using hu0; simpa using hu1; simpa using hu2;
        simpa using hu3; simpa using hu4; simpa using hu5]
  · simp only [hj6, ↓reduceIte]
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have heq := (hchain (q - 2) (by omega)).1
      rw [show 4 + 2 * (q - 2) = j by omega] at heq; rw [heq]
      by_cases hqe : (q - 2) % 2 = 0
      · simp [hqe, show j % 4 = 0 by omega]
      · simp [hqe, show j % 4 = 2 by omega]
    · have heq := (hchain (q - 2) (by omega)).2
      rw [show 5 + 2 * (q - 2) = j by omega] at heq; rw [heq]
      simp [show j % 4 ≠ 2 by omega, show j % 4 ≠ 0 by omega]

private lemma same_left_four_step_contradiction {m : ℕ} [NeZero m] (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {w : ZMod m → Fin 3} (hw : ForbiddenWordProps w) (hge : AbsLeaderGe w (delta3ModFourTwo m))
    {x : ZMod m} (hx : w x = 1) (hstep_zero : nextStep (fun j ↦ w j = 1) x hx = 4)
    (r₀ : ℕ) (hr₀ : 0 < r₀)
    (hstep_mid : ∀ j, 0 < j → j < r₀ →
      nextStep (fun j ↦ w j = 1)
        ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).1
        ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).2 = 2)
    (hstep_end : nextStep (fun j ↦ w j = 1)
      ((stepOcc (fun j ↦ w j = 1))^[r₀] ⟨x, hx⟩).1
      ((stepOcc (fun j ↦ w j = 1))^[r₀] ⟨x, hx⟩).2 = 4)
    (hxy_eq : w (((stepOcc (fun j ↦ w j = 1))^[r₀] ⟨x, hx⟩).1 - 1) = w (x - 1))
    (hsum : (∑ j ∈ Finset.range r₀,
      nextStep (fun j ↦ w j = 1)
        ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).1
        ((stepOcc (fun j ↦ w j = 1))^[j] ⟨x, hx⟩).2) + 8 ≤ m) :
    False := by
  let P : ZMod m → Prop := fun j ↦ w j = 1
  let u : ZMod m → Fin 3 :=
    if w (x - 1) = 0 then shiftWord (x - 1) w else compWord (shiftWord (x - 1) w)
  have hu : ForbiddenWordProps u := by
    dsimp [u]; split_ifs <;> [exact hw.shift _; exact (hw.shift _).compWord]
  have hgeu : AbsLeaderGe u (delta3ModFourTwo m) := by
    dsimp [u]; split_ifs <;> [exact hge.shift _; exact (hge.shift _).comp]
  rcases word_chain_of_two_steps hm6 hmod hw hge hx hstep_zero rfl with
    ⟨hu0, hu1, hu2, hu3, hu4, hu5, hchain_fn⟩
  have hchain : ∀ a ≤ r₀ - 1,
      ((stepOcc P)^[a + 1] ⟨x, hx⟩).1 = x + ((4 + 2 * a : ℕ) : ZMod m) ∧
      u ((4 + 2 * a : ℕ) : ZMod m) = (if a % 2 = 0 then 2 else 0) ∧
      u ((5 + 2 * a : ℕ) : ZMod m) = 1 :=
    fun a ha ↦ hchain_fn r₀ hstep_mid a ha hr₀
  have hdist_eq := sum_range_four_two hr₀ hstep_zero hstep_mid
  rw [hdist_eq] at hsum
  have hr_last := hchain (r₀ - 1) le_rfl
  have hy_pos : ((stepOcc P)^[r₀] ⟨x, hx⟩).1 = x + ((4 + 2 * (r₀ - 1) : ℕ) : ZMod m) := by
    rw [show r₀ = (r₀ - 1) + 1 by omega]; exact hr_last.1
  have huy : u ((4 + 2 * (r₀ - 1) : ℕ) : ZMod m) = 0 := by
    have hidx : ((4 + 2 * (r₀ - 1) : ℕ) : ZMod m) + (x - 1) =
        ((stepOcc P)^[r₀] ⟨x, hx⟩).1 - 1 := by rw [hy_pos]; push_cast; ring
    have hw02 : w (x - 1) = 0 ∨ w (x - 1) = 2 := by
      rcases hw.one_neighbors hx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    dsimp [u]; split_ifs with h
    · rw [shiftWord_apply, hidx, hxy_eq, h]
    · exact compWord_apply_eq_zero (by
        rcases hw02 with h0 | h2
        · exact (h h0).elim
        · rw [shiftWord_apply, hidx, hxy_eq, h2])
  rw [hr_last.2.1] at huy
  have hr_odd : (r₀ - 1) % 2 = 1 := by
    by_contra hev
    have hev0 : (r₀ - 1) % 2 = 0 := by omega
    simp [hev0] at huy
  obtain ⟨s, hs⟩ : ∃ s : ℕ, r₀ - 1 = 2 * s + 1 := ⟨(r₀ - 1) / 2, by omega⟩
  rw [hs] at hsum hr_last hy_pos
  have hk_lt : 9 + 4 * s < m := by omega
  have h8 : u ((8 + 4 * s : ℕ) : ZMod m) = 2 := by
    have h7 : u ((7 + 4 * s : ℕ) : ZMod m) = 1 := by
      simpa [show 5 + 2 * (2 * s + 1) = 7 + 4 * s by omega] using hr_last.2.2
    have h6 : u ((6 + 4 * s : ℕ) : ZMod m) = 0 := by
      have h := hr_last.2.1
      simp only [show (2 * s + 1) % 2 = 1 by omega, show ¬ (1 = 0) by decide, ↓reduceIte] at h
      simpa [show 4 + 2 * (2 * s + 1) = 6 + 4 * s by omega] using h
    have hneigh := hu.one_neighbors (i := ((7 + 4 * s : ℕ) : ZMod m)) h7
    rw [show ((7 + 4 * s : ℕ) : ZMod m) - 1 = ((6 + 4 * s : ℕ) : ZMod m) by push_cast; ring,
      show ((7 + 4 * s : ℕ) : ZMod m) + 1 = ((8 + 4 * s : ℕ) : ZMod m) by push_cast; ring] at hneigh
    rcases hneigh with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · rw [h6] at h2; exact absurd h2 (by decide)
  have h9 : u ((9 + 4 * s : ℕ) : ZMod m) = 0 := by
    have hne1 : u ((9 + 4 * s : ℕ) : ZMod m) ≠ 1 := fun h9_1 ↦ by
      have hp2 : P (((stepOcc P)^[r₀] ⟨x, hx⟩).1 + ((2 : ℕ) : ZMod m)) := by
        have hidx : ((9 + 4 * s : ℕ) : ZMod m) + (x - 1) =
            ((stepOcc P)^[r₀] ⟨x, hx⟩).1 + ((2 : ℕ) : ZMod m) := by rw [hy_pos]; push_cast; ring
        have hiff1 : u ((9 + 4 * s : ℕ) : ZMod m) = 1 ↔
            w (((9 + 4 * s : ℕ) : ZMod m) + (x - 1)) = 1 := by
          dsimp [u]; split_ifs <;> simp [shiftWord_apply, compWord_eq_one_iff]
        change w (((stepOcc P)^[r₀] ⟨x, hx⟩).1 + ((2 : ℕ) : ZMod m)) = 1
        rw [← hidx]; exact hiff1.mp h9_1
      exact not_of_lt_nextStep P ((stepOcc P)^[r₀] ⟨x, hx⟩).2 (r := 2) (by decide)
        (by rw [hstep_end]; decide) hp2
    have hne2 : u ((9 + 4 * s : ℕ) : ZMod m) ≠ 2 := fun h9_2 ↦ by
      have h81 : ((8 + 4 * s : ℕ) : ZMod m) + 1 = ((9 + 4 * s : ℕ) : ZMod m) := by
        push_cast; ring
      exact hu.no_two_two ((8 + 4 * s : ℕ) : ZMod m) ⟨h8, by rwa [h81]⟩
    match h9v : u ((9 + 4 * s : ℕ) : ZMod m) with
    | 0 => rfl | 1 => exact (hne1 h9v).elim | 2 => exact (hne2 h9v).elim
  have hpref_eq := prefix_eq_delta3ModFourTwoWord hu0 hu1 hu2 hu3 hu4 hu5 (s := 2 * s + 1)
    (by omega) (fun a ha ↦ ⟨(hchain a (by omega)).2.1, (hchain a (by omega)).2.2⟩)
  have hlt : evalWord u < evalWord (delta3ModFourTwoWord m) := by
    refine evalWord_lt_of_prefix u (delta3ModFourTwoWord m) hk_lt ?_ ?_
    · intro j hj
      by_cases hj8 : j = 8 + 4 * s
      · subst hj8; rw [h8, delta3ModFourTwoWord_nat (by omega)]
        simp [show ¬ (8 + 4 * s < 6) by omega, show (8 + 4 * s) % 4 = 0 by omega]
      · exact hpref_eq j (by omega)
    · rw [delta3ModFourTwoWord_nat hk_lt]
      simp only [show ¬ (9 + 4 * s < 6) by omega, ↓reduceIte,
        show (9 + 4 * s) % 4 ≠ 2 by omega, show (9 + 4 * s) % 4 ≠ 0 by omega]
      rw [h9]; decide
  rw [evalWord_delta3ModFourTwoWord hm6 hmod] at hlt
  have h0 : delta3ModFourTwo m ≤ evalWord u := by
    have := hgeu.1 0
    rwa [show shiftWord 0 u = u by ext i; simp [shiftWord_apply]] at this
  omega

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$ and
$s \notin C_{\delta_1} \cup C_{\delta_2} \cup C_{\delta_3} \cup C_{-\delta_3}$,
$\mathrm{absCosetLeader}(n, 3, s) < \delta_3$. -/
theorem absCosetLeader_lt_delta3ModFourTwo {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2)
    {s : ZMod (ternaryLen m)}
    (hs1 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
    (hs2 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)))
    (hs3 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)))
    (hs3n : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3
      (-(delta3ModFourTwo m : ZMod (ternaryLen m)))) :
    absCosetLeader (ternaryLen m) 3 s < delta3ModFourTwo m := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega : m % 2 = 0)
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  by_contra! hle
  have hs0 : s ≠ 0 := by
    intro hz; subst hz
    have h0 : absCosetLeader (ternaryLen m) 3 0 = 0 := Nat.le_zero.mp
      ((absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans (by simp))
    have := delta3ModFourTwo_pos hm6; omega
  have hs1' : s ≠ (delta1 m : ZMod (ternaryLen m)) :=
    fun h ↦ hs1 (h ▸ ZMod.self_mem_cyclotomicCoset _ 3 _)
  have hge := absLeaderGe_of_le_absCosetLeader hm hle
  have hd_word := evalWord_delta3ModFourTwoWord hm6 hmod
  have hprops := forbiddenWordProps_of_prefix (by omega : 4 ≤ m) hs0 hs1' hge hd_word
    (by simp [delta3ModFourTwoWord])
    (by simpa using delta3ModFourTwoWord_nat (by omega : 1 < m))
    (by simpa using delta3ModFourTwoWord_nat (by omega : 2 < m))
  rcases exists_one_of_forbiddenWordProps (by omega : 2 ≤ m) hme hs2 hprops with ⟨i₀, hi₀⟩
  set w := wordOfZMod s
  let P : ZMod m → Prop := fun j ↦ w j = 1
  let Occ := {j : ZMod m // P j}
  have hstep_all : ∀ x : Occ,
      (nextStep P x.1 x.2 = 2 ∨ nextStep P x.1 x.2 = 4) ∧
        w ((stepOcc P x).1 - 1) ≠ w (x.1 - 1) := fun x ↦ by
    simpa [stepOcc, add_sub_assoc] using step_two_or_four hm6 hmod hprops hge x.2
  have hk_even : Even (Fintype.card Occ) := by
    let S0 := Finset.univ.filter (fun x : Occ ↦ w (x.1 - 1) = 0)
    let S2 := Finset.univ.filter (fun x : Occ ↦ w (x.1 - 1) = 2)
    have h02 : ∀ x : Occ, w (x.1 - 1) = 0 ∨ w (x.1 - 1) = 2 := fun x ↦ by
      rcases hprops.one_neighbors x.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    have hflip : ∀ x : Occ, (w (x.1 - 1) = 0 ↔ w ((stepOcc P x).1 - 1) = 2) ∧
        (w (x.1 - 1) = 2 ↔ w ((stepOcc P x).1 - 1) = 0) := fun x ↦ by
      have hne := (hstep_all x).2
      rcases h02 x with h | h <;> rcases h02 (stepOcc P x) with h' | h'
      · exact False.elim (hne (by rw [h, h']))
      · simp [h, h']
      · simp [h, h']
      · exact False.elim (hne (by rw [h, h']))
    have hle1 : S0.card ≤ S2.card := by
      rw [← Finset.card_image_of_injective S0 (stepOcc_injective P)]
      refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hflip x).1.mp (Finset.mem_filter.mp hx).2⟩
    have hle2 : S2.card ≤ S0.card := by
      rw [← Finset.card_image_of_injective S2 (stepOcc_injective P)]
      refine Finset.card_le_card fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hflip x).2.mp (Finset.mem_filter.mp hx).2⟩
    have hdisj : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun x _ h0 h2 ↦ by
      rw [h0] at h2; exact absurd h2 (by decide)
    have hunion : S0 ∪ S2 = Finset.univ := by
      ext x; simp only [S0, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ h02 x⟩
    have hsum_card : S0.card + S2.card = Fintype.card Occ := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact ⟨S0.card, by omega⟩
  let FourStep := {x : Occ // nextStep P x.1 x.2 = 4}
  let t := Fintype.card FourStep
  have ht_odd : t % 2 = 1 := by
    have hsum := sum_nextStep_eq P ⟨i₀, hi₀⟩
    have hdecomp : ∀ x : Occ, nextStep P x.1 x.2 =
        2 + if nextStep P x.1 x.2 = 4 then 2 else 0 := fun x ↦ by
      rcases (hstep_all x).1 with h | h <;> simp [h]
    have hfour_card : t = #(Finset.univ.filter (fun x : Occ ↦ nextStep P x.1 x.2 = 4)) := by
      dsimp [t, FourStep]; rw [Fintype.card_subtype]
    have hsplit : ∑ x : Occ, (if nextStep P x.1 x.2 = 4 then 2 else 0) = 2 * t := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        ← hfour_card]; ring
    rw [Finset.sum_congr rfl (fun x _ ↦ hdecomp x), Finset.sum_add_distrib] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsplit] at hsum
    rcases hk_even with ⟨k, hk⟩; omega
  have ht_pos : 1 ≤ t := by omega
  have hword_d := wordOfZMod_eq_of_evalWord_eq hm (delta3ModFourTwo_lt_ternaryLen hm6 hmod) hd_word
  rcases (by omega : t = 1 ∨ 3 ≤ t) with ht1 | ht3
  · have hne_four : (Finset.univ : Finset FourStep).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; exact ht_pos
    rcases hne_four with ⟨⟨x, hx4⟩, _⟩
    have huniq : ∀ y : Occ, y ≠ x → nextStep P y.1 y.2 = 2 := fun y hyne ↦ by
      by_contra hne2
      have hy4 : nextStep P y.1 y.2 = 4 := by
        rcases (hstep_all y).1 with h2 | h4 <;> [exact (hne2 h2).elim; exact h4]
      have hsub : ({⟨x, hx4⟩, ⟨y, hy4⟩} : Finset FourStep).card ≤ t := Finset.card_le_univ _
      rw [Finset.card_pair (fun h ↦ hyne (congrArg Subtype.val h).symm)] at hsub; omega
    rcases stepOcc_orbit_sum_eq P x with ⟨n, hn_pos, _, hinj, _, htot_n⟩
    have hmid_all : ∀ j, 0 < j → j < n →
        nextStep P ((stepOcc P)^[j] x).1 ((stepOcc P)^[j] x).2 = 2 := fun j hj0 hjn ↦
      huniq ((stepOcc P)^[j] x) (hinj 0 j hj0 hjn).symm
    have htot_eq : m = 4 + 2 * (n - 1) := by
      rw [← htot_n]; exact sum_range_four_two hn_pos hx4 hmid_all
    have hn2 : 2 ≤ n := by omega
    let u : ZMod m → Fin 3 :=
      if w (x.1 - 1) = 0 then shiftWord (x.1 - 1) w else compWord (shiftWord (x.1 - 1) w)
    rcases word_chain_of_two_steps hm6 hmod hprops hge x.2 hx4 rfl with
      ⟨hu0, hu1, hu2, hu3, hu4, hu5, hchain_fn⟩
    have hpref := prefix_eq_delta3ModFourTwoWord hu0 hu1 hu2 hu3 hu4 hu5 (s := n - 2)
      (by omega) (fun a ha ↦ ⟨(hchain_fn n hmid_all a (by omega) hn_pos).2.1,
        (hchain_fn n hmid_all a (by omega) hn_pos).2.2⟩)
    have hu_eq : u = delta3ModFourTwoWord m := by
      funext i; rw [← ZMod.natCast_zmod_val i]; exact hpref i.val (by have := i.val_lt; omega)
    dsimp [u] at hu_eq
    split_ifs at hu_eq
    · rw [← hword_d] at hu_eq
      exact hs3 (mem_cyclotomicCoset_of_shiftWord_eq hm (x.1 - 1) hu_eq)
    · rw [← hword_d] at hu_eq
      exact hs3n (mem_cyclotomicCoset_neg_of_comp_shiftWord_eq hm (x.1 - 1) hu_eq)
  · have hex_next : ∀ x : FourStep, ∃ r : ℕ, 0 < r ∧
        nextStep P ((stepOcc P)^[r] x.1).1 ((stepOcc P)^[r] x.1).2 = 4 := fun x ↦ by
      rcases stepOcc_orbit_sum_eq P x.1 with ⟨n, _, _, _, hsurj, _⟩
      have hex_other : ∃ y : FourStep, y ≠ x := by
        by_contra hnone; push Not at hnone
        have hsub : (Finset.univ : Finset FourStep) ⊆ {x} := fun z _ ↦
          Finset.mem_singleton.mpr (hnone z)
        have hcard : t ≤ 1 := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
        omega
      rcases hex_other with ⟨y, hyx⟩
      rcases hsurj y.1 with ⟨j, _, hj⟩
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦
        hyx (Subtype.ext (by rw [h0, Function.iterate_zero_apply] at hj; exact hj.symm))
      exact ⟨j, hj0, by rw [hj]; exact y.2⟩
    let stepsToNextFour : FourStep → ℕ := fun x ↦ Nat.find (hex_next x)
    let nextFour : FourStep → FourStep := fun x ↦
      ⟨(stepOcc P)^[stepsToNextFour x] x.1, (Nat.find_spec (hex_next x)).2⟩
    have hnf_inj : Function.Injective nextFour := by
      have hstep : ∀ a b : FourStep, nextFour a = nextFour b →
          stepsToNextFour a ≤ stepsToNextFour b → a = b := fun a b hab hle ↦ by
        have heq1 : (stepOcc P)^[stepsToNextFour a] a.1 =
            (stepOcc P)^[stepsToNextFour b] b.1 := congrArg Subtype.val hab
        rcases eq_or_lt_of_le hle with heqt | hlt
        · rw [← heqt] at heq1
          exact Subtype.ext ((stepOcc_injective P).iterate (stepsToNextFour a) heq1)
        · have ha_pos : 0 < stepsToNextFour a := (Nat.find_spec (hex_next a)).1
          have hb_pos : 0 < stepsToNextFour b := (Nat.find_spec (hex_next b)).1
          have hcomp : (stepOcc P)^[stepsToNextFour a] a.1 = (stepOcc P)^[stepsToNextFour a]
              ((stepOcc P)^[stepsToNextFour b - stepsToNextFour a] b.1) := by
            rw [← Function.iterate_add_apply,
              show stepsToNextFour a + (stepsToNextFour b - stepsToNextFour a) =
                stepsToNextFour b by omega]; exact heq1
          have hba := (stepOcc_injective P).iterate (stepsToNextFour a) hcomp
          have ha4 : nextStep P ((stepOcc P)^[stepsToNextFour b - stepsToNextFour a] b.1).1
              ((stepOcc P)^[stepsToNextFour b - stepsToNextFour a] b.1).2 = 4 := by
            rw [← hba]; exact a.2
          exact False.elim (Nat.find_min (hex_next b) (by omega :
            stepsToNextFour b - stepsToNextFour a < stepsToNextFour b) ⟨by omega, ha4⟩)
      intro x y heq
      rcases le_total (stepsToNextFour x) (stepsToNextFour y) with h | h
      · exact hstep x y heq h
      · exact (hstep y x heq.symm h).symm
    let typeA : FourStep → Bool := fun x ↦ decide (w (x.1.1 - 1) = 0)
    have hex_same : ∃ x : FourStep, typeA (nextFour x) = typeA x := by
      by_contra hnone; push Not at hnone
      let ST := Finset.univ.filter (fun x : FourStep ↦ typeA x = true)
      let SF := Finset.univ.filter (fun x : FourStep ↦ typeA x = false)
      have hle1 : ST.card ≤ SF.card := by
        rw [← Finset.card_image_of_injective ST hnf_inj]
        refine Finset.card_le_card fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hne := hnone x; rw [(Finset.mem_filter.mp hx).2] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hne⟩
      have hle2 : SF.card ≤ ST.card := by
        rw [← Finset.card_image_of_injective SF hnf_inj]
        refine Finset.card_le_card fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hne := hnone x; rw [(Finset.mem_filter.mp hx).2] at hne
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases hnf : typeA (nextFour x) <;> simp_all
      have hdisj : Disjoint ST SF := Finset.disjoint_filter.mpr fun x _ ht hf ↦ by
        rw [ht] at hf; exact absurd hf (by decide)
      have hunion : ST ∪ SF = Finset.univ := by
        ext x; simp only [ST, SF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ by cases typeA x <;> simp⟩
      have hsum_card : ST.card + SF.card = t := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      omega
    rcases hex_same with ⟨x, hx_same⟩
    let r₀ := stepsToNextFour x
    have hr₀_pos : 0 < r₀ := (Nat.find_spec (hex_next x)).1
    have hstep_mid : ∀ j, 0 < j → j < r₀ →
        nextStep P ((stepOcc P)^[j] x.1).1 ((stepOcc P)^[j] x.1).2 = 2 := fun j hj0 hjr ↦ by
      have hne4 : nextStep P ((stepOcc P)^[j] x.1).1 ((stepOcc P)^[j] x.1).2 ≠ 4 :=
        fun h4 ↦ Nat.find_min (hex_next x) hjr ⟨hj0, h4⟩
      rcases (hstep_all ((stepOcc P)^[j] x.1)).1 with h2 | h4 <;>
        [exact h2; exact (hne4 h4).elim]
    have hsum_rem : (∑ j ∈ Finset.range r₀,
        nextStep P ((stepOcc P)^[j] x.1).1 ((stepOcc P)^[j] x.1).2) + 8 ≤ m := by
      rcases stepOcc_orbit_sum_eq P x.1 with ⟨n, _, _, _, hsurj, htot_n⟩
      have hr₀_lt_n : r₀ < n := by
        by_contra hge_n
        have hex_other : ∃ y : FourStep, y ≠ x := by
          by_contra hnone; push Not at hnone
          have hsub : (Finset.univ : Finset FourStep) ⊆ {x} := fun z _ ↦
            Finset.mem_singleton.mpr (hnone z)
          have hcard : t ≤ 1 := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
          omega
        rcases hex_other with ⟨y, hyx⟩
        rcases hsurj y.1 with ⟨j, _, hj_eq⟩
        have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦
          hyx (Subtype.ext (by rw [h0, Function.iterate_zero_apply] at hj_eq; exact hj_eq.symm))
        have hr_le : r₀ ≤ j := Nat.find_min' _ ⟨hj0, by rw [hj_eq]; exact y.2⟩
        omega
      have hex_third : ∃ j : ℕ, r₀ < j ∧ j < n ∧
          nextStep P ((stepOcc P)^[j] x.1).1 ((stepOcc P)^[j] x.1).2 = 4 := by
        have hmem_other : ∃ z : FourStep, z ≠ x ∧ z ≠ nextFour x := by
          by_contra hnone; push Not at hnone
          have hsub : (Finset.univ : Finset FourStep) ⊆ {x, nextFour x} := fun z _ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hzx : z = x <;> [exact Or.inl hzx; exact Or.inr (by specialize hnone z; tauto)]
          have hcard : t ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        rcases hmem_other with ⟨z, hzx, hznf⟩
        rcases hsurj z.1 with ⟨j, hjn, hjz⟩
        have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦
          hzx (Subtype.ext (by rw [h0, Function.iterate_zero_apply] at hjz; exact hjz.symm))
        have hjr0 : r₀ ≤ j := Nat.find_min' _ ⟨hj0, by rw [hjz]; exact z.2⟩
        have hjne : j ≠ r₀ := fun heq ↦
          hznf (Subtype.ext (by
            dsimp only [nextFour]
            rw [show stepsToNextFour x = r₀ from rfl, ← heq]; exact hjz.symm))
        exact ⟨j, by omega, hjn, by rw [hjz]; exact z.2⟩
      rcases hex_third with ⟨j₃, hj₃_gt, hj₃_lt, hj₃_4⟩
      have hdisj : Disjoint ({r₀, j₃} : Finset ℕ) (Finset.range r₀) := by
        rw [Finset.disjoint_left]
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ha ⊢
        rcases ha with rfl | rfl <;> omega
      have hsub : ({r₀, j₃} : Finset ℕ) ∪ Finset.range r₀ ⊆ Finset.range n := by
        intro a ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_range] at ha ⊢
        rcases ha with (rfl | rfl) | ha <;> omega
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j ↦ nextStep P ((stepOcc P)^[j] x.1).1 ((stepOcc P)^[j] x.1).2)
        hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_union hdisj, Finset.sum_pair (by omega : r₀ ≠ j₃),
        (Nat.find_spec (hex_next x)).2, hj₃_4, htot_n] at hle_sum
      omega
    have hxy_eq : w (((stepOcc P)^[r₀] x.1).1 - 1) = w (x.1.1 - 1) := by
      have hw02_x : w (x.1.1 - 1) = 0 ∨ w (x.1.1 - 1) = 2 := by
        rcases hprops.one_neighbors x.1.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hw02_y : w (((stepOcc P)^[r₀] x.1).1 - 1) = 0 ∨
          w (((stepOcc P)^[r₀] x.1).1 - 1) = 2 := by
        rcases hprops.one_neighbors ((stepOcc P)^[r₀] x.1).2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
          [exact Or.inl h; exact Or.inr h]
      rcases hw02_x with hx0 | hx2 <;> rcases hw02_y with hy0 | hy2
      · rw [hx0, hy0]
      · exfalso
        have htx : typeA x = true := by simp [typeA, hx0]
        have hty : typeA (nextFour x) = false := by
          dsimp only [typeA, nextFour]
          exact decide_eq_false (by rw [show stepsToNextFour x = r₀ from rfl, hy2]; decide)
        rw [hx_same, htx] at hty; exact absurd hty (by decide)
      · exfalso
        have htx : typeA x = false := by simp [typeA, hx2]
        have hty : typeA (nextFour x) = true := by
          dsimp only [typeA, nextFour]; exact decide_eq_true hy0
        rw [hx_same, htx] at hty; exact absurd hty (by decide)
      · rw [hx2, hy2]
    exact same_left_four_step_contradiction hm6 hmod hprops hge x.1.2 x.2 r₀ hr₀_pos
      hstep_mid (Nat.find_spec (hex_next x)).2 hxy_eq hsum_rem

/-- For $m \equiv 2 \pmod 4$ with $m \ge 6$ and $n = 3^m - 1$, $\delta_3 = (3^{m - 6} - 1)/5 +
3^{m - 6} + 2 \cdot 3^{m - 5} + 2 \cdot 3^{m - 3} + 3^{m - 2}$ is the third largest absolute coset
leader modulo $n$, with $C_{\delta_3} \neq C_{n - \delta_3}$ and
$|C_{\delta_3}| = |C_{n - \delta_3}| = m$. -/
theorem theorem_3_3_2 {m : ℕ} (hm6 : 6 ≤ m) (hmod : m % 4 = 2) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) ≠
        ZMod.cyclotomicCoset (ternaryLen m) 3
          ((ternaryLen m - delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m))) = m ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3
        ((ternaryLen m - delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m))) = m ∧
      absCosetLeader (ternaryLen m) 3 (delta3ModFourTwo m : ZMod (ternaryLen m)) =
        delta3ModFourTwo m ∧
      absCosetLeader (ternaryLen m) 3
        ((ternaryLen m - delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) =
        delta3ModFourTwo m ∧
      delta3ModFourTwo m < delta2Even m ∧
      (∀ s : ZMod (ternaryLen m),
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3
          (delta3ModFourTwo m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3
          ((ternaryLen m - delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) →
          absCosetLeader (ternaryLen m) 3 s < delta3ModFourTwo m) := by
  have hlt := delta3ModFourTwo_lt_ternaryLen hm6 hmod
  have hsub : ((ternaryLen m - delta3ModFourTwo m : ℕ) : ZMod (ternaryLen m)) =
      -(delta3ModFourTwo m : ZMod (ternaryLen m)) := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub]
  rw [hsub]
  exact ⟨cyclotomicCoset_delta3ModFourTwo_ne_neg hm6 hmod,
    card_cyclotomicCoset_delta3ModFourTwo hm6 hmod,
    card_cyclotomicCoset_neg_delta3ModFourTwo hm6 hmod,
    absCosetLeader_delta3ModFourTwo hm6 hmod,
    absCosetLeader_neg_delta3ModFourTwo hm6 hmod,
    delta3ModFourTwo_lt_delta2Even hm6 hmod,
    fun _ hs1 hs2 hs3 hs3n ↦ absCosetLeader_lt_delta3ModFourTwo hm6 hmod hs1 hs2 hs3 hs3n⟩

end Theorem33Mod2

end Papers.arxiv_2104_04193
