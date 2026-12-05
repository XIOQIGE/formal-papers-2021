module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matching Schedule and Pairwise Beamsplitter Unitaries

This module constructs the explicit `O(m)` measurement basis schedule used in Algorithm 1
(`main.tex:663–706`, Section 2) and reused for quantum state tomography in Section 4
(`main.tex:953–966`) of Scott Aaronson and Sabee Grewal, *"Efficient Learning of Non-Interacting
Fermion Distributions"* (`arXiv:2102.10458`).

## Main definitions

* `matchingCount m`: number of matching rounds (`≤ m`, equal to `2 ⌈m/2⌉ - 1` for `m ≥ 2` and `0`
  for `m ≤ 1`).
* `matchingPartner m ℓ i`: involutive partner of mode `i` in round `ℓ` obtained from the explicit
  polygon 1-factorization of `K_{2 ⌈m/2⌉}` restricted to `Fin m` (with one unmatched fixed point
  when `m` is odd).
* `pairRound m i j hij`: explicit unique round `ℓ` in which distinct modes `i ≠ j` are paired.
* `realBeamsplitterUnitary m ℓ` and `imagBeamsplitterUnitary m ℓ`: unitary matrices applying the
  real beamsplitter `(1/√2) [[1, 1], [1, -1]]` and imaginary beamsplitter
  `(1/√2) [[1, i], [1, -i]]` (`main.tex:673–687`) simultaneously to all matched pairs in round `ℓ`.
* `BasisIdx m` and `basisUnitary m`: the `1 + 2 * matchingCount m ≤ 2 * m + 1` measurement bases.

## Main results

* `matchingPartner_involutive`, `matchingPartner_pairRound`, and `pairRound_unique`: every
  unordered pair `{i, j}` (`i ≠ j`) appears in a unique matching round.
* `realBeamsplitter_conj_diag_lt`, `realBeamsplitter_conj_diag_gt`,
  `imagBeamsplitter_conj_diag_lt`, and `imagBeamsplitter_conj_diag_gt`: for any Hermitian matrix
  `H` and matched pair `i < j`, conjugating `H` by the beamsplitter unitaries maps the `(i, i)`
  and `(j, j)` diagonal entries to `(H_{ii} + H_{jj} ± 2 Re H_{ij}) / 2` and
  `(H_{ii} + H_{jj} ± 2 Im H_{ij}) / 2`, validating both Algorithm 1's literal formulas
  (`main.tex:691, 700`) and the paired-difference estimators `((V H Vᴴ)_{ii} - (V H Vᴴ)_{jj}) / 2`.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset

/-! ### Explicit 1-factorization matching schedule on `Fin m` -/

/-- Even padded vertex count `2 ⌈m / 2⌉` for the polygon 1-factorization. -/
def paddedSize (m : ℕ) : ℕ :=
  if m % 2 = 0 then m else m + 1

/-- Number of matching rounds covering all unordered pairs in `Fin m`: `0` for `m ≤ 1` and
`2 ⌈m / 2⌉ - 1` for `m ≥ 2` (always `≤ m`). -/
def matchingCount (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else paddedSize m - 1

theorem paddedSize_even (m : ℕ) : paddedSize m % 2 = 0 := by
  unfold paddedSize
  split_ifs <;> omega

theorem le_paddedSize (m : ℕ) : m ≤ paddedSize m := by
  unfold paddedSize
  split_ifs <;> omega

theorem matchingCount_le (m : ℕ) : matchingCount m ≤ m := by
  unfold matchingCount paddedSize
  split_ifs <;> omega

theorem matchingCount_odd_of_two_le {m : ℕ} (hm : 2 ≤ m) : matchingCount m % 2 = 1 := by
  unfold matchingCount paddedSize
  split_ifs <;> omega

theorem matchingCount_succ_eq_paddedSize {m : ℕ} (hm : 2 ≤ m) :
    matchingCount m + 1 = paddedSize m := by
  unfold matchingCount paddedSize
  split_ifs <;> omega

private theorem mod_eq_self_or_sub {x r : ℕ} (hx : x < 2 * r) :
    (x < r ∧ x % r = x) ∨ (r ≤ x ∧ x % r = x - r) := by
  by_cases h : x < r
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_cancel_right {a b c r : ℕ} (ha : a < r) (hb : b < r)
    (h : (a + c) % r = (b + c) % r) : a = b := by
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) ha
  set d := c % r with hd_def
  have hd : d < r := Nat.mod_lt c hr
  have h1 : (a + d) % r = (b + d) % r := by
    rw [hd_def, Nat.add_mod_mod, Nat.add_mod_mod, h]
  rcases mod_eq_self_or_sub (x := a + d) (r := r) (by omega) with ⟨_, ha'⟩ | ⟨_, ha'⟩ <;>
    rcases mod_eq_self_or_sub (x := b + d) (r := r) (by omega) with ⟨_, hb'⟩ | ⟨_, hb'⟩ <;>
    omega

private def paddedPartner (m : ℕ) (ℓ : Fin (matchingCount m)) (a : ℕ) : ℕ :=
  if a = matchingCount m then ℓ.val
  else if a = ℓ.val then matchingCount m
  else (2 * ℓ.val + matchingCount m - a % matchingCount m) % matchingCount m

private theorem two_le_of_fin_matchingCount {m : ℕ} (ℓ : Fin (matchingCount m)) : 2 ≤ m := by
  by_contra h
  have h0 : matchingCount m = 0 := by
    unfold matchingCount
    split_ifs <;> omega
  have hlt := ℓ.isLt
  omega

private theorem paddedPartner_involutive {m : ℕ} (ℓ : Fin (matchingCount m)) {a : ℕ}
    (ha : a < paddedSize m) : paddedPartner m ℓ (paddedPartner m ℓ a) = a := by
  have hm : 2 ≤ m := two_le_of_fin_matchingCount ℓ
  have hr : matchingCount m + 1 = paddedSize m := matchingCount_succ_eq_paddedSize hm
  have hr_pos : 0 < matchingCount m := lt_of_le_of_lt (Nat.zero_le _) ℓ.isLt
  let r := matchingCount m
  by_cases h1 : a = r
  · have hstep : paddedPartner m ℓ a = ℓ.val := by
      unfold paddedPartner; rw [ite_eq_left h1]
    rw [hstep]
    have hℓ_ne : ℓ.val ≠ r := ne_of_lt ℓ.isLt
    unfold paddedPartner
    rw [ite_eq_right hℓ_ne, ite_eq_left rfl, h1]
  · by_cases h2 : a = ℓ.val
    · have hstep : paddedPartner m ℓ a = r := by
        unfold paddedPartner; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hstep]
      unfold paddedPartner
      rw [ite_eq_left rfl, h2]
    · have ha_lt : a < r := by omega
      have hstep : paddedPartner m ℓ a = (2 * ℓ.val + r - a) % r := by
        unfold paddedPartner
        rw [ite_eq_right h1, ite_eq_right h2, Nat.mod_eq_of_lt ha_lt]
      rw [hstep]
      set b := (2 * ℓ.val + r - a) % r with hb_def
      have hb_lt : b < r := Nat.mod_lt _ hr_pos
      have hb_ne_r : b ≠ r := ne_of_lt hb_lt
      have hb_add : (b + a) % r = (2 * ℓ.val) % r := by
        calc (b + a) % r
            = (2 * ℓ.val + r - a + a) % r := by rw [hb_def, Nat.mod_add_mod]
          _ = (2 * ℓ.val + r) % r := by congr 1; omega
          _ = (2 * ℓ.val) % r := Nat.add_mod_right _ _
      have hb_ne_l : b ≠ ℓ.val := by
        intro heq
        have h' : (ℓ.val + a) % r = (ℓ.val + ℓ.val) % r := by
          calc (ℓ.val + a) % r = (b + a) % r := by rw [heq]
            _ = (ℓ.val + ℓ.val) % r := by rw [hb_add, two_mul]
        have h'' : (a + ℓ.val) % r = (ℓ.val + ℓ.val) % r := by rwa [add_comm] at h'
        exact h2 (mod_add_cancel_right ha_lt ℓ.isLt h'')
      unfold paddedPartner
      rw [ite_eq_right hb_ne_r, ite_eq_right hb_ne_l, Nat.mod_eq_of_lt hb_lt]
      set c := (2 * ℓ.val + r - b) % r with hc_def
      have hc_lt : c < r := Nat.mod_lt _ hr_pos
      have hc_add : (c + b) % r = (a + b) % r := by
        calc (c + b) % r
            = (2 * ℓ.val + r - b + b) % r := by rw [hc_def, Nat.mod_add_mod]
          _ = (2 * ℓ.val + r) % r := by congr 1; omega
          _ = (2 * ℓ.val) % r := Nat.add_mod_right _ _
          _ = (b + a) % r := hb_add.symm
          _ = (a + b) % r := by rw [add_comm]
      exact mod_add_cancel_right hc_lt ha_lt hc_add

/-- Partner of mode `i : Fin m` in round `ℓ : Fin (matchingCount m)`. Modes matched to the dummy
vertex `m` (when `m` is odd) are fixed points (`matchingPartner m ℓ i = i`). -/
def matchingPartner (m : ℕ) (ℓ : Fin (matchingCount m)) (i : Fin m) : Fin m :=
  if hp : paddedPartner m ℓ i.val < m then ⟨paddedPartner m ℓ i.val, hp⟩ else i

/-- In every round `ℓ`, `matchingPartner m ℓ` is an involution on `Fin m`. -/
theorem matchingPartner_involutive (m : ℕ) (ℓ : Fin (matchingCount m)) (i : Fin m) :
    matchingPartner m ℓ (matchingPartner m ℓ i) = i := by
  have hi : i.val < paddedSize m := lt_of_lt_of_le i.isLt (le_paddedSize m)
  by_cases hp1 : paddedPartner m ℓ i.val < m
  · have h1 : matchingPartner m ℓ i = ⟨paddedPartner m ℓ i.val, hp1⟩ := by
      unfold matchingPartner; exact dite_eq_left hp1
    rw [h1]
    unfold matchingPartner
    have hinv : paddedPartner m ℓ (paddedPartner m ℓ i.val) = i.val :=
      paddedPartner_involutive ℓ hi
    simp only [hinv, i.isLt, ↓reduceDIte, Fin.eta]
  · have h1 : matchingPartner m ℓ i = i := by
      unfold matchingPartner; exact dite_eq_right hp1
    rw [h1, h1]

/-- Explicit unique matching round in which distinct modes `i ≠ j` in `Fin m` are paired. -/
def pairRound (m : ℕ) (i j : Fin m) (hij : i ≠ j) : Fin (matchingCount m) :=
  if hi : i.val = matchingCount m then ⟨j.val, by
    have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hm : 2 ≤ m := by omega
    have hr := matchingCount_succ_eq_paddedSize hm
    have hps := le_paddedSize m
    omega⟩
  else if hj : j.val = matchingCount m then ⟨i.val, by
    have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hm : 2 ≤ m := by omega
    have hr := matchingCount_succ_eq_paddedSize hm
    have hps := le_paddedSize m
    omega⟩
  else
    ⟨((matchingCount m + 1) / 2 * (i.val + j.val)) % matchingCount m,
      Nat.mod_lt _ (by
        have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hm : 2 ≤ m := by omega
        have hr := matchingCount_succ_eq_paddedSize hm
        have hps := le_paddedSize m
        omega)⟩

/-- In round `pairRound m i j hij`, mode `i` is matched with mode `j`. -/
theorem matchingPartner_pairRound (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    matchingPartner m (pairRound m i j hij) i = j := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hm : 2 ≤ m := by omega
  have hr : matchingCount m + 1 = paddedSize m := matchingCount_succ_eq_paddedSize hm
  have hps : m ≤ paddedSize m := le_paddedSize m
  have hodd : matchingCount m % 2 = 1 := matchingCount_odd_of_two_le hm
  have hr_pos : 0 < matchingCount m := by omega
  suffices hpad : paddedPartner m (pairRound m i j hij) i.val = j.val by
    unfold matchingPartner
    rw [hpad, dite_eq_left j.isLt]
  set r := matchingCount m
  by_cases hi : i.val = r
  · have hpr : (pairRound m i j hij).val = j.val := by
      unfold pairRound; rw [dite_eq_left hi]
    unfold paddedPartner
    rw [ite_eq_left hi, hpr]
  · by_cases hj : j.val = r
    · have hpr : (pairRound m i j hij).val = i.val := by
        unfold pairRound; rw [dite_eq_right hi, dite_eq_left hj]
      unfold paddedPartner
      rw [ite_eq_right hi, ite_eq_left hpr.symm, hj]
    · have hi_lt : i.val < r := by omega
      have hj_lt : j.val < r := by omega
      set k := (r + 1) / 2
      have h2k : 2 * k = r + 1 := by omega
      have hpr : (pairRound m i j hij).val = (k * (i.val + j.val)) % r := by
        unfold pairRound; rw [dite_eq_right hi, dite_eq_right hj]
      set ℓ := (pairRound m i j hij).val
      have h2ℓ : (2 * ℓ) % r = (i.val + j.val) % r := by
        calc (2 * ℓ) % r
            = (2 * (k * (i.val + j.val))) % r := by rw [hpr, Nat.mul_mod_mod]
          _ = ((2 * k) * (i.val + j.val)) % r := by rw [mul_assoc]
          _ = ((r + 1) * (i.val + j.val)) % r := by rw [h2k]
          _ = (r * (i.val + j.val) + (i.val + j.val)) % r := by rw [add_mul, one_mul]
          _ = (i.val + j.val) % r := by rw [Nat.mul_add_mod]
      have hi_ne_ℓ : i.val ≠ ℓ := by
        intro heq
        have h1 : (i.val + i.val) % r = (j.val + i.val) % r := by
          calc (i.val + i.val) % r = (2 * ℓ) % r := by rw [← two_mul, heq]
            _ = (j.val + i.val) % r := by rw [h2ℓ, add_comm]
        exact hne (mod_add_cancel_right hi_lt hj_lt h1)
      unfold paddedPartner
      rw [ite_eq_right hi, ite_eq_right hi_ne_ℓ, Nat.mod_eq_of_lt hi_lt]
      set res := (2 * ℓ + r - i.val) % r with hres_def
      have hres_lt : res < r := Nat.mod_lt _ hr_pos
      have hres_add : (res + i.val) % r = (j.val + i.val) % r := by
        calc (res + i.val) % r
            = (2 * ℓ + r - i.val + i.val) % r := by rw [hres_def, Nat.mod_add_mod]
          _ = (2 * ℓ + r) % r := by congr 1; omega
          _ = (2 * ℓ) % r := Nat.add_mod_right _ _
          _ = (i.val + j.val) % r := h2ℓ
          _ = (j.val + i.val) % r := by rw [add_comm]
      exact mod_add_cancel_right hres_lt hj_lt hres_add

/-- `pairRound` is symmetric in `i` and `j`. -/
theorem pairRound_symm (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    pairRound m j i hij.symm = pairRound m i j hij := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  ext
  unfold pairRound
  by_cases hj : j.val = matchingCount m
  · have hi : i.val ≠ matchingCount m := fun h => hne (by omega)
    rw [dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
  · by_cases hi : i.val = matchingCount m
    · rw [dite_eq_right hj, dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hj, dite_eq_right hi, dite_eq_right hi, dite_eq_right hj]
      simp [add_comm]

/-- Uniqueness of the matching round: if `matchingPartner m ℓ i = j` with `i ≠ j`, then
`ℓ = pairRound m i j hij`. -/
theorem pairRound_unique (m : ℕ) (i j : Fin m) (hij : i ≠ j)
    (ℓ : Fin (matchingCount m)) (hℓ : matchingPartner m ℓ i = j) :
    ℓ = pairRound m i j hij := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hm : 2 ≤ m := by omega
  have hr : matchingCount m + 1 = paddedSize m := matchingCount_succ_eq_paddedSize hm
  have hps : m ≤ paddedSize m := le_paddedSize m
  have hodd : matchingCount m % 2 = 1 := matchingCount_odd_of_two_le hm
  have hr_pos : 0 < matchingCount m := by omega
  have hpad : paddedPartner m ℓ i.val = j.val := by
    unfold matchingPartner at hℓ
    split_ifs at hℓ with hp
    · exact congrArg Fin.val hℓ
    · exact absurd hℓ hij
  ext
  let r := matchingCount m
  by_cases hi : i.val = r
  · have hpad' : ℓ.val = j.val := by
      unfold paddedPartner at hpad
      rwa [ite_eq_left hi] at hpad
    have hpr : (pairRound m i j hij).val = j.val := by
      unfold pairRound; rw [dite_eq_left hi]
    exact hpad'.trans hpr.symm
  · by_cases h_il : i.val = ℓ.val
    · have hj : j.val = r := by
        unfold paddedPartner at hpad
        rw [ite_eq_right hi, ite_eq_left h_il] at hpad
        exact hpad.symm
      have hpr : (pairRound m i j hij).val = i.val := by
        unfold pairRound; rw [dite_eq_right hi, dite_eq_left hj]
      exact h_il.symm.trans hpr.symm
    · have hi_lt : i.val < r := by omega
      have hpad' : (2 * ℓ.val + r - i.val) % r = j.val := by
        unfold paddedPartner at hpad
        rwa [ite_eq_right hi, ite_eq_right h_il, Nat.mod_eq_of_lt hi_lt] at hpad
      have hj_lt : j.val < r := by
        rw [← hpad']
        exact Nat.mod_lt _ hr_pos
      have hj_ne : j.val ≠ r := ne_of_lt hj_lt
      have hpr : (pairRound m i j hij).val = ((r + 1) / 2 * (i.val + j.val)) % r := by
        unfold pairRound; rw [dite_eq_right hi, dite_eq_right hj_ne]
      rw [hpr]
      have h2ℓ : (2 * ℓ.val) % r = (i.val + j.val) % r := by
        calc (2 * ℓ.val) % r
            = (2 * ℓ.val + r) % r := (Nat.add_mod_right _ _).symm
          _ = (2 * ℓ.val + r - i.val + i.val) % r := by congr 1; omega
          _ = ((2 * ℓ.val + r - i.val) % r + i.val) % r := (Nat.mod_add_mod _ _ _).symm
          _ = (j.val + i.val) % r := by rw [hpad']
          _ = (i.val + j.val) % r := by rw [add_comm]
      set k := (r + 1) / 2
      have h2k : 2 * k = r + 1 := by omega
      calc ℓ.val
          = ℓ.val % r := (Nat.mod_eq_of_lt ℓ.isLt).symm
        _ = (r * ℓ.val + ℓ.val) % r := (Nat.mul_add_mod r ℓ.val ℓ.val).symm
        _ = ((r + 1) * ℓ.val) % r := by rw [add_mul, one_mul]
        _ = ((2 * k) * ℓ.val) % r := by rw [h2k]
        _ = (k * (2 * ℓ.val)) % r := by ring_nf
        _ = (k * ((2 * ℓ.val) % r)) % r := (Nat.mul_mod_mod k (2 * ℓ.val) r).symm
        _ = (k * ((i.val + j.val) % r)) % r := by rw [h2ℓ]
        _ = (k * (i.val + j.val)) % r := Nat.mul_mod_mod k (i.val + j.val) r

/-! ### Pairwise beamsplitter matrices and unitarity (`main.tex:673–687`) -/

private noncomputable def invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private theorem invSqrt2_star : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private theorem invSqrt2_mul_self : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
  unfold invSqrt2
  norm_cast
  rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Real beamsplitter matrix in round `ℓ`, applying `(1/√2) [[1, 1], [1, -1]]` to every matched
pair `(i, j)` (`i < j`) and the identity to any unmatched mode (`main.tex:673–679`). -/
noncomputable def realBeamsplitterMat (m : ℕ) (ℓ : Fin (matchingCount m)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b =>
    let p := matchingPartner m ℓ a
    if p = a then
      if b = a then 1 else 0
    else if a < p then
      if b = a then invSqrt2 else if b = p then invSqrt2 else 0
    else
      if b = p then invSqrt2 else if b = a then -invSqrt2 else 0

/-- Imaginary beamsplitter matrix in round `ℓ`, applying `(1/√2) [[1, i], [1, -i]]` to every
matched pair `(i, j)` (`i < j`) and the identity to any unmatched mode (`main.tex:681–687`). -/
noncomputable def imagBeamsplitterMat (m : ℕ) (ℓ : Fin (matchingCount m)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b =>
    let p := matchingPartner m ℓ a
    if p = a then
      if b = a then 1 else 0
    else if a < p then
      if b = a then invSqrt2 else if b = p then invSqrt2 * Complex.I else 0
    else
      if b = p then invSqrt2 else if b = a then -(invSqrt2 * Complex.I) else 0

private theorem sum_pair_apply {m : ℕ} {a p : Fin m} (hap : p ≠ a) (f : Fin m → ℂ)
    (hf : ∀ k, k ≠ a → k ≠ p → f k = 0) :
    ∑ k : Fin m, f k = f a + f p := by
  have hsub : ∑ k : Fin m, f k = ∑ k ∈ ({a, p} : Finset (Fin m)), f k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2
  rw [hsub, Finset.sum_pair hap.symm]

private theorem realBeamsplitterMat_apply_eq_zero {m : ℕ} (ℓ : Fin (matchingCount m))
    {a b : Fin m} (h1 : b ≠ a) (h2 : b ≠ matchingPartner m ℓ a) :
    realBeamsplitterMat m ℓ a b = 0 := by
  simp only [realBeamsplitterMat, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem imagBeamsplitterMat_apply_eq_zero {m : ℕ} (ℓ : Fin (matchingCount m))
    {a b : Fin m} (h1 : b ≠ a) (h2 : b ≠ matchingPartner m ℓ a) :
    imagBeamsplitterMat m ℓ a b = 0 := by
  simp only [imagBeamsplitterMat, Matrix.of_apply]
  split_ifs <;> simp_all

theorem realBeamsplitterMat_mem_unitaryGroup (m : ℕ) (ℓ : Fin (matchingCount m)) :
    realBeamsplitterMat m ℓ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply]
  set pi := matchingPartner m ℓ i with hpi_def
  set pj := matchingPartner m ℓ j with hpj_def
  have hpi : matchingPartner m ℓ pi = i := matchingPartner_involutive m ℓ i
  have hpj : matchingPartner m ℓ pj = j := matchingPartner_involutive m ℓ j
  by_cases hi : pi = i
  · have hsum : ∑ k : Fin m, realBeamsplitterMat m ℓ i k * (realBeamsplitterMat m ℓ)ᴴ k j =
        realBeamsplitterMat m ℓ i i * star (realBeamsplitterMat m ℓ j i) := by
      refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      rw [realBeamsplitterMat_apply_eq_zero ℓ hki (by rw [← hpi_def, hi]; exact hki), zero_mul]
    rw [hsum]
    have hii : realBeamsplitterMat m ℓ i i = 1 := by
      simp [realBeamsplitterMat, ← hpi_def, hi]
    rw [hii, one_mul]
    by_cases hij : i = j
    · subst hij; simp [hii]
    · rw [Matrix.one_apply_ne hij]
      have hne2 : i ≠ pj := by
        intro heq
        have : pi = j := by rw [hpi_def, heq, hpj]
        exact hij (hi.symm.trans this)
      rw [realBeamsplitterMat_apply_eq_zero ℓ hij hne2, star_zero]
  · have hsum := sum_pair_apply (a := i) (p := pi) hi
      (fun k => realBeamsplitterMat m ℓ i k * (realBeamsplitterMat m ℓ)ᴴ k j)
      (fun k hki hkp => by
        rw [realBeamsplitterMat_apply_eq_zero ℓ hki hkp, zero_mul])
    rw [hsum]
    by_cases hij : i = j
    · rw [← hij, Matrix.one_apply_eq]
      by_cases hlt : i < pi
      · have h1 : realBeamsplitterMat m ℓ i i = invSqrt2 := by
          simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
        have h2 : realBeamsplitterMat m ℓ i pi = invSqrt2 := by
          simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
        simp only [Matrix.conjTranspose_apply, h1, h2, invSqrt2_star, invSqrt2_mul_self]
        ring
      · have h1 : realBeamsplitterMat m ℓ i i = -invSqrt2 := by
          simp [realBeamsplitterMat, ← hpi_def, hi, hlt, Ne.symm hi]
        have h2 : realBeamsplitterMat m ℓ i pi = invSqrt2 := by
          simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
        simp only [Matrix.conjTranspose_apply, h1, h2, star_neg, invSqrt2_star, neg_mul_neg,
          invSqrt2_mul_self]
        ring
    · rw [Matrix.one_apply_ne hij]
      by_cases hjpi : j = pi
      · rw [hjpi]
        by_cases hlt : i < pi
        · have hnot : ¬ pi < i := not_lt.mpr hlt.le
          have h1 : realBeamsplitterMat m ℓ i i = invSqrt2 := by
            simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
          have h2 : realBeamsplitterMat m ℓ i pi = invSqrt2 := by
            simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
          have h3 : realBeamsplitterMat m ℓ pi i = invSqrt2 := by
            simp [realBeamsplitterMat, hpi, Ne.symm hi, hnot]
          have h4 : realBeamsplitterMat m ℓ pi pi = -invSqrt2 := by
            simp [realBeamsplitterMat, hpi, Ne.symm hi, hnot, hi]
          simp only [Matrix.conjTranspose_apply, h1, h2, h3, h4, star_neg, invSqrt2_star]
          ring
        · have hlt2 : pi < i := lt_of_le_of_ne (not_lt.mp hlt) hi
          have h1 : realBeamsplitterMat m ℓ i i = -invSqrt2 := by
            simp [realBeamsplitterMat, ← hpi_def, hi, hlt, Ne.symm hi]
          have h2 : realBeamsplitterMat m ℓ i pi = invSqrt2 := by
            simp [realBeamsplitterMat, ← hpi_def, hi, hlt]
          have h3 : realBeamsplitterMat m ℓ pi i = invSqrt2 := by
            simp [realBeamsplitterMat, hpi, Ne.symm hi, hlt2]
          have h4 : realBeamsplitterMat m ℓ pi pi = invSqrt2 := by
            simp [realBeamsplitterMat, hpi, Ne.symm hi, hlt2]
          simp only [Matrix.conjTranspose_apply, h1, h2, h3, h4, invSqrt2_star]
          ring
      · have hne1 : i ≠ pj := fun heq => hjpi (by rw [← hpj, ← heq, hpi_def])
        have hne2 : pi ≠ pj := fun heq => hij (by rw [← hpj, ← heq, hpi])
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
          realBeamsplitterMat_apply_eq_zero ℓ hij hne1,
          realBeamsplitterMat_apply_eq_zero ℓ (Ne.symm hjpi) hne2]
        simp

theorem imagBeamsplitterMat_mem_unitaryGroup (m : ℕ) (ℓ : Fin (matchingCount m)) :
    imagBeamsplitterMat m ℓ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply]
  set pi := matchingPartner m ℓ i with hpi_def
  set pj := matchingPartner m ℓ j with hpj_def
  have hpi : matchingPartner m ℓ pi = i := matchingPartner_involutive m ℓ i
  have hpj : matchingPartner m ℓ pj = j := matchingPartner_involutive m ℓ j
  by_cases hi : pi = i
  · have hsum : ∑ k : Fin m, imagBeamsplitterMat m ℓ i k * (imagBeamsplitterMat m ℓ)ᴴ k j =
        imagBeamsplitterMat m ℓ i i * star (imagBeamsplitterMat m ℓ j i) := by
      refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      rw [imagBeamsplitterMat_apply_eq_zero ℓ hki (by rw [← hpi_def, hi]; exact hki), zero_mul]
    rw [hsum]
    have hii : imagBeamsplitterMat m ℓ i i = 1 := by
      simp [imagBeamsplitterMat, ← hpi_def, hi]
    rw [hii, one_mul]
    by_cases hij : i = j
    · subst hij; simp [hii]
    · rw [Matrix.one_apply_ne hij]
      have hne2 : i ≠ pj := by
        intro heq
        have : pi = j := by rw [hpi_def, heq, hpj]
        exact hij (hi.symm.trans this)
      rw [imagBeamsplitterMat_apply_eq_zero ℓ hij hne2, star_zero]
  · have hsum := sum_pair_apply (a := i) (p := pi) hi
      (fun k => imagBeamsplitterMat m ℓ i k * (imagBeamsplitterMat m ℓ)ᴴ k j)
      (fun k hki hkp => by
        rw [imagBeamsplitterMat_apply_eq_zero ℓ hki hkp, zero_mul])
    rw [hsum]
    by_cases hij : i = j
    · rw [← hij, Matrix.one_apply_eq]
      by_cases hlt : i < pi
      · have h1 : imagBeamsplitterMat m ℓ i i = invSqrt2 := by
          simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
        have h2 : imagBeamsplitterMat m ℓ i pi = invSqrt2 * Complex.I := by
          simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
        simp only [Matrix.conjTranspose_apply, h1, h2, star_mul', invSqrt2_star,
          Complex.star_def, Complex.conj_I]
        calc _ = invSqrt2 * invSqrt2 + (invSqrt2 * invSqrt2) * (-(Complex.I * Complex.I)) := by ring
          _ = 1 / 2 + (1 / 2) * 1 := by rw [invSqrt2_mul_self, Complex.I_mul_I]; norm_num
          _ = 1 := by norm_num
      · have h1 : imagBeamsplitterMat m ℓ i i = -(invSqrt2 * Complex.I) := by
          simp [imagBeamsplitterMat, ← hpi_def, hi, hlt, Ne.symm hi]
        have h2 : imagBeamsplitterMat m ℓ i pi = invSqrt2 := by
          simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
        simp only [Matrix.conjTranspose_apply, h1, h2, star_neg, star_mul', invSqrt2_star,
          Complex.star_def, Complex.conj_I]
        calc _ = (invSqrt2 * invSqrt2) * (-(Complex.I * Complex.I)) + invSqrt2 * invSqrt2 := by ring
          _ = (1 / 2) * 1 + 1 / 2 := by rw [invSqrt2_mul_self, Complex.I_mul_I]; norm_num
          _ = 1 := by norm_num
    · rw [Matrix.one_apply_ne hij]
      by_cases hjpi : j = pi
      · rw [hjpi]
        by_cases hlt : i < pi
        · have hnot : ¬ pi < i := not_lt.mpr hlt.le
          have h1 : imagBeamsplitterMat m ℓ i i = invSqrt2 := by
            simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
          have h2 : imagBeamsplitterMat m ℓ i pi = invSqrt2 * Complex.I := by
            simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
          have h3 : imagBeamsplitterMat m ℓ pi i = invSqrt2 := by
            simp [imagBeamsplitterMat, hpi, Ne.symm hi, hnot]
          have h4 : imagBeamsplitterMat m ℓ pi pi = -(invSqrt2 * Complex.I) := by
            simp [imagBeamsplitterMat, hpi, Ne.symm hi, hnot, hi]
          simp only [Matrix.conjTranspose_apply, h1, h2, h3, h4, star_neg, star_mul',
            invSqrt2_star, Complex.star_def, Complex.conj_I]
          calc _ = invSqrt2 * invSqrt2 + (invSqrt2 * invSqrt2) * (Complex.I * Complex.I) := by ring
            _ = 1 / 2 + (1 / 2) * (-1) := by rw [invSqrt2_mul_self, Complex.I_mul_I]
            _ = 0 := by norm_num
        · have hlt2 : pi < i := lt_of_le_of_ne (not_lt.mp hlt) hi
          have h1 : imagBeamsplitterMat m ℓ i i = -(invSqrt2 * Complex.I) := by
            simp [imagBeamsplitterMat, ← hpi_def, hi, hlt, Ne.symm hi]
          have h2 : imagBeamsplitterMat m ℓ i pi = invSqrt2 := by
            simp [imagBeamsplitterMat, ← hpi_def, hi, hlt]
          have h3 : imagBeamsplitterMat m ℓ pi i = invSqrt2 * Complex.I := by
            simp [imagBeamsplitterMat, hpi, Ne.symm hi, hlt2]
          have h4 : imagBeamsplitterMat m ℓ pi pi = invSqrt2 := by
            simp [imagBeamsplitterMat, hpi, Ne.symm hi, hlt2]
          simp only [Matrix.conjTranspose_apply, h1, h2, h3, h4, star_mul', invSqrt2_star,
            Complex.star_def, Complex.conj_I]
          calc _ = (invSqrt2 * invSqrt2) * (Complex.I * Complex.I) + invSqrt2 * invSqrt2 := by ring
            _ = (1 / 2) * (-1) + 1 / 2 := by rw [invSqrt2_mul_self, Complex.I_mul_I]
            _ = 0 := by norm_num
      · have hne1 : i ≠ pj := fun heq => hjpi (by rw [← hpj, ← heq, hpi_def])
        have hne2 : pi ≠ pj := fun heq => hij (by rw [← hpj, ← heq, hpi])
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
          imagBeamsplitterMat_apply_eq_zero ℓ hij hne1,
          imagBeamsplitterMat_apply_eq_zero ℓ (Ne.symm hjpi) hne2]
        simp

/-- Real beamsplitter unitary in `Matrix.unitaryGroup (Fin m) ℂ`. -/
noncomputable def realBeamsplitterUnitary (m : ℕ) (ℓ : Fin (matchingCount m)) :
    Matrix.unitaryGroup (Fin m) ℂ :=
  ⟨realBeamsplitterMat m ℓ, realBeamsplitterMat_mem_unitaryGroup m ℓ⟩

/-- Imaginary beamsplitter unitary in `Matrix.unitaryGroup (Fin m) ℂ`. -/
noncomputable def imagBeamsplitterUnitary (m : ℕ) (ℓ : Fin (matchingCount m)) :
    Matrix.unitaryGroup (Fin m) ℂ :=
  ⟨imagBeamsplitterMat m ℓ, imagBeamsplitterMat_mem_unitaryGroup m ℓ⟩

@[simp]
theorem realBeamsplitterUnitary_coe (m : ℕ) (ℓ : Fin (matchingCount m)) :
    (realBeamsplitterUnitary m ℓ : Matrix (Fin m) (Fin m) ℂ) = realBeamsplitterMat m ℓ := by rfl

@[simp]
theorem imagBeamsplitterUnitary_coe (m : ℕ) (ℓ : Fin (matchingCount m)) :
    (imagBeamsplitterUnitary m ℓ : Matrix (Fin m) (Fin m) ℂ) = imagBeamsplitterMat m ℓ := by rfl

/-! ### Exact diagonal action of beamsplitters on Hermitian matrices (`main.tex:691, 700`) -/

private theorem conj_diag_two_support {m : ℕ} {V H : Matrix (Fin m) (Fin m) ℂ}
    {r a b : Fin m} (hab : a ≠ b) (hsupp : ∀ k, k ≠ a → k ≠ b → V r k = 0) :
    (V * H * Vᴴ) r r =
      V r a * H a a * star (V r a) + V r a * H a b * star (V r b) +
      V r b * H b a * star (V r a) + V r b * H b b * star (V r b) := by
  rw [Matrix.mul_apply]
  have houter := sum_pair_apply (a := a) (p := b) hab.symm
    (fun k => (V * H) r k * Vᴴ k r)
    (fun k hka hkb => by simp [Matrix.conjTranspose_apply, hsupp k hka hkb])
  rw [houter]
  have hVH : ∀ t : Fin m, (V * H) r t = V r a * H a t + V r b * H b t := fun t => by
    rw [Matrix.mul_apply]
    exact sum_pair_apply (a := a) (p := b) hab.symm (fun k => V r k * H k t)
      (fun k hka hkb => by simp [hsupp k hka hkb])
  rw [hVH a, hVH b]
  simp only [Matrix.conjTranspose_apply]
  ring

/-- Real beamsplitter action on the lower index `i < j` of a matched pair (`main.tex:691`):
`((V_Re H V_Reᴴ) i i).re = ((H i i).re + (H j j).re + 2 * (H i j).re) / 2`. -/
theorem realBeamsplitter_conj_diag_lt {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    ((realBeamsplitterMat m ℓ * H * (realBeamsplitterMat m ℓ)ᴴ) i i).re =
      ((H i i).re + (H j j).re + 2 * (H i j).re) / 2 := by
  have hne : i ≠ j := ne_of_lt hij
  have hsupp : ∀ k, k ≠ i → k ≠ j → realBeamsplitterMat m ℓ i k = 0 := fun k hki hkj =>
    realBeamsplitterMat_apply_eq_zero ℓ hki (by rw [hmatch]; exact hkj)
  rw [conj_diag_two_support hne hsupp]
  have h1 : realBeamsplitterMat m ℓ i i = invSqrt2 := by
    simp [realBeamsplitterMat, hmatch, Ne.symm hne, hij]
  have h2 : realBeamsplitterMat m ℓ i j = invSqrt2 := by
    simp [realBeamsplitterMat, hmatch, Ne.symm hne, hij]
  have hji : H j i = star (H i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  rw [h1, h2, invSqrt2_star, hji]
  have hcomb :
      invSqrt2 * H i i * invSqrt2 + invSqrt2 * H i j * invSqrt2 +
      invSqrt2 * star (H i j) * invSqrt2 + invSqrt2 * H j j * invSqrt2 =
      (1 / 2 : ℂ) * (H i i + H j j + (H i j + star (H i j))) := by
    calc _ = (invSqrt2 * invSqrt2) * (H i i + H j j + (H i j + star (H i j))) := by ring
      _ = (1 / 2 : ℂ) * (H i i + H j j + (H i j + star (H i j))) := by rw [invSqrt2_mul_self]
  rw [hcomb]
  simp only [one_div, Complex.star_def, Complex.add_conj, Complex.mul_re, Complex.inv_re,
    Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, Complex.add_re,
    Complex.ofReal_re]
  ring

/-- Real beamsplitter action on the upper index `j > i` of a matched pair:
`((V_Re H V_Reᴴ) j j).re = ((H i i).re + (H j j).re - 2 * (H i j).re) / 2`. -/
theorem realBeamsplitter_conj_diag_gt {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    ((realBeamsplitterMat m ℓ * H * (realBeamsplitterMat m ℓ)ᴴ) j j).re =
      ((H i i).re + (H j j).re - 2 * (H i j).re) / 2 := by
  have hne : i ≠ j := ne_of_lt hij
  have hmatch' : matchingPartner m ℓ j = i := by
    rw [← hmatch, matchingPartner_involutive]
  have hnot : ¬ j < i := not_lt.mpr hij.le
  have hsupp : ∀ k, k ≠ i → k ≠ j → realBeamsplitterMat m ℓ j k = 0 := fun k hki hkj =>
    realBeamsplitterMat_apply_eq_zero ℓ hkj (by rw [hmatch']; exact hki)
  rw [conj_diag_two_support hne hsupp]
  have h1 : realBeamsplitterMat m ℓ j i = invSqrt2 := by
    simp [realBeamsplitterMat, hmatch', hne, hnot]
  have h2 : realBeamsplitterMat m ℓ j j = -invSqrt2 := by
    simp [realBeamsplitterMat, hmatch', hne, hnot, Ne.symm hne]
  have hji : H j i = star (H i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  rw [h1, h2, star_neg, invSqrt2_star, hji]
  have hcomb :
      invSqrt2 * H i i * invSqrt2 + invSqrt2 * H i j * -invSqrt2 +
      -invSqrt2 * star (H i j) * invSqrt2 + -invSqrt2 * H j j * -invSqrt2 =
      (1 / 2 : ℂ) * (H i i + H j j - (H i j + star (H i j))) := by
    calc _ = (invSqrt2 * invSqrt2) * (H i i + H j j - (H i j + star (H i j))) := by ring
      _ = (1 / 2 : ℂ) * (H i i + H j j - (H i j + star (H i j))) := by rw [invSqrt2_mul_self]
  rw [hcomb]
  simp only [one_div, Complex.star_def, Complex.add_conj, Complex.mul_re, Complex.inv_re,
    Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re]
  ring

/-- Paired-difference real-part recovery:
`(((V_Re H V_Reᴴ) i i).re - ((V_Re H V_Reᴴ) j j).re) / 2 = (H i j).re`. -/
theorem realBeamsplitter_paired_diff {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    (((realBeamsplitterMat m ℓ * H * (realBeamsplitterMat m ℓ)ᴴ) i i).re -
      ((realBeamsplitterMat m ℓ * H * (realBeamsplitterMat m ℓ)ᴴ) j j).re) / 2 =
      (H i j).re := by
  rw [realBeamsplitter_conj_diag_lt hH ℓ hij hmatch,
    realBeamsplitter_conj_diag_gt hH ℓ hij hmatch]
  ring

/-- Imaginary beamsplitter action on the lower index `i < j` of a matched pair (`main.tex:700`):
`((V_Im H V_Imᴴ) i i).re = ((H i i).re + (H j j).re + 2 * (H i j).im) / 2`. -/
theorem imagBeamsplitter_conj_diag_lt {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    ((imagBeamsplitterMat m ℓ * H * (imagBeamsplitterMat m ℓ)ᴴ) i i).re =
      ((H i i).re + (H j j).re + 2 * (H i j).im) / 2 := by
  have hne : i ≠ j := ne_of_lt hij
  have hsupp : ∀ k, k ≠ i → k ≠ j → imagBeamsplitterMat m ℓ i k = 0 := fun k hki hkj =>
    imagBeamsplitterMat_apply_eq_zero ℓ hki (by rw [hmatch]; exact hkj)
  rw [conj_diag_two_support hne hsupp]
  have h1 : imagBeamsplitterMat m ℓ i i = invSqrt2 := by
    simp [imagBeamsplitterMat, hmatch, Ne.symm hne, hij]
  have h2 : imagBeamsplitterMat m ℓ i j = invSqrt2 * Complex.I := by
    simp [imagBeamsplitterMat, hmatch, Ne.symm hne, hij]
  have hji : H j i = star (H i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  rw [h1, h2, star_mul', invSqrt2_star, Complex.star_def, Complex.conj_I, hji]
  have hcomb :
      invSqrt2 * H i i * invSqrt2 + invSqrt2 * H i j * (invSqrt2 * -Complex.I) +
      invSqrt2 * Complex.I * star (H i j) * invSqrt2 +
      invSqrt2 * Complex.I * H j j * (invSqrt2 * -Complex.I) =
      (1 / 2 : ℂ) * (H i i + H j j + Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by
    rw [Complex.star_def]
    calc _ = (invSqrt2 * invSqrt2) *
          (H i i + H j j * (-(Complex.I * Complex.I)) +
            Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by ring
      _ = (1 / 2 : ℂ) * (H i i + H j j + Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by
          rw [invSqrt2_mul_self, Complex.I_mul_I]; ring
  rw [hcomb]
  simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.conj_im]
  ring

/-- Imaginary beamsplitter action on the upper index `j > i` of a matched pair:
`((V_Im H V_Imᴴ) j j).re = ((H i i).re + (H j j).re - 2 * (H i j).im) / 2`. -/
theorem imagBeamsplitter_conj_diag_gt {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    ((imagBeamsplitterMat m ℓ * H * (imagBeamsplitterMat m ℓ)ᴴ) j j).re =
      ((H i i).re + (H j j).re - 2 * (H i j).im) / 2 := by
  have hne : i ≠ j := ne_of_lt hij
  have hmatch' : matchingPartner m ℓ j = i := by
    rw [← hmatch, matchingPartner_involutive]
  have hnot : ¬ j < i := not_lt.mpr hij.le
  have hsupp : ∀ k, k ≠ i → k ≠ j → imagBeamsplitterMat m ℓ j k = 0 := fun k hki hkj =>
    imagBeamsplitterMat_apply_eq_zero ℓ hkj (by rw [hmatch']; exact hki)
  rw [conj_diag_two_support hne hsupp]
  have h1 : imagBeamsplitterMat m ℓ j i = invSqrt2 := by
    simp [imagBeamsplitterMat, hmatch', hne, hnot]
  have h2 : imagBeamsplitterMat m ℓ j j = -(invSqrt2 * Complex.I) := by
    simp [imagBeamsplitterMat, hmatch', hne, hnot, Ne.symm hne]
  have hji : H j i = star (H i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  rw [h1, h2, star_neg, star_mul', invSqrt2_star, Complex.star_def, Complex.conj_I, hji]
  have hcomb :
      invSqrt2 * H i i * invSqrt2 + invSqrt2 * H i j * -(invSqrt2 * -Complex.I) +
      -(invSqrt2 * Complex.I) * star (H i j) * invSqrt2 +
      -(invSqrt2 * Complex.I) * H j j * -(invSqrt2 * -Complex.I) =
      (1 / 2 : ℂ) * (H i i + H j j - Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by
    rw [Complex.star_def]
    calc _ = (invSqrt2 * invSqrt2) *
          (H i i + H j j * (-(Complex.I * Complex.I)) -
            Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by ring
      _ = (1 / 2 : ℂ) * (H i i + H j j - Complex.I * ((starRingEnd ℂ) (H i j) - H i j)) := by
          rw [invSqrt2_mul_self, Complex.I_mul_I]; ring
  rw [hcomb]
  simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat, Complex.sub_re, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.conj_im]
  ring

/-- Paired-difference imaginary-part recovery:
`(((V_Im H V_Imᴴ) i i).re - ((V_Im H V_Imᴴ) j j).re) / 2 = (H i j).im`. -/
theorem imagBeamsplitter_paired_diff {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (ℓ : Fin (matchingCount m)) {i j : Fin m}
    (hij : i < j) (hmatch : matchingPartner m ℓ i = j) :
    (((imagBeamsplitterMat m ℓ * H * (imagBeamsplitterMat m ℓ)ᴴ) i i).re -
      ((imagBeamsplitterMat m ℓ * H * (imagBeamsplitterMat m ℓ)ᴴ) j j).re) / 2 =
      (H i j).im := by
  rw [imagBeamsplitter_conj_diag_lt hH ℓ hij hmatch,
    imagBeamsplitter_conj_diag_gt hH ℓ hij hmatch]
  ring

/-! ### Measurement basis index type (`1 + 2 * matchingCount m ≤ 2 * m + 1` bases) -/

/-- Index type for the `O(m)` measurement bases of Algorithm 1: the standard basis plus real and
imaginary beamsplitter bases for each matching round. -/
inductive BasisIdx (m : ℕ) : Type
  | std : BasisIdx m
  | realPair (ℓ : Fin (matchingCount m)) : BasisIdx m
  | imagPair (ℓ : Fin (matchingCount m)) : BasisIdx m
  deriving DecidableEq

/-- Equivalence between `BasisIdx m` and `Unit ⊕ Fin (matchingCount m) ⊕ Fin (matchingCount m)`. -/
def basisIdxEquiv (m : ℕ) :
    BasisIdx m ≃ Unit ⊕ Fin (matchingCount m) ⊕ Fin (matchingCount m) where
  toFun
    | .std => Sum.inl ()
    | .realPair ℓ => Sum.inr (Sum.inl ℓ)
    | .imagPair ℓ => Sum.inr (Sum.inr ℓ)
  invFun
    | Sum.inl () => .std
    | Sum.inr (Sum.inl ℓ) => .realPair ℓ
    | Sum.inr (Sum.inr ℓ) => .imagPair ℓ
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (ℓ | ℓ) <;> rfl

instance instFintypeBasisIdx (m : ℕ) : Fintype (BasisIdx m) :=
  Fintype.ofEquiv _ (basisIdxEquiv m).symm

/-- Exact number of measurement bases: `1 + 2 * matchingCount m`. -/
theorem card_basisIdx (m : ℕ) : Fintype.card (BasisIdx m) = 1 + 2 * matchingCount m := by
  rw [Fintype.card_congr (basisIdxEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Linear bound on the number of measurement bases: `Fintype.card (BasisIdx m) ≤ 2 * m + 1`. -/
theorem card_basisIdx_le (m : ℕ) : Fintype.card (BasisIdx m) ≤ 2 * m + 1 := by
  rw [card_basisIdx]
  have := matchingCount_le m
  omega

/-- Unitary operator corresponding to measurement basis `b : BasisIdx m`. -/
noncomputable def basisUnitary (m : ℕ) : BasisIdx m → Matrix.unitaryGroup (Fin m) ℂ
  | .std => 1
  | .realPair ℓ => realBeamsplitterUnitary m ℓ
  | .imagPair ℓ => imagBeamsplitterUnitary m ℓ

@[simp]
theorem basisUnitary_std (m : ℕ) : basisUnitary m .std = 1 := by rfl

@[simp]
theorem basisUnitary_realPair (m : ℕ) (ℓ : Fin (matchingCount m)) :
    basisUnitary m (.realPair ℓ) = realBeamsplitterUnitary m ℓ := by rfl

@[simp]
theorem basisUnitary_imagPair (m : ℕ) (ℓ : Fin (matchingCount m)) :
    basisUnitary m (.imagPair ℓ) = imagBeamsplitterUnitary m ℓ := by rfl

end Papers.arxiv_2102_10458
