module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01740.DefectExpansion

import Mathlib.Tactic.Ring

/-!
# Circulant Permanents with a Band of Three Diagonals (`k = 3`)

Formalization of Section 6 and the Appendix of Kocharovsky, Kocharovsky, Martyanov, and Tarasov,
*Exact recursive calculation of circulant permanents: A band of different diagonals inside a
uniform matrix* (`arXiv:2109.01740v1`).

## Main declarations

* `diag3Tuple`, `C3`, `A3`, `B3`, `APrime3`, `R3`, `C3ColOne`, `A3ColOne`, `A3ColTwo`, `A3ColLast`,
  `B3ColOne`, `B3ColLast`, `A3Sum`, `B3Sum`: shorthand permanents and defect sums for `k = 3`.
* `B3_star`, `B3Sum_star`, `C3ColOne_star`, `B3ColLast_eq_B3ColOne_star`: invariance identities
  under `(*)`-conjugation `(c₀, c₁, c₂) ↦ (c₂, c₁, c₀)` (Remark 3.1).
* `aPrime3_eq`, `r3_eq`, `a3_laplace_row_zero`, `r3_laplace_row_zero`, `a3_eq_c3`,
  `a3Col_eq_c3Col`, `a3Col_eq_c3Col_expanded`, `b3_eq_shiftedBandCirc`,
  `b3Col_eq_shiftedBandCircCol`, `c3ColOne_eq_r3`, `c3ColOne_eq_b3`, `a3ColOne_eq`,
  `a3ColOne_eq_b3ColLast`, `b3ColOne_eq`, `a3ColLast_eq`: auxiliary defect expansions and Laplace
  identities (``..``).
* `c3_formula_k3`, `rea_eq`, `reb_eq`, `rea_colTwo_eq`, `rea_sum_eq`, `reb_sum_eq`, `rec_eq`:
  Main Theorem (``, ``..``) giving `C_n` and the closed
  recurrence system for `n ≥ 7`.
* `rea_star_eq`, `rea_sum_star_eq`, `rea_colTwo_star_eq`: Appendix `(*)`-conjugated recurrence
  equations (``, ``, ``).

## Source correspondence

Corresponds to `main.tex`, Section 6 (lines 385–529) and Appendix
(lines 599–619):
* ``: `c3_formula_k3`.
* ``, ``, ``, ``, ``,
  ``: `rea_eq`, `reb_eq`, `rea_sum_eq`, `reb_sum_eq`, `rec_eq`, `rea_colTwo_eq`.
* Remark 3.1: `B3_star`, `B3Sum_star`, `C3ColOne_star`, `B3ColLast_eq_B3ColOne_star`.
* ``, ``: `aPrime3_eq`, `r3_eq`.
* ``, ``: `a3_laplace_row_zero`, `r3_laplace_row_zero`.
* ``, ``: `a3_eq_c3`, `a3Col_eq_c3Col`, `a3Col_eq_c3Col_expanded`.
* ``, ``: `b3_eq_shiftedBandCirc`,
  `b3Col_eq_shiftedBandCircCol`.
* ``: `c3ColOne_eq_r3`, `c3ColOne_eq_b3`.
* ``: `a3ColOne_eq`, `a3ColOne_eq_b3ColLast`, `b3ColOne_eq`, `a3ColLast_eq`.
* Appendix ``, ``, ``: `rea_star_eq`,
  `rea_sum_star_eq`, `rea_colTwo_star_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### Shorthand definitions for `k = 3` -/

section ShorthandK3
/-- Three-parameter diagonal band tuple `![c₀, c₁, c₂] : Fin 3 → R`. -/
@[expose] def diag3Tuple {R : Type*} (c₀ c₁ c₂ : R) : Fin 3 → R := ![c₀, c₁, c₂]
theorem diag3Tuple_def {R : Type*} (c₀ c₁ c₂ : R) : diag3Tuple c₀ c₁ c₂ = ![c₀, c₁, c₂] := rfl
@[simp] theorem starTuple_diag3Tuple {R : Type*} (c₀ c₁ c₂ : R) :
    starTuple (diag3Tuple c₀ c₁ c₂) = diag3Tuple c₂ c₁ c₀ := by ext i; fin_cases i <;> rfl
/-- Permanent `C_n = per Circ(c₀, c₁, c₂, 1, ..., 1)` for `k = 3` (``). -/
@[expose] def C3 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (bandCirc (n := n) (diag3Tuple c₀ c₁ c₂))
theorem C3_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    C3 n c₀ c₁ c₂ = perm (bandCirc (n := n) (diag3Tuple c₀ c₁ c₂)) := rfl
/-- Permanent `A_n` of the lower-left truncated `k = 3` band matrix (``). -/
@[expose] def A3 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (matA (n := n) (diag3Tuple c₀ c₁ c₂))
theorem A3_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    A3 n c₀ c₁ c₂ = perm (matA (n := n) (diag3Tuple c₀ c₁ c₂)) := rfl
/-- Permanent `B_n` of the corner-truncated shifted `k = 3` band matrix (``). -/
@[expose] def B3 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (matB (n := n) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂))
theorem B3_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    B3 n c₀ c₁ c₂ = perm (matB (n := n) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) := rfl
/-- Permanent `A'_n` of the auxiliary matrix `A'` for `k = 3` (``). -/
@[expose] def APrime3 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (matAPrime (n := n) (diag3Tuple c₀ c₁ c₂))
theorem APrime3_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    APrime3 n c₀ c₁ c₂ = perm (matAPrime (n := n) (diag3Tuple c₀ c₁ c₂)) := rfl
/-- Permanent `R_n` of the auxiliary matrix `R` for `k = 3` (``). -/
@[expose] def R3 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (matR (n := n) (diag3Tuple c₀ c₁ c₂))
theorem R3_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    R3 n c₀ c₁ c₂ = perm (matR (n := n) (diag3Tuple c₀ c₁ c₂)) := rfl
/-- Permanent `C^{(1)}_{n+1}` of `(n + 1) × (n + 1)` `bandCirc` with column `0` set to `1`. -/
@[expose] def C3ColOne {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (colOnes (bandCirc (n := n + 1) (diag3Tuple c₀ c₁ c₂)) 0)
theorem C3ColOne_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    C3ColOne n c₀ c₁ c₂ = perm (colOnes (bandCirc (n := n + 1) (diag3Tuple c₀ c₁ c₂)) 0) := rfl
/-- Permanent `A^{(1)}_{n+1}` of `(n + 1) × (n + 1)` `matA` with column `0` set to `1`. -/
@[expose] def A3ColOne {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) 0)
theorem A3ColOne_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    A3ColOne n c₀ c₁ c₂ = perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) 0) := rfl
/-- Permanent `A^{(2)}_{n+1}` of `(n + 1) × (n + 1)` `matA` with column `1` set to `1`
(`0` if `n = 0`). -/
@[expose] def A3ColTwo {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  if hn : 2 ≤ n + 1 then
    perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) ⟨1, by omega⟩) else 0
theorem A3ColTwo_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    A3ColTwo n c₀ c₁ c₂ = if hn : 2 ≤ n + 1 then
      perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) ⟨1, by omega⟩) else 0 := rfl
/-- Permanent `A^{(n+1)}_{n+1}` of `(n + 1) × (n + 1)` `matA` with its last column set to `1`. -/
@[expose] def A3ColLast {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) (Fin.last n))
theorem A3ColLast_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    A3ColLast n c₀ c₁ c₂ =
      perm (colOnes (matA (n := n + 1) (diag3Tuple c₀ c₁ c₂)) (Fin.last n)) := rfl
/-- Permanent `B^{(1)}_{n+1}` of `(n + 1) × (n + 1)` `matB` with column `0` set to `1`. -/
@[expose] def B3ColOne {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (colOnes (matB (n := n + 1) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) 0)
theorem B3ColOne_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    B3ColOne n c₀ c₁ c₂ =
      perm (colOnes (matB (n := n + 1) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) 0) := rfl
/-- Permanent `B^{(n+1)}_{n+1}` of `(n + 1) × (n + 1)` `matB` with its last column set to `1`. -/
@[expose] def B3ColLast {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  perm (colOnes (matB (n := n + 1) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) (Fin.last n))
theorem B3ColLast_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    B3ColLast n c₀ c₁ c₂ = perm (colOnes
      (matB (n := n + 1) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) (Fin.last n)) := rfl
/-- Defect sum `A_{(n)} = ∑_{l=1}^{n-1} A^{(l)}_{n-1}` for `k = 3` (``). -/
@[expose] def A3Sum {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  sumColOnes (fun m ↦ matA (n := m) (diag3Tuple c₀ c₁ c₂)) n
theorem A3Sum_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    A3Sum n c₀ c₁ c₂ = sumColOnes (fun m ↦ matA (n := m) (diag3Tuple c₀ c₁ c₂)) n := rfl
/-- Defect sum `B_{(n)} = ∑_{l=1}^{n-1} B^{(l)}_{n-1}` for `k = 3` (``). -/
@[expose] def B3Sum {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) : R :=
  sumColOnes (fun m ↦ matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) n
theorem B3Sum_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    B3Sum n c₀ c₁ c₂ =
      sumColOnes (fun m ↦ matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) n := rfl
end ShorthandK3

/-! ### Remark 3.1: Invariance under `(*)`-conjugation -/
section StarSymmetries
/-- Invariance of `B_n` under `(*)`-conjugation for `k = 3` and `3 ≤ n` (`B(*)_n = B_n`,
Remark 3.1). -/
theorem B3_star {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    B3 n c₂ c₁ c₀ = B3 n c₀ c₁ c₂ := by
  rw [B3_def, ← starTuple_diag3Tuple c₀ c₁ c₂, perm_matB_star_k3 hn, ← B3_def]

/-- Invariance of `B_{(n)}` under `(*)`-conjugation for `k = 3` and `4 ≤ n`
(`B(*)_{(n)} = B_{(n)}`, Remark 3.1). -/
theorem B3Sum_star {R : Type*} [CommSemiring R] {n : ℕ} (hn : 4 ≤ n) (c₀ c₁ c₂ : R) :
    B3Sum n c₂ c₁ c₀ = B3Sum n c₀ c₁ c₂ := by
  have h := perm_sumColOnes_matB_star_k3 hn (diag3Tuple c₀ c₁ c₂)
  rw [starTuple_diag3Tuple] at h; rw [B3Sum_def, B3Sum_def, sumColOnes_def, sumColOnes_def]
  simp only [sumColOnes_def, dite_eq_left (show 3 ≤ n - 1 by omega)] at h; exact h

/-- Invariance of `C^{(1)}_n` under `(*)`-conjugation for `k = 3` and `3 ≤ n`
(`C(*)^{(1)}_n = C^{(1)}_n`, Remark 3.1). -/
theorem C3ColOne_star {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    C3ColOne (n - 1) c₂ c₁ c₀ = C3ColOne (n - 1) c₀ c₁ c₂ := by
  have hlen : n - 1 + 1 = n := by omega
  rw [C3ColOne_def, C3ColOne_def]; revert hlen; generalize n - 1 = m; rintro rfl
  rw [← starTuple_diag3Tuple c₀ c₁ c₂, perm_colOnes_bandCirc_star hn]

/-- Symmetry `B^{(n)}_n(c₀, c₁, c₂) = B^{(1)}_n(c₂, c₁, c₀)` for `3 ≤ n` (``). -/
theorem B3ColLast_eq_B3ColOne_star {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n)
    (c₀ c₁ c₂ : R) : B3ColLast (n - 1) c₀ c₁ c₂ = B3ColOne (n - 1) c₂ c₁ c₀ := by
  have hlen : n - 1 + 1 = n := by omega
  rw [B3ColLast_def, B3ColOne_def]; revert hlen; generalize n - 1 = m; rintro rfl
  rw [← starTuple_diag3Tuple c₀ c₁ c₂, ← perm_reindex Fin.revPerm]
  congr 1; ext i j; simp only [colOnes_def, Matrix.updateCol_apply, Matrix.submatrix_apply,
    Fin.revPerm_apply, matB_star_k3 hn]
  have h0 : (j = 0) ↔ (Fin.rev j = Fin.last m) := by
    simp only [Fin.ext_iff, Fin.val_rev, Fin.val_zero, Fin.val_last]; have := j.isLt; omega
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left (h0.1 hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj (h0.2 h))]
end StarSymmetries

/-! ### Private matrix-minor and permutation helpers -/
section Helpers
private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : a.1 ≠ b.1 := fun e ↦ h (Fin.ext e)
private lemma fin_rev_val {m : ℕ} (x : Fin m) : (Fin.rev x).1 = m - 1 - x.1 := by
  rw [Fin.val_rev]; omega
private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).1 = if b.1 ≤ a.1 then a.1 - b.1 else n + a.1 - b.1 := by
  have := a.isLt; have := b.isLt; rw [Fin.val_sub]; split_ifs
  · rw [show n - b.1 + a.1 = a.1 - b.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
private lemma fin_add_val {n : ℕ} (a b : Fin n) :
    (a + b).1 = if a.1 + b.1 < n then a.1 + b.1 else a.1 + b.1 - n := by
  have := a.isLt; have := b.isLt; rw [Fin.val_add]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (not_lt.1 hlt), Nat.mod_eq_of_lt (by omega)]
private lemma fin_zero_sub_val {n : ℕ} [NeZero n] (p : Fin n) (hp : p.1 ≠ 0) :
    ((0 : Fin n) - p).1 = n - p.1 := by
  have h := fin_sub_val (0 : Fin n) p
  simp only [Fin.val_zero, Nat.add_zero, Nat.zero_sub] at h; split_ifs at h <;> omega
private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp [Fin.val_succ]
private lemma shiftedBandCirc_apply_topRight {R : Type*} [One R] {m : ℕ} (hm : 1 ≤ m)
    (c : Fin 3 → R) :
    shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c 0 (Fin.last (m + 1)) = c 0 := by
  rw [shiftedBandCirc_apply, shiftedBandRow_last (by decide : 1 ≤ 3) (by omega) c
    (by simp [Fin.val_last])]; rfl
private lemma shiftedBandCirc_apply_botLeft {R : Type*} [One R] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin 3 → R) :
    shiftedBandCirc (n := m + 1) (by decide : 1 ≤ 3) c (Fin.last m) 0 = c 2 := by
  have hsub : ((0 : Fin (m + 1)) - Fin.last m).1 = 1 := by
    rw [fin_zero_sub_val _ (by simp only [Fin.val_last]; omega), Fin.val_last]; omega
  rw [shiftedBandCirc_apply, shiftedBandRow_of_lt (by decide : 1 ≤ 3) c (by rw [hsub]; omega)]
  exact congrArg c (Fin.ext (by change _ + 1 = 2; omega))
private lemma bandCirc_k3_corners {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    bandCirc (n := m + 2) c (Fin.last (m + 1)) 0 = c 1 ∧
    bandCirc (n := m + 2) c (Fin.last (m + 1)) ⟨1, by omega⟩ = c 2 ∧
    bandCirc (n := m + 2) c ⟨m, by omega⟩ 0 = c 2 := by
  have hL : (Fin.last (m + 1)).1 = m + 1 := Fin.val_last (m + 1)
  have h1 : ((0 : Fin (m + 2)) - Fin.last (m + 1)).1 = 1 := by
    rw [fin_zero_sub_val _ (by rw [hL]; omega), hL]; omega
  have h2 : ((⟨1, by omega⟩ : Fin (m + 2)) - Fin.last (m + 1)).1 = 2 := by
    have h := fin_sub_val (⟨1, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
    rw [hL] at h; rw [h, ite_eq_right (by change ¬ m + 1 ≤ 1; omega)]
    change m + 2 + 1 - (m + 1) = 2; omega
  have h3 : ((0 : Fin (m + 2)) - ⟨m, by omega⟩).1 = 2 := by
    rw [fin_zero_sub_val _ (by dsimp; omega)]; dsimp; omega
  exact ⟨by rw [bandCirc_apply, bandRow_of_lt c (by rw [h1]; omega)]; exact congrArg c (Fin.ext h1),
    by rw [bandCirc_apply, bandRow_of_lt c (by rw [h2]; omega)]; exact congrArg c (Fin.ext h2),
    by rw [bandCirc_apply, bandRow_of_lt c (by rw [h3]; omega)]; exact congrArg c (Fin.ext h3)⟩
private lemma delIdx_zero_pos {m : ℕ} (q : Fin (m + 2)) (hq : q.1 ≠ 0) :
    delIdx (0 : Fin (m + 2)) q = ⟨q.1 - 1, by omega⟩ := by
  ext; rw [delIdx_def, dite_eq_left (by simp only [Fin.val_zero]; omega)]
private lemma delIdx_last_lt {m : ℕ} (q : Fin (m + 2)) (hq : q.1 < m + 1) :
    delIdx (Fin.last (m + 1)) q = ⟨q.1, by omega⟩ := by
  ext; rw [delIdx_def, dite_eq_right (by simp only [Fin.val_last]; omega), dite_eq_left hq]
private lemma delIdx_one_gt {m : ℕ} (q : Fin (m + 2)) (hq : 2 ≤ q.1) :
    delIdx (⟨1, by omega⟩ : Fin (m + 2)) q = ⟨q.1 - 1, by omega⟩ := by
  ext; rw [delIdx_def, dite_eq_left (by change 1 < q.1; omega)]
private lemma entry_three_eq {R : Type*} (x₀ x₁ x₂ x₃ : R) {P₀ P₁ P₂ Q₀ Q₁ Q₂ : Prop}
    [Decidable P₀] [Decidable P₁] [Decidable P₂] [Decidable Q₀] [Decidable Q₁] [Decidable Q₂]
    (h0 : P₀ ↔ Q₀) (h1 : P₁ ↔ Q₁) (h2 : P₂ ↔ Q₂) :
    (if P₀ then x₀ else if P₁ then x₁ else if P₂ then x₂ else x₃) =
      (if Q₀ then x₀ else if Q₁ then x₁ else if Q₂ then x₂ else x₃) := by
  by_cases a : P₀ <;> [rw [ite_eq_left a, ite_eq_left (h0.1 a)];
    (rw [ite_eq_right a, ite_eq_right (mt h0.2 a)]; by_cases b : P₁ <;>
      [rw [ite_eq_left b, ite_eq_left (h1.1 b)];
        (rw [ite_eq_right b, ite_eq_right (mt h1.2 b)]; by_cases d : P₂ <;>
          [rw [ite_eq_left d, ite_eq_left (h2.1 d)];
            rw [ite_eq_right d, ite_eq_right (mt h2.2 d)]])])]
private lemma entry_three_rev {R : Type*} (x₀ x₁ x₂ x₃ : R) {P₀ P₁ P₂ Q₀ Q₁ Q₂ : Prop}
    [Decidable P₀] [Decidable P₁] [Decidable P₂] [Decidable Q₀] [Decidable Q₁] [Decidable Q₂]
    (hq01 : ¬ (Q₀ ∧ Q₁)) (hq02 : ¬ (Q₀ ∧ Q₂)) (hq12 : ¬ (Q₁ ∧ Q₂))
    (h0 : P₀ ↔ Q₂) (h1 : P₁ ↔ Q₁) (h2 : P₂ ↔ Q₀) :
    (if P₀ then x₀ else if P₁ then x₁ else if P₂ then x₂ else x₃) =
      (if Q₀ then x₂ else if Q₁ then x₁ else if Q₂ then x₀ else x₃) := by
  by_cases a : P₀
  · have q2 := h0.1 a; rw [ite_eq_left a, ite_eq_right fun q ↦ hq02 ⟨q, q2⟩,
      ite_eq_right fun q ↦ hq12 ⟨q, q2⟩, ite_eq_left q2]
  · rw [ite_eq_right a]; by_cases b : P₁
    · have q1 := h1.1 b; rw [ite_eq_left b, ite_eq_right fun q ↦ hq01 ⟨q, q1⟩, ite_eq_left q1]
    · rw [ite_eq_right b]; by_cases d : P₂
      · rw [ite_eq_left d, ite_eq_left (h2.1 d)]
      · rw [ite_eq_right d, ite_eq_right (mt h2.2 d), ite_eq_right (mt h1.2 b),
          ite_eq_right (mt h0.2 a)]
private lemma bandRow_k3_ite {R : Type*} [One R] {m : ℕ} (c : Fin 3 → R) (d : Fin m) :
    bandRow (n := m) c d =
      if d.1 = 0 then c 0 else if d.1 = 1 then c 1 else if d.1 = 2 then c 2 else 1 := by
  rw [bandRow_def]; by_cases hlt : d.1 < 3
  · rw [dite_eq_left hlt]; rcases show d.1 = 0 ∨ d.1 = 1 ∨ d.1 = 2 by omega with h | h | h <;>
      simp [h]
  · simp [hlt, show d.1 ≠ 0 by omega, show d.1 ≠ 1 by omega, show d.1 ≠ 2 by omega]
private lemma bandCirc_eq_ite {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R)
    (r col : Fin m) :
    bandCirc (n := m) c r col =
      if col.1 = r.1 then c 0
      else if col.1 = r.1 + 1 ∨ (r.1 = m - 1 ∧ col.1 = 0) then c 1
      else if col.1 = r.1 + 2 ∨ (r.1 = m - 1 ∧ col.1 = 1) ∨ (r.1 = m - 2 ∧ col.1 = 0)
        then c 2 else 1 := by
  have : NeZero m := ⟨by omega⟩; have := r.isLt; have := col.isLt
  rw [bandCirc_apply, bandRow_k3_ite, fin_sub_val]
  refine entry_three_eq (c 0) (c 1) (c 2) 1 ?_ ?_ ?_ <;> split_ifs <;> omega
private lemma shiftedBandCirc_eq_ite {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R)
    (r col : Fin m) :
    shiftedBandCirc (n := m) (by decide : 1 ≤ 3) c r col =
      if r.1 = col.1 + 1 ∨ (r.1 = 0 ∧ col.1 = m - 1) then c 0
      else if col.1 = r.1 then c 1
      else if col.1 = r.1 + 1 ∨ (r.1 = m - 1 ∧ col.1 = 0) then c 2 else 1 := by
  have : NeZero m := ⟨by omega⟩; have := r.isLt; have := col.isLt
  have hrow : ∀ d : Fin m, shiftedBandRow (n := m) (by decide : 1 ≤ 3) c d =
      if d.1 = m - 1 then c 0 else if d.1 = 0 then c 1 else if d.1 = 1 then c 2 else 1 := fun d ↦ by
    rw [shiftedBandRow_def]; have := d.isLt; by_cases hlt : d.1 < 2
    · rw [dite_eq_left hlt, ite_eq_right (by omega)]
      rcases show d.1 = 0 ∨ d.1 = 1 by omega with h | h <;> simp [h]
    · rw [dite_eq_right hlt]; by_cases hL : d.1 = m - 1 <;>
        simp [hL, show d.1 ≠ 0 by omega, show d.1 ≠ 1 by omega]
  rw [shiftedBandCirc_apply, hrow, fin_sub_val]
  refine entry_three_eq (c 0) (c 1) (c 2) 1 ?_ ?_ ?_ <;> split_ifs <;> omega
private lemma matA_eq_ite {R : Type*} [One R] {m : ℕ} (c : Fin 3 → R) (r col : Fin m) :
    matA (n := m) c r col =
      if col.1 = r.1 then c 0 else if col.1 = r.1 + 1 then c 1
      else if col.1 = r.1 + 2 then c 2 else 1 := by
  have hr := r.isLt; have hc := col.isLt; have : NeZero m := ⟨by omega⟩
  by_cases hle : r.1 ≤ col.1
  · rw [matA_apply_of_le c (by omega), bandCirc_apply, bandRow_k3_ite, fin_sub_val, ite_eq_left hle]
    exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hlt : m - 3 + col.1 < r.1
    · exact matA_apply_of_lt c hlt
    · rw [matA_apply_of_le c (not_lt.1 hlt), bandCirc_apply, bandRow_of_ge c]
      rw [fin_sub_val, ite_eq_right hle]; omega
private lemma matB_eq_ite {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R)
    (r col : Fin m) :
    matB (n := m) (by decide : 1 ≤ 3) c r col =
      if r.1 = col.1 + 1 then c 0 else if col.1 = r.1 then c 1
      else if col.1 = r.1 + 1 then c 2 else 1 := by
  have := r.isLt; have := col.isLt
  by_cases hcor : (r.1 = 0 ∧ col.1 = m - 1) ∨ (r.1 = m - 1 ∧ col.1 = 0)
  · simp [matB_def, hcor, show r.1 ≠ col.1 + 1 by omega, show col.1 ≠ r.1 by omega,
      show col.1 ≠ r.1 + 1 by omega]
  · rw [matB_apply_of_ne _ c hcor, shiftedBandCirc_eq_ite hm]
    exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) Iff.rfl (by omega)
private lemma matAPrime_eq_ite {R : Type*} [One R] {m : ℕ} (hm : 2 ≤ m) (c : Fin 3 → R)
    (r col : Fin m) :
    matAPrime (n := m) c r col =
      if col.1 = r.1 then c 0 else if col.1 = r.1 + 1 then c 1
      else if col.1 = r.1 + 2 ∨ (r.1 = m - 1 ∧ col.1 = 0) then c 2 else 1 := by
  have := r.isLt; have := col.isLt
  by_cases hbot : r.1 = m - 1 ∧ col.1 = 0
  · simp [hbot, show 0 ≠ m - 1 by omega]
  · rw [matAPrime_apply_of_ne c hbot, matA_eq_ite]
    exact entry_three_eq (c 0) (c 1) (c 2) 1 Iff.rfl Iff.rfl (by simp [hbot])
private lemma matR_eq_ite {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R)
    (r col : Fin m) :
    matR (n := m) c r col =
      if (r.1 = col.1 + 1 ∧ col.1 ≠ 0) ∨ (r.1 = 0 ∧ col.1 = m - 1) then c 0
      else if col.1 = r.1 then c 1 else if col.1 = r.1 + 1 then c 2 else 1 := by
  have := r.isLt; have := col.isLt
  by_cases hz : 0 < r.1 ∧ col.1 = 0
  · rw [matR_apply_colZero_pos c hz.1 hz.2, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [matR_apply_of_ne c hz, shiftedBandCirc_eq_ite hm]
    refine entry_three_eq (c 0) (c 1) (c 2) 1 ?_ Iff.rfl ?_ <;> omega
private lemma perm_submatrix_eq {n : ℕ} {R : Type*} [CommSemiring R]
    {M N : Matrix (Fin n) (Fin n) R} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h : M.submatrix σ₁ σ₂ = N) : perm M = perm N := by
  rw [← h, perm_def, perm_def]
  exact ((Matrix.permanent_permute_cols σ₁ (M.submatrix id σ₂)).trans
    (Matrix.permanent_permute_rows σ₂ M)).symm
private lemma perm_colOnes_submatrix {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (e₁ e₂ : Equiv.Perm (Fin n)) (l : Fin n) :
    perm (colOnes (M.submatrix e₁ e₂) l) = perm (colOnes M (e₂ l)) := by
  refine (perm_submatrix_eq e₁ e₂ ?_).symm
  ext i j; simp only [Matrix.submatrix_apply, colOnes_def, Matrix.updateCol_apply]
  by_cases hj : j = l <;> simp [hj, e₂.injective.eq_iff]
private lemma perm_colOnes_submatrix_eq {n : ℕ} {R : Type*} [CommSemiring R]
    {M N : Matrix (Fin n) (Fin n) R} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h : M.submatrix σ₁ σ₂ = N) (l : Fin n) :
    perm (colOnes M l) = perm (colOnes N (σ₂.symm l)) := by
  rw [← h, perm_colOnes_submatrix, Equiv.apply_symm_apply]
private lemma perm_colOnes_eq_submatrix {n : ℕ} {R : Type*} [CommSemiring R]
    {M N : Matrix (Fin n) (Fin n) R} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h : N = M.submatrix σ₁ σ₂) (l : Fin n) :
    perm (colOnes N l) = perm (colOnes M (σ₂ l)) := by
  rw [h, perm_colOnes_submatrix]
private lemma minor1_colOnes_ne {n : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (i₀ : Fin (n + 2)) {j₀ q : Fin (n + 2)}
    (hq : q ≠ j₀) :
    minor1 (colOnes M q) i₀ j₀ = colOnes (minor1 M i₀ j₀) (delIdx j₀ q) := by
  ext r c; simp only [minor1_apply, colOnes_def, Matrix.updateCol_apply]
  have hiff : (j₀.succAbove c = q) ↔ (c = delIdx j₀ q) :=
    ⟨fun h ↦ (Fin.strictMono_succAbove j₀).injective (by rwa [succAbove_delIdx hq.symm]),
      fun h ↦ h ▸ succAbove_delIdx hq.symm⟩
  by_cases hc : c = delIdx j₀ q
  · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h ↦ hc (hiff.1 h)), ite_eq_right hc]
private lemma minor2_colOnes_ne {n : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin (n + 3)) (Fin (n + 3)) R) (i₁ i₂ j₁ j₂ q : Fin (n + 3))
    (hj₁₂ : j₁ ≠ j₂) (hq₁ : q ≠ j₁) (hq₂ : q ≠ j₂) :
    minor2 (colOnes M q) i₁ i₂ j₁ j₂ =
      colOnes (minor2 M i₁ i₂ j₁ j₂) (delIdx (delIdx j₁ j₂) (delIdx j₁ q)) := by
  have hq' : delIdx j₁ q ≠ delIdx j₁ j₂ := fun h ↦ hq₂ (by
    have h1 := congrArg j₁.succAbove h
    rwa [succAbove_delIdx hq₁.symm, succAbove_delIdx hj₁₂] at h1)
  rw [minor2_def, minor2_def, minor1_colOnes_ne M i₁ hq₁, minor1_colOnes_ne _ (delIdx i₁ i₂) hq']
private def addOneFin {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  let : NeZero n := ⟨by omega⟩; Equiv.addRight (⟨1, by omega⟩ : Fin n)
private lemma addOneFin_val {n : ℕ} (hn : 3 ≤ n) (r : Fin n) :
    (addOneFin hn r).1 = if r.1 + 1 < n then r.1 + 1 else 0 := by
  let : NeZero n := ⟨by omega⟩; have hr := r.isLt
  have h := fin_add_val r (⟨1, by omega⟩ : Fin n); dsimp only [Fin.val_mk] at h
  change (r + (⟨1, by omega⟩ : Fin n)).1 = _; rw [h]; split_ifs <;> omega
private lemma shiftedBandCirc_submatrix_shift {R : Type*} [One R] {n : ℕ} (hn : 3 ≤ n)
    (c : Fin 3 → R) :
    (shiftedBandCirc (n := n) (by decide : 1 ≤ 3) c).submatrix (addOneFin hn) (Equiv.refl _) =
      bandCirc (n := n) c := by
  ext r col; simp only [Matrix.submatrix_apply, Equiv.refl_apply,
    shiftedBandCirc_eq_ite hn, bandCirc_eq_ite hn, addOneFin_val]
  have := r.isLt; have := col.isLt
  by_cases hlt : r.1 + 1 < n
  · rw [ite_eq_left hlt]; exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
  · rw [ite_eq_right hlt]; exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma perm_shiftedBandCirc_eq {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n)
    (c : Fin 3 → R) :
    perm (shiftedBandCirc (n := n) (by decide : 1 ≤ 3) c) = perm (bandCirc (n := n) c) :=
  perm_submatrix_eq _ _ (shiftedBandCirc_submatrix_shift hn c)
private lemma perm_colOnes_shiftedBandCirc_eq {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n)
    (c : Fin 3 → R) (q : Fin n) :
    perm (colOnes (shiftedBandCirc (n := n) (by decide : 1 ≤ 3) c) q) =
      perm (colOnes (bandCirc (n := n) c) q) := by
  have h := perm_colOnes_submatrix (shiftedBandCirc (n := n) (by decide : 1 ≤ 3) c)
    (addOneFin hn) (Equiv.refl _) q
  rw [shiftedBandCirc_submatrix_shift hn c, Equiv.refl_apply] at h; exact h.symm
private lemma minor1_matA_last_zero {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor1 (matA (n := m + 1) c) (Fin.last m) 0 = matB (n := m) (by decide : 1 ≤ 3) c := by
  ext r col; simp only [minor1_apply, Fin.succAbove_last, Fin.succAbove_zero,
    matA_eq_ite, matB_eq_ite hm, Fin.val_castSucc, Fin.val_succ]; have := r.isLt; have := col.isLt
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_bandCirc_last_zero {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor1 (bandCirc (n := m + 1) c) (Fin.last m) 0 = matB (n := m) (by decide : 1 ≤ 3) c := by
  ext r col; simp only [minor1_apply, Fin.succAbove_last, Fin.succAbove_zero,
    bandCirc_eq_ite (by omega : 3 ≤ m + 1), matB_eq_ite hm, Fin.val_castSucc, Fin.val_succ]
  have := r.isLt; have := col.isLt
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_matB_zero_last {R : Type*} [One R] {m : ℕ} (hm : 2 ≤ m) (c : Fin 3 → R) :
    minor1 (matB (n := m + 1) (by decide : 1 ≤ 3) c) 0 (Fin.last m) = matA (n := m) c := by
  ext r col; simp only [minor1_apply, Fin.succAbove_zero, Fin.succAbove_last,
    matB_eq_ite (by omega : 3 ≤ m + 1), matA_eq_ite, Fin.val_succ, Fin.val_castSucc]
  have := r.isLt; have := col.isLt
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_matB_last_zero {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor1 (matB (n := m + 1) (by decide : 1 ≤ 3) c) (Fin.last m) 0 =
      (matA (n := m) (starTuple c)).submatrix Fin.revPerm Fin.revPerm := by
  ext r col; simp only [minor1_apply, Fin.succAbove_last, Fin.succAbove_zero,
    Matrix.submatrix_apply, Fin.revPerm_apply, matB_eq_ite (by omega : 3 ≤ m + 1),
    matA_eq_ite, Fin.val_castSucc, Fin.val_succ, fin_rev_val]; have := r.isLt; have := col.isLt
  exact entry_three_rev (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
private lemma minor2_matB_corners {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor2 (matB (n := m + 2) (by decide : 1 ≤ 3) c) 0 (Fin.last (m + 1))
      0 (Fin.last (m + 1)) = matB (n := m) (by decide : 1 ≤ 3) c := by
  have hdel : delIdx (0 : Fin (m + 2)) (Fin.last (m + 1)) = Fin.last m :=
    delIdx_zero_pos (Fin.last (m + 1)) (by simp)
  ext r col; simp only [minor2_apply, hdel, Fin.succAbove_zero, Fin.succAbove_last,
    matB_eq_ite (by omega : 3 ≤ m + 2), matB_eq_ite hm, Fin.val_succ, Fin.val_castSucc]
  have := r.isLt; have := col.isLt
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma perm_minor1_shiftedBandCirc_one_zero {R : Type*} [CommSemiring R] {m : ℕ}
    (hm : 3 ≤ m) (c : Fin 3 → R) :
    perm (minor1 (shiftedBandCirc (n := m + 1) (by decide : 1 ≤ 3) c) ⟨1, by omega⟩ 0) =
      perm (matAPrime (n := m) c) := by
  refine perm_submatrix_eq (addOneFin hm) (Equiv.refl (Fin m)) ?_
  ext r col; simp only [Matrix.submatrix_apply, Equiv.refl_apply, minor1_apply, Fin.succAbove_zero,
    shiftedBandCirc_eq_ite (by omega : 3 ≤ m + 1), matAPrime_eq_ite (by omega : 2 ≤ m),
    Fin.val_succ]; have := r.isLt; have := col.isLt
  have hrow : ((⟨1, by omega⟩ : Fin (m + 1)).succAbove (addOneFin hm r)).1 =
      if r.1 + 1 < m then r.1 + 2 else 0 := by
    rw [val_succAbove, addOneFin_val hm]; dsimp only [Fin.val_mk]; split_ifs <;> omega
  rw [hrow]; by_cases hr1 : r.1 + 1 < m
  · rw [ite_eq_left hr1]; exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
  · rw [ite_eq_right hr1]; exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_shiftedBandCirc_last_zero_aPrime {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin 3 → R) :
    (minor1 (shiftedBandCirc (n := m + 1) (by decide : 1 ≤ 3) c) (Fin.last m) 0).submatrix
      Fin.revPerm Fin.revPerm = matAPrime (n := m) (starTuple c) := by
  ext r col; simp only [Matrix.submatrix_apply, Fin.revPerm_apply, minor1_apply, Fin.succAbove_last,
    Fin.succAbove_zero, shiftedBandCirc_eq_ite (by omega : 3 ≤ m + 1),
    matAPrime_eq_ite (by omega : 2 ≤ m), Fin.val_castSucc, Fin.val_succ, fin_rev_val]
  have := r.isLt; have := col.isLt
  exact entry_three_rev (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
private def cycleShiftPerm {m : ℕ} (_hm : 0 < m) (l : Fin m) : Equiv.Perm (Fin m) := l.cycleRange
private lemma cycleShiftPerm_last_val {m : ℕ} (x : Fin (m + 1)) :
    (cycleShiftPerm (by omega) (Fin.last m) x).1 = if x = Fin.last m then 0 else x.1 + 1 :=
  Fin.coe_cycleRange_of_le (Fin.le_last x)
private lemma cycleShiftPerm_last_symm_val {m : ℕ} (x : Fin (m + 1)) :
    ((cycleShiftPerm (by omega) (Fin.last m)).symm x).1 = if x.1 = 0 then m else x.1 - 1 := by
  simp only [cycleShiftPerm, Fin.cycleRange_last]
  by_cases h0 : x.1 = 0
  · have hx0 : x = 0 := Fin.ext h0; subst hx0; simp
  · rw [coe_finRotate_symm_of_ne_zero (fun h ↦ h0 (congrArg Fin.val h)), ite_eq_right h0]
private lemma succAbove_succ_cycleShiftPerm {m : ℕ} (hm : 0 < m) (l col : Fin m) :
    ((l.succ : Fin (m + 1)).succAbove (cycleShiftPerm hm l col)).1 =
      if col = l then 0 else col.1 + 1 := by
  rw [cycleShiftPerm, Fin.succAbove_cycleRange, Equiv.swap_apply_def]
  by_cases h1 : col.succ = l.succ
  · rw [ite_eq_left h1, ite_eq_left (Fin.succ_injective _ h1)]; rfl
  · rw [ite_eq_right h1, ite_eq_right (Fin.succ_ne_zero col),
      ite_eq_right (fun h ↦ h1 (congrArg Fin.succ h))]; rfl
private lemma minor1_matA_zero_zero {R : Type*} [One R] {m : ℕ} (c : Fin 3 → R) :
    minor1 (matA (n := m + 1) c) 0 0 = matA (n := m) c := by
  ext r col; simp only [minor1_apply, Fin.succAbove_zero, matA_eq_ite, Fin.val_succ]
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_matA_zero_succ {R : Type*} [One R] {m : ℕ} (hm : 0 < m)
    (c : Fin 3 → R) (l : Fin m) :
    (minor1 (matA (n := m + 1) c) 0 l.succ).submatrix id (cycleShiftPerm hm l) =
      colOnes (matA (n := m) c) l := by
  ext r col; simp only [Matrix.submatrix_apply, id_eq, minor1_apply, Fin.succAbove_zero,
    colOnes_def, Matrix.updateCol_apply, matA_eq_ite, Fin.val_succ]
  have hcol := succAbove_succ_cycleShiftPerm hm l col
  rcases eq_or_ne col l with rfl | hcl
  · simp only [ite_true] at hcol ⊢; rw [hcol]; simp
  · simp only [hcl, ite_false] at hcol ⊢; rw [hcol]
    exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_matR_zero_zero {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor1 (matR (n := m + 1) c) 0 0 = matB (n := m) (by decide : 1 ≤ 3) c := by
  ext r col; simp only [minor1_apply, Fin.succAbove_zero, matR_eq_ite (by omega : 3 ≤ m + 1),
    matB_eq_ite hm, Fin.val_succ]; have := r.isLt; have := col.isLt
  exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_matR_zero_succ {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin 3 → R) (l : Fin m) :
    (minor1 (matR (n := m + 1) c) 0 l.succ).submatrix id (cycleShiftPerm (by omega) l) =
      colOnes (matB (n := m) (by decide : 1 ≤ 3) c) l := by
  ext r col; simp only [Matrix.submatrix_apply, id_eq, minor1_apply, Fin.succAbove_zero,
    colOnes_def, Matrix.updateCol_apply, matR_eq_ite (by omega : 3 ≤ m + 1), matB_eq_ite hm,
    Fin.val_succ]; have := r.isLt; have := col.isLt
  have hcol := succAbove_succ_cycleShiftPerm (by omega) l col
  rcases eq_or_ne col l with rfl | hcl
  · simp only [ite_true] at hcol ⊢; rw [hcol]; simp
  · simp only [hcl, ite_false] at hcol ⊢; rw [hcol]
    exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
private lemma minor1_bandCirc_penult_zero_aPrime {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin 3 → R) :
    (minor1 (bandCirc (n := m + 2) c) ⟨m, by omega⟩ 0).submatrix
      (Fin.revPerm.trans (cycleShiftPerm (by omega) (Fin.last m)).symm) Fin.revPerm =
        matAPrime (n := m + 1) (starTuple c) := by
  ext r col; simp only [Matrix.submatrix_apply, Equiv.trans_apply, Fin.revPerm_apply, minor1_apply,
    Fin.succAbove_zero, bandCirc_eq_ite (by omega : 3 ≤ m + 2),
    matAPrime_eq_ite (by omega : 2 ≤ m + 1), Fin.val_succ, fin_rev_val, starTuple_apply]
  have := r.isLt; have := col.isLt
  have hrow : ((⟨m, by omega⟩ : Fin (m + 2)).succAbove
      ((cycleShiftPerm (by omega) (Fin.last m)).symm (Fin.rev r))).1 =
      if r.1 = m then m + 1 else m - 1 - r.1 := by
    rw [val_succAbove, cycleShiftPerm_last_symm_val, fin_rev_val]
    by_cases hrm : r.1 = m
    · rw [ite_eq_left hrm, ite_eq_left (by omega : m + 1 - 1 - r.1 = 0),
        ite_eq_right (by change ¬ m < m; omega)]
    · rw [ite_eq_right hrm, ite_eq_right (by omega : m + 1 - 1 - r.1 ≠ 0),
        ite_eq_left (by change m + 1 - 1 - r.1 - 1 < m; omega)]; omega
  rw [hrow, show c (Fin.rev (0 : Fin 3)) = c 2 from rfl,
    show c (Fin.rev (1 : Fin 3)) = c 1 from rfl, show c (Fin.rev (2 : Fin 3)) = c 0 from rfl]
  by_cases hrm : r.1 = m <;> [rw [ite_eq_left hrm]; rw [ite_eq_right hrm]] <;>
    exact entry_three_rev (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
private lemma minor1_bandCirc_one_zero_aPrime {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m)
    (c : Fin 3 → R) :
    (minor1 (bandCirc (n := m + 2) c) (Fin.last (m + 1)) ⟨1, by omega⟩).submatrix
      Fin.revPerm ((cycleShiftPerm (by omega) (Fin.last m)).symm.trans Fin.revPerm) =
        matAPrime (n := m + 1) (starTuple c) := by
  ext r col; simp only [Matrix.submatrix_apply, Equiv.trans_apply, Fin.revPerm_apply, minor1_apply,
    Fin.succAbove_last, bandCirc_eq_ite (by omega : 3 ≤ m + 2),
    matAPrime_eq_ite (by omega : 2 ≤ m + 1), Fin.val_castSucc, fin_rev_val, starTuple_apply]
  have := r.isLt; have := col.isLt
  have hcol : ((⟨1, by omega⟩ : Fin (m + 2)).succAbove
      (Fin.rev ((cycleShiftPerm (by omega) (Fin.last m)).symm col))).1 =
      if col.1 = 0 then 0 else m + 2 - col.1 := by
    rw [val_succAbove, fin_rev_val, cycleShiftPerm_last_symm_val]
    by_cases hc0 : col.1 = 0
    · rw [ite_eq_left hc0, ite_eq_left hc0, ite_eq_left (by change m + 1 - 1 - m < 1; omega)]; omega
    · rw [ite_eq_right hc0, ite_eq_right hc0,
        ite_eq_right (by change ¬ m + 1 - 1 - (col.1 - 1) < 1; omega)]; omega
  rw [hcol, show c (Fin.rev (0 : Fin 3)) = c 2 from rfl,
    show c (Fin.rev (1 : Fin 3)) = c 1 from rfl, show c (Fin.rev (2 : Fin 3)) = c 0 from rfl]
  by_cases hc0' : col.1 = 0 <;> [rw [ite_eq_left hc0']; rw [ite_eq_right hc0']] <;>
    exact entry_three_rev (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
private lemma minor2_bandCirc_bottomLeft {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    minor2 (bandCirc (n := m + 2) c) (Fin.last (m + 1)) ⟨m, by omega⟩ 0 ⟨1, by omega⟩ =
      (matA (n := m) (starTuple c)).submatrix Fin.revPerm Fin.revPerm := by
  have hdelR : delIdx (Fin.last (m + 1)) (⟨m, by omega⟩ : Fin (m + 2)) = Fin.last m :=
    delIdx_last_lt _ (by simp)
  have hdelC : delIdx (0 : Fin (m + 2)) ⟨1, by omega⟩ = 0 := delIdx_zero_pos _ (by simp)
  ext r col; simp only [minor2_apply, hdelR, hdelC, Fin.succAbove_last, Fin.succAbove_zero,
    Matrix.submatrix_apply, Fin.revPerm_apply, bandCirc_eq_ite (by omega : 3 ≤ m + 2),
    matA_eq_ite, Fin.val_succ, Fin.val_castSucc, fin_rev_val, starTuple_apply]
  have := r.isLt; have := col.isLt
  rw [show c (Fin.rev (0 : Fin 3)) = c 2 from rfl,
    show c (Fin.rev (1 : Fin 3)) = c 1 from rfl, show c (Fin.rev (2 : Fin 3)) = c 0 from rfl]
  exact entry_three_rev (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

private lemma sum_eq_single_zero {α R : Type*} [AddCommMonoid R] (s : Finset α) (a : α)
    (ha : a ∈ s) (f : α → R) (hf : ∀ x ∈ s, x ≠ a → f x = 0) : ∑ x ∈ s, f x = f a := by
  classical exact Finset.sum_eq_single a hf (fun h ↦ absurd ha h)
private lemma sum_eq_add_zero {α R : Type*} [AddCommMonoid R] (s : Finset α)
    (a b : α) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (f : α → R)
    (hf : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) : ∑ x ∈ s, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f
      (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.sum_eq_zero fun x hx ↦ hf x
      (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
      (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1 (Finset.mem_erase.1 hx).1, add_zero]
private lemma sum_fin_two_defects {m : ℕ} {R : Type*} [CommRing R] (q₀ q₁ : Fin m)
    (hq : q₀ ≠ q₁) (f g : Fin m → R) (hrest : ∀ l : Fin m, l ≠ q₀ → l ≠ q₁ → f l = 1) :
    (∑ l : Fin m, f l * g l) = (f q₀ - 1) * g q₀ + (f q₁ - 1) * g q₁ + ∑ l : Fin m, g l := by
  have hmem₁ : q₁ ∈ Finset.univ.erase q₀ := Finset.mem_erase.2 ⟨hq.symm, Finset.mem_univ _⟩
  have hsum : ∀ h : Fin m → R, (∑ l : Fin m, h l) =
      h q₀ + (h q₁ + ∑ l ∈ (Finset.univ.erase q₀).erase q₁, h l) := fun h ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
      ← Finset.add_sum_erase (Finset.univ.erase q₀) _ hmem₁]
  rw [hsum (fun l ↦ f l * g l), hsum g, Finset.sum_congr rfl fun l hl ↦ by
    rw [hrest l (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1 (Finset.mem_erase.1 hl).1,
      one_mul]]; ring
private lemma mul_dite_zero_left {R : Type*} [MulZeroClass R] (a : R) (P : Prop) [Decidable P]
    (f : ¬ P → R) : (if h : P then (0 : R) else a * f h) = a * (if h : P then 0 else f h) := by
  split_ifs <;> simp
private lemma sum_fin_rev {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    (∑ k : Fin m, f (Fin.rev k)) = ∑ k : Fin m, f k := Equiv.sum_comp Fin.revPerm f
private lemma sum_fin_succ_zero {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    (∑ q : Fin (m + 1), if hq0 : q.1 = 0 then 0 else f ⟨q.1 - 1, by omega⟩) = ∑ k : Fin m, f k := by
  rw [Fin.sum_univ_succ]; simp
private lemma sum_fin_castSucc_last {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    (∑ q : Fin (m + 1), if hql : q = Fin.last m then 0 else
      f ⟨q.1, by have := fin_val_ne hql; rw [Fin.val_last] at this; have := q.isLt; omega⟩) =
      ∑ k : Fin m, f k := by
  rw [Fin.sum_univ_castSucc]; simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
private lemma sum_fin_two_plus_zero {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    (∑ q : Fin (m + 2), if hq01 : q.1 < 2 then 0 else f ⟨q.1 - 2, by omega⟩) =
      ∑ k : Fin m, f k := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp
private lemma sum_fin_skip_zero_last {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    (∑ q : Fin (m + 2), if hq0l : q.1 = 0 ∨ q = Fin.last (m + 1) then 0 else
      f ⟨q.1 - 1, by have := q.isLt; simp only [Fin.ext_iff, Fin.val_last] at hq0l; omega⟩) =
      ∑ k : Fin m, f k := by
  rw [Fin.sum_univ_succ, dite_eq_left (by simp), zero_add, Fin.sum_univ_castSucc,
    dite_eq_left (by simp [Fin.succ_last]), add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (k.castSucc.succ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [dite_eq_right (not_or.2 ⟨by simp, hne⟩)]; rfl
private lemma sum_fin_skip_one_rev {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (m + 1) → R) :
    (∑ q : Fin (m + 2), if hq1 : q.1 = 1 then 0 else
      f (if _hq0 : q.1 = 0 then 0 else Fin.rev ⟨q.1 - 2, by omega⟩)) =
      ∑ k : Fin (m + 1), f k := by
  rw [Fin.sum_univ_succ, dite_eq_right (by simp), dite_eq_left (by simp), Fin.sum_univ_succ,
    dite_eq_left (by simp), zero_add]
  have htail : (∑ k : Fin m, if h : (k.succ.succ : Fin (m + 2)).1 = 1 then 0 else
      f (if _ : (k.succ.succ : Fin (m + 2)).1 = 0 then 0 else
        Fin.rev ⟨(k.succ.succ : Fin (m + 2)).1 - 2, by omega⟩)) = ∑ k : Fin m, f k.succ := by
    trans ∑ k : Fin m, f (Fin.rev k.castSucc)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_right (by simp), dite_eq_right (by simp)]; rfl
    · simp_rw [Fin.rev_castSucc]; exact Equiv.sum_comp Fin.revPerm (fun k : Fin m ↦ f k.succ)
  rw [htail, ← Fin.sum_univ_succ]
private lemma perm_colOnes_two_col_defect {m : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (p₀ q₀ p₁ q₁ : Fin (m + 2)) (q : Fin (m + 2))
    (hp01 : p₀ ≠ p₁) (hq01 : q₀ ≠ q₁)
    (hd : ∀ p, p ≠ p₀ → ∀ j, j ≠ q₀ → M' p j = M p j)
    (hc : ∀ p, p ≠ p₀ → p ≠ p₁ → M' p q₀ = M p q₀)
    (hr : ∀ j, j ≠ q₀ → j ≠ q₁ → M' p₀ j = M p₀ j) :
    perm (colOnes M' q) = perm (colOnes M q) +
      (colOnes M' q p₀ q₀ - colOnes M q p₀ q₀) * perm (minor1 (colOnes M q) p₀ q₀) +
      (colOnes M' q p₀ q₁ - colOnes M q p₀ q₁) * perm (minor1 (colOnes M q) p₀ q₁) +
      (colOnes M' q p₁ q₀ - colOnes M q p₁ q₀) * perm (minor1 (colOnes M q) p₁ q₀) +
      (colOnes M' q p₀ q₁ - colOnes M q p₀ q₁) * (colOnes M' q p₁ q₀ - colOnes M q p₁ q₀) *
        perm (minor2 (colOnes M q) p₀ p₁ q₀ q₁) := by
  have hdiff : ∀ p, p ≠ p₀ → ∀ j, j ≠ q₀ → colOnes M' q p j = colOnes M q p j := fun p hp j hj ↦ by
    by_cases hjq : j = q <;> simp [hjq, hd p hp j hj]
  have hcol : ∀ p, p ≠ p₀ → p ≠ p₁ → colOnes M' q p q₀ = colOnes M q p q₀ := fun p hp hp1 ↦ by
    by_cases hqq : q₀ = q <;> simp [hqq, hc p hp hp1]
  have hrow : ∀ j, j ≠ q₀ → j ≠ q₁ → colOnes M' q p₀ j = colOnes M q p₀ j := fun j hj hj1 ↦ by
    by_cases hjq : j = q <;> simp [hjq, hr j hj hj1]
  rw [perm_eq_add_sum_row_col_defect (colOnes M q) (colOnes M' q) p₀ q₀ hdiff,
    sum_eq_add_zero Finset.univ q₀ q₁ (Finset.mem_univ _) (Finset.mem_univ _) hq01,
    sum_eq_single_zero _ p₁ (Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩),
    sum_eq_single_zero _ q₁ (Finset.mem_erase.2 ⟨hq01.symm, Finset.mem_univ _⟩),
    sum_eq_single_zero _ p₁ (Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩)]
  · ring
  · intro p hp h; rw [hcol p (Finset.mem_erase.1 hp).1 h, sub_self, mul_zero, zero_mul]
  · intro j hj h; exact Finset.sum_eq_zero fun p _ ↦ by
      rw [hrow j (Finset.mem_erase.1 hj).1 h, sub_self, zero_mul, zero_mul]
  · intro p hp h; rw [hcol p (Finset.mem_erase.1 hp).1 h, sub_self, zero_mul]
  · intro j _ hj hj1; rw [hrow j hj hj1, sub_self, zero_mul]
private lemma colOnes_defect_mul_minor1 {n : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (p j q : Fin (n + 2))
    (P : Prop) [Decidable P] (hP : P ↔ q = j) {f : ¬ P → R}
    (hf : ∀ h : ¬ P, (M' p j - M p j) * perm (colOnes (minor1 M p j) (delIdx j q)) = f h) :
    (colOnes M' q p j - colOnes M q p j) * perm (minor1 (colOnes M q) p j) =
      if h : P then 0 else f h := by
  by_cases h : P
  · rw [dite_eq_left h, hP.1 h]; simp
  · have hqj : q ≠ j := mt hP.2 h
    rw [dite_eq_right h, colOnes_apply_ne _ _ hqj.symm, colOnes_apply_ne _ _ hqj.symm,
      minor1_colOnes_ne _ _ hqj, hf h]
private lemma colOnes_defect_mul_minor2 {n : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (n + 3)) (Fin (n + 3)) R) (p₀ p₁ j₀ j₁ q : Fin (n + 3))
    (hj : j₀ ≠ j₁) (P : Prop) [Decidable P] (hP : P ↔ q = j₀ ∨ q = j₁) {f : ¬ P → R}
    (hf : ∀ h : ¬ P, (M' p₀ j₁ - M p₀ j₁) * (M' p₁ j₀ - M p₁ j₀) *
      perm (colOnes (minor2 M p₀ p₁ j₀ j₁) (delIdx (delIdx j₀ j₁) (delIdx j₀ q))) = f h) :
    (colOnes M' q p₀ j₁ - colOnes M q p₀ j₁) * (colOnes M' q p₁ j₀ - colOnes M q p₁ j₀) *
      perm (minor2 (colOnes M q) p₀ p₁ j₀ j₁) = if h : P then 0 else f h := by
  by_cases h : P
  · rw [dite_eq_left h]; rcases hP.1 h with rfl | rfl <;> simp
  · have hq := not_or.1 (mt hP.2 h)
    rw [dite_eq_right h, colOnes_apply_ne _ _ (Ne.symm hq.2), colOnes_apply_ne _ _ (Ne.symm hq.2),
      colOnes_apply_ne _ _ (Ne.symm hq.1), colOnes_apply_ne _ _ (Ne.symm hq.1),
      minor2_colOnes_ne M p₀ p₁ j₀ j₁ q hj hq.1 hq.2, hf h]
private lemma sum_colOnes_bandCirc {R : Type*} [CommSemiring R] {m : ℕ} (hm : 1 ≤ m)
    (c₀ c₁ c₂ : R) :
    (∑ q : Fin (m + 1), perm (colOnes (bandCirc (n := m + 1) (diag3Tuple c₀ c₁ c₂)) q)) =
      ((m + 1 : ℕ) : R) * C3ColOne m c₀ c₁ c₂ := by
  rw [C3ColOne_def]
  exact sumColOnes_circulant_eq (fun k ↦ bandRow (n := k) (diag3Tuple c₀ c₁ c₂))
    (n := m + 2) (by omega)
private lemma sum_colOnes_matA {R : Type*} [CommSemiring R] (m : ℕ) (c₀ c₁ c₂ : R) :
    (∑ j : Fin m, perm (colOnes (matA (n := m) (diag3Tuple c₀ c₁ c₂)) j)) =
      A3Sum (m + 1) c₀ c₁ c₂ := by rw [A3Sum_def, sumColOnes_def, Nat.add_sub_cancel]
private lemma sum_colOnes_matB {R : Type*} [CommSemiring R] (m : ℕ) (c₀ c₁ c₂ : R) :
    (∑ j : Fin m, perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) j)) =
      B3Sum (m + 1) c₀ c₁ c₂ := by rw [B3Sum_def, sumColOnes_def, Nat.add_sub_cancel]
private lemma matB_shifted_diff {R : Type*} [One R] {m : ℕ} (c : Fin 3 → R) :
    (∀ p : Fin (m + 2), p ≠ 0 → ∀ q : Fin (m + 2), q ≠ 0 →
      shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c p q =
        matB (n := m + 2) (by decide : 1 ≤ 3) c p q) ∧
    (∀ p : Fin (m + 2), p ≠ 0 → p ≠ Fin.last (m + 1) →
      shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c p 0 =
        matB (n := m + 2) (by decide : 1 ≤ 3) c p 0) ∧
    (∀ q : Fin (m + 2), q ≠ 0 → q ≠ Fin.last (m + 1) →
      shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c 0 q =
        matB (n := m + 2) (by decide : 1 ≤ 3) c 0 q) :=
  ⟨fun p hp q hq ↦ (matB_apply_of_ne _ c (by
    have := fin_val_ne hp; have := fin_val_ne hq; rw [Fin.val_zero] at *; omega)).symm,
   fun p hp hpl ↦ (matB_apply_of_ne _ c (by
    have := fin_val_ne hp; have := fin_val_ne hpl; rw [Fin.val_last] at *; simp; omega)).symm,
   fun q _ hql ↦ (matB_apply_of_ne _ c (by
    have := fin_val_ne hql; rw [Fin.val_last] at *; simp; omega)).symm⟩
end Helpers

/-! ### Auxiliary identities (``..``) -/
section AuxiliaryIdentities
/-- Auxiliary identity (``) for `4 ≤ n`. -/
theorem aPrime3_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 4 ≤ n) (c₀ c₁ c₂ : R) :
    APrime3 n c₀ c₁ c₂ = A3 n c₀ c₁ c₂ + (c₂ - 1) * B3 (n - 1) c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [APrime3_def, A3_def, B3_def, Nat.add_sub_cancel]; let c := diag3Tuple c₀ c₁ c₂
  rw [perm_eq_add_sum_row_defect (matA (n := m + 1) c) (matAPrime (n := m + 1) c)
      (Fin.last m) (fun p hp q ↦ matAPrime_apply_of_ne c fun h ↦ hp (Fin.ext h.1)),
    sum_eq_single_zero Finset.univ 0 (Finset.mem_univ 0)]
  · rw [matAPrime_apply_botLeft c (Fin.val_last m) rfl, matA_apply_of_lt c (by simp; omega),
      minor1_matA_last_zero (by omega : 3 ≤ m) c]; rfl
  · intro q _ hq; rw [matAPrime_apply_of_ne c (fun h ↦ hq (Fin.ext h.2)), sub_self, zero_mul]
/-- Formula (``) expressing `C_n` via `B_n`, `A_{n-1}`, `A(*)_{n-1}`, `B_{n-2}`
for `5 ≤ n`. -/
theorem c3_eq_b3 {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    C3 n c₀ c₁ c₂ =
      B3 n c₀ c₁ c₂ + (c₀ - 1) * A3 (n - 1) c₀ c₁ c₂ + (c₂ - 1) * A3 (n - 1) c₂ c₁ c₀ +
        (c₀ - 1) * (c₂ - 1) * B3 (n - 2) c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, C3_def, B3_def, A3_def, A3_def]
  let c := diag3Tuple c₀ c₁ c₂; let M := matB (n := m + 2) (by decide : 1 ≤ 3) c
  let M' := shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c
  rcases matB_shifted_diff (m := m) c with ⟨hdiff, hcol0, hrow0⟩
  rw [← perm_shiftedBandCirc_eq (by omega : 3 ≤ m + 2) c,
    perm_eq_add_sum_row_col_defect M M' 0 0 hdiff]
  have hmemL : Fin.last (m + 1) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
    Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  rw [sum_eq_single_zero Finset.univ (Fin.last (m + 1)) (Finset.mem_univ _),
    sum_eq_single_zero _ (Fin.last (m + 1)) hmemL,
    sum_eq_single_zero _ (Fin.last (m + 1)) hmemL, sum_eq_single_zero _ (Fin.last (m + 1)) hmemL]
  · dsimp only [M, M']; rw [shiftedBandCirc_apply_topRight (by omega : 1 ≤ m),
      matB_apply_topRight _ c rfl (Fin.val_last (m + 1)),
      shiftedBandCirc_apply_botLeft (by omega : 2 ≤ m + 1) c,
      matB_apply_botLeft _ c (Fin.val_last (m + 1)) rfl,
      minor1_matB_zero_last (by omega : 2 ≤ m + 1) c,
      minor1_matB_last_zero (by omega : 3 ≤ m + 1) c, perm_reindex Fin.revPerm,
      starTuple_diag3Tuple, minor2_matB_corners (by omega : 3 ≤ m) c]; rfl
  · intro p hp hpl; dsimp only [M, M']
    rw [hcol0 p (Finset.mem_erase.1 hp).1 hpl, sub_self, mul_zero, zero_mul]
  · intro q hq hql; exact Finset.sum_eq_zero fun p _ ↦ by
      dsimp only [M, M']; rw [hrow0 q (Finset.mem_erase.1 hq).1 hql, sub_self, zero_mul, zero_mul]
  · intro p hp hpl; dsimp only [M, M']
    rw [hcol0 p (Finset.mem_erase.1 hp).1 hpl, sub_self, zero_mul]
  · intro q _ hql; dsimp only [M, M']
    rw [(matB_apply_of_ne _ c (by
      have := fin_val_ne hql; rw [Fin.val_last] at this; simp; omega)).symm, sub_self, zero_mul]
/-- Auxiliary identity (``) for `5 ≤ n`. -/
theorem r3_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    R3 n c₀ c₁ c₂ = B3 n c₀ c₁ c₂ - (1 - c₀) * (1 - c₂) * B3 (n - 2) c₀ c₁ c₂ := by
  have hR_via_C : R3 n c₀ c₁ c₂ = C3 n c₀ c₁ c₂ + (1 - c₀) * APrime3 (n - 1) c₀ c₁ c₂ +
      (1 - c₂) * APrime3 (n - 1) c₂ c₁ c₀ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, R3_def, C3_def, APrime3_def, APrime3_def]
    have : NeZero m := ⟨by omega⟩; let c := diag3Tuple c₀ c₁ c₂
    let M := shiftedBandCirc (n := m + 1) (by decide : 1 ≤ 3) c; let M' := matR (n := m + 1) c
    rw [← perm_shiftedBandCirc_eq (by omega : 3 ≤ m + 1) c, perm_eq_add_sum_col_defect M M' 0
        (fun p q hq ↦ matR_apply_of_ne c (by intro h; apply hq; ext; exact h.2)), add_assoc]
    congr 1; rw [sum_eq_add_zero Finset.univ (⟨1, by omega⟩ : Fin (m + 1)) (Fin.last m)
      (Finset.mem_univ _) (Finset.mem_univ _)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    · have hp1 := perm_minor1_shiftedBandCirc_one_zero (by omega : 3 ≤ m) c
      have hplast :
          perm (minor1 M (Fin.last m) 0) = perm (matAPrime (n := m) (diag3Tuple c₂ c₁ c₀)) := by
        rw [← starTuple_diag3Tuple c₀ c₁ c₂,
          ← minor1_shiftedBandCirc_last_zero_aPrime (by omega : 3 ≤ m) c, perm_reindex Fin.revPerm]
      have h10 : M ⟨1, by omega⟩ 0 = c 0 := by
        have hsub : ((0 : Fin (m + 1)) - ⟨1, by omega⟩).1 = m := by
          rw [fin_zero_sub_val _ (by simp)]; simp
        dsimp only [M]; rw [shiftedBandCirc_apply,
          shiftedBandRow_last (by decide : 1 ≤ 3) (by omega) c hsub]; rfl
      rw [show M' ⟨1, by omega⟩ 0 = 1 from matR_apply_colZero_pos c (by simp) rfl, h10,
        show M' (Fin.last m) 0 = 1 from matR_apply_colZero_pos c (by simp; omega) rfl]
      dsimp only [M]; rw [shiftedBandCirc_apply_botLeft (by omega : 2 ≤ m) c, hp1, hplast]; rfl
    · intro p _ hp1 hplast
      have hp := p.isLt; have hp_ne1 := fin_val_ne hp1; have hp_nelast := fin_val_ne hplast
      dsimp at hp_ne1; rw [Fin.val_last] at hp_nelast
      by_cases hp0 : p.1 = 0
      · have hp0' : p = 0 := Fin.ext hp0; rw [hp0']; simp [M, M']
      · dsimp only [M, M']; have hsub := fin_zero_sub_val p hp0
        rw [matR_apply_colZero_pos c (by omega) rfl, shiftedBandCirc_apply, shiftedBandRow_middle
          (by decide : 1 ≤ 3) c (j := (0 : Fin (m + 1)) - p) (by omega) (by omega), sub_self,
          zero_mul]
  rw [hR_via_C, c3_eq_b3 hn, aPrime3_eq (by omega : 4 ≤ n - 1) c₀ c₁ c₂,
    aPrime3_eq (by omega : 4 ≤ n - 1) c₂ c₁ c₀, show n - 1 - 1 = n - 2 by omega,
    B3_star (by omega : 3 ≤ n - 2) c₀ c₁ c₂]; ring
/-- Auxiliary identity (``) for `3 ≤ n`. -/
theorem a3_laplace_row_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    A3 n c₀ c₁ c₂ =
      c₀ * A3 (n - 1) c₀ c₁ c₂ + (c₁ - 1) * A3ColOne (n - 2) c₀ c₁ c₂ +
        (c₂ - 1) * A3ColTwo (n - 2) c₀ c₁ c₂ + A3Sum n c₀ c₁ c₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, A3_def, A3_def, A3ColOne_def,
    A3ColTwo_def, A3Sum_def, sumColOnes_def, show k + 2 - 1 = k + 1 by omega,
    dite_eq_left (by omega : 2 ≤ k + 1), perm_succ_row_zero (matA (n := k + 2) _),
    Fin.sum_univ_succ, minor1_matA_zero_zero (diag3Tuple c₀ c₁ c₂)]
  have h00 : matA (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 0 = c₀ := by rw [matA_eq_ite]; rfl
  have ha1 : matA (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 (0 : Fin (k + 1)).succ = c₁ := by
    rw [matA_eq_ite]; rfl
  have ha2 : matA (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 (⟨1, by omega⟩ : Fin (k + 1)).succ = c₂ := by
    rw [matA_eq_ite]; simp [diag3Tuple]
  simp_rw [fun l : Fin (k + 1) ↦ perm_submatrix_eq (Equiv.refl _)
    (cycleShiftPerm (by omega) l) (minor1_matA_zero_succ (by omega) (diag3Tuple c₀ c₁ c₂) l)]
  rw [h00, sum_fin_two_defects (0 : Fin (k + 1)) ⟨1, by omega⟩ (by simp), ha1, ha2]
  · ring
  · intro l hl0 hl1; have hl0' := fin_val_ne hl0; have hl1' := fin_val_ne hl1
    rw [Fin.val_zero] at hl0'; change l.1 ≠ 1 at hl1'; rw [matA_eq_ite]
    simp only [Fin.val_zero, Fin.val_succ, zero_add]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Auxiliary identity (``) for `5 ≤ n`. -/
theorem r3_laplace_row_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    R3 n c₀ c₁ c₂ =
      c₁ * B3 (n - 1) c₀ c₁ c₂ + (c₂ - 1) * B3ColOne (n - 2) c₀ c₁ c₂ +
        (c₀ - 1) * B3ColLast (n - 2) c₀ c₁ c₂ + B3Sum n c₀ c₁ c₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hm : 3 ≤ k + 1 := by omega
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, R3_def, B3_def, B3ColOne_def,
    B3ColLast_def, B3Sum_def, sumColOnes_def, show k + 2 - 1 = k + 1 by omega,
    perm_succ_row_zero (matR (n := k + 2) _), Fin.sum_univ_succ, minor1_matR_zero_zero hm]
  have h00 : matR (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 0 = c₁ := by
    rw [matR_eq_ite (by omega : 3 ≤ k + 2)]; simp [diag3Tuple]
  have hr1 : matR (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 (0 : Fin (k + 1)).succ = c₂ := by
    rw [matR_eq_ite (by omega : 3 ≤ k + 2)]; simp [diag3Tuple, show k ≠ 0 by omega]
  have hrL : matR (n := k + 2) (diag3Tuple c₀ c₁ c₂) 0 (Fin.last k).succ = c₀ := by
    rw [matR_eq_ite (by omega : 3 ≤ k + 2)]; simp [diag3Tuple]
  simp_rw [fun l : Fin (k + 1) ↦ perm_submatrix_eq (Equiv.refl _)
    (cycleShiftPerm (by omega) l) (minor1_matR_zero_succ hm (diag3Tuple c₀ c₁ c₂) l)]
  rw [h00, sum_fin_two_defects (0 : Fin (k + 1)) (Fin.last k)
    (by simp [Fin.ext_iff]; omega), hr1, hrL]
  · ring
  · intro l hl0 hlL; have hl0' := fin_val_ne hl0; have hlL' := fin_val_ne hlL
    rw [Fin.val_zero] at hl0'; rw [Fin.val_last] at hlL'
    rw [matR_eq_ite (by omega : 3 ≤ k + 2)]; simp only [Fin.val_zero, Fin.val_succ, zero_add]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Identity `A^{(1)}_n = A_n + (1 - c₀) A_{n-1}` for `3 ≤ n` (``). -/
theorem a3ColOne_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    A3ColOne (n - 1) c₀ c₁ c₂ = A3 n c₀ c₁ c₂ + (1 - c₀) * A3 (n - 1) c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, A3ColOne_def, A3_def, A3_def]; let c := diag3Tuple c₀ c₁ c₂
  rw [perm_eq_add_sum_col_defect (matA (n := m + 1) c) (colOnes (matA (n := m + 1) c) 0) 0
      (fun p q hq ↦ colOnes_apply_ne _ _ hq),
    sum_eq_single_zero Finset.univ 0 (Finset.mem_univ 0)]
  · have h0 : matA (n := m + 1) c 0 0 = c₀ := by rw [matA_eq_ite]; rfl
    rw [colOnes_apply_self, h0, minor1_matA_zero_zero c]
  · intro p _ hp; have hp0 := fin_val_ne hp; rw [Fin.val_zero] at hp0
    have hp1 : matA (n := m + 1) c p 0 = 1 := by
      have := p.isLt; have hz : (0 : Fin (m + 1)).1 = 0 := rfl
      rw [matA_eq_ite]; split_ifs <;> simp only [hz] at * <;> omega
    rw [colOnes_apply_self, hp1, sub_self, zero_mul]
/-- Identity `A^{(1)}_n = B^{(n)}_n` for `3 ≤ n` (``). -/
theorem a3ColOne_eq_b3ColLast {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    A3ColOne (n - 1) c₀ c₁ c₂ = B3ColLast (n - 1) c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, A3ColOne_def, B3ColLast_def]
  let c := diag3Tuple c₀ c₁ c₂; let e := cycleShiftPerm (by omega) (Fin.last m)
  refine perm_submatrix_eq (Equiv.refl (Fin (m + 1))) e ?_
  ext i j; simp only [Matrix.submatrix_apply, Equiv.refl_apply, colOnes_def, Matrix.updateCol_apply]
  have hej := cycleShiftPerm_last_val j; have hj := j.isLt
  by_cases hjl : j = Fin.last m
  · subst hjl; have he0 : e (Fin.last m) = 0 := Fin.ext (by simp [e, hej]); simp [he0]
  · have hej0 : e j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [e, hej, hjl] at this
    rw [ite_eq_right hej0, ite_eq_right hjl, matA_eq_ite, matB_eq_ite (by omega : 3 ≤ m + 1)]
    have hej' : (e j).1 = j.1 + 1 := by simp [e, hej, hjl]
    rw [hej']; exact entry_three_eq (c 0) (c 1) (c 2) 1 (by omega) (by omega) (by omega)
/-- Identity `B^{(1)}_n = A(*)_n + (1 - c₂) A(*)_{n-1}` for `3 ≤ n` (``). -/
theorem b3ColOne_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    B3ColOne (n - 1) c₀ c₁ c₂ = A3 n c₂ c₁ c₀ + (1 - c₂) * A3 (n - 1) c₂ c₁ c₀ := by
  rw [← B3ColLast_eq_B3ColOne_star hn c₂ c₁ c₀, ← a3ColOne_eq_b3ColLast hn c₂ c₁ c₀,
    a3ColOne_eq hn c₂ c₁ c₀]
/-- Identity `A^{(n)}_n = A_{n-1} + A_{(n)}` for `3 ≤ n` (``). -/
theorem a3ColLast_eq {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c₀ c₁ c₂ : R) :
    A3ColLast (n - 1) c₀ c₁ c₂ = A3 (n - 1) c₀ c₁ c₂ + A3Sum n c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, A3ColLast_def, A3_def, A3Sum_def, sumColOnes_def, Nat.add_sub_cancel]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
    colOnes (matA (n := m + 1) (diag3Tuple c₀ c₁ c₂)) (Fin.last m) (Fin.rev j) (Fin.rev i)
  have hM_eq : ∀ i j : Fin (m + 1),
      M i j = if i = 0 then 1 else matA (n := m + 1) (diag3Tuple c₀ c₁ c₂) i j := fun i j ↦ by
    simp only [M, Matrix.of_apply, colOnes_def, Matrix.updateCol_apply]
    have := i.isLt; have := j.isLt
    have hrev : (Fin.rev i = Fin.last m) ↔ i = 0 := by
      simp only [Fin.ext_iff, fin_rev_val, Fin.val_last, Fin.val_zero]; omega
    by_cases hi0 : i = 0
    · rw [ite_eq_left (hrev.2 hi0), ite_eq_left hi0]
    · rw [ite_eq_right (fun h ↦ hi0 (hrev.1 h)), ite_eq_right hi0]; simp only [matA_eq_ite,
        fin_rev_val]; exact entry_three_eq _ _ _ 1 (by omega) (by omega) (by omega)
  have hmin00 : minor1 M 0 0 = matA (n := m) (diag3Tuple c₀ c₁ c₂) := by
    rw [← minor1_matA_zero_zero (diag3Tuple c₀ c₁ c₂)]; ext r col
    simp only [minor1_apply, Fin.succAbove_zero]; rw [hM_eq, ite_eq_right (by simp [Fin.ext_iff])]
  rw [← perm_antiTranspose (colOnes (matA (n := m + 1) (diag3Tuple c₀ c₁ c₂)) (Fin.last m)),
    show (Matrix.of fun i j ↦ colOnes (matA (n := m + 1) (diag3Tuple c₀ c₁ c₂))
      (Fin.last m) (Fin.rev j) (Fin.rev i)) = M from rfl,
    perm_succ_row_zero M, Fin.sum_univ_succ,
    show M 0 0 = 1 by rw [hM_eq]; exact ite_eq_left rfl, one_mul, hmin00]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show M 0 l.succ = 1 by rw [hM_eq]; exact ite_eq_left rfl, one_mul]
  refine perm_submatrix_eq (Equiv.refl _) (cycleShiftPerm (by omega) l) ?_
  rw [← minor1_matA_zero_succ (by omega) (diag3Tuple c₀ c₁ c₂) l]; congr 1; ext r col
  simp only [minor1_apply, Fin.succAbove_zero]; rw [hM_eq, ite_eq_right (by simp [Fin.ext_iff])]
private lemma matA_bandCirc_diff {R : Type*} [One R] {m : ℕ} (hm : 3 ≤ m) (c : Fin 3 → R) :
    (∀ p : Fin (m + 2), p ≠ Fin.last (m + 1) → ∀ q : Fin (m + 2), q ≠ 0 →
      matA (n := m + 2) c p q = bandCirc (n := m + 2) c p q) ∧
    (∀ p : Fin (m + 2), p ≠ Fin.last (m + 1) → p ≠ ⟨m, by omega⟩ →
      matA (n := m + 2) c p 0 = bandCirc (n := m + 2) c p 0) ∧
    (∀ q : Fin (m + 2), q ≠ 0 → q ≠ ⟨1, by omega⟩ →
      matA (n := m + 2) c (Fin.last (m + 1)) q = bandCirc (n := m + 2) c (Fin.last (m + 1)) q) :=
  ⟨fun p hp q hq ↦ matA_apply_of_le c (by
      have := fin_val_ne hp; rw [Fin.val_last] at this
      have := fin_val_ne hq; rw [Fin.val_zero] at this; have := p.isLt; omega),
   fun p hp hpm ↦ matA_apply_of_le c (by
      have := fin_val_ne hp; rw [Fin.val_last] at this
      have := fin_val_ne hpm; change p.1 ≠ m at this; have := p.isLt
      simp only [Fin.val_zero]; omega),
   fun q hq0 hq1 ↦ matA_apply_of_le c (by
      have := fin_val_ne hq0; rw [Fin.val_zero] at this
      have := fin_val_ne hq1; change q.1 ≠ 1 at this; simp only [Fin.val_last]; omega)⟩
/-- Auxiliary identity (``) for `5 ≤ n`. -/
theorem a3_eq_c3 {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    A3 n c₀ c₁ c₂ =
      C3 n c₀ c₁ c₂ + (1 - c₁) * B3 (n - 1) c₀ c₁ c₂ +
        2 * (1 - c₂) * APrime3 (n - 1) c₂ c₁ c₀ + (1 - c₂) ^ 2 * A3 (n - 2) c₂ c₁ c₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, A3_def, C3_def, B3_def, APrime3_def,
    A3_def]
  have hm : 3 ≤ m := by omega
  let c := diag3Tuple c₀ c₁ c₂; let M := bandCirc (n := m + 2) c; let M' := matA (n := m + 2) c
  rcases matA_bandCirc_diff hm c with ⟨hdiff, hcol0, hrowL⟩
  rw [perm_eq_add_sum_row_col_defect M M' (Fin.last (m + 1)) 0 hdiff]
  have hne01 : (0 : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hneLm : Fin.last (m + 1) ≠ (⟨m, by omega⟩ : Fin (m + 2)) := by
    simp [Fin.ext_iff, Fin.val_last]
  have hmem_m := Finset.mem_erase.2 ⟨hneLm.symm, Finset.mem_univ _⟩
  have hmem_1 := Finset.mem_erase.2 ⟨hne01.symm, Finset.mem_univ _⟩
  rcases bandCirc_k3_corners hm c with ⟨hc1, hc2a, hc2b⟩
  rw [sum_eq_add_zero Finset.univ 0 ⟨1, by omega⟩ (Finset.mem_univ _) (Finset.mem_univ _) hne01,
    sum_eq_single_zero _ ⟨m, by omega⟩ hmem_m,
    sum_eq_single_zero _ ⟨1, by omega⟩ hmem_1, sum_eq_single_zero _ ⟨m, by omega⟩ hmem_m]
  · dsimp only [M, M']
    rw [matA_apply_of_lt c (by simp [Fin.val_last]), hc1,
      matA_apply_of_lt c (by simp [Fin.val_last]; omega), hc2a,
      matA_apply_of_lt c (by simp; omega), hc2b,
      minor1_bandCirc_last_zero (by omega : 3 ≤ m + 1) c, ← starTuple_diag3Tuple c₀ c₁ c₂,
      perm_submatrix_eq _ _ (minor1_bandCirc_one_zero_aPrime hm c),
      perm_submatrix_eq _ _ (minor1_bandCirc_penult_zero_aPrime hm c),
      minor2_bandCirc_bottomLeft hm c, perm_reindex Fin.revPerm, starTuple_diag3Tuple,
      show c 1 = c₁ from rfl, show c 2 = c₂ from rfl]; ring
  · intro p hp hpm; dsimp only [M, M']; rw [hcol0 p (Finset.mem_erase.1 hp).1 hpm, sub_self,
      mul_zero, zero_mul]
  · intro q hq hq1; exact Finset.sum_eq_zero fun p _ ↦ by
      dsimp only [M, M']; rw [hrowL q (Finset.mem_erase.1 hq).1 hq1, sub_self, zero_mul, zero_mul]
  · intro p hp hpm; dsimp only [M, M']
    rw [hcol0 p (Finset.mem_erase.1 hp).1 hpm, sub_self, zero_mul]
  · intro q _ hq0 hq1; dsimp only [M, M']; rw [hrowL q hq0 hq1, sub_self, zero_mul]
/-- Single-column defect analog (``) via `matAPrime` for `5 ≤ n`. -/
theorem a3Col_eq_c3Col {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) (q : Fin (m + 2)) :
    perm (colOnes (matA (n := m + 2) (diag3Tuple c₀ c₁ c₂)) q) =
      perm (colOnes (bandCirc (n := m + 2) (diag3Tuple c₀ c₁ c₂)) q) +
        (if hq0 : q.1 = 0 then 0 else (1 - c₁) * perm (colOnes (matB (n := m + 1)
          (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) ⟨q.1 - 1, by omega⟩)) +
        (if hq0 : q.1 = 0 then 0 else (1 - c₂) * perm (colOnes (matAPrime (n := m + 1)
          (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 1, by omega⟩))) +
        (if hq1 : q.1 = 1 then 0 else (1 - c₂) * perm (colOnes (matAPrime (n := m + 1)
          (diag3Tuple c₂ c₁ c₀)) (if _hq0 : q.1 = 0 then 0 else Fin.rev ⟨q.1 - 2, by omega⟩))) +
        (if hq01 : q.1 < 2 then 0 else (1 - c₂) ^ 2 * perm (colOnes (matA (n := m)
          (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 2, by omega⟩))) := by
  let c := diag3Tuple c₀ c₁ c₂; let M := bandCirc (n := m + 2) c; let M' := matA (n := m + 2) c
  rcases matA_bandCirc_diff hm c with ⟨hd, hc, hr⟩
  have hne01 : (0 : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hneLm : Fin.last (m + 1) ≠ (⟨m, by omega⟩ : Fin (m + 2)) := by
    simp [Fin.ext_iff, Fin.val_last]
  rcases bandCirc_k3_corners hm c with ⟨hc1, hbot1, hpen0⟩
  rw [perm_colOnes_two_col_defect M M' (Fin.last (m + 1)) 0 ⟨m, by omega⟩ ⟨1, by omega⟩ q
    hneLm hne01 hd hc hr]
  have ht1 : (colOnes M' q (Fin.last (m + 1)) 0 - colOnes M q (Fin.last (m + 1)) 0) *
      perm (minor1 (colOnes M q) (Fin.last (m + 1)) 0) = if hq0 : q.1 = 0 then 0 else
        (1 - c₁) * perm (colOnes (matB (n := m + 1) (by decide : 1 ≤ 3) c)
          ⟨q.1 - 1, by omega⟩) :=
    colOnes_defect_mul_minor1 M M' (Fin.last (m + 1)) 0 q (q.1 = 0)
      (by simp only [Fin.ext_iff, Fin.val_zero]) fun hq0 ↦ by
      dsimp only [M, M']; rw [matA_apply_of_lt c (by simp [Fin.val_last]), hc1,
        delIdx_zero_pos q hq0, minor1_bandCirc_last_zero (by omega : 3 ≤ m + 1) c,
        show c 1 = c₁ from rfl]
  have ht2 : (colOnes M' q ⟨m, by omega⟩ 0 - colOnes M q ⟨m, by omega⟩ 0) *
      perm (minor1 (colOnes M q) ⟨m, by omega⟩ 0) = if hq0 : q.1 = 0 then 0 else (1 - c₂) *
        perm (colOnes (matAPrime (n := m + 1) (diag3Tuple c₂ c₁ c₀))
          (Fin.rev ⟨q.1 - 1, by omega⟩)) :=
    colOnes_defect_mul_minor1 M M' ⟨m, by omega⟩ 0 q (q.1 = 0)
      (by simp only [Fin.ext_iff, Fin.val_zero]) fun hq0 ↦ by
      dsimp only [M, M']; rw [matA_apply_of_lt c (by simp; omega), hpen0,
        delIdx_zero_pos q hq0, ← starTuple_diag3Tuple c₀ c₁ c₂,
        perm_colOnes_submatrix_eq _ _ (minor1_bandCirc_penult_zero_aPrime hm c)]; rfl
  have ht3 : (colOnes M' q (Fin.last (m + 1)) ⟨1, by omega⟩ -
        colOnes M q (Fin.last (m + 1)) ⟨1, by omega⟩) *
      perm (minor1 (colOnes M q) (Fin.last (m + 1)) ⟨1, by omega⟩) = if hq1 : q.1 = 1 then 0 else
        (1 - c₂) * perm (colOnes (matAPrime (n := m + 1) (diag3Tuple c₂ c₁ c₀))
          (if hq0 : q.1 = 0 then 0 else Fin.rev ⟨q.1 - 2, by omega⟩)) :=
    colOnes_defect_mul_minor1 M M' (Fin.last (m + 1)) ⟨1, by omega⟩ q (q.1 = 1)
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩ fun hq1 ↦ by
      dsimp only [M, M']; rw [matA_apply_of_lt c (by simp [Fin.val_last]; omega), hbot1,
        ← starTuple_diag3Tuple c₀ c₁ c₂,
        perm_colOnes_submatrix_eq _ _ (minor1_bandCirc_one_zero_aPrime hm c)]
      congr 3; ext
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Fin.revPerm_symm, Fin.revPerm_apply]
      by_cases hq0 : q.1 = 0
      · have hq0' : q = 0 := Fin.ext hq0
        have hd0 : delIdx (⟨1, by omega⟩ : Fin (m + 2)) 0 = 0 := by
          ext; rw [delIdx_def, dite_eq_right (by simp), dite_eq_left (by simp)]; simp
        rw [dite_eq_left hq0, hq0', hd0, Fin.rev_zero, cycleShiftPerm_last_val,
          ite_eq_left rfl]; rfl
      · rw [dite_eq_right hq0, delIdx_one_gt q (by omega)]
        have hrev_ne : Fin.rev (⟨q.1 - 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
          intro h; have := congrArg Fin.val h; rw [fin_rev_val, Fin.val_last] at this
          dsimp at this; omega
        rw [cycleShiftPerm_last_val, ite_eq_right hrev_ne, fin_rev_val, fin_rev_val]; dsimp; omega
  have ht4 : (colOnes M' q (Fin.last (m + 1)) ⟨1, by omega⟩ -
        colOnes M q (Fin.last (m + 1)) ⟨1, by omega⟩) *
      (colOnes M' q ⟨m, by omega⟩ 0 - colOnes M q ⟨m, by omega⟩ 0) *
      perm (minor2 (colOnes M q) (Fin.last (m + 1)) ⟨m, by omega⟩ 0 ⟨1, by omega⟩) =
      if hq01 : q.1 < 2 then 0 else (1 - c₂) ^ 2 *
        perm (colOnes (matA (n := m) (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 2, by omega⟩)) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; subst hk
    refine colOnes_defect_mul_minor2 M M' (Fin.last (k + 2)) ⟨k + 1, by omega⟩ 0 ⟨1, by omega⟩ q
      hne01 (q.1 < 2) (by simp only [Fin.ext_iff, Fin.val_zero]; omega) fun hq01 ↦ ?_
    have hdel2 : delIdx (delIdx (0 : Fin (k + 3)) ⟨1, by omega⟩) (delIdx 0 q) =
        ⟨q.1 - 2, by omega⟩ := by
      rw [delIdx_zero_pos ⟨1, by omega⟩ (by simp), delIdx_zero_pos q (by omega)]
      exact delIdx_zero_pos (⟨q.1 - 1, by omega⟩ : Fin (k + 2)) (by simp; omega)
    dsimp only [M, M']; rw [matA_apply_of_lt c (by simp [Fin.val_last]), hbot1,
      matA_apply_of_lt c (by simp), hpen0, hdel2, ← starTuple_diag3Tuple c₀ c₁ c₂,
      perm_colOnes_eq_submatrix _ _ (minor2_bandCirc_bottomLeft hm c),
      starTuple_diag3Tuple, show c 2 = c₂ from rfl]
    simp only [Fin.revPerm_apply]; ring
  rw [ht1, ht2, ht3, ht4]; ring
/-- Auxiliary identity (``) for `5 ≤ n`. -/
theorem b3_eq_shiftedBandCirc {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    B3 n c₀ c₁ c₂ = C3 n c₀ c₁ c₂ + (1 - c₀) * A3 (n - 1) c₀ c₁ c₂ +
      (1 - c₂) * A3 (n - 1) c₂ c₁ c₀ - (1 - c₀) * (1 - c₂) * B3 (n - 2) c₀ c₁ c₂ := by
  rw [c3_eq_b3 hn c₀ c₁ c₂]; ring
/-- Single-column defect analog (``) of `b3_eq_shiftedBandCirc` for `5 ≤ n`. -/
theorem b3Col_eq_shiftedBandCircCol {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) (q : Fin (m + 2)) :
    perm (colOnes (matB (n := m + 2) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) q) =
      perm (colOnes (bandCirc (n := m + 2) (diag3Tuple c₀ c₁ c₂)) q) +
        (if hql : q = Fin.last (m + 1) then 0 else
          (1 - c₀) * perm (colOnes (matA (n := m + 1) (diag3Tuple c₀ c₁ c₂)) ⟨q.1, by
            have := fin_val_ne hql; rw [Fin.val_last] at this; have := q.isLt; omega⟩)) +
        (if hq0 : q.1 = 0 then 0 else (1 - c₂) * perm (colOnes (matA (n := m + 1)
          (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 1, by omega⟩))) -
        (if hq0l : q.1 = 0 ∨ q = Fin.last (m + 1) then 0 else
          (1 - c₀) * (1 - c₂) * perm (colOnes (matB (n := m) (by decide : 1 ≤ 3)
            (diag3Tuple c₀ c₁ c₂)) ⟨q.1 - 1, by
              have := fin_val_ne (not_or.1 hq0l).2; rw [Fin.val_last] at this
              have := q.isLt; omega⟩)) := by
  let c := diag3Tuple c₀ c₁ c₂; let M := matB (n := m + 2) (by decide : 1 ≤ 3) c
  let M' := shiftedBandCirc (n := m + 2) (by decide : 1 ≤ 3) c
  have hne0L : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  rcases matB_shifted_diff (m := m) c with ⟨hd, hc, hr⟩
  have hdef := perm_colOnes_two_col_defect M M' 0 0 (Fin.last (m + 1)) (Fin.last (m + 1)) q
    hne0L hne0L hd hc hr
  have h00 : colOnes M' q 0 0 = colOnes M q 0 0 := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [colOnes_apply_ne _ _ (Ne.symm hq0), colOnes_apply_ne _ _ (Ne.symm hq0)]
      dsimp only [M, M']; rw [matB_apply_of_ne _ c (by simp)]
  have hr0 : (colOnes M' q 0 (Fin.last (m + 1)) - colOnes M q 0 (Fin.last (m + 1))) *
      perm (minor1 (colOnes M q) 0 (Fin.last (m + 1))) = if hql : q = Fin.last (m + 1) then 0 else
        -(1 - c₀) * perm (colOnes (matA (n := m + 1) c) ⟨q.1, by
          have := fin_val_ne hql; rw [Fin.val_last] at this; have := q.isLt; omega⟩) :=
    colOnes_defect_mul_minor1 M M' 0 (Fin.last (m + 1)) q (q = Fin.last (m + 1)) Iff.rfl
      fun hql ↦ by
        have hql' : q.1 < m + 1 := by
          have := fin_val_ne hql; rw [Fin.val_last] at this; have := q.isLt; omega
        dsimp only [M, M']; rw [shiftedBandCirc_apply_topRight (by omega : 1 ≤ m),
          matB_apply_topRight _ c rfl (Fin.val_last (m + 1)), delIdx_last_lt q hql',
          minor1_matB_zero_last (by omega : 2 ≤ m + 1) c, show c 0 = c₀ from rfl]; ring
  have hc0 : (colOnes M' q (Fin.last (m + 1)) 0 - colOnes M q (Fin.last (m + 1)) 0) *
      perm (minor1 (colOnes M q) (Fin.last (m + 1)) 0) = if hq0 : q.1 = 0 then 0 else
        -(1 - c₂) * perm (colOnes (matA (n := m + 1) (diag3Tuple c₂ c₁ c₀))
          (Fin.rev ⟨q.1 - 1, by omega⟩)) :=
    colOnes_defect_mul_minor1 M M' (Fin.last (m + 1)) 0 q (q.1 = 0)
      (by simp only [Fin.ext_iff, Fin.val_zero]) fun hq0 ↦ by
        dsimp only [M, M']
        rw [shiftedBandCirc_apply_botLeft (by omega : 2 ≤ m + 1) c,
          matB_apply_botLeft _ c (Fin.val_last (m + 1)) rfl, delIdx_zero_pos q hq0,
          ← starTuple_diag3Tuple c₀ c₁ c₂,
          perm_colOnes_eq_submatrix _ _ (minor1_matB_last_zero (by omega : 3 ≤ m + 1) c),
          show c 2 = c₂ from rfl]
        simp only [Fin.revPerm_apply]; ring
  have hq2 : (colOnes M' q 0 (Fin.last (m + 1)) - colOnes M q 0 (Fin.last (m + 1))) *
        (colOnes M' q (Fin.last (m + 1)) 0 - colOnes M q (Fin.last (m + 1)) 0) *
        perm (minor2 (colOnes M q) 0 (Fin.last (m + 1)) 0 (Fin.last (m + 1))) =
        if hq0l : q.1 = 0 ∨ q = Fin.last (m + 1) then 0 else (1 - c₀) * (1 - c₂) *
          perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) c) ⟨q.1 - 1, by
            have := fin_val_ne (not_or.1 hq0l).2; rw [Fin.val_last] at this
            have := q.isLt; omega⟩) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; subst hk
    refine colOnes_defect_mul_minor2 M M' 0 (Fin.last (k + 2)) 0 (Fin.last (k + 2)) q hne0L
      (q.1 = 0 ∨ q = Fin.last (k + 2)) (by simp only [Fin.ext_iff, Fin.val_zero]) fun hq0l ↦ ?_
    have hq0l' := not_or.1 hq0l
    have hql' : q.1 < k + 2 := by
      have := fin_val_ne hq0l'.2; rw [Fin.val_last] at this; have := q.isLt; omega
    have hdel2 : delIdx (delIdx (0 : Fin (k + 3)) (Fin.last (k + 2))) (delIdx 0 q) =
        ⟨q.1 - 1, by omega⟩ := by
      have hdL : delIdx (0 : Fin (k + 3)) (Fin.last (k + 2)) = Fin.last (k + 1) := by
        ext; rw [delIdx_def, dite_eq_left (by simp [Fin.val_last])]; simp [Fin.val_last]
      rw [hdL, delIdx_zero_pos q hq0l'.1]; exact delIdx_last_lt _ (by dsimp; omega)
    dsimp only [M, M']
    rw [shiftedBandCirc_apply_topRight (by omega : 1 ≤ k + 1),
      shiftedBandCirc_apply_botLeft (by omega : 2 ≤ k + 2) c,
      matB_apply_topRight _ c rfl (Fin.val_last (k + 2)),
      matB_apply_botLeft _ c (Fin.val_last (k + 2)) rfl, hdel2, minor2_matB_corners hm c,
      show c 0 = c₀ from rfl, show c 2 = c₂ from rfl]; ring
  rw [perm_colOnes_shiftedBandCirc_eq (by omega : 3 ≤ m + 2) c q, h00, sub_self, zero_mul,
    hr0, hc0, hq2] at hdef
  dsimp only [c, M] at hdef; split_ifs at hdef ⊢ <;> linear_combination -hdef
/-- Auxiliary identity (``) expressing `C^{(1)}_n` via `R_n` for `4 ≤ n`. -/
theorem c3ColOne_eq_r3 {R : Type*} [CommRing R] {n : ℕ} (hn : 4 ≤ n) (c₀ c₁ c₂ : R) :
    C3ColOne (n - 1) c₀ c₁ c₂ = R3 n c₀ c₁ c₂ + (1 - c₁) * B3 (n - 1) c₀ c₁ c₂ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, C3ColOne_def, R3_def, B3_def]; let c := diag3Tuple c₀ c₁ c₂
  rw [← perm_colOnes_shiftedBandCirc_eq (by omega : 3 ≤ m + 1) c 0,
    perm_eq_add_sum_col_defect (matR (n := m + 1) c)
      (colOnes (shiftedBandCirc (n := m + 1) (by decide : 1 ≤ 3) c) 0) 0
      (fun p q hq ↦ by rw [colOnes_apply_ne _ _ hq, matR_apply_of_ne c (by simp [hq])]),
    sum_eq_single_zero Finset.univ 0 (Finset.mem_univ 0)]
  · have hr00 : matR (n := m + 1) c 0 0 = c₁ := by
      rw [matR_eq_ite (by omega : 3 ≤ m + 1), ite_eq_right (by simp; omega), ite_eq_left rfl]; rfl
    rw [colOnes_apply_self, hr00, minor1_matR_zero_zero (by omega : 3 ≤ m) c]
  · intro p _ hp; have hp0 := fin_val_ne hp; rw [Fin.val_zero] at hp0
    rw [colOnes_apply_self, matR_apply_colZero_pos c (Nat.pos_of_ne_zero hp0) rfl,
      sub_self, zero_mul]
/-- Auxiliary identity (``) expressing `C^{(1)}_n` via `B_n` for `5 ≤ n`. -/
theorem c3ColOne_eq_b3 {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    C3ColOne (n - 1) c₀ c₁ c₂ = B3 n c₀ c₁ c₂ + (1 - c₁) * B3 (n - 1) c₀ c₁ c₂ -
      (1 - c₀) * (1 - c₂) * B3 (n - 2) c₀ c₁ c₂ := by
  rw [c3ColOne_eq_r3 (by omega : 4 ≤ n) c₀ c₁ c₂, r3_eq hn c₀ c₁ c₂]; ring
private lemma perm_colOnes_matAPrime_eq {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) (l : Fin (m + 1)) :
    perm (colOnes (matAPrime (n := m + 1) (diag3Tuple c₂ c₁ c₀)) l) =
      perm (colOnes (matA (n := m + 1) (diag3Tuple c₂ c₁ c₀)) l) +
        if _hl0 : l.1 = 0 then 0 else (c₀ - 1) * perm (colOnes (matB (n := m)
          (by decide : 1 ≤ 3) (diag3Tuple c₂ c₁ c₀)) ⟨l.1 - 1, by have := l.isLt; omega⟩) := by
  let c' := diag3Tuple c₂ c₁ c₀
  by_cases hl0 : l.1 = 0
  · have hl0' : l = 0 := Fin.ext hl0; rw [dite_eq_left hl0, add_zero, hl0']; congr 1; ext i j
    by_cases hj : j = 0 <;> simp [hj]
  · rw [dite_eq_right hl0]; have hl0' : l ≠ 0 := fun h ↦ hl0 (congrArg Fin.val h)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [perm_eq_add_sum_col_defect (colOnes (matA (n := k + 2) c') l)
        (colOnes (matAPrime (n := k + 2) c') l) 0 (fun p j hj ↦ by
          by_cases hjl : j = l <;> simp [hjl, hj]),
      sum_eq_single_zero Finset.univ (Fin.last (k + 1)) (Finset.mem_univ _)]
    · rw [colOnes_apply_ne _ _ (Ne.symm hl0'), colOnes_apply_ne _ _ (Ne.symm hl0'),
        matAPrime_apply_botLeft c' (Fin.val_last (k + 1)) rfl, matA_apply_of_lt c' (by simp),
        minor1_colOnes_ne (n := k) _ _ hl0', delIdx_zero_pos l hl0,
        minor1_matA_last_zero hm c']; rfl
    · intro p _ hpl; have hpl' := fin_val_ne hpl; rw [Fin.val_last] at hpl'
      rw [colOnes_apply_ne _ _ (Ne.symm hl0'), colOnes_apply_ne _ _ (Ne.symm hl0'),
        matAPrime_apply_of_ne c' (fun h ↦ hpl' h.1), sub_self, zero_mul]
private lemma perm_colOnes_matB_star_k3 {R : Type*} [CommSemiring R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) (k : Fin m) :
    perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₂ c₁ c₀)) k) =
      perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) (Fin.rev k)) := by
  rw [← starTuple_diag3Tuple c₀ c₁ c₂, ← perm_reindex Fin.revPerm]
  congr 1; ext i j; simp only [colOnes_def, Matrix.updateCol_apply, Matrix.submatrix_apply,
    Fin.revPerm_apply, matB_star_k3 hm]
  by_cases hj : j = Fin.rev k
  · simp [hj]
  · have hjk : Fin.rev j ≠ k := fun h ↦ hj (by simpa using congrArg Fin.rev h)
    simp [hj, hjk]
private lemma fin_rev_rev_sub_one {m k : ℕ} (hk : k < m) (hkm : k < m + 1)
    (h : (Fin.rev (⟨k, hkm⟩ : Fin (m + 1))).1 - 1 < m) :
    Fin.rev (⟨(Fin.rev (⟨k, hkm⟩ : Fin (m + 1))).1 - 1, h⟩ : Fin m) = ⟨k, hk⟩ := by
  ext; simp only [Fin.val_rev]; omega
/-- Explicit `matA`/`matB` expanded form of Eq. (``) for `5 ≤ n = m + 2`. -/
theorem a3Col_eq_c3Col_expanded {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) (q : Fin (m + 2)) :
    perm (colOnes (matA (n := m + 2) (diag3Tuple c₀ c₁ c₂)) q) =
      perm (colOnes (bandCirc (n := m + 2) (diag3Tuple c₀ c₁ c₂)) q) +
        (if hq0 : q.1 = 0 then 0 else (1 - c₁) * perm (colOnes (matB (n := m + 1)
          (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) ⟨q.1 - 1, by omega⟩)) +
        (if hq01 : q.1 < 2 then 0 else (1 - c₂) ^ 2 * perm (colOnes (matA (n := m)
          (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 2, by omega⟩))) +
        (1 - c₂) * ((if hq0 : q.1 = 0 then 0 else perm (colOnes (matA (n := m + 1)
          (diag3Tuple c₂ c₁ c₀)) (Fin.rev ⟨q.1 - 1, by omega⟩))) + (if hq1 : q.1 = 1 then 0 else
          perm (colOnes (matA (n := m + 1) (diag3Tuple c₂ c₁ c₀))
            (if _hq0 : q.1 = 0 then 0 else Fin.rev ⟨q.1 - 2, by omega⟩)))) -
        (1 - c₀) * (1 - c₂) * ((if hq0l : q.1 = 0 ∨ q = Fin.last (m + 1) then 0 else
          perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) ⟨q.1 - 1, by
            have := fin_val_ne (not_or.1 hq0l).2; rw [Fin.val_last] at this
            have := q.isLt; omega⟩)) + (if hq01 : q.1 < 2 then 0 else perm (colOnes
          (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) ⟨q.1 - 2, by omega⟩))) := by
  have h := a3Col_eq_c3Col hm c₀ c₁ c₂ q
  by_cases hq0 : q.1 = 0
  · have hap0 := perm_colOnes_matAPrime_eq hm c₀ c₁ c₂ 0
    rw [dite_eq_left (Fin.val_zero (m + 1)), add_zero] at hap0
    rw [dite_eq_left hq0, dite_eq_left hq0, dite_eq_right (by omega : q.1 ≠ 1),
      dite_eq_left hq0, dite_eq_left (by omega : q.1 < 2), hap0] at h
    rw [dite_eq_left hq0, dite_eq_left (by omega : q.1 < 2), dite_eq_left hq0,
      dite_eq_right (by omega : q.1 ≠ 1), dite_eq_left hq0, dite_eq_left (Or.inl hq0),
      dite_eq_left (by omega : q.1 < 2)]
    linear_combination h
  · by_cases hq1 : q.1 = 1
    · have hql : q ≠ Fin.last (m + 1) := by
        intro e; have := congrArg Fin.val e; rw [Fin.val_last] at this; omega
      have hap1 := perm_colOnes_matAPrime_eq hm c₀ c₁ c₂ (Fin.rev ⟨q.1 - 1, by omega⟩)
      rw [dite_eq_right (by rw [fin_rev_val]; dsimp; omega),
        perm_colOnes_matB_star_k3 hm c₀ c₁ c₂, fin_rev_rev_sub_one (by omega)] at hap1
      rw [dite_eq_right hq0, dite_eq_right hq0, dite_eq_left hq1,
        dite_eq_left (by omega : q.1 < 2), hap1] at h
      rw [dite_eq_right hq0, dite_eq_left (by omega : q.1 < 2), dite_eq_right hq0,
        dite_eq_left hq1, dite_eq_right (not_or.2 ⟨hq0, hql⟩),
        dite_eq_left (by omega : q.1 < 2)]
      linear_combination h
    · have hge2 : ¬ q.1 < 2 := by omega
      have hap2 := perm_colOnes_matAPrime_eq hm c₀ c₁ c₂ (Fin.rev ⟨q.1 - 2, by omega⟩)
      rw [dite_eq_right (by rw [fin_rev_val]; dsimp; have := q.isLt; omega),
        perm_colOnes_matB_star_k3 hm c₀ c₁ c₂,
        fin_rev_rev_sub_one (by have := q.isLt; omega)] at hap2
      rw [dite_eq_right hq0, dite_eq_right hq0, dite_eq_right hq1, dite_eq_right hq0,
        dite_eq_right hge2, hap2] at h
      by_cases hql : q = Fin.last (m + 1)
      · have hqval : q.1 = m + 1 := by rw [hql, Fin.val_last]
        have hap1 := perm_colOnes_matAPrime_eq hm c₀ c₁ c₂ (Fin.rev ⟨q.1 - 1, by omega⟩)
        rw [dite_eq_left (by rw [fin_rev_val]; dsimp; omega), add_zero] at hap1
        rw [hap1] at h
        rw [dite_eq_right hq0, dite_eq_right hge2, dite_eq_right hq0, dite_eq_right hq1,
          dite_eq_right hq0, dite_eq_left (Or.inr hql), dite_eq_right hge2]
        linear_combination h
      · have hqval : q.1 < m + 1 := by
          have := fin_val_ne hql; rw [Fin.val_last] at this; have := q.isLt; omega
        have hap1 := perm_colOnes_matAPrime_eq hm c₀ c₁ c₂ (Fin.rev ⟨q.1 - 1, by omega⟩)
        rw [dite_eq_right (by rw [fin_rev_val]; dsimp; omega),
          perm_colOnes_matB_star_k3 hm c₀ c₁ c₂, fin_rev_rev_sub_one (by omega)] at hap1
        rw [hap1] at h
        rw [dite_eq_right hq0, dite_eq_right hge2, dite_eq_right hq0, dite_eq_right hq1,
          dite_eq_right hq0, dite_eq_right (not_or.2 ⟨hq0, hql⟩), dite_eq_right hge2]
        linear_combination h
private lemma sum_colOnes_matAPrime_star {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (c₀ c₁ c₂ : R) :
    (∑ l : Fin (m + 1), perm (colOnes (matAPrime (n := m + 1) (diag3Tuple c₂ c₁ c₀)) l)) =
      A3Sum (m + 2) c₂ c₁ c₀ - (1 - c₀) * B3Sum (m + 1) c₀ c₁ c₂ := by
  rw [A3Sum_def, B3Sum_def, sumColOnes_def, sumColOnes_def,
    show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  simp_rw [perm_colOnes_matAPrime_eq hm c₀ c₁ c₂, Finset.sum_add_distrib, mul_dite_zero_left]
  rw [← Finset.mul_sum, sum_fin_succ_zero (fun k : Fin m ↦
      perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) (diag3Tuple c₂ c₁ c₀)) k))]
  have hstar := B3Sum_star (by omega : 4 ≤ m + 1) c₀ c₁ c₂
  rw [B3Sum_def, B3Sum_def, sumColOnes_def, sumColOnes_def, Nat.add_sub_cancel] at hstar
  rw [hstar]; ring
end AuxiliaryIdentities

/-! ### Main Theorem (``, ``..``) -/
section MainTheorem
/-- Main Theorem formula (``) expressing `C_n` via `B_n`, `A_{n-1}`, `A(*)_{n-1}`,
and `B_{n-2}` for `5 ≤ n`. -/
theorem c3_formula_k3 {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    C3 n c₀ c₁ c₂ =
      B3 n c₀ c₁ c₂ + (c₀ - 1) * A3 (n - 1) c₀ c₁ c₂ + (c₂ - 1) * A3 (n - 1) c₂ c₁ c₀ +
        (c₀ - 1) * (c₂ - 1) * B3 (n - 2) c₀ c₁ c₂ := c3_eq_b3 hn c₀ c₁ c₂
/-- Main Theorem recurrence (``) for `4 ≤ n`. -/
theorem rea_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 4 ≤ n) (c₀ c₁ c₂ : R) :
    A3 n c₀ c₁ c₂ =
      A3Sum n c₀ c₁ c₂ - (1 - c₂) * A3ColTwo (n - 2) c₀ c₁ c₂ +
        (c₀ + c₁ - 1) * A3 (n - 1) c₀ c₁ c₂ - (1 - c₀) * (1 - c₁) * A3 (n - 2) c₀ c₁ c₂ := by
  have ha1 := a3ColOne_eq (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  rw [show n - 1 - 1 = n - 2 by omega] at ha1
  rw [a3_laplace_row_zero (by omega : 3 ≤ n) c₀ c₁ c₂, ha1]; ring
/-- Main Theorem recurrence (``) for `5 ≤ n`. -/
theorem reb_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 5 ≤ n) (c₀ c₁ c₂ : R) :
    B3 n c₀ c₁ c₂ =
      B3Sum n c₀ c₁ c₂ + c₁ * B3 (n - 1) c₀ c₁ c₂ - (1 - c₀) * A3 (n - 1) c₀ c₁ c₂ -
        (1 - c₂) * A3 (n - 1) c₂ c₁ c₀ - (1 - c₀) ^ 2 * A3 (n - 2) c₀ c₁ c₂ -
        (1 - c₂) ^ 2 * A3 (n - 2) c₂ c₁ c₀ + (1 - c₀) * (1 - c₂) * B3 (n - 2) c₀ c₁ c₂ := by
  have h1 : n - 1 - 1 = n - 2 := by omega
  have hr := r3_eq hn c₀ c₁ c₂; have hb1 := b3ColOne_eq (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  have ha1 := a3ColOne_eq (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  have hba := a3ColOne_eq_b3ColLast (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  rw [h1] at hb1 ha1 hba; rw [r3_laplace_row_zero hn c₀ c₁ c₂, hb1, ← hba, ha1] at hr
  linear_combination -hr
/-- Main Theorem auxiliary relation (``) for `7 ≤ n`. -/
theorem rea_colTwo_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3ColTwo (n - 2) c₀ c₁ c₂ =
      C3ColOne (n - 2) c₀ c₁ c₂ + (1 - c₁) * A3 (n - 2) c₂ c₁ c₀ +
        (1 - c₂) * A3Sum (n - 2) c₂ c₁ c₀ + (1 + c₀ - c₁) * (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ -
        (1 - c₀) * (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, Nat.add_sub_cancel,
    A3ColTwo_def, C3ColOne_def, dite_eq_left (by omega : 2 ≤ k + 1 + 2)]
  let c := diag3Tuple c₀ c₁ c₂
  have hq := a3Col_eq_c3Col (by omega : 3 ≤ k + 1) c₀ c₁ c₂ ⟨1, by omega⟩
  rw [dite_eq_right (by change (1 : ℕ) ≠ 0; omega), dite_eq_right (by change (1 : ℕ) ≠ 0; omega),
    dite_eq_left (by change (1 : ℕ) = 1; rfl), add_zero,
    dite_eq_left (by change (1 : ℕ) < 2; omega), add_zero] at hq
  have hcirc : perm (colOnes (bandCirc (n := k + 3) c) ⟨1, by omega⟩) =
      perm (colOnes (bandCirc (n := k + 3) c) 0) :=
    perm_colOnes_circulant_eq_zero (by omega : 0 < k + 3) (bandRow c) ⟨1, by omega⟩
  have hb1 : perm (colOnes (matB (n := k + 2) (by decide : 1 ≤ 3) c) ⟨1 - 1, by omega⟩) =
      A3 (k + 2) c₂ c₁ c₀ + (1 - c₂) * A3 (k + 1) c₂ c₁ c₀ := by
    have h := b3ColOne_eq (by omega : 3 ≤ k + 2) c₀ c₁ c₂
    rwa [show k + 2 - 1 = k + 1 by omega, B3ColOne_def] at h
  have hap : perm (colOnes (matAPrime (n := k + 2) (diag3Tuple c₂ c₁ c₀))
      (Fin.rev ⟨1 - 1, by omega⟩)) =
      A3ColLast (k + 1) c₂ c₁ c₀ + (c₀ - 1) * B3ColLast k c₂ c₁ c₀ := by
    have hrev : Fin.rev (⟨1 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
    rw [hrev, perm_colOnes_matAPrime_eq (by omega : 3 ≤ k + 1) c₀ c₁ c₂ (Fin.last (k + 1)),
      dite_eq_right (by simp), A3ColLast_def, B3ColLast_def]; rfl
  have halast := a3ColLast_eq (by omega : 3 ≤ k + 2) c₂ c₁ c₀
  rw [show k + 2 - 1 = k + 1 by omega] at halast
  have hblast : B3ColLast k c₂ c₁ c₀ = A3 (k + 1) c₂ c₁ c₀ + (1 - c₂) * A3 k c₂ c₁ c₀ := by
    have h1 := a3ColOne_eq_b3ColLast (by omega : 3 ≤ k + 1) c₂ c₁ c₀
    have h2 := a3ColOne_eq (by omega : 3 ≤ k + 1) c₂ c₁ c₀
    rw [Nat.add_sub_cancel] at h1 h2; rw [← h1, h2]
  rw [hq, hcirc, hb1, hap, halast, hblast]; ring
private lemma c3ColOne_eq_a3 {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) (c₀ c₁ c₂ : R) :
    C3ColOne (m + 1) c₀ c₁ c₂ = A3 (m + 2) c₀ c₁ c₂ + (1 - c₀) * A3 (m + 1) c₀ c₁ c₂ -
        (1 - c₂) * A3 (m + 1) c₂ c₁ c₀ - (1 - c₂) ^ 2 * A3 m c₂ c₁ c₀ := by
  have hq0 := a3Col_eq_c3Col hm c₀ c₁ c₂ 0
  rw [dite_eq_left (show (0 : Fin (m + 2)).1 = 0 from rfl),
    dite_eq_left (show (0 : Fin (m + 2)).1 = 0 from rfl),
    dite_eq_right (show (0 : Fin (m + 2)).1 ≠ 1 by simp),
    dite_eq_left (show (0 : Fin (m + 2)).1 = 0 from rfl),
    dite_eq_left (show (0 : Fin (m + 2)).1 < 2 by simp), add_zero, add_zero] at hq0
  have ha1 := a3ColOne_eq (by omega : 3 ≤ m + 2) c₀ c₁ c₂
  have ha1s := a3ColOne_eq (by omega : 3 ≤ m + 1) c₂ c₁ c₀
  rw [show m + 2 - 1 = m + 1 by omega] at ha1; rw [Nat.add_sub_cancel] at ha1s
  rw [A3ColOne_def] at ha1 ha1s
  have hap0 := perm_colOnes_matAPrime_eq (by omega : 3 ≤ m) c₀ c₁ c₂ 0
  rw [dite_eq_left (show (0 : Fin (m + 1)).1 = 0 from rfl), add_zero] at hap0
  rw [hap0, ha1s] at hq0; rw [C3ColOne_def]; rw [ha1] at hq0; linear_combination -hq0
/-- Main Theorem recurrence (``) for `7 ≤ n`. -/
theorem rea_sum_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3Sum n c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3ColTwo (n - 2) c₀ c₁ c₂ +
        A3 (n - 1) c₀ c₁ c₂ + 2 * (1 - c₂) * A3Sum (n - 1) c₂ c₁ c₀ +
        (1 - c₁) * B3Sum (n - 1) c₀ c₁ c₂ + (1 - c₀) * A3 (n - 2) c₀ c₁ c₂ +
        (c₁ + c₂ - 2) * A3 (n - 2) c₂ c₁ c₀ - c₂ * (1 - c₂) * A3Sum (n - 2) c₂ c₁ c₀ -
        2 * (1 - c₀) * (1 - c₂) * B3Sum (n - 2) c₀ c₁ c₂ -
        (2 + c₀ - c₁ - c₂) * (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ +
        (1 - c₀) * (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ := by
  have hcol2 := rea_colTwo_eq hn c₀ c₁ c₂; obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hc1 := c3ColOne_eq_a3 (by omega : 3 ≤ k + 1) c₀ c₁ c₂
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, Nat.add_sub_cancel] at hcol2
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, Nat.add_sub_cancel, A3Sum_def, sumColOnes_def,
    show k + 4 - 1 = k + 3 by omega]
  let c' := diag3Tuple c₂ c₁ c₀
  simp_rw [a3Col_eq_c3Col (by omega : 3 ≤ k + 1) c₀ c₁ c₂, Finset.sum_add_distrib,
    mul_dite_zero_left]
  rw [sum_colOnes_bandCirc (by omega : 1 ≤ k + 2) c₀ c₁ c₂,
    ← Finset.mul_sum, sum_fin_succ_zero (fun j : Fin (k + 2) ↦
      perm (colOnes (matB (n := k + 2) (by decide : 1 ≤ 3) (diag3Tuple c₀ c₁ c₂)) j)),
    sum_colOnes_matB (k + 2) c₀ c₁ c₂, ← Finset.mul_sum,
    sum_fin_succ_zero (fun j : Fin (k + 2) ↦
      perm (colOnes (matAPrime (n := k + 2) c') (Fin.rev j))),
    sum_fin_rev (fun j : Fin (k + 2) ↦ perm (colOnes (matAPrime (n := k + 2) c') j)),
    ← Finset.mul_sum, sum_fin_skip_one_rev (fun j : Fin (k + 2) ↦
      perm (colOnes (matAPrime (n := k + 2) c') j)),
    sum_colOnes_matAPrime_star (by omega : 3 ≤ k + 1) c₀ c₁ c₂, ← Finset.mul_sum,
    sum_fin_two_plus_zero (fun j : Fin (k + 1) ↦ perm (colOnes (matA (n := k + 1) c') (Fin.rev j))),
    sum_fin_rev (fun j : Fin (k + 1) ↦ perm (colOnes (matA (n := k + 1) c') j)),
    sum_colOnes_matA (k + 1) c₂ c₁ c₀,
    show ((k + 3 : ℕ) : R) = ((k + 1 : ℕ) : R) + 1 + 1 by push_cast; ring]
  linear_combination -hcol2 + hc1
/-- Main Theorem recurrence (``) for `6 ≤ n`. -/
theorem reb_sum_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n) (c₀ c₁ c₂ : R) :
    B3Sum n c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3 (n - 1) c₀ c₁ c₂ +
        A3 (n - 1) c₂ c₁ c₀ + (1 - c₀) * A3Sum (n - 1) c₀ c₁ c₂ +
        (1 - c₂) * A3Sum (n - 1) c₂ c₁ c₀ - (1 - c₀) * (1 - c₂) * B3Sum (n - 2) c₀ c₁ c₂ -
        (1 - c₀) ^ 2 * A3 (n - 3) c₀ c₁ c₂ - (1 - c₂) ^ 2 * A3 (n - 3) c₂ c₁ c₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 3 ≤ m := by omega
  have hc1 := c3ColOne_eq_a3 hm c₀ c₁ c₂; have hc1s := c3ColOne_eq_a3 hm c₂ c₁ c₀
  have hstar := C3ColOne_star (by omega : 3 ≤ m + 2) c₀ c₁ c₂
  rw [show m + 2 - 1 = m + 1 by omega] at hstar; rw [hstar] at hc1s
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel,
    B3Sum_def, sumColOnes_def, show m + 3 - 1 = m + 2 by omega]
  let c := diag3Tuple c₀ c₁ c₂; let c' := diag3Tuple c₂ c₁ c₀
  simp_rw [b3Col_eq_shiftedBandCircCol hm c₀ c₁ c₂, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_dite_zero_left]
  rw [sum_colOnes_bandCirc (by omega : 1 ≤ m + 1) c₀ c₁ c₂, ← Finset.mul_sum,
    sum_fin_castSucc_last (fun k : Fin (m + 1) ↦ perm (colOnes (matA (n := m + 1) c) k)),
    sum_colOnes_matA (m + 1) c₀ c₁ c₂, ← Finset.mul_sum,
    sum_fin_succ_zero (fun k : Fin (m + 1) ↦ perm (colOnes (matA (n := m + 1) c') (Fin.rev k))),
    sum_fin_rev (fun k : Fin (m + 1) ↦ perm (colOnes (matA (n := m + 1) c') k)),
    sum_colOnes_matA (m + 1) c₂ c₁ c₀, ← Finset.mul_sum,
    sum_fin_skip_zero_last (fun k : Fin m ↦
      perm (colOnes (matB (n := m) (by decide : 1 ≤ 3) c) k)),
    sum_colOnes_matB m c₀ c₁ c₂, show ((m + 2 : ℕ) : R) = (m : R) + 1 + 1 by push_cast; ring]
  linear_combination hc1 + hc1s
/-- Main Theorem recurrence (``) for `6 ≤ n`. -/
theorem rec_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n) (c₀ c₁ c₂ : R) :
    C3ColOne (n - 1) c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3 (n - 1) c₀ c₁ c₂ +
        A3 (n - 1) c₂ c₁ c₀ + B3 (n - 1) c₀ c₁ c₂ +
        (1 - c₀) * (A3Sum (n - 1) c₀ c₁ c₂ - A3 (n - 1) c₀ c₁ c₂) +
        (1 - c₂) * (A3Sum (n - 1) c₂ c₁ c₀ - A3 (n - 1) c₂ c₁ c₀) -
        (1 - c₀) * (1 - c₂) * B3Sum (n - 2) c₀ c₁ c₂ -
        (1 - c₀) ^ 2 * (A3 (n - 2) c₀ c₁ c₂ + A3 (n - 3) c₀ c₁ c₂) -
        (1 - c₂) ^ 2 * (A3 (n - 2) c₂ c₁ c₀ + A3 (n - 3) c₂ c₁ c₀) := by
  have hc := c3ColOne_eq_b3 (by omega : 5 ≤ n) c₀ c₁ c₂
  have hb := reb_eq (by omega : 5 ≤ n) c₀ c₁ c₂
  have hbs := reb_sum_eq hn c₀ c₁ c₂; linear_combination hc + hb + hbs
end MainTheorem

/-! ### Appendix: `(*)`-conjugated recurrence equations (``, ``,
``) -/
section AppendixStar

/-- Appendix `(*)`-conjugated recurrence (``) for `4 ≤ n`. -/
theorem rea_star_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 4 ≤ n) (c₀ c₁ c₂ : R) :
    A3 n c₂ c₁ c₀ =
      A3Sum n c₂ c₁ c₀ - (1 - c₀) * A3ColTwo (n - 2) c₂ c₁ c₀ +
        (c₂ + c₁ - 1) * A3 (n - 1) c₂ c₁ c₀ - (1 - c₂) * (1 - c₁) * A3 (n - 2) c₂ c₁ c₀ :=
  rea_eq hn c₂ c₁ c₀

/-- Appendix `(*)`-conjugated recurrence (``) for `7 ≤ n`. -/
theorem rea_sum_star_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3Sum n c₂ c₁ c₀ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3ColTwo (n - 2) c₂ c₁ c₀ +
        A3 (n - 1) c₂ c₁ c₀ + 2 * (1 - c₀) * A3Sum (n - 1) c₀ c₁ c₂ +
        (1 - c₁) * B3Sum (n - 1) c₀ c₁ c₂ + (1 - c₂) * A3 (n - 2) c₂ c₁ c₀ +
        (c₁ + c₀ - 2) * A3 (n - 2) c₀ c₁ c₂ - c₀ * (1 - c₀) * A3Sum (n - 2) c₀ c₁ c₂ -
        2 * (1 - c₀) * (1 - c₂) * B3Sum (n - 2) c₀ c₁ c₂ -
        (2 + c₂ - c₁ - c₀) * (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ +
        (1 - c₂) * (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ := by
  have h := rea_sum_eq hn c₂ c₁ c₀
  have hc1s := C3ColOne_star (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  rw [show n - 1 - 1 = n - 2 by omega] at hc1s
  rw [hc1s, B3Sum_star (by omega : 4 ≤ n - 1) c₀ c₁ c₂,
    B3Sum_star (by omega : 4 ≤ n - 2) c₀ c₁ c₂] at h
  linear_combination h

/-- Appendix `(*)`-conjugated auxiliary relation (``) for `7 ≤ n`. -/
theorem rea_colTwo_star_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3ColTwo (n - 2) c₂ c₁ c₀ =
      C3ColOne (n - 2) c₀ c₁ c₂ + (1 - c₁) * A3 (n - 2) c₀ c₁ c₂ +
        (1 - c₀) * A3Sum (n - 2) c₀ c₁ c₂ +
        (1 + c₂ - c₁) * (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ -
        (1 - c₂) * (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ := by
  have h := rea_colTwo_eq hn c₂ c₁ c₀
  have hc1s := C3ColOne_star (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  rw [show n - 1 - 1 = n - 2 by omega] at hc1s; rwa [hc1s] at h
end AppendixStar
end Papers.arxiv_2109_01740
