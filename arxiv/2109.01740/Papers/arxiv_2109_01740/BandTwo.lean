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
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Permanents with a Band of Two Diagonals (`k = 2`) and Ménage Numbers

Exact recursive formulas for the permanent of an `n × n` circulant matrix with a band of two
any-value diagonals `(c₀, c₁)` inside an all-ones matrix, together with the bivariate permanental
polynomial and classical / straight ménage numbers (`U_n` and `V_n`) from Section 5 of
Kocharovsky, Kocharovsky, Martyanov, and Tarasov (`arXiv:2109.01740v1`).

## Main declarations

* `diag2Tuple`, `C2`, `A2`, `A2ColOne`, `A2Sum`: shorthand notation for `k = 2` diagonal tuples,
  circulant permanent `C_n`, corner-truncated permanent `A_n`, unity-column defect permanent
  `A^{(1)}_{n+1}`, and defect sum `A_{(n)}`.
* `A2_one`, `A2ColOne_zero`, `A2Sum_one`, `A2_two`, `A2ColOne_one`, `A2Sum_two`: initial
  conditions at `n = 1` (``) and `n = 2` (``).
* `C2_eq_A2_sub_of_two_le`, `A2_laplace_of_two_le`, `perm_colOnes_bandCirc_k2`,
  `A2ColOne_eq_A2_sub_of_two_le`, `A2ColOne_laplace_of_two_le`, `A2_star_eq_of_two_le`:
  auxiliary identities (``..``).
* `C2_eq_of_two_le`, `A2_rec_of_two_le`, `A2ColOne_rec_of_two_le`, `A2Sum_rec_of_two_le`,
  `A2Sum_star_rec_of_two_le`: Proposition 2 (``, ``).
* `menagePolyCoeff`, `C2_eq_sum_menagePolyCoeff`: bivariate permanental polynomial expansion
  (Remark 2.1, ``).
* `menageNumber`, `straightMenageNumber`, `menageNumber_eq_card_twoDiscordant`,
  `straightMenageNumber_eq_card_straightTwoDiscordant`,
  `straightMenageNumber_eq_card_straightTwoDiscordant_min`,
  `menageNumber_eq_sub_straightMenageNumber`, `straightMenageNumber_rec`, `menageNumber_rec`,
  `menage_rec_five_ne`: ménage numbers `U_n` (OEIS A000179), straight ménage numbers `V_n`
  (OEIS A000271), their recurrences, and the `n = 5` boundary counterexample (Remark 2.2,
  ``..``).

## Source correspondence

Corresponds to `main.tex`, Section 5 (lines 273–383):
* ``: `diag2Tuple`, `C2`.
* ``: `C2_eq_of_two_le`.
* ``: `A2_rec_of_two_le`, `A2ColOne_rec_of_two_le`, `A2Sum_rec_of_two_le`,
  `A2Sum_star_rec_of_two_le`.
* ``, ``: `A2_one`, `A2ColOne_zero`, `A2Sum_one`, `A2_two`,
  `A2ColOne_one`, `A2Sum_two`, `A2_star_two`.
* ``..``: `C2_eq_A2_sub_of_two_le`, `A2_laplace_of_two_le`,
  `perm_colOnes_bandCirc_k2`, `A2ColOne_eq_A2_sub_of_two_le`, `A2ColOne_laplace_of_two_le`,
  `A2_star_eq_of_two_le`.
* `` (Remark 2.1): `menagePolyCoeff`, `C2_eq_sum_menagePolyCoeff`.
* ``..`` (Remark 2.2): `menageNumber`,
  `straightMenageNumber`, `menageNumber_eq_menagePolyCoeff`, `menageNumber_eq_card_twoDiscordant`,
  `straightMenageNumber_eq_card_straightTwoDiscordant`,
  `straightMenageNumber_eq_card_straightTwoDiscordant_min`,
  `menageNumber_rec`, `menageNumber_eq_sub_straightMenageNumber`, `straightMenageNumber_rec`,
  `A2ColOne_zero_zero`, `A2Sum_zero_zero`.

## Formalization Notes

* Eq. (``, line 364) states `U_n = n U_{n-1} + 2 U_{n-2} - (n - 4) U_{n-3} -
  U_{n-4}` without specifying the starting index `n`. Because the reduction relies on
  `U_{n-4} = V_{n-4} - V_{n-5}` (`` at order `n - 4`, valid for `n - 4 ≥ 2`),
  the fourth-order recurrence holds for all `6 ≤ n` (`menageNumber_rec`) and fails at `n = 5`,
  where `U_5 = 13` whereas `5 * 2 + 2 * 1 - 1 * 0 - 0 = 12` (`menage_rec_five_ne`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### Shorthand definitions for `k = 2` -/

section DefsK2

/-- Two-parameter diagonal tuple `![c₀, c₁] : Fin 2 → R` for `k = 2` (``). -/
def diag2Tuple {R : Type*} (c₀ c₁ : R) : Fin 2 → R := ![c₀, c₁]

theorem diag2Tuple_def {R : Type*} (c₀ c₁ : R) : diag2Tuple c₀ c₁ = ![c₀, c₁] := rfl

@[simp]
theorem diag2Tuple_zero {R : Type*} (c₀ c₁ : R) : diag2Tuple c₀ c₁ 0 = c₀ := rfl

@[simp]
theorem diag2Tuple_one {R : Type*} (c₀ c₁ : R) : diag2Tuple c₀ c₁ 1 = c₁ := rfl

@[simp]
theorem starTuple_diag2Tuple {R : Type*} (c₀ c₁ : R) :
    starTuple (diag2Tuple c₀ c₁) = diag2Tuple c₁ c₀ := by
  ext i
  fin_cases i <;> rfl

/-- Permanent `C_n = per Circ(c₀, c₁, 1, ..., 1)` for `k = 2` (``). -/
def C2 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) : R :=
  perm (bandCirc (n := n) (diag2Tuple c₀ c₁))

theorem C2_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) :
    C2 n c₀ c₁ = perm (bandCirc (n := n) (diag2Tuple c₀ c₁)) := rfl

/-- Permanent `A_n` of the lower-left truncated `n × n` matrix `A` for `k = 2`. -/
def A2 {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) : R :=
  perm (matA (n := n) (diag2Tuple c₀ c₁))

theorem A2_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) :
    A2 n c₀ c₁ = perm (matA (n := n) (diag2Tuple c₀ c₁)) := rfl

/-- Permanent `A^{(1)}_{n + 1}` of the `(n + 1) × (n + 1)` matrix `A^{(1)}` whose first column
is replaced by ones (so `A^{(1)}_n = A2ColOne (n - 1) c₀ c₁` for `1 ≤ n`). -/
def A2ColOne {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) : R :=
  perm (colOnes (matA (n := n + 1) (diag2Tuple c₀ c₁)) 0)

theorem A2ColOne_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) :
    A2ColOne n c₀ c₁ = perm (colOnes (matA (n := n + 1) (diag2Tuple c₀ c₁)) 0) := rfl

/-- Sum of permanents `A_{(n)} = ∑_{l=1}^{n-1} A^{(l)}_{n-1}` over unity-column defects at size
`n - 1` for `k = 2`. -/
def A2Sum {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) : R :=
  sumColOnes (fun m ↦ matA (n := m) (diag2Tuple c₀ c₁)) n

theorem A2Sum_def {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) :
    A2Sum n c₀ c₁ = sumColOnes (fun m ↦ matA (n := m) (diag2Tuple c₀ c₁)) n := rfl

/-- Symmetry `C_n(c₁, c₀) = C_n(c₀, c₁)` for `2 ≤ n` under `(*)`-conjugation. -/
theorem C2_star_of_two_le {R : Type*} [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    C2 n c₁ c₀ = C2 n c₀ c₁ := by
  rw [C2_def, C2_def, ← starTuple_diag2Tuple c₀ c₁]
  exact perm_bandCirc_star hn (diag2Tuple c₀ c₁)

end DefsK2

/-! ### Entry characterizations and initial conditions (``, ``) -/

section InitialConditions

private lemma bandCirc_k2_apply {R : Type*} [One R] {m : ℕ} (c₀ c₁ : R) (p q : Fin (m + 2)) :
    bandCirc (n := m + 2) (diag2Tuple c₀ c₁) p q =
      if q.1 = p.1 then c₀
      else if q.1 = p.1 + 1 ∨ (p.1 = m + 1 ∧ q.1 = 0) then c₁
      else 1 := by
  have hp := p.isLt
  have hq := q.isLt
  simp only [bandCirc_apply, bandRow_def]
  have hsub : (q - p).1 = if p.1 ≤ q.1 then q.1 - p.1 else (m + 2) + q.1 - p.1 := by
    rw [Fin.val_sub]
    split_ifs with hpq
    · have heq : m + 2 - p.1 + q.1 = (q.1 - p.1) + (m + 2) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases h0 : q.1 = p.1
  · have hlt : (q - p).1 < 2 := by rw [hsub]; split_ifs <;> omega
    have hidx : (⟨(q - p).1, hlt⟩ : Fin 2) = 0 := by
      ext; simp only [Fin.val_zero]; rw [hsub]; split_ifs <;> omega
    rw [ite_eq_left h0, dite_eq_left hlt, hidx, diag2Tuple_zero]
  · rw [ite_eq_right h0]
    by_cases h1 : q.1 = p.1 + 1 ∨ (p.1 = m + 1 ∧ q.1 = 0)
    · have hlt : (q - p).1 < 2 := by rw [hsub]; split_ifs <;> omega
      have hidx : (⟨(q - p).1, hlt⟩ : Fin 2) = 1 := by
        ext; simp only [Fin.val_one]; rw [hsub]; split_ifs <;> omega
      rw [ite_eq_left h1, dite_eq_left hlt, hidx, diag2Tuple_one]
    · have hge : ¬ (q - p).1 < 2 := by rw [hsub]; split_ifs <;> omega
      rw [ite_eq_right h1, dite_eq_right hge]

private lemma matA_k2_apply {R : Type*} [One R] {m : ℕ} (c₀ c₁ : R) (p q : Fin (m + 2)) :
    matA (n := m + 2) (diag2Tuple c₀ c₁) p q =
      if q.1 = p.1 then c₀ else if q.1 = p.1 + 1 then c₁ else 1 := by
  have hp : p.1 < m + 2 := p.isLt
  have hq : q.1 < m + 2 := q.isLt
  rw [matA_def, bandCirc_k2_apply]
  have hsub : m + 2 - 2 = m := by omega
  rw [hsub]
  by_cases hc : m + q.1 < p.1
  · rw [ite_eq_left hc, ite_eq_right (by omega : q.1 ≠ p.1),
      ite_eq_right (by omega : q.1 ≠ p.1 + 1)]
  · rw [ite_eq_right hc]
    by_cases h1 : q.1 = p.1
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : q.1 = p.1 + 1
      · rw [ite_eq_left (Or.inl h2), ite_eq_left h2]
      · have h2' : ¬ (q.1 = p.1 + 1 ∨ (p.1 = m + 1 ∧ q.1 = 0)) := by omega
        rw [ite_eq_right h2', ite_eq_right h2]

@[simp]
theorem C2_zero {R : Type*} [CommSemiring R] (c₀ c₁ : R) : C2 0 c₀ c₁ = 1 :=
  perm_fin_zero _

@[simp]
theorem A2_zero {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2 0 c₀ c₁ = 1 :=
  perm_fin_zero _

@[simp]
theorem C2_one {R : Type*} [CommSemiring R] (c₀ c₁ : R) : C2 1 c₀ c₁ = c₀ := by
  rw [C2_def, perm_fin_one, bandCirc_apply, bandRow_def]
  rfl

/-- Initial value `A_1 = c₀` (``). -/
@[simp]
theorem A2_one {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2 1 c₀ c₁ = c₀ := by
  rw [A2_def, perm_fin_one, matA_def]
  have h0 : ¬ (1 - 2 + (0 : Fin 1).1 < (0 : Fin 1).1) := by decide
  rw [ite_eq_right h0, bandCirc_apply, bandRow_def]
  rfl

/-- Initial value `A^{(1)}_1 = 1` (``). -/
@[simp]
theorem A2ColOne_zero {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2ColOne 0 c₀ c₁ = 1 := by
  rw [A2ColOne_def, perm_fin_one, colOnes_apply_self]

/-- Initial value `A_{(1)} = 0` (``). -/
@[simp]
theorem A2Sum_one {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2Sum 1 c₀ c₁ = 0 :=
  sumColOnes_one _

/-- Size-2 value `C_2 = c₀^2 + c₁^2`. -/
theorem C2_two {R : Type*} [CommSemiring R] (c₀ c₁ : R) : C2 2 c₀ c₁ = c₀ ^ 2 + c₁ ^ 2 := by
  rw [C2_def, perm_fin_two]
  simp only [bandCirc_k2_apply (m := 0), Fin.val_zero, Fin.val_one']
  norm_num
  ring

/-- Size-2 value `A_2 = c₀^2 + c₁` (``). -/
theorem A2_two {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2 2 c₀ c₁ = c₀ ^ 2 + c₁ := by
  rw [A2_def, perm_fin_two]
  simp only [matA_k2_apply (m := 0), Fin.val_zero, Fin.val_one']
  norm_num
  ring

/-- Size-2 value `A(*)_2 = c₁^2 + c₀` (``). -/
theorem A2_star_two {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2 2 c₁ c₀ = c₁ ^ 2 + c₀ :=
  A2_two c₁ c₀

/-- Size-2 value `A^{(1)}_2 = c₀ + c₁` (``). -/
theorem A2ColOne_one {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2ColOne 1 c₀ c₁ = c₀ + c₁ := by
  rw [A2ColOne_def, perm_fin_two]
  simp only [colOnes_apply_self, colOnes_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
    matA_k2_apply (m := 0), Fin.val_zero, Fin.val_one']
  norm_num

/-- Size-2 value `A_{(2)} = 1` (``). -/
theorem A2Sum_two {R : Type*} [CommSemiring R] (c₀ c₁ : R) : A2Sum 2 c₀ c₁ = 1 := by
  rw [A2Sum_def, sumColOnes_def]
  simp only [Nat.reduceSub, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    perm_fin_one, colOnes_apply_self]

end InitialConditions

/-! ### Auxiliary identities for `k = 2` (``..``) -/

section AuxiliaryK2

private lemma minor1_matA_k2_last_zero_transpose {R : Type*} [One R] (m : ℕ) (c₀ c₁ : R) :
    Matrix.transpose
      (minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) (Fin.last (m + 1)) 0) =
      matA (n := m + 1) (diag2Tuple c₁ c₀) := by
  ext c r
  simp only [Matrix.transpose_apply, minor1_apply, Fin.succAbove_last, Fin.succAbove_zero,
    matA_k2_apply, Fin.val_castSucc, Fin.val_succ]
  rcases m with _ | m'
  · have hc0 : c = 0 := Fin.ext (by have := c.isLt; omega)
    have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
    subst hc0; subst hr0; rfl
  · simp only [matA_k2_apply]
    by_cases h1 : c.1 + 1 = r.1
    · rw [ite_eq_left h1, ite_eq_right (by omega : r.1 ≠ c.1), ite_eq_left h1.symm]
    · rw [ite_eq_right h1]
      by_cases h2 : c.1 + 1 = r.1 + 1
      · rw [ite_eq_left h2, ite_eq_left (by omega : r.1 = c.1)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : r.1 ≠ c.1),
          ite_eq_right (by omega : r.1 ≠ c.1 + 1)]

private lemma minor1_matA_k2_zero_zero {R : Type*} [One R] (m : ℕ) (c₀ c₁ : R) :
    minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) 0 0 =
      matA (n := m + 1) (diag2Tuple c₀ c₁) := by
  ext r c
  simp only [minor1_apply, Fin.succAbove_zero, matA_k2_apply, Fin.val_succ]
  rcases m with _ | m'
  · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
    have hc0 : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hr0; subst hc0; rfl
  · simp only [matA_k2_apply]
    by_cases h1 : c.1 = r.1
    · rw [ite_eq_left (by omega : c.1 + 1 = r.1 + 1), ite_eq_left h1]
    · rw [ite_eq_right (by omega : c.1 + 1 ≠ r.1 + 1), ite_eq_right h1]
      by_cases h2 : c.1 = r.1 + 1
      · rw [ite_eq_left (by omega : c.1 + 1 = r.1 + 1 + 1), ite_eq_left h2]
      · rw [ite_eq_right (by omega : c.1 + 1 ≠ r.1 + 1 + 1), ite_eq_right h2]

private lemma cycleRange_symm_succ_k2 {n : ℕ} (p : Fin (n + 1)) (r : Fin n) :
    p.cycleRange.symm r.succ = p.succAbove r := by
  refine (Equiv.symm_apply_eq _).2 ?_
  by_cases hlt : r.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p r hlt, Fin.cycleRange_of_lt hlt]
    ext
    have hr : r.1 < n := r.isLt
    have hp : p.1 < n + 1 := p.isLt
    rw [Fin.lt_def, Fin.val_castSucc] at hlt
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega),
      Fin.val_castSucc, Fin.val_succ]
  · have hge : p ≤ r.castSucc := not_lt.1 hlt
    have hgt : p < r.succ := by
      rw [Fin.le_def, Fin.val_castSucc] at hge
      rw [Fin.lt_def, Fin.val_succ]
      omega
    rw [Fin.succAbove_of_le_castSucc p r hge, Fin.cycleRange_of_gt hgt]

private lemma minor1_matA_k2_zero_succ {R : Type*} [One R] (m : ℕ) (c₀ c₁ : R)
    (l : Fin (m + 1)) :
    minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) 0 l.succ =
      (colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) l).submatrix id l.cycleRange.symm := by
  ext r c
  simp only [minor1_apply, Fin.succAbove_zero, Matrix.submatrix_apply, id_eq]
  refine Fin.cases ?_ (fun j ↦ ?_) c
  · rw [(Equiv.symm_apply_eq _).2 (Fin.cycleRange_self l).symm, colOnes_apply_self,
      Fin.succAbove_of_castSucc_lt l.succ 0 (Fin.succ_pos l), matA_k2_apply]
    simp
  · rw [cycleRange_symm_succ_k2]
    by_cases hlt : j.castSucc < l
    · have hne : j.castSucc ≠ l := ne_of_lt hlt
      have hlt' : j.succ.castSucc < l.succ := Fin.succ_lt_succ_iff.2 hlt
      rw [Fin.succAbove_of_castSucc_lt l j hlt, colOnes_apply_ne _ _ hne,
        Fin.succAbove_of_castSucc_lt l.succ j.succ hlt']
      rcases m with _ | m'
      · exact Fin.elim0 j
      · simp only [matA_k2_apply, Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : j.1 = r.1
        · rw [ite_eq_left (by omega : j.1 + 1 = r.1 + 1), ite_eq_left h1]
        · rw [ite_eq_right (by omega : j.1 + 1 ≠ r.1 + 1), ite_eq_right h1]
          by_cases h2 : j.1 = r.1 + 1
          · rw [ite_eq_left (by omega : j.1 + 1 = r.1 + 1 + 1), ite_eq_left h2]
          · rw [ite_eq_right (by omega : j.1 + 1 ≠ r.1 + 1 + 1), ite_eq_right h2]
    · have hge : l ≤ j.castSucc := not_lt.1 hlt
      have hge' : l.succ ≤ j.succ.castSucc := Fin.succ_le_succ_iff.2 hge
      have hne : j.succ ≠ l := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ] at hv
        rw [Fin.le_def, Fin.val_castSucc] at hge
        omega
      rw [Fin.succAbove_of_le_castSucc l j hge, colOnes_apply_ne _ _ hne,
        Fin.succAbove_of_le_castSucc l.succ j.succ hge']
      rcases m with _ | m'
      · exact Fin.elim0 j
      · simp only [matA_k2_apply, Fin.val_succ]
        by_cases h1 : j.1 + 1 = r.1
        · rw [ite_eq_left (by omega : j.1 + 1 + 1 = r.1 + 1), ite_eq_left h1]
        · rw [ite_eq_right (by omega : j.1 + 1 + 1 ≠ r.1 + 1), ite_eq_right h1]
          by_cases h2 : j.1 + 1 = r.1 + 1
          · rw [ite_eq_left (by omega : j.1 + 1 + 1 = r.1 + 1 + 1), ite_eq_left h2]
          · rw [ite_eq_right (by omega : j.1 + 1 + 1 ≠ r.1 + 1 + 1), ite_eq_right h2]

private lemma matA_k2_antiTranspose {R : Type*} [One R] (m : ℕ) (c₀ c₁ : R) :
    Matrix.of (fun r c : Fin (m + 1) ↦
      matA (n := m + 1) (diag2Tuple c₀ c₁) (Fin.rev c) (Fin.rev r)) =
      matA (n := m + 1) (diag2Tuple c₀ c₁) := by
  ext r c
  simp only [Matrix.of_apply]
  rcases m with _ | m'
  · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
    have hc0 : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst hr0; subst hc0; rfl
  · have hr : r.1 < m' + 2 := r.isLt
    have hc : c.1 < m' + 2 := c.isLt
    simp only [matA_k2_apply, Fin.val_rev]
    by_cases h1 : c.1 = r.1
    · rw [ite_eq_left (by omega : m' + 2 - (r.1 + 1) = m' + 2 - (c.1 + 1)), ite_eq_left h1]
    · rw [ite_eq_right (by omega : m' + 2 - (r.1 + 1) ≠ m' + 2 - (c.1 + 1)), ite_eq_right h1]
      by_cases h2 : c.1 = r.1 + 1
      · rw [ite_eq_left (by omega : m' + 2 - (r.1 + 1) = m' + 2 - (c.1 + 1) + 1), ite_eq_left h2]
      · rw [ite_eq_right (by omega : m' + 2 - (r.1 + 1) ≠ m' + 2 - (c.1 + 1) + 1), ite_eq_right h2]

private lemma bandCirc_k2_eq_matA_of_ne {R : Type*} [One R] {m : ℕ} (c₀ c₁ : R)
    {p q : Fin (m + 2)} (h : ¬ (p.1 = m + 1 ∧ q.1 = 0)) :
    bandCirc (n := m + 2) (diag2Tuple c₀ c₁) p q =
      matA (n := m + 2) (diag2Tuple c₀ c₁) p q := by
  have hp : p.1 < m + 2 := p.isLt
  have hq : q.1 < m + 2 := q.isLt
  rw [matA_def, ite_eq_right (by omega)]

private lemma C2_eq_A2_sub_succ2 {R : Type*} [CommRing R] (m : ℕ) (c₀ c₁ : R) :
    C2 (m + 2) c₀ c₁ = A2 (m + 2) c₀ c₁ + (c₁ - 1) * A2 (m + 1) c₁ c₀ := by
  let M := matA (n := m + 2) (diag2Tuple c₀ c₁)
  let M' := bandCirc (n := m + 2) (diag2Tuple c₀ c₁)
  have hrow : ∀ p : Fin (m + 2), p ≠ Fin.last (m + 1) → ∀ q : Fin (m + 2), M' p q = M p q := by
    intro p hp q
    have hp_ne : p.1 ≠ m + 1 := fun h ↦ hp (Fin.ext h)
    exact bandCirc_k2_eq_matA_of_ne c₀ c₁ (by omega)
  rw [C2_def, A2_def, perm_eq_add_sum_row_defect M M' (Fin.last (m + 1)) hrow]
  congr 1
  rw [Finset.sum_eq_single 0]
  · have hM0 : M (Fin.last (m + 1)) 0 = 1 := by
      dsimp only [M]; rw [matA_k2_apply]; simp
    have hM'0 : M' (Fin.last (m + 1)) 0 = c₁ := by
      dsimp only [M']; rw [bandCirc_k2_apply]; simp
    rw [hM'0, hM0, ← perm_transpose (minor1 M (Fin.last (m + 1)) 0),
      minor1_matA_k2_last_zero_transpose]
    simp [A2_def]
  · intro q _ hq
    have hq_ne : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
    have heq : M' (Fin.last (m + 1)) q = M (Fin.last (m + 1)) q :=
      bandCirc_k2_eq_matA_of_ne c₀ c₁ (by omega)
    rw [heq, sub_self, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ 0) h

/-- Defect relation `C_n = A_n + (c₁ - 1) A(*)_{n-1}` for `2 ≤ n` (``). -/
theorem C2_eq_A2_sub_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    C2 n c₀ c₁ = A2 n c₀ c₁ + (c₁ - 1) * A2 (n - 1) c₁ c₀ := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact C2_eq_A2_sub_succ2 m c₀ c₁

private lemma A2_laplace_succ2 {R : Type*} [CommRing R] (m : ℕ) (c₀ c₁ : R) :
    A2 (m + 2) c₀ c₁ =
      c₀ * A2 (m + 1) c₀ c₁ + (c₁ - 1) * A2ColOne m c₀ c₁ + A2Sum (m + 2) c₀ c₁ := by
  rw [A2_def, perm_succ_row_zero, Fin.sum_univ_succ]
  have h0_entry : matA (n := m + 2) (diag2Tuple c₀ c₁) 0 0 = c₀ := by
    simp [matA_k2_apply]
  rw [h0_entry, minor1_matA_k2_zero_zero, ← A2_def]
  have htail :
      (∑ j : Fin (m + 1),
        matA (n := m + 2) (diag2Tuple c₀ c₁) 0 j.succ *
          perm (minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) 0 j.succ)) =
        (c₁ - 1) * A2ColOne m c₀ c₁ + A2Sum (m + 2) c₀ c₁ := by
    have hterm : ∀ j : Fin (m + 1),
        perm (minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) 0 j.succ) =
          perm (colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) j) := by
      intro j
      rw [minor1_matA_k2_zero_succ]
      rw [← perm_transpose ((colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) j).submatrix id
        j.cycleRange.symm)]
      have htr :
          Matrix.transpose ((colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) j).submatrix id
            j.cycleRange.symm) =
            (Matrix.transpose (colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) j)).submatrix
              j.cycleRange.symm id := rfl
      rw [htr, perm_def, Matrix.permanent_permute_cols, ← perm_def, perm_transpose]
    simp_rw [hterm]
    rw [Fin.sum_univ_succ, A2Sum_def, sumColOnes_def]
    have h1_entry : matA (n := m + 2) (diag2Tuple c₀ c₁) 0 (0 : Fin (m + 1)).succ = c₁ := by
      simp [matA_k2_apply]
    have h_entries : ∀ i : Fin m,
        matA (n := m + 2) (diag2Tuple c₀ c₁) 0 i.succ.succ = 1 := by
      intro i
      simp [matA_k2_apply]
    simp_rw [h1_entry, h_entries, one_mul]
    have hsum_eq :
        (∑ l : Fin (m + 2 - 1), perm (colOnes (matA (n := m + 2 - 1) (diag2Tuple c₀ c₁)) l)) =
          ∑ l : Fin (m + 1), perm (colOnes (matA (n := m + 1) (diag2Tuple c₀ c₁)) l) := rfl
    rw [hsum_eq, Fin.sum_univ_succ, ← A2ColOne_def]
    ring
  rw [htail]
  ring

/-- First-row Laplace expansion `A_n = c₀ A_{n-1} + (c₁ - 1) A^{(1)}_{n-1} + A_{(n)}` for
`2 ≤ n` (``). -/
theorem A2_laplace_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2 n c₀ c₁ = c₀ * A2 (n - 1) c₀ c₁ + (c₁ - 1) * A2ColOne (n - 2) c₀ c₁ + A2Sum n c₀ c₁ := by
  rcases n with _ | _ | m
  · omega
  · omega
  · have hsub : m + 2 - 2 = m := by omega
    rw [hsub]
    exact A2_laplace_succ2 m c₀ c₁

private lemma perm_colOnes_bandCirc_k2_succ2 {R : Type*} [CommRing R] (m : ℕ)
    (c₀ c₁ : R) (l : Fin (m + 2)) :
    perm (colOnes (bandCirc (n := m + 2) (diag2Tuple c₀ c₁)) l) =
      perm (colOnes (matA (n := m + 2) (diag2Tuple c₀ c₁)) l) +
        if hl0 : l.1 = 0 then 0 else
          (c₁ - 1) *
            perm (colOnes (matA (n := m + 1) (diag2Tuple c₁ c₀))
              ⟨m + 1 - l.1, by have := l.isLt; omega⟩) := by
  have hl_lt : l.1 < m + 2 := l.isLt
  by_cases hl : l.1 = 0
  · rw [dite_eq_left hl, add_zero]
    congr 1
    ext p q
    by_cases hql : q = l
    · subst hql; simp
    · have hq0 : q.1 ≠ 0 := fun h ↦ hql (Fin.ext (by omega))
      rw [colOnes_apply_ne _ _ hql, colOnes_apply_ne _ _ hql]
      exact bandCirc_k2_eq_matA_of_ne c₀ c₁ (by omega)
  · rw [dite_eq_right hl]
    let M := colOnes (matA (n := m + 2) (diag2Tuple c₀ c₁)) l
    let M' := colOnes (bandCirc (n := m + 2) (diag2Tuple c₀ c₁)) l
    have hl_ne0 : (0 : Fin (m + 2)) ≠ l := fun h ↦ hl (congrArg Fin.val h).symm
    have hrow : ∀ p : Fin (m + 2), p ≠ Fin.last (m + 1) → ∀ q : Fin (m + 2), M' p q = M p q := by
      intro p hp q
      have hp_ne : p.1 ≠ m + 1 := fun h ↦ hp (Fin.ext h)
      by_cases hql : q = l
      · subst hql; simp [M', M]
      · simp only [M', M, colOnes_apply_ne _ _ hql]
        exact bandCirc_k2_eq_matA_of_ne c₀ c₁ (by omega)
    rw [perm_eq_add_sum_row_defect M M' (Fin.last (m + 1)) hrow]
    congr 1
    rw [Finset.sum_eq_single 0]
    · have hM0 : M (Fin.last (m + 1)) 0 = 1 := by
        dsimp only [M]; rw [colOnes_apply_ne _ _ hl_ne0, matA_k2_apply]; simp
      have hM'0 : M' (Fin.last (m + 1)) 0 = c₁ := by
        dsimp only [M']; rw [colOnes_apply_ne _ _ hl_ne0, bandCirc_k2_apply]; simp
      rw [hM'0, hM0]
      congr 1
      let j : Fin (m + 1) := ⟨l.1 - 1, by omega⟩
      have hminor_col :
          minor1 M (Fin.last (m + 1)) 0 =
            colOnes (minor1 (matA (n := m + 2) (diag2Tuple c₀ c₁)) (Fin.last (m + 1)) 0) j := by
        ext r c
        simp only [M, minor1_apply, Fin.succAbove_last, Fin.succAbove_zero]
        by_cases hcj : c = j
        · subst hcj
          have hcl : j.succ = l := by ext; simp [j]; omega
          rw [hcl, colOnes_apply_self, colOnes_apply_self]
        · have hcl : c.succ ≠ l := by
            intro h
            apply hcj
            ext
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ] at hv
            simp only [j]
            omega
          rw [colOnes_apply_ne _ _ hcl, colOnes_apply_ne _ _ hcj]
          simp only [minor1_apply, Fin.succAbove_last, Fin.succAbove_zero]
      let k : Fin (m + 1) := ⟨m + 1 - l.1, by omega⟩
      have hrev_mat :
          (minor1 M (Fin.last (m + 1)) 0).submatrix Fin.revPerm Fin.revPerm =
            colOnes (matA (n := m + 1) (diag2Tuple c₁ c₀)) k := by
        rw [hminor_col]
        ext r c
        have hr_lt : r.1 < m + 1 := r.isLt
        have hc_lt : c.1 < m + 1 := c.isLt
        simp only [Matrix.submatrix_apply, Fin.revPerm_apply]
        have hrev_iff : Fin.rev c = j ↔ c = k := by
          simp only [Fin.ext_iff, Fin.val_rev, j, k]
          omega
        by_cases hrev : Fin.rev c = j
        · rw [hrev, colOnes_apply_self, hrev_iff.1 hrev, colOnes_apply_self]
        · have hc_ne : c ≠ k := fun h ↦ hrev (hrev_iff.2 h)
          rw [colOnes_apply_ne _ _ hrev, colOnes_apply_ne _ _ hc_ne]
          have htr :=
            congrFun (congrFun (minor1_matA_k2_last_zero_transpose m c₀ c₁) (Fin.rev c)) (Fin.rev r)
          simp only [Matrix.transpose_apply] at htr
          rw [htr]
          exact congrFun (congrFun (matA_k2_antiTranspose m c₁ c₀) r) c
      rw [← hrev_mat, perm_reindex Fin.revPerm]
    · intro q _ hq
      have hq_ne : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
      have heq : M' (Fin.last (m + 1)) q = M (Fin.last (m + 1)) q := by
        by_cases hql : q = l
        · subst hql; simp [M', M]
        · simp only [M', M, colOnes_apply_ne _ _ hql]
          exact bandCirc_k2_eq_matA_of_ne c₀ c₁ (by omega)
      rw [heq, sub_self, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ 0) h

/-- Column-defect relation `C^{(l)}_n = A^{(l)}_n + (c₁ - 1)(1 - δ_{l,1}) A^{(n+1-l)}(*)_{n-1}`
for `2 ≤ n` and `l : Fin n` (``). -/
theorem perm_colOnes_bandCirc_k2 {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (c₀ c₁ : R) (l : Fin n) :
    perm (colOnes (bandCirc (n := n) (diag2Tuple c₀ c₁)) l) =
      perm (colOnes (matA (n := n) (diag2Tuple c₀ c₁)) l) +
        if hl0 : l.1 = 0 then 0 else
          (c₁ - 1) *
            perm (colOnes (matA (n := n - 1) (diag2Tuple c₁ c₀))
              ⟨n - 1 - l.1, by have := l.isLt; omega⟩) := by
  have hl_lt : l.1 < n := l.isLt
  have heq : n - 2 + 2 = n := by omega
  let e : Fin (n - 2 + 2) ≃ Fin n := finCongr heq
  have h1 :
      perm (colOnes (bandCirc (n := n) (diag2Tuple c₀ c₁)) l) =
        perm (colOnes (bandCirc (n := n - 2 + 2) (diag2Tuple c₀ c₁)) (e.symm l)) := by
    rw [← perm_reindex e]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, finCongr_apply, e]
    by_cases hjl : Fin.cast heq j = l
    · have hj' : j = e.symm l := by ext; simp [e, ← hjl]
      rw [hjl, hj', colOnes_apply_self, colOnes_apply_self]
    · have hj' : j ≠ e.symm l := by
        intro h
        have hv := congrArg Fin.val h
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast] at hv
        exact hjl (Fin.ext hv)
      rw [colOnes_apply_ne _ _ hjl, colOnes_apply_ne _ _ hj']
      simp only [bandCirc_apply, bandRow_def, Fin.val_sub, Fin.val_cast, heq]
  have h2 :
      perm (colOnes (matA (n := n) (diag2Tuple c₀ c₁)) l) =
        perm (colOnes (matA (n := n - 2 + 2) (diag2Tuple c₀ c₁)) (e.symm l)) := by
    rw [← perm_reindex e]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, finCongr_apply, e]
    by_cases hjl : Fin.cast heq j = l
    · have hj' : j = e.symm l := by ext; simp [e, ← hjl]
      rw [hjl, hj', colOnes_apply_self, colOnes_apply_self]
    · have hj' : j ≠ e.symm l := by
        intro h
        have hv := congrArg Fin.val h
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast] at hv
        exact hjl (Fin.ext hv)
      rw [colOnes_apply_ne _ _ hjl, colOnes_apply_ne _ _ hj']
      simp only [matA_def, bandCirc_apply, bandRow_def, Fin.val_sub, Fin.val_cast, heq]
  rw [h1, h2, perm_colOnes_bandCirc_k2_succ2 (n - 2) c₀ c₁ (e.symm l)]
  have hel : (e.symm l).1 = l.1 := rfl
  simp only [hel]
  split_ifs with hl0
  · rfl
  · congr 2
    have heq1 : n - 2 + 1 = n - 1 := by omega
    let e1 : Fin (n - 2 + 1) ≃ Fin (n - 1) := finCongr heq1
    rw [← perm_reindex e1]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, finCongr_apply, e1]
    by_cases hjk : Fin.cast heq1 j = ⟨n - 1 - l.1, by have := l.isLt; omega⟩
    · have hj' : j = ⟨n - 2 + 1 - l.1, by omega⟩ := by
        ext; have := congrArg Fin.val hjk; simp at this ⊢; omega
      rw [hjk, hj', colOnes_apply_self, colOnes_apply_self]
    · have hj' : j ≠ ⟨n - 2 + 1 - l.1, by omega⟩ := by
        intro h; apply hjk; ext; have := congrArg Fin.val h; simp at this ⊢; omega
      rw [colOnes_apply_ne _ _ hjk, colOnes_apply_ne _ _ hj']
      simp only [matA_def, bandCirc_apply, bandRow_def, Fin.val_sub, Fin.val_cast, heq1]

private lemma A2ColOne_eq_A2_sub_succ2 {R : Type*} [CommRing R] (m : ℕ) (c₀ c₁ : R) :
    A2ColOne (m + 1) c₀ c₁ = A2 (m + 2) c₀ c₁ + (1 - c₀) * A2 (m + 1) c₀ c₁ := by
  let M := matA (n := m + 2) (diag2Tuple c₀ c₁)
  let M' := colOnes M 0
  have hcol : ∀ p : Fin (m + 2), ∀ q : Fin (m + 2), q ≠ 0 → M' p q = M p q :=
    fun p _ hq ↦ colOnes_apply_ne M p hq
  rw [A2ColOne_def, A2_def, perm_eq_add_sum_col_defect M M' 0 hcol]
  congr 1
  rw [Finset.sum_eq_single 0]
  · have hM0 : M 0 0 = c₀ := by simp [M, matA_k2_apply]
    have hM'0 : M' 0 0 = 1 := colOnes_apply_self M 0 0
    rw [hM'0, hM0, minor1_matA_k2_zero_zero, ← A2_def]
  · intro p _ hp
    have hp_ne : p.1 ≠ 0 := fun h ↦ hp (Fin.ext h)
    have hMp : M p 0 = 1 := by
      dsimp only [M]; rw [matA_k2_apply]; simp [hp_ne.symm]
    have hM'p : M' p 0 = 1 := colOnes_apply_self M p 0
    rw [hM'p, hMp, sub_self, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ 0) h

/-- First-column defect relation `A^{(1)}_n = A_n + (1 - c₀) A_{n-1}` for `2 ≤ n`
(``). -/
theorem A2ColOne_eq_A2_sub_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2ColOne (n - 1) c₀ c₁ = A2 n c₀ c₁ + (1 - c₀) * A2 (n - 1) c₀ c₁ := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact A2ColOne_eq_A2_sub_succ2 m c₀ c₁

/-- Combined identity `A^{(1)}_n = A_{n-1} + (c₁ - 1) A^{(1)}_{n-1} + A_{(n)}` for `2 ≤ n`
(``). -/
theorem A2ColOne_laplace_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2ColOne (n - 1) c₀ c₁ =
      A2 (n - 1) c₀ c₁ + (c₁ - 1) * A2ColOne (n - 2) c₀ c₁ + A2Sum n c₀ c₁ := by
  rw [A2ColOne_eq_A2_sub_of_two_le hn c₀ c₁, A2_laplace_of_two_le hn c₀ c₁]
  ring

/-- Invariance of `A^{(1)}_n` under `(*)`-conjugation for `1 ≤ n`. -/
theorem A2ColOne_star (n : ℕ) {R : Type*} [CommSemiring R] (c₀ c₁ : R) :
    A2ColOne n c₁ c₀ = A2ColOne n c₀ c₁ := by
  rcases n with _ | m
  · rfl
  · have h0_eq : ∀ a b : R,
        colOnes (matA (n := m + 2) (diag2Tuple a b)) 0 =
          colOnes (bandCirc (n := m + 2) (diag2Tuple a b)) 0 := by
      intro a b
      ext p q
      by_cases hq : q = 0
      · subst hq; simp
      · have hq_ne : q.1 ≠ 0 := fun h ↦ hq (Fin.ext h)
        rw [colOnes_apply_ne _ _ hq, colOnes_apply_ne _ _ hq]
        exact (bandCirc_k2_eq_matA_of_ne a b (by omega)).symm
    rw [A2ColOne_def, A2ColOne_def, h0_eq c₁ c₀, h0_eq c₀ c₁, ← starTuple_diag2Tuple c₀ c₁]
    exact perm_colOnes_bandCirc_star (by omega : 2 ≤ m + 2) (diag2Tuple c₀ c₁) 0

/-- Star-conjugate identity `A(*)_{n-1} = A_{n-1} + (c₁ - c₀) A^{(1)}_{n-1} + A_{(n)} -
A(*)_{(n)}` for `2 ≤ n` (``). -/
theorem A2_star_eq_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2 (n - 1) c₁ c₀ =
      A2 (n - 1) c₀ c₁ + (c₁ - c₀) * A2ColOne (n - 2) c₀ c₁ + A2Sum n c₀ c₁ - A2Sum n c₁ c₀ := by
  have h1 := A2ColOne_laplace_of_two_le hn c₀ c₁
  have h2 := A2ColOne_laplace_of_two_le hn c₁ c₀
  rw [A2ColOne_star (n - 1) c₀ c₁, A2ColOne_star (n - 2) c₀ c₁] at h2
  linear_combination h1 - h2

end AuxiliaryK2

/-! ### Proposition 2: Exact formula and 4-equation system (``, ``) -/

section Proposition2

/-- Proposition 2 (``): Exact formula for `C_n` in terms of `A_n`, `A_{n-1}`,
`A^{(1)}_{n-1}`, `A_{(n)}`, and `A(*)_{(n)}` for `2 ≤ n`. -/
theorem C2_eq_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    C2 n c₀ c₁ =
      A2 n c₀ c₁ +
        (c₁ - 1) *
          (A2 (n - 1) c₀ c₁ + (c₁ - c₀) * A2ColOne (n - 2) c₀ c₁ +
            A2Sum n c₀ c₁ - A2Sum n c₁ c₀) := by
  rw [C2_eq_A2_sub_of_two_le hn c₀ c₁, A2_star_eq_of_two_le hn c₀ c₁]

/-- Proposition 2 (``): third recurrence equation
`A_{(n)} = (n - 1) A^{(1)}_{n-1} + (1 - c₁) A(*)_{(n-1)}` for `2 ≤ n`. -/
theorem A2Sum_rec_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2Sum n c₀ c₁ =
      ((n - 1 : ℕ) : R) * A2ColOne (n - 2) c₀ c₁ + (1 - c₁) * A2Sum (n - 1) c₁ c₀ := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [A2Sum_two]
  · have hm : 2 ≤ n - 1 := by omega
    have hm_pos : 0 < n - 1 := by omega
    have hlhs :
        (∑ l : Fin (n - 1), perm (colOnes (bandCirc (n := n - 1) (diag2Tuple c₀ c₁)) l)) =
          ((n - 1 : ℕ) : R) * A2ColOne (n - 2) c₀ c₁ := by
      have hcirc :
          (∑ l : Fin (n - 1), perm (colOnes (bandCirc (n := n - 1) (diag2Tuple c₀ c₁)) l)) =
            sumColOnes (fun m ↦ circulant (bandRow (n := m) (diag2Tuple c₀ c₁))) n := by
        simp only [sumColOnes_def, bandCirc_def]
      rw [hcirc, sumColOnes_circulant_eq (fun m ↦ bandRow (n := m) (diag2Tuple c₀ c₁)) hn]
      congr 1
      rw [← bandCirc_def]
      have h0 := perm_colOnes_bandCirc_k2 hm c₀ c₁ ⟨0, hm_pos⟩
      have hsub : n - 2 + 1 = n - 1 := by omega
      let e0 : Fin (n - 2 + 1) ≃ Fin (n - 1) := finCongr hsub
      rw [h0, dite_eq_left rfl, add_zero, A2ColOne_def, ← perm_reindex e0]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, finCongr_apply, e0]
      by_cases hj0 : j = 0
      · subst hj0
        have h0eq : Fin.cast hsub (0 : Fin (n - 2 + 1)) = ⟨0, hm_pos⟩ := by ext; rfl
        rw [h0eq, colOnes_apply_self, colOnes_apply_self]
      · have hj0' : Fin.cast hsub j ≠ ⟨0, hm_pos⟩ :=
          fun h ↦ hj0 (Fin.ext (congrArg (fun x : Fin (n - 1) ↦ x.1) h))
        rw [colOnes_apply_ne _ _ hj0', colOnes_apply_ne _ _ hj0]
        simp only [matA_def, bandCirc_apply, bandRow_def, Fin.val_sub, Fin.val_cast, hsub]
    have hrhs :
        (∑ l : Fin (n - 1),
          (perm (colOnes (matA (n := n - 1) (diag2Tuple c₀ c₁)) l) +
            if hl0 : l.1 = 0 then 0 else
              (c₁ - 1) *
                perm (colOnes (matA (n := n - 1 - 1) (diag2Tuple c₁ c₀))
                  ⟨n - 1 - 1 - l.1, by have := l.isLt; omega⟩))) =
          A2Sum n c₀ c₁ + (c₁ - 1) * A2Sum (n - 1) c₁ c₀ := by
      rw [Finset.sum_add_distrib, A2Sum_def, sumColOnes_def]
      congr 1
      let k := n - 2
      have hk : k + 1 = n - 1 := by omega
      have hsum_succ :
          (∑ l : Fin (k + 1),
            if hl0 : l.1 = 0 then (0 : R) else
              (c₁ - 1) *
                perm (colOnes (matA (n := k + 1 - 1) (diag2Tuple c₁ c₀))
                  ⟨k + 1 - 1 - l.1, by have := l.isLt; omega⟩)) =
            ∑ j : Fin k,
              (c₁ - 1) *
                perm (colOnes (matA (n := k) (diag2Tuple c₁ c₀)) (Fin.rev j)) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
      have hrev :
          (∑ j : Fin k,
            (c₁ - 1) * perm (colOnes (matA (n := k) (diag2Tuple c₁ c₀)) (Fin.rev j))) =
            (c₁ - 1) * ∑ j : Fin k, perm (colOnes (matA (n := k) (diag2Tuple c₁ c₀)) j) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp Fin.revPerm
          (fun x : Fin k ↦ perm (colOnes (matA (n := k) (diag2Tuple c₁ c₀)) x))
      let ek : Fin (k + 1) ≃ Fin (n - 1) := finCongr hk
      have hcast :
          (∑ l : Fin (n - 1),
            if hl0 : l.1 = 0 then (0 : R) else
              (c₁ - 1) *
                perm (colOnes (matA (n := n - 1 - 1) (diag2Tuple c₁ c₀))
                  ⟨n - 1 - 1 - l.1, by have := l.isLt; omega⟩)) =
            ∑ l : Fin (k + 1),
              if hl0 : l.1 = 0 then (0 : R) else
                (c₁ - 1) *
                  perm (colOnes (matA (n := k + 1 - 1) (diag2Tuple c₁ c₀))
                    ⟨k + 1 - 1 - l.1, by have := l.isLt; omega⟩) := by
        rw [← Equiv.sum_comp ek]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlv : (ek l).1 = l.1 := rfl
        by_cases hl0 : l.1 = 0
        · rw [dite_eq_left (by omega : (ek l).1 = 0), dite_eq_left hl0]
        · rw [dite_eq_right (by omega : (ek l).1 ≠ 0), dite_eq_right hl0]
          congr 2
      rw [hcast, hsum_succ, hrev, A2Sum_def, sumColOnes_def]
      congr 1
    have hsum :
        (∑ l : Fin (n - 1), perm (colOnes (bandCirc (n := n - 1) (diag2Tuple c₀ c₁)) l)) =
          ∑ l : Fin (n - 1),
            (perm (colOnes (matA (n := n - 1) (diag2Tuple c₀ c₁)) l) +
              if hl0 : l.1 = 0 then 0 else
                (c₁ - 1) *
                  perm (colOnes (matA (n := n - 1 - 1) (diag2Tuple c₁ c₀))
                    ⟨n - 1 - 1 - l.1, by have := l.isLt; omega⟩)) :=
      Finset.sum_congr rfl fun l _ ↦ perm_colOnes_bandCirc_k2 hm c₀ c₁ l
    rw [hlhs, hrhs] at hsum
    linear_combination -hsum

/-- Proposition 2 (``): fourth recurrence equation
`A(*)_{(n)} = (n - 1) A^{(1)}_{n-1} + (1 - c₀) A_{(n-1)}` for `2 ≤ n`. -/
theorem A2Sum_star_rec_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2Sum n c₁ c₀ =
      ((n - 1 : ℕ) : R) * A2ColOne (n - 2) c₀ c₁ + (1 - c₀) * A2Sum (n - 1) c₀ c₁ := by
  rw [A2Sum_rec_of_two_le hn c₁ c₀, A2ColOne_star (n - 2) c₀ c₁]

/-- Proposition 2 (``): first recurrence equation
`A_n = c₀ A_{n-1} + (n - 2 + c₁) A^{(1)}_{n-1} + (1 - c₁) A(*)_{(n-1)}` for `2 ≤ n`. -/
theorem A2_rec_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2 n c₀ c₁ =
      c₀ * A2 (n - 1) c₀ c₁ + (((n - 2 : ℕ) : R) + c₁) * A2ColOne (n - 2) c₀ c₁ +
        (1 - c₁) * A2Sum (n - 1) c₁ c₀ := by
  have hn1 : ((n - 1 : ℕ) : R) = ((n - 2 : ℕ) : R) + 1 := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [A2_laplace_of_two_le hn c₀ c₁, A2Sum_rec_of_two_le hn c₀ c₁, hn1]
  ring

/-- Proposition 2 (``): second recurrence equation
`A^{(1)}_n = A_{n-1} + (n - 2 + c₁) A^{(1)}_{n-1} + (1 - c₁) A(*)_{(n-1)}` for `2 ≤ n`. -/
theorem A2ColOne_rec_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : R) :
    A2ColOne (n - 1) c₀ c₁ =
      A2 (n - 1) c₀ c₁ + (((n - 2 : ℕ) : R) + c₁) * A2ColOne (n - 2) c₀ c₁ +
        (1 - c₁) * A2Sum (n - 1) c₁ c₀ := by
  rw [A2ColOne_eq_A2_sub_of_two_le hn c₀ c₁, A2_rec_of_two_le hn c₀ c₁]
  ring

end Proposition2

/-! ### Remark 2.1: Bivariate permanental polynomial (``) -/

section BivariatePolynomial

/-- Coefficient `P_{j₀, j₁}` of `c₀^{j₀} c₁^{j₁}` in the bivariate permanental polynomial
`C_n(c₀, c₁)` (Remark 2.1, ``), counting permutations `σ ∈ S_n` with `j₀`
entries on the `0`-th diagonal `(σ(p) - p) mod n = 0` and `j₁` entries on the `1`-st diagonal
`(σ(p) - p) mod n = 1`. -/
def menagePolyCoeff (n j₀ j₁ : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ ∧
    (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁).card

theorem menagePolyCoeff_def (n j₀ j₁ : ℕ) :
    menagePolyCoeff n j₀ j₁ =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ ∧
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁).card := rfl

/-- Total degree bound: `P_{j₀, j₁} = 0` whenever `n < j₀ + j₁`. -/
theorem menagePolyCoeff_eq_zero_of_lt {n j₀ j₁ : ℕ} (h : n < j₀ + j₁) :
    menagePolyCoeff n j₀ j₁ = 0 := by
  rw [menagePolyCoeff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨h0, h1⟩
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0)
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1) := by
    rw [Finset.disjoint_filter]
    intro p _ hp0 hp1
    omega
  have hle :
      (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card +
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

private lemma prod_bandCirc_k2_eq_pow {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R)
    (σ : Equiv.Perm (Fin n)) :
    (∏ p : Fin n, bandCirc (n := n) (diag2Tuple c₀ c₁) p (σ p)) =
      c₀ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card *
        c₁ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card := by
  let S0 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0
  let S1 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro p _ hp0 hp1
    omega
  have hterm : ∀ p : Fin n,
      bandCirc (n := n) (diag2Tuple c₀ c₁) p (σ p) =
        if p ∈ S0 then c₀ else if p ∈ S1 then c₁ else 1 := by
    intro p
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, bandCirc_apply, bandRow_def]
    by_cases h0 : (σ p - p).1 = 0
    · have hlt : (σ p - p).1 < 2 := by omega
      have hidx : (⟨(σ p - p).1, hlt⟩ : Fin 2) = 0 := by ext; simp [h0]
      rw [ite_eq_left h0, dite_eq_left hlt, hidx, diag2Tuple_zero]
    · rw [ite_eq_right h0]
      by_cases h1 : (σ p - p).1 = 1
      · have hlt : (σ p - p).1 < 2 := by omega
        have hidx : (⟨(σ p - p).1, hlt⟩ : Fin 2) = 1 := by ext; simp [h1]
        rw [ite_eq_left h1, dite_eq_left hlt, hidx, diag2Tuple_one]
      · have hge : ¬ (σ p - p).1 < 2 := by omega
        rw [ite_eq_right h1, dite_eq_right hge]
  simp_rw [hterm]
  rw [← Finset.prod_subset (Finset.subset_univ (S0 ∪ S1)), Finset.prod_union hdisj]
  · have hp0 : (∏ p ∈ S0, if p ∈ S0 then c₀ else if p ∈ S1 then c₁ else 1) = c₀ ^ S0.card := by
      have : (∏ p ∈ S0, if p ∈ S0 then c₀ else if p ∈ S1 then c₁ else 1) = ∏ _p ∈ S0, c₀ :=
        Finset.prod_congr rfl fun p hp ↦ ite_eq_left hp
      rw [this, Finset.prod_const]
    have hp1 : (∏ p ∈ S1, if p ∈ S0 then c₀ else if p ∈ S1 then c₁ else 1) = c₁ ^ S1.card := by
      have : (∏ p ∈ S1, if p ∈ S0 then c₀ else if p ∈ S1 then c₁ else 1) = ∏ _p ∈ S1, c₁ := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [ite_eq_right (Finset.disjoint_right.1 hdisj hp), ite_eq_left hp]
      rw [this, Finset.prod_const]
    rw [hp0, hp1]
  · intro p _ hp
    rw [Finset.mem_union, not_or] at hp
    rw [ite_eq_right hp.1, ite_eq_right hp.2]

/-- Remark 2.1 (``): Bivariate polynomial expansion
`C_n(c₀, c₁) = ∑_{j₀, j₁ = 0}^n P_{j₀, j₁} c₀^{j₀} c₁^{j₁}`. -/
theorem C2_eq_sum_menagePolyCoeff {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ : R) :
    C2 n c₀ c₁ =
      ∑ j₀ ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (n + 1),
        (menagePolyCoeff n j₀ j₁ : R) * c₀ ^ j₀ * c₁ ^ j₁ := by
  rw [C2_def, perm_eq_sum_perm_row]
  simp_rw [prod_bandCirc_k2_eq_pow]
  let g : Equiv.Perm (Fin n) → ℕ × ℕ := fun σ ↦
    ((Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card,
     (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      g σ ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro σ _
    simp only [g, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp)),
           Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hcongr :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ g σ = (j₀, j₁)),
        c₀ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card *
          c₁ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ g σ = (j₀, j₁)),
          c₀ ^ j₀ * c₁ ^ j₁ := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hpair := (Finset.mem_filter.1 hσ).2
    have h0 : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ :=
      congrArg Prod.fst hpair
    have h1 : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁ :=
      congrArg Prod.snd hpair
    rw [h0, h1]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc, menagePolyCoeff_def]
  congr 1

end BivariatePolynomial

/-! ### Remark 2.2: Ménage numbers `U_n` and straight ménage numbers `V_n` (``) -/

section MenageNumbers

/-- Classical ménage number `U_n = C_n|_{c₀ = c₁ = 0}` (OEIS A000179, Remark 2.2). -/
def menageNumber (n : ℕ) : ℕ := C2 n 0 0

theorem menageNumber_def (n : ℕ) : menageNumber n = C2 n 0 0 := rfl

/-- Straight ménage number `V_n = A_n|_{c₀ = c₁ = 0}` (OEIS A000271, Remark 2.2). -/
def straightMenageNumber (n : ℕ) : ℕ := A2 n 0 0

theorem straightMenageNumber_def (n : ℕ) : straightMenageNumber n = A2 n 0 0 := rfl

private lemma menageNumber_cast {R : Type*} [CommSemiring R] (n : ℕ) :
    (menageNumber n : R) = C2 n (0 : R) (0 : R) := by
  rw [menageNumber_def, C2_def, C2_def, perm_eq_sum_perm_row, perm_eq_sum_perm_row, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [bandCirc_apply, bandRow_def]
  split_ifs with h
  · have hval : (σ p - p).1 = 0 ∨ (σ p - p).1 = 1 := by omega
    rcases hval with h0 | h1
    · have hidx : (⟨(σ p - p).1, h⟩ : Fin 2) = 0 := by ext; simp [h0]
      rw [hidx]; simp
    · have hidx : (⟨(σ p - p).1, h⟩ : Fin 2) = 1 := by ext; simp [h1]
      rw [hidx]; simp
  · simp

private lemma straightMenageNumber_cast {R : Type*} [CommSemiring R] (n : ℕ) :
    (straightMenageNumber n : R) = A2 n (0 : R) (0 : R) := by
  rw [straightMenageNumber_def, A2_def, A2_def, perm_eq_sum_perm_row, perm_eq_sum_perm_row,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [matA_def, bandCirc_apply, bandRow_def]
  split_ifs with h1 h2
  · simp
  · have hval : (σ p - p).1 = 0 ∨ (σ p - p).1 = 1 := by omega
    rcases hval with h0 | h1'
    · have hidx : (⟨(σ p - p).1, h2⟩ : Fin 2) = 0 := by ext; simp [h0]
      rw [hidx]; simp
    · have hidx : (⟨(σ p - p).1, h2⟩ : Fin 2) = 1 := by ext; simp [h1']
      rw [hidx]; simp
  · simp

/-- Remark 2.2 (``): `U_n = P_{0, 0}`, the constant term of the bivariate
permanental polynomial. -/
theorem menageNumber_eq_menagePolyCoeff (n : ℕ) : menageNumber n = menagePolyCoeff n 0 0 := by
  rw [menageNumber_def, C2_eq_sum_menagePolyCoeff, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j₁ _ hj₁
      simp [Nat.zero_pow (Nat.pos_of_ne_zero hj₁)]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  · intro j₀ _ hj₀
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    simp [Nat.zero_pow (Nat.pos_of_ne_zero hj₀)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

/-- Remark 2.2 (``): For `1 ≤ n` (`[NeZero n]`), `U_n` counts 2-discordant
permutations `σ ∈ S_n` satisfying `σ(j) ≠ j` and `σ(j) ≠ j + 1 (mod n)` for all `j`. -/
theorem menageNumber_eq_card_twoDiscordant {n : ℕ} [NeZero n] :
    menageNumber n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin n, σ j ≠ j ∧ σ j ≠ j + 1).card := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  rw [menageNumber_eq_menagePolyCoeff, menagePolyCoeff_def]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  refine ⟨fun ⟨h0, h1⟩ j ↦ ?_, fun h ↦ ⟨fun j _ hj0 ↦ ?_, fun j _ hj1 ↦ ?_⟩⟩
  · have hne0 : (σ j - j).1 ≠ 0 := h0 trivial
    have hne1 : (σ j - j).1 ≠ 1 := h1 trivial
    refine ⟨fun heq ↦ hne0 (by simp [heq]), fun heq ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hne0 (by simp)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      apply hne1
      rw [heq, add_sub_cancel_left]
      rfl
  · exact (h j).1 (sub_eq_zero.1 (Fin.ext hj0))
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exact (h j).1 (Subsingleton.elim _ _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hsub : σ j - j = 1 := by
        ext
        exact hj1
      apply (h j).2
      rw [← sub_eq_iff_eq_add, ← hsub]
      abel

/-- Remark 2.2: Straight ménage number `V_n = A_n|_{c₀ = c₁ = 0}` counts permutations `σ ∈ S_n`
with `σ(j) ∉ {j, j + 1}` (in `ℕ`, without modular wrap-around). -/
theorem straightMenageNumber_eq_card_straightTwoDiscordant (n : ℕ) :
    straightMenageNumber n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1).card := by
  rw [straightMenageNumber_def, A2_def, perm_eq_sum_perm_row]
  have hmat : ∀ p q : Fin n,
      matA (n := n) (diag2Tuple (0 : ℕ) 0) p q =
        if q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1 then 1 else 0 := by
    intro p q
    have hp := p.isLt
    have hq := q.isLt
    by_cases hlt : n - 2 + q.1 < p.1
    · rw [matA_apply_of_lt _ hlt, ite_eq_left (by omega)]
    · rw [matA_apply_of_le _ (not_lt.1 hlt), bandCirc_apply, bandRow_def]
      have : NeZero n := ⟨by omega⟩
      have hsub : (q - p).1 = if p.1 ≤ q.1 then q.1 - p.1 else n + q.1 - p.1 := by
        rw [Fin.val_sub]
        split_ifs with h
        · rw [show n - p.1 + q.1 = (q.1 - p.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hlt2 : (q - p).1 < 2
      · have hnot : ¬ (q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1) := by
          rw [hsub] at hlt2
          split_ifs at hlt2 <;> omega
        rw [dite_eq_left hlt2, ite_eq_right hnot]
        have hval : (q - p).1 = 0 ∨ (q - p).1 = 1 := by omega
        rcases hval with h0 | h1
        · rw [show (⟨(q - p).1, hlt2⟩ : Fin 2) = 0 from Fin.ext h0]; rfl
        · rw [show (⟨(q - p).1, hlt2⟩ : Fin 2) = 1 from Fin.ext h1]; rfl
      · have hcond : q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1 := by
          rw [hsub] at hlt2
          split_ifs at hlt2 <;> omega
        rw [dite_eq_right hlt2, ite_eq_left hcond]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ p : Fin n, matA (n := n) (diag2Tuple (0 : ℕ) 0) p (σ p)) =
        if ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1 then 1 else 0 := by
    intro σ
    simp_rw [hmat]
    by_cases hall : ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (hall j)
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right ?_)
      omega
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]

/-- Remark 2.2 (`min` phrasing for `1 ≤ n`): `V_n` counts permutations `σ ∈ S_n` with
`σ(j) ≠ j` and `σ(j) ≠ min (j + 1) (n - 1)` for all `j : Fin n`. -/
theorem straightMenageNumber_eq_card_straightTwoDiscordant_min {n : ℕ} [NeZero n] :
    straightMenageNumber n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ min (j.1 + 1) (n - 1)).card := by
  rw [straightMenageNumber_eq_card_straightTwoDiscordant]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h j ↦ ⟨(h j).1, ?_⟩, fun h j ↦ ⟨(h j).1, ?_⟩⟩ <;>
    have hlt := (σ j).isLt <;> have hj := j.isLt <;> have hpos : 1 ≤ n := NeZero.pos n <;>
    have hj' := h j <;> omega

/-- Remark 2.2 (``): `U_n = V_n - V_{n-1}` for `2 ≤ n`. -/
theorem menageNumber_eq_sub_straightMenageNumber {n : ℕ} (hn : 2 ≤ n) :
    (menageNumber n : ℤ) = (straightMenageNumber n : ℤ) - (straightMenageNumber (n - 1) : ℤ) := by
  rw [menageNumber_cast, straightMenageNumber_cast, straightMenageNumber_cast,
    C2_eq_A2_sub_of_two_le hn (0 : ℤ) 0]
  ring

/-- Remark 2.2 (``, part 1): `A^{(1)}_n|_{c₀ = c₁ = 0} = V_n + V_{n-1}`
for `2 ≤ n`. -/
theorem A2ColOne_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    A2ColOne (n - 1) (0 : ℤ) 0 =
      (straightMenageNumber n : ℤ) + (straightMenageNumber (n - 1) : ℤ) := by
  rw [straightMenageNumber_cast, straightMenageNumber_cast,
    A2ColOne_eq_A2_sub_of_two_le hn (0 : ℤ) 0]
  ring

/-- Remark 2.2 (``, part 2):
`A_{(n)}|_{c₀ = c₁ = 0} = A(*)_{(n)}|_{c₀ = c₁ = 0} = V_n + V_{n-1} + V_{n-2}` for `2 ≤ n`. -/
theorem A2Sum_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    A2Sum n (0 : ℤ) 0 =
      (straightMenageNumber n : ℤ) + (straightMenageNumber (n - 1) : ℤ) +
        (straightMenageNumber (n - 2) : ℤ) := by
  have hlap := A2_laplace_of_two_le hn (0 : ℤ) 0
  rw [← straightMenageNumber_cast] at hlap
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [A2Sum_two, straightMenageNumber_def, A2_two]
  · have hm : 2 ≤ n - 1 := by omega
    have hcol := A2ColOne_zero_zero hm
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hcol
    linear_combination -hlap + hcol

/-- Remark 2.2 (``): Third-order recurrence for straight ménage numbers
`V_n = (n - 1)(V_{n-1} + V_{n-2}) + V_{n-3}` for `3 ≤ n` (OEIS A000271). -/
theorem straightMenageNumber_rec {n : ℕ} (hn : 3 ≤ n) :
    straightMenageNumber n =
      (n - 1) * (straightMenageNumber (n - 1) + straightMenageNumber (n - 2)) +
        straightMenageNumber (n - 3) := by
  have hn2 : 2 ≤ n := by omega
  have hm : 2 ≤ n - 1 := by omega
  have hrec := A2_rec_of_two_le hn2 (0 : ℤ) 0
  rw [← straightMenageNumber_cast] at hrec
  simp only [zero_mul, add_zero, sub_zero, one_mul, zero_add] at hrec
  have hcol := A2ColOne_zero_zero hm
  have hsum := A2Sum_zero_zero hm
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hsub1] at hcol hsum
  rw [hsub2] at hsum
  rw [hcol, hsum] at hrec
  have hn1 : ((n - 1 : ℕ) : ℤ) = ((n - 2 : ℕ) : ℤ) + 1 := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hint :
      (straightMenageNumber n : ℤ) =
        ((n - 1 : ℕ) : ℤ) *
          ((straightMenageNumber (n - 1) : ℤ) + (straightMenageNumber (n - 2) : ℤ)) +
          (straightMenageNumber (n - 3) : ℤ) := by
    linear_combination hrec -
      ((straightMenageNumber (n - 1) : ℤ) + (straightMenageNumber (n - 2) : ℤ)) * hn1
  exact_mod_cast hint

/-- Remark 2.2 (``): Fourth-order recurrence for classical ménage numbers
`U_n = n U_{n-1} + 2 U_{n-2} - (n - 4) U_{n-3} - U_{n-4}` for `6 ≤ n` (OEIS A000179). -/
theorem menageNumber_rec {n : ℕ} (hn : 6 ≤ n) :
    (menageNumber n : ℤ) =
      (n : ℤ) * (menageNumber (n - 1) : ℤ) + 2 * (menageNumber (n - 2) : ℤ) -
        ((n - 4 : ℕ) : ℤ) * (menageNumber (n - 3) : ℤ) - (menageNumber (n - 4) : ℤ) := by
  have hu0 := menageNumber_eq_sub_straightMenageNumber (n := n) (by omega)
  have hu1 := menageNumber_eq_sub_straightMenageNumber (n := n - 1) (by omega)
  have hu2 := menageNumber_eq_sub_straightMenageNumber (n := n - 2) (by omega)
  have hu3 := menageNumber_eq_sub_straightMenageNumber (n := n - 3) (by omega)
  have hu4 := menageNumber_eq_sub_straightMenageNumber (n := n - 4) (by omega)
  have hv0 : (straightMenageNumber n : ℤ) =
      ((n - 1 : ℕ) : ℤ) *
        ((straightMenageNumber (n - 1) : ℤ) + (straightMenageNumber (n - 2) : ℤ)) +
        (straightMenageNumber (n - 3) : ℤ) := by
    exact_mod_cast straightMenageNumber_rec (n := n) (by omega)
  have hv1 : (straightMenageNumber (n - 1) : ℤ) =
      ((n - 2 : ℕ) : ℤ) *
        ((straightMenageNumber (n - 2) : ℤ) + (straightMenageNumber (n - 3) : ℤ)) +
        (straightMenageNumber (n - 4) : ℤ) := by
    have h := straightMenageNumber_rec (n := n - 1) (by omega)
    have hs1 : n - 1 - 1 = n - 2 := by omega
    have hs2 : n - 1 - 2 = n - 3 := by omega
    have hs3 : n - 1 - 3 = n - 4 := by omega
    rw [hs1, hs2, hs3] at h
    exact_mod_cast h
  have hv2 : (straightMenageNumber (n - 2) : ℤ) =
      ((n - 3 : ℕ) : ℤ) *
        ((straightMenageNumber (n - 3) : ℤ) + (straightMenageNumber (n - 4) : ℤ)) +
        (straightMenageNumber (n - 5) : ℤ) := by
    have h := straightMenageNumber_rec (n := n - 2) (by omega)
    have hs1 : n - 2 - 1 = n - 3 := by omega
    have hs2 : n - 2 - 2 = n - 4 := by omega
    have hs3 : n - 2 - 3 = n - 5 := by omega
    rw [hs1, hs2, hs3] at h
    exact_mod_cast h
  have hs1 : n - 1 - 1 = n - 2 := by omega
  have hs2 : n - 2 - 1 = n - 3 := by omega
  have hs3 : n - 3 - 1 = n - 4 := by omega
  have hs4 : n - 4 - 1 = n - 5 := by omega
  rw [hs1] at hu1
  rw [hs2] at hu2
  rw [hs3] at hu3
  rw [hs4] at hu4
  have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hc3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have hc4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [hc1] at hv0
  rw [hc2] at hv1
  rw [hc3] at hv2
  rw [hc4]
  linear_combination hu0 - (n : ℤ) * hu1 - 2 * hu2 + ((n : ℤ) - 4) * hu3 + hu4 + hv0 - 2 * hv1 + hv2

/-- `V_0 = 1`. -/
@[simp]
theorem straightMenageNumber_zero : straightMenageNumber 0 = 1 := A2_zero 0 0

/-- `V_1 = 0`. -/
@[simp]
theorem straightMenageNumber_one : straightMenageNumber 1 = 0 := A2_one 0 0

/-- `V_2 = 0`. -/
@[simp]
theorem straightMenageNumber_two : straightMenageNumber 2 = 0 := by
  simp [straightMenageNumber_def, A2_two]

/-- `V_3 = 1`. -/
theorem straightMenageNumber_three : straightMenageNumber 3 = 1 := by
  rw [straightMenageNumber_rec (by decide)]
  simp

/-- `V_4 = 3`. -/
theorem straightMenageNumber_four : straightMenageNumber 4 = 3 := by
  rw [straightMenageNumber_rec (by decide)]
  simp [straightMenageNumber_three]

/-- `V_5 = 16`. -/
theorem straightMenageNumber_five : straightMenageNumber 5 = 16 := by
  rw [straightMenageNumber_rec (by decide)]
  simp [straightMenageNumber_four, straightMenageNumber_three]

/-- `U_0 = 1`. -/
@[simp]
theorem menageNumber_zero : menageNumber 0 = 1 := C2_zero 0 0

/-- `U_1 = 0`. -/
@[simp]
theorem menageNumber_one : menageNumber 1 = 0 := C2_one 0 0

/-- `U_2 = 0`. -/
@[simp]
theorem menageNumber_two : menageNumber 2 = 0 := by
  simp [menageNumber_def, C2_two]

/-- `U_3 = 1`. -/
theorem menageNumber_three : menageNumber 3 = 1 := by
  have h := menageNumber_eq_sub_straightMenageNumber (n := 3) (by decide)
  rw [straightMenageNumber_three] at h
  exact Int.ofNat.inj (h.trans (by decide))

/-- `U_4 = 2`. -/
theorem menageNumber_four : menageNumber 4 = 2 := by
  have h := menageNumber_eq_sub_straightMenageNumber (n := 4) (by decide)
  rw [straightMenageNumber_four, straightMenageNumber_three] at h
  exact Int.ofNat.inj (h.trans (by decide))

/-- `U_5 = 13`. -/
theorem menageNumber_five : menageNumber 5 = 13 := by
  have h := menageNumber_eq_sub_straightMenageNumber (n := 5) (by decide)
  rw [straightMenageNumber_five, straightMenageNumber_four] at h
  exact Int.ofNat.inj (h.trans (by decide))

/-- Boundary counterexample at `n = 5` to Eq. (``): `U_5 = 13`, whereas
`5 U_4 + 2 U_3 - (5 - 4) U_2 - U_1 = 5 * 2 + 2 * 1 - 1 * 0 - 0 = 12`. -/
theorem menage_rec_five_ne :
    (menageNumber 5 : ℤ) ≠
      (5 : ℤ) * (menageNumber 4 : ℤ) + 2 * (menageNumber 3 : ℤ) -
        ((5 - 4 : ℕ) : ℤ) * (menageNumber 2 : ℤ) - (menageNumber 1 : ℤ) := by
  rw [menageNumber_five, menageNumber_four, menageNumber_three, menageNumber_two,
    menageNumber_one]
  norm_num

end MenageNumbers

end Papers.arxiv_2109_01740
