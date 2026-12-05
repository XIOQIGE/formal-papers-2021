module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Mohsin Ahmed, "Namaste Franklin, from
   the magic squares of Narayana Pandita", arXiv:2108.08915 (v1),
   https://arxiv.org/abs/2108.08915. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08915.FranklinVerification

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pandiagonal Sums and Non-Magic Diagonals of Constructed Franklin Squares (Lemma 2.2)

This module formalizes Lemma 2.2 (``) and the non-magic main-diagonal
observation of Section 1 for the constructed Franklin squares `franklinSquare (2 ^ r)` and
`franklinSquareAlgo1 (2 ^ r)` (`r ≥ 3`) in Maya Mohsin Ahmed, *Namaste Franklin, from the magic
squares of Narayana Pandita*, `arXiv:2108.08915v1`.

## Main declarations

- `Papers.arxiv_2108_08915.franklinChadya_halfShift_pair`: exact `y_{i,j}` half-shift sum
  formula for `franklinChadya (2 ^ r)`.
- `Papers.arxiv_2108_08915.franklinFlippedChadaka_halfShift_pair`: exact `d_{i,j}` half-shift
  sum formula for `franklinFlippedChadaka (2 ^ r)`.
- `Papers.arxiv_2108_08915.franklinSquare_leftPandiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_rightPandiagSum`: every left and right pandiagonal
  of `franklinSquare (2 ^ r)` sums to `magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2` when `Even c.val` and
  `magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2` otherwise.
- `Papers.arxiv_2108_08915.franklinSquare_mainDiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_antiDiagSum`,
  `Papers.arxiv_2108_08915.franklinSquare_not_isMagicSquare`,
  `Papers.arxiv_2108_08915.franklinSquareAlgo1_not_isMagicSquare`: main diagonal equals
  `magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2`, anti-diagonal equals
  `magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2`, so `franklinSquare (2 ^ r)` is not a traditional magic
  square.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 1 (p. 3,
  non-magic diagonals of Franklin squares) and Section 2, Lemma 2.2
  (``).

## Formalization Notes

1. **Lemma 2.2 (``)**: The source statement quantifies over an
   arbitrary `n × n` Franklin square, while its proof computes `y_{i,j}` and `d_{i,j}` for the
   Chadya–Chadaka constructed square `franklinSquare (2 ^ r)`. Counterexamples `franklinF2`
   (pandiagonals `M ± 8`) and `panmagicFranklin8` (pandiagonals `M`) are formalized in
   `Papers/arxiv_2108_08915/Examples.lean`.
2. **Lemma 2.2 (`d_{i, n/4 + j}` formula for even `i`, line 2508)**: For even 1-indexed `i` and
   `1 ≤ j ≤ n / 4`, the source prints `n ^ 2 + (n / 2 - 2 * (j - 1)) * n`, whereas the
   construction and displayed tables (`n ^ 2 + 6n, ..., n ^ 2`) give `n ^ 2 + (n / 2 - 2 * j) * n`
   (`franklinFlippedChadaka_halfShift_pair` formalizes the exact formula, with a concrete order-8
   counterexample in `Examples.lean`).
-/

public section

namespace Papers.arxiv_2108_08915

/-! ### Private Arithmetic and Bijective Reindexing Helpers -/

section Helpers

private lemma two_pow_eq_eight_mul {r : ℕ} (hr : 3 ≤ r) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ r = 8 * m := by
  rcases eight_dvd_two_pow hr with ⟨m, hm⟩
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  exact ⟨m, by omega, hm⟩

private lemma two_pow_sq_div_two {r m : ℕ} (hnm : 2 ^ r = 8 * m) :
    (2 ^ r) ^ 2 / 2 = 32 * m ^ 2 := by
  have : (2 ^ r) ^ 2 = 2 * (32 * m ^ 2) := by rw [hnm]; ring
  rw [this, Nat.mul_div_right _ (by decide)]

private lemma mod_of_ge_lt_two_mul {a M : ℕ} (h1 : M ≤ a) (h2 : a < 2 * M) :
    a % M = a - M := by
  have h : a = (a - M) + 1 * M := by omega
  conv_lhs => rw [h]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_lt_two_mul_ite {a M : ℕ} (h : a < 2 * M) :
    a % M = if a < M then a else a - M := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · exact mod_of_ge_lt_two_mul (by omega) h

private lemma fin_add_val_eq {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  rw [Fin.val_add]; exact mod_lt_two_mul_ite (by have := a.isLt; have := b.isLt; omega)

private lemma fin_sub_val_eq {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  rw [Fin.sub_def]; dsimp only
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · have h1 : n - b.val + a.val = (a.val - b.val) + 1 * n := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show n - b.val + a.val = a.val + n - b.val by omega, Nat.mod_eq_of_lt (by omega)]

private lemma even_fin_add_iff {n : ℕ} (hn : 2 ∣ n) (a b : Fin n) :
    Even (a + b).val ↔ (Even a.val ↔ Even b.val) := by
  rcases hn with ⟨k, rfl⟩
  rw [fin_add_val_eq]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma even_fin_sub_iff {n : ℕ} (hn : 2 ∣ n) (a b : Fin n) :
    Even (a - b).val ↔ (Even a.val ↔ Even b.val) := by
  rcases hn with ⟨k, rfl⟩
  rw [fin_sub_val_eq]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.even_iff]
  split_ifs <;> omega

private lemma halfShift_val_eq {n : ℕ} (hn : 2 ∣ n) (x : Fin n) :
    (x + ⟨n / 2, by rcases hn with ⟨q, rfl⟩; have := x.isLt; omega⟩).val =
      if x.val < n / 2 then x.val + n / 2 else x.val - n / 2 := by
  rcases hn with ⟨q, rfl⟩
  have hdiv : 2 * q / 2 = q := by omega
  have hx := x.isLt
  rw [fin_add_val_eq]
  dsimp only
  simp_rw [hdiv]
  split_ifs <;> omega

private lemma blockIdx_val_eq {n : ℕ} (hn : 4 ∣ n) {j : ℕ} (hj : j < n) :
    franklinBlockIdx n j = if j < n / 4 then j + 3 * (n / 4) else j - n / 4 := by
  rcases hn with ⟨k, rfl⟩
  rw [franklinBlockIdx_def, show 4 * k / 4 = k by omega]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have heq : j + 3 * k = (j - k) + 1 * (4 * k) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma sum_fin_pair {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ p : Fin m, (f ⟨2 * p.val, by omega⟩ + f ⟨2 * p.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin (2 * (m + 1)), f i) =
        ∑ i : Fin (2 * m + 1 + 1), f ⟨i.val, by omega⟩ :=
      Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin (2 * m + 1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
    congr 1; exact ih (fun i ↦ f ⟨i.val, by omega⟩)

private lemma sum_fin_split {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (∑ i : Fin (2 * m), f i) =
      ∑ p : Fin m, (f ⟨p.val, by omega⟩ + f ⟨m + p.val, by omega⟩) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) ↦ i.val < m) f]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun p _ ↦ ⟨⟨p.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.isLt⟩,
        Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij
      (fun i hi ↦ (⟨i.val - m, by
        have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have := Fin.mk.inj hab; exact Fin.ext (by omega))
      (fun p _ ↦ ⟨⟨m + p.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; congr 1; ext; dsimp; omega)

private lemma sum_fin_cast {a b : ℕ} (h : a = b) (f : Fin a → ℕ) (g : Fin b → ℕ)
    (hfg : ∀ i : Fin a, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    (∑ i : Fin a, f i) = ∑ j : Fin b, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma fin_add_half_bij {m : ℕ} (hm : 1 ≤ m) (b : ℕ) :
    Function.Bijective (fun t : Fin (2 * m) ↦
      (⟨((b + 2 * t.val) % (4 * m)) / 2,
        Nat.div_lt_of_lt_mul (by
          have hlt : (b + 2 * t.val) % (4 * m) < 4 * m := Nat.mod_lt _ (by omega)
          omega)⟩ : Fin (2 * m))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t1 t2 ht ↦ ?_, rfl⟩
  have hv : ((b + 2 * t1.val) % (4 * m)) / 2 = ((b + 2 * t2.val) % (4 * m)) / 2 :=
    congrArg Fin.val ht
  have hmod2 : (b + 2 * t1.val) % (4 * m) % 2 = (b + 2 * t2.val) % (4 * m) % 2 := by
    have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
    rw [Nat.mod_mod_of_dvd _ h2, Nat.mod_mod_of_dvd _ h2]
    omega
  have heq : (b + 2 * t1.val) % (4 * m) = (b + 2 * t2.val) % (4 * m) := by omega
  have hd1 := Nat.div_add_mod (b + 2 * t1.val) (4 * m)
  have hd2 := Nat.div_add_mod (b + 2 * t2.val) (4 * m)
  have h1 := t1.isLt; have h2 := t2.isLt
  ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hq1 : (b + 2 * t1.val) / (4 * m) ≤ (b + 2 * t2.val) / (4 * m) :=
      Nat.div_le_div_right (by omega)
    rcases Nat.eq_or_lt_of_le hq1 with hEq | hLt
    · rw [hEq] at hd1; omega
    · have hStep : (b + 2 * t1.val) / (4 * m) + 1 ≤ (b + 2 * t2.val) / (4 * m) := hLt
      have hMul : 4 * m * ((b + 2 * t1.val) / (4 * m)) + 4 * m ≤
          4 * m * ((b + 2 * t2.val) / (4 * m)) := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (4 * m) hStep
      omega
  · have hq1 : (b + 2 * t2.val) / (4 * m) ≤ (b + 2 * t1.val) / (4 * m) :=
      Nat.div_le_div_right (by omega)
    rcases Nat.eq_or_lt_of_le hq1 with hEq | hLt
    · rw [hEq] at hd2; omega
    · have hStep : (b + 2 * t2.val) / (4 * m) + 1 ≤ (b + 2 * t1.val) / (4 * m) := hLt
      have hMul : 4 * m * ((b + 2 * t2.val) / (4 * m)) + 4 * m ≤
          4 * m * ((b + 2 * t1.val) / (4 * m)) := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (4 * m) hStep
      omega

private lemma sum_fin_bij_two_mul_add {m : ℕ} (hm : 1 ≤ m) (b : ℕ) (g : ℕ → ℕ) :
    (∑ t : Fin (2 * m), g ((b + 2 * t.val) % (4 * m))) =
      ∑ u : Fin (2 * m), g (2 * u.val + b % 2) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun t ↦
    ⟨((b + 2 * t.val) % (4 * m)) / 2,
      Nat.div_lt_of_lt_mul (by
        have hlt : (b + 2 * t.val) % (4 * m) < 4 * m := Nat.mod_lt _ (by omega)
        omega)⟩
  refine Fintype.sum_bijective f (fin_add_half_bij hm b)
    (fun t ↦ g ((b + 2 * t.val) % (4 * m))) (fun u ↦ g (2 * u.val + b % 2)) fun t ↦ ?_
  dsimp only [f]
  congr 1
  have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
  have hm2 : (b + 2 * t.val) % (4 * m) % 2 = b % 2 := by
    rw [Nat.mod_mod_of_dvd _ h2]; omega
  omega

private lemma fin_sub_half_bij {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    Function.Bijective (fun t : Fin (2 * m) ↦
      (⟨((a + 4 * m - 2 * t.val) % (4 * m)) / 2,
        Nat.div_lt_of_lt_mul (by
          have hlt : (a + 4 * m - 2 * t.val) % (4 * m) < 4 * m := Nat.mod_lt _ (by omega)
          omega)⟩ : Fin (2 * m))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t1 t2 ht ↦ ?_, rfl⟩
  have h1 := t1.isLt; have h2 := t2.isLt
  have hv : ((a + 4 * m - 2 * t1.val) % (4 * m)) / 2 =
      ((a + 4 * m - 2 * t2.val) % (4 * m)) / 2 := congrArg Fin.val ht
  have hmod2 : (a + 4 * m - 2 * t1.val) % (4 * m) % 2 =
      (a + 4 * m - 2 * t2.val) % (4 * m) % 2 := by
    have h2dvd : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd]
    have hle1 : 2 * t1.val ≤ a + 4 * m := by omega
    have hle2 : 2 * t2.val ≤ a + 4 * m := by omega
    omega
  have heq : (a + 4 * m - 2 * t1.val) % (4 * m) =
      (a + 4 * m - 2 * t2.val) % (4 * m) := by omega
  have hd1 := Nat.div_add_mod (a + 4 * m - 2 * t1.val) (4 * m)
  have hd2 := Nat.div_add_mod (a + 4 * m - 2 * t2.val) (4 * m)
  ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlt2 : a + 4 * m - 2 * t2.val < a + 4 * m - 2 * t1.val := by omega
    have hgap : a + 4 * m - 2 * t1.val < a + 4 * m - 2 * t2.val + 4 * m := by omega
    have hq1 : (a + 4 * m - 2 * t2.val) / (4 * m) ≤ (a + 4 * m - 2 * t1.val) / (4 * m) :=
      Nat.div_le_div_right hlt2.le
    rcases Nat.eq_or_lt_of_le hq1 with hEq | hLt
    · rw [hEq] at hd2; omega
    · have hStep : (a + 4 * m - 2 * t2.val) / (4 * m) + 1 ≤
          (a + 4 * m - 2 * t1.val) / (4 * m) := hLt
      have hMul : 4 * m * ((a + 4 * m - 2 * t2.val) / (4 * m)) + 4 * m ≤
          4 * m * ((a + 4 * m - 2 * t1.val) / (4 * m)) := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (4 * m) hStep
      omega
  · have hlt2 : a + 4 * m - 2 * t1.val < a + 4 * m - 2 * t2.val := by omega
    have hgap : a + 4 * m - 2 * t2.val < a + 4 * m - 2 * t1.val + 4 * m := by omega
    have hq1 : (a + 4 * m - 2 * t1.val) / (4 * m) ≤ (a + 4 * m - 2 * t2.val) / (4 * m) :=
      Nat.div_le_div_right hlt2.le
    rcases Nat.eq_or_lt_of_le hq1 with hEq | hLt
    · rw [hEq] at hd1; omega
    · have hStep : (a + 4 * m - 2 * t1.val) / (4 * m) + 1 ≤
          (a + 4 * m - 2 * t2.val) / (4 * m) := hLt
      have hMul : 4 * m * ((a + 4 * m - 2 * t1.val) / (4 * m)) + 4 * m ≤
          4 * m * ((a + 4 * m - 2 * t2.val) / (4 * m)) := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (4 * m) hStep
      omega

private lemma sum_fin_bij_sub_two_mul {m : ℕ} (hm : 1 ≤ m) (a : ℕ) (g : ℕ → ℕ) :
    (∑ t : Fin (2 * m), g ((a + 4 * m - 2 * t.val) % (4 * m))) =
      ∑ u : Fin (2 * m), g (2 * u.val + a % 2) := by
  let f : Fin (2 * m) → Fin (2 * m) := fun t ↦
    ⟨((a + 4 * m - 2 * t.val) % (4 * m)) / 2,
      Nat.div_lt_of_lt_mul (by
        have hlt : (a + 4 * m - 2 * t.val) % (4 * m) < 4 * m :=
          Nat.mod_lt _ (by omega)
        omega)⟩
  refine Fintype.sum_bijective f (fin_sub_half_bij hm a)
    (fun t ↦ g ((a + 4 * m - 2 * t.val) % (4 * m))) (fun u ↦ g (2 * u.val + a % 2)) fun t ↦ ?_
  dsimp only [f]
  congr 1
  have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
  have hle : 2 * t.val ≤ a + 4 * m := by have := t.isLt; omega
  have hm2 : (a + 4 * m - 2 * t.val) % (4 * m) % 2 = a % 2 := by
    rw [Nat.mod_mod_of_dvd _ h2]
    omega
  omega

end Helpers

/-! ### Chadya and Flipped-Chadaka Half-Shift Pairs (`y_{i,j}` and `d_{i,j}`) -/

section HalfShiftPairs

/-- The half-shifted Chadya pair sum `y_{i,j} = ch_{i,j} + ch_{i + n/2, j + n/2}` in
`franklinChadya (2 ^ r)` (`r ≥ 3`). -/
theorem franklinChadya_halfShift_pair {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r)) :
    let h : Fin (2 ^ r) := ⟨2 ^ r / 2, by have := i.isLt; omega⟩
    franklinChadya (2 ^ r) i j + franklinChadya (2 ^ r) (i + h) (j + h) =
      if (i.val % (2 ^ r / 2) < 2 ^ r / 4 ↔ (Even i.val ↔ Even j.val)) then
        5 * (2 ^ r / 4) + 1
      else
        3 * (2 ^ r / 4) + 1 := by
  dsimp only
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hs := franklinSeedCol_bounds hn4 (pow_pos (by decide) r) i
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hDiv34 : 3 * (2 ^ r) / 4 = 6 * m := by rw [hnm]; omega
  have hiVal := halfShift_val_eq hn2 i
  have hiPar : Even (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val ↔ Even i.val := by
    rw [even_fin_add_iff hn2]; dsimp; simp only [Nat.even_iff]; rw [hDiv2]; omega
  have hjPar : Even (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val ↔ Even j.val := by
    rw [even_fin_add_iff hn2]; dsimp; simp only [Nat.even_iff]; rw [hDiv2]; omega
  have hM1 : (i.val % 2 = j.val % 2) ↔ (Even i.val ↔ Even j.val) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  have hM2 : ((i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 =
      (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2) ↔ (Even i.val ↔ Even j.val) := by
    have hE1 : (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 = 0 ↔ Even i.val := by
      rw [← Nat.even_iff]; exact hiPar
    have hE2 : (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 = 0 ↔ Even j.val := by
      rw [← Nat.even_iff]; exact hjPar
    have hB1 : ((i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 =
        (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2) ↔
        ((i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 = 0 ↔
          (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val % 2 = 0) := by omega
    exact Iff.trans hB1 (iff_congr hE1 hE2)
  rw [franklinChadya_apply, franklinChadya_apply, franklinSeedCol_def, franklinSeedCol_def]
  simp only [hM1, hM2]
  have hiLt : i.val < 8 * m := by rw [← hnm]; exact i.isLt
  have hSumSeed :
      franklinSeedCol (2 ^ r) i + franklinSeedCol (2 ^ r) (i + ⟨2 ^ r / 2, by omega⟩) =
        if i.val % (2 ^ r / 2) < 2 ^ r / 4 then 5 * (2 ^ r / 4) + 1 else 3 * (2 ^ r / 4) + 1 := by
    rw [franklinSeedCol_def, franklinSeedCol_def, hiVal, mod_lt_two_mul_ite (by rw [hDiv2]; omega),
      hDiv2, hDiv4, hDiv34]
    have h2r : 2 ^ r = 8 * m := hnm
    split_ifs <;> omega
  have hAlt : ∀ a b : ℕ, a ≤ 2 ^ r → b ≤ 2 ^ r →
      a + b = (if i.val % (2 ^ r / 2) < 2 ^ r / 4 then 5 * (2 ^ r / 4) + 1
        else 3 * (2 ^ r / 4) + 1) →
      (2 ^ r + 1 - a) + (2 ^ r + 1 - b) =
        if i.val % (2 ^ r / 2) < 2 ^ r / 4 then 3 * (2 ^ r / 4) + 1
        else 5 * (2 ^ r / 4) + 1 := by
    intro a b ha hb hab
    rw [hnm, show 8 * m / 4 = 2 * m by omega] at *
    split_ifs at hab ⊢ <;> omega
  rw [← franklinSeedCol_def, ← franklinSeedCol_def]
  have hS1 := franklinSeedCol_bounds hn4 (pow_pos (by decide) r) i
  have hS2 := franklinSeedCol_bounds hn4 (pow_pos (by decide) r)
    (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩)
  by_cases hEq : (Even i.val ↔ Even j.val)
  · simp only [hEq, ↓reduceIte]
    rw [hSumSeed]
    by_cases hq : i.val % (2 ^ r / 2) < 2 ^ r / 4 <;> simp [hq]
  · simp only [hEq, ↓reduceIte]
    rw [hAlt _ _ hS1.2 hS2.2 hSumSeed]
    by_cases hq : i.val % (2 ^ r / 2) < 2 ^ r / 4 <;> simp [hq]

private lemma flippedChadaka_pair_nat {m jv : ℕ} (hj : jv < 8 * m) (b : Bool) :
    let jv' := if jv < 4 * m then jv + 4 * m else jv - 4 * m
    let f1 := if jv < 2 * m then jv + 3 * (2 * m) else jv - 2 * m
    let f2 := if jv' < 2 * m then jv' + 3 * (2 * m) else jv' - 2 * m
    let jm := if jv < 4 * m then jv else jv - 4 * m
    (if b then (f1 + f2) * (8 * m)
     else ((8 * m - 1 - f1) + (8 * m - 1 - f2)) * (8 * m)) =
    if b then
      if jm < 2 * m then (8 * m + 2 * jm) * (8 * m)
      else (4 * m + 2 * (jm - 2 * m)) * (8 * m)
    else
      if jm < 2 * m then (8 * m - 2 * (jm + 1)) * (8 * m)
      else (3 * (4 * m) - 2 * (jm - 2 * m + 1)) * (8 * m) := by
  cases b <;> dsimp only <;> split_ifs <;> (congr 1; omega)

/-- The half-shifted flipped-Chadaka pair sum `d_{i,j} = cd_{i,j} + cd_{i + n/2, j + n/2}` in
`franklinFlippedChadaka (2 ^ r)` (`r ≥ 3`). -/
theorem franklinFlippedChadaka_halfShift_pair {r : ℕ} (hr : 3 ≤ r) (i j : Fin (2 ^ r)) :
    let h : Fin (2 ^ r) := ⟨2 ^ r / 2, by have := i.isLt; omega⟩
    franklinFlippedChadaka (2 ^ r) i j + franklinFlippedChadaka (2 ^ r) (i + h) (j + h) =
      if Even i.val then
        if j.val % (2 ^ r / 2) < 2 ^ r / 4 then
          (2 ^ r + 2 * (j.val % (2 ^ r / 2))) * 2 ^ r
        else
          (2 ^ r / 2 + 2 * (j.val % (2 ^ r / 2) - 2 ^ r / 4)) * 2 ^ r
      else
        if j.val % (2 ^ r / 2) < 2 ^ r / 4 then
          (2 ^ r - 2 * (j.val % (2 ^ r / 2) + 1)) * 2 ^ r
        else
          (3 * (2 ^ r / 2) - 2 * (j.val % (2 ^ r / 2) - 2 ^ r / 4 + 1)) * 2 ^ r := by
  dsimp only
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  have hn4 : 4 ∣ 2 ^ r := four_dvd_two_pow hr
  have hjVal := halfShift_val_eq hn2 j
  have hiPar : Even (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val ↔ Even i.val := by
    rw [even_fin_add_iff hn2]; dsimp; simp only [Nat.even_iff]
    rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]; omega
  rw [franklinFlippedChadaka_apply, franklinFlippedChadaka_apply]
  have hjLt : j.val < 2 ^ r := j.isLt
  have hjShiftLt : (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val < 2 ^ r :=
    (j + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).isLt
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  have hjLt' : j.val < 8 * m := by rw [← hnm]; exact hjLt
  rw [blockIdx_val_eq hn4 hjLt, blockIdx_val_eq hn4 hjShiftLt, hjVal,
    mod_lt_two_mul_ite (by rw [hDiv2]; omega)]
  have hn8 : 2 ^ r = 8 * m := hnm
  by_cases hEv : Even i.val
  · have hEv' : Even (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val := hiPar.mpr hEv
    simp only [hEv, hEv', ↓reduceIte, ← Nat.add_mul]
    rw [hDiv2, hDiv4]
    have hNat := flippedChadaka_pair_nat hjLt' true
    dsimp only at hNat
    simp only [↓reduceIte, ← hn8] at hNat
    exact hNat
  · have hEv' : ¬ Even (i + ⟨2 ^ r / 2, by have := i.isLt; omega⟩).val :=
      fun h ↦ hEv (hiPar.mp h)
    simp only [hEv, hEv', ↓reduceIte, ← Nat.add_mul]
    rw [hDiv2, hDiv4]
    have hNat := flippedChadaka_pair_nat hjLt' false
    dsimp only at hNat
    simp only [Bool.false_eq_true, ↓reduceIte, ← hn8] at hNat
    exact hNat

end HalfShiftPairs

/-! ### Pandiagonal Sums and Non-Magic Diagonals (Lemma 2.2) -/

section Pandiagonals

private lemma d_sum_eval {m : ℕ} (hm : 1 ≤ m) (c : Fin (8 * m))
    (col : Fin (4 * m) → Fin (8 * m))
    (hDir : (∀ k : Fin (4 * m), (col k).val % (4 * m) = (c.val + k.val) % (4 * m)) ∨
      (∀ k : Fin (4 * m),
        (col k).val % (4 * m) = (4 * m + c.val % (4 * m) - k.val) % (4 * m))) :
    (∑ k : Fin (4 * m),
        if Even k.val then
          if (col k).val % (4 * m) < 2 * m then
            (8 * m + 2 * ((col k).val % (4 * m))) * (8 * m)
          else
            (4 * m + 2 * ((col k).val % (4 * m) - 2 * m)) * (8 * m)
        else
          if (col k).val % (4 * m) < 2 * m then
            (8 * m - 2 * ((col k).val % (4 * m) + 1)) * (8 * m)
          else
            (3 * (4 * m) - 2 * ((col k).val % (4 * m) - 2 * m + 1)) * (8 * m)) =
      if Even c.val then 4 * m * (8 * m) ^ 2 - (8 * m) ^ 2
      else 4 * m * (8 * m) ^ 2 := by
  let eFn : ℕ → ℕ := fun j0 ↦
    if j0 < 2 * m then 8 * m + 2 * j0 else 4 * m + 2 * (j0 - 2 * m)
  let oFn : ℕ → ℕ := fun j0 ↦
    if j0 < 2 * m then 8 * m - 2 * (j0 + 1) else 3 * (4 * m) - 2 * (j0 - 2 * m + 1)
  have hFactor : ∀ k : Fin (4 * m),
      (if Even k.val then
          if (col k).val % (4 * m) < 2 * m then
            (8 * m + 2 * ((col k).val % (4 * m))) * (8 * m)
          else
            (4 * m + 2 * ((col k).val % (4 * m) - 2 * m)) * (8 * m)
        else
          if (col k).val % (4 * m) < 2 * m then
            (8 * m - 2 * ((col k).val % (4 * m) + 1)) * (8 * m)
          else
            (3 * (4 * m) - 2 * ((col k).val % (4 * m) - 2 * m + 1)) * (8 * m)) =
        (if Even k.val then eFn ((col k).val % (4 * m)) else oFn ((col k).val % (4 * m))) *
          (8 * m) := by
    intro k
    by_cases hk : Even k.val <;> simp only [hk, ↓reduceIte, eFn, oFn] <;> split_ifs <;> rfl
  simp_rw [hFactor, ← Finset.sum_mul]
  rw [sum_fin_cast (show 4 * m = 2 * (2 * m) by ring)
    (fun k ↦ if Even k.val then eFn ((col k).val % (4 * m)) else oFn ((col k).val % (4 * m)))
    (fun k ↦ if Even k.val then eFn ((col ⟨k.val, by omega⟩).val % (4 * m))
      else oFn ((col ⟨k.val, by omega⟩).val % (4 * m))) (fun _ ↦ rfl), sum_fin_pair]
  have hPair : ∀ p : Fin (2 * m),
      (if Even (2 * p.val) then eFn ((col ⟨2 * p.val, by omega⟩).val % (4 * m))
        else oFn ((col ⟨2 * p.val, by omega⟩).val % (4 * m))) +
      (if Even (2 * p.val + 1) then eFn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m))
        else oFn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m))) =
      eFn ((col ⟨2 * p.val, by omega⟩).val % (4 * m)) +
        oFn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m)) := by
    intro p
    have hE : Even (2 * p.val) := ⟨p.val, by ring⟩
    have hO : ¬ Even (2 * p.val + 1) := by rw [Nat.even_iff]; omega
    simp only [hE, hO, ↓reduceIte]
  simp_rw [hPair, Finset.sum_add_distrib]
  have hEvenSum : ∀ fn : ℕ → ℕ,
      (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val, by omega⟩).val % (4 * m))) =
      ∑ u : Fin (2 * m), fn (2 * u.val + c.val % 2) := by
    intro fn
    rcases hDir with hL | hR
    · have h1 : (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val, by omega⟩).val % (4 * m))) =
          ∑ p : Fin (2 * m), fn ((c.val + 2 * p.val) % (4 * m)) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hL ⟨2 * p.val, by omega⟩]
      rw [h1, sum_fin_bij_two_mul_add hm]
    · have h1 : (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val, by omega⟩).val % (4 * m))) =
          ∑ p : Fin (2 * m), fn ((c.val % (4 * m) + 4 * m - 2 * p.val) % (4 * m)) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [hR ⟨2 * p.val, by omega⟩]; dsimp
          rw [Nat.add_comm (4 * m) (c.val % (4 * m))]
      rw [h1, sum_fin_bij_sub_two_mul hm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
      rw [Nat.mod_mod_of_dvd _ h2]
  have hOddSum : ∀ fn : ℕ → ℕ,
      (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m))) =
      ∑ u : Fin (2 * m), fn (2 * u.val + (c.val + 1) % 2) := by
    intro fn
    rcases hDir with hL | hR
    · have h1 : (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m))) =
          ∑ p : Fin (2 * m), fn (((c.val + 1) + 2 * p.val) % (4 * m)) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [hL ⟨2 * p.val + 1, by omega⟩]; dsimp
          rw [show c.val + (2 * p.val + 1) = (c.val + 1) + 2 * p.val by ring]
      rw [h1, sum_fin_bij_two_mul_add hm]
    · have h1 : (∑ p : Fin (2 * m), fn ((col ⟨2 * p.val + 1, by omega⟩).val % (4 * m))) =
          ∑ p : Fin (2 * m), fn ((4 * m + c.val % (4 * m) - 1 + 4 * m - 2 * p.val) % (4 * m)) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [hR ⟨2 * p.val + 1, by omega⟩]; dsimp
          have hlt : 2 * p.val + 1 ≤ 4 * m := by omega
          have hc1 : 1 ≤ 4 * m + c.val % (4 * m) := by omega
          have heq : 4 * m + c.val % (4 * m) - (2 * p.val + 1) + 1 * (4 * m) =
              (4 * m + c.val % (4 * m) - 1 + 4 * m - 2 * p.val) := by omega
          rw [← heq, Nat.add_mul_mod_self_right]
      rw [h1, sum_fin_bij_sub_two_mul hm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
      have hc2 : (4 * m + c.val % (4 * m) - 1) % 2 = (c.val + 1) % 2 := by
        have hmod : c.val % (4 * m) % 2 = c.val % 2 := Nat.mod_mod_of_dvd _ h2
        omega
      rw [hc2]
  rw [hEvenSum eFn, hOddSum oFn, ← Finset.sum_add_distrib]
  have hStep : ∀ u : Fin (2 * m),
      eFn (2 * u.val + c.val % 2) + oFn (2 * u.val + (c.val + 1) % 2) =
      if Even c.val then 16 * m - 4 else 16 * m := by
    intro u
    have hu := u.isLt
    by_cases hc : Even c.val
    · have hc0 : c.val % 2 = 0 := Nat.even_iff.mp hc
      have hc1 : (c.val + 1) % 2 = 1 := by omega
      simp only [hc, hc0, hc1, ↓reduceIte, eFn, oFn]
      split_ifs <;> omega
    · have hc0 : c.val % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hc)
      have hc1 : (c.val + 1) % 2 = 0 := by omega
      simp only [hc, hc0, hc1, ↓reduceIte, eFn, oFn]
      split_ifs <;> omega
  simp_rw [hStep, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  by_cases hc : Even c.val
  · simp only [hc, ↓reduceIte]
    have h4 : 4 ≤ 16 * m := by omega
    zify [h4, show (8 * m) ^ 2 ≤ 4 * m * (8 * m) ^ 2 by nlinarith]; ring
  · simp only [hc, ↓reduceIte]; ring

private lemma pandiag_sum_common {r : ℕ} (hr : 3 ≤ r) (c : Fin (2 ^ r))
    (col : Fin (2 ^ r) → Fin (2 ^ r))
    (hShift : ∀ k : Fin (2 ^ r),
      col (k + ⟨2 ^ r / 2, by have := k.isLt; omega⟩) =
        col k + ⟨2 ^ r / 2, by have := k.isLt; omega⟩)
    (hPar : ∀ k : Fin (2 ^ r), Even (col k).val ↔ (Even k.val ↔ Even c.val))
    (hDir : (∀ k : Fin (2 ^ r), k.val < 2 ^ r / 2 →
        (col k).val % (2 ^ r / 2) = (c.val + k.val) % (2 ^ r / 2)) ∨
      (∀ k : Fin (2 ^ r), k.val < 2 ^ r / 2 →
        (col k).val % (2 ^ r / 2) = (2 ^ r / 2 + c.val % (2 ^ r / 2) - k.val) % (2 ^ r / 2))) :
    (∑ k : Fin (2 ^ r), franklinSquare (2 ^ r) k (col k)) =
      if Even c.val then magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2
      else magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  have hDiv4 : 2 ^ r / 4 = 2 * m := by rw [hnm]; omega
  let h : Fin (2 ^ r) := ⟨2 ^ r / 2, by rw [hnm]; omega⟩
  have hSplit :
      (∑ k : Fin (2 ^ r), franklinSquare (2 ^ r) k (col k)) =
      ∑ k : Fin (4 * m),
        (franklinSquare (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩) +
          franklinSquare (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
            (col ⟨k.val, by rw [hnm]; omega⟩ + h)) := by
    rw [sum_fin_cast hnm _ (fun k : Fin (8 * m) ↦
      franklinSquare (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩))
      (fun _ ↦ rfl)]
    rw [sum_fin_cast (show 8 * m = 2 * (4 * m) by ring) _
      (fun k : Fin (2 * (4 * m)) ↦
        franklinSquare (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩))
      (fun _ ↦ rfl), sum_fin_split]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hK : (⟨4 * m + k.val, by rw [hnm]; omega⟩ : Fin (2 ^ r)).val =
        (⟨k.val, by rw [hnm]; omega⟩ + h : Fin (2 ^ r)).val := by
      have h2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
      rw [halfShift_val_eq h2]
      dsimp only
      rw [hDiv2, ite_eq_left (show k.val < 4 * m from k.isLt)]
      omega
    have hkFin : (⟨4 * m + k.val, by rw [hnm]; omega⟩ : Fin (2 ^ r)) =
        ⟨k.val, by rw [hnm]; omega⟩ + h := Fin.ext hK
    have hCol : col ⟨4 * m + k.val, by rw [hnm]; omega⟩ =
        col ⟨k.val, by rw [hnm]; omega⟩ + h := by
      rw [hkFin, hShift]
    dsimp only
    rw [← hkFin, ← hCol]
  rw [hSplit]
  have hDecomp : ∀ k : Fin (4 * m),
      franklinSquare (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩) +
        franklinSquare (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
          (col ⟨k.val, by rw [hnm]; omega⟩ + h) =
      (franklinChadya (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩) +
        franklinChadya (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
          (col ⟨k.val, by rw [hnm]; omega⟩ + h)) +
      (franklinFlippedChadaka (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩
          (col ⟨k.val, by rw [hnm]; omega⟩) +
        franklinFlippedChadaka (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
          (col ⟨k.val, by rw [hnm]; omega⟩ + h)) := fun k ↦ by
    rw [franklinSquare_apply, franklinSquare_apply]; ring
  simp_rw [hDecomp, Finset.sum_add_distrib]
  have hY :
      (∑ k : Fin (4 * m),
        (franklinChadya (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩) +
          franklinChadya (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
            (col ⟨k.val, by rw [hnm]; omega⟩ + h))) =
      4 * m * (8 * m + 1) := by
    have hTerm : ∀ k : Fin (4 * m),
        franklinChadya (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩) +
          franklinChadya (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
            (col ⟨k.val, by rw [hnm]; omega⟩ + h) =
        if (k.val < 2 * m ↔ Even c.val) then 5 * (2 * m) + 1 else 3 * (2 * m) + 1 := by
      intro k
      have hy := franklinChadya_halfShift_pair hr
        ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩)
      dsimp only at hy
      have hModK : k.val % (2 ^ r / 2) = k.val := by rw [hDiv2]; exact Nat.mod_eq_of_lt k.isLt
      have hParK : (Even k.val ↔ Even (col ⟨k.val, by rw [hnm]; omega⟩).val) ↔ Even c.val := by
        rw [hPar ⟨k.val, by rw [hnm]; omega⟩]
        tauto
      refine hy.trans ?_
      rw [hModK, hDiv4]
      by_cases h1 : k.val < 2 * m <;> by_cases h2 : Even c.val <;>
        have h3 : (Even k.val ↔ Even (col ⟨k.val, by rw [hnm]; omega⟩).val) = Even c.val :=
          propext hParK <;>
        simp [h1, h2, h3]
    simp_rw [hTerm]
    rw [sum_fin_cast (show 4 * m = 2 * (2 * m) by ring)
      (fun k : Fin (4 * m) ↦
        if (k.val < 2 * m ↔ Even c.val) then 5 * (2 * m) + 1 else 3 * (2 * m) + 1)
      (fun k : Fin (2 * (2 * m)) ↦
        if (k.val < 2 * m ↔ Even c.val) then 5 * (2 * m) + 1 else 3 * (2 * m) + 1)
      (fun _ ↦ rfl), sum_fin_split, Finset.sum_add_distrib]
    have hHalf1 : ∀ k : Fin (2 * m),
        (if (k.val < 2 * m ↔ Even c.val) then 5 * (2 * m) + 1 else 3 * (2 * m) + 1) =
        if Even c.val then 5 * (2 * m) + 1 else 3 * (2 * m) + 1 := fun k ↦ by
      simp [k.isLt]
    have hHalf2 : ∀ k : Fin (2 * m),
        (if (2 * m + k.val < 2 * m ↔ Even c.val) then 5 * (2 * m) + 1 else 3 * (2 * m) + 1) =
        if Even c.val then 3 * (2 * m) + 1 else 5 * (2 * m) + 1 := fun k ↦ by
      have hnot : ¬ (2 * m + k.val < 2 * m) := by omega
      by_cases hc : Even c.val <;> simp [hnot, hc]
    simp_rw [hHalf1, hHalf2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    by_cases hc : Even c.val <;> simp only [hc, ↓reduceIte] <;> ring
  have hD :
      (∑ k : Fin (4 * m),
        (franklinFlippedChadaka (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩
            (col ⟨k.val, by rw [hnm]; omega⟩) +
          franklinFlippedChadaka (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
            (col ⟨k.val, by rw [hnm]; omega⟩ + h))) =
      if Even c.val then 4 * m * (8 * m) ^ 2 - (8 * m) ^ 2 else 4 * m * (8 * m) ^ 2 := by
    have hTerm : ∀ k : Fin (4 * m),
        franklinFlippedChadaka (2 ^ r) ⟨k.val, by rw [hnm]; omega⟩
            (col ⟨k.val, by rw [hnm]; omega⟩) +
          franklinFlippedChadaka (2 ^ r) (⟨k.val, by rw [hnm]; omega⟩ + h)
            (col ⟨k.val, by rw [hnm]; omega⟩ + h) =
        if Even k.val then
          if (col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) < 2 * m then
            (8 * m + 2 * ((col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m))) * (8 * m)
          else
            (4 * m + 2 * ((col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) - 2 * m)) * (8 * m)
        else
          if (col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) < 2 * m then
            (8 * m - 2 * ((col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) + 1)) * (8 * m)
          else
            (3 * (4 * m) - 2 * ((col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) - 2 * m + 1)) *
              (8 * m) := by
      intro k
      have hd := franklinFlippedChadaka_halfShift_pair hr
        ⟨k.val, by rw [hnm]; omega⟩ (col ⟨k.val, by rw [hnm]; omega⟩)
      dsimp only at hd
      refine hd.trans ?_
      rw [hDiv2, hDiv4]
      have hn8 : 2 ^ r = 8 * m := hnm
      by_cases hEvK : Even k.val <;> by_cases hLtV :
          (col ⟨k.val, by rw [hnm]; omega⟩).val % (4 * m) < 2 * m <;>
        simp [hEvK, hLtV, hn8]
    simp_rw [hTerm]
    let c8 : Fin (8 * m) := ⟨c.val, by rw [← hnm]; exact c.isLt⟩
    let col8 : Fin (4 * m) → Fin (8 * m) := fun k ↦
      ⟨(col ⟨k.val, by rw [hnm]; omega⟩).val,
        Nat.lt_of_lt_of_eq (col ⟨k.val, by rw [hnm]; omega⟩).isLt hnm⟩
    have hDir8 :
        (∀ k : Fin (4 * m), (col8 k).val % (4 * m) = (c8.val + k.val) % (4 * m)) ∨
        (∀ k : Fin (4 * m),
          (col8 k).val % (4 * m) = (4 * m + c8.val % (4 * m) - k.val) % (4 * m)) := by
      rcases hDir with hL | hR
      · left; intro k
        simpa [c8, col8, hDiv2] using hL ⟨k.val, by rw [hnm]; omega⟩ (by rw [hDiv2]; exact k.isLt)
      · right; intro k
        simpa [c8, col8, hDiv2] using hR ⟨k.val, by rw [hnm]; omega⟩ (by rw [hDiv2]; exact k.isLt)
    have hEq8 : ∀ k : Fin (4 * m), (col ⟨k.val, by rw [hnm]; omega⟩).val = (col8 k).val :=
      fun _ ↦ rfl
    simp_rw [hEq8]
    exact d_sum_eval hm c8 col8 hDir8
  have hY' :
      (∑ x : Fin (4 * m), franklinChadya (2 ^ r) ⟨x.val, by rw [hnm]; omega⟩
          (col ⟨x.val, by rw [hnm]; omega⟩)) +
        (∑ x : Fin (4 * m), franklinChadya (2 ^ r) (⟨x.val, by rw [hnm]; omega⟩ + h)
          (col ⟨x.val, by rw [hnm]; omega⟩ + h)) =
      4 * m * (8 * m + 1) := by
    rw [← Finset.sum_add_distrib]; exact hY
  have hD' :
      (∑ x : Fin (4 * m), franklinFlippedChadaka (2 ^ r) ⟨x.val, by rw [hnm]; omega⟩
          (col ⟨x.val, by rw [hnm]; omega⟩)) +
        (∑ x : Fin (4 * m), franklinFlippedChadaka (2 ^ r) (⟨x.val, by rw [hnm]; omega⟩ + h)
          (col ⟨x.val, by rw [hnm]; omega⟩ + h)) =
      if Even c.val then 4 * m * (8 * m) ^ 2 - (8 * m) ^ 2 else 4 * m * (8 * m) ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact hD
  rw [hY', hD', magicSum_def, two_pow_sq_div_two hnm, hDiv2]
  have hSq : (2 ^ r) ^ 2 = (8 * m) ^ 2 := by rw [hnm]
  rw [hSq]
  by_cases hc : Even c.val
  · simp only [hc, ↓reduceIte]
    have hle1 : (8 * m) ^ 2 ≤ 4 * m * (8 * m) ^ 2 := by nlinarith
    have hle2 : 32 * m ^ 2 ≤ 4 * m * ((8 * m) ^ 2 + 1) := by nlinarith
    zify [hle1, hle2]; ring
  · simp only [hc, ↓reduceIte]; ring

/-- Every left pandiagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2` when `Even c.val` and `magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2`
otherwise. -/
theorem franklinSquare_leftPandiagSum {r : ℕ} (hr : 3 ≤ r) (c : Fin (2 ^ r)) :
    leftPandiagSum (franklinSquare (2 ^ r)) c =
      if Even c.val then magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2
      else magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  rw [leftPandiagSum_def]
  refine pandiag_sum_common hr c (fun k ↦ c + k)
    (fun k ↦ (add_assoc c k ⟨2 ^ r / 2, by have := k.isLt; omega⟩).symm)
    (fun k ↦ by rw [even_fin_add_iff hn2]; tauto)
    (Or.inl fun k _ ↦ ?_)
  rw [Fin.val_add, show 2 ^ r / 2 = 4 * m by rw [hnm]; omega]
  have hd : 4 * m ∣ 2 ^ r := ⟨2, by rw [hnm]; ring⟩
  exact Nat.mod_mod_of_dvd _ hd

/-- Every right pandiagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2` when `Even c.val` and `magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2`
otherwise. -/
theorem franklinSquare_rightPandiagSum {r : ℕ} (hr : 3 ≤ r) (c : Fin (2 ^ r)) :
    rightPandiagSum (franklinSquare (2 ^ r)) c =
      if Even c.val then magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2
      else magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  have hn2 : 2 ∣ 2 ^ r := two_dvd_two_pow hr
  let h : Fin (2 ^ r) := ⟨2 ^ r / 2, by rw [hnm]; omega⟩
  have hneg : -h = h := neg_eq_of_add_eq_zero_left <| Fin.ext <| by
    rw [Fin.val_add, Fin.val_zero]
    dsimp [h]
    rw [show 2 ^ r / 2 + 2 ^ r / 2 = 2 ^ r by rw [hnm]; omega, Nat.mod_self]
  rw [rightPandiagSum_def]
  refine pandiag_sum_common hr c (fun k ↦ c - k)
    (fun k ↦ by
      change c - (k + h) = c - k + h
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (c - k), hneg])
    (fun k ↦ by rw [even_fin_sub_iff hn2]; tauto)
    (Or.inr fun k hkLt ↦ ?_)
  have hk4 : k.val < 4 * m := by rw [show 2 ^ r / 2 = 4 * m by rw [hnm]; omega] at hkLt; exact hkLt
  have hc : c.val < 8 * m := by rw [← hnm]; exact c.isLt
  have hd : 4 * m ∣ 2 ^ r := ⟨2, by rw [hnm]; ring⟩
  rw [Fin.sub_def]
  dsimp only
  have hDiv2 : 2 ^ r / 2 = 4 * m := by rw [hnm]; omega
  rw [hDiv2, Nat.mod_mod_of_dvd _ hd]
  have hn8 : 2 ^ r = 8 * m := hnm
  rcases Nat.lt_or_ge c.val (4 * m) with hc1 | hc1
  · rw [Nat.mod_eq_of_lt hc1]
    have hsum : 2 ^ r - k.val + c.val = (4 * m + c.val - k.val) + 1 * (4 * m) := by omega
    rw [hsum, Nat.add_mul_mod_self_right]
  · rw [mod_of_ge_lt_two_mul hc1 (by omega)]
    have hsum : 2 ^ r - k.val + c.val = (4 * m + (c.val - 4 * m) - k.val) + 2 * (4 * m) := by
      omega
    rw [hsum, Nat.add_mul_mod_self_right]

/-- The main diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2`. -/
theorem franklinSquare_mainDiagSum {r : ℕ} (hr : 3 ≤ r) :
    mainDiagSum (franklinSquare (2 ^ r)) = magicSum (2 ^ r) - (2 ^ r) ^ 2 / 2 := by
  rw [← leftPandiagSum_zero, franklinSquare_leftPandiagSum hr 0]
  simp

/-- The anti-diagonal sum of `franklinSquare (2 ^ r)` (`r ≥ 3`) equals
`magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2`. -/
theorem franklinSquare_antiDiagSum {r : ℕ} (hr : 3 ≤ r) :
    antiDiagSum (franklinSquare (2 ^ r)) = magicSum (2 ^ r) + (2 ^ r) ^ 2 / 2 := by
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  let last : Fin (2 ^ r) := ⟨2 ^ r - 1, Nat.sub_lt (pow_pos (by decide) r) Nat.one_pos⟩
  rw [← rightPandiagSum_last, franklinSquare_rightPandiagSum hr last]
  have hOdd : ¬ Even last.val := by
    dsimp [last]; rw [hnm, Nat.even_iff]; omega
  simp [hOdd]

/-- `franklinSquare (2 ^ r)` (`r ≥ 3`) is not a traditional magic square because its main diagonal
sum differs from `magicSum (2 ^ r)`. -/
theorem franklinSquare_not_isMagicSquare {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsMagicSquare (franklinSquare (2 ^ r)) := by
  rintro ⟨M, hRow, _, hMain, _⟩
  rcases two_pow_eq_eight_mul hr with ⟨m, hm, hnm⟩
  let z : Fin (2 ^ r) := ⟨0, pow_pos (by decide) r⟩
  have hR := hRow z
  rw [franklinSquare_rowSum hr z] at hR
  rw [franklinSquare_mainDiagSum hr] at hMain
  have hPos : 0 < (2 ^ r) ^ 2 / 2 := by rw [two_pow_sq_div_two hnm]; nlinarith
  have hLe : (2 ^ r) ^ 2 / 2 ≤ magicSum (2 ^ r) := by
    rw [magicSum_def, two_pow_sq_div_two hnm, hnm]
    have hdiv : 8 * m / 2 = 4 * m := by omega
    rw [hdiv]; nlinarith
  omega

/-- `franklinSquareAlgo1 (2 ^ r)` (`r ≥ 3`) is not a traditional magic square. -/
theorem franklinSquareAlgo1_not_isMagicSquare {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsMagicSquare (franklinSquareAlgo1 (2 ^ r)) := by
  rw [franklinSquareAlgo1_eq_franklinSquare hr]
  exact franklinSquare_not_isMagicSquare hr

end Pandiagonals

end Papers.arxiv_2108_08915
