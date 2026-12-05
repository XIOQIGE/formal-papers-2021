module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Papers.arxiv_2107_06437.Algorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Pandiagonal Latin Squares: Existence Criterion and Maximum Inner Distance

Complete formalization of Section 3 of Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di,
James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun, *Distance in Latin Squares*
(`arXiv:2107.06437`, `main.tex`, `lines 399–438`): forward and
back diagonals as Latin transversals, Hedayat's Knut–Vik pandiagonal existence criterion
(`n ≡ 1, 5 (mod 6)`, equivalently `2 ∤ n` and `3 ∤ n`) proved unconditionally in Lean with
standard axioms, the non-existence of pandiagonal Latin squares of odd order `n ≥ 3` attaining
inner distance `(n - 1) / 2`, the generalized-algorithm pandiagonal construction achieving inner
distance `(n - 3) / 2` so that `MiD(P_n) = (n - 3) / 2` for `n ≥ 5` with `n ≡ 1, 5 (mod 6)`, and
the concrete `11 × 11` pandiagonal witness attaining `MiD(P_{11}) = 4`.

## Main declarations

* `IsPandiagonal.isTransversal_fwdDiag`, `IsPandiagonal.isTransversal_backDiag`,
  `isPandiagonal_iff_isTransversal`, `IsPandiagonal.hasTransversal`: forward and back diagonals of
  a pandiagonal Latin square as bundled `LatinSquare.IsTransversal`s.
* `isPandiagonal_genAlgoSquare`: pandiagonality criterion for linear generalized-algorithm squares
  `genAlgoSquare n r c n n` when `r + c` and `r - c` are coprime to `n`.
* `not_dvd_two_of_isPandiagonal`, `not_dvd_three_of_isPandiagonal`,
  `exists_isPandiagonal_of_not_dvd`, `exists_isPandiagonal_iff_not_dvd`,
  `exists_isPandiagonal_iff_mod_six`: Hedayat's Knut–Vik existence theorem for pandiagonal Latin
  squares of positive order `n`.
* `not_isPandiagonal_of_equal_abs_increments`,
  `not_isPandiagonal_of_half_sub_one_le_innerDist`, `innerDist_le_of_isPandiagonal`: diagonal
  collapse for equal-magnitude linear increments, impossibility of inner distance `(n - 1) / 2` on
  pandiagonal squares of odd order `n ≥ 3`, and sharp `(n - 3) / 2` upper bound.
* `coprime_half_sub_one_of_mod_six`, `coprime_neg_half_sub_three_of_mod_six`, `pandiagSquare`,
  `isPandiagonal_pandiagSquare`, `pandiagSquare_fwdDiag_diff`, `pandiagSquare_backDiag_diff`,
  `innerDist_pandiagSquare`, `pandiagMaxInnerDist_eq`, `pandiagMaxInnerDist_one`,
  `pandiagMaxInnerDist_eq_zero_of_not_mod_six`: general pandiagonal construction
  (`r = (n - 1) / 2`, `c = -(n - 3) / 2`, `α = β = n`) and exact formula
  `pandiagMaxInnerDist n = (n - 3) / 2` for `5 ≤ n` and `n % 6 = 1 ∨ n % 6 = 5`.
* `fig7Square`, `fig7Square_row_zero_and_col_zero`, `fig7Square_eq_transpose_pandiagSquare`,
  `isPandiagonal_fig7Square`, `fig7Square_innerDist_eq_four`, `pandiagMaxInnerDist_eleven`:
  concrete `11 × 11` pandiagonal Latin square witness with inner distance `4`.

## Source correspondence

`main.tex`, Section 3 (`lines 399–438`):
* `lines 400–403` (forward and back diagonals as transversals):
  `IsPandiagonal.isTransversal_fwdDiag`, `IsPandiagonal.isTransversal_backDiag`,
  `isPandiagonal_iff_isTransversal`, `IsPandiagonal.hasTransversal`.
* `line 405` (Knut–Vik / Hedayat existence criterion `n ≡ 1, 5 (mod 6)` iff `2 ∤ n ∧ 3 ∤ n`):
  `not_dvd_two_of_isPandiagonal`, `not_dvd_three_of_isPandiagonal`,
  `exists_isPandiagonal_of_not_dvd`, `exists_isPandiagonal_iff_not_dvd`,
  `exists_isPandiagonal_iff_mod_six`.
* Theorem 3.1 (`lines 407–415`): `not_isPandiagonal_of_equal_abs_increments`,
  `not_isPandiagonal_of_half_sub_one_le_innerDist`, `innerDist_le_of_isPandiagonal`,
  `pandiagSquare`, `isPandiagonal_pandiagSquare`, `pandiagSquare_fwdDiag_diff`,
  `pandiagSquare_backDiag_diff`, `innerDist_pandiagSquare`, `pandiagMaxInnerDist_eq`.
* Figure 7 (`\label{fig:P_11}`, `lines 417–437`): `fig7Square`,
  `fig7Square_row_zero_and_col_zero`, `fig7Square_eq_transpose_pandiagSquare`,
  `isPandiagonal_fig7Square`, `fig7Square_innerDist_eq_four`, `pandiagMaxInnerDist_eleven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### Forward and Back Diagonals as Transversals -/

section Transversals

/-- Every forward diagonal `i ↦ i - d` of a pandiagonal Latin square of nonzero order `n` is a
transversal. -/
theorem IsPandiagonal.isTransversal_fwdDiag {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) (d : Fin n) : L.IsTransversal (fun i ↦ i - d) :=
  isTransversal_iff.mpr ⟨(Equiv.subRight d).bijective, (isPandiagonal_iff.mp hL).1 d⟩

/-- Every back diagonal `i ↦ d - i` of a pandiagonal Latin square of nonzero order `n` is a
transversal. -/
theorem IsPandiagonal.isTransversal_backDiag {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) (d : Fin n) : L.IsTransversal (fun i ↦ d - i) :=
  isTransversal_iff.mpr ⟨(Equiv.subLeft d).bijective, (isPandiagonal_iff.mp hL).2 d⟩

/-- A Latin square of nonzero order `n` is pandiagonal if and only if every forward diagonal
`i ↦ i - d` and every back diagonal `i ↦ d - i` is a transversal. -/
theorem isPandiagonal_iff_isTransversal {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} :
    IsPandiagonal L ↔
      (∀ d : Fin n, L.IsTransversal (fun i ↦ i - d)) ∧
        ∀ d : Fin n, L.IsTransversal (fun i ↦ d - i) :=
  ⟨fun hL ↦ ⟨IsPandiagonal.isTransversal_fwdDiag hL, IsPandiagonal.isTransversal_backDiag hL⟩,
    fun ⟨hf, hb⟩ ↦
    isPandiagonal_iff.mpr ⟨fun d ↦ (isTransversal_iff.mp (hf d)).2,
      fun d ↦ (isTransversal_iff.mp (hb d)).2⟩⟩

/-- Every pandiagonal Latin square of nonzero order `n` admits a transversal. -/
theorem IsPandiagonal.hasTransversal {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) : L.HasTransversal :=
  hasTransversal_iff.mpr ⟨fun i ↦ i - 0, IsPandiagonal.isTransversal_fwdDiag hL 0⟩

end Transversals

/-! ### Linear Generalized-Algorithm Criterion and Knut–Vik Existence Theorem -/

section Existence

private lemma finToZMod_genAlgoSquare_offset_self {n : ℕ} [NeZero n] {r c : ℤ}
    (hα : Nat.Coprime (n : ℤ).natAbs r.natAbs) (hβ : Nat.Coprime (n : ℤ).natAbs c.natAbs)
    (i j : Fin n) :
    finToZMod n (genAlgoSquare n r c n n hα hβ i j) =
      (r : ZMod n) * finToZMod n i + (c : ZMod n) * finToZMod n j := by
  rw [genAlgoSquare_apply, genAlgoEntry_apply, finToZMod_zmodToFin, finToZMod_apply,
    finToZMod_apply]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero]
  ring

/-- A linear generalized-algorithm Latin square `genAlgoSquare n r c n n` (with offsets `α = β = n`
vanishing modulo `n`) is pandiagonal whenever `r + c` and `r - c` are coprime to `n`. -/
theorem isPandiagonal_genAlgoSquare {n : ℕ} [NeZero n] {r c : ℤ}
    (hα : Nat.Coprime (n : ℤ).natAbs r.natAbs) (hβ : Nat.Coprime (n : ℤ).natAbs c.natAbs)
    (hsum : Nat.Coprime (r + c).natAbs n) (hdiff : Nat.Coprime (r - c).natAbs n) :
    IsPandiagonal (genAlgoSquare n r c n n hα hβ) := by
  rw [isPandiagonal_iff]
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · have hfn : (fun i : Fin n ↦ genAlgoSquare n r c n n hα hβ i (i - d)) =
        fun i : Fin n ↦
          zmodToFin n (((-c * (d.val : ℤ)) + (r + c) * (i.val : ℤ) : ℤ) : ZMod n) := by
      funext i
      apply (finToZMod n).injective
      rw [finToZMod_genAlgoSquare_offset_self, finToZMod_zmodToFin, map_sub, finToZMod_apply,
        finToZMod_apply]
      push_cast
      ring
    rw [hfn]
    exact coprime_increment_bijective (-c * (d.val : ℤ)) (r + c) hsum
  · have hfn : (fun i : Fin n ↦ genAlgoSquare n r c n n hα hβ i (d - i)) =
        fun i : Fin n ↦
          zmodToFin n (((c * (d.val : ℤ)) + (r - c) * (i.val : ℤ) : ℤ) : ZMod n) := by
      funext i
      apply (finToZMod n).injective
      rw [finToZMod_genAlgoSquare_offset_self, finToZMod_zmodToFin, map_sub, finToZMod_apply,
        finToZMod_apply]
      push_cast
      ring
    rw [hfn]
    exact coprime_increment_bijective (c * (d.val : ℤ)) (r - c) hdiff

private lemma zero_contour_zmod_bijective {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) :
    ∃ τ : ZMod n → ZMod n,
      Function.Bijective τ ∧
        Function.Bijective (fun x : ZMod n ↦ x - τ x) ∧
        Function.Bijective (fun x : ZMod n ↦ x + τ x) := by
  let σ : Fin n → Fin n := fun i ↦ L.ldiv i 0
  have hσ_eq : ∀ i : Fin n, L i (σ i) = 0 := fun i ↦ L.apply_ldiv i 0
  have hσ_bij : Function.Bijective σ := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ h
    apply L.col_injective (σ i₂)
    dsimp only
    rw [hσ_eq i₂, ← h, hσ_eq i₁]
  have hf_bij : Function.Bijective (fun i : Fin n ↦ i - σ i) := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ h
    dsimp only at h
    let d : Fin n := i₂ - σ i₂
    have hd₁ : σ i₁ = i₁ - d := by dsimp [d]; rw [← h, sub_sub_cancel]
    have hd₂ : σ i₂ = i₂ - d := by dsimp [d]; rw [sub_sub_cancel]
    apply (isPandiagonal_iff_injective.mp hL).1 d
    dsimp only
    rw [← hd₁, ← hd₂, hσ_eq i₁, hσ_eq i₂]
  have hg_bij : Function.Bijective (fun i : Fin n ↦ i + σ i) := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ h
    dsimp only at h
    let d : Fin n := i₂ + σ i₂
    have hd₁ : σ i₁ = d - i₁ := by dsimp [d]; rw [← h, add_sub_cancel_left]
    have hd₂ : σ i₂ = d - i₂ := by dsimp [d]; rw [add_sub_cancel_left]
    apply (isPandiagonal_iff_injective.mp hL).2 d
    dsimp only
    rw [← hd₁, ← hd₂, hσ_eq i₁, hσ_eq i₂]
  refine ⟨fun x ↦ finToZMod n (σ (zmodToFin n x)),
    (finToZMod n).bijective.comp (hσ_bij.comp (zmodToFin n).bijective), ?_, ?_⟩
  · have hcomp : (fun x : ZMod n ↦ x - finToZMod n (σ (zmodToFin n x))) =
        (finToZMod n) ∘ (fun i : Fin n ↦ i - σ i) ∘ (zmodToFin n) := by
      funext x
      simp only [Function.comp_apply, map_sub, finToZMod_zmodToFin]
    rw [hcomp]
    exact (finToZMod n).bijective.comp (hf_bij.comp (zmodToFin n).bijective)
  · have hcomp : (fun x : ZMod n ↦ x + finToZMod n (σ (zmodToFin n x))) =
        (finToZMod n) ∘ (fun i : Fin n ↦ i + σ i) ∘ (zmodToFin n) := by
      funext x
      simp only [Function.comp_apply, map_add, finToZMod_zmodToFin]
    rw [hcomp]
    exact (finToZMod n).bijective.comp (hg_bij.comp (zmodToFin n).bijective)

private lemma six_mul_sum_range_sq (d : ℕ) :
    6 * ∑ m ∈ Finset.range d, m ^ 2 = d * (d - 1) * (2 * d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | t
    · simp
    · rw [Finset.sum_range_succ, mul_add, ih]
      change (t + 1) * t * (2 * t + 1) + 6 * (t + 1) ^ 2 = (t + 2) * (t + 1) * (2 * t + 3)
      ring

/-- Parity obstruction for pandiagonal Latin squares: if a pandiagonal Latin square of positive
order `n` exists, then `2` does not divide `n`. -/
theorem not_dvd_two_of_isPandiagonal {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) : ¬ 2 ∣ n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨τ, hτ, _, hτ_add⟩ := zero_contour_zmod_bijective hL
  have hsum0 : ∑ a : ZMod n, a = 0 :=
    sum_univ_eq_zero_of_isLatinTransversal_add (isLatinTransversal_iff.mpr ⟨hτ, hτ_add⟩)
  rintro ⟨m, rfl⟩
  have hm : 0 < m := by omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact sum_univ_zmod_even_ne_zero k hsum0

/-- Mod-`3` obstruction for pandiagonal Latin squares: if a pandiagonal Latin square of positive
order `n` exists, then `3` does not divide `n`. -/
theorem not_dvd_three_of_isPandiagonal {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) : ¬ 3 ∣ n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨τ, hτ, hτ_sub, hτ_add⟩ := zero_contour_zmod_bijective hL
  let S : ZMod n := ∑ x : ZMod n, x ^ 2
  have hS_τ : ∑ x : ZMod n, (τ x) ^ 2 = S :=
    Fintype.sum_bijective τ hτ (fun x ↦ (τ x) ^ 2) (fun y ↦ y ^ 2) (fun _ ↦ rfl)
  have hS_sub : ∑ x : ZMod n, (x - τ x) ^ 2 = S :=
    Fintype.sum_bijective _ hτ_sub (fun x ↦ (x - τ x) ^ 2) (fun y ↦ y ^ 2) (fun _ ↦ rfl)
  have hS_add : ∑ x : ZMod n, (x + τ x) ^ 2 = S :=
    Fintype.sum_bijective _ hτ_add (fun x ↦ (x + τ x) ^ 2) (fun y ↦ y ^ 2) (fun _ ↦ rfl)
  have hdouble : S + S = (S + S) + (S + S) := by
    calc S + S = (∑ x : ZMod n, (x - τ x) ^ 2) + ∑ x : ZMod n, (x + τ x) ^ 2 := by
          rw [hS_sub, hS_add]
      _ = ∑ x : ZMod n, ((x - τ x) ^ 2 + (x + τ x) ^ 2) := Finset.sum_add_distrib.symm
      _ = ∑ x : ZMod n, ((x ^ 2 + x ^ 2) + ((τ x) ^ 2 + (τ x) ^ 2)) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (S + S) + (S + S) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hS_τ]
  have h2S : S + S = 0 := add_left_cancel (by rw [← hdouble, add_zero])
  have hS_nat : S = ((∑ m ∈ Finset.range n, m ^ 2 : ℕ) : ZMod n) := by
    have hfin : ∑ i : Fin n, (finToZMod n i) ^ 2 = S :=
      Fintype.sum_bijective (finToZMod n) (finToZMod n).bijective
        (fun i ↦ (finToZMod n i) ^ 2) (fun x ↦ x ^ 2) (fun _ ↦ rfl)
    rw [← hfin, ← Fin.sum_univ_eq_sum_range (fun m ↦ m ^ 2), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finToZMod_apply, Nat.cast_pow]
  have hdvd2 : n ∣ 2 * ∑ m ∈ Finset.range n, m ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add, ← hS_nat]
    exact h2S
  have hdvd6 : n * 3 ∣ n * ((n - 1) * (2 * n - 1)) := by
    have hmul := Nat.mul_dvd_mul_left 3 hdvd2
    rwa [mul_comm 3 n, ← mul_assoc, show 3 * 2 = 6 from rfl, six_mul_sum_range_sq,
      mul_assoc n] at hmul
  have hdvd3 : 3 ∣ (n - 1) * (2 * n - 1) := (Nat.mul_dvd_mul_iff_left hn).mp hdvd6
  rintro ⟨m, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  have h2 : 2 * (3 * (k + 1)) - 1 = 6 * k + 5 := by omega
  rw [h1, h2, show (3 * k + 2) * (6 * k + 5) = 3 * (6 * k * k + 9 * k + 3) + 1 by ring] at hdvd3
  omega

/-- Construction of a pandiagonal Latin square `(i, j) ↦ 2 * i + j (mod n)` whenever neither `2`
nor `3` divides `n`. -/
theorem exists_isPandiagonal_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ L : LatinSquare (Fin n), IsPandiagonal L := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hcop2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
  have hcop3 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  have hα : Nat.Coprime (n : ℤ).natAbs (2 : ℤ).natAbs := by
    simpa [Int.natAbs_natCast] using hcop2.symm
  have hβ : Nat.Coprime (n : ℤ).natAbs (1 : ℤ).natAbs := by simp
  exact ⟨genAlgoSquare n 2 1 n n hα hβ,
    isPandiagonal_genAlgoSquare hα hβ (by simpa using hcop3) (by simp)⟩

/-- Hedayat's Knut–Vik existence criterion (divisibility form): for positive order `n`, a
pandiagonal Latin square of order `n` exists if and only if neither `2` nor `3` divides `n`. -/
theorem exists_isPandiagonal_iff_not_dvd {n : ℕ} (hn : 0 < n) :
    (∃ L : LatinSquare (Fin n), IsPandiagonal L) ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n :=
  ⟨fun ⟨_, hL⟩ ↦ ⟨not_dvd_two_of_isPandiagonal hn hL, not_dvd_three_of_isPandiagonal hn hL⟩,
    fun ⟨h2, h3⟩ ↦ exists_isPandiagonal_of_not_dvd h2 h3⟩

/-- Hedayat's Knut–Vik existence criterion (mod-`6` form): for positive order `n`, a pandiagonal
Latin square of order `n` exists if and only if `n ≡ 1 (mod 6)` or `n ≡ 5 (mod 6)`. -/
theorem exists_isPandiagonal_iff_mod_six {n : ℕ} (hn : 0 < n) :
    (∃ L : LatinSquare (Fin n), IsPandiagonal L) ↔ n % 6 = 1 ∨ n % 6 = 5 := by
  rw [exists_isPandiagonal_iff_not_dvd hn]
  omega

end Existence

/-! ### Sharp Upper Bound on Pandiagonal Inner Distance -/

section UpperBound

/-- A Latin square of order `n ≥ 2` whose entries have constant linear increments `r, c : Fin n`
satisfying `r = c` or `r = -c` cannot be pandiagonal, since either its main back diagonal or its
main forward diagonal collapses to a constant symbol. -/
theorem not_isPandiagonal_of_equal_abs_increments {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {L : LatinSquare (Fin n)} {r c : Fin n} (hrc : r = c ∨ r = -c)
    (hlin : ∀ i j : Fin n, L i j = L 0 0 + i.val • r + j.val • c) :
    ¬ IsPandiagonal L := by
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  intro hP
  rcases hrc with rfl | rfl
  · apply h01
    apply (isPandiagonal_iff_injective.mp hP).2 1
    dsimp only
    rw [sub_zero, sub_self, hlin 0 1, hlin 1 0, h1val]
    simp
  · apply h01
    apply (isPandiagonal_iff_injective.mp hP).1 0
    dsimp only
    rw [sub_zero, sub_zero, hlin 0 0, hlin 1 1, h1val]
    simp [add_assoc]

/-- No pandiagonal Latin square of odd order `n ≥ 3` can have inner distance at least
`(n - 1) / 2`. -/
theorem not_isPandiagonal_of_half_sub_one_le_innerDist {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {L : LatinSquare (Fin n)} (hd : (n - 1) / 2 ≤ innerDist L) : ¬ IsPandiagonal L := by
  have : NeZero n := ⟨by omega⟩
  intro hP
  let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
  have h1lt : 1 < n := by omega
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt h1lt] at hv
  have hstep : ∀ p q : Fin n × Fin n, GridAdj p q →
      L q.1 q.2 = L p.1 p.2 + μ ∨ L q.1 q.2 = L p.1 p.2 - μ := by
    intro p q hpq
    have hge := hd.trans (innerDist_le_of_gridAdj L hpq)
    have hle := adjDist_le_half (L p.1 p.2) (L q.1 q.2)
    have heq : adjDist (L p.1 p.2) (L q.1 q.2) = (n - 1) / 2 := by
      obtain ⟨k, rfl⟩ := hodd; omega
    exact (adjDist_eq_half_sub_one_iff (L p.1 p.2) (L q.1 q.2)).mp heq
  have hadj_00_01 : GridAdj ((0 : Fin n), (0 : Fin n)) (0, 1) :=
    gridAdj_zero_zero_zero_one (by omega)
  have hadj_00_10 : GridAdj ((0 : Fin n), (0 : Fin n)) (1, 0) :=
    (gridAdj_swap (0, 0) (0, 1)).mpr hadj_00_01
  have hadj_01_11 : GridAdj ((0 : Fin n), (1 : Fin n)) (1, 1) :=
    Or.inr ⟨rfl, Or.inl (by simp [Nat.mod_eq_of_lt h1lt])⟩
  have hadj_10_11 : GridAdj ((1 : Fin n), (0 : Fin n)) (1, 1) :=
    Or.inl ⟨rfl, Or.inl (by simp [Nat.mod_eq_of_lt h1lt])⟩
  let c : Fin n := L 0 1 - L 0 0
  have hc : c = μ ∨ c = -μ := by
    rcases hstep (0, 0) (0, 1) hadj_00_01 with h | h <;> dsimp only at h
    · exact Or.inl (by dsimp [c]; rw [h, add_sub_cancel_left])
    · exact Or.inr (by dsimp [c]; rw [h, sub_right_comm, sub_self, zero_sub])
  have hstep_c : ∀ p q : Fin n × Fin n, GridAdj p q →
      L q.1 q.2 = L p.1 p.2 + c ∨ L q.1 q.2 = L p.1 p.2 - c := by
    intro p q hpq
    rcases hc with hμ | hμ
    · rw [hμ]; exact hstep p q hpq
    · rw [hμ, sub_neg_eq_add, ← sub_eq_add_neg]; exact (hstep p q hpq).symm
  have h01_eq : L 0 1 = L 0 0 + c := by dsimp [c]; rw [add_sub_cancel]
  have hback01 : L 0 1 ≠ L 1 0 := fun heq ↦ h01 <|
    (isPandiagonal_iff_injective.mp hP).2 1 (by dsimp only; rwa [sub_zero, sub_self])
  have hfwd01 : L 0 0 ≠ L 1 1 := fun heq ↦ h01 <|
    (isPandiagonal_iff_injective.mp hP).1 0 (by dsimp only; rwa [sub_zero, sub_zero])
  have h10_eq : L 1 0 = L 0 0 - c := by
    rcases hstep_c (0, 0) (1, 0) hadj_00_10 with h | h
    · exact (hback01 (h01_eq.trans h.symm)).elim
    · exact h
  have h11_top : L 1 1 = L 0 0 + c + c := by
    rcases hstep_c (0, 1) (1, 1) hadj_01_11 with h | h
    · rw [h, h01_eq]
    · rw [h01_eq, add_sub_cancel_right] at h; exact (hfwd01 h.symm).elim
  have h11_left : L 1 1 = L 0 0 - c - c := by
    rcases hstep_c (1, 0) (1, 1) hadj_10_11 with h | h
    · rw [h10_eq, sub_add_cancel] at h; exact (hfwd01 h.symm).elim
    · rw [h, h10_eq]
  have hz_eq := congrArg (finToZMod n) (h11_top.symm.trans h11_left)
  simp only [map_add, map_sub] at hz_eq
  have h2μ : finToZMod n μ + finToZMod n μ = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [finToZMod_apply μ]
    have hodd_eq : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hodd; omega
    have hcast : ((2 * ((n - 1) / 2) + 1 : ℕ) : ZMod n) = 0 := by
      rw [hodd_eq, ZMod.natCast_self]
    push_cast at hcast
    dsimp [μ]
    rw [← hcast]
    ring
  have h2zmod : ((2 : ℕ) : ZMod n) = 0 := by
    rcases hc with hc_eq | hc_eq
    · rw [hc_eq] at hz_eq
      push_cast
      calc (2 : ZMod n) = (finToZMod n (L 0 0) - finToZMod n μ - finToZMod n μ) -
              (finToZMod n (L 0 0) + finToZMod n μ + finToZMod n μ) +
              2 * (finToZMod n μ + finToZMod n μ + 1) := by ring
        _ = 0 := by rw [← hz_eq, h2μ]; ring
    · rw [hc_eq, map_neg] at hz_eq
      push_cast
      calc (2 : ZMod n) = (finToZMod n (L 0 0) + -finToZMod n μ + -finToZMod n μ) -
              (finToZMod n (L 0 0) - -finToZMod n μ - -finToZMod n μ) +
              2 * (finToZMod n μ + finToZMod n μ + 1) := by ring
        _ = 0 := by rw [hz_eq, h2μ]; ring
  have hdvd2 : n ∣ 2 := by
    rwa [← ZMod.natCast_eq_zero_iff]
  have hle2 : n ≤ 2 := Nat.le_of_dvd two_pos hdvd2
  omega

/-- Every pandiagonal Latin square of order `n ≥ 3` has inner distance at most `(n - 3) / 2`. -/
theorem innerDist_le_of_isPandiagonal {n : ℕ} (hn : 3 ≤ n) {L : LatinSquare (Fin n)}
    (hL : IsPandiagonal L) : innerDist L ≤ (n - 3) / 2 := by
  have hnot2 : ¬ 2 ∣ n := not_dvd_two_of_isPandiagonal (by omega) hL
  have hodd : Odd n := Nat.not_even_iff_odd.mp (fun hev ↦ hnot2 (even_iff_two_dvd.mp hev))
  have hlt : ¬ (n - 1) / 2 ≤ innerDist L := fun hge ↦
    not_isPandiagonal_of_half_sub_one_le_innerDist hn hodd hge hL
  have hle : innerDist L ≤ n / 2 := innerDist_le_half L
  obtain ⟨k, rfl⟩ := hodd
  omega

end UpperBound

/-! ### Generalized-Algorithm Pandiagonal Construction and Exact `MiD(P_n)` -/

section Construction

/-- When `n ≡ 1 (mod 6)` or `n ≡ 5 (mod 6)`, `n` and `(n - 1) / 2` are coprime. -/
lemma coprime_half_sub_one_of_mod_six {n : ℕ} (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    Nat.Coprime (n : ℤ).natAbs (((n - 1) / 2 : ℕ) : ℤ).natAbs := by
  rw [Int.natAbs_natCast, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one]
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  simpa using gcd_mul_sub_div_two (a := 1) hodd

/-- When `5 ≤ n` and `n ≡ 1 (mod 6)` or `n ≡ 5 (mod 6)`, `n` and `|-(n - 3) / 2|` are coprime. -/
lemma coprime_neg_half_sub_three_of_mod_six {n : ℕ} (hn : 5 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    Nat.Coprime (n : ℤ).natAbs (-(((n - 3) / 2 : ℕ) : ℤ)).natAbs := by
  rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd n ((n - 3) / 2)
  have hdn : g ∣ n := Nat.gcd_dvd_left n ((n - 3) / 2)
  have hdh : g ∣ (n - 3) / 2 := Nat.gcd_dvd_right n ((n - 3) / 2)
  have heq : 2 * ((n - 3) / 2) + 3 = n := by omega
  have hd3 : g ∣ 3 := by
    have h2 : g ∣ 2 * ((n - 3) / 2) := hdh.mul_left 2
    exact (Nat.dvd_add_right h2).mp (heq.symm ▸ hdn)
  have hle3 : g ≤ 3 := Nat.le_of_dvd (by omega) hd3
  obtain ⟨u, hu⟩ := hd3
  obtain ⟨v, hv⟩ := hdn
  change g = 1
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3) with h | h | h | h <;> rw [h] at hu hv ⊢ <;>
    omega

/-- Canonical pandiagonal Latin square of order `n` (for `5 ≤ n` and `n % 6 = 1 ∨ n % 6 = 5`),
constructed via the generalized algorithm with `r = (n - 1) / 2`, `c = -(n - 3) / 2`, and
`α = β = n`. -/
def pandiagSquare (n : ℕ) (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5) : LatinSquare (Fin n) :=
  have : NeZero n := ⟨by omega⟩
  genAlgoSquare n ((n - 1) / 2 : ℕ) (-(((n - 3) / 2 : ℕ) : ℤ)) n n
    (coprime_half_sub_one_of_mod_six hmod) (coprime_neg_half_sub_three_of_mod_six hn hmod)

/-- Definitional unfolding of `LatinSquare.pandiagSquare`. -/
lemma pandiagSquare_def (n : ℕ) (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    pandiagSquare n hn hmod =
      @genAlgoSquare n ⟨by omega⟩ ((n - 1) / 2 : ℕ) (-(((n - 3) / 2 : ℕ) : ℤ)) n n
        (coprime_half_sub_one_of_mod_six hmod)
        (coprime_neg_half_sub_three_of_mod_six hn hmod) := rfl

/-- Evaluating `pandiagSquare n hn hmod` at `(i, j)`. -/
@[simp, grind =] lemma pandiagSquare_apply (n : ℕ) (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (i j : Fin n) :
    pandiagSquare n hn hmod i j =
      @genAlgoEntry n ⟨by omega⟩ ((n - 1) / 2 : ℕ) (-(((n - 3) / 2 : ℕ) : ℤ)) n n i j := rfl

/-- Along any forward diagonal `j = i - d` of `pandiagSquare n hn hmod`, stepping `i` by `1`
increments the entry by `1` modulo `n`. -/
theorem pandiagSquare_fwdDiag_diff {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) (d i : Fin n) :
    finToZMod n (pandiagSquare n hn hmod (i + 1) (i + 1 - d)) -
      finToZMod n (pandiagSquare n hn hmod i (i - d)) = 1 := by
  have hinst : (⟨by omega⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
  rw [pandiagSquare_def, hinst, finToZMod_genAlgoSquare_offset_self,
    finToZMod_genAlgoSquare_offset_self, map_sub, map_sub, map_add, finToZMod_one]
  have hrc : (((n - 1) / 2 : ℕ) : ℤ) + (-(((n - 3) / 2 : ℕ) : ℤ)) = 1 := by omega
  trans (((((n - 1) / 2 : ℕ) : ℤ) + (-(((n - 3) / 2 : ℕ) : ℤ)) : ℤ) : ZMod n)
  · push_cast; ring
  · rw [hrc]; simp

/-- Along any back diagonal `j = d - i` of `pandiagSquare n hn hmod`, stepping `i` by `1`
changes the entry by `-2` modulo `n`. -/
theorem pandiagSquare_backDiag_diff {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) (d i : Fin n) :
    finToZMod n (pandiagSquare n hn hmod (i + 1) (d - (i + 1))) -
      finToZMod n (pandiagSquare n hn hmod i (d - i)) = -2 := by
  have hinst : (⟨by omega⟩ : NeZero n) = ‹NeZero n› := Subsingleton.elim _ _
  rw [pandiagSquare_def, hinst, finToZMod_genAlgoSquare_offset_self,
    finToZMod_genAlgoSquare_offset_self, map_sub, map_sub, map_add, finToZMod_one]
  have hrc : (((n - 1) / 2 : ℕ) : ℤ) - (-(((n - 3) / 2 : ℕ) : ℤ)) = (n : ℤ) - 2 := by omega
  trans (((((n - 1) / 2 : ℕ) : ℤ) - (-(((n - 3) / 2 : ℕ) : ℤ)) : ℤ) : ZMod n)
  · push_cast; ring
  · rw [hrc]; push_cast; simp

/-- `pandiagSquare n hn hmod` is pandiagonal. -/
theorem isPandiagonal_pandiagSquare (n : ℕ) (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    IsPandiagonal (pandiagSquare n hn hmod) := by
  have : NeZero n := ⟨by omega⟩
  rw [pandiagSquare_def]
  refine isPandiagonal_genAlgoSquare _ _ ?_ ?_
  · have hsum : (((n - 1) / 2 : ℕ) : ℤ) + (-(((n - 3) / 2 : ℕ) : ℤ)) = 1 := by omega
    rw [hsum]
    simp
  · have hdiff : (((n - 1) / 2 : ℕ) : ℤ) - (-(((n - 3) / 2 : ℕ) : ℤ)) = ((n - 2 : ℕ) : ℤ) := by
      omega
    rw [hdiff, Int.natAbs_natCast]
    have hnot2 : ¬ 2 ∣ n := by omega
    have hcop2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd (n - 2) n ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (n - 2) n
      have h2 := Nat.gcd_dvd_right (n - 2) n
      exact (Nat.dvd_add_right h1).mp (by rwa [Nat.sub_add_cancel (by omega)])
    exact Nat.dvd_one.mp (Nat.dvd_gcd hdvd2 (Nat.gcd_dvd_right (n - 2) n) |>.trans
      (by rw [hcop2.gcd_eq_one]))

/-- `pandiagSquare n hn hmod` has inner distance `(n - 3) / 2`. -/
theorem innerDist_pandiagSquare (n : ℕ) (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    innerDist (pandiagSquare n hn hmod) = (n - 3) / 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · exact innerDist_le_of_isPandiagonal (by omega) (isPandiagonal_pandiagSquare n hn hmod)
  · rw [pandiagSquare_def]
    have hα := coprime_half_sub_one_of_mod_six hmod
    have hβ := coprime_neg_half_sub_three_of_mod_six hn hmod
    have hg_r : Nat.gcd n (((n - 1) / 2 : ℕ) : ℤ).natAbs = 1 := by
      simpa [Int.natAbs_natCast] using hα.gcd_eq_one
    have hg_c : Nat.gcd n (-(((n - 3) / 2 : ℕ) : ℤ)).natAbs = 1 := by
      simpa [Int.natAbs_natCast] using hβ.gcd_eq_one
    refine le_innerDist_genAlgoSquare (by omega) hα hβ ?_ ?_ (by omega) (by omega)
    · rw [adjDist_eq_valMinAbs, map_zero, zero_sub, finToZMod_zmodToFin,
        ZMod.natAbs_valMinAbs_neg, Int.cast_natCast,
        ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
      omega
    · rw [adjDist_eq_valMinAbs, map_zero, zero_sub, finToZMod_zmodToFin, Int.cast_neg, neg_neg,
        Int.cast_natCast, ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]

/-- For every order `n ≥ 5` satisfying `n ≡ 1 (mod 6)` or `n ≡ 5 (mod 6)` (that is, every
non-trivial order admitting a pandiagonal Latin square), the maximum pandiagonal inner distance
`MiD(P_n)` equals `(n - 3) / 2`. -/
theorem pandiagMaxInnerDist_eq {n : ℕ} (hn : 5 ≤ n) (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    pandiagMaxInnerDist n = (n - 3) / 2 := by
  apply le_antisymm
  · obtain ⟨L, hL, hEq⟩ := exists_pandiagonal_innerDist_eq_pandiagMaxInnerDist
      ((exists_isPandiagonal_iff_mod_six (by omega)).mpr hmod)
    rw [← hEq]
    exact innerDist_le_of_isPandiagonal (by omega) hL
  · exact le_pandiagMaxInnerDist_of_exists
      ⟨pandiagSquare n hn hmod, isPandiagonal_pandiagSquare n hn hmod,
        (innerDist_pandiagSquare n hn hmod).ge⟩

/-- At order `1`, the trivial `1 × 1` Latin square has no adjacent cell pairs, so
`pandiagMaxInnerDist 1 = 0`. -/
theorem pandiagMaxInnerDist_one : pandiagMaxInnerDist 1 = 0 := by
  obtain ⟨L, _, hEq⟩ := exists_pandiagonal_innerDist_eq_pandiagMaxInnerDist
    ((exists_isPandiagonal_iff_mod_six one_pos).mpr (Or.inl rfl))
  have hle : innerDist L ≤ 1 / 2 := innerDist_le_half L
  omega

/-- When `0 < n` and neither `n ≡ 1 (mod 6)` nor `n ≡ 5 (mod 6)` holds, no pandiagonal Latin
square of order `n` exists and `pandiagMaxInnerDist n = 0`. -/
theorem pandiagMaxInnerDist_eq_zero_of_not_mod_six {n : ℕ} (hn : 0 < n)
    (hmod : ¬ (n % 6 = 1 ∨ n % 6 = 5)) : pandiagMaxInnerDist n = 0 := by
  have hno : ¬ ∃ L : LatinSquare (Fin n), IsPandiagonal L :=
    mt (exists_isPandiagonal_iff_mod_six hn).mp hmod
  rw [pandiagMaxInnerDist_def]
  have hempty : {d : ℕ | ∃ L : LatinSquare (Fin n), IsPandiagonal L ∧ innerDist L = d} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro L hL _
    exact hno ⟨L, hL⟩
  rw [hempty, csSup_empty]
  rfl

end Construction

/-! ### Concrete `11 × 11` Pandiagonal Witness -/

section Witness

/-- Concrete `11 × 11` pandiagonal Latin square with row increment `7 ≡ -4 (mod 11)`, column
increment `5`, and offsets `α = β = 11`. -/
def fig7Square : LatinSquare (Fin 11) := genAlgoSquare 11 7 5 11 11 (by decide) (by decide)

/-- Definitional unfolding of `LatinSquare.fig7Square`. -/
lemma fig7Square_def : fig7Square = genAlgoSquare 11 7 5 11 11 (by decide) (by decide) := rfl

/-- Evaluating `fig7Square` at `(i, j)`. -/
@[simp, grind =] lemma fig7Square_apply (i j : Fin 11) :
    fig7Square i j = genAlgoEntry 11 7 5 11 11 i j := rfl

/-- `fig7Square` is the transpose of `pandiagSquare 11`. -/
theorem fig7Square_eq_transpose_pandiagSquare :
    fig7Square = (pandiagSquare 11 (by omega) (Or.inr rfl)).transpose := by
  refine LatinSquare.ext fun i j ↦ (finToZMod 11).injective ?_
  rw [fig7Square_apply, transpose_apply, pandiagSquare_apply, genAlgoEntry_apply,
    genAlgoEntry_apply, finToZMod_zmodToFin, finToZMod_zmodToFin]
  push_cast
  have h11 : (11 : ZMod 11) = 0 := rfl
  have h7 : (7 : ZMod 11) = -(((11 - 3) / 2 : ℕ) : ZMod 11) := by decide
  have h5 : (5 : ZMod 11) = (((11 - 1) / 2 : ℕ) : ZMod 11) := by decide
  simp only [h11, zero_mul, add_zero]
  rw [h7, h5]
  ring

/-- `fig7Square` is a pandiagonal Latin square. -/
theorem isPandiagonal_fig7Square : IsPandiagonal fig7Square := by
  rw [fig7Square_eq_transpose_pandiagSquare]
  exact (isPandiagonal_pandiagSquare 11 (by omega) (Or.inr rfl)).transpose

/-- `fig7Square` has inner distance `4`. -/
theorem fig7Square_innerDist_eq_four : innerDist fig7Square = 4 := by
  rw [fig7Square_eq_transpose_pandiagSquare, innerDist_transpose,
    innerDist_pandiagSquare 11 (by omega) (Or.inr rfl)]

/-- Verification of the top row `(0, 5, 10, 4, 9, 3, 8, 2, 7, 1, 6)` (1-based
`(1, 6, 11, 5, 10, 4, 9, 3, 8, 2, 7)`) and leftmost column `(0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4)`
(1-based `(1, 8, 4, 11, 7, 3, 10, 6, 2, 9, 5)`) of `fig7Square`. -/
theorem fig7Square_row_zero_and_col_zero :
    (∀ j : Fin 11, fig7Square 0 j = ![0, 5, 10, 4, 9, 3, 8, 2, 7, 1, 6] j) ∧
      ∀ i : Fin 11, fig7Square i 0 = ![0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4] i := by
  constructor <;> intro k <;> rw [fig7Square_apply, genAlgoEntry_apply] <;> revert k <;> decide

/-- The maximum inner distance over pandiagonal Latin squares of order `11` is `4`. -/
theorem pandiagMaxInnerDist_eleven : pandiagMaxInnerDist 11 = 4 :=
  pandiagMaxInnerDist_eq (by omega) (Or.inr rfl)

end Witness

end Papers.arxiv_2107_06437
